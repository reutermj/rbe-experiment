module

public import impl.Pool
public import impl.Socket
public import model.cluster.Execution
public import Std.Sync.Mutex

/-! Several hosts that run actions for one server. Each worker connects to the server, once for each
action that it has room for, and a connection has one action at a time. The worker asks for blobs over
it and stores the outputs, so it needs nothing but that connection.

An action whose worker goes away, or says nothing for too long, is run again, by whichever takes it
next. Tested, not proved. There is no authentication, and a worker is believed when it says what an
action's result is, so both ends keep to this machine for now. -/

public section

open Grpc

namespace Workers

/-! ## Frames

Both ends send frames: a byte that says what it is, the length of the rest in eight bytes, the
highest first, and the rest. The worker says `hello`, and then waits for `run`, without a word. While
it has an action, it sends one of `get`, `has` and `put`, any number of times, each answered before the
next, and in the end `done`. From when it gets the action until then, it also says `alive`, which has no
answer, at once and every few seconds. -/

/-- The first frame, so that a worker of another version is refused. Change it with the protocol. -/
def version : ByteArray := "rbe-worker 3".toUTF8

/-- `encodeHello`. -/
def Frame.hello : UInt8 := 1
/-- An encoded `Action` in field 1, and its devices in field 2: `Pool.Work.devices`. -/
def Frame.run : UInt8 := 2
/-- An encoded `Digest`, answered with `blob` or `no`. -/
def Frame.get : UInt8 := 3
/-- An encoded `Digest`, answered with `yes` or `no`. -/
def Frame.has : UInt8 := 4
/-- A blob, answered with `yes`, or `no` if there is no room. -/
def Frame.put : UInt8 := 5
/-- What came of the action: `encodeDone`. -/
def Frame.done : UInt8 := 6
def Frame.blob : UInt8 := 7
def Frame.yes : UInt8 := 8
def Frame.no : UInt8 := 9
def Frame.alive : UInt8 := 10

/-- How often a worker says that it is alive, in milliseconds. -/
def beat : Nat := 5000

/-- How long the server waits to hear from a worker that has an action, in seconds. -/
def patience : Nat := 30

/-- The longest frame: a blob. The rest of them are far shorter. -/
def maxFrame : Nat := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat

private def sendFrame (s : Socket) (kind : UInt8) (data : ByteArray) : IO Unit := do
  let n := data.size.toUInt64
  s.send <| (List.range 8).foldl (init := ByteArray.empty.push kind) fun out i =>
    out.push (n >>> (56 - 8 * i).toUInt64).toUInt8
  if !data.isEmpty then s.send data

/-- The next `n` bytes. The memory for them grows as they come, not as the other end says. -/
private def exactly (s : Socket) (n : Nat) : IO ByteArray := do
  let mut data := ByteArray.empty
  while data.size < n do
    let had := data.size
    data ← s.recv data 0 (min (n - had) (max 65536 had)).toUSize
    if data.size == had then throw <| .userError "the connection ended"
  return data

private def receiveFrame (s : Socket) : IO (UInt8 × ByteArray) := do
  let header ← exactly s 9
  let n := (header.extract 1 9).foldl (init := 0) fun n b => n * 256 + b.toNat
  if n > maxFrame then throw <| .userError "a frame that is too long"
  return (header.get! 0, ← exactly s n)

/-- What a worker says on each of its connections. -/
structure Hello where
  /-- What it calls itself, unlike any other: its connections have the same. Once one of them has ended, the others
  end too, and it comes back with another token. -/
  token : ByteArray
  /-- `Platform.keyOf` its properties. -/
  key : String
  /-- Its devices, for `Platform.readItems`. -/
  has : String

def encodeHello (h : Hello) : ByteArray :=
  [h.token, h.key.toUTF8, h.has.toUTF8].zipIdx.foldl (init := Messages.putBytes .empty 1 version) fun out (data, i) =>
    Messages.putBytes out (i + 2).toUInt64 data

private def decodeHello (data : ByteArray) : Option Hello := do
  let fs ← Messages.fields data
  if Messages.lastBytes fs 1 != version then none
  return {
    token := Messages.lastBytes fs 2
    key := ← String.fromUTF8? (Messages.lastBytes fs 3)
    has := ← String.fromUTF8? (Messages.lastBytes fs 4) }

private def encodeDone (p : Execution.Performed) : ByteArray :=
  let e := p.executed
  let out := Messages.putNumber .empty 1 e.status.toInt64.toUInt64
  let out := Messages.putBytes out 2 e.message.toUTF8
  let out := Messages.putBytes out 3 e.result
  e.missing.foldl (init := out) fun out d => Messages.putBytes out 5 (Messages.putDigest .empty d)

private def decodeDone (data : ByteArray) : Option Execution.Performed := do
  let fs ← Messages.fields data
  let status : rpc_code := (Messages.lastVarint fs 1).toUInt32.toInt32
  let result := Messages.lastBytes fs 3
  return {
    -- By what the client gets to see, and not by what else the worker might say.
    succeeded := status == RPC_OK && (← Messages.exitCode result) == 0
    executed := {
      status, result
      message := ← String.fromUTF8? (Messages.lastBytes fs 2)
      missing := ← (Messages.repeated fs 5).mapM Messages.decodeDigest } }

/-! ## The server's end -/

/-- Gives a worker one action, and answers what it asks for until it is done. `began` is set once the
worker has said anything: before that, it may have been gone already, and the action is not why. -/
private partial def serveJob (s : Socket) (cache : Cache) (work : Pool.Work) (began : IO.Ref Bool) :
    IO Execution.Performed := do
  sendFrame s Frame.run (Messages.putBytes (Messages.putBytes .empty 1 work.job.action) 2 work.devices.toUTF8)
  let blobs := Execution.Blobs.ofCache cache (← cache.group)
  let digest (data : ByteArray) : IO Digest := do
    let some d := Messages.decodeDigest data | throw <| .userError "a malformed digest"
    return d
  repeat
    let (kind, data) ← receiveFrame s
    began.set true
    if kind == Frame.alive then continue
    else if kind == Frame.get then
      match ← blobs.get (← digest data) with
      | some data => sendFrame s Frame.blob data
      | none => sendFrame s Frame.no .empty
    else if kind == Frame.has then sendFrame s (if ← blobs.has (← digest data) then Frame.yes else Frame.no) .empty
    else if kind == Frame.put then
      -- Hashed here, so that whatever a worker sends, no blob is stored under a wrong digest.
      let d : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }
      sendFrame s (if ← blobs.put d data then Frame.yes else Frame.no) .empty
    else if kind == Frame.done then
      let some performed := decodeDone data | throw <| .userError "a malformed result"
      return performed
    else throw <| .userError s!"a frame of kind {kind}"
  throw <| .userError "unreachable"

/-- Gives the worker at the other end of a connection one action after the other, until it goes. -/
private def serveWorker (p : Pool) (cache : Cache) (s : Socket) (waker : Waker) : IO Unit := do
  let (kind, data) ← receiveFrame s
  let some hello := if kind == Frame.hello then decodeHello data else none
    | throw <| .userError "a worker of another version"
  let line ← p.join hello.token hello.key hello.has
  repeat
    let work ← line.take waker.wake (s.wait waker)
    let began ← IO.mkRef false
    try line.finish work (← serveJob s cache work began)
    catch e => do line.fail work (← began.get); throw e

/-- Takes workers in, for ever. One that has an action is taken for gone if it is silent for `patience`
seconds. -/
def serve (p : Pool) (cache : Cache) (listening : Socket) (patience : Nat := patience) : IO Unit := do
  repeat
    try
      let s ← listening.accept
      discard <| IO.asTask (prio := .dedicated) do
        try
          s.setPatience patience.toUInt32
          let waker ← Waker.new
          try serveWorker p cache s waker finally waker.close
        catch e => IO.eprintln s!"a worker's connection ended: {e}"
        s.close
    catch e =>
      IO.eprintln s!"cannot accept a worker: {e}"
      IO.sleep 100

/-! ## The worker's end -/

private inductive State where
  | idle
  | busy
  | gone
deriving BEq

/-- The connection of a worker. Two threads send, so a frame is only sent with the lock. -/
private structure Line where
  socket : Socket
  state : Std.Mutex State

private def Line.send (l : Line) (kind : UInt8) (data : ByteArray) : IO Unit :=
  l.state.atomically do sendFrame l.socket kind data

/-- Sends a frame after which the worker is idle or not. -/
private def Line.turn (l : Line) (state : State) (kind : UInt8) (data : ByteArray) : IO Unit :=
  l.state.atomically do
    set state
    sendFrame l.socket kind data

/-- Says every now and then that the worker is there, while it has an action. -/
private partial def Line.keepAlive (l : Line) (beat : Nat) : IO Unit := do
  IO.sleep beat.toUInt32
  let on ← l.state.atomically do
    match ← get with
    | .gone => return false
    | .idle => return true
    | .busy => sendFrame l.socket Frame.alive .empty; return true
  if on then l.keepAlive beat

/-- The server's blobs. What was needed once is kept in `near`, for the next actions. -/
private def remote (l : Line) (near : Cache) (group : Group) : Execution.Blobs :=
  let ask (kind : UInt8) (data : ByteArray) : IO (Option ByteArray) := do
    l.send kind data
    let (kind, data) ← receiveFrame l.socket
    if kind == Frame.no then return none
    if kind != Frame.yes && kind != Frame.blob then throw <| .userError s!"a frame of kind {kind}"
    return some data
  let encoded (d : Digest) := Messages.putDigest .empty d
  { get := fun d => do
      if let some data ← near.blob? group d then return some data
      let some data ← ask Frame.get (encoded d) | return none
      discard <| near.put (blobKey d) data
      return some data
    has := fun d => return (← ask Frame.has (encoded d)).isSome
    put := fun d data => do
      if !(← ask Frame.put data).isSome then return false
      discard <| near.put (blobKey d) data
      return true }

/-- The connections of a worker, all with one token. They end together, but for those that have an action, which end
after it: so when all have ended, nothing runs, and all devices are free for the server to give out anew. Until then,
and that may take as long as its longest action, the worker gets nothing new. -/
private structure Session where
  hello : Hello
  /-- None any more once it is over. -/
  lines : Std.Mutex (Option (List Line))

private def Session.isOver (s : Session) : BaseIO Bool := s.lines.atomically do return (← get).isNone

/-- Ends it. Whether it had not ended yet. -/
private def Session.finish (s : Session) : IO Bool := do
  let some lines ← s.lines.atomically (modifyGet fun lines => (lines, none)) | return false
  for l in lines do
    l.state.atomically do
      -- One that has gone may be closed already, and its number be another socket's.
      if (← get) == .idle then try l.socket.abort catch _ => pure ()
  return true

/-- Runs actions for the server at an address, one at a time, until the session is over. -/
private def workOnce (address : UInt32) (port : UInt16) (worker : Execution.Worker) (session : Session)
    (near : Cache) (beat : Nat) : IO Unit := do
  let s ← Socket.connect address port
  let l : Line := { socket := s, state := ← Std.Mutex.new .idle }
  try
    session.lines.atomically (modify (·.map (l :: ·)))
    if ← session.isOver then return
    l.send Frame.hello (encodeHello session.hello)
    discard <| IO.asTask (prio := .dedicated) (l.keepAlive beat)
    repeat
      if ← session.isOver then return
      let (kind, data) ← receiveFrame s
      if kind != Frame.run then throw <| .userError s!"a frame of kind {kind}"
      let some (action, devices) := (do
          let fs ← Messages.fields data
          return (Messages.lastBytes fs 1, ← String.fromUTF8? (Messages.lastBytes fs 2)))
        | throw <| .userError "a malformed action"
      l.turn .busy Frame.alive .empty
      let performed ← try worker.perform (remote l near (← near.group)) action devices
        -- Such as an output that cannot be read. If it is the connection, `done` fails too.
        catch e => pure { executed := { status := RPC_INTERNAL, message := toString e } }
      l.turn .idle Frame.done (encodeDone performed)
  finally
    l.state.atomically (set State.gone)
    s.close

/-- The same for ever, connecting again whenever the server is gone, with a connection for each device. `key` and
`has` as in `Hello`. -/
def work (address : UInt32) (port : UInt16) (worker : Execution.Worker) (key has : String) (near : Cache)
    (beat : Nat := beat) : IO Unit := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  repeat
    let session : Session :=
      { hello := { token := ← IO.getRandomBytes 16, key, has }, lines := ← Std.Mutex.new (some []) }
    let threads ← (Platform.deviceNames items).toList.mapM fun _ => IO.asTask (prio := .dedicated) do
      let ended ← (workOnce address port worker session near beat).toBaseIO
      -- The others fail as this one did, or because of it.
      if ← session.finish then
        if let .error e := ended then IO.eprintln s!"no connection to the server: {e}"
    for t in threads do discard <| IO.wait t
    IO.sleep 1000

end Workers
