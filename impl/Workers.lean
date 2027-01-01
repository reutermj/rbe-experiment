module

public import impl.Frames
public import impl.Plain
public import impl.Pool
public import impl.Socket
public import spec.model.cluster.Execution
public import Std.Sync.Mutex

/-! Several hosts that run actions for one server. Each worker connects to the server, once for each action that it has room for, and a
connection has one action at a time. The worker asks for blobs over it and stores the outputs, so it needs nothing but that connection.

An action whose worker goes away, or says nothing for too long, is run again, by whichever takes it next. Tested, not proved. There is no
authentication, and a worker is believed when it says what an action's result is, so both ends keep to this machine for now. -/

public section

open Grpc

namespace Workers

/-! ## Frames

Both ends send `impl.Frames`. The worker says `hello`, is told of the `shards`, and then waits for `run`, without a word. A worker that
the server does not take is told why, with `refused`, before the connection ends: in place of `shards`, or after it. If there are
shards, it asks those for blobs, and gives them the outputs. If not, then while it has an action, it sends one of `get`, `has` and `put`,
any number of times, each answered before the next, and in the end `done`. From when it gets the action until then, it also says `alive`,
which has no answer, at once and every few seconds. -/

/-- The first frame, so that a worker of another version is refused. Change it with the protocol. -/
def version : ByteArray := "rbe-worker 6".toUTF8

/-- `encodeHello`. -/
def Frame.hello : UInt8 := 1
/-- An encoded `Action` in field 1, its devices in field 2, which is `Pool.Work.devices`, and in fields 3 variables for the command, each a
name, `=` and a value: `Pool.Work.env`. -/
def Frame.run : UInt8 := 2
/-- An encoded `Digest`, answered with `blob` or `no`. -/
def Frame.get : UInt8 := 3
/-- An encoded `Digest`, answered with `yes` or `no`. -/
def Frame.has : UInt8 := 4
/-- A blob, answered with `yes`, or `no` if there is no room. -/
def Frame.put : UInt8 := 5
/-- What came of the action, with what the worker calls itself and what its clock said meanwhile: `encodeDone`. -/
def Frame.done : UInt8 := 6
def Frame.blob : UInt8 := 7
def Frame.yes : UInt8 := 8
def Frame.no : UInt8 := 9
def Frame.alive : UInt8 := 10
/-- `Shards.names`, or nothing if the server has the storage itself. -/
def Frame.shards : UInt8 := 11
/-- From the server, at any time while a worker has an action: it is to stop the command, and then says `done` as ever. With the number of
the action among those of this connection, from 1 on, as a varint: one that is done is not meant. -/
def Frame.stop : UInt8 := 12
/-- From the server, before it ends a connection whose worker it does not take: why, as text for whoever runs the worker. -/
def Frame.refused : UInt8 := 13

/-- How often a worker says that it is alive, in milliseconds. -/
def beat : Nat := 5000

/-- How long the server waits to hear from a worker that has an action, in seconds. -/
def patience : Nat := 30

/-- What a worker says on each of its connections. -/
structure Hello where
  /-- What it calls itself, unlike any other: its connections have the same. Once one of them has ended, the others end too, and it comes
  back with another token. -/
  token : ByteArray
  /-- `Platform.keyOf` its properties. -/
  key : String
  /-- Its devices, for `Platform.readItems`. -/
  has : String
  /-- What the machine is called, where others reach it and where it is, if it takes part in actions for several machines. -/
  node : Option Pool.Node := none

def encodeHello (h : Hello) : ByteArray :=
  let node := match h.node with
    | none => []
    | some n => [n.name.toUTF8, n.address.toUTF8, n.location.toUTF8]
  ([h.token, h.key.toUTF8, h.has.toUTF8] ++ node).zipIdx.foldl (init := Messages.putBytes .empty 1 version)
    fun out (data, i) => Messages.putBytes out (i + 2).toUInt64 data

private def decodeHello (data : ByteArray) : Option Hello := do
  let fs ← Messages.fields data
  if Messages.lastBytes fs 1 != version then none
  return {
    token := Messages.lastBytes fs 2
    key := ← String.fromUTF8? (Messages.lastBytes fs 3)
    has := ← String.fromUTF8? (Messages.lastBytes fs 4)
    node := ← do
      let name ← String.fromUTF8? (Messages.lastBytes fs 5)
      if name.isEmpty then pure none else
      pure (some { name, address := ← String.fromUTF8? (Messages.lastBytes fs 6)
                   location := ← String.fromUTF8? (Messages.lastBytes fs 7) }) }

/-- The most characters of what a server tells a worker that it does not take, and of what the worker says of that, but for three
dots: each end cuts what it is to write, and has a space for each control character in it (`Plain.of`). -/
def maxReason : Nat := 1000

/-- The most characters that are repeated of what the other end calls its version, or its shards, which are no reason by
themselves. -/
def maxQuoted : Nat := 100

/-- Why a first frame is not taken as the `hello` of a worker: for whoever runs that worker. What it says of its version is the
worker's, and only so much of it is repeated. -/
def notHello (kind : UInt8) (data : ByteArray) : String :=
  let theirs := if kind != Frame.hello then none else do String.fromUTF8? (Messages.lastBytes (← Messages.fields data) 1)
  let ours := (String.fromUTF8? version).getD ""
  match theirs with
  | none => s!"a worker of another version: this server speaks '{ours}' with workers, so run the rbe that the server is"
  | some theirs =>
    if theirs == ours then "a worker whose first words are malformed"
    else s!"a worker of another version: it speaks '{Plain.of maxQuoted theirs}', and this server '{ours}', so run the rbe that \
      the server is"

/-- What a worker says of a `refused` that it got. -/
def refusedFor (why : ByteArray) : String :=
  Plain.of maxReason s!"the server does not take this worker: {(String.fromUTF8? why).getD "it does not say why in words"}"

private def encodeDone (p : Execution.Performed) : ByteArray :=
  let e := p.executed
  let out := Messages.putNumber .empty 1 e.status.toInt64.toUInt64
  let out := Messages.putBytes out 2 e.message.toUTF8
  let out := Messages.putBytes out 3 e.result
  let out := e.missing.foldl (init := out) fun out d => Messages.putBytes out 5 (Messages.putDigest .empty d)
  -- What the worker calls itself, and what its clock said, as the `ExecutedActionMetadata` that they are for.
  match p.ran with
  | none => out
  | some ran => Messages.putBytes out 6 (Messages.encodeMetadata ran)

private def decodeDone (data : ByteArray) : Option Execution.Performed := do
  let fs ← Messages.fields data
  let status : rpc_code := (Messages.lastVarint fs 1).toUInt32.toInt32
  let result := Messages.lastBytes fs 3
  let performed : Execution.Performed := {
    -- By what the client gets to see, and not by what else the worker might say.
    succeeded := status == RPC_OK && (← Messages.exitCode result) == 0
    ran := ← (Messages.submessage fs 6).mapM Messages.decodeMetadata
    executed := {
      status, result
      message := ← String.fromUTF8? (Messages.lastBytes fs 2)
      missing := ← (Messages.repeated fs 5).mapM Messages.decodeDigest } }
  -- A worker whose result says something of a run by itself is not believed, by `Metadata.made`, which does not look at the
  -- time for that: it is malformed, as all else that does not decode.
  if Metadata.made 0 performed.handed = .refused then none
  return performed

/-! ## The server's end -/

/-- Gives a worker one action, and answers what it asks for until it is done. `began` is set once the worker has said anything: before that,
it may have been gone already, and the action is not why. -/
private partial def serveJob (s : Socket) (cache : Cache) (work : Pool.Work) (began : IO.Ref Bool)
    (running : Std.Mutex (Nat × Bool)) : IO Execution.Performed := do
  let run := Messages.putBytes (Messages.putBytes .empty 1 work.job.action) 2 work.devices.toUTF8
  -- Another thread may say `stop`, so whatever is sent is sent with the lock.
  let send (kind : UInt8) (data : ByteArray) : IO Unit := running.atomically do Frames.send s kind data
  let number ← running.atomically do
    modify fun (n, _) => (n + 1, true)
    Frames.send s Frame.run <| work.env.foldl (init := run) fun out (name, value) =>
      Messages.putBytes out 3 s!"{name}={value}".toUTF8
    return (← get).1
  work.onStop do
    discard <| (running.atomically do
      if (← get) == (number, true) then Frames.send s Frame.stop (Messages.putVarint .empty number.toUInt64)
      : IO Unit).toBaseIO
  let blobs := Execution.Blobs.ofCache cache (← cache.group)
  let digest (data : ByteArray) : IO Digest := do
    let some d := Messages.decodeDigest data | throw <| .userError "a malformed digest"
    return d
  repeat
    let (kind, data) ← Frames.receive s
    began.set true
    if kind == Frame.alive then continue
    else if kind == Frame.get then
      match ← blobs.get (← digest data) with
      | some data => send Frame.blob data
      | none => send Frame.no .empty
    else if kind == Frame.has then send (if ← blobs.has (← digest data) then Frame.yes else Frame.no) .empty
    else if kind == Frame.put then
      -- Checked and hashed here, so that whatever a worker sends, no blob is stored that is too large, or under a wrong digest.
      if data.size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat then throw <| .userError "a blob that is too large"
      let d := Execution.digestOf data
      send (if ← blobs.put d data then Frame.yes else Frame.no) .empty
    else if kind == Frame.done then
      running.atomically (modify fun (n, _) => (n, false))
      let some performed := decodeDone data | throw <| .userError "a malformed result"
      return performed
    else throw <| .userError s!"a frame of kind {kind}"
  throw <| .userError "unreachable"

/-- Gives the worker at the other end of a connection one action after the other, until it goes. -/
private def serveWorker (p : Pool) (cache : Cache) (s : Socket) (waker : Waker) : IO Unit := do
  -- One that is not taken is told why, if it is still there, and whoever runs the server reads the same.
  let refuse {α : Type} (why : String) : IO α := do
    let why := Plain.of maxReason why
    try Frames.send s Frame.refused why.toUTF8 catch _ => pure ()
    throw <| .userError why
  let (kind, data) ← Frames.receive s
  let some hello := if kind == Frame.hello then decodeHello data else none | refuse (notHello kind data)
  let names := match cache with
    | .here _ => ""
    | .shards s => s.names
  Frames.send s Frame.shards names.toUTF8
  let line ← try p.join hello.token hello.key hello.has hello.node catch e => refuse (toString e)
  let running ← Std.Mutex.new (0, false)
  let serve : IO Unit := do
    repeat
      let work ← line.take waker.wake (s.wait waker)
      let began ← IO.mkRef false
      -- The worker is not looked at while this waits. If it is gone by then, the action finds out.
      if !(← work.begin) then line.finish Pool.Steps.abandoned; continue
      try line.finish (← serveJob s cache work began running)
      catch e => do line.fail (← began.get); throw e
  try serve
  finally
    -- Nobody says `stop` any more: the socket is closed next, and its number may be another's then.
    running.atomically (modify fun (n, _) => (n, false))

/-- Takes workers in, for ever. One that has an action is taken for gone if it is silent for `patience` seconds. -/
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

/-- What came from the server and nobody has taken yet, and who waits for more. `kind` 0 is the end. -/
private structure Inbox where
  frames : Array (UInt8 × ByteArray) := #[]
  waiter : Option (IO.Promise Unit) := none

/-- The connection of a worker. Two threads send, so a frame is only sent with the lock. One thread alone reads, as `stop` may come at any
time. -/
private structure Line where
  socket : Socket
  state : Std.Mutex State
  inbox : Std.Mutex Inbox
  /-- The number of the last action that is to stop, among those of this connection. -/
  stop : IO.Ref Nat

/-- Reads what the server sends, until the connection ends. -/
private partial def Line.read (l : Line) : BaseIO Unit := do
  let frame ← match ← (Frames.receive l.socket).toBaseIO with
    | .ok frame => pure frame
    | .error _ => pure (0, .empty)
  if frame.1 == Frame.stop then
    l.stop.set ((Messages.varintIn frame.2 0 frame.2.size 0 0).getD 0).toNat
  else
    let waiter ← l.inbox.atomically (modifyGet fun i => (i.waiter, { frames := i.frames.push frame, waiter := none }))
    if let some waiter := waiter then waiter.resolve ()
  if frame.1 != 0 then l.read

/-- The next frame from the server that is no `stop`. -/
private partial def Line.receive (l : Line) : IO (UInt8 × ByteArray) := do
  let next : (UInt8 × ByteArray) ⊕ IO.Promise Unit ← l.inbox.atomically do
    let i ← get
    if let some frame := i.frames[0]? then
      -- The end stays, for whoever asks next.
      if frame.1 != 0 then set { i with frames := i.frames.extract 1 }
      return .inl frame
    let waiter ← IO.Promise.new
    set { i with waiter := some waiter }
    return .inr waiter
  match next with
  | .inl (0, _) => throw <| .userError "the connection to the server ended"
  | .inl frame =>
    if frame.1 == Frame.refused then throw <| .userError (refusedFor frame.2)
    return frame
  | .inr waiter => discard <| IO.wait waiter.result?; l.receive

private def Line.send (l : Line) (kind : UInt8) (data : ByteArray) : IO Unit :=
  l.state.atomically do Frames.send l.socket kind data

/-- Sends a frame after which the worker is idle or not. -/
private def Line.turn (l : Line) (state : State) (kind : UInt8) (data : ByteArray) : IO Unit :=
  l.state.atomically do
    set state
    Frames.send l.socket kind data

/-- Says every now and then that the worker is there, while it has an action. -/
private partial def Line.keepAlive (l : Line) (beat : Nat) : IO Unit := do
  IO.sleep beat.toUInt32
  let on ← l.state.atomically do
    match ← get with
    | .gone => return false
    | .idle => return true
    | .busy => Frames.send l.socket Frame.alive .empty; return true
  if on then l.keepAlive beat

/-- The blobs of the shards, or of the server if there are none. What was needed once is kept in `near`, for the next actions. -/
private def remote (l : Line) (near : Cache) (group : Group) (shards : Option Cache) : Execution.Blobs :=
  let ask (kind : UInt8) (data : ByteArray) : IO (Option ByteArray) := do
    l.send kind data
    let (kind, data) ← l.receive
    if kind == Frame.no then return none
    if kind != Frame.yes && kind != Frame.blob then throw <| .userError s!"a frame of kind {kind}"
    return some data
  let encoded (d : Digest) := Messages.putDigest .empty d
  let far : Execution.Blobs := match shards with
    | some shards => .ofCache shards group
    | none => {
      get := fun d => ask Frame.get (encoded d)
      has := fun d => return (← ask Frame.has (encoded d)).isSome
      put := fun _ data => return (← ask Frame.put data).isSome }
  { get := fun d => do
      if let some data ← near.blob? group d then return some data
      let some data ← far.get d | return none
      discard <| near.put (blobKey d) data
      return some data
    has := far.has
    put := fun d data => do
      if !(← far.put d data) then return false
      discard <| near.put (blobKey d) data
      return true }

/-- The connections of a worker, all with one token. They end together, but for those that have an action, which end after it: so when all
have ended, nothing runs, and all devices are free for the server to give out anew. Until then, and that may take as long as its longest
action, the worker gets nothing new. -/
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

/-- The shards that a server names. `known` has the ones of the last time, with the connections to them. -/
private def shardsOf (known : Std.Mutex (Option Shards)) (names : ByteArray) : IO (Option Cache) := do
  let some names := String.fromUTF8? names | throw <| .userError "malformed names of shards"
  if names.isEmpty then return none
  let some addresses := Shards.readNames names | throw <| .userError s!"these are no shards: {Plain.of maxQuoted names}"
  known.atomically do
    if let some s ← get then
      if s.names == names then return some (.shards s)
      s.close
    let s ← Shards.new names addresses
    set (some s)
    return some (.shards s)

/-- Runs actions for the server at an address, one at a time, until the session is over. -/
private def workOnce (address : UInt32) (port : UInt16) (worker : Execution.Worker) (session : Session)
    (near : Cache) (known : Std.Mutex (Option Shards)) (beat : Nat) : IO Unit := do
  let s ← Socket.connect address port
  let l : Line := { socket := s, state := ← Std.Mutex.new .idle, inbox := ← Std.Mutex.new {}, stop := ← IO.mkRef 0 }
  let reading ← IO.mkRef none
  let mut number := 0
  try
    session.lines.atomically (modify (·.map (l :: ·)))
    if ← session.isOver then return
    l.send Frame.hello (encodeHello session.hello)
    discard <| IO.asTask (prio := .dedicated) (l.keepAlive beat)
    reading.set (some (← BaseIO.asTask (prio := .dedicated) l.read))
    let (kind, names) ← l.receive
    if kind != Frame.shards then throw <| .userError s!"a frame of kind {kind}"
    let shards ← shardsOf known names
    repeat
      if ← session.isOver then return
      let (kind, data) ← l.receive
      number := number + 1
      let current := number
      if kind != Frame.run then throw <| .userError s!"a frame of kind {kind}"
      let some (action, devices, env) := (do
          let fs ← Messages.fields data
          let env ← (Messages.repeated fs 3).mapM fun pair => do
            let pair ← String.fromUTF8? pair
            let name := (pair.splitOn "=").head!
            return (name, (pair.drop (name.length + 1)).toString)
          return (Messages.lastBytes fs 1, ← String.fromUTF8? (Messages.lastBytes fs 2), env))
        | throw <| .userError "a malformed action"
      l.turn .busy Frame.alive .empty
      let stopped : BaseIO Bool := return (← l.stop.get) == current
      let performed ← try worker.perform (remote l near (← near.group) shards) action devices env stopped
        -- Such as an output that cannot be read. If it is the connection, `done` fails too.
        catch e => pure { executed := Execution.failed e }
      l.turn .idle Frame.done (encodeDone performed)
  finally
    l.state.atomically (set State.gone)
    -- The thread that reads has to be done before the socket's number can be another's.
    try s.abort catch _ => pure ()
    if let some reading ← reading.get then discard <| IO.wait reading
    s.close

/-- The same for ever, connecting again whenever the server is gone, with a connection for each device. `key` and `has` as in `Hello`.
Each time the connections have ended, `say` gets a line that tells why the first of them did: also what the server said if it does
not take this worker. -/
def work (address : UInt32) (port : UInt16) (worker : Execution.Worker) (key has : String) (near : Cache)
    (beat : Nat := beat) (node : Option Pool.Node := none) (say : String → IO Unit := (IO.eprintln ·)) : IO Unit := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  let known ← Std.Mutex.new none
  repeat
    let session : Session :=
      { hello := { token := ← IO.getRandomBytes 16, key, has, node }, lines := ← Std.Mutex.new (some []) }
    let threads ← (Platform.deviceNames items).toList.mapM fun _ => IO.asTask (prio := .dedicated) do
      let ended ← (workOnce address port worker session near known beat).toBaseIO
      -- The others fail as this one did, or because of it.
      if ← session.finish then
        if let .error e := ended then say s!"no connection to the server: {e}"
    for t in threads do discard <| IO.wait t
    IO.sleep 1000

end Workers
