module

public import impl.Execution
public import impl.Socket
public import model.cluster.Execution
public import Std.Sync.Channel

/-! Several hosts that run actions for one server. Each worker connects to the server, once for each
action that it has room for, and a connection has one action at a time. The worker asks for blobs over
it and stores the outputs, so it needs nothing but that connection.

An action whose worker goes away is run again, by whichever takes it next. Tested, not proved. There
is no authentication: whoever may connect here may answer for any action, so both ends keep to this
machine for now. -/

public section

open Grpc

namespace Workers

/-! ## Frames

Both ends send frames: a byte that says what it is, the length of the rest in eight bytes, the
highest first, and the rest. The worker says `hello`, and then waits for `run`. While it has an
action, it sends one of `get`, `has` and `put`, any number of times, each answered before the next,
and in the end `done`. -/

/-- The first frame, so that a worker of another version is refused. Change it with the protocol. -/
def version : ByteArray := "rbe-worker 1".toUTF8

def hello : UInt8 := 1
/-- An encoded `Action`. -/
def run : UInt8 := 2
/-- An encoded `Digest`, answered with `blob` or `no`. -/
def get : UInt8 := 3
/-- An encoded `Digest`, answered with `yes` or `no`. -/
def has : UInt8 := 4
/-- A blob, answered with `yes`, or `no` if there is no room. -/
def put : UInt8 := 5
/-- What came of the action: `encodeDone`. -/
def done : UInt8 := 6
def blob : UInt8 := 7
def yes : UInt8 := 8
def no : UInt8 := 9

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

private def encodeDone (p : Execution.Performed) : ByteArray :=
  let e := p.executed
  let out := Messages.putNumber .empty 1 e.status.toInt64.toUInt64
  let out := Messages.putBytes out 2 e.message.toUTF8
  let out := Messages.putBytes out 3 e.result
  let out := Messages.putNumber out 4 (if p.succeeded then 1 else 0)
  e.missing.foldl (init := out) fun out d => Messages.putBytes out 5 (Messages.putDigest .empty d)

private def decodeDone (data : ByteArray) : Option Execution.Performed := do
  let fs ← Messages.fields data
  return {
    succeeded := Messages.lastVarint fs 4 != 0
    executed := {
      status := (Messages.lastVarint fs 1).toUInt32.toInt32
      message := ← String.fromUTF8? (Messages.lastBytes fs 2)
      result := Messages.lastBytes fs 3
      missing := ← (Messages.repeated fs 5).mapM Messages.decodeDigest } }

/-! ## The server's end -/

/-- An action to run. -/
structure Job where
  private mk ::
  action : ByteArray
  /-- How many workers have gone away while they had it. -/
  private lost : Nat := 0
  private result : IO.Promise Execution.Performed

/-- The actions that wait for a worker. One that is back after its worker went goes last. -/
structure Queue where
  private mk ::
  private jobs : Std.CloseableChannel Job

def Queue.new : IO Queue := return { jobs := ← Std.CloseableChannel.new }

/-- Has a worker run an action, and waits for that, however long it takes for one to have room. -/
def Queue.run (q : Queue) (action : ByteArray) : IO Execution.Performed := do
  let result ← IO.Promise.new
  discard <| q.jobs.send { action, result }
  let some performed ← IO.wait result.result? | throw <| .userError "the action was dropped"
  return performed

/-- Gives a worker one action, and answers what it asks for until it is done. `began` is set once the
worker has said anything: before that, it may have been gone already. -/
private partial def serveJob (s : Socket) (cache : Cache) (job : Job) (began : IO.Ref Bool) :
    IO Execution.Performed := do
  sendFrame s run job.action
  let blobs := Execution.Blobs.ofCache cache (← cache.group)
  let digest (data : ByteArray) : IO Digest := do
    let some d := Messages.decodeDigest data | throw <| .userError "a malformed digest"
    return d
  repeat
    let (kind, data) ← receiveFrame s
    began.set true
    if kind == get then
      match ← blobs.get (← digest data) with
      | some data => sendFrame s blob data
      | none => sendFrame s no .empty
    else if kind == has then sendFrame s (if ← blobs.has (← digest data) then yes else no) .empty
    else if kind == put then
      -- Hashed here, so that whatever a worker sends, no blob is stored under a wrong digest.
      let d : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }
      sendFrame s (if ← blobs.put d data then yes else no) .empty
    else if kind == done then
      let some performed := decodeDone data | throw <| .userError "a malformed result"
      return performed
    else throw <| .userError s!"a frame of kind {kind}"
  throw <| .userError "unreachable"

/-- Gives the worker at the other end of a connection one action after the other, until it goes. -/
private def serveWorker (q : Queue) (cache : Cache) (s : Socket) : IO Unit := do
  let (kind, data) ← receiveFrame s
  if kind != hello || data != version then throw <| .userError "a worker of another version"
  repeat
    let some job ← IO.wait (← q.jobs.recv) | return -- never: nobody closes it
    let began ← IO.mkRef false
    try job.result.resolve (← serveJob s cache job began)
    catch e =>
      let lost := job.lost + if ← began.get then 1 else 0
      if lost < MAX_LOST_WORKERS.toNat then discard <| q.jobs.send { job with lost }
      else job.result.resolve { executed := { status := RPC_INTERNAL, message := s!"{lost} workers went away while they ran this" } }
      throw e

/-- Takes workers in, for ever. -/
def serve (q : Queue) (cache : Cache) (listening : Socket) : IO Unit := do
  repeat
    try
      let s ← listening.accept
      discard <| IO.asTask (prio := .dedicated) do
        try serveWorker q cache s
        catch e => IO.eprintln s!"a worker's connection ended: {e}"
        s.close
    catch e =>
      IO.eprintln s!"cannot accept a worker: {e}"
      IO.sleep 100

/-! ## The worker's end -/

/-- The server's blobs. What was needed once is kept in `near`, for the next actions. -/
private def remote (s : Socket) (near : Cache) (group : Group) : Execution.Blobs :=
  let ask (kind : UInt8) (data : ByteArray) : IO (Option ByteArray) := do
    sendFrame s kind data
    let (kind, data) ← receiveFrame s
    if kind == no then return none
    if kind != yes && kind != blob then throw <| .userError s!"a frame of kind {kind}"
    return some data
  let encoded (d : Digest) := Messages.putDigest .empty d
  { get := fun d => do
      if let some data ← near.blob? group d then return some data
      let some data ← ask get (encoded d) | return none
      discard <| near.put (blobKey d) data
      return some data
    has := fun d => return (← ask has (encoded d)).isSome
    put := fun d data => do
      if !(← ask put data).isSome then return false
      discard <| near.put (blobKey d) data
      return true }

/-- Runs actions for the server at an address, one at a time, for as long as the connection lasts. -/
private def workOnce (address : UInt32) (port : UInt16) (worker : Execution.Worker) (near : Cache) : IO Unit := do
  let s ← Socket.connect address port
  try
    sendFrame s hello version
    repeat
      let (kind, action) ← receiveFrame s
      if kind != run then throw <| .userError s!"a frame of kind {kind}"
      let performed ← worker.perform (remote s near (← near.group)) action
      sendFrame s done (encodeDone performed)
  finally s.close

/-- The same for ever, connecting again whenever the server is gone, `slots` actions at once. -/
def work (address : UInt32) (port : UInt16) (worker : Execution.Worker) (near : Cache) (slots : Nat) : IO Unit := do
  let threads ← (List.range slots).mapM fun _ => IO.asTask (prio := .dedicated) do
    repeat
      try workOnce address port worker near
      catch e => IO.eprintln s!"no connection to the server: {e}"
      IO.sleep 1000
  for t in threads do discard <| IO.wait t

end Workers
