module

public import impl.Execution
public import impl.Socket
public import model.cluster.Execution
public import Init.Data.Queue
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
def version : ByteArray := "rbe-worker 2".toUTF8

def Frame.hello : UInt8 := 1
/-- An encoded `Action`. -/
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

/-- An action to run. -/
structure Job where
  private mk ::
  action : ByteArray
  /-- How many workers have gone away while they had it. -/
  private lost : Nat := 0
  private caller : Execution.Caller
  /-- Whether a worker has it. Changed only with the queue's lock. -/
  private taken : IO.Ref Bool
  private result : IO.Promise Execution.Performed

/-- A worker that waits for an action. -/
private structure Idle where
  id : Nat
  /-- Where it finds one. -/
  slot : IO.Ref (Option Job)
  waker : Waker

private structure Waiting where
  jobs : Std.Queue Job := ∅
  count : Nat := 0
  /-- Only while there are no jobs. -/
  workers : Array Idle := #[]
  next : Nat := 0

/-- The actions that wait for a worker, or the workers that wait for an action. -/
structure Queue where
  private mk ::
  private waiting : Std.Mutex Waiting

/-- The most actions that may wait, but for those that were with a worker already. -/
def maxWaiting : Nat := 100000

def Queue.new : IO Queue := return { waiting := ← Std.Mutex.new {} }

/-- Has an action wait for its turn, or gives it to a worker that has none. Returns whether there is room. -/
private def Queue.offer (q : Queue) (job : Job) (always : Bool := false) : IO Bool :=
  q.waiting.atomically do
    if (← get).count ≥ maxWaiting then
      -- Those that nobody waits for any more are still there.
      let mut jobs : Std.Queue Job := ∅
      let mut count := 0
      for job in (← get).jobs.toArray do
        if !(← job.result.isResolved) then
          jobs := jobs.enqueue job
          count := count + 1
      modify fun w => { w with jobs, count }
    let w ← get
    job.taken.set false
    if let some worker := w.workers.back? then
      set { w with workers := w.workers.pop }
      job.taken.set true
      worker.slot.set (some job)
      worker.waker.wake
      return true
    if !always && w.count ≥ maxWaiting then return false
    set { w with jobs := w.jobs.enqueue job, count := w.count + 1 }
    return true

private def abandoned : Execution.Performed :=
  { executed := { status := RPC_INTERNAL, message := "nobody waits for this any more" } }

/-- Has an action that no worker has yet not run at all. One that a worker has goes on: its result is cached, for
the next who asks. -/
private def Queue.withdraw (q : Queue) (job : Job) : BaseIO Unit :=
  q.waiting.atomically do
    if !(← job.taken.get) then job.result.resolve abandoned

/-- Waits for an action for the worker at the other end of a connection. Fails if that goes away. -/
private partial def Queue.take (q : Queue) (s : Socket) (waker : Waker) : IO Job := do
  let slot ← IO.mkRef none
  let (now, id) ← q.waiting.atomically do
    while true do
      let w ← get
      let some (job, jobs) := w.jobs.dequeue? | break
      set { w with jobs, count := w.count - 1 }
      if ← job.result.isResolved then continue
      job.taken.set true
      return (some job, 0)
    let w ← get
    set { w with workers := w.workers.push { id := w.next, slot, waker }, next := w.next + 1 }
    return (none, w.next)
  if let some job := now then return job
  repeat
    -- An error is taken for the worker's end, too: it must not stay in the list.
    let said ← try s.wait waker catch _ => pure true
    let job ← q.waiting.atomically do
      let job ← slot.get
      -- Nothing is given to a worker once it is not there any more.
      if job.isNone && said then modify fun w => { w with workers := w.workers.filter (·.id != id) }
      return job
    if let some job := job then return job
    if said then throw <| .userError "it went away, or spoke out of turn"
  throw <| .userError "unreachable"

/-- Has a worker run an action, and waits for that, however long it takes for one to have room. -/
def Queue.run (q : Queue) (caller : Execution.Caller) (action : ByteArray) : IO Execution.Performed := do
  let job : Job := { action, caller, taken := ← IO.mkRef false, result := ← IO.Promise.new }
  if !(← q.offer job) then
    return { executed := { status := RPC_RESOURCE_EXHAUSTED, message := "too many actions wait for a worker" } }
  caller.onLeaving (q.withdraw job)
  let some performed ← IO.wait job.result.result? | throw <| .userError "the action was dropped"
  return performed

/-- Gives a worker one action, and answers what it asks for until it is done. `began` is set once the
worker has said anything: before that, it may have been gone already, and the action is not why. -/
private partial def serveJob (s : Socket) (cache : Cache) (job : Job) (began : IO.Ref Bool) :
    IO Execution.Performed := do
  sendFrame s Frame.run job.action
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
private def serveWorker (q : Queue) (cache : Cache) (s : Socket) (waker : Waker) : IO Unit := do
  let (kind, data) ← receiveFrame s
  if kind != Frame.hello || data != version then throw <| .userError "a worker of another version"
  repeat
    let job ← q.take s waker
    let began ← IO.mkRef false
    try job.result.resolve (← serveJob s cache job began)
    catch e =>
      let lost := job.lost + if ← began.get then 1 else 0
      let giveUp (status : rpc_code) (message : String) :=
        job.result.resolve { executed := { status, message } }
      if lost ≥ MAX_LOST_WORKERS.toNat then giveUp RPC_INTERNAL s!"{lost} workers went away while they ran this"
      else if ← job.caller.hasLeft then job.result.resolve abandoned
      else discard <| q.offer { job with lost } (always := true)
      throw e

/-- Takes workers in, for ever. One that has an action is taken for gone if it is silent for `patience`
seconds. -/
def serve (q : Queue) (cache : Cache) (listening : Socket) (patience : Nat := patience) : IO Unit := do
  repeat
    try
      let s ← listening.accept
      discard <| IO.asTask (prio := .dedicated) do
        try
          s.setPatience patience.toUInt32
          let waker ← Waker.new
          try serveWorker q cache s waker finally waker.close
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

/-- Runs actions for the server at an address, one at a time, for as long as the connection lasts. -/
private def workOnce (address : UInt32) (port : UInt16) (worker : Execution.Worker) (near : Cache)
    (beat : Nat) : IO Unit := do
  let s ← Socket.connect address port
  let caller ← Execution.Caller.new -- the server, which asks for what it has begun and no more
  let l : Line := { socket := s, state := ← Std.Mutex.new .idle }
  try
    l.send Frame.hello version
    discard <| IO.asTask (prio := .dedicated) (l.keepAlive beat)
    repeat
      let (kind, action) ← receiveFrame s
      if kind != Frame.run then throw <| .userError s!"a frame of kind {kind}"
      l.turn .busy Frame.alive .empty
      let performed ← try worker.perform (remote l near (← near.group)) caller action
        -- Such as an output that cannot be read. If it is the connection, `done` fails too.
        catch e => pure { executed := { status := RPC_INTERNAL, message := toString e } }
      l.turn .idle Frame.done (encodeDone performed)
  finally
    l.state.atomically (set State.gone)
    s.close

/-- The same for ever, connecting again whenever the server is gone, `slots` actions at once. -/
def work (address : UInt32) (port : UInt16) (worker : Execution.Worker) (near : Cache) (slots : Nat)
    (beat : Nat := beat) : IO Unit := do
  let threads ← (List.range slots).mapM fun _ => IO.asTask (prio := .dedicated) do
    repeat
      try workOnce address port worker near beat
      catch e => IO.eprintln s!"no connection to the server: {e}"
      IO.sleep 1000
  for t in threads do discard <| IO.wait t

end Workers
