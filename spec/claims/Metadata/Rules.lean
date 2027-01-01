module

public import Init
public import spec.external.grpc.Status

/-! What a result says of the run that made it, REAPI's `ExecutedActionMetadata`: which worker ran the action, and when. Clocks are
read where the action is, and here is what is made of the readings. `impl.Execution` puts that into the result.

- The times are the readings, in the order in which an action goes through them. A clock can be set back meanwhile. So a time of
  the worker is its reading, or the time before it if that is later: they are in order whatever the clock said, and as they were
  read if that was in order. What was never read counts as 0, so its time is the time before it.
- The server and a worker on another host each have a clock, and the two need not agree. The worker's times are never changed for
  the server's: how long each part took is as the worker measured it. The action is said to have been given out when the server
  read its clock for that, or when the worker took it if that is earlier: then nothing is known of how long it waited. So a
  worker that read no clock at all has a result whose times are all 0, which is 1970, and to Bazel a time that is not set.
- A worker is called by the name of its machine among those that run actions together, if it has one, and else by its host's. That
  is the name in the result if it has at least one byte and at most `maxName`, and no control character, which a terminal that
  shows it might obey. Otherwise the result says `unnamed`: Bazel takes how long the parts of a run took only from a result that
  names a worker.
- A result says this of its run once, in what the server makes of it here (`made`), whenever its worker told of a run: also
  the result of a command that was stopped and left nothing, which has this alone. A worker's result that says something of a run
  by itself is not believed, whatever else the worker tells.
- `virtual_execution_duration` and `auxiliary_metadata` are never filled in. -/

public section

namespace Metadata

/-- What the clock said at each moment of an action, in nanoseconds since 1970, and 0 where nobody read it. `queued` is the
server's reading, when it gave the action to its workers. The others are the worker's, in this order: it took the action, began
to get the inputs, had them all, started the command, saw it end, began to store what it left, had stored it, and was done. -/
structure Readings where
  queued : UInt64 := 0
  workerStart : UInt64 := 0
  fetchStart : UInt64 := 0
  fetchEnd : UInt64 := 0
  executionStart : UInt64 := 0
  executionEnd : UInt64 := 0
  uploadStart : UInt64 := 0
  uploadEnd : UInt64 := 0
  workerCompleted : UInt64 := 0
deriving DecidableEq, Inhabited

/-- What a clock's answer counts as: the nanoseconds since 1970 that it said, and 0 if it could not be read (`none`), said a time
before 1970, or one too late for 64 bits. -/
def reading (said : Option Int) : UInt64 :=
  match said with
  | some nanoseconds => if 0 ≤ nanoseconds ∧ nanoseconds < 18446744073709551616 then nanoseconds.toNat.toUInt64 else 0
  | none => 0

/-- The later of two times, and the earlier. -/
def later (a b : UInt64) : UInt64 := if a ≤ b then b else a
def earlier (a b : UInt64) : UInt64 := if a ≤ b then a else b

/-- The times of a result, from the readings. Each of the worker's is its reading, or the time before it if that is later, and
`queued` is the server's reading, or the worker's first if that is earlier. -/
def ordered (r : Readings) : Readings :=
  let fetchStart := later r.workerStart r.fetchStart
  let fetchEnd := later fetchStart r.fetchEnd
  let executionStart := later fetchEnd r.executionStart
  let executionEnd := later executionStart r.executionEnd
  let uploadStart := later executionEnd r.uploadStart
  let uploadEnd := later uploadStart r.uploadEnd
  { queued := earlier r.queued r.workerStart, workerStart := r.workerStart, fetchStart, fetchEnd, executionStart, executionEnd
    uploadStart, uploadEnd, workerCompleted := later uploadEnd r.workerCompleted }

/-- A time as protobuf's `Timestamp` has it: whole seconds since 1970, and the nanoseconds beyond them. -/
def seconds (time : UInt64) : UInt64 := time / 1000000000
def nanos (time : UInt64) : UInt64 := time % 1000000000

/-- What a worker calls itself: the name of its machine among those that run actions together, or else what its host is called. -/
def called (node : Option String) (host : String) : String := node.getD host

/-- The most bytes of a worker's name. -/
def maxName : Nat := 255

/-- What a result calls a worker that has no name, or one that may not be in a result. -/
def unnamed : String := "unnamed"

/-- A character that is to do something, and not to be shown: those below the space, the one that deletes, and the 32 after it. -/
def isControl (c : Char) : Bool := c.val < 32 || (127 ≤ c.val && c.val < 160)

/-- What a result calls a worker that calls itself `said`. -/
def named (said : String) : String :=
  if 1 ≤ said.utf8ByteSize ∧ said.utf8ByteSize ≤ maxName ∧ said.toList.all (!isControl ·) then said else unnamed

/-- A run, as its worker tells it, and as a result has it. -/
structure Ran where
  worker : String
  readings : Readings
deriving DecidableEq, Inhabited

/-- What the result says of a run that a worker tells of, for an action that the server gave out when its clock said `queued`: that
is the first reading, whatever the worker says of it. -/
def stamped (queued : UInt64) (ran : Ran) : Ran :=
  { worker := named ran.worker, readings := ordered { ran.readings with queued } }

/-- How a command finished: by itself, or stopped because its time was over or the action could not go on, or given up because it
wrote too much, or because something that it left running would not stop writing. -/
inductive Finished where
  | exited
  | timedOut
  | stopped
  | wroteTooMuch
  | neverQuiet
deriving DecidableEq, Inhabited

/-- Whether the worker tells of the run of a command that finished so: of one that exited or was stopped, whose action has a result. -/
def Finished.tells : Finished → Bool
  | .exited | .timedOut | .stopped => true
  | .wroteTooMuch | .neverQuiet => false

/-- What the action of a command that finished so ends with: `RPC_OK` if the command exited, whatever its exit code. -/
def Finished.status : Finished → rpc_code
  | .exited => RPC_OK
  | .timedOut => RPC_DEADLINE_EXCEEDED
  | .stopped => RPC_ABORTED
  | .wroteTooMuch | .neverQuiet => RPC_INVALID_ARGUMENT

/-- What a worker hands in for an action, as far as this is about it. -/
structure Handed where
  /-- Whether the worker's result says something of a run by itself, or cannot be read. -/
  own : Bool
  /-- What the worker tells of the run, beside the result. -/
  ran : Option Ran
deriving DecidableEq, Inhabited

/-- What the server makes of that. -/
inductive Made where
  /-- The worker is not believed: nothing of its result goes to a client. -/
  | refused
  /-- The worker's result as it is, which says nothing of a run. -/
  | bare
  /-- The worker's result, and with it this once. -/
  | stamped (ran : Ran)
deriving DecidableEq, Inhabited

def made (queued : UInt64) (h : Handed) : Made :=
  if h.own then .refused
  else match h.ran with
    | some ran => .stamped (stamped queued ran)
    | none => .bare

end Metadata
