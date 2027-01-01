module

public import Init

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
  is the name in the result if it has at least one byte and at most `maxName`. Otherwise the result says `unnamed`: Bazel takes
  how long the parts of a run took only from a result that names a worker. -/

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

/-- What a result calls a worker that has no name, or too long a one. -/
def unnamed : String := "unnamed"

/-- What a result calls a worker that calls itself `said`. -/
def named (said : String) : String := if 1 ≤ said.utf8ByteSize ∧ said.utf8ByteSize ≤ maxName then said else unnamed

/-- A run, as its worker tells it, and as a result has it. -/
structure Ran where
  worker : String
  readings : Readings
deriving DecidableEq, Inhabited

/-- What the result says of a run that a worker tells of, for an action that the server gave out when its clock said `queued`: that
is the first reading, whatever the worker says of it. -/
def stamped (queued : UInt64) (ran : Ran) : Ran :=
  { worker := named ran.worker, readings := ordered { ran.readings with queued } }

end Metadata
