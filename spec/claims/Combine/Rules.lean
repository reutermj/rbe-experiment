module

public import spec.external.grpc.Status

/-! What an action that ran on several machines ended with, from what it ended with on each. `impl.Combine` makes its result of that.

- If something kept it from an exit code on a machine, by itself, then that is what the action failed with: a timeout, or an error. The
  first such machine counts.
- Else, if it had an exit code other than 0 on a machine, then it has the first such.
- Else, if it was stopped on a machine, it was stopped. `impl.Pool` stops it once it failed on one machine, and then that machine says why.
  So this is what it ends with only if no machine does: whoever asked has left, or a line of a worker went away while another of its lines
  had the action.
- Else it succeeded on all, and has exit code 0.

Its result names one worker, with the times of that worker's run: the one of the machine whose status it ended with, or else of
the first machine, whose outputs it has too. -/

public section

namespace Combine

/-- How an action ended on one machine. -/
structure Ended where
  status : rpc_code
  /-- Its exit code, if `status` is `RPC_OK`. -/
  exit : UInt32

def Ended.succeeded (e : Ended) : Bool := e.status == RPC_OK && e.exit == 0

/-- It ran to its end, and failed. -/
def Ended.failed (e : Ended) : Bool := e.status == RPC_OK && e.exit != 0

/-- It was stopped, because of something elsewhere. -/
def Ended.stopped (e : Ended) : Bool := e.status == RPC_ABORTED

/-- Something kept it from an exit code that was not that it was stopped. -/
def Ended.broke (e : Ended) : Bool := e.status != RPC_OK && e.status != RPC_ABORTED

/-- What the action ended with. -/
inductive Verdict where
  /-- With the status that it had on this machine, which is not `RPC_OK`. -/
  | status (machine : Nat)
  | exited (code : UInt32)
deriving DecidableEq

def verdict (all : List Ended) : Verdict :=
  match all.findIdx? (·.broke) with
  | some machine => .status machine
  | none => match all.find? (·.failed) with
    | some e => .exited e.exit
    | none => match all.findIdx? (·.stopped) with
      | some machine => .status machine
      | none => .exited 0

/-- The machine whose worker the result names, with its times. -/
def Verdict.names : Verdict → Nat
  | .status machine => machine
  | .exited _ => 0

/-- What the result tells of a run, from what each machine tells of its own, in their order: what the machine tells that it names. -/
def told {α : Type} (all : List Ended) (each : List (Option α)) : Option α := each[(verdict all).names]?.join

end Combine
