module

public import CStyle
public import spec.external.grpc.Status
public import spec.claims.Combine.Rules
public import spec.claims.Metadata.Rules

/-! What is proved of how an action that ran on several machines ended: `Combine.verdict` in `spec.claims.Combine.Rules`, from how it
ended on each machine. Each property holds for every argument: the first lines say when it is about them.

Not proved: that `impl.Combine` reads how the action ended, and what each machine tells of its run, from the results of the
machines, and that the logs and what a test left are those of all machines. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- How an action ended on one machine: with an exit code, if `status` is `RPC_OK`.
typedef struct {
  rpc_code status;
  uint32_t exit;
} ended_on;

-- How it ended on each of its machines, in their order.
typedef lean struct {
  uint32_t n;
  ended_on ended[];
} machines;

/-- Something that is so of how an action ended on a machine, or not: any such. -/
abbrev way_to_end := Combine.Ended → Bool

/-- What each machine tells of its run, in their order, if it tells anything, and what one of them or the result tells. -/
abbrev runs_told := List (Option Metadata.Ran)
abbrev run_or_none := Option Metadata.Ran

namespace Combine

/-! ## What the properties ask of the Lean code -/

def ofC (e : ended_on) : Ended := { status := e.status, exit := e.exit }

def rules (m : machines) : List Ended := m.ended.toList.map ofC

/-- Whether `n` says how many machines there are. -/
def is_valid (m : machines) : Bool := m.n.toNat == m.ended.size

/-- Whether the action ended with this exit code. -/
def ended_with_exit (m : machines) (code : UInt32) : Bool := verdict (rules m) == .exited code

/-- Whether the action ended with the status that it had on this machine. -/
def ended_with_status_of (m : machines) (machine : UInt32) : Bool := verdict (rules m) == .status machine.toNat

/-- How it ended on one machine. It succeeded with exit code 0, and failed with any other. It was stopped if its status is
`RPC_ABORTED`, and broke with any other status that is not `RPC_OK`. So exactly one of the four is so. -/
def succeeded (e : ended_on) : Bool := (ofC e).succeeded
def failed (e : ended_on) : Bool := (ofC e).failed
def stopped (e : ended_on) : Bool := (ofC e).stopped
def broke (e : ended_on) : Bool := (ofC e).broke

/-- Whether that is so of one machine. -/
def is_so (which : way_to_end) (e : ended_on) : Bool := which (ofC e)

/-- The first machine of which something is so, or `n` if there is none: `prop_first_machine_is_the_first_of_which_something_is_so` says
what that means. -/
def first_machine (m : machines) (which : way_to_end) : UInt32 :=
  (((rules m).findIdx? which).getD m.n.toNat).toUInt32

def first_that_broke (m : machines) : UInt32 := first_machine m (·.broke)
def first_that_failed (m : machines) : UInt32 := first_machine m (·.failed)
def first_that_was_stopped (m : machines) : UInt32 := first_machine m (·.stopped)

/-- The machine whose status it ended with, or `n` if it ended with an exit code, and that exit code, or 0. -/
def machine_whose_status_it_has (m : machines) : UInt32 := match verdict (rules m) with
  | .status machine => machine.toUInt32
  | .exited _ => m.n
def exit_code_it_has (m : machines) : UInt32 := match verdict (rules m) with
  | .exited code => code
  | .status _ => 0

/-- The machine whose worker the result names, with its times (`spec.claims.Metadata`). -/
def machine_it_names (m : machines) : UInt32 := (verdict (rules m)).names.toUInt32

def what_result_tells (m : machines) (each : runs_told) : run_or_none := told (rules m) each
def what_machine_tells (each : runs_told) (machine : UInt32) : run_or_none := each[machine.toNat]?.join
def is_same_run (a b : run_or_none) : Bool := a = b

/-- Two machines that each tell of a run, by different names, and whether a run is told by the second of these. -/
def two_tell : runs_told := [some { worker := "first", readings := {} }, some { worker := "second", readings := {} }]
def is_told_by_second (r : run_or_none) : Bool := r.any (·.worker = "second")

/-- Two machines, for examples. -/
def two_machines (first second : ended_on) : machines := { n := 2, ended := #[first, second] }

end Combine

open Combine

/-! ## How the action ended -/

-- `first_machine` is the first machine of which something is so: it is so of that machine, and of none before it. If it is so of none,
-- `first_machine` is `n`. `machine` is any machine.
--
-- `first_that_broke`, `first_that_failed` and `first_that_was_stopped` are this, of `broke`, `failed` and `stopped`.
bool prop_first_machine_is_the_first_of_which_something_is_so(machines m, way_to_end which, uint32_t machine) {
  if (!is_valid(m) || machine >= m.n) return true;
  uint32_t first = first_machine(m, which);
  if (first > m.n) return false;
  if (first < m.n && !is_so(which, m.ended[first])) return false;
  return machine >= first || !is_so(which, m.ended[machine]);
}

-- It ends with the status of one of its machines, or with an exit code: there is nothing else.
bool prop_an_action_ends_with_the_status_of_a_machine_or_an_exit_code(machines m) {
  if (!is_valid(m)) return true;
  uint32_t machine = machine_whose_status_it_has(m);
  if (machine < m.n) return ended_with_status_of(m, machine);
  return ended_with_exit(m, exit_code_it_has(m));
}

-- If the action broke on a machine, which is a timeout or an error, it ends with the status that it has there. If it broke on several,
-- the first of them decides.
--
-- Why: our choice. That an action timed out, or could not be run, says more than an exit code that another machine has because of it.
bool prop_an_action_ends_as_the_first_machine_that_broke(machines m) {
  if (!is_valid(m) || first_that_broke(m) >= m.n) return true;
  return ended_with_status_of(m, first_that_broke(m));
}

-- If it broke on none and failed on a machine, it ends with the exit code that it has there. If it failed on several, the first of them
-- decides.
--
-- Why: our choice. What a machine failed with by itself is not hidden by another that was stopped for it.
bool prop_an_action_that_broke_nowhere_ends_as_the_first_machine_that_failed(machines m) {
  if (!is_valid(m) || first_that_broke(m) < m.n || first_that_failed(m) >= m.n) return true;
  return ended_with_exit(m, m.ended[first_that_failed(m)].exit);
}

-- If it neither broke nor failed, but was stopped on a machine, it ends with the status of a machine on which it was stopped.
--
-- Not covered: which of them, if there are several.
bool prop_an_action_that_neither_broke_nor_failed_ends_as_a_machine_that_was_stopped(machines m) {
  if (!is_valid(m) || first_that_broke(m) < m.n || first_that_failed(m) < m.n || first_that_was_stopped(m) >= m.n) return true;
  uint32_t machine = machine_whose_status_it_has(m);
  return machine < m.n && ended_with_status_of(m, machine) && stopped(m.ended[machine]);
}

-- It ends with exit code 0 if it succeeded on every machine. If it did not succeed on one, one of the three properties above says what it
-- ends with, and that is not exit code 0.
--
-- Why: only an action that succeeds is cached, and it has all its outputs only if every machine did its part.
bool prop_an_action_succeeds_if_it_did_on_every_machine(machines m) {
  if (!is_valid(m) || first_that_broke(m) < m.n || first_that_failed(m) < m.n || first_that_was_stopped(m) < m.n) return true;
  return ended_with_exit(m, 0);
}

/-! ## Whose worker and times the result has -/

-- A result names one worker, and has the times of that worker's run. If the action ended with the status of a machine, that is the worker
-- of that machine. If it ended with an exit code, it is the worker of the first machine.
--
-- Why: the rest of the result is from the same machine then. Outputs that are not joined are those of the first machine.
bool prop_a_result_names_the_machine_of_its_status_or_the_first(machines m) {
  if (!is_valid(m)) return true;
  uint32_t machine = machine_whose_status_it_has(m);
  if (machine < m.n) return machine_it_names(m) == machine;
  return machine_it_names(m) == 0;
}

-- What the result tells of a run is what the machine that it names tells of its own, and nothing if that machine tells nothing. `each`
-- is what the machines tell, whatever it is.
bool prop_a_result_tells_what_the_machine_that_it_names_tells(machines m, runs_told each) {
  if (!is_valid(m)) return true;
  return is_same_run(what_result_tells(m, each), what_machine_tells(each, machine_it_names(m)));
}

-- An action that ends with the timeout of its second machine tells what that machine tells.
bool witness_a_timeout_tells_of_its_machine(void) {
  ended_on stopped = { .status = RPC_ABORTED };
  ended_on late = { .status = RPC_DEADLINE_EXCEEDED };
  machines m = two_machines(stopped, late);
  if (!is_valid(m) || !is_told_by_second(what_machine_tells(two_tell, 1))) return false;
  return is_told_by_second(what_result_tells(m, two_tell));
}

/-! ## Examples -/

-- An exit code is not hidden by a machine that was stopped for it.
bool witness_a_failure_is_not_hidden(void) {
  ended_on stopped = { .status = RPC_ABORTED };
  ended_on failed = { .status = RPC_OK, .exit = 3 };
  machines m = two_machines(stopped, failed);
  return is_valid(m) && ended_with_exit(m, 3) && !ended_with_status_of(m, 0);
}

-- Nor is a timeout: it is what the action ended with.
bool witness_a_timeout_is_what_it_ended_with(void) {
  ended_on stopped = { .status = RPC_ABORTED };
  ended_on late = { .status = RPC_DEADLINE_EXCEEDED };
  machines m = two_machines(stopped, late);
  return is_valid(m) && ended_with_status_of(m, 1) && machine_whose_status_it_has(m) == 1 && machine_it_names(m) == 1;
}

-- If it succeeds on both, it succeeded, and if it was stopped on both, it was stopped.
bool witness_both_the_same(void) {
  ended_on fine = { .status = RPC_OK };
  ended_on stopped = { .status = RPC_ABORTED };
  if (!is_valid(two_machines(fine, fine)) || !ended_with_exit(two_machines(fine, fine), 0)) return false;
  return ended_with_status_of(two_machines(stopped, stopped), 0);
}
