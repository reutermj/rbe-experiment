module

public import CStyle
public import spec.model.service.Rpc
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

/-! ## What the properties ask of the Lean code -/

namespace Combine

def ofC (e : ended_on) : Ended := { status := e.status, exit := e.exit }

def rules (m : machines) : List Ended := m.ended.toList.map ofC

end Combine

open Combine

/-- `n` says how many machines there are. -/
def machines_valid (m : machines) : Bool := m.n.toNat == m.ended.size

/-- The action ended with this exit code. -/
def ended_with_exit (m : machines) (code : UInt32) : Bool := verdict (rules m) == .exited code

/-- The action ended with the status that it had on this machine. -/
def ended_with_status_of (m : machines) (machine : UInt32) : Bool := verdict (rules m) == .status machine.toNat

def succeeded (e : ended_on) : Bool := (ofC e).succeeded
def failed (e : ended_on) : Bool := (ofC e).failed
def stopped (e : ended_on) : Bool := (ofC e).stopped
def broke (e : ended_on) : Bool := (ofC e).broke

/-- The first machine of which something is so, or `n` if there is none. -/
def first_machine (m : machines) (which : Ended → Bool) : UInt32 :=
  (((rules m).findIdx? which).getD m.n.toNat).toUInt32

def first_that_did_not_succeed (m : machines) : UInt32 := first_machine m (!·.succeeded)
def first_that_failed (m : machines) : UInt32 := first_machine m (·.failed)

/-- The machine whose status it ended with, or `n` if it ended with an exit code, and that exit code, or 0. -/
def machine_whose_status_it_has (m : machines) : UInt32 := match verdict (rules m) with
  | .status machine => machine.toUInt32
  | .exited _ => m.n
def exit_code_it_has (m : machines) : UInt32 := match verdict (rules m) with
  | .exited code => code
  | .status _ => 0

/-- The machine whose worker the result names, with its times (`spec.claims.Metadata`). -/
def machine_it_names (m : machines) : UInt32 := (verdict (rules m)).names.toUInt32

/-- What each machine tells of its run, in their order, if it tells anything, and what one of them or the result tells. -/
abbrev runs_told := List (Option Metadata.Ran)
abbrev run_or_none := Option Metadata.Ran

def what_the_result_tells (m : machines) (each : runs_told) : run_or_none := told (rules m) each
def what_a_machine_tells (each : runs_told) (machine : UInt32) : run_or_none := each[machine.toNat]?.join
def same_run (a b : run_or_none) : Bool := a = b

/-- Two machines that each tell of a run, by different names, and whether a run is told by the second of these. -/
def two_tell : runs_told := [some { worker := "first", readings := {} }, some { worker := "second", readings := {} }]
def is_told_by_the_second (r : run_or_none) : Bool := r.any (·.worker = "second")

/-- Two machines, for examples. -/
def two_machines (first second : ended_on) : machines := { n := 2, ended := #[first, second] }

/-! ## How it ended on a machine -/

-- It succeeded with exit code 0, and failed with any other. It was stopped if that is its status, and broke with any other
-- status that is not `RPC_OK`. So it did just one of these.
bool prop_a_machine_ended_in_one_way(ended_on e) {
  if (succeeded(e) != (e.status == RPC_OK && e.exit == 0)) return false;
  if (failed(e) != (e.status == RPC_OK && e.exit != 0)) return false;
  if (stopped(e) != (e.status == RPC_ABORTED)) return false;
  return broke(e) == (e.status != RPC_OK && e.status != RPC_ABORTED);
}

/-! ## How the action ended -/

-- It ends with the status of one of its machines, or with an exit code: there is nothing else.
bool prop_it_ends_in_one_way(machines m) {
  if (!machines_valid(m)) return true;
  uint32_t machine = machine_whose_status_it_has(m);
  if (machine < m.n) return ended_with_status_of(m, machine);
  return ended_with_exit(m, exit_code_it_has(m));
}

-- If it succeeded, it did on every machine. So nothing else is cached.
bool prop_succeeds_only_on_all_machines(machines m, uint32_t machine) {
  if (!machines_valid(m) || machine >= m.n) return true;
  if (!ended_with_exit(m, 0)) return true;
  return succeeded(m.ended[machine]);
}

-- If it did not succeed, there is a machine on which it did not. `first_that_did_not_succeed` is how "there is a machine" is
-- written: the property says that it is one.
bool prop_succeeds_if_it_did_on_all_machines(machines m) {
  if (!machines_valid(m) || ended_with_exit(m, 0)) return true;
  uint32_t machine = first_that_did_not_succeed(m);
  return machine < m.n && !succeeded(m.ended[machine]);
}

-- If it ends with the status of a machine, that is no success.
bool prop_a_status_is_no_success(machines m, uint32_t machine) {
  if (!machines_valid(m) || !ended_with_status_of(m, machine)) return true;
  return machine < m.n && m.ended[machine].status != RPC_OK;
}

-- That it was stopped is what it ends with only if on all others it succeeded or was stopped too: what a machine failed
-- with by itself is not hidden by another that was stopped for it.
bool prop_stopped_only_if_nothing_else(machines m, uint32_t machine, uint32_t other) {
  if (!machines_valid(m) || machine >= m.n || other >= m.n) return true;
  if (!ended_with_status_of(m, machine) || !stopped(m.ended[machine])) return true;
  return succeeded(m.ended[other]) || stopped(m.ended[other]);
}

-- Any other status is that of the first machine that has one.
bool prop_an_error_is_the_first(machines m, uint32_t machine, uint32_t earlier) {
  if (!machines_valid(m) || machine >= m.n || earlier >= machine) return true;
  if (!ended_with_status_of(m, machine) || stopped(m.ended[machine])) return true;
  return !broke(m.ended[earlier]);
}

-- If it ends with an exit code, nothing kept it from one on any machine.
bool prop_an_exit_code_means_no_error(machines m, uint32_t code, uint32_t machine) {
  if (!machines_valid(m) || machine >= m.n || !ended_with_exit(m, code)) return true;
  return !broke(m.ended[machine]);
}

-- An exit code that is not 0 is that of the first machine on which it failed.
bool prop_an_exit_code_is_the_first_failure(machines m, uint32_t code, uint32_t earlier) {
  if (!machines_valid(m) || code == 0 || !ended_with_exit(m, code)) return true;
  uint32_t machine = first_that_failed(m);
  if (machine >= m.n || !failed(m.ended[machine]) || m.ended[machine].exit != code) return false;
  return earlier >= machine || !failed(m.ended[earlier]);
}

/-! ## Whose worker and times the result has -/

-- A result names one worker, and has the times of that worker's run. For an action on several machines it is the worker of
-- the machine whose status the action ended with, as the rest of the result is that machine's then. Else it is the first
-- machine's, as the outputs are that are not joined.
bool prop_it_names_the_machine_of_its_status_or_the_first(machines m) {
  if (!machines_valid(m)) return true;
  uint32_t machine = machine_whose_status_it_has(m);
  if (machine < m.n) return machine_it_names(m) == machine;
  return machine_it_names(m) == 0;
}

-- What the result tells of a run is what that machine tells of its own, and nothing if that machine tells nothing. `each` is
-- what the machines tell, whatever it is.
bool prop_it_tells_what_the_machine_that_it_names_tells(machines m, runs_told each) {
  if (!machines_valid(m)) return true;
  return same_run(what_the_result_tells(m, each), what_a_machine_tells(each, machine_it_names(m)));
}

-- An action that ends with the timeout of its second machine tells what that machine tells.
bool witness_a_timeout_tells_of_its_machine(void) {
  ended_on stopped = { .status = RPC_ABORTED };
  ended_on late = { .status = RPC_DEADLINE_EXCEEDED };
  machines m = two_machines(stopped, late);
  if (!machines_valid(m) || !is_told_by_the_second(what_a_machine_tells(two_tell, 1))) return false;
  return is_told_by_the_second(what_the_result_tells(m, two_tell));
}

/-! ## Examples -/

-- An exit code is not hidden by a machine that was stopped for it.
bool witness_a_failure_is_not_hidden(void) {
  ended_on stopped = { .status = RPC_ABORTED };
  ended_on failed = { .status = RPC_OK, .exit = 3 };
  machines m = two_machines(stopped, failed);
  return machines_valid(m) && ended_with_exit(m, 3) && !ended_with_status_of(m, 0);
}

-- Nor is a timeout: it is what the action ended with.
bool witness_a_timeout_is_what_it_ended_with(void) {
  ended_on stopped = { .status = RPC_ABORTED };
  ended_on late = { .status = RPC_DEADLINE_EXCEEDED };
  machines m = two_machines(stopped, late);
  return machines_valid(m) && ended_with_status_of(m, 1) && machine_whose_status_it_has(m) == 1 && machine_it_names(m) == 1;
}

-- If it succeeds on both, it succeeded, and if it was stopped on both, it was stopped.
bool witness_both_the_same(void) {
  ended_on fine = { .status = RPC_OK };
  ended_on stopped = { .status = RPC_ABORTED };
  if (!machines_valid(two_machines(fine, fine)) || !ended_with_exit(two_machines(fine, fine), 0)) return false;
  return ended_with_status_of(two_machines(stopped, stopped), 0);
}
