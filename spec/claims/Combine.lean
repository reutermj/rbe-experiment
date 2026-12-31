module

public import CStyle
public import spec.model.service.Rpc
public import spec.claims.Combine.Rules

/-! What is proved of how an action that ran on several machines ended: `Combine.verdict` in `spec.claims.Combine.Rules`, from how it
ended on each machine. Each property holds for every argument: the first lines say when it is about them.

Not proved: `combine-reads` and `combine-joins` in `spec/NOT_PROVED.md`. -/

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

/-! ## How it ended on a machine -/

-- It succeeded with exit code 0, and failed with any other. It was stopped if that is its status, and broke with any other
-- status that is not `RPC_OK`. So it did just one of these.
bool prop_ended_in_one_way(ended_on e) {
  if (succeeded(e) != (e.status == RPC_OK && e.exit == 0)) return false;
  if (failed(e) != (e.status == RPC_OK && e.exit != 0)) return false;
  if (stopped(e) != (e.status == RPC_ABORTED)) return false;
  return broke(e) == (e.status != RPC_OK && e.status != RPC_ABORTED);
}

/-! ## How the action ended -/

-- If it succeeded, it did on every machine. So nothing else is cached.
bool prop_succeeds_only_on_all_machines(machines m, uint32_t machine) {
  if (!machines_valid(m) || machine >= m.n) return true;
  if (!ended_with_exit(m, 0)) return true;
  return succeeded(m.ended[machine]);
}

-- If it did not succeed, there is a machine on which it did not.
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
