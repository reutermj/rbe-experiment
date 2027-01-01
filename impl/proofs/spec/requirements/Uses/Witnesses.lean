module

public import CStyle
public import spec.requirements.Uses
public meta import CStyle
import impl.proofs.spec.model.service.Cas
import impl.proofs.spec.model.service.ActionCache

/-! The witnesses of `spec.requirements.Uses`. They run the model, which takes long: here, nothing else waits for that. -/

open CStyle.Ext.Api

public section

open Lean Meta Elab Tactic in
/-- Runs the loops, as `c_eval` begins. That does not see that `Cas.read_whole` runs a loop, as it does so through `cas_server`. So here
those of our store are looked up first. -/
local elab "run_loops" : tactic => do
  let g ← getMainGoal
  let loops ← IO.mkRef ({} : NameMap Bool)
  let pre : Simp.Simproc := fun e => do
    if let some r ← CStyle.decideIte? e then return .visit r
    if let some r ← CStyle.loopStep? e then return .visit r
    let (r, m) ← (CStyle.unfoldLoop? e).run (← loops.get)
    loops.set m
    if let some r := r then return .visit r
    return .continue
  let thms ← [``pure_bind, ``Id.run_pure, ``Id.run_bind, ``can_be_read_has, ``cas_server_Read].foldlM (·.addConst ·) ({} : SimpTheorems)
  let thms ← thms.addDeclToUnfold ``Cas.read_whole
  let ctx ← Simp.mkContext { maxSteps := 1000000 } #[thms] (← getSimpCongrTheorems)
  let methods : Simp.Methods := {
    pre := pre >> Simp.preDefault #[]
    post := Simp.postDefault #[]
    dpre := Simp.dpreDefault #[]
    dpost := Simp.dpostDefault #[]
    discharge? := Simp.dischargeDefault? }
  let target ← instantiateMVars (← g.getType)
  let (r, _) ← Simp.main target ctx (methods := methods)
  if r.expr.isTrue then
    g.assign (← mkOfEqTrue (← r.getProof))
    replaceMainGoal []
  else
    replaceMainGoal [← applySimpResultToTarget g target r]

/-- Runs a witness, as `c_eval` does. -/
local macro "run_witness" : tactic => `(tactic| (run_loops; all_goals c_eval))

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.
set_option maxRecDepth 100000

#property witness_the_latest_used_stay_if_they_fit by run_witness
#property witness_FindMissingBlobs_keeps_the_blob by run_witness
#property witness_Read_keeps_the_blob by run_witness
#property witness_Write_keeps_the_blob by run_witness
#property witness_GetActionResult_keeps_the_result by run_witness
#property witness_GetActionResult_keeps_its_blobs by run_witness
#witness witness_UpdateActionResult_keeps_the_result
