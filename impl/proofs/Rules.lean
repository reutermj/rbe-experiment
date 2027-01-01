module

public meta import Lean.Elab.Command
public import CStyle
public meta import CStyle

/-! Rules are properties about any server, such as those of `spec.external.reapi.Cas`. They are not true of every server, so `#property`
cannot prove them. This is for proving and checking that one server follows them.

- `#property p of T by tac` proves the rule `p` of the servers of type `T`: that it returns `true` for each of them, and whatever its other
  arguments are. It makes that statement itself, so nobody has to read a proof to know what is proved.
- `#property p of f by tac`, where `f` is a call and `p` a rule about its answer, such as those of `spec.external.reapi.Capabilities`,
  proves that `p` returns `true` for whatever `f` answers. `f` may also be functions, such as `our_coder`, and `p` a rule about any such,
  as in `spec.external.protobuf.Encoding`.
- `#check_rules M₁, M₂ of T₁, T₂` fails unless every `prop_` in the modules is proved of each of the types, or of each of the calls, or
  else whatever its arguments are, and unless the proofs depend on Lean's standard axioms alone: no `sorry`. -/

public section

open Lean Elab Command Meta CStyle

/-- That `f` returns `true` for all arguments. -/
meta def alwaysTrue (f : Expr) : MetaM Expr := do
  forallTelescope (← inferType f) fun args _ => do mkForallFVars args (← mkEq (mkAppN f args) (mkConst ``Bool.true))

/-- If `p` is a rule about what `server` is, that it holds of it: that `p` returns `true` for all arguments. A rule about a type of server
is a function whose first two arguments are a type and what makes that type a server. One about a call is a function whose first argument
is what the call answers, and one about functions has them as its first argument. -/
meta def ruleStatement? (p server : Name) : MetaM (Option Expr) := do
  let f ← mkConstWithLevelParams p
  let server := mkConst server
  let .forallE _ first rest _ ← inferType f | return none
  if first.isSort then
    unless (← inferType server).isSort do return none
    let .forallE _ isServer _ .instImplicit := rest | return none
    if isServer.isAppOf ``CArray then return none
    return some (← alwaysTrue (mkApp2 f server (← synthInstance (isServer.instantiate1 server))))
  else
    forallTelescope (← inferType server) fun args answer => do
      unless answer == first do return none
      return some (← mkForallFVars args (← alwaysTrue (mkApp f (mkAppN server args))))

/-- The names of the proofs that servers follow the rule `p`. The first proved is `p.holds`, which `#check_api` looks for. -/
meta def proofNames (p server : Name) : List Name := [p ++ `holds, p ++ (`holds_of).append server]

syntax (name := propertyOf) (priority := high) "#property " ident " of " ident " by " tacticSeq : command
syntax (name := checkRules) "#check_rules " ident,+ " of " ident,+ : command

@[command_elab propertyOf] meta def elabPropertyOf : CommandElab := fun stx => liftTermElabM do
  let p ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let server ← realizeGlobalConstNoOverloadWithInfo stx[3]
  let some type ← ruleStatement? p server | throwErrorAt stx[1] "`{p}` is about no server"
  let proof ← Term.withoutErrToSorry do
    let proof ← Term.elabTermEnsuringType (← `(by $(⟨stx[5]⟩):tacticSeq)) type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars proof
  let some name := (proofNames p server).find? (!(← getEnv).contains ·) | throwErrorAt stx[1] "`{p}` is proved already"
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })

/-- Why the rule `p` is not proved of `server`, if it is not. A rule that is not about servers of this kind has to be proved by
`#property p`, which says that it holds whatever its arguments are, so of any server too. -/
meta def notProved? (p server : Name) : MetaM (Option MessageData) := do
  let about ← ruleStatement? p server
  let type ← about.getDM (do alwaysTrue (← mkConstWithLevelParams p))
  let names := if about.isSome then proofNames p server else [p ++ `holds]
  let env ← getEnv
  let some proof := names.find? fun n => (env.find? n).any (·.type == type)
    | return some <| if about.isSome then m!"the rule `{p}` is not proved of `{server}`"
        else m!"the rule `{p}` is not about servers such as `{server}`, and not proved of all"
  let axioms := (← collectAxioms proof).filter (!standardAxioms.contains ·)
  return if axioms.isEmpty then none else some m!"the proof of `{p}` for `{server}` depends on {axioms.toList}"

@[command_elab checkRules] meta def elabCheckRules : CommandElab := fun stx => do
  let servers ← stx[3].getSepArgs.mapM fun t => liftCoreM (realizeGlobalConstNoOverloadWithInfo t)
  for m in stx[1].getSepArgs do
    let rules := (← checkedConsts m m.getId).filter (isCFunction (← getEnv) · "prop_")
    if rules.isEmpty then throwErrorAt m "`{m.getId}` has no rules"
    for p in rules do
      for server in servers do
        if let some problem ← liftTermElabM (notProved? p server) then throwErrorAt m problem
