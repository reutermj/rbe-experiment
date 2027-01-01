module

public import CStyle
public import spec.external.reapi.ActionResult

/-! The results that our model of an action cache holds. It is the one part of that model that is not C: a map, as in
`spec.model.service.BlobMap`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A map from the digests of actions to their results. -/
structure action_map where
  find : Digest → Option ActionResult

instance : Inhabited action_map := ⟨⟨fun _ => none⟩⟩

/-- A map holding no results. -/
@[expose] def action_map_empty : action_map := default

/-- Whether `m` holds a result for `d`. -/
@[expose] def action_map_has (m : action_map) (d : Digest) : Bool := (m.find d).isSome

/-- The result `m` holds for `d`, or an empty one. -/
@[expose] def action_map_get (m : action_map) (d : Digest) : ActionResult := (m.find d).getD default

/-- `m`, holding `r` for `d`. -/
@[expose] def action_map_put (m : action_map) (d : Digest) (r : ActionResult) : action_map :=
  ⟨fun x => if x = d then some r else m.find x⟩

/-- `m` without the result for `d`. -/
@[expose] def action_map_remove (m : action_map) (d : Digest) : action_map :=
  ⟨fun x => if x = d then none else m.find x⟩
