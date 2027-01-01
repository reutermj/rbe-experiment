module

public import CStyle
public import spec.requirements.Placement
public import impl.proofs.Placement.Model

/-! Proves the properties of `spec.requirements.Placement`. The build checks these proofs: review the properties. What the
definitions compute is proved in `impl.proofs.Placement.Model`, for the search. -/

open CStyle.Ext.Api

public section

#property prop_requests_are_neither_too_small_nor_slow by decide
