module

public import CStyle
public import spec.requirements.Operations

/-! Proves the properties of `spec.requirements.Operations`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_WaitExecution_knows_no_operation by decide
