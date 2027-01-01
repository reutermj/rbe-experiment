module

public import CStyle
public import spec.requirements.Workers

/-! Proves the properties of `spec.requirements.Workers`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_the_most_lost_workers_are_3 by decide
