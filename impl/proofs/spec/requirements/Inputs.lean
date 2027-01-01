module

public import CStyle
public import spec.requirements.Inputs

/-! Proves the properties of `spec.requirements.Inputs`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_the_most_input_directories_are_100000_to_10_million by decide
