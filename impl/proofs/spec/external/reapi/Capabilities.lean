module

public import CStyle
public import spec.external.reapi.Capabilities

/-! Proves the properties of `spec.external.reapi.Capabilities`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_GetCapabilities_versions_are_in_order by intro e; cases e <;> decide

#property prop_GetCapabilities_knows_its_symlink_strategy by intro e; cases e <;> decide

#property prop_capabilities_have_their_numbers by decide

#property prop_GetCapabilities_names_a_digest_function by intro e; cases e <;> c_eval
