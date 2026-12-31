module

public import CStyle
public import reapi.Capabilities

/-! Proves the properties of `reapi.Capabilities`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

#property prop_GetCapabilities_versions_are_in_order by decide

#property prop_GetCapabilities_knows_its_symlink_strategy by decide

#property prop_capabilities_have_their_numbers by decide
