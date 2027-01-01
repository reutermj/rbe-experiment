module

public import CStyle
public import spec.external.reapi.Capabilities
public import spec.model.service.Capabilities
public import impl.proofs.Rules
public meta import impl.proofs.Rules

/-! Proves that our server follows `spec.external.reapi.Capabilities`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section


#property prop_GetCapabilities_versions_are_in_order of GetCapabilities by intro e; cases e <;> decide

#property prop_GetCapabilities_knows_its_symlink_strategy of GetCapabilities by intro e; cases e <;> decide

#property prop_GetCapabilities_names_a_digest_function of GetCapabilities by intro e; cases e <;> decide

#property prop_GetCapabilities_lists_the_digest_function_that_it_names of GetCapabilities by intro e; cases e <;> c_eval
