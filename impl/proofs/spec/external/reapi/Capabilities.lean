module

public import CStyle
public import spec.external.reapi.Capabilities
public import spec.model.service.Capabilities

/-! Proves that our server follows `spec.external.reapi.Capabilities`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section


#property prop_GetCapabilities_versions_are_in_order of server_options by rintro ⟨_ | _⟩ <;> decide

#property prop_GetCapabilities_knows_its_symlink_strategy of server_options by rintro ⟨_ | _⟩ <;> decide

#property prop_GetCapabilities_names_a_digest_function of server_options by rintro ⟨_ | _⟩ <;> decide

#property prop_GetCapabilities_lists_the_digest_function_that_it_names of server_options by rintro ⟨_ | _⟩ <;> c_eval
