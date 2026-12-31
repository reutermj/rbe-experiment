module

public import CStyle
public import spec.model.service.Capabilities

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! What REAPI requires of `GetCapabilities`, of a server that runs actions and of one that does
not. What is ours to choose is in `spec.requirements.Capabilities`. -/

-- DigestFunction.Value and SymlinkAbsolutePathStrategy.Value: the numbers that REAPI gives them.
-- All other properties use the names.
bool prop_capabilities_have_their_numbers(void) {
  return DIGEST_FUNCTION_UNKNOWN == 0 && DIGEST_FUNCTION_SHA256 == 1
      && SYMLINK_ABSOLUTE_PATH_DISALLOWED == 1
      && SYMLINK_ABSOLUTE_PATH_ALLOWED == 2;
}

-- ServerCapabilities: "Earliest non-deprecated RE API version supported." and "Latest RE API
-- version supported."
-- So the first is not after the second.
bool prop_GetCapabilities_versions_are_in_order(bool execution) {
  ServerCapabilities response = GetCapabilities(execution);
  return semver_at_least(response.high_api_version, response.low_api_version);
}

-- SymlinkAbsolutePathStrategy.Value has `DISALLOWED` and `ALLOWED`. `UNKNOWN` is an "Invalid
-- value."
bool prop_GetCapabilities_knows_its_symlink_strategy(bool execution) {
  uint32_t strategy = GetCapabilities(execution).cache_capabilities.symlink_absolute_path_strategy;
  return strategy == SYMLINK_ABSOLUTE_PATH_DISALLOWED || strategy == SYMLINK_ABSOLUTE_PATH_ALLOWED;
}

-- ExecutionCapabilities, `digest_function`: "It MUST be set to a value other than UNKNOWN." And
-- `digest_functions`: "If this field is set, it MUST also contain digest_function."
bool prop_GetCapabilities_names_a_digest_function(bool execution) {
  ServerCapabilities response = GetCapabilities(execution);
  if (!response.has_execution_capabilities) return true;
  ExecutionCapabilities run = response.execution_capabilities;
  if (run.digest_function == DIGEST_FUNCTION_UNKNOWN) return false;
  if (run.n_digest_functions == 0) return true;
  for (uint32_t i = 0; i < run.n_digest_functions; i += 1) {
    if (run.digest_functions[i] == run.digest_function) return true;
  }
  return false;
}
