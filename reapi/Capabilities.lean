module

public import CStyle
public import model.service.Capabilities

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! What REAPI requires of `GetCapabilities`. What is ours to choose is in `server.Capabilities`. -/

-- DigestFunction.Value and SymlinkAbsolutePathStrategy.Value: the numbers that REAPI gives them.
-- All other properties use the names.
bool prop_capabilities_have_their_numbers(void) {
  return DIGEST_FUNCTION_SHA256 == 1 && SYMLINK_ABSOLUTE_PATH_DISALLOWED == 1
      && SYMLINK_ABSOLUTE_PATH_ALLOWED == 2;
}

-- ServerCapabilities: "Earliest non-deprecated RE API version supported." and "Latest RE API
-- version supported."
-- So the first is not after the second.
bool prop_GetCapabilities_versions_are_in_order(void) {
  ServerCapabilities response = GetCapabilities();
  return semver_at_least(response.high_api_version, response.low_api_version);
}

-- SymlinkAbsolutePathStrategy.Value has `DISALLOWED` and `ALLOWED`. `UNKNOWN` is an "Invalid
-- value."
bool prop_GetCapabilities_knows_its_symlink_strategy(void) {
  uint32_t strategy = GetCapabilities().cache_capabilities.symlink_absolute_path_strategy;
  return strategy == SYMLINK_ABSOLUTE_PATH_DISALLOWED || strategy == SYMLINK_ABSOLUTE_PATH_ALLOWED;
}
