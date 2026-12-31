module

public import CStyle
public import model.service.Capabilities

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- ServerCapabilities: "Earliest non-deprecated RE API version supported." and "Latest RE API
-- version supported."
-- So the first is not after the second.
bool prop_GetCapabilities_versions_are_in_order(void) {
  ServerCapabilities response = GetCapabilities();
  return semver_at_least(response.high_api_version, response.low_api_version);
}

-- And they are no others than 2.0 and 2.1. Of those, this server has the calls that Bazel makes.
bool prop_GetCapabilities_promises_no_other_version(void) {
  ServerCapabilities response = GetCapabilities();
  SemVer first = { .major = 2 };
  SemVer last = { .major = 2, .minor = 1 };
  return semver_at_least(response.low_api_version, first)
      && semver_at_least(last, response.high_api_version);
}

-- CacheCapabilities, `digest_functions`: "All the digest functions supported by the remote cache."
-- This one supports SHA256, whose number is 1, and no other: a client could take a server that
-- lists one more at its word.
bool prop_GetCapabilities_lists_only_SHA256(uint32_t i) {
  CacheCapabilities cache = GetCapabilities().cache_capabilities;
  return i >= cache.n_digest_functions || cache.digest_functions[i] == 1;
}

-- SymlinkAbsolutePathStrategy.Value has `DISALLOWED`, 1, and `ALLOWED`, 2. `UNKNOWN`, 0, is an
-- "Invalid value."
bool prop_GetCapabilities_knows_its_symlink_strategy(void) {
  uint32_t strategy = GetCapabilities().cache_capabilities.symlink_absolute_path_strategy;
  return strategy == 1 || strategy == 2;
}

/-! ## What the helpers mean -/

-- Versions compare by their major numbers, then the minor ones, then the patches.
bool prop_semver_at_least_compares_in_order(SemVer a, SemVer b) {
  bool patch = a.patch >= b.patch;
  bool minor = a.minor > b.minor || (a.minor == b.minor && patch);
  return semver_at_least(a, b) == (a.major > b.major || (a.major == b.major && minor));
}
