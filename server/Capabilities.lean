module

public import CStyle
public import model.service.Capabilities

/-! What our server says it supports, where REAPI leaves that to us. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- ServerCapabilities: "Earliest non-deprecated RE API version supported." and "Latest RE API
-- version supported."
-- Ours are no others than 2.0 and 2.1. Of those, this server has the calls that Bazel makes.
bool prop_GetCapabilities_promises_no_other_version(void) {
  ServerCapabilities response = GetCapabilities();
  SemVer first = { .major = 2 };
  SemVer last = { .major = 2, .minor = 1 };
  return semver_at_least(response.low_api_version, first)
      && semver_at_least(last, response.high_api_version);
}

-- CacheCapabilities, `digest_functions`: "All the digest functions supported by the remote cache."
-- This one supports SHA256 and no other: a client could take a server that
-- lists one more at its word.
bool prop_GetCapabilities_lists_only_SHA256(uint32_t i) {
  CacheCapabilities cache = GetCapabilities().cache_capabilities;
  return i >= cache.n_digest_functions || cache.digest_functions[i] == DIGEST_FUNCTION_SHA256;
}

-- CacheCapabilities, `max_cas_blob_size_bytes`: "The maximum blob size that the server will accept
-- for CAS blob uploads." And "If it is 0, it means there is no limit set."
-- Bazel does not read it: it tries to upload larger blobs, and warns when that fails. That blobs of
-- up to 1 GiB have to work is our choice.
bool prop_GetCapabilities_allows_large_blobs(void) {
  int64_t limit = GetCapabilities().cache_capabilities.max_cas_blob_size_bytes;
  return limit == 0 || limit >= 1073741824;
}
