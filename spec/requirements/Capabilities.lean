module

public import CStyle
public import spec.external.reapi.Capabilities
public import spec.model.service.Capabilities

/-! # Our rules for GetCapabilities

What our server says of itself, where REAPI leaves that to us. `server` is any server. What Bazel needs to read there is in
`spec.external.bazel.Capabilities`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- A server does not say that it speaks a version before 2.0 or after 2.1.
--
-- Why: our choice. REAPI, ServerCapabilities: "Earliest non-deprecated RE API version supported." and "Latest RE API version supported." Of
-- these two versions, our server has the calls that Bazel makes, and nothing that came later.
bool prop_GetCapabilities_promises_no_other_version(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  SemVer first = { .major = 2 };
  SemVer last = { .major = 2, .minor = 1 };
  return SemVer.is_at_least(response.low_api_version, first)
      && SemVer.is_at_least(last, response.high_api_version);
}

-- The cache supports no digest function but SHA256. `i` is any place in the list of them.
--
-- Why: our choice. A client may believe a server that lists one more. REAPI, CacheCapabilities, `digest_functions`: "All the digest
-- functions supported by the remote cache."
--
-- Not covered: that it lists SHA256. Bazel needs that: see `prop_bazel_finds_its_digest_function`.
bool prop_GetCapabilities_lists_only_SHA256(capabilities_server server, uint32_t i) {
  ServerCapabilities response = GetCapabilities(&server);
  CacheCapabilities cache = response.cache_capabilities;
  return i >= cache.n_digest_functions || cache.digest_functions[i] == DIGEST_FUNCTION_SHA256;
}

-- Blobs of up to 1 GiB may be uploaded.
--
-- Why: our choice. Bazel does not read the limit: it tries to upload larger blobs, and warns when that fails. REAPI, CacheCapabilities,
-- `max_cas_blob_size_bytes`: "The maximum blob size that the server will accept for CAS blob uploads." And "If it is 0, it means there is
-- no limit set."
bool prop_GetCapabilities_allows_large_blobs(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  int64_t limit = response.cache_capabilities.max_cas_blob_size_bytes;
  return limit == 0 || limit >= 1073741824;
}

-- If the server says something of execution, it runs actions with SHA256 and no other digest function. `i` is any place in the list.
--
-- Why: our choice, as for the cache. REAPI, ExecutionCapabilities, `digest_functions`: "All the digest functions supported by the remote
-- execution system."
bool prop_GetCapabilities_runs_only_with_SHA256(capabilities_server server, uint32_t i) {
  ServerCapabilities response = GetCapabilities(&server);
  if (!response.has_execution_capabilities) return true;
  ExecutionCapabilities run = response.execution_capabilities;
  return run.digest_function == DIGEST_FUNCTION_SHA256
      && (i >= run.n_digest_functions || run.digest_functions[i] == DIGEST_FUNCTION_SHA256);
}

-- Our server says that it runs actions if it was started to run them, and otherwise it does not. `execution` is whether it was.
--
-- This is about our server alone, as no other knows what ours was started for. REAPI, ExecutionCapabilities, `exec_enabled`: "Whether
-- remote execution is enabled for the particular server/instance."
bool prop_GetCapabilities_says_if_it_runs_actions(bool execution) {
  ServerCapabilities response = Capabilities.GetCapabilities(execution);
  bool enabled = response.has_execution_capabilities
      && response.execution_capabilities.exec_enabled;
  return enabled == execution;
}
