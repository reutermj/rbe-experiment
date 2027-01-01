module

public import CStyle
public import spec.external.reapi.Capabilities.Messages

/-! What our server says it supports: REAPI's `GetCapabilities`. Its messages are in `spec.external.reapi.Capabilities.Messages`. Fields
left out there are not set. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The server holds an upload in memory until it is complete, so there has to be a limit.
const int64_t MAX_CAS_BLOB_SIZE_BYTES = 1073741824;

-- `execution` is whether the server was started to run actions, too, and not as a cache alone.
export ServerCapabilities GetCapabilities(bool execution) {
  ServerCapabilities response = {};
  response.cache_capabilities.digest_functions = malloc(sizeof(uint32_t) * 1);
  response.cache_capabilities.digest_functions[0] = DIGEST_FUNCTION_SHA256;
  response.cache_capabilities.n_digest_functions = 1;
  response.cache_capabilities.update_enabled = true;
  response.cache_capabilities.symlink_absolute_path_strategy = SYMLINK_ABSOLUTE_PATH_ALLOWED;
  response.cache_capabilities.max_cas_blob_size_bytes = MAX_CAS_BLOB_SIZE_BYTES;
  if (execution) {
    response.has_execution_capabilities = true;
    response.execution_capabilities.digest_function = DIGEST_FUNCTION_SHA256;
    response.execution_capabilities.exec_enabled = true;
    response.execution_capabilities.digest_functions = malloc(sizeof(uint32_t) * 1);
    response.execution_capabilities.digest_functions[0] = DIGEST_FUNCTION_SHA256;
    response.execution_capabilities.n_digest_functions = 1;
  }
  response.low_api_version.major = 2;
  response.high_api_version.major = 2;
  response.high_api_version.minor = 1;
  return response;
}
