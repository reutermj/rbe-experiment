module

public import CStyle

/-! What the server says it supports: REAPI's `GetCapabilities`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- REAPI's `DigestFunction.Value`, as far as the model names them. It numbers more of them.
const uint32_t DIGEST_FUNCTION_UNKNOWN = 0;
const uint32_t DIGEST_FUNCTION_SHA256 = 1;

-- REAPI's `SymlinkAbsolutePathStrategy.Value`.
const uint32_t SYMLINK_ABSOLUTE_PATH_UNKNOWN = 0;
const uint32_t SYMLINK_ABSOLUTE_PATH_DISALLOWED = 1;
const uint32_t SYMLINK_ABSOLUTE_PATH_ALLOWED = 2;

-- `prerelease` is left out: we never set it.
typedef struct {
  int32_t major;
  int32_t minor;
  int32_t patch;
} SemVer;

-- `update_enabled` is the one field of REAPI's `ActionCacheUpdateCapabilities`. Fields left out are
-- not set, which says that we have no such thing: compression, chunks and priorities.
typedef lean struct {
  uint32_t digest_functions[];
  uint32_t n_digest_functions;
  bool update_enabled;
  uint32_t symlink_absolute_path_strategy;
  int64_t max_cas_blob_size_bytes;
} CacheCapabilities;

-- Without `execution_capabilities`: this is a cache alone so far.
typedef lean struct {
  CacheCapabilities cache_capabilities;
  SemVer low_api_version;
  SemVer high_api_version;
} ServerCapabilities;

-- Whether version `a` is `b` or a later one.
bool semver_at_least(SemVer a, SemVer b) {
  if (a.major != b.major) return a.major > b.major;
  if (a.minor != b.minor) return a.minor > b.minor;
  return a.patch >= b.patch;
}

-- The server holds an upload in memory until it is complete, so there has to be a limit.
const int64_t MAX_CAS_BLOB_SIZE_BYTES = 1073741824;

export ServerCapabilities GetCapabilities(void) {
  ServerCapabilities response = {};
  response.cache_capabilities.digest_functions = malloc(sizeof(uint32_t) * 1);
  response.cache_capabilities.digest_functions[0] = DIGEST_FUNCTION_SHA256;
  response.cache_capabilities.n_digest_functions = 1;
  response.cache_capabilities.update_enabled = true;
  response.cache_capabilities.symlink_absolute_path_strategy = SYMLINK_ABSOLUTE_PATH_ALLOWED;
  response.cache_capabilities.max_cas_blob_size_bytes = MAX_CAS_BLOB_SIZE_BYTES;
  response.low_api_version.major = 2;
  response.high_api_version.major = 2;
  response.high_api_version.minor = 1;
  return response;
}
