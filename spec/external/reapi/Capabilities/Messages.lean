module

public import CStyle
public import spec.external.reapi.SemVer

/-! # What a server says of itself

A client calls `GetCapabilities` first, to learn what the server supports. Here is the answer, `ServerCapabilities`, with the parts of it
that a rule of this spec or our server uses. The request says nothing but the instance name.

Left out is what a server may leave unset to say that it does not have it: compression, chunks, priorities and properties of files. Also
`max_batch_total_size_bytes`, for which unset means that there is no limit, and `deprecated_api_version`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- REAPI's `DigestFunction.Value`, as far as we use it. It numbers more of them.
const uint32_t DIGEST_FUNCTION_UNKNOWN = 0;
const uint32_t DIGEST_FUNCTION_SHA256 = 1;

-- REAPI's `SymlinkAbsolutePathStrategy.Value`: whether an action's inputs and outputs may have symlinks such as `/usr/bin/cc`.
const uint32_t SYMLINK_ABSOLUTE_PATH_UNKNOWN = 0;
const uint32_t SYMLINK_ABSOLUTE_PATH_DISALLOWED = 1;
const uint32_t SYMLINK_ABSOLUTE_PATH_ALLOWED = 2;

typedef lean struct {
  uint32_t digest_functions[];  -- all that the cache supports
  uint32_t n_digest_functions;
  bool update_enabled;          -- whether clients may upload results. In REAPI it is in `action_cache_update_capabilities`
  uint32_t symlink_absolute_path_strategy;
  int64_t max_cas_blob_size_bytes; -- the largest blob that may be uploaded, and 0 if there is no limit
} CacheCapabilities;

typedef lean struct {
  uint32_t digest_function;     -- one that it runs actions with. Older clients read only this
  bool exec_enabled;            -- whether it runs actions
  uint32_t digest_functions[];  -- all that it runs actions with. May be empty, and then it is the one above
  uint32_t n_digest_functions;
} ExecutionCapabilities;

typedef lean struct {
  CacheCapabilities cache_capabilities;
  bool has_execution_capabilities; -- whether the next field is set
  ExecutionCapabilities execution_capabilities;
  SemVer low_api_version;  -- the first version of REAPI that the server speaks
  SemVer high_api_version; -- the last one
} ServerCapabilities;
