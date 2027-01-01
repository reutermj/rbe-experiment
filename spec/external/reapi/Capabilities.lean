module

public import CStyle
public import spec.external.reapi.Capabilities.Server

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! # REAPI's rules for GetCapabilities

What REAPI requires of what every server says of itself. What a server is, is in `Capabilities/Server.lean`. In all that follows, `server`
is any server. -/

-- The first version that a server speaks is not after the last one.
--
-- REAPI, ServerCapabilities: "Earliest non-deprecated RE API version supported." and "Latest RE API version supported."
bool prop_GetCapabilities_versions_are_in_order(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  return SemVer.is_at_least(response.high_api_version, response.low_api_version);
}

-- A server says whether it allows symlinks to absolute paths: `DISALLOWED` or `ALLOWED`, and nothing else.
--
-- REAPI, SymlinkAbsolutePathStrategy.Value, has no others. `UNKNOWN` is an "Invalid value."
bool prop_GetCapabilities_knows_its_symlink_strategy(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  uint32_t strategy = response.cache_capabilities.symlink_absolute_path_strategy;
  return strategy == SYMLINK_ABSOLUTE_PATH_DISALLOWED || strategy == SYMLINK_ABSOLUTE_PATH_ALLOWED;
}

-- A server that says something of execution names a digest function for it.
--
-- REAPI, ExecutionCapabilities, `digest_function`: "It MUST be set to a value other than UNKNOWN."
bool prop_GetCapabilities_names_a_digest_function(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  if (!response.has_execution_capabilities) return true;
  return response.execution_capabilities.digest_function != DIGEST_FUNCTION_UNKNOWN;
}

namespace Capabilities

-- Whether a list of `n` digest functions has one of them.
bool lists_function(const uint32_t digest_functions[], uint32_t n, uint32_t digest_function) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (digest_functions[i] == digest_function) return true;
  }
  return false;
}

end Capabilities

-- If the server also gives a list of digest functions for execution, the one that it names is in the list.
--
-- REAPI, ExecutionCapabilities, `digest_functions`: "If this field is set, it MUST also contain digest_function."
bool prop_GetCapabilities_lists_the_digest_function_that_it_names(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  ExecutionCapabilities run = response.execution_capabilities;
  if (!response.has_execution_capabilities || run.n_digest_functions == 0) return true;
  return Capabilities.lists_function(run.digest_functions, run.n_digest_functions, run.digest_function);
}
