module

public import CStyle
public import spec.external.reapi.Capabilities

/-! # Bazel's rules for GetCapabilities

What Bazel needs a server to say of itself, beyond what REAPI requires. `server` is any server.

Bazel's source decides, below `src/main/java/com/google/devtools/build/lib/remote/`, for each version that we support:

| Bazel | read at                |
|-------|------------------------|
| 9     | 9.0.0, 9.3.3 and 9.4.0 |
| 10    | 10.0.0rc5              |

A rule here is about every one of them: `major` is any version of Bazel. To support another one, read its source, and add it to
`Bazel.is_supported` and `Bazel.client_of`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Versions

Bazel and the server each say from which version of REAPI on they speak it, and up to which. Bazel uses the highest that both speak. -/

-- What a version of Bazel says of REAPI, as far as others may come to say something else.
typedef struct {
  SemVer low;          -- the REAPI versions it speaks: `low` and `high` in ApiVersion.java
  SemVer high;
  SemVer output_paths; -- from which one it uses `output_paths`: RemoteExecutionService.java
} bazel_client;

namespace Bazel

-- Whether we support this major version of Bazel.
bool is_supported(uint32_t major) {
  return major == 9 || major == 10;
}

-- What each supported version of Bazel says. Both say the same today.
bazel_client client_of(uint32_t major) {
  bazel_client client = {};
  if (major == 9) {
    client.low.major = 2;
    client.high.major = 2;
    client.high.minor = 11;
    client.output_paths.major = 2;
    client.output_paths.minor = 1;
  } else if (major == 10) {
    client.low.major = 2;
    client.high.major = 2;
    client.high.minor = 11;
    client.output_paths.major = 2;
    client.output_paths.minor = 1;
  }
  return client;
}

-- Finds the highest version that a client and a server both speak. False if there is none.
--
-- ClientApiVersion.java, `highestSupportedVersion`.
bool common_version(bazel_client client, ServerCapabilities server, SemVer *version) {
  SemVer low = SemVer.is_at_least(client.low, server.low_api_version)
      ? client.low : server.low_api_version;
  SemVer high = SemVer.is_at_least(client.high, server.high_api_version)
      ? server.high_api_version : client.high;
  if (!SemVer.is_at_least(high, low)) return false;
  *version = high;
  return true;
}

-- Whether a client and a server both speak version `v`.
bool both_speak(bazel_client client, ServerCapabilities server, SemVer v) {
  return SemVer.is_at_least(v, client.low) && SemVer.is_at_least(client.high, v)
      && SemVer.is_at_least(v, server.low_api_version) && SemVer.is_at_least(server.high_api_version, v);
}

end Bazel

-- We support Bazel 9 and 10, so the rules here say something about both.
bool witness_bazel_9_and_10_are_supported(void) {
  return Bazel.is_supported(9) && Bazel.is_supported(10);
}

-- The next two are about `Bazel.common_version` alone, for any client and any server.
--
-- 1. The version that it finds is one that both speak.
bool prop_bazel_common_version_is_spoken_by_both(bazel_client client, ServerCapabilities server) {
  SemVer version = {};
  if (!Bazel.common_version(client, server, &version)) return true;
  return Bazel.both_speak(client, server, version);
}

-- 2. If both speak a version, `v`, then it finds one, which is `v` or a later one.
bool prop_bazel_common_version_is_the_highest(bazel_client client, ServerCapabilities server,
    SemVer v) {
  if (!Bazel.both_speak(client, server, v)) return true;
  SemVer version = {};
  return Bazel.common_version(client, server, &version) && SemVer.is_at_least(version, v);
}

-- Example: Bazel 9 and a server for 2.5 to 3.0 agree on 2.11, and with one for 2.5 to 2.7 on 2.7. It has nothing in common with one from
-- 2.12 on, or up to 1.9.
bool witness_bazel_agrees_on_a_version_or_not(void) {
  ServerCapabilities server = {};
  server.low_api_version.major = 2;
  server.low_api_version.minor = 5;
  server.high_api_version.major = 3;
  SemVer version = {};
  if (!Bazel.common_version(Bazel.client_of(9), server, &version)) return false;
  if (version.major != 2 || version.minor != 11) return false;
  server.low_api_version.minor = 12;
  if (Bazel.common_version(Bazel.client_of(9), server, &version)) return false;
  server.low_api_version.minor = 5;
  server.high_api_version.major = 2;
  server.high_api_version.minor = 7;
  if (!Bazel.common_version(Bazel.client_of(9), server, &version)) return false;
  if (version.major != 2 || version.minor != 7) return false;
  server.low_api_version.major = 1;
  server.high_api_version.major = 1;
  server.high_api_version.minor = 9;
  return !Bazel.common_version(Bazel.client_of(9), server, &version);
}

-- Every supported Bazel speaks a version of REAPI that the server speaks, too.
--
-- Why: without one, Bazel does not use the server at all. ClientApiVersion.java, `checkServerSupportedVersions`: "The client supported API
-- versions, %s to %s, is not supported by the server, %s to %s."
bool prop_bazel_shares_a_version(capabilities_server server, uint32_t major) {
  ServerCapabilities response = GetCapabilities(&server);
  if (!Bazel.is_supported(major)) return true;
  SemVer version = {};
  return Bazel.common_version(Bazel.client_of(major), response, &version);
}

-- The version that they use is one for which Bazel names the outputs of an action in the field `output_paths`.
--
-- Why: with an older one, Bazel uses fields that REAPI has deprecated. The action then has another digest, so that nothing cached under the
-- usual one is found. ApiVersion.java, `twoPointOne`: "The version of the Remote Execution API that starts supporting the
-- Command.output_paths and ActionResult.output_symlinks fields."
bool prop_bazel_uses_output_paths(capabilities_server server, uint32_t major) {
  ServerCapabilities response = GetCapabilities(&server);
  if (!Bazel.is_supported(major)) return true;
  bazel_client client = Bazel.client_of(major);
  SemVer version = {};
  if (!Bazel.common_version(client, response, &version)) return false;
  return SemVer.is_at_least(version, client.output_paths);
}

/-! ## The cache -/

-- The cache supports SHA256.
--
-- Why: that is Bazel's hash function unless `--digest_function` says otherwise. RemoteServerCapabilities.java,
-- `checkClientServerCompatibility`: "Cannot use hash function %s with remote cache."
bool prop_bazel_finds_its_digest_function(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  CacheCapabilities cache = response.cache_capabilities;
  return Capabilities.lists_function(cache.digest_functions, cache.n_digest_functions, DIGEST_FUNCTION_SHA256);
}

-- Clients may upload results.
--
-- Why: `--remote_upload_local_results` is set unless the user turns it off, so every build would warn, and leave the cache empty.
-- RemoteServerCapabilities.java, `checkClientServerCompatibility`: "--remote_upload_local_results is set, but the remote cache does not
-- support uploading action results"
bool prop_bazel_may_upload_results(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  return response.cache_capabilities.update_enabled;
}

-- Symlinks to absolute paths are allowed.
--
-- Why: otherwise Bazel fails to upload a result that has such a link which leads nowhere. Bazel uploads what the others lead to in their
-- place. UploadManifest.java, `checkAbsoluteSymlinkAllowed`: "Spawn output %s is an absolute symbolic link to %s, which is not allowed by
-- the remote cache"
bool prop_bazel_may_upload_absolute_symlinks(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  return response.cache_capabilities.symlink_absolute_path_strategy == SYMLINK_ABSOLUTE_PATH_ALLOWED;
}

/-! ## Execution -/

namespace Bazel

-- Whether `--remote_executor` works with a server that answers this.
--
-- RemoteServerCapabilities.java, `checkClientServerCompatibility`: "Remote execution is not supported by the remote server, or the current
-- account is not authorized to use remote execution." And "Cannot use hash function %s with remote execution."
bool may_execute(ServerCapabilities response) {
  ExecutionCapabilities run = response.execution_capabilities;
  if (!response.has_execution_capabilities || !run.exec_enabled) return false;
  if (run.n_digest_functions == 0) return run.digest_function == DIGEST_FUNCTION_SHA256;
  return Capabilities.lists_function(run.digest_functions, run.n_digest_functions, DIGEST_FUNCTION_SHA256);
}

end Bazel

-- If a server says that it runs actions, then Bazel can use it for that.
--
-- Not covered: whether it says so. Ours does if it was started to run actions: see `prop_GetCapabilities_says_if_it_runs_actions`.
bool prop_bazel_may_execute(capabilities_server server) {
  ServerCapabilities response = GetCapabilities(&server);
  if (!response.has_execution_capabilities || !response.execution_capabilities.exec_enabled) return true;
  return Bazel.may_execute(response);
}
