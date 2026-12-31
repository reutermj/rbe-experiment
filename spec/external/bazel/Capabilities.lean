module

public import CStyle
public import spec.model.service.Capabilities

/-! What Bazel needs `GetCapabilities` to say, beyond what REAPI requires of it. Bazel's source
decides, below `src/main/java/com/google/devtools/build/lib/remote/`, for each version we support:

| Bazel | read at                |
|-------|------------------------|
| 9     | 9.0.0, 9.3.3 and 9.4.0 |
| 10    | 10.0.0rc5              |

A property here holds for every one of them. To support another version, read its source, and add it
to `bazel_supported` and `bazel_client_of`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What differs, or may come to differ, between versions of Bazel.
typedef struct {
  SemVer low;          -- the REAPI versions it speaks: `low` and `high` in ApiVersion.java
  SemVer high;
  SemVer output_paths; -- from which one it uses `output_paths`: RemoteExecutionService.java
} bazel_client;

-- Whether we support this major version.
bool bazel_supported(uint32_t major) {
  return major == 9 || major == 10;
}

bazel_client bazel_client_of(uint32_t major) {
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

-- ClientApiVersion.java, `highestSupportedVersion`: the highest version both sides speak. False if
-- there is none.
bool bazel_common_version(bazel_client client, ServerCapabilities server, SemVer *version) {
  SemVer low = semver_at_least(client.low, server.low_api_version)
      ? client.low : server.low_api_version;
  SemVer high = semver_at_least(client.high, server.high_api_version)
      ? server.high_api_version : client.high;
  if (!semver_at_least(high, low)) return false;
  *version = high;
  return true;
}

-- ClientApiVersion.java, `checkServerSupportedVersions`: "The client supported API versions, %s to
-- %s, is not supported by the server, %s to %s."
-- Without a common version, Bazel does not use the cache.
bool prop_bazel_shares_a_version(bool execution, uint32_t major) {
  if (!bazel_supported(major)) return true;
  SemVer version = {};
  return bazel_common_version(bazel_client_of(major), GetCapabilities(execution), &version);
}

-- We support Bazel 9 and 10, and the properties here say something about both.
bool witness_bazel_9_and_10_are_supported(void) {
  return bazel_supported(9) && bazel_supported(10);
}

-- ApiVersion.java, `twoPointOne`: "The version of the Remote Execution API that starts supporting
-- the Command.output_paths and ActionResult.output_symlinks fields."
-- With an older version, Bazel names an action's outputs in fields that REAPI has deprecated. The
-- action then has another digest, so that nothing cached under the usual one is found.
bool prop_bazel_uses_output_paths(bool execution, uint32_t major) {
  if (!bazel_supported(major)) return true;
  bazel_client client = bazel_client_of(major);
  SemVer version = {};
  if (!bazel_common_version(client, GetCapabilities(execution), &version)) return false;
  return semver_at_least(version, client.output_paths);
}

-- RemoteServerCapabilities.java, `checkClientServerCompatibility`: "Cannot use hash function %s
-- with remote cache."
-- The hash function is SHA256 unless `--digest_function` says otherwise.
bool prop_bazel_finds_its_digest_function(bool execution) {
  CacheCapabilities cache = GetCapabilities(execution).cache_capabilities;
  for (uint32_t i = 0; i < cache.n_digest_functions; i += 1) {
    if (cache.digest_functions[i] == DIGEST_FUNCTION_SHA256) return true;
  }
  return false;
}

-- RemoteServerCapabilities.java, `checkClientServerCompatibility`: "--remote_upload_local_results
-- is set, but the remote cache does not support uploading action results"
-- It is set unless the user turns it off, so every build would warn, and leave the cache empty.
bool prop_bazel_may_upload_results(bool execution) {
  return GetCapabilities(execution).cache_capabilities.update_enabled;
}

-- RemoteServerCapabilities.java, `checkClientServerCompatibility`: "Remote execution is not
-- supported by the remote server, or the current account is not authorized to use remote
-- execution." And "Cannot use hash function %s with remote execution."
-- So `--remote_executor` works with a server that was started for it.
bool prop_bazel_may_execute(void) {
  ServerCapabilities response = GetCapabilities(true);
  if (!response.has_execution_capabilities) return false;
  ExecutionCapabilities run = response.execution_capabilities;
  if (!run.exec_enabled) return false;
  if (run.n_digest_functions == 0) return run.digest_function == DIGEST_FUNCTION_SHA256;
  for (uint32_t i = 0; i < run.n_digest_functions; i += 1) {
    if (run.digest_functions[i] == DIGEST_FUNCTION_SHA256) return true;
  }
  return false;
}

-- UploadManifest.java, `checkAbsoluteSymlinkAllowed`: "Spawn output %s is an absolute symbolic link
-- to %s, which is not allowed by the remote cache"
-- Unless the strategy is `ALLOWED`, that fails the upload of a result with such a link that leads
-- nowhere. Bazel uploads what the others lead to in their place.
bool prop_bazel_may_upload_absolute_symlinks(bool execution) {
  uint32_t strategy = GetCapabilities(execution).cache_capabilities.symlink_absolute_path_strategy;
  return strategy == SYMLINK_ABSOLUTE_PATH_ALLOWED;
}

-- Whether both sides speak version `v`.
bool bazel_both_speak(bazel_client client, ServerCapabilities server, SemVer v) {
  return semver_at_least(v, client.low) && semver_at_least(client.high, v)
      && semver_at_least(v, server.low_api_version) && semver_at_least(server.high_api_version, v);
}

-- That takes each end of both ranges.
bool prop_bazel_both_speak_checks_every_end(bazel_client client, ServerCapabilities server,
    SemVer v) {
  bool bazel = semver_at_least(v, client.low) && semver_at_least(client.high, v);
  bool ours = semver_at_least(v, server.low_api_version)
      && semver_at_least(server.high_api_version, v);
  return bazel_both_speak(client, server, v) == (bazel && ours);
}

-- `bazel_common_version` finds a version that both speak, and none that both speak, any `v`, is
-- higher.
-- It fails only if there is none.
bool prop_bazel_common_version_is_the_highest(bazel_client client, ServerCapabilities server,
    SemVer v) {
  bool spoken = bazel_both_speak(client, server, v);
  SemVer version = {};
  if (!bazel_common_version(client, server, &version)) return !spoken;
  if (!bazel_both_speak(client, server, version)) return false;
  return !spoken || semver_at_least(version, v);
}

-- Bazel 9 and a server for 2.5 to 3.0 agree on 2.11, and with one for 2.5 to 2.7 on 2.7. It has
-- nothing in common with one from 2.12 on, or up to 1.9.
bool witness_bazel_agrees_on_a_version_or_not(void) {
  ServerCapabilities server = {};
  server.low_api_version.major = 2;
  server.low_api_version.minor = 5;
  server.high_api_version.major = 3;
  SemVer version = {};
  if (!bazel_common_version(bazel_client_of(9), server, &version)) return false;
  if (version.major != 2 || version.minor != 11) return false;
  server.low_api_version.minor = 12;
  if (bazel_common_version(bazel_client_of(9), server, &version)) return false;
  server.low_api_version.minor = 5;
  server.high_api_version.major = 2;
  server.high_api_version.minor = 7;
  if (!bazel_common_version(bazel_client_of(9), server, &version)) return false;
  if (version.major != 2 || version.minor != 7) return false;
  server.low_api_version.major = 1;
  server.high_api_version.major = 1;
  server.high_api_version.minor = 9;
  return !bazel_common_version(bazel_client_of(9), server, &version);
}
