module

public import CStyle
public import spec.external.reapi.ActionCache

/-! # Bazel's rules for the action cache

What Bazel needs of the action cache, beyond what REAPI requires. The versions are those of `spec.external.bazel.Capabilities`, and the
properties are the same for all. Files are below `src/main/java/com/google/devtools/build/lib/`.

Left out on purpose: `--experimental_remote_cache_ttl` in remote/options/CommonRemoteOptions.java, 3 hours by default, is "The guaranteed
minimal TTL of blobs in the remote cache after their digests are recently referenced e.g. by an ActionResult or FindMissingBlobs." REAPI
guarantees no such time, and neither do we: a full server evicts what was not used for longest, rather than refuse uploads
(`spec.requirements.Eviction`), unless other uploads keep taking the room it makes. Bazel then makes a lost blob again:
`--rewind_lost_inputs` (buildtool/BuildRequestOptions.java) does that within the build, and is on by default in 9.3.3, 9.4.0 and 10, but not
in 9.0.0. `--experimental_remote_cache_eviction_retries` (exec/ExecutionOptions.java) starts the build again, up to 5 times by default. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

open cas_server action_cache_server

variable {Server : Type} [action_cache_server Server]

-- Looking up a result answers `OK` or `NOT_FOUND`, and nothing else.
--
-- Why: any other error is a failure of the cache, which Bazel warns of. remote/GrpcCacheClient.java, `handleStatus`: on `NOT_FOUND`,
-- "Return null to indicate that it was a cache miss."
bool prop_bazel_gets_only_OK_or_NOT_FOUND(Server server, GetActionResultRequest request) {
  ActionResult result = {};
  rpc_code status = GetActionResult<&server>(request, &result);
  return status == RPC_OK || status == RPC_NOT_FOUND;
}
