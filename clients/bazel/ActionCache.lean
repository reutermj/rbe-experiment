module

public import CStyle
public import model.service.ActionCache

/-! What Bazel needs of the action cache, beyond what REAPI requires. The versions are those of
`clients.bazel.Capabilities`, and the properties are the same for all. Files are below
`src/main/java/com/google/devtools/build/lib/`.

Not modelled yet, because the model does not say which blobs are evicted: `--experimental_remote_cache_ttl`
in remote/options/CommonRemoteOptions.java, 3 hours by default, is "The guaranteed minimal TTL of blobs in the remote
cache after their digests are recently referenced e.g. by an ActionResult or FindMissingBlobs." REAPI
guarantees no such time, and neither will we. The server evicts nothing so far; the plan is that a full
one evicts what was not used for longest, rather than refuse uploads. Bazel then makes a lost blob again:
`--rewind_lost_inputs` (buildtool/BuildRequestOptions.java) does that within the build, and is on by default in 9.3.3, 9.4.0 and 10, but
not in 9.0.0. `--experimental_remote_cache_eviction_retries` (exec/ExecutionOptions.java) starts the build
again, up to 5 times by default. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- remote/GrpcCacheClient.java, `handleStatus`: on `NOT_FOUND`, "Return null to indicate that it was a cache
-- miss."
-- Any other error is a failure of the cache, which Bazel warns of. So there is no other answer than
-- `OK`, 0, and `NOT_FOUND`, 5.
bool prop_bazel_gets_only_OK_or_NOT_FOUND(action_map ac, blob_map cas, GetActionResultRequest request) {
  ActionResult result = {};
  rpc_code status = GetActionResult<&ac, &cas>(request, &result);
  return status == 0 || status == 5;
}
