module

public import CStyle
public import spec.model.service.Execution

/-! What Bazel needs of remote execution, beyond what REAPI requires. The versions are those of `spec.external.bazel.Capabilities`, and the
properties are the same for all. Files are below `src/main/java/com/google/devtools/build/lib/`.

What it needs that REAPI allows a server to do otherwise, and that our own rules say, is in `spec.requirements.Execution`: that a missing
blob is named, and that actions with all they need run.

Not modelled yet: Bazel crashes if a finished operation has no `response`, or one without a `result` though its status is `OK`
(`getOperationResponse` in remote/GrpcRemoteExecutor.java). The model has no operations, and a result in every response. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- packages/TestTimeout.java: a test may take `ETERNAL`, 3600 seconds. Bazel sends a test's timeout with its action, and a server that
-- allows less refuses the test.
bool prop_bazel_may_run_eternal_tests(void) {
  return MAX_TIMEOUT_SECONDS >= 3600;
}

-- remote/RemoteRetrier.java, `GRPC_RESULT_CLASSIFIER`, which is the one for running actions, and `EXPERIMENTAL_GRPC_RESULT_CLASSIFIER`,
-- which it falls back to: after these codes Bazel asks again, as often as `--remote_retries` says, 5 times unless it is told
-- otherwise (remote/options/RemoteOptions.java). `NOT_FOUND` is among them, as the server may have lost the operation, and
-- `CANCELLED`, unless Bazel's own thread was interrupted, which no server sees. It is the same for a call that fails and for an
-- operation that is done with an error: `handleStatus(op.getError(), …)` in remote/GrpcRemoteExecutor.java. After `INVALID_ARGUMENT`
-- and `FAILED_PRECONDITION` it does not, but for a blob that is missing, which `spec.requirements.Execution` is about. Read at
-- the tag 9.0.0 and in master at 084219498a, which say the same. No test of ours shows it: that would take a server that fails on
-- purpose, which the tests with Bazel do not have.
bool bazel_asks_again_after(rpc_code code) {
  return code == RPC_CANCELLED || code == RPC_UNKNOWN || code == RPC_DEADLINE_EXCEEDED || code == RPC_NOT_FOUND
      || code == RPC_RESOURCE_EXHAUSTED || code == RPC_ABORTED || code == RPC_INTERNAL || code == RPC_UNAVAILABLE;
}

-- That is so of each code: after these eight, and after no other.
bool prop_bazel_asks_again_after_eight_codes(rpc_code code) {
  bool one_of_eight = code == RPC_CANCELLED || code == RPC_UNKNOWN || code == RPC_DEADLINE_EXCEEDED || code == RPC_NOT_FOUND
      || code == RPC_RESOURCE_EXHAUSTED || code == RPC_ABORTED || code == RPC_INTERNAL || code == RPC_UNAVAILABLE;
  return bazel_asks_again_after(code) == one_of_eight;
}
