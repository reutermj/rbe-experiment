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
