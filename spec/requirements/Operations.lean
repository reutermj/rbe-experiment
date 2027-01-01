module

public import CStyle
public import spec.model.service.Execution

/-! # Our rule for operations

REAPI has the answer of `Execute` come in an `Operation`, which has a name, so that a client can ask for it again with `WaitExecution`. Our
server keeps none. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- `WaitExecution` always answers that there is no such operation.
--
-- Why: our choice, as nothing is kept of a call that has ended. REAPI, WaitExecution: "`NOT_FOUND`: The operation no longer exists due to
-- any of a transient condition, an unknown operation name", and more. "The client should call `Execute` to retry." Bazel does: it waits
-- only for an operation that it was told of and that was not done when its call ended, which is when the connection broke before the
-- answer. Then it is told this, and calls `Execute` again (remote/GrpcRemoteExecutor.java: `handleOperationStream` at 9.0.0 and 9.4.0,
-- `executeRemotely` in master at 084219498a).
bool prop_WaitExecution_knows_no_operation(void) {
  return WaitExecution() == RPC_NOT_FOUND;
}
