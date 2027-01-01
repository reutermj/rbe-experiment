module

public import CStyle
public import spec.external.bazel.Execution
public import spec.model.service.Execution.Server
public import impl.proofs.Rules
public meta import impl.proofs.Rules
import impl.proofs.spec.model.service.Execution.Server

/-! Proves that our model of one server follows `spec.external.bazel.Execution`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section

#property prop_bazel_may_run_eternal_tests of one_server by
  intro s
  simp only [prop_bazel_may_run_eternal_tests, one_server_max_timeout_seconds]
  rfl

#property prop_FAILED_PRECONDITION_is_not_a_code_after_which_bazel_asks_again by decide
