module

public import CStyle
public import clients.bazel.Execution

/-! Proves the properties of `clients.bazel.Execution`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

#property prop_bazel_may_run_eternal_tests by decide
