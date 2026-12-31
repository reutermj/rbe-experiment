module

public import CStyle
public import spec.external.grpc.Status

/-! Proves the properties of `spec.external.grpc.Status`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_status_codes_have_their_numbers by decide
