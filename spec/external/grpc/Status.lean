module

public import CStyle
public import spec.model.service.Rpc

/-! What gRPC says of the status codes that calls end with, in
[code.proto](https://github.com/googleapis/googleapis/blob/376e6be375320fe2b5c3539e2de10752406fff4b/google/rpc/code.proto). -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The numbers that code.proto gives them. All other properties use the names.
bool prop_status_codes_have_their_numbers(void) {
  return RPC_OK == 0 && RPC_CANCELLED == 1 && RPC_UNKNOWN == 2 && RPC_INVALID_ARGUMENT == 3 && RPC_DEADLINE_EXCEEDED == 4
      && RPC_NOT_FOUND == 5 && RPC_RESOURCE_EXHAUSTED == 8 && RPC_FAILED_PRECONDITION == 9
      && RPC_ABORTED == 10 && RPC_OUT_OF_RANGE == 11 && RPC_UNIMPLEMENTED == 12
      && RPC_INTERNAL == 13 && RPC_UNAVAILABLE == 14;
}
