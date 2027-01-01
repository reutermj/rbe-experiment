module

public import CStyle

/-! What gRPC says of the status codes that calls end with, in
[code.proto](https://github.com/googleapis/googleapis/blob/376e6be375320fe2b5c3539e2de10752406fff4b/google/rpc/code.proto). -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

typedef int32_t rpc_code;

const rpc_code RPC_OK = 0;
const rpc_code RPC_CANCELLED = 1;
const rpc_code RPC_UNKNOWN = 2;
const rpc_code RPC_INVALID_ARGUMENT = 3;
const rpc_code RPC_DEADLINE_EXCEEDED = 4;
const rpc_code RPC_NOT_FOUND = 5;
const rpc_code RPC_RESOURCE_EXHAUSTED = 8;
const rpc_code RPC_FAILED_PRECONDITION = 9;
const rpc_code RPC_ABORTED = 10;
const rpc_code RPC_OUT_OF_RANGE = 11;
const rpc_code RPC_UNIMPLEMENTED = 12;
const rpc_code RPC_INTERNAL = 13;
const rpc_code RPC_UNAVAILABLE = 14;
