module

import CStyle
import all model.Proofs
import all model.wire.Protobuf
import all model.wire.Protobuf.Proofs
import all protobuf.Encoding
import all protobuf.Encoding.Proofs
import all model.service.Sha256
import all model.service.Sha256.Spec
import all model.service.Sha256.Standard
import all model.service.Digest
import all model.service.BlobMap
import all model.service.Rpc
import all grpc.Status
import all grpc.Status.Proofs
import all model.service.Cas
import all model.service.ByteStream
import all model.service.Cas.History
import all model.service.Cas.Proofs
import all model.cluster.Cas
import all model.cluster.Cas.Proofs
import all model.cluster.Cas.Properties
import all reapi.Cas
import all reapi.Cas.Proofs
import all reapi.Cas.Helpers
import all reapi.Cas.Helpers.Proofs
import all model.service.Capabilities
import all model.service.ActionResult
import all model.service.ActionCache
import all model.service.ActionCache.Proofs
import all model.service.Execution
import all model.service.Execution.Proofs
import all reapi.Execution
import all reapi.Execution.Proofs
import all clients.bazel.Execution
import all clients.bazel.Execution.Proofs
import all server.Execution
import all server.Execution.Proofs
import all server.Execution.Helpers
import all server.Execution.Helpers.Proofs
import all model.cluster.Execution
import all model.cluster.Execution.Properties
import all model.cluster.Execution.Proofs
import all reapi.Capabilities
import all reapi.Capabilities.Proofs
import all reapi.Capabilities.Helpers
import all reapi.Capabilities.Helpers.Proofs
import all reapi.ActionCache
import all reapi.ActionCache.Proofs
import all clients.bazel.Capabilities
import all clients.bazel.Capabilities.Proofs
import all clients.bazel.ActionCache
import all clients.bazel.ActionCache.Proofs
import all model.storage.Index
import all model.storage.Index.Proofs
import all model.storage.History
import all model.storage.History.Proofs
import all model.storage.Server
import all model.storage.Server.Proofs
import all model.storage.Server.History
import all model.storage.Server.History.Proofs
import all server.Eviction
import all server.Eviction.Proofs
import all server.Eviction.Witnesses.Proofs
import all server.Eviction.Helpers
import all server.Eviction.Helpers.Proofs
import all server.Uses
import all server.Uses.Proofs
import all server.Uses.Witnesses.Proofs
import all server.Uses.Helpers
import all server.Uses.Helpers.Proofs
import all server.Capabilities
import all server.Capabilities.Proofs
import all server.Cas
import all server.Cas.Proofs
import all server.ActionCache
import all server.ActionCache.Proofs
import all server.ActionCache.Helpers
import all server.ActionCache.Helpers.Proofs
import all asm.X86
import all asm.Sha256
import all asm.Sha256.Call
import all asm.Sha256.Proofs
import all impl.Bytes
import all impl.Bytes.Proofs
import all impl.Sha256.Blocks
import all impl.Sha256
import all impl.Sha256.Proofs
import all impl.Hex
import all impl.Hex.Proofs
import all impl.Messages
import all impl.Messages.Proofs
import all impl.Store
import all impl.Store.Proofs
import all impl.ActionCache
import all impl.ActionCache.Model
import all impl.ActionCache.Proofs
import all impl.Storage
import all impl.Storage.Proofs
import all impl.Storage.Threads
import all impl.Storage.Model.Proofs
import all model.service.Placement
import all server.Placement
import all server.Placement.Proofs
import all impl.Placement
import all impl.Placement.Proofs
import all impl.Placement.Model.Proofs
import all impl.Platform
import all impl.Platform.Proofs
import all impl.Schedule
import all impl.Schedule.History
import all impl.Schedule.Proofs
import all impl.Shards
import all impl.Shards.Proofs
import all impl.Inputs
import all impl.Inputs.Model
import all impl.Inputs.Proofs
import all impl.Outputs
import all impl.Outputs.Model
import all impl.Outputs.Proofs
import all impl.Shared
import all impl.Shared.History
import all impl.Shared.Proofs
import all impl.Pool.Steps
import all impl.Pool.History
import all impl.Pool.Proofs
import all impl.Nodes
import all impl.Nodes.Proofs
import all impl.Pool.Group
import all impl.Pool.Group.Proofs
import all impl.Combine.Rules
import all impl.Combine.Proofs
import all impl.Claims

/-! Builds only if every declaration of these modules depends on Lean's standard axioms alone, so
that no proof is missing (`sorry`) or trusts compiled code, and if every `prop_` function is proved
by `#property` and every `witness_` one by `#witness`.

And only if the properties say enough: if no other function satisfies them, for each function they
call but the exceptions listed here. An exception is a function whose C has to be read, or that has
too few properties so far. -/

open CStyle.Ext.Api

#check_api model.Proofs, model.wire.Protobuf, model.wire.Protobuf.Proofs, protobuf.Encoding,
  protobuf.Encoding.Proofs, model.service.Sha256, model.service.Sha256.Spec,
  model.service.Sha256.Standard, model.service.Digest, model.service.BlobMap, model.service.Rpc,
  grpc.Status, grpc.Status.Proofs, model.service.Cas, model.service.ByteStream,
  model.service.Cas.History, model.service.Cas.Proofs, model.cluster.Cas,
  model.cluster.Cas.Proofs, model.cluster.Cas.Properties, reapi.Cas, reapi.Cas.Proofs,
  reapi.Cas.Helpers, reapi.Cas.Helpers.Proofs, model.service.Capabilities,
  model.service.ActionResult, model.service.ActionCache, model.service.ActionCache.Proofs,
  model.service.Execution, model.service.Execution.Proofs, reapi.Execution,
  reapi.Execution.Proofs, server.Execution.Helpers, server.Execution.Helpers.Proofs,
  server.Execution, server.Execution.Proofs, clients.bazel.Execution,
  clients.bazel.Execution.Proofs, model.cluster.Execution, model.cluster.Execution.Properties,
  model.cluster.Execution.Proofs, reapi.Capabilities, reapi.Capabilities.Proofs,
  reapi.Capabilities.Helpers, reapi.Capabilities.Helpers.Proofs, reapi.ActionCache,
  reapi.ActionCache.Proofs, clients.bazel.Capabilities, clients.bazel.Capabilities.Proofs,
  clients.bazel.ActionCache, clients.bazel.ActionCache.Proofs, model.storage.Index,
  model.storage.Index.Proofs, model.storage.History, model.storage.History.Proofs,
  model.storage.Server, model.storage.Server.Proofs, model.storage.Server.History,
  model.storage.Server.History.Proofs, server.Eviction, server.Eviction.Proofs,
  server.Eviction.Witnesses.Proofs, server.Eviction.Helpers, server.Eviction.Helpers.Proofs,
  server.Uses, server.Uses.Proofs, server.Uses.Witnesses.Proofs, server.Uses.Helpers,
  server.Uses.Helpers.Proofs, server.Capabilities, server.Capabilities.Proofs, server.Cas,
  server.Cas.Proofs, server.ActionCache, server.ActionCache.Proofs, server.ActionCache.Helpers,
  server.ActionCache.Helpers.Proofs, asm.X86, asm.Sha256, asm.Sha256.Call, asm.Sha256.Proofs,
  impl.Bytes, impl.Bytes.Proofs, impl.Sha256.Blocks, impl.Sha256, impl.Sha256.Proofs, impl.Hex,
  impl.Hex.Proofs, impl.Messages, impl.Messages.Proofs, impl.Store, impl.Store.Proofs,
  impl.ActionCache, impl.ActionCache.Model, impl.ActionCache.Proofs, impl.Storage,
  impl.Storage.Proofs, impl.Storage.Threads, impl.Storage.Model.Proofs, model.service.Placement,
  server.Placement, server.Placement.Proofs, impl.Placement, impl.Placement.Proofs,
  impl.Placement.Model.Proofs, impl.Schedule, impl.Schedule.History, impl.Schedule.Proofs,
  impl.Platform, impl.Platform.Proofs, impl.Pool.Steps, impl.Pool.History, impl.Pool.Proofs,
  impl.Nodes, impl.Nodes.Proofs, impl.Pool.Group, impl.Pool.Group.Proofs, impl.Combine.Rules,
  impl.Combine.Proofs,
  impl.Shards, impl.Shards.Proofs, impl.Shared, impl.Shared.History, impl.Shared.Proofs,
  impl.Inputs, impl.Inputs.Model, impl.Inputs.Proofs, impl.Outputs,
  impl.Outputs.Model, impl.Outputs.Proofs, impl.Claims

-- What an encoder's caller has to see to, and the size of a buffer: they are part of what the
-- properties say.
#check_pins protobuf.Encoding except varint_fits, buffer_size

-- gRPC's numbers.
#check_pins grpc.Status except
  RPC_OK, RPC_INVALID_ARGUMENT, RPC_DEADLINE_EXCEEDED, RPC_NOT_FOUND, RPC_RESOURCE_EXHAUSTED,
  RPC_FAILED_PRECONDITION, RPC_ABORTED, RPC_OUT_OF_RANGE, RPC_UNIMPLEMENTED, RPC_INTERNAL, RPC_UNAVAILABLE

-- The exceptions, in this order:
-- - Constants, whose numbers `grpc.Status` and `reapi.Capabilities` say, or that are free, and the
--   spec of SHA-256.
-- - Helpers that only put a call or a value together, whose C has to be read.
-- - The calls, whose answers REAPI leaves open in part, and what only histories show.
-- - What is still to be pinned: a wrong one may satisfy every property.
-- `cluster_Execute` is all said by `Execute`, but for what `results_agree_at` leaves open.
-- `cas_has` is part of `Read`, so `prop_cas_has_says_if_it_can_be_read` cannot pin it.
-- Nothing at all is known of `tree_of`, `action_of`, `command_of` and `directory_of`, which are
-- `opaque`: this does not list them.
#check_pins reapi.Cas, reapi.Cas.Helpers, model.cluster.Cas.Properties, reapi.Capabilities,
  reapi.ActionCache, clients.bazel.Capabilities, clients.bazel.ActionCache, server.Cas,
  reapi.Capabilities.Helpers, server.Capabilities, server.ActionCache,
  server.ActionCache.Helpers, reapi.Execution, server.Execution, server.Execution.Helpers,
  clients.bazel.Execution, model.cluster.Execution.Properties except
  RPC_OK, RPC_INVALID_ARGUMENT, RPC_NOT_FOUND, RPC_FAILED_PRECONDITION, RPC_OUT_OF_RANGE,
  RPC_UNIMPLEMENTED, DIGEST_FUNCTION_UNKNOWN, DIGEST_FUNCTION_SHA256,
  SYMLINK_ABSOLUTE_PATH_DISALLOWED, SYMLINK_ABSOLUTE_PATH_ALLOWED,
  CAS_WRITE, CAS_EVICT, NUM_SHARDS, INPUTS_COMPLETE, INPUTS_MISSING, INPUTS_INVALID,
  MAX_INPUT_DIRECTORIES,
  MAX_TIMEOUT_SECONDS, MAX_LOST_WORKERS, RPC_INTERNAL, sha256,
  digest_of, empty_blob, read_whole, write_names_blob, bazel_supported,
  bazel_client_of, cas_has,
  FindMissingBlobs, Read, Write, cas_new, cas_evict, cas_run,
  GetActionResult, UpdateActionResult, ac_new, ac_evict, GetCapabilities,
  Execute, WaitExecution, cluster_Execute,
  cluster_FindMissingBlobs, cluster_Read, cluster_Write, cluster_evict, cluster_run,
  bazel_common_version

-- Limits, and what properties speak of for valid workers alone. `placement_ok`,
-- `placement_breaks_none` and what they are made of are not in any property: `impl.Claims` is about
-- them, and their C has to be read.
#check_pins server.Placement except MAX_REQUEST_PARTS, MAX_PART_DEMANDS, shape_valid, in_group

-- Constants; then what is only pinned as far as one can see it in an index (`index_has`,
-- `index_size` and `index_bytes`), and what the properties about eviction leave open: which of the
-- oldest go. A wrong one may satisfy every property. `digest_equal` is pinned by
-- `reapi.Cas.Helpers`.
#check_pins server.Eviction, server.Eviction.Helpers except
  INDEX_PUT, INDEX_USE, INDEX_START_GROUP,
  index_new, index_run, index_last_use, index_apply, index_put, index_use, index_start_group

-- The exceptions, in this order:
-- - Constants. `ENTRY_OVERHEAD` was measured, and `impl.Claims` says that the server has the same.
-- - Helpers that only put a call or a value together, whose C has to be read.
-- - The calls and histories of `model.service`, as above.
-- - The index and the server's calls and histories. `server.Uses` says what each call answers,
--   stores and uses, and what may go. It leaves open how much more than necessary goes at once.
#check_pins server.Uses, server.Uses.Helpers except
  RPC_OK, RPC_RESOURCE_EXHAUSTED, ENTRY_OVERHEAD, SERVER_FIND_MISSING, SERVER_READ, SERVER_WRITE,
  SERVER_GET_RESULT, SERVER_UPDATE_RESULT, SERVER_START_GROUP,
  digest_of, empty_blob, read_whole, action_map_has, action_map_get,
  FindMissingBlobs, Read, Write, GetActionResult, UpdateActionResult, cas_new, ac_new,
  index_new, index_start_group,
  server_FindMissingBlobs, server_Read, server_Write, server_GetActionResult,
  server_UpdateActionResult, server_apply, server_run
