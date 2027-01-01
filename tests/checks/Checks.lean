module

import CStyle
import all impl.proofs.spec.Shared
import all spec.model.wire.Protobuf
import all impl.proofs.spec.model.wire.Protobuf
import all spec.external.protobuf.Encoding
import all impl.proofs.spec.external.protobuf.Encoding
import all spec.model.service.Sha256
import all spec.model.service.Sha256.Spec
import all spec.model.service.Sha256.Standard
import all spec.model.service.Digest
import all spec.model.service.BlobMap
import all spec.model.service.Rpc
import all spec.external.grpc.Status
import all impl.proofs.spec.external.grpc.Status
import all spec.model.service.Cas
import all spec.model.service.ByteStream
import all spec.model.service.Cas.History
import all impl.proofs.spec.model.service.Cas
import all spec.model.cluster.Cas
import all impl.proofs.spec.model.cluster.Cas
import all spec.model.cluster.Cas.Properties
import all spec.external.reapi.Cas
import all impl.proofs.spec.external.reapi.Cas
import all spec.external.reapi.Cas.Helpers
import all impl.proofs.spec.external.reapi.Cas.Helpers
import all spec.model.service.Capabilities
import all spec.model.service.ActionResult
import all spec.model.service.ActionCache
import all impl.proofs.spec.model.service.ActionCache
import all spec.model.service.Execution
import all impl.proofs.spec.model.service.Execution
import all spec.external.reapi.Execution
import all impl.proofs.spec.external.reapi.Execution
import all spec.external.bazel.Execution
import all impl.proofs.spec.external.bazel.Execution
import all spec.requirements.Execution
import all impl.proofs.spec.requirements.Execution
import all spec.requirements.Execution.Helpers
import all impl.proofs.spec.requirements.Execution.Helpers
import all spec.model.cluster.Execution
import all spec.model.cluster.Execution.Properties
import all impl.proofs.spec.model.cluster.Execution
import all spec.external.reapi.Capabilities
import all impl.proofs.spec.external.reapi.Capabilities
import all spec.external.reapi.Capabilities.Helpers
import all impl.proofs.spec.external.reapi.Capabilities.Helpers
import all spec.external.reapi.ActionCache
import all impl.proofs.spec.external.reapi.ActionCache
import all spec.external.bazel.Capabilities
import all impl.proofs.spec.external.bazel.Capabilities
import all spec.external.bazel.ActionCache
import all impl.proofs.spec.external.bazel.ActionCache
import all spec.model.storage.Index
import all impl.proofs.spec.model.storage.Index
import all spec.model.storage.History
import all impl.proofs.spec.model.storage.History
import all spec.model.storage.Server
import all impl.proofs.spec.model.storage.Server
import all spec.model.storage.Server.History
import all impl.proofs.spec.model.storage.Server.History
import all spec.requirements.Eviction
import all impl.proofs.spec.requirements.Eviction
import all impl.proofs.spec.requirements.Eviction.Witnesses
import all spec.requirements.Eviction.Helpers
import all impl.proofs.spec.requirements.Eviction.Helpers
import all spec.requirements.Uses
import all impl.proofs.spec.requirements.Uses
import all impl.proofs.spec.requirements.Uses.Witnesses
import all spec.requirements.Uses.Helpers
import all impl.proofs.spec.requirements.Uses.Helpers
import all spec.requirements.Capabilities
import all impl.proofs.spec.requirements.Capabilities
import all spec.requirements.Cas
import all impl.proofs.spec.requirements.Cas
import all spec.requirements.ActionCache
import all impl.proofs.spec.requirements.ActionCache
import all spec.requirements.ActionCache.Helpers
import all impl.proofs.spec.requirements.ActionCache.Helpers
import all spec.assumptions.LeanObject
import all impl.asm.Sha256
import all impl.asm.Sha256.Plain
import all impl.asm.Sha256.Call
import all spec.claims.Assembly.Steps
import all impl.proofs.asm.Words
import all impl.proofs.asm.Machine
import all impl.proofs.asm.Sha256
import all impl.Bytes
import all impl.proofs.Bytes
import all impl.Sha256.Blocks
import all impl.Sha256
import all impl.proofs.Sha256
import all impl.Hex
import all impl.proofs.Hex
import all impl.Messages
import all impl.proofs.Messages
import all spec.claims.Hex
import all impl.proofs.spec.claims.Hex
import all impl.Store
import all impl.proofs.Store
import all impl.ActionCache
import all spec.claims.ActionCache.Model
import all impl.proofs.ActionCache
import all impl.Storage
import all impl.proofs.Storage
import all spec.claims.Storage.Threads
import all impl.proofs.Storage.Model
import all spec.model.service.Placement
import all spec.requirements.Placement
import all impl.proofs.spec.requirements.Placement
import all impl.Placement
import all impl.proofs.Placement
import all impl.proofs.Placement.Model
import all spec.claims.Platform.Layout
import all impl.Platform
import all impl.proofs.Platform
import all impl.Schedule
import all spec.claims.Schedule.History
import all impl.proofs.Schedule
import all impl.Plain
import all impl.proofs.Plain
import all impl.Shards
import all impl.proofs.Shards
import all impl.Inputs
import all spec.claims.Inputs.Model
import all impl.proofs.Inputs
import all impl.Outputs
import all spec.claims.Outputs.Model
import all impl.proofs.Outputs
import all impl.Shared
import all spec.claims.Shared.History
import all impl.proofs.Shared
import all impl.Pool.Steps
import all spec.claims.Pool.History
import all impl.proofs.Pool
import all impl.Nodes
import all spec.claims.Nodes.History
import all spec.claims.Lost
import all impl.proofs.spec.claims.Lost
import all spec.claims.Refused
import all impl.proofs.spec.claims.Refused
import all spec.claims.Statuses.Rules
import all spec.claims.Statuses
import all impl.proofs.spec.claims.Statuses
import all impl.Affinity
import all spec.claims.Affinity
import all impl.proofs.spec.claims.Affinity
import all spec.claims.Platform
import all impl.proofs.spec.claims.Platform
import all spec.claims.Addresses
import all impl.proofs.spec.claims.Addresses
import all impl.Setup
import all spec.claims.Listening
import all impl.proofs.spec.claims.Listening
import all spec.claims.Waiting
import all impl.proofs.spec.claims.Waiting
import all spec.claims.Machines
import all impl.proofs.spec.claims.Machines
import all spec.claims.Combine
import all impl.proofs.spec.claims.Combine
import all spec.claims.Group
import all impl.proofs.spec.claims.Group
import all impl.proofs.Nodes
import all spec.claims.Pool.Group
import all impl.proofs.Pool.Group
import all spec.claims.Combine.Rules
import all spec.claims.Metadata.Rules
import all spec.claims.Metadata
import all impl.proofs.spec.claims.Metadata
import all spec.claims.Progress.Rules
import all spec.claims.Progress
import all impl.proofs.spec.claims.Progress.Rules
import all impl.proofs.spec.claims.Progress
import all impl.proofs.Combine
import all impl.proofs.Storage.Groups
import all spec.claims.Claims
import all impl.Cache
import all impl.Combine
import all impl.Driver
import all impl.Execution
import all impl.ExecutionMessages
import all impl.Files
import all impl.Frames
import all impl.Grpc
import all impl.Hpack
import all impl.HpackTables
import all impl.Http2
import all impl.Main
import all impl.Pool
import all impl.ShardServer
import all impl.Socket
import all impl.Workers

/-! Builds only if every declaration of these modules depends on Lean's standard axioms alone, so that no proof is missing (`sorry`) or
trusts compiled code, and if every `prop_` function is proved by `#property` and every `witness_` one by `#witness`.

And only if the properties say enough: if no other function satisfies them, for each function they call but the exceptions listed here. An
exception is a function whose C has to be read, or that has too few properties so far. -/

open CStyle.Ext.Api

#check_api impl.proofs.spec.Shared, spec.model.wire.Protobuf, impl.proofs.spec.model.wire.Protobuf,
  spec.external.protobuf.Encoding, impl.proofs.spec.external.protobuf.Encoding,
  spec.model.service.Sha256, spec.model.service.Sha256.Spec, spec.model.service.Sha256.Standard,
  spec.model.service.Digest, spec.model.service.BlobMap, spec.model.service.Rpc,
  spec.external.grpc.Status, impl.proofs.spec.external.grpc.Status, spec.model.service.Cas,
  spec.model.service.ByteStream, spec.model.service.Cas.History, impl.proofs.spec.model.service.Cas,
  spec.model.cluster.Cas, impl.proofs.spec.model.cluster.Cas, spec.model.cluster.Cas.Properties,
  spec.external.reapi.Cas, impl.proofs.spec.external.reapi.Cas, spec.external.reapi.Cas.Helpers,
  impl.proofs.spec.external.reapi.Cas.Helpers, spec.model.service.Capabilities,
  spec.model.service.ActionResult, spec.model.service.ActionCache,
  impl.proofs.spec.model.service.ActionCache, spec.model.service.Execution,
  impl.proofs.spec.model.service.Execution, spec.external.reapi.Execution,
  impl.proofs.spec.external.reapi.Execution, spec.requirements.Execution.Helpers,
  impl.proofs.spec.requirements.Execution.Helpers, spec.requirements.Execution,
  impl.proofs.spec.requirements.Execution, spec.external.bazel.Execution,
  impl.proofs.spec.external.bazel.Execution, spec.model.cluster.Execution,
  spec.model.cluster.Execution.Properties, impl.proofs.spec.model.cluster.Execution,
  spec.external.reapi.Capabilities, impl.proofs.spec.external.reapi.Capabilities,
  spec.external.reapi.Capabilities.Helpers, impl.proofs.spec.external.reapi.Capabilities.Helpers,
  spec.external.reapi.ActionCache, impl.proofs.spec.external.reapi.ActionCache,
  spec.external.bazel.Capabilities, impl.proofs.spec.external.bazel.Capabilities,
  spec.external.bazel.ActionCache, impl.proofs.spec.external.bazel.ActionCache,
  spec.model.storage.Index, impl.proofs.spec.model.storage.Index, spec.model.storage.History,
  impl.proofs.spec.model.storage.History, spec.model.storage.Server,
  impl.proofs.spec.model.storage.Server, spec.model.storage.Server.History,
  impl.proofs.spec.model.storage.Server.History, spec.requirements.Eviction,
  impl.proofs.spec.requirements.Eviction, impl.proofs.spec.requirements.Eviction.Witnesses,
  spec.requirements.Eviction.Helpers, impl.proofs.spec.requirements.Eviction.Helpers,
  spec.requirements.Uses, impl.proofs.spec.requirements.Uses,
  impl.proofs.spec.requirements.Uses.Witnesses, spec.requirements.Uses.Helpers,
  impl.proofs.spec.requirements.Uses.Helpers, spec.requirements.Capabilities,
  impl.proofs.spec.requirements.Capabilities, spec.requirements.Cas,
  impl.proofs.spec.requirements.Cas, spec.requirements.ActionCache,
  impl.proofs.spec.requirements.ActionCache, spec.requirements.ActionCache.Helpers,
  impl.proofs.spec.requirements.ActionCache.Helpers, spec.assumptions.LeanObject, impl.asm.Sha256,
  impl.asm.Sha256.Plain, impl.asm.Sha256.Call, spec.claims.Assembly.Steps, impl.proofs.asm.Words,
  impl.proofs.asm.Machine, impl.proofs.asm.Sha256, impl.Bytes, impl.proofs.Bytes, impl.Sha256.Blocks,
  impl.Sha256, impl.proofs.Sha256, impl.Hex, impl.proofs.Hex, impl.Messages, impl.proofs.Messages,
  spec.claims.Hex, impl.proofs.spec.claims.Hex,
  impl.Store, impl.proofs.Store, impl.ActionCache, spec.claims.ActionCache.Model,
  impl.proofs.ActionCache, impl.Storage, impl.proofs.Storage, spec.claims.Storage.Threads,
  impl.proofs.Storage.Model, spec.model.service.Placement, spec.requirements.Placement,
  impl.proofs.spec.requirements.Placement, impl.Placement, impl.proofs.Placement,
  impl.proofs.Placement.Model, impl.Schedule, spec.claims.Schedule.History, impl.proofs.Schedule,
  spec.claims.Platform.Layout, impl.Platform, impl.proofs.Platform, spec.claims.Platform,
  impl.proofs.spec.claims.Platform, impl.Pool.Steps, spec.claims.Pool.History, impl.proofs.Pool,
  impl.Nodes, spec.claims.Nodes.History, spec.claims.Lost, impl.proofs.spec.claims.Lost,
  spec.claims.Refused, impl.proofs.spec.claims.Refused,
  spec.claims.Statuses.Rules, spec.claims.Statuses, impl.proofs.spec.claims.Statuses,
  impl.Affinity, spec.claims.Affinity, impl.proofs.spec.claims.Affinity,
  spec.claims.Addresses, impl.proofs.spec.claims.Addresses,
  impl.Setup, spec.claims.Listening, impl.proofs.spec.claims.Listening,
  spec.claims.Waiting, impl.proofs.spec.claims.Waiting, spec.claims.Machines, impl.proofs.spec.claims.Machines,
  spec.claims.Combine, impl.proofs.spec.claims.Combine, spec.claims.Group,
  impl.proofs.spec.claims.Group, impl.proofs.Nodes, spec.claims.Pool.Group,
  impl.proofs.Pool.Group, spec.claims.Combine.Rules, impl.proofs.Combine, impl.Plain, impl.proofs.Plain,
  spec.claims.Metadata.Rules, spec.claims.Metadata, impl.proofs.spec.claims.Metadata, spec.claims.Progress.Rules,
  spec.claims.Progress, impl.proofs.spec.claims.Progress.Rules, impl.proofs.spec.claims.Progress, impl.Shards,
  impl.proofs.Shards, impl.Shared, spec.claims.Shared.History, impl.proofs.Shared, impl.Inputs,
  spec.claims.Inputs.Model, impl.proofs.Inputs, impl.Outputs, spec.claims.Outputs.Model,
  impl.proofs.Outputs, impl.proofs.Storage.Groups, spec.claims.Claims

-- The rest of the server, which is tested: it has no properties, but proofs that its code relies on, such as that an index is within
-- an array, which is not looked at again when it runs.
#check_api impl.Cache, impl.Combine, impl.Driver, impl.Execution, impl.ExecutionMessages, impl.Files, impl.Frames, impl.Grpc,
  impl.Hpack, impl.HpackTables, impl.Http2, impl.Main, impl.Pool, impl.ShardServer, impl.Socket, impl.Workers

-- What an encoder's caller has to see to, and the size of a buffer: they are part of what the properties say.
#check_pins spec.external.protobuf.Encoding except varint_fits, buffer_size

-- gRPC's numbers.
#check_pins spec.external.grpc.Status except
  RPC_OK, RPC_CANCELLED, RPC_UNKNOWN, RPC_INVALID_ARGUMENT, RPC_DEADLINE_EXCEEDED, RPC_NOT_FOUND, RPC_RESOURCE_EXHAUSTED,
  RPC_FAILED_PRECONDITION, RPC_ABORTED, RPC_OUT_OF_RANGE, RPC_UNIMPLEMENTED, RPC_INTERNAL, RPC_UNAVAILABLE

-- The exceptions, in this order:
-- - Constants, whose numbers `spec.external.grpc.Status` and `spec.external.reapi.Capabilities` say, or that are free, and the
--   spec of SHA-256.
-- - Helpers that only put a call or a value together, whose C has to be read.
-- - The calls, whose answers REAPI leaves open in part, and what only histories show.
-- - What is still to be pinned: a wrong one may satisfy every property.
-- `cluster_Execute` is all said by `Execute`, but for what `results_agree_at` leaves open.
-- `cas_has` is part of `Read`, so `prop_cas_has_says_if_it_can_be_read` cannot pin it.
-- Nothing at all is known of `tree_of`, `action_of`, `command_of` and `directory_of`, which are `opaque`: this does not list them.
#check_pins spec.external.reapi.Cas, spec.external.reapi.Cas.Helpers, spec.model.cluster.Cas.Properties, spec.external.reapi.Capabilities,
  spec.external.reapi.ActionCache, spec.external.bazel.Capabilities, spec.external.bazel.ActionCache, spec.requirements.Cas,
  spec.external.reapi.Capabilities.Helpers, spec.requirements.Capabilities, spec.requirements.ActionCache,
  spec.requirements.ActionCache.Helpers, spec.external.reapi.Execution, spec.requirements.Execution, spec.requirements.Execution.Helpers,
  spec.external.bazel.Execution, spec.model.cluster.Execution.Properties except
  RPC_OK, RPC_INVALID_ARGUMENT, RPC_NOT_FOUND, RPC_FAILED_PRECONDITION, RPC_OUT_OF_RANGE,
  RPC_UNIMPLEMENTED, DIGEST_FUNCTION_UNKNOWN, DIGEST_FUNCTION_SHA256,
  SYMLINK_ABSOLUTE_PATH_DISALLOWED, SYMLINK_ABSOLUTE_PATH_ALLOWED,
  CAS_WRITE, CAS_EVICT, NUM_SHARDS, INPUTS_COMPLETE, INPUTS_MISSING, INPUTS_INVALID,
  MAX_INPUT_DIRECTORIES,
  MAX_TIMEOUT_SECONDS, MAX_LOST_WORKERS, RPC_INTERNAL, sha256,
  RPC_CANCELLED, RPC_UNKNOWN, RPC_DEADLINE_EXCEEDED, RPC_ABORTED, RPC_UNAVAILABLE, RPC_RESOURCE_EXHAUSTED,
  digest_of, empty_blob, read_whole, write_names_blob, bazel_supported,
  bazel_client_of, cas_has,
  FindMissingBlobs, Read, Write, cas_new, cas_evict, cas_run,
  GetActionResult, UpdateActionResult, ac_new, ac_evict, GetCapabilities,
  Execute, WaitExecution, cluster_Execute,
  cluster_FindMissingBlobs, cluster_Read, cluster_Write, cluster_evict, cluster_run,
  bazel_common_version

-- Limits, and what properties speak of for valid workers alone. `placement_ok`, `placement_breaks_none` and what they are made of are not
-- in any property: `spec.claims.Claims` is about them, and their C has to be read.
#check_pins spec.requirements.Placement except MAX_REQUEST_PARTS, MAX_PART_DEMANDS, shape_valid, in_group

-- Constants; then what is only pinned as far as one can see it in an index (`index_has`, `index_size` and `index_bytes`), and what the
-- properties about eviction leave open: which of the oldest go. A wrong one may satisfy every property. `digest_equal` is pinned by
-- `spec.external.reapi.Cas.Helpers`.
#check_pins spec.requirements.Eviction, spec.requirements.Eviction.Helpers except
  INDEX_PUT, INDEX_USE, INDEX_START_GROUP,
  index_new, index_run, index_last_use, index_apply, index_put, index_use, index_start_group

-- The exceptions, in this order:
-- - Constants. `ENTRY_OVERHEAD` was measured, and `spec.claims.Claims` says that the server has the same.
-- - Helpers that only put a call or a value together, whose C has to be read.
-- - The calls and histories of `spec.model.service`, as above.
-- - The index and the server's calls and histories. `spec.requirements.Uses` says what each call answers,
--   stores and uses, and what may go. It leaves open how much more than necessary goes at once.
#check_pins spec.requirements.Uses, spec.requirements.Uses.Helpers except
  RPC_OK, RPC_RESOURCE_EXHAUSTED, ENTRY_OVERHEAD, SERVER_FIND_MISSING, SERVER_READ, SERVER_WRITE,
  SERVER_GET_RESULT, SERVER_UPDATE_RESULT, SERVER_START_GROUP,
  digest_of, empty_blob, read_whole, action_map_has, action_map_get,
  FindMissingBlobs, Read, Write, GetActionResult, UpdateActionResult, cas_new, ac_new,
  index_new, index_start_group,
  server_FindMissingBlobs, server_Read, server_Write, server_GetActionResult,
  server_UpdateActionResult, server_apply, server_run
