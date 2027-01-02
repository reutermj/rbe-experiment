module

import CStyle
import all impl.proofs.spec.Shared
import all spec.external.protobuf.Field
import all spec.external.protobuf.Coder
import all spec.model.wire.Protobuf
import all spec.model.wire.Protobuf.Coder
import all impl.proofs.spec.model.wire.Protobuf
import all impl.proofs.spec.model.wire.Protobuf.Coder
import all spec.external.protobuf.Encoding
import all impl.proofs.spec.external.protobuf.Encoding
import all spec.requirements.Encoding
import all impl.proofs.spec.requirements.Encoding
import all spec.external.fips.Sha256
import all spec.external.fips.Sha256.Spec
import all spec.external.fips.Sha256.Standard
import all spec.external.reapi.Blob
import all spec.external.reapi.Digest
import all spec.external.reapi.Upload
import all spec.requirements.Upload
import all impl.proofs.spec.external.reapi.Upload
import all spec.external.reapi.Cas.Messages
import all spec.external.reapi.Cas.Server
import all spec.external.reapi.Cas.History
import all spec.model.service.BlobMap
import all spec.external.grpc.Status
import all spec.model.service.Cas
import all spec.model.service.ByteStream
import all spec.model.service.Cas.Server
import all impl.proofs.spec.model.service.Cas
import all spec.model.cluster.Cas
import all impl.proofs.spec.model.cluster.Cas
import all impl.proofs.spec.model.cluster.Cas.Rules
import all spec.model.cluster.Cas.Properties
import all spec.external.reapi.Cas
import all impl.proofs.spec.external.reapi.Cas
import all spec.external.reapi.Tree
import all spec.external.reapi.ActionResult
import all spec.external.reapi.ActionCache.Messages
import all spec.external.reapi.ActionCache.Server
import all spec.external.reapi.ActionCache.History
import all spec.model.service.ActionMap
import all spec.model.service.ActionCache
import all spec.model.service.ActionCache.Server
import all impl.proofs.spec.model.service.ActionCache.Server
import all impl.proofs.spec.model.service.ActionCache.Cas
import all impl.proofs.spec.model.service.ActionCache
import all spec.model.service.Execution
import all impl.proofs.spec.model.service.Execution
import all spec.external.reapi.Action
import all spec.external.reapi.Execution.Messages
import all spec.external.reapi.Execution.Server
import all spec.external.reapi.Execution.History
import all spec.model.service.Execution.Server
import all impl.proofs.spec.model.service.Execution.Server
import all spec.external.reapi.Execution
import all impl.proofs.spec.external.reapi.Execution
import all spec.external.bazel.Execution
import all impl.proofs.spec.external.bazel.Execution
import all spec.requirements.Execution
import all impl.proofs.spec.requirements.Execution
import all spec.requirements.Inputs
import all impl.proofs.spec.requirements.Inputs
import all spec.requirements.Workers
import all impl.proofs.spec.requirements.Workers
import all spec.requirements.Operations
import all impl.proofs.spec.requirements.Operations
import all spec.model.cluster.Execution
import all spec.model.cluster.Execution.Properties
import all impl.proofs.spec.model.cluster.Execution
import all spec.external.reapi.SemVer
import all spec.external.reapi.Capabilities.Messages
import all spec.external.reapi.Capabilities.Server
import all spec.external.reapi.Capabilities
import all spec.model.service.Capabilities
import all impl.proofs.spec.external.reapi.Capabilities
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
import all spec.requirements.Uses
import all impl.proofs.spec.requirements.Uses
import all impl.proofs.spec.requirements.Uses.Witnesses
import all spec.requirements.Capabilities
import all impl.proofs.spec.requirements.Capabilities
import all spec.requirements.Cas
import all impl.proofs.spec.requirements.Cas
import all spec.requirements.ActionCache
import all impl.proofs.spec.requirements.ActionCache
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
import all spec.claims.ActionCache
import all impl.proofs.spec.claims.ActionCache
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
import all spec.claims.Devices
import all impl.proofs.spec.claims.Devices
import all spec.claims.Platform.Layout
import all impl.Platform
import all impl.proofs.Platform
import all impl.Schedule
import all spec.claims.Schedule.History
import all impl.proofs.Schedule
import all impl.Plain
import all impl.proofs.Plain
import all spec.claims.Plain
import all impl.proofs.spec.claims.Plain
import all impl.Room
import all impl.Shards
import all impl.proofs.Shards
import all spec.claims.Shards
import all impl.proofs.spec.claims.Shards
import all spec.claims.Inputs.Rules
import all impl.Inputs
import all spec.claims.Inputs
import all impl.proofs.Inputs
import all impl.proofs.spec.claims.Inputs
import all spec.claims.Outputs.Rules
import all impl.Outputs
import all spec.claims.Outputs
import all impl.proofs.Outputs
import all impl.proofs.spec.claims.Outputs
import all spec.claims.Shared.Rules
import all impl.Shared
import all spec.claims.Shared.History
import all spec.claims.Shared
import all impl.proofs.Shared
import all impl.proofs.spec.claims.Shared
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
import all spec.claims.WhyNoWorker
import all impl.proofs.spec.claims.WhyNoWorker
import all spec.claims.Statuses
import all impl.proofs.spec.claims.Statuses
import all spec.claims.Queued
import all impl.proofs.spec.claims.Queued
import all spec.claims.Actions
import all impl.proofs.spec.claims.Actions
import all spec.claims.Lines
import all impl.proofs.spec.claims.Lines
import all spec.claims.Admitted
import all impl.proofs.spec.claims.Admitted
import all spec.claims.Hashing
import all impl.proofs.spec.claims.Hashing
import all impl.Requested
import all spec.claims.Requested
import all impl.proofs.spec.claims.Requested
import all impl.Affinity.Key
import all impl.Affinity
import all impl.proofs.Schedule.Keys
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
import all spec.claims.Schedule
import all impl.proofs.spec.claims.Schedule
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
import all spec.claims.Room.Rules
import all spec.claims.Room
import all impl.proofs.spec.claims.Room.Rules
import all impl.proofs.spec.claims.Room
import all spec.claims.Fetched
import all impl.proofs.spec.claims.Fetched
import all spec.claims.Progress.Rules
import all spec.claims.Progress
import all impl.proofs.spec.claims.Progress.Rules
import all impl.proofs.spec.claims.Progress
import all impl.proofs.Combine
import all impl.proofs.Storage.Groups
import all spec.claims.Storage
import all impl.proofs.spec.claims.Storage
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
trusts compiled code, and if every `prop_` function is proved by `#property` and every `witness_` one by `#witness`. -/

open CStyle.Ext.Api

#check_api impl.proofs.spec.Shared, spec.external.protobuf.Field, spec.external.protobuf.Coder,
  spec.model.wire.Protobuf, spec.model.wire.Protobuf.Coder,
  impl.proofs.spec.model.wire.Protobuf, impl.proofs.spec.model.wire.Protobuf.Coder,
  spec.external.fips.Sha256, spec.external.fips.Sha256.Spec, spec.external.fips.Sha256.Standard,
  spec.external.reapi.Blob, spec.external.reapi.Digest, spec.external.reapi.Upload, spec.requirements.Upload,
  impl.proofs.spec.external.reapi.Upload, spec.external.reapi.Cas.Messages, spec.external.reapi.Cas.Server,
  spec.external.reapi.Cas.History,
  spec.model.service.BlobMap,
  spec.external.grpc.Status, spec.model.service.Cas,
  spec.model.service.ByteStream, spec.model.service.Cas.Server, impl.proofs.spec.model.service.Cas,
  spec.model.cluster.Cas, impl.proofs.spec.model.cluster.Cas, spec.model.cluster.Cas.Properties,
  spec.model.service.Capabilities,
  spec.external.reapi.Tree, spec.external.reapi.ActionResult, spec.external.reapi.ActionCache.Messages,
  spec.external.reapi.ActionCache.Server, spec.external.reapi.ActionCache.History,
  spec.model.service.ActionMap, spec.model.service.ActionCache,
  spec.model.service.ActionCache.Server,
  impl.proofs.spec.model.service.ActionCache.Server,
  impl.proofs.spec.model.service.ActionCache, spec.model.service.Execution,
  impl.proofs.spec.model.service.Execution, spec.external.reapi.Action, spec.external.reapi.Execution.Messages,
  spec.external.reapi.Execution.Server, spec.external.reapi.Execution.History, spec.model.service.Execution.Server,
  impl.proofs.spec.model.service.Execution.Server,
  spec.requirements.Inputs, impl.proofs.spec.requirements.Inputs,
  spec.requirements.Workers, impl.proofs.spec.requirements.Workers, spec.requirements.Operations,
  impl.proofs.spec.requirements.Operations,
  spec.model.cluster.Execution,
  spec.model.cluster.Execution.Properties, impl.proofs.spec.model.cluster.Execution,
  spec.external.reapi.SemVer, spec.external.reapi.Capabilities.Messages, spec.external.reapi.Capabilities.Server,
  spec.model.storage.Index, impl.proofs.spec.model.storage.Index, spec.model.storage.History,
  impl.proofs.spec.model.storage.History, spec.model.storage.Server,
  impl.proofs.spec.model.storage.Server, spec.model.storage.Server.History,
  impl.proofs.spec.model.storage.Server.History, spec.requirements.Eviction,
  impl.proofs.spec.requirements.Eviction, impl.proofs.spec.requirements.Eviction.Witnesses,
  spec.requirements.Uses, impl.proofs.spec.requirements.Uses,
  impl.proofs.spec.requirements.Uses.Witnesses,
  spec.assumptions.LeanObject, impl.asm.Sha256,
  impl.asm.Sha256.Plain, impl.asm.Sha256.Call, spec.claims.Assembly.Steps, impl.proofs.asm.Words,
  impl.proofs.asm.Machine, impl.proofs.asm.Sha256, impl.Bytes, impl.proofs.Bytes, impl.Sha256.Blocks,
  impl.Sha256, impl.proofs.Sha256, impl.Hex, impl.proofs.Hex, impl.Messages, impl.proofs.Messages,
  spec.claims.Hex, impl.proofs.spec.claims.Hex,
  impl.Store, impl.proofs.Store, impl.ActionCache, spec.claims.ActionCache.Model,
  impl.proofs.ActionCache, impl.Storage, impl.proofs.Storage, spec.claims.Storage.Threads,
  impl.proofs.Storage.Model, spec.model.service.Placement, spec.requirements.Placement,
  impl.proofs.spec.requirements.Placement, impl.Placement, impl.proofs.Placement,
  impl.proofs.Placement.Model, spec.claims.Devices, impl.proofs.spec.claims.Devices, impl.Schedule, spec.claims.Schedule.History,
  impl.proofs.Schedule,
  spec.claims.Platform.Layout, impl.Platform, impl.proofs.Platform, spec.claims.Platform,
  impl.proofs.spec.claims.Platform, impl.Pool.Steps, spec.claims.Pool.History, impl.proofs.Pool,
  impl.Nodes, spec.claims.Nodes.History, spec.claims.Lost, impl.proofs.spec.claims.Lost,
  spec.claims.Refused, impl.proofs.spec.claims.Refused,
  spec.claims.Statuses.Rules, spec.claims.WhyNoWorker, impl.proofs.spec.claims.WhyNoWorker,
  spec.claims.Statuses, impl.proofs.spec.claims.Statuses, spec.claims.Queued, impl.proofs.spec.claims.Queued,
  spec.claims.Actions, impl.proofs.spec.claims.Actions, spec.claims.Lines, impl.proofs.spec.claims.Lines,
  spec.claims.Admitted, impl.proofs.spec.claims.Admitted, spec.claims.Hashing, impl.proofs.spec.claims.Hashing,
  impl.Requested, spec.claims.Requested, impl.proofs.spec.claims.Requested,
  impl.Affinity.Key, impl.proofs.Schedule.Keys, impl.Affinity, spec.claims.Affinity, impl.proofs.spec.claims.Affinity,
  spec.claims.Addresses, impl.proofs.spec.claims.Addresses,
  impl.Setup, spec.claims.Listening, impl.proofs.spec.claims.Listening,
  spec.claims.Waiting, impl.proofs.spec.claims.Waiting, spec.claims.Machines, impl.proofs.spec.claims.Machines,
  spec.claims.Schedule, impl.proofs.spec.claims.Schedule,
  spec.claims.Combine, impl.proofs.spec.claims.Combine, spec.claims.Group,
  impl.proofs.spec.claims.Group, impl.proofs.Nodes, spec.claims.Pool.Group,
  impl.proofs.Pool.Group, spec.claims.Combine.Rules, impl.proofs.Combine, impl.Plain, impl.proofs.Plain,
  spec.claims.Plain, impl.proofs.spec.claims.Plain,
  spec.claims.Metadata.Rules, spec.claims.Metadata, impl.proofs.spec.claims.Metadata, spec.claims.Progress.Rules,
  spec.claims.Progress, impl.proofs.spec.claims.Progress.Rules, impl.proofs.spec.claims.Progress,
  spec.claims.Fetched, impl.proofs.spec.claims.Fetched, spec.claims.ActionCache, impl.proofs.spec.claims.ActionCache,
  spec.claims.Room.Rules, spec.claims.Room, impl.proofs.spec.claims.Room.Rules, impl.proofs.spec.claims.Room, impl.Room, impl.Shards,
  impl.proofs.Shards, spec.claims.Shards, impl.proofs.spec.claims.Shards, impl.Shared, spec.claims.Shared.Rules,
  spec.claims.Shared.History, spec.claims.Shared, impl.proofs.Shared,
  impl.proofs.spec.claims.Shared, impl.Inputs, spec.claims.Inputs.Rules, spec.claims.Inputs, impl.proofs.Inputs,
  impl.proofs.spec.claims.Inputs, impl.Outputs, spec.claims.Outputs.Rules, spec.claims.Outputs, impl.proofs.Outputs,
  impl.proofs.spec.claims.Outputs, impl.proofs.Storage.Groups, spec.claims.Storage,
  impl.proofs.spec.claims.Storage, spec.claims.Claims

-- The rest of the server, which is tested: it has no properties, but proofs that its code relies on, such as that an index is within
-- an array, which is not looked at again when it runs.
#check_api impl.Cache, impl.Combine, impl.Driver, impl.Execution, impl.ExecutionMessages, impl.Files, impl.Frames, impl.Grpc,
  impl.Hpack, impl.HpackTables, impl.Http2, impl.Main, impl.Pool, impl.ShardServer, impl.Socket, impl.Workers

-- Our model of one store, that of the shards of a cluster, and that of one server with an action cache follow REAPI's rules for the CAS,
-- and ours: each property about any server, in these files, is proved of each.
#check_api spec.external.reapi.Cas, spec.requirements.Cas, impl.proofs.spec.external.reapi.Cas,
  impl.proofs.spec.requirements.Cas, impl.proofs.spec.model.cluster.Cas.Rules,
  impl.proofs.spec.model.service.ActionCache.Cas
  of blob_map, cluster_store, one_server

-- Our model of one server follows the rules for the action cache.
#check_api spec.external.reapi.ActionCache, spec.external.bazel.ActionCache, spec.requirements.ActionCache,
  impl.proofs.spec.external.reapi.ActionCache, impl.proofs.spec.external.bazel.ActionCache, impl.proofs.spec.requirements.ActionCache
  of one_server

-- And those for running actions.
#check_api spec.external.reapi.Execution, spec.external.bazel.Execution, spec.requirements.Execution,
  impl.proofs.spec.external.reapi.Execution, impl.proofs.spec.external.bazel.Execution, impl.proofs.spec.requirements.Execution
  of one_server

-- What our server answers to `GetCapabilities` follows REAPI's rules, Bazel's and ours.
#check_api spec.external.reapi.Capabilities, spec.external.bazel.Capabilities, spec.requirements.Capabilities,
  impl.proofs.spec.external.reapi.Capabilities, impl.proofs.spec.external.bazel.Capabilities, impl.proofs.spec.requirements.Capabilities
  of server_options

-- Our functions for the wire format follow protobuf's rules, and ours.
#check_api spec.external.protobuf.Encoding, spec.requirements.Encoding, impl.proofs.spec.external.protobuf.Encoding,
  impl.proofs.spec.requirements.Encoding
  of our_coder
