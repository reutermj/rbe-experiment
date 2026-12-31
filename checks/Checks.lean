module

import CStyle
import all model.Proofs
import all model.wire.Protobuf
import all model.wire.Protobuf.Proofs
import all protobuf.Encoding
import all protobuf.Encoding.Proofs
import all model.service.Sha256
import all model.service.Sha256.Proofs
import all model.service.Digest
import all model.service.BlobMap
import all model.service.Rpc
import all model.service.Cas
import all model.service.ByteStream
import all model.service.Cas.History
import all model.service.Cas.Proofs
import all model.cluster.Cas
import all model.cluster.Cas.Proofs
import all model.cluster.Cas.Properties
import all reapi.Cas
import all reapi.Cas.Proofs
import all model.service.Capabilities
import all model.service.ActionResult
import all model.service.ActionCache
import all model.service.ActionCache.Proofs
import all reapi.Capabilities
import all reapi.Capabilities.Proofs
import all reapi.ActionCache
import all reapi.ActionCache.Proofs
import all clients.bazel.Capabilities
import all clients.bazel.Capabilities.Proofs
import all clients.bazel.ActionCache
import all clients.bazel.ActionCache.Proofs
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

/-! Builds only if every declaration of these modules depends on Lean's standard axioms alone, so
that no proof is missing (`sorry`) or trusts compiled code, and if every `prop_` function is proved
by `#property` and every `witness_` one by `#witness`.

And only if the properties say enough: if no other function satisfies them, for each function they
call but the exceptions listed here. An exception is a function whose C has to be read, or that has
too few properties so far. -/

open CStyle.Ext.Api

#check_api model.Proofs, model.wire.Protobuf, model.wire.Protobuf.Proofs, protobuf.Encoding,
  protobuf.Encoding.Proofs, model.service.Sha256, model.service.Sha256.Proofs, model.service.Digest,
  model.service.BlobMap, model.service.Rpc, model.service.Cas, model.service.ByteStream,
  model.service.Cas.History, model.service.Cas.Proofs, model.cluster.Cas, model.cluster.Cas.Proofs,
  model.cluster.Cas.Properties, reapi.Cas, reapi.Cas.Proofs, model.service.Capabilities,
  model.service.ActionResult, model.service.ActionCache, model.service.ActionCache.Proofs,
  reapi.Capabilities, reapi.Capabilities.Proofs, reapi.ActionCache, reapi.ActionCache.Proofs,
  clients.bazel.Capabilities, clients.bazel.Capabilities.Proofs, clients.bazel.ActionCache,
  clients.bazel.ActionCache.Proofs, asm.X86, asm.Sha256, asm.Sha256.Call,
  asm.Sha256.Proofs, impl.Bytes, impl.Bytes.Proofs, impl.Sha256.Blocks, impl.Sha256,
  impl.Sha256.Proofs, impl.Hex, impl.Hex.Proofs, impl.Messages, impl.Messages.Proofs, impl.Store,
  impl.Store.Proofs

-- What an encoder's caller has to see to, and the size of a buffer: they are part of what the
-- properties say.
#check_pins protobuf.Encoding except varint_fits, buffer_size

-- Constants, whose values are gRPC's or free, and the spec of SHA-256. Then the functions that are
-- still to be pinned: a wrong one may satisfy every property. Nothing at all is known of `tree_of`, an
-- `opaque` that this does not list.
#check_pins reapi.Cas, model.cluster.Cas.Properties, reapi.Capabilities, reapi.ActionCache,
  clients.bazel.Capabilities, clients.bazel.ActionCache except
  RPC_OK, RPC_INVALID_ARGUMENT, RPC_NOT_FOUND, RPC_OUT_OF_RANGE, CAS_WRITE, CAS_EVICT, NUM_SHARDS,
  sha256,
  digest_of, digest_equal, digest_matches, blob_equal, digests_contain, empty_blob,
  write_names_blob, write_data, read_whole, cas_events_evict,
  FindMissingBlobs, Read, Write, cas_new, cas_evict, cas_run,
  GetActionResult, UpdateActionResult, ac_new,
  GetCapabilities, bazel_supported, bazel_client_of, bazel_common_version,
  cluster_FindMissingBlobs, cluster_Read, cluster_Write, cluster_evict, cluster_run
