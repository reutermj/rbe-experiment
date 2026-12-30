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

/-! Builds only if every declaration of these modules depends on Lean's standard axioms alone, so
that no proof is missing (`sorry`) or trusts compiled code, and if every `prop_` function is proved
by `#property` and every `witness_` one by `#witness`. -/

open CStyle.Ext.Api

#check_api model.Proofs, model.wire.Protobuf, model.wire.Protobuf.Proofs, protobuf.Encoding,
  protobuf.Encoding.Proofs, model.service.Sha256, model.service.Sha256.Proofs, model.service.Digest,
  model.service.BlobMap, model.service.Rpc, model.service.Cas, model.service.ByteStream,
  model.service.Cas.History, model.service.Cas.Proofs, model.cluster.Cas, model.cluster.Cas.Proofs,
  model.cluster.Cas.Properties, reapi.Cas, reapi.Cas.Proofs
