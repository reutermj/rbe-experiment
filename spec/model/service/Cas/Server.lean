module

public import CStyle
public import spec.external.reapi.Cas.Server
public import spec.external.reapi.Cas.History
public import spec.model.service.ByteStream

/-! Our store is a CAS server, as `spec.external.reapi.Cas.Server` says what that is. It follows every rule of `spec.external.reapi.Cas` and
of `spec.requirements.Cas`: `#check_api` in `tests/checks/Checks.lean` fails the build if one of them is not proved of it.

All that our model of a server knows is which blobs it has. -/

open CStyle.Ext.Api

#provide cas_server with blob_map {
  .Read = Cas.Read,
  .Write = Cas.Write,
  .FindMissingBlobs = Cas.FindMissingBlobs,
  .new_server = Cas.new,
  .evict_blob = Cas.evict,
}
