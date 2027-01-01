module

public import CStyle
public import spec.external.reapi.Cas.Server
public import spec.external.reapi.Cas.History
public import spec.model.service.ByteStream

/-! Our store is a CAS server, as `spec.external.reapi.Cas.Server` says what that is. It follows every rule of `spec.external.reapi.Cas` and
of `spec.requirements.Cas`: `#check_rules` in `tests/checks/Checks.lean` fails the build if one of them is not proved of it. -/

@[expose] public section

/-- All that our model of a server knows is which blobs it has, and these are its calls. -/
instance : cas_server blob_map where
  new := Cas.new
  evict := Cas.evict
  Read := Read
  Write := Write
  FindMissingBlobs := FindMissingBlobs
