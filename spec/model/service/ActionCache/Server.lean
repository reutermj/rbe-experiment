module

public import CStyle
public import spec.external.reapi.ActionCache.Server
public import spec.model.service.ActionCache

/-! Our model of one server: a CAS and an action cache. It follows every rule about the two in `spec/external/` and `spec/requirements/`:
`#check_rules` in `tests/checks/Checks.lean` fails the build if one of them is not proved of it. -/

@[expose] public section

/-- All that our model of one server knows: its blobs and its results. It is Lean because neither map is C. -/
structure one_server where
  cas : blob_map
  ac : action_map

/-- Its CAS is that of `spec.model.service.Cas.Server`. No call of the CAS changes the results. -/
instance : cas_server one_server where
  new := { cas := Cas.new, ac := ActionCache.new }
  evict server d := let r := Cas.evict server.cas d; (r.1, { server with cas := r.2 })
  Read server := Read server.cas
  Write := fun server _ _ requests n response => let r := Write server.cas requests n response; (r.1, { server with cas := r.2.1 }, r.2.2)
  FindMissingBlobs server := FindMissingBlobs server.cas

/-- Looking up a result reads the blobs, and no call of the action cache changes them. -/
instance : action_cache_server one_server where
  evict_result server d := let r := ActionCache.evict server.ac d; (r.1, { server with ac := r.2 })
  GetActionResult server := GetActionResult server.ac server.cas
  UpdateActionResult server request result :=
    let r := UpdateActionResult server.ac request result; (r.1, { server with ac := r.2.1 }, r.2.2)
