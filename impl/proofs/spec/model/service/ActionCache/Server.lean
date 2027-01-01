module

public import CStyle
public import spec.model.service.ActionCache.Server
public import spec.external.reapi.ActionCache
public import impl.proofs.spec.model.service.Cas
public import impl.proofs.spec.model.service.ActionCache

/-! Proof helpers: what the calls of our model of one server do, in terms of its blobs and its results. -/

@[expose] public section

@[simp] theorem one_server_new : one_server.new_server = { cas := Cas.new, ac := ActionCache.new } := rfl
@[simp] theorem one_server_evict_blob (s : one_server) (d : Digest) :
    (one_server.evict_blob s d).2 = { s with cas := (Cas.evict s.cas d).2 } := rfl
@[simp] theorem one_server_Read (s : one_server) (q : ReadRequest) (out : ReadResponse) :
    one_server.Read s q out = Cas.Read s.cas q out := rfl
@[simp] theorem one_server_Write {S : Type} [CArray S WriteRequest] (s : one_server) (rs : S) (n : uint32_t) (out : WriteResponse) :
    one_server.Write s rs n out =
      ((Cas.Write s.cas rs n out).1, { s with cas := (Cas.Write s.cas rs n out).2.1 }, (Cas.Write s.cas rs n out).2.2) := rfl
@[simp] theorem one_server_FindMissingBlobs (s : one_server) (r : FindMissingBlobsRequest) :
    one_server.FindMissingBlobs s r = Cas.FindMissingBlobs s.cas r := rfl
@[simp] theorem one_server_evict_result (s : one_server) (d : Digest) :
    (one_server.evict_result s d).2 = { s with ac := (ActionCache.evict s.ac d).2 } := rfl
@[simp] theorem one_server_GetActionResult (s : one_server) (q : GetActionResultRequest) (out : ActionResult) :
    one_server.GetActionResult s q out = ActionCache.GetActionResult s.ac s.cas q out := rfl
@[simp] theorem one_server_UpdateActionResult (s : one_server) (q : UpdateActionResultRequest) (out : ActionResult) :
    one_server.UpdateActionResult s q out =
      (RPC_OK, { s with ac := action_map_put s.ac q.action_digest q.action_result }, q.action_result) := by
  show ((ActionCache.UpdateActionResult s.ac q out).1, { s with ac := (ActionCache.UpdateActionResult s.ac q out).2.1 },
      (ActionCache.UpdateActionResult s.ac q out).2.2) = _
  simp [UpdateActionResult_eq]

/-- What reading a blob answers is what its CAS does. -/
@[simp] theorem one_server_read_whole (s : one_server) (d : Digest) (b : Blob) : Cas.read_whole s d b = Cas.read_whole s.cas d b := rfl

/-- Uploads and evictions of blobs leave the results as they are. -/
@[simp] theorem one_server_run {S : Type} [CArray S cas_event] (s : one_server) (events : S) (n : uint32_t) :
    (Cas.run s events n).2 = { s with cas := (Cas.run s.cas events n).2 } := by
  rw [cas_run_eq, cas_run_eq]
  generalize n.toNat = k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cas_after, ih]
    generalize CArray.getU events _ = e
    simp only [cas_step]
    repeat' split
    all_goals rfl

/-- A result is complete on a server if it is on its CAS. -/
@[simp] theorem one_server_is_complete (s : one_server) (r : ActionResult) :
    ActionResult.is_complete s r = ActionResult.is_complete s.cas r :=
  is_complete_congr (server := s) (other := s.cas) (fun d => one_server_read_whole s d default) r

/-- What looking up a result finds: one that is there, and complete. -/
theorem one_server_look_up (s : one_server) (d : Digest) (x : ActionResult) : ActionCache.look_up s d x =
    match s.ac.find d with
    | none => (RPC_NOT_FOUND, x)
    | some r => if ActionResult.is_complete s.cas r then (RPC_OK, r) else (RPC_NOT_FOUND, x) := by
  exact GetActionResult_eq ..
