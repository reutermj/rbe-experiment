module

public import CStyle
public import spec.requirements.Uses
public import impl.proofs.spec.model.storage.Server.History
import impl.proofs.spec.model.service.ActionCache
import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do

/-! Proves the properties of `spec.requirements.Uses`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

theorem is_empty_blob_eq (key : index_key) : Server.is_empty_blob key = decide (key = Server.blob_key (Digest.of Blob.empty)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, blob_key_iff]
  simp only [Server.is_empty_blob, is_same_digest_eq]
  cases key.is_result <;> simp [eq_comm]

theorem Put.pair {ix key size r g} (p : Put ix key size r g) : Put ix key size (true, r.2) g :=
  ⟨rfl, p.wf, p.newest, p.limit, p.ents, p.bytes, p.all, p.least⟩

/-- What clients see is there if the maps have it, or it is the empty blob. -/
theorem server_has_eq (s : server_state) (key : index_key) :
    Server.has s.2.1 s.2.2 key = (has s key || Server.is_empty_blob key) := by
  cases hr : key.is_result
  · simp only [Server.has, has, Server.is_empty_blob, hr, read_whole_ok, Cas.has, is_digest_of_eq, is_same_digest_eq]
    simp [Bool.or_comm]
  · simp [Server.has, has, Server.is_empty_blob, hr]

#property prop_clients_see_what_the_index_has by
  intro limit S _ events n key
  have h := good_run limit events n
  simp only [prop_clients_see_what_the_index_has]
  rw [server_has_eq, h.same]
  simp

#property prop_calls_stay_within_the_limit by
  intro limit S _ events n
  have h := (good_run limit events n).tidy
  simp only [prop_calls_stay_within_the_limit]
  exact (index_fits_iff _ h.wf limit).mpr h.bytes

#property prop_each_key_counts_once by
  intro limit S _ events n i j
  have h := (good_run limit events n).tidy
  simp only [prop_each_key_counts_once]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2.1 = ix at h ⊢
  by_cases hi : i < j
  · by_cases hj : j < ix.n
    · simp [index_key_equal_eq, keys_differ h.wf h.keys hi hj]
    · simp [UInt64.not_lt.mp hj]
  · simp [UInt64.not_lt.mp hi]

/-! ## Answers -/

#property prop_FindMissingBlobs_answers_as_the_service by
  intro limit S _ events n request i
  simp only [prop_FindMissingBlobs_answers_as_the_service, server_FindMissingBlobs_eq, is_same_digest_eq]
  simp

#property prop_Read_answers_as_the_service by
  intro limit S _ events n request
  simp only [prop_Read_answers_as_the_service, server_Read_eq, is_same_blob_self]
  simp

theorem can_fit_iff (limit size : UInt64) : Server.can_fit limit size = true ↔ fits size limit := by
  have h : ENTRY_OVERHEAD.toNat = 256 := rfl
  have h0 : Server.can_fit limit size = (decide (ENTRY_OVERHEAD ≤ limit) && decide (size ≤ limit - ENTRY_OVERHEAD)) := by
    simp [Server.can_fit]
  rw [h0]
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, h]
  constructor
  · rintro ⟨h1, h2⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (h ▸ h1)), h] at h2
    omega
  · intro h1
    have h2 : 256 ≤ limit.toNat := by omega
    refine ⟨h2, ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (h ▸ h2)), h]
    omega

/-- A `Write` that fails changes nothing. -/
theorem Write_refused {T : Type} [CArray T WriteRequest] (cas : blob_map) (rs : T) (n : uint32_t) (x : WriteResponse)
    (h : (Cas.Write cas rs n x).1 ≠ RPC_OK) : (Cas.Write cas rs n x).2 = (cas, x) := by
  rw [Write_eq] at h ⊢
  revert h
  repeat' split
  all_goals first | exact fun _ => rfl | exact fun h => absurd rfl h

theorem has_named (s : server_state) (d : Digest) : Server.has s.2.1 s.2.2 (Server.blob_key d) = Cas.has s.2.1 d := by
  simp [Server.has, show (Server.blob_key d).is_result = false from rfl, read_whole_ok, show (Server.blob_key d).digest = d from rfl]

#property prop_Write_answers_as_the_service_if_it_fits by
  intro limit S _ events n T _ requests m
  have h := good_run limit events n
  simp only [prop_Write_answers_as_the_service_if_it_fits]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h ⊢
  rw [server_Write_eq, has_named]
  have hf := can_fit_iff limit (CArray.get requests 0).resource.size_bytes.toUInt64
  have hr := Write_refused s.2.1 requests m default
  generalize Cas.Write s.2.1 requests m default = w at hr
  by_cases h1 : w.1 = RPC_OK
  · by_cases h2 : Cas.has s.2.1 (CArray.get requests 0).resource = true
    · simp [h1, h2]
    · rcases server_put_spec h.tidy (Server.blob_key (CArray.get requests 0).resource)
        (CArray.get requests 0).resource.size_bytes.toUInt64 with ⟨h3, -, g, p⟩ | ⟨h3, hp⟩
      · simp [h1, h2, CStyle.CCast.cast, hf.mpr h3, p.ok]
      · simp [h1, h2, CStyle.CCast.cast, Bool.eq_false_iff.mpr ((not_congr hf).mpr h3), hp]
  · simp [h1, hr h1]

#property prop_GetActionResult_answers_as_the_service by
  intro limit S _ events n request
  have h := (good_run limit events n).tidy
  simp only [prop_GetActionResult_answers_as_the_service]
  obtain ⟨ix', h1, -⟩ := server_GetActionResult_eq h.wf h.keys (Server.run (index_new limit) Cas.new ActionCache.new events n).2.2.1
    (Server.run (index_new limit) Cas.new ActionCache.new events n).2.2.2 request default
  rw [h1]
  simp [same_result_self]

#property prop_UpdateActionResult_answers_as_the_service_if_it_fits by
  intro limit S _ events n request size
  have h := good_run limit events n
  simp only [prop_UpdateActionResult_answers_as_the_service_if_it_fits]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h ⊢
  rw [server_UpdateActionResult_eq]
  have hf := can_fit_iff limit size
  rcases server_put_spec h.tidy (Server.result_key request.action_digest) size with ⟨h3, -, g, p⟩ | ⟨h3, hp⟩
  · simp [hf.mpr h3, p.ok, UpdateActionResult_eq, same_result_self]
  · simp [Bool.eq_false_iff.mpr ((not_congr hf).mpr h3), hp]

/-! ## What is stored -/

theorem same_stored_self (cas : blob_map) (ac : action_map) (key : index_key) :
    Server.have_same cas ac cas ac key = true := by
  simp [Server.have_same, is_same_blob_self, same_result_self]

/-- What survives evictions is what was there before them. -/
theorem same_stored_dropped (ix : storage_index) (hw : ix.Wf) (cas : blob_map) (ac : action_map) (key : index_key)
    (h : has (ix, (Server.drop_evicted ix cas ac).2) key = true ∨ Server.is_empty_blob key = true)
    (hs : has (ix, cas, ac) key = true ∨ Server.is_empty_blob key = true) :
    Server.have_same (Server.drop_evicted ix cas ac).2.1 (Server.drop_evicted ix cas ac).2.2 cas ac key = true := by
  obtain ⟨h1, h2⟩ := server_drop_evicted_eq ix hw cas ac
  generalize (Server.drop_evicted ix cas ac).2 = r at h h1 h2 ⊢
  obtain ⟨kind, d⟩ := key
  cases kind
  · have e : stored r.1 d = stored cas d := by
      by_cases he : d = Digest.of Blob.empty
      · simp [stored, he]
      · have he' : Server.is_empty_blob ⟨false, d⟩ = false := by simp [Server.is_empty_blob, is_same_digest_eq, he]
        simp only [he', Bool.false_eq_true, or_false, has, blob_map_has, ite_false] at h hs
        simp only [stored, he, ite_false]
        rw [h1] at h ⊢
        split at h
        · rename_i hx
          rw [ite_eq_left hx, blob_map_get]
          cases hc : cas.find d <;> simp [hc] at hs ⊢
        · simp at h
    simp [Server.have_same, Server.has, read_whole_eq, e, is_same_blob_self]
  · have he' : Server.is_empty_blob ⟨true, d⟩ = false := by simp [Server.is_empty_blob]
    simp only [he', Bool.false_eq_true, or_false, has, action_map_has, ite_true] at h hs
    have e : r.2.find d = ac.find d := by
      rw [h2] at h ⊢
      split at h
      · rename_i hx
        rw [ite_eq_left hx, action_map_get]
        cases hc : ac.find d <;> simp [hc] at hs ⊢
      · simp at h
    simp [Server.have_same, Server.has, action_map_has, action_map_get, e, same_result_self]

/-- The index has the size of what was just stored. -/
theorem Put.size {ix key size r g} (h : Put ix key size r g) (hd : (r.2.ents.map (·.key)).Nodup) :
    index_size r.2 key = size := by
  rw [index_size_eq _ _ h.wf hd]
  exact look_of_mem hd ((h.mem ⟨key, size, ix.newest⟩).mpr (.inr rfl))

/-- After `key` was stored, it is there, and all that is there is what was stored. -/
theorem stored_after_put {limit k key size r g} {s : server_state} (h : Good limit k s) (p : Put s.1 key size r g)
    (cas : blob_map) (ac : action_map) (keeps : ∀ o, has s o = true → has (r.2, cas, ac) o = true)
    (new : has (r.2, cas, ac) key = true) :
    let d := (Server.drop_evicted r.2 cas ac).2
    Server.has d.1 d.2 key = true ∧
      ∀ o, Server.has d.1 d.2 o = true → Server.have_same d.1 d.2 cas ac o = true := by
  have hs := dropped_same _ p.wf cas ac
  have h1 := fun o => server_has_eq (r.2, (Server.drop_evicted r.2 cas ac).2) o
  refine ⟨?_, fun o ho => ?_⟩
  · refine (h1 key).trans ?_
    rw [hs, (index_has_iff _ _ p.wf).mpr ⟨_, (p.mem _).mpr (.inr rfl), rfl⟩]
    rfl
  · have h2 := (h1 o).symm.trans ho
    rw [Bool.or_eq_true] at h2
    refine same_stored_dropped _ p.wf cas ac o h2 (h2.imp_left fun h3 => ?_)
    rw [hs, index_has_iff _ _ p.wf] at h3
    obtain ⟨e, he, rfl⟩ := h3
    rcases (p.mem e).mp he with ⟨he, -⟩ | rfl
    · exact keeps _ ((h.same _).trans ((index_has_iff _ _ h.tidy.wf).mpr ⟨e, he, rfl⟩))
    · exact new

/-- `Write` removes nothing, and has the blob if it succeeds. -/
theorem Write_has {T : Type} [CArray T WriteRequest] (cas : blob_map) (rs : T) (n : uint32_t) (x : WriteResponse) :
    (∀ d, blob_map_has cas d = true → blob_map_has (Cas.Write cas rs n x).2.1 d = true) ∧
      ((Cas.Write cas rs n x).1 = RPC_OK → Cas.has cas (CArray.get rs 0).resource = false →
        blob_map_has (Cas.Write cas rs n x).2.1 (CArray.get rs 0).resource = true) := by
  constructor
  · intro d hd
    rcases Write_store cas rs n x with h | ⟨b, -, h⟩ <;> rw [h]
    · exact hd
    · by_cases he : d = Digest.of b <;> simp [blob_map_has, blob_map_put, he] at hd ⊢
      exact hd
  · rw [Write_eq]
    intro h1 h2
    rw [cas_has_eq] at h2
    revert h1
    have h3 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
    repeat' split
    all_goals simp_all [blob_map_has, blob_map_put]

#property prop_Write_stores_as_the_service by
  intro limit S _ events n T _ requests m key
  have h := good_run limit events n
  simp only [prop_Write_stores_as_the_service, index_key_equal_eq]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h ⊢
  rw [server_Write_eq, has_named]
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  obtain ⟨w1, w2⟩ := Write_has s.2.1 requests m default
  generalize Cas.Write s.2.1 requests m default = w at w1 w2 ⊢
  by_cases h1 : w.1 = RPC_OK
  · by_cases h2 : Cas.has s.2.1 (CArray.get requests 0).resource = true
    · simp [h1, h2, same_stored_self]
    · rcases server_put_spec h.tidy (Server.blob_key (CArray.get requests 0).resource)
        (CArray.get requests 0).resource.size_bytes.toUInt64 with ⟨-, hb, g, p⟩ | ⟨-, hp⟩
      · have hz := p.size (h.tidy.puts p hb).keys
        obtain ⟨n1, n2⟩ := stored_after_put h p w.2.1 s.2.2 (fun o ho => by
          cases hr : o.is_result <;> simp only [has, hr, Bool.false_eq_true, ite_false, ite_true] at ho ⊢
          · exact w1 _ ho
          · exact ho) (w2 h1 (by simpa using h2))
        have n2 := n2 key
        have p1 := p.ok
        simp only [ne_eq, h1, not_true_eq_false, ite_false, h2, p1, ite_true]
        generalize Server.put s.1 (Server.blob_key (CArray.get requests 0).resource)
          (CArray.get requests 0).resource.size_bytes.toUInt64 = q at *
        generalize (Server.drop_evicted q.2 w.2.1 s.2.2).2 = u at *
        by_cases hk : key = Server.blob_key (CArray.get requests 0).resource
        · subst hk
          simp [h2, hz, n1, n2 n1, ENTRY_OVERHEAD, CStyle.CCast.cast,
            show ∀ d, (Server.blob_key d).digest = d from fun _ => rfl]
        · cases hu : Server.has u.1 u.2 key
          · simp [h2, hk, hu]
          · simp [h2, hk, hu, n2 hu]
      · simp [h1, h2, hp, h0, same_stored_self]
  · simp [h1, same_stored_self]

#property prop_UpdateActionResult_stores_as_the_service by
  intro limit S _ events n request size key
  have h := good_run limit events n
  simp only [prop_UpdateActionResult_stores_as_the_service, index_key_equal_eq, UpdateActionResult_eq]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h ⊢
  rw [server_UpdateActionResult_eq]
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  rcases server_put_spec h.tidy (Server.result_key request.action_digest) size with ⟨-, hb, g, p⟩ | ⟨-, hp⟩
  · have hz := p.size (h.tidy.puts p hb).keys
    obtain ⟨n1, n2⟩ := stored_after_put h p s.2.1 (action_map_put s.2.2 request.action_digest request.action_result)
      (fun o ho => by
        cases hr : o.is_result <;> simp only [has, hr, Bool.false_eq_true, ite_false, ite_true] at ho ⊢
        · exact ho
        · by_cases he : o.digest = request.action_digest <;> simp [action_map_has, action_map_put, he] at ho ⊢
          exact ho)
      (by simp [has_result, action_map_has, action_map_put])
    have n2 := n2 key
    have p1 := p.ok
    simp only [p1, ite_true]
    generalize Server.put s.1 (Server.result_key request.action_digest) size = q at *
    generalize (Server.drop_evicted q.2 s.2.1 _).2 = u at *
    by_cases hk : key = Server.result_key request.action_digest
    · subst hk
      simp [hz, n1, n2 n1, ENTRY_OVERHEAD]
    · cases hu : Server.has u.1 u.2 key
      · simp [hk]
      · simp [hk, n2 hu]
  · simp [hp, h0, same_stored_self]

/-- What takes more than fits next to the others, without what `key0` had, is all that evicts. -/
theorem evicts {limit k e key} {s r : server_state} (h : Good limit k s) (f : Effect (event_stores limit e) s r)
    (h1 : Server.has s.2.1 s.2.2 key = true) (h2 : Server.has r.2.1 r.2.2 key = false) :
    ∃ key0 size, event_stores limit e key0 (size + 256) ∧
      Server.can_fit (limit - (index_bytes s.1 - index_size s.1 key0)) size = false := by
  rw [server_has_eq] at h1 h2
  rw [Bool.or_eq_false_iff] at h2
  rw [h2.2, Bool.or_false] at h1
  cases f with
  | use q t same => rw [has, same] at h2; exact absurd (h1.symm.trans h2.1) (by decide)
  | group eq => subst eq; exact absurd (h1.symm.trans h2.1) (by decide)
  | put key0 size0 g big p same st _ _ =>
    have hst : ∃ size, size0 = size + 256 ∧ fits size limit := by
      rcases st with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ <;> exact ⟨_, h3, h4⟩
    obtain ⟨size, rfl, hf⟩ := hst
    have hz := index_size_eq s.1 key0 h.tidy.wf h.tidy.keys
    refine ⟨key0, size, st, Bool.eq_false_iff.mpr fun hc => ?_⟩
    · rw [can_fit_iff, index_bytes_eq _ h.tidy.wf, hz, ← sizes_without _ _ h.tidy.keys] at hc
      have h3 : total (s.1.ents.filter fun e => e.key != key0) ≤ limit.toNat :=
        Nat.le_trans (total_filter _ _) h.tidy.bytes
      have h4 := sizes_total h3
      have h5 := UInt64.toNat_lt limit
      have h6 : (size + 256).toNat = size.toNat + 256 := by
        unfold fits at hf
        rw [UInt64.toNat_add, show (256 : UInt64).toNat = 256 from rfl]; omega
      have h7 : size + 256 ≤ limit := UInt64.le_iff_toNat_le.mpr (by rw [h6]; exact hf)
      have h8 := p.all (by
        rw [← sizes_without _ _ h.tidy.keys, h.tidy.limit, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h7, h4, h6]
        unfold fits at hc
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (h4 ▸ h3)), h4] at hc
        omega)
      rw [h.same, index_has_iff _ _ h.tidy.wf] at h1
      obtain ⟨a, ha, rfl⟩ := h1
      have h9 : has r a.key = true := by
        rw [same, index_has_iff _ _ p.wf, h8]
        by_cases hk : a.key = key0
        · exact ⟨⟨key0, size + 256, s.1.newest⟩, by simp, hk.symm⟩
        · exact ⟨a, by simp [ha, hk], rfl⟩
      exact absurd (h9.symm.trans h2.1) (by decide)

#property prop_only_uploads_without_room_evict by
  intro limit S _ events n event key
  have h := good_run limit events n
  simp only [prop_only_uploads_without_room_evict]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h ⊢
  have e := server_apply_effect h event
  generalize (Server.happen s.1 s.2.1 s.2.2 event).2 = r at e ⊢
  cases h1 : Server.has s.2.1 s.2.2 key
  · simp
  cases h2 : Server.has r.2.1 r.2.2 key
  · obtain ⟨key0, size, h4, h5⟩ := evicts h e h1 h2
    rcases h4 with ⟨he, rfl, h6, -⟩ | ⟨he, rfl, h6, -⟩
    · obtain rfl := (UInt64.add_left_inj 256).mp h6
      simpa [he, Server.stored_key, Server.stored_size, CStyle.CCast.cast] using h5
    · obtain rfl := (UInt64.add_left_inj 256).mp h6
      simpa [he, Server.stored_key, Server.stored_size] using h5
  · simp

/-! ## What counts as a use -/

theorem blob_in_eq {T : Type} [CArray T Digest] (ds : T) (n : uint32_t) (key : index_key) :
    blob_in ds n.toNat key = (!key.is_result && Digest.is_among ds n key.digest) := by
  rw [Bool.eq_iff_iff, blob_in, decide_eq_true_iff, Bool.and_eq_true, has_digest_iff]
  simp only [blob_key_iff, UInt32.lt_iff_toNat_lt]
  cases key.is_result <;> simp

/-- `Tree.one_contains` finds a tree with the file. -/
theorem trees_contain_iff {T : Type} [CArray T Digest] (cas : blob_map) (ds : T) (n : uint32_t) (d : Digest) :
    Tree.one_contains cas ds n d = true ↔ ∃ i : uint32_t, i < n ∧
      let tree := tree_at cas (CArray.getU ds (UInt32.toUSize i))
      Digest.is_among tree.files tree.n_files d = true := by
  unfold Tree.one_contains
  refine (Bool.eq_iff_iff.mp (search_loop cas n (fun cas i =>
    let tree := tree_at cas (CArray.getU ds (UInt32.toUSize i))
    Digest.is_among tree.files tree.n_files d) true (fun s => ?_) fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> simp [searching, hi, tree_at] <;> split <;> simp_all
  · cases s.1 <;> rfl
  · simp

theorem tree_file_in_eq {T : Type} [CArray T Digest] (cas : blob_map) (ds : T) (n : uint32_t) (key : index_key) :
    tree_file_in cas ds n.toNat key = (!key.is_result && Tree.one_contains cas ds n key.digest) := by
  rw [Bool.eq_iff_iff, tree_file_in, decide_eq_true_iff, Bool.and_eq_true, trees_contain_iff]
  simp only [blob_in_eq, UInt32.lt_iff_toNat_lt]
  cases key.is_result <;> simp

theorem result_refers_to_eq (cas : blob_map) (r : ActionResult) (d : Digest) :
    ActionResult.refers_to cas r d = ((r.has_stdout_digest && decide (r.stdout_digest = d)) ||
      (r.has_stderr_digest && decide (r.stderr_digest = d)) ||
      Digest.is_among r.output_files r.n_output_files d ||
      (Digest.is_among r.output_directories r.n_output_directories d ||
        Tree.one_contains cas r.output_directories r.n_output_directories d)) := by
  simp only [ActionResult.refers_to, is_same_digest_eq]
  generalize Digest.is_among r.output_files r.n_output_files d = b1
  generalize Digest.is_among r.output_directories r.n_output_directories d = b2
  generalize Tree.one_contains cas r.output_directories r.n_output_directories d = b3
  cases r.has_stdout_digest <;> cases r.has_stderr_digest <;> by_cases h1 : r.stdout_digest = d <;>
    by_cases h2 : r.stderr_digest = d <;> cases b1 <;> cases b2 <;> simp [h1, h2]

/-- What `server_GetActionResult` uses is what the result needs. -/
theorem needs_eq (cas : blob_map) (d : Digest) (r : ActionResult) (key : index_key) :
    needs cas d r key = ActionResult.needs cas d r key := by
  obtain ⟨kind, x⟩ := key
  simp only [needs, ActionResult.needs, result_refers_to_eq, blob_in_eq, tree_file_in_eq, is_same_digest_eq]
  cases kind <;> simp [blob_key_iff, result_key_iff, eq_comm (a := x)]

theorem event_uses_eq (s : server_state) (e : server_event) (key : index_key) : Server.uses s.1 s.2.1 s.2.2 e key =
    if e.kind = SERVER_FIND_MISSING then (!key.is_result && Server.has s.2.1 s.2.2 key) &&
      Digest.is_among e.find_missing.blob_digests e.find_missing.n_blob_digests key.digest
    else if e.kind = SERVER_READ then
      decide ((Cas.Read s.2.1 e.read default).1 = RPC_OK) && decide (key = Server.blob_key e.read.resource) &&
        Server.has s.2.1 s.2.2 key
    else if e.kind = SERVER_WRITE then
      decide ((server_Write s.1 s.2.1 s.2.2 e.writes e.n_writes default).1 = RPC_OK) &&
        decide (key = Server.blob_key (CArray.get e.writes 0).resource)
    else if e.kind = SERVER_GET_RESULT then
      let r := server_GetActionResult s.1 s.2.1 s.2.2 e.get_result default
      decide (r.1 = RPC_OK) && ActionResult.needs s.2.1 e.get_result.action_digest r.2.2 key
    else if e.kind = SERVER_UPDATE_RESULT then
      decide ((server_UpdateActionResult s.1 s.2.1 s.2.2 e.update_result e.result_size default).1 = RPC_OK) &&
        decide (key = Server.result_key e.update_result.action_digest)
    else false := by
  simp only [Server.uses, beq_iff_eq, index_key_equal_eq]
  repeat' split
  all_goals simp_all

theorem event_may_use_eq (s : server_state) (e : server_event) (key : index_key) :
    Server.may_use s.1 s.2.1 s.2.2 e key = (Server.uses s.1 s.2.1 s.2.2 e key || (Server.has s.2.1 s.2.2 key &&
      if e.kind = SERVER_READ then decide (key = Server.blob_key e.read.resource)
      else if e.kind = SERVER_WRITE then decide (key = Server.blob_key (CArray.get e.writes 0).resource)
      else if e.kind = SERVER_GET_RESULT then
        ActionResult.needs s.2.1 e.get_result.action_digest (action_map_get s.2.2 e.get_result.action_digest) key
      else if e.kind = SERVER_UPDATE_RESULT then decide (key = Server.result_key e.update_result.action_digest)
      else false)) := by
  simp only [Server.may_use, beq_iff_eq, index_key_equal_eq]
  cases Server.uses s.1 s.2.1 s.2.2 e key <;> cases Server.has s.2.1 s.2.2 key
  · simp
  · repeat' split
    all_goals first | rfl | simp_all
  · simp
  · simp

/-- What the calls here use: of those that fail, only `Read` uses what it names. -/
@[expose] def really_uses (s : server_state) (e : server_event) (key : index_key) : Bool :=
  if e.kind = SERVER_READ then Server.may_use s.1 s.2.1 s.2.2 e key else Server.uses s.1 s.2.1 s.2.2 e key

/-- What counts as a use, with or without what failed. -/
@[expose] def counts (failed : Bool) (s : server_state) (e : server_event) (key : index_key) : Bool :=
  if failed then Server.may_use s.1 s.2.1 s.2.2 e key else Server.uses s.1 s.2.1 s.2.2 e key

theorem uses_really {s : server_state} {e : server_event} {key : index_key} (h : counts false s e key = true) :
    really_uses s e key = true := by
  have h : Server.uses s.1 s.2.1 s.2.2 e key = true := h
  rw [really_uses, event_may_use_eq, h]; simp

theorem really_may {s : server_state} {e : server_event} {key : index_key} (h : really_uses s e key = true) :
    counts true s e key = true := by
  show Server.may_use s.1 s.2.1 s.2.2 e key = true
  rw [really_uses] at h
  split at h
  · exact h
  · rw [event_may_use_eq, h]; rfl

theorem really_uses_eq (s : server_state) (e : server_event) (key : index_key) : really_uses s e key =
    if e.kind = SERVER_FIND_MISSING then (!key.is_result && Server.has s.2.1 s.2.2 key) &&
      Digest.is_among e.find_missing.blob_digests e.find_missing.n_blob_digests key.digest
    else if e.kind = SERVER_READ then decide (key = Server.blob_key e.read.resource) && Server.has s.2.1 s.2.2 key
    else if e.kind = SERVER_WRITE then
      decide ((server_Write s.1 s.2.1 s.2.2 e.writes e.n_writes default).1 = RPC_OK) &&
        decide (key = Server.blob_key (CArray.get e.writes 0).resource)
    else if e.kind = SERVER_GET_RESULT then
      let r := server_GetActionResult s.1 s.2.1 s.2.2 e.get_result default
      decide (r.1 = RPC_OK) && ActionResult.needs s.2.1 e.get_result.action_digest r.2.2 key
    else if e.kind = SERVER_UPDATE_RESULT then
      decide ((server_UpdateActionResult s.1 s.2.1 s.2.2 e.update_result e.result_size default).1 = RPC_OK) &&
        decide (key = Server.result_key e.update_result.action_digest)
    else false := by
  rw [really_uses]
  split
  · rename_i h
    have h1 : SERVER_READ ≠ SERVER_FIND_MISSING := by decide
    rw [event_may_use_eq, event_uses_eq]
    simp only [h, h1, ite_true, ite_false]
    cases Server.has s.2.1 s.2.2 key <;> by_cases hk : key = Server.blob_key e.read.resource <;> simp [hk]
  · rename_i h
    rw [event_uses_eq]
    simp only [h, ite_false]

/-- What one event does to the index, in terms of what it uses and stores. -/
inductive Step (limit : UInt64) (e : server_event) (s : server_state) (ix : storage_index) : Prop
  | touch (p : index_key → Bool) (kind : e.kind ≠ SERVER_START_GROUP) (t : Touch p s.1 ix)
      (uses : ∀ key, key ≠ Server.blob_key (Digest.of Blob.empty) →
        really_uses s e key = (p key && index_has s.1 key))
      (refused : e.kind = SERVER_UPDATE_RESULT → ¬ fits e.result_size limit)
  | put (g : Nat) (kind : e.kind = SERVER_WRITE ∨ e.kind = SERVER_UPDATE_RESULT)
      (p : Put s.1 (Server.stored_key e) (Server.stored_size e + 256) (true, ix) g) (fit : fits (Server.stored_size e) limit)
      (uses : ∀ key, really_uses s e key = decide (key = Server.stored_key e))
  | group (kind : e.kind = SERVER_START_GROUP) (eq : ix = (index_start_group s.1).2)
      (uses : ∀ key, really_uses s e key = false)

/-- A key that is not the empty blob's is there if the index has it. -/
theorem server_has_index {limit k} {s : server_state} (h : Good limit k s) {key : index_key}
    (hk : key ≠ Server.blob_key (Digest.of Blob.empty)) : Server.has s.2.1 s.2.2 key = index_has s.1 key := by
  rw [server_has_eq, h.same, is_empty_blob_eq]; simp [hk]

/-- What a result needs is there, if a client gets it. -/
theorem needed_there (cas : blob_map) (ac : action_map) (q : GetActionResultRequest) {key : index_key}
    (h : (ActionCache.GetActionResult ac cas q default).1 = RPC_OK)
    (hk : ActionResult.needs cas q.action_digest (ActionCache.GetActionResult ac cas q default).2 key = true) :
    Server.has cas ac key = true := by
  have h0 : RPC_NOT_FOUND ≠ RPC_OK := by decide
  rw [GetActionResult_eq] at h hk
  cases hf : ac.find q.action_digest with
  | none => simp [hf, h0] at h
  | some r =>
    cases hr : ActionResult.is_complete cas r
    · simp [hf, hr, h0] at h
    simp only [hf, hr, ite_true] at hk
    obtain ⟨kind, d⟩ := key
    cases kind
    · suffices hd : Cas.has cas d = true by simp [Server.has, read_whole_ok, hd]
      have hk : ActionResult.refers_to cas r d = true := by simpa [ActionResult.needs] using hk
      rw [result_refers_to_eq] at hk
      simp only [cas_has_result_eq, Bool.and_eq_true, cas_has_all_iff, are_complete_iff] at hr
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
      have tree {i : uint32_t} (hi : i < r.n_output_directories) := by
        have := h4 i hi
        rw [cas_has_tree_eq _ _ default, Bool.and_eq_true, Bool.and_eq_true, cas_has_all_iff] at this
        exact this
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, has_digest_iff, trees_contain_iff] at hk
      rcases hk with ((⟨hs, rfl⟩ | ⟨hs, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · simpa [hs] using h1
      · simpa [hs] using h2
      · exact h3 i hi
      · exact (tree hi).1
      · exact (tree hi).2.2 j hj
    · have hk : d = q.action_digest := by simpa [ActionResult.needs, is_same_digest_eq] using hk
      simp [Server.has, action_map_has, hk, hf]

/-- A call that uses blobs alone, or a result with its blobs, changes no more than their groups. -/
theorem server_step {limit k} {s : server_state} (h : Good limit k s) (e : server_event) :
    Step limit e s (Server.happen s.1 s.2.1 s.2.2 e).2.1 := by
  have hu := really_uses_eq s e
  have hx := h.tidy
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  have k1 : SERVER_WRITE ≠ SERVER_UPDATE_RESULT := by decide
  rw [server_apply_eq]
  by_cases c1 : e.kind = SERVER_FIND_MISSING
  · simp only [c1, ite_true] at hu ⊢
    refine .touch _ (by rw [c1]; decide) (server_use_blobs_touch hx.wf hx.keys _ _) (fun key hk => ?_)
      (by rw [c1]; exact fun h => absurd h (by decide))
    rw [hu, server_has_index h hk, blob_in_eq]
    cases key.is_result <;> simp [Bool.and_comm]
  simp only [c1, ite_false] at hu ⊢
  by_cases c2 : e.kind = SERVER_READ
  · simp only [c2, ite_true] at hu ⊢
    refine .touch _ (by rw [c2]; decide) (index_use_touch hx.wf hx.keys _) (fun key hk => ?_)
      (by rw [c2]; exact fun h => absurd h (by decide))
    rw [hu, server_has_index h hk]
  simp only [c2, ite_false] at hu ⊢
  by_cases c3 : e.kind = SERVER_WRITE
  · have hg : e.kind ≠ SERVER_START_GROUP := by rw [c3]; decide
    have hr : e.kind = SERVER_UPDATE_RESULT → ¬ fits e.result_size limit := fun h => absurd (c3.symm.trans h) k1
    simp only [c3, ite_true] at hu ⊢
    rw [server_Write_eq] at hu ⊢
    generalize Cas.Write s.2.1 e.writes e.n_writes default = w at hu ⊢
    by_cases h1 : w.1 = RPC_OK
    · by_cases h2 : Cas.has s.2.1 (CArray.get e.writes 0).resource = true
      · simp only [h1, h2, ne_eq, not_true_eq_false, ite_true, ite_false, decide_true, Bool.true_and] at hu ⊢
        refine .touch _ hg (index_use_touch hx.wf hx.keys _) (fun key hk => ?_) hr
        rw [hu]
        by_cases h3 : key = Server.blob_key (CArray.get e.writes 0).resource
        · have := (server_has_index h hk).symm
          rw [h3, has_named, h2] at this
          rw [h3, this]; simp
        · rw [decide_eq_false h3, Bool.false_and]
      · have hs : Server.stored_size e = (CArray.get e.writes 0).resource.size_bytes.toUInt64 := by
          simp [Server.stored_size, c3, CStyle.CCast.cast]
        have hk : Server.stored_key e = Server.blob_key (CArray.get e.writes 0).resource := by simp [Server.stored_key, c3]
        rcases server_put_spec hx (Server.blob_key (CArray.get e.writes 0).resource)
          (CArray.get e.writes 0).resource.size_bytes.toUInt64 with ⟨hf, -, g, p⟩ | ⟨-, hp⟩
        · have p1 := p.ok
          simp only [h1, h2, p1, ne_eq, not_true_eq_false, ite_true, ite_false, decide_true, Bool.true_and,
            Bool.false_eq_true] at hu ⊢
          exact .put g (.inl c3) (by rw [hk, hs]; exact p.pair) (hs ▸ hf) (hk ▸ hu)
        · simp only [h1, h2, hp, ne_eq, not_true_eq_false, ite_false, Bool.false_eq_true, h0, decide_false,
            Bool.false_and] at hu ⊢
          exact .touch _ hg (Touch.none hx.wf) (fun key _ => by simp [hu]) hr
    · simp only [h1, ne_eq, not_false_eq_true, ite_true, decide_false, Bool.false_and] at hu ⊢
      exact .touch _ hg (Touch.none hx.wf) (fun key _ => by simp [hu]) hr
  simp only [c3, ite_false] at hu ⊢
  by_cases c4 : e.kind = SERVER_GET_RESULT
  · have hg : e.kind ≠ SERVER_START_GROUP := by rw [c4]; decide
    have hr : e.kind = SERVER_UPDATE_RESULT → ¬ fits e.result_size limit :=
      fun h => absurd (c4.symm.trans h) (by decide)
    simp only [c4, ite_true] at hu ⊢
    obtain ⟨ix', h1, t⟩ := server_GetActionResult_eq hx.wf hx.keys s.2.1 s.2.2 e.get_result default
    rw [h1] at hu ⊢
    refine .touch _ hg t (fun key hk => ?_) hr
    rw [hu, needs_eq]
    by_cases h2 : (ActionCache.GetActionResult s.2.2 s.2.1 e.get_result default).1 = RPC_OK
    · cases h3 : ActionResult.needs s.2.1 e.get_result.action_digest (ActionCache.GetActionResult s.2.2 s.2.1 e.get_result default).2 key
      · simp
      · rw [← server_has_index h hk, needed_there s.2.1 s.2.2 e.get_result h2 h3]
        simp
    · simp [h2]
  simp only [c4, ite_false] at hu ⊢
  by_cases c5 : e.kind = SERVER_UPDATE_RESULT
  · have hg : e.kind ≠ SERVER_START_GROUP := by rw [c5]; decide
    have hs : Server.stored_size e = e.result_size := by simp [Server.stored_size, c5]
    have hk : Server.stored_key e = Server.result_key e.update_result.action_digest := by simp [Server.stored_key, c3]
    simp only [c5, ite_true] at hu ⊢
    rw [server_UpdateActionResult_eq] at hu ⊢
    rcases server_put_spec hx (Server.result_key e.update_result.action_digest) e.result_size with ⟨hf, -, g, p⟩ | ⟨hf, hp⟩
    · have p1 := p.ok
      simp only [p1, ite_true, decide_true, Bool.true_and] at hu ⊢
      exact .put g (.inr c5) (by rw [hk, hs]; exact p.pair) (hs ▸ hf) (hk ▸ hu)
    · simp only [hp, Bool.false_eq_true, ite_false, h0, decide_false, Bool.false_and] at hu ⊢
      exact .touch _ hg (Touch.none hx.wf) (fun key _ => by simp [hu]) fun _ => hf
  simp only [c5, ite_false] at hu ⊢
  by_cases c6 : e.kind = SERVER_START_GROUP
  · simp only [c6, ite_true]
    exact .group c6 rfl hu
  · simp only [c6, ite_false]
    exact .touch _ c6 (Touch.none hx.wf) (fun key _ => by simp [hu]) fun h => absurd h c5

section
variable {S : Type} [CArray S server_event]

/-- Which of the first `k` events used `key` last, if `uses` says what does. -/
@[expose] def server_used_after (uses : server_state → server_event → index_key → Bool) (limit : UInt64) (events : S)
    (key : index_key) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if uses (server_after events (index_new limit, Cas.new, ActionCache.new) k) (CArray.get events k) key = true then k + 1
    else server_used_after uses limit events key k

theorem server_used_after_le (uses : server_state → server_event → index_key → Bool) (limit : UInt64) (events : S)
    (key : index_key) (k : Nat) : server_used_after uses limit events key k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [server_used_after]; split <;> omega

/-- The more counts as a use, the later the last one is. -/
theorem server_used_after_mono {uses uses' : server_state → server_event → index_key → Bool} (limit : UInt64) (events : S)
    (key : index_key) (h : ∀ s e, uses s e key = true → uses' s e key = true) (k : Nat) :
    server_used_after uses limit events key k ≤ server_used_after uses' limit events key k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := server_used_after_le uses limit events key k
    simp only [server_used_after]
    split
    · next hu => rw [ite_eq_left (h _ _ hu)]; exact Nat.le_refl _
    · split <;> omega

/-- When groups started. -/
@[expose] def group_started (events : S) (k s : Nat) : Prop :=
  started (fun i => (CArray.get events i).kind = SERVER_START_GROUP) k s

/-- When a key was last used, for all but the empty blob, which the index never has. -/
def real_last (limit : UInt64) (events : S) (k : Nat) (key : index_key) : Nat :=
  if key = Server.blob_key (Digest.of Blob.empty) then 0 else server_used_after really_uses limit events key k

/-- The index has the order that `really_uses` says, after any history. -/
theorem server_held (limit : UInt64) (events : S) (k : Nat) (hk : k < 2 ^ 64) :
    Held limit k (real_last limit events k) (group_started events k)
      (server_after events (index_new limit, Cas.new, ActionCache.new) k).1 := by
  induction k with
  | zero =>
    have : real_last limit events 0 = fun _ => 0 := by funext key; simp [real_last, server_used_after]
    rw [this]
    exact (Held.start limit).of_starts fun s hs => hs.resolve_right fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    have ih := ih (by omega)
    have h := good_after limit events k (by omega)
    have h' := (good_after limit events (k + 1) hk).real
    have hs : real_last limit events (k + 1) = fun key =>
        if key = Server.blob_key (Digest.of Blob.empty) then 0 else
          if really_uses (server_after events (index_new limit, Cas.new, ActionCache.new) k) (CArray.get events k) key = true
          then k + 1 else server_used_after really_uses limit events key k := rfl
    have hl : real_last limit events k = fun key =>
        if key = Server.blob_key (Digest.of Blob.empty) then 0 else server_used_after really_uses limit events key k := rfl
    have next : ∀ s, group_started events (k + 1) s → _ := fun s => started_next
    rw [hs]
    simp only [server_after] at h' ⊢
    generalize group_started events (k + 1) = starts' at next ⊢
    generalize server_after events (index_new limit, Cas.new, ActionCache.new) k = s at ih h h' ⊢
    generalize CArray.get events k = e at next h' ⊢
    have none (hg : e.kind ≠ SERVER_START_GROUP) (s : Nat) (hs : starts' s) : group_started events k s :=
      (next s hs).resolve_right fun h => hg h.2
    cases server_step h e with
    | touch p kind t uses =>
      have := (ih.touch t).of_starts (none kind)
      refine (congrArg (fun l => Held limit (k + 1) l _ _) (funext fun key => ?_)).mp this
      by_cases he : key = Server.blob_key (Digest.of Blob.empty)
      · have hn : index_has s.1 key = false := Bool.eq_false_iff.mpr fun hh => by
          obtain ⟨a, ha, hk⟩ := (index_has_iff _ _ h.tidy.wf).mp hh
          exact h.real a ha (hk.trans he)
        simp only [hl, hn, Bool.and_false, Bool.false_eq_true, ite_false, ite_eq_left he]
      · rw [hl, ← uses key he]; simp only [he, ite_false]
    | put g kind p fit uses =>
      have := (ih.puts p).of_starts (none (by rcases kind with h | h <;> rw [h] <;> decide))
      refine (congrArg (fun l => Held limit (k + 1) l _ _) (funext fun key => ?_)).mp this
      have hr : Server.stored_key e ≠ Server.blob_key (Digest.of Blob.empty) := h' _ ((p.mem _).mpr (.inr rfl))
      rw [use_now, hl, uses key]
      by_cases he : key = Server.stored_key e
      · simp [he, hr]
      · simp [he, Ne.symm he]
    | group kind eq uses =>
      rw [eq]
      have := (ih.start_group hk).of_starts fun s hs => (next s hs).imp_right (·.1)
      refine (congrArg (fun l => Held limit (k + 1) l _ _) (funext fun key => ?_)).mp this
      rw [hl, uses key]; simp

theorem server_last_use_eq (limit : uint64_t) (events : S) (n : uint64_t) (key : index_key)
    (failed : Bool) : (Server.last_use limit events n key failed).toNat =
      server_used_after (counts failed) limit events key n.toNat := by
  generalize h : Server.last_use limit events n key failed = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2.2.2.2 ≤ n ∧
        (s.1, s.2.1, s.2.2.1) = server_after events (index_new limit, Cas.new, ActionCache.new) s.2.2.2.2.toNat ∧
        s.2.2.2.1.toNat = server_used_after (counts failed) limit events key s.2.2.2.2.toNat⌝
    | .inr s => ⌜s.2.2.2.1.toNat = server_used_after (counts failed) limit events key n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i s _ _ _ _ _ _ _ _ i hi _ _ _ _ hu _ _ _ _ _ hinv
    obtain ⟨hv, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = server_after events _ (s.2.2.2.2 + 1).toNat
      rw [hs, server_after, ← h2]
      rfl
    · show _ = server_used_after (counts failed) limit events key (s.2.2.2.2 + 1).toNat
      rw [hs, server_used_after, ← h2]
      first
      | exact (ite_eq_left hu).symm
      | exact h3.trans (ite_eq_right hu).symm
  case vc5 =>
    rename_i s _ _ _ _ _ _ _ _ i hi hinv
    obtain ⟨-, h1, -, h3⟩ := hinv
    have hi' : n ≤ s.2.2.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h3
    exact h3
  case vc6 => exact ⟨by simp [UInt64.le_iff_toNat_le], rfl, by simp [server_used_after]⟩

/-- Whether the first `n` events may have used a key after event `start`, for any but `key`. -/
@[expose] def latest (limit : UInt64) (events : S) (n start : Nat) (key : index_key) (e : index_entry) : Bool :=
  e.key != key && decide (start < server_used_after (counts true) limit events e.key n)

/-- The sizes of those of the first `k` entries that `p` accepts, added up. -/
@[expose] def bytesOf (p : index_entry → Bool) (es : Array index_entry) : Nat → UInt64
  | 0 => 0
  | k + 1 => if p es[k]! then bytesOf p es k + es[k]!.size else bytesOf p es k

theorem bytes_used_since_to (limit : uint64_t) (events : S) (n start : uint64_t) (ix : storage_index) (key : index_key) :
    Server.bytes_used_since limit events n start ix key =
      bytesOf (latest limit events n.toNat start.toNat key) ix.entries ix.n.toNat := by
  generalize h : Server.bytes_used_since limit events n start ix key = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = events ∧ s.2.1 = ix ∧ s.2.2.2 ≤ s.2.1.n ∧
        s.2.2.1 = bytesOf (latest limit events n.toNat start.toNat key) ix.entries s.2.2.2.toNat⌝
    | .inr s => ⌜s.2.2.1 = bytesOf (latest limit events n.toNat start.toNat key) ix.entries ix.n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i s _ _ _ _ _ _ _ hi _ _ _ _ _ hk _ _ _ hc hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2 < s.2.1.n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    rw [h1] at this
    have hk' : s.2.1.entries[s.2.2.2.toNat]!.key ≠ key := by simpa +zetaDelta [index_key_equal_eq] using hk
    simp +zetaDelta only [gt_iff_lt, h0, UInt64.lt_iff_toNat_lt, server_last_use_eq] at hc
    refine ⟨_, rfl, ?_, h0, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = bytesOf _ ix.entries (s.2.2.2 + 1).toNat
      rw [hs, bytesOf, ← h3, ← h1]
      first
      | exact (ite_eq_left (by simpa [latest, hk'] using hc)).symm
      | exact (ite_eq_right (by simpa [latest, hk'] using hc)).symm
  case vc4 =>
    rename_i s _ _ _ _ _ _ _ hi _ _ _ _ _ hk _ _ hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2 < s.2.1.n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    rw [h1] at this
    have hk' : s.2.1.entries[s.2.2.2.toNat]!.key = key := by simpa +zetaDelta [index_key_equal_eq] using hk
    refine ⟨_, rfl, ?_, h0, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = bytesOf _ ix.entries (s.2.2.2 + 1).toNat
      rw [hs, bytesOf, ← h3, ← h1]
      exact (ite_eq_right (by simp [latest, hk'])).symm
  case vc7 =>
    rename_i s _ _ _ _ _ _ i hi hinv
    obtain ⟨-, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.1.n ≤ s.2.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi', h1] at h3
    exact h3
  case vc8 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], by simp [bytesOf]⟩

theorem bytes_used_since_eq (limit : uint64_t) (events : S) (n start : uint64_t) (ix : storage_index) (hw : ix.Wf)
    (key : index_key) :
    Server.bytes_used_since limit events n start ix key =
      sizes (ix.ents.filter (latest limit events n.toNat start.toNat key)) := by
  have h : ∀ k, k ≤ ix.entries.size → bytesOf (latest limit events n.toNat start.toNat key) ix.entries k =
      sizes ((ix.entries.toList.take k).filter (latest limit events n.toNat start.toNat key)) := by
    intro k hk
    induction k with
    | zero => simp [bytesOf, sizes]
    | succ k ih =>
      have ih := ih (by omega)
      have hk : k < ix.entries.size := hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), List.filter_append, bytesOf,
        getElem!_pos ix.entries k hk, ih]
      cases hp : latest limit events n.toNat start.toNat key ix.entries[k] <;> simp [hp, sizes_append]
  rw [bytes_used_since_to]
  exact h _ hw

theorem run_last (limit : uint64_t) (events : S) (n : uint64_t) {key : index_key}
    (hk : key ≠ Server.blob_key (Digest.of Blob.empty)) :
    (Server.last_use limit events n key false).toNat ≤ real_last limit events n.toNat key ∧
      real_last limit events n.toNat key ≤ (Server.last_use limit events n key true).toNat := by
  rw [server_last_use_eq, server_last_use_eq, real_last, ite_eq_right hk]
  exact ⟨server_used_after_mono _ _ _ (fun _ _ => uses_really) _, server_used_after_mono _ _ _ (fun _ _ => really_may) _⟩

theorem run_held (limit : uint64_t) (events : S) (n : uint64_t) :
    Held limit n.toNat (real_last limit events n.toNat) (group_started events n.toNat)
      (Server.run (index_new limit) Cas.new ActionCache.new events n).2.1 := by
  rw [server_run_eq]
  exact server_held limit events _ (UInt64.toNat_lt n)

end

#property prop_the_least_recently_used_go_first by
  intro limit S _ events n kept gone
  have h := good_run limit events n
  have held := run_held limit events n
  simp only [prop_the_least_recently_used_go_first]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h held ⊢
  cases h1 : Server.has s.2.1 s.2.2 kept
  · simp
  cases h2 : Server.has s.2.1 s.2.2 gone
  · by_cases h3 : kept = Server.blob_key (Digest.of Blob.empty)
    · simp [is_empty_blob_eq, h3]
    have h4 : gone ≠ Server.blob_key (Digest.of Blob.empty) := fun h => by
      rw [server_has_eq, is_empty_blob_eq, h] at h2; simp at h2
    rw [server_has_index h h3, index_has_iff _ _ held.wf] at h1
    obtain ⟨a, ha, rfl⟩ := h1
    have h5 := held.gone a ha gone fun e he hk => by
      rw [server_has_index h h4] at h2
      exact Bool.eq_false_iff.mp h2 ((index_has_iff _ _ held.wf).mpr ⟨e, he, hk⟩)
    have h6 := (run_last limit events n h3).2
    have h7 := (run_last limit events n h4).1
    have h8 : Server.last_use limit events n gone false ≤ Server.last_use limit events n a.key true :=
      UInt64.le_iff_toNat_le.mpr (by omega)
    simp [h8]
  · simp

#property prop_the_latest_used_stay_if_they_fit by
  intro limit S _ events n start event other
  have h := good_run limit events n
  have held := run_held limit events n
  simp only [prop_the_latest_used_stay_if_they_fit]
  by_cases hg : start = 0 ∨ (start ≤ n ∧ (CArray.get events (start - 1).toNat).kind = SERVER_START_GROUP)
  case neg =>
    have h0 : start ≠ 0 := fun h => hg (.inl h)
    by_cases hle : start ≤ n
    · have hk : (CArray.get events (start - 1).toNat).kind ≠ SERVER_START_GROUP := fun h => hg (.inr ⟨hle, h⟩)
      simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, h0, hle, hk]
    · simp [CStyle.CCond.isTrue, h0, hle]
  have hs1 : ¬start > n := by
    rcases hg with rfl | ⟨h, -⟩
    · simp
    · simpa using h
  have hs : group_started events n.toNat start.toNat := started_of hs1 fun h0 => by
    rcases hg with rfl | ⟨-, h⟩
    · exact absurd h0 (by simp)
    · exact h
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h held ⊢
  have hb := bytes_used_since_eq limit events n start s.1 h.tidy.wf (Server.stored_key event)
  have e := (server_apply_effect h event).same h other
  have st := server_step h event
  generalize (Server.happen s.1 s.2.1 s.2.2 event).2 = r at e st ⊢
  by_cases h1 : Server.can_fit (limit - Server.bytes_used_since limit events n start s.1 (Server.stored_key event))
      (Server.stored_size event) = true
  · cases h2 : Server.has s.2.1 s.2.2 other
    · simp
    by_cases h3 : Server.last_use limit events n other false ≤ start
    · simp [h3]
    suffices h5 : Server.has r.2.1 r.2.2 other = true by simp [h5]
    by_cases h4 : other = Server.blob_key (Digest.of Blob.empty)
    · rw [server_has_eq, is_empty_blob_eq, h4]; simp
    rw [server_has_index h h4] at h2
    rw [server_has_eq, e, Bool.or_eq_true]
    refine .inl ?_
    cases st with
    | touch p _ t => rw [index_has_touch held.wf t]; exact h2
    | group _ eq => rw [eq, index_has_start_group held.wf]; exact h2
    | put g _ p fit =>
      have h3 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h3)) (run_last limit events n h4).1
      refine held.latest_stays p hs ?_ h2 h3
      -- What was really used is part of what may have been.
      have hf : total (s.1.ents.filter fun e => e.key != Server.stored_key event && decide (start.toNat <
            real_last limit events n.toNat e.key)) ≤
          total (s.1.ents.filter (latest limit events n.toNat start.toNat (Server.stored_key event))) := by
        refine total_filter_le fun e he h0 => ?_
        have h9 := (run_last limit events n (h.real e he)).2
        rw [server_last_use_eq] at h9
        simp only [latest, Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
        exact ⟨h0.1, Nat.lt_of_lt_of_le h0.2 h9⟩
      have h6 := Nat.le_trans (total_filter s.1.ents (latest limit events n.toNat start.toNat (Server.stored_key event)))
        held.bytes
      rw [can_fit_iff] at h1
      have h7 := sizes_total h6
      rw [← hb] at h7
      have hl : Server.bytes_used_since limit events n start s.1 (Server.stored_key event) ≤ limit :=
        UInt64.le_iff_toNat_le.mpr (h7 ▸ h6)
      unfold fits at h1 fit
      have h8 : (Server.stored_size event + 256).toNat = (Server.stored_size event).toNat + 256 := by
        have := UInt64.toNat_lt limit
        rw [UInt64.toNat_add, show (256 : UInt64).toNat = 256 from rfl]; omega
      rw [UInt64.toNat_sub_of_le _ _ hl] at h1
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h8]; exact fit)), h8,
        sizes_total (Nat.le_trans hf h6)]
      omega
  · simp [h1]

/-! ## Sizes -/

theorem look_touched (p : index_key → Bool) (g : UInt64) (es : List index_entry) (key : index_key) :
    look (es.map (touched p g)) key = look es key := by
  simp only [look, List.find?_map, Function.comp_def, touched_key, Option.map_map, touched_size]

/-- What is still there has the size that it had. -/
theorem Put.look_other {ix key size r g} (p : Put ix key size r g) (hd : (ix.ents.map (·.key)).Nodup)
    (hd' : (r.2.ents.map (·.key)).Nodup) {other : index_key} (ho : other ≠ key) (h : index_has r.2 other = true) :
    look r.2.ents other = look ix.ents other := by
  obtain ⟨e, he, rfl⟩ := (index_has_iff _ _ p.wf).mp h
  rcases (p.mem e).mp he with ⟨h1, -, -⟩ | rfl
  · rw [look_of_mem hd' he, look_of_mem hd h1]
  · exact absurd rfl ho

theorem blob_sizes {S : Type} [CArray S server_event] (limit : UInt64) (events : S) (k : Nat) (hk : k < 2 ^ 64) :
    ∀ e ∈ (server_after events (index_new limit, Cas.new, ActionCache.new) k).1.ents, ∀ d, e.key = Server.blob_key d →
      e.size = d.size_bytes.toUInt64 + 256 := by
  induction k with
  | zero => intro e he; exact absurd he (by simp [server_after, show (index_new limit).ents = [] from rfl])
  | succ k ih =>
    have ih := ih (by omega)
    have h := good_after limit events k (by omega)
    simp only [server_after]
    generalize server_after events (index_new limit, Cas.new, ActionCache.new) k = s at ih h ⊢
    generalize CArray.get events k = event
    have e := server_apply_effect h event
    generalize (Server.happen s.1 s.2.1 s.2.2 event).2 = r at e ⊢
    cases e with
    | use p t _ =>
      rw [t.ents]
      simp only [List.mem_map]
      rintro _ ⟨e, he, rfl⟩ d hd
      rw [touched_key] at hd
      rw [touched_size]; exact ih e he d hd
    | group eq => subst eq; exact ih
    | put key size g _ p _ st =>
      intro e he d hd
      rcases (p.mem e).mp he with ⟨he, -⟩ | rfl
      · exact ih e he d hd
      · rcases st with ⟨-, h1, h2, -⟩ | ⟨-, h1, -⟩
        · have : (CArray.get event.writes 0).resource = d := congrArg index_key.digest (h1.symm.trans hd)
          rw [← this]; exact h2
        · cases h1.symm.trans hd

#property prop_blobs_count_with_their_size by
  intro limit S _ events n d
  have h := (good_run limit events n).tidy
  have hs := blob_sizes limit events n.toNat (UInt64.toNat_lt n)
  simp only [prop_blobs_count_with_their_size]
  rw [← server_run_eq] at hs
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h hs ⊢
  by_cases h1 : index_has s.1 (Server.blob_key d) = true
  · obtain ⟨e, he, hk⟩ := (index_has_iff _ _ h.wf).mp h1
    have h2 := hs e he d hk
    rw [index_size_eq _ _ h.wf h.keys, ← hk, look_of_mem h.keys he, h2]
    simp [ENTRY_OVERHEAD, CStyle.CCast.cast]
  · simp [h1]

#property prop_results_count_with_their_size by
  intro limit S _ events n event d
  have h := good_run limit events n
  simp only [prop_results_count_with_their_size, is_same_digest_eq]
  generalize (Server.run (index_new limit) Cas.new ActionCache.new events n).2 = s at h ⊢
  have st := server_step h event
  generalize (Server.happen s.1 s.2.1 s.2.2 event).2 = r at st ⊢
  have hx := h.tidy
  cases st with
  | touch p _ t _ refused =>
    have h3 : index_size r.1 (Server.result_key d) = index_size s.1 (Server.result_key d) := by
      rw [index_size_eq _ _ t.wf (t.nodup hx.keys), index_size_eq _ _ hx.wf hx.keys, t.ents, look_touched]
    by_cases h1 : event.kind = SERVER_UPDATE_RESULT
    · have h2 := Bool.eq_false_iff.mpr ((not_congr (can_fit_iff _ _)).mpr (refused h1))
      by_cases h4 : event.update_result.action_digest = d <;> simp [h1, h2, h3, h4]
    · simp [h3, beq_false_of_ne h1]
  | group kind eq =>
    have h3 : index_size r.1 (Server.result_key d) = index_size s.1 (Server.result_key d) := by
      rw [eq, index_size_eq _ _ hx.wf hx.keys]
      exact index_size_eq (index_start_group s.1).2 _ hx.wf hx.keys
    have hk : SERVER_START_GROUP ≠ SERVER_UPDATE_RESULT := by decide
    simp [kind, h3, beq_false_of_ne hk]
  | put g kind p fit =>
    have hb : 256 ≤ (Server.stored_size event + 256).toNat := by
      have := UInt64.toNat_lt limit
      unfold fits at fit
      rw [UInt64.toNat_add, show (256 : UInt64).toNat = 256 from rfl]; omega
    have hd := (hx.puts p hb).keys
    by_cases h1 : Server.result_key d = Server.stored_key event
    · have h2 : event.kind = SERVER_UPDATE_RESULT := kind.resolve_left fun hw => by
        rw [Server.stored_key] at h1; simp only [hw, beq_self_eq_true] at h1; cases h1
      have hw : event.kind ≠ SERVER_WRITE := by rw [h2]; decide
      have h3 : event.update_result.action_digest = d := by
        simp [Server.stored_key, hw] at h1; exact (congrArg index_key.digest h1).symm
      have h4 : Server.stored_size event = event.result_size := by simp [Server.stored_size, h2]
      have h5 : index_size r.1 (Server.result_key d) = event.result_size + 256 := by rw [h1, p.size hd, h4]
      have h6 : index_has r.1 (Server.result_key d) = true := by
        rw [h1]; exact (index_has_iff _ _ p.wf).mpr ⟨_, (p.mem _).mpr (.inr rfl), rfl⟩
      simp [h2, h3, h5, h6, (can_fit_iff _ _).mpr (h4 ▸ fit), ENTRY_OVERHEAD]
    · have h4 : index_has r.1 (Server.result_key d) = true →
          index_size r.1 (Server.result_key d) = index_size s.1 (Server.result_key d) := fun h3 => by
        rw [index_size_eq _ _ p.wf hd, index_size_eq _ _ hx.wf hx.keys, p.look_other hx.keys hd h1 h3]
      have h5 : event.kind = SERVER_UPDATE_RESULT → event.update_result.action_digest ≠ d := fun h2 h => by
        have hw : event.kind ≠ SERVER_WRITE := by rw [h2]; decide
        simp [Server.stored_key, hw, h] at h1
      cases h3 : index_has r.1 (Server.result_key d) <;> by_cases h2 : event.kind = SERVER_UPDATE_RESULT
      · simp [h2, h5 h2]
      · simp [h2]
      · simp [h2, h4 h3, h5 h2]
      · simp [h2, h4 h3]
