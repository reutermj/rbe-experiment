module

public import CStyle
public import server.Uses
public import model.storage.Server.History.Proofs
public import reapi.ActionCache.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs

/-! Proves the properties of `server.Uses`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

theorem is_empty_blob_eq (key : index_key) : is_empty_blob key = decide (key = blob_key (digest_of empty_blob)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, blob_key_iff]
  simp only [is_empty_blob, digest_equal_eq]
  cases key.is_result <;> simp [eq_comm]

/-- What clients see is there if the maps have it, or it is the empty blob. -/
theorem server_has_eq (s : server_state) (key : index_key) :
    server_has s.2.1 s.2.2 key = (has s key || is_empty_blob key) := by
  cases hr : key.is_result
  · simp only [server_has, has, is_empty_blob, hr, read_whole_ok, cas_has, digest_matches_eq, digest_equal_eq]
    simp [Bool.or_comm]
  · simp [server_has, has, is_empty_blob, hr]

section
variable {S : Type} [CArray S server_event]

/-- After a history and one more group, nothing is in the newest group yet. -/
theorem group_started (limit : uint64_t) (events : S) {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) :
    ∃ s : server_state, ((index_start_group (server_run (index_new limit) cas_new ac_new events n).2.1).2,
        (server_run (index_new limit) cas_new ac_new events n).2.2) = s ∧
      Good limit (n.toNat + 1) s ∧ Fresh (fun _ => false) s.1 := by
  have h := good_run limit events n
  exact ⟨_, rfl, h.next (room hn) (r := fun _ _ => False) (.group rfl), Fresh.start h.tidy (room hn)⟩

end

theorem goes_first_eq (s : server_state) (other used : index_key) (later : server_event) :
    goes_first s.1 s.2.1 s.2.2 other used later =
      let r := (server_apply s.1 s.2.1 s.2.2 later).2
      (!server_has s.2.1 s.2.2 used || !server_has s.2.1 s.2.2 other || is_empty_blob other ||
        decide (later.kind = SERVER_UPDATE_RESULT ∧ other = result_key later.update_result.action_digest) ||
        server_has r.2.1 r.2.2 used || !server_has r.2.1 r.2.2 other) := by
  simp only [goes_first, index_key_equal_eq]
  generalize server_has s.2.1 s.2.2 used = b1
  generalize server_has s.2.1 s.2.2 other = b2
  generalize is_empty_blob other = b3
  generalize server_has _ _ used = b4
  generalize server_has _ _ other = b5
  by_cases h1 : later.kind = SERVER_UPDATE_RESULT <;>
    by_cases h2 : other = result_key later.update_result.action_digest <;>
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [h1, h2]

theorem goes_first_true {limit k p} {s : server_state} (h : Good limit k s) (hf : Fresh p s.1)
    {used other : index_key} (hu : p used = true) (ho : p other = false) (later : server_event) :
    goes_first s.1 s.2.1 s.2.2 other used later = true := by
  have e := server_apply_effect h later
  rw [goes_first_eq]
  generalize (server_apply s.1 s.2.1 s.2.2 later).2 = r at e ⊢
  simp only [server_has_eq]
  by_cases h1 : has s used = true
  · by_cases h2 : has s other = true
    · by_cases h4 : later.kind = SERVER_UPDATE_RESULT ∧ other = result_key later.update_result.action_digest
      · simp [h4]
      have h5 : has r other = true → has r used = true := by
        refine e.keeps h hf hu ho (fun size hr => ?_) h1 h2
        rcases hr with ⟨-, hr, -⟩ | ⟨hk, hr, -⟩
        · rw [hr]; rfl
        · exact absurd ⟨hk, hr⟩ h4
      cases h8 : has r other
      · cases is_empty_blob other <;> simp
      · simp [h5 h8]
    · cases is_empty_blob other <;> simp [h2]
  · cases is_empty_blob used <;> simp [h1]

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

/-! ## Answers -/

#property prop_FindMissingBlobs_answers_as_the_service by
  intro limit S _ events n request i
  simp only [prop_FindMissingBlobs_answers_as_the_service, server_FindMissingBlobs_eq, digest_equal_eq]
  simp

#property prop_Read_answers_as_the_service by
  intro limit S _ events n request
  simp only [prop_Read_answers_as_the_service, server_Read_eq, blob_equal_self]
  simp

theorem can_fit_iff (limit size : UInt64) : can_fit limit size = true ↔ fits size limit := by
  have h : ENTRY_OVERHEAD.toNat = 256 := rfl
  have h0 : can_fit limit size = (decide (ENTRY_OVERHEAD ≤ limit) && decide (size ≤ limit - ENTRY_OVERHEAD)) := by
    simp [can_fit]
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
    (h : (Write cas rs n x).1 ≠ RPC_OK) : (Write cas rs n x).2 = (cas, x) := by
  rw [Write_eq] at h ⊢
  revert h
  repeat' split
  all_goals first | exact fun _ => rfl | exact fun h => absurd rfl h

theorem has_named (s : server_state) (d : Digest) : server_has s.2.1 s.2.2 (blob_key d) = cas_has s.2.1 d := by
  simp [server_has, show (blob_key d).is_result = false from rfl, read_whole_ok, show (blob_key d).digest = d from rfl]

#property prop_Write_answers_as_the_service_if_it_fits by
  intro limit S _ events n T _ requests m
  have h := good_run limit events n
  simp only [prop_Write_answers_as_the_service_if_it_fits]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = s at h ⊢
  rw [server_Write_eq, has_named]
  have hf := can_fit_iff limit (CArray.get requests 0).resource.size_bytes.toUInt64
  have hr := Write_refused s.2.1 requests m default
  generalize Write s.2.1 requests m default = w at hr
  by_cases h1 : w.1 = RPC_OK
  · by_cases h2 : cas_has s.2.1 (CArray.get requests 0).resource = true
    · simp [h1, h2]
    · rcases server_put_spec h.tidy (blob_key (CArray.get requests 0).resource)
        (CArray.get requests 0).resource.size_bytes.toUInt64 with ⟨h3, -, g, p⟩ | ⟨h3, hp⟩
      · simp [h1, h2, CStyle.CCast.cast, hf.mpr h3, p.ok]
      · simp [h1, h2, CStyle.CCast.cast, Bool.eq_false_iff.mpr (hf.not.mpr h3), hp]
  · simp [h1, hr h1]

#property prop_GetActionResult_answers_as_the_service by
  intro limit S _ events n request i
  have h := (good_run limit events n).tidy
  simp only [prop_GetActionResult_answers_as_the_service]
  obtain ⟨ix', h1, -⟩ := server_GetActionResult_eq h.wf h.keys (server_run (index_new limit) cas_new ac_new events n).2.2.1
    (server_run (index_new limit) cas_new ac_new events n).2.2.2 request default
  rw [h1]
  simp [results_agree_self]

#property prop_UpdateActionResult_answers_as_the_service_if_it_fits by
  intro limit S _ events n request size i
  have h := good_run limit events n
  simp only [prop_UpdateActionResult_answers_as_the_service_if_it_fits]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = s at h ⊢
  rw [server_UpdateActionResult_eq]
  have hf := can_fit_iff limit size
  rcases server_put_spec h.tidy (result_key request.action_digest) size with ⟨h3, -, g, p⟩ | ⟨h3, hp⟩
  · simp [hf.mpr h3, p.ok, UpdateActionResult_eq, results_agree_self]
  · simp [Bool.eq_false_iff.mpr (hf.not.mpr h3), hp]

/-! ## What is stored -/

theorem same_stored_self (cas : blob_map) (ac : action_map) (key : index_key) (i : uint32_t) :
    same_stored cas ac cas ac key i = true := by
  simp [same_stored, blob_equal_self, results_agree_self]

/-- What survives evictions is what was there before them. -/
theorem same_stored_dropped (ix : storage_index) (hw : ix.Wf) (cas : blob_map) (ac : action_map) (key : index_key)
    (i : uint32_t) (h : has (ix, (server_drop_evicted ix cas ac).2) key = true ∨ is_empty_blob key = true)
    (hs : has (ix, cas, ac) key = true ∨ is_empty_blob key = true) :
    same_stored (server_drop_evicted ix cas ac).2.1 (server_drop_evicted ix cas ac).2.2 cas ac key i = true := by
  obtain ⟨h1, h2⟩ := server_drop_evicted_eq ix hw cas ac
  generalize (server_drop_evicted ix cas ac).2 = r at h h1 h2 ⊢
  obtain ⟨kind, d⟩ := key
  cases kind
  · have e : stored r.1 d = stored cas d := by
      by_cases he : d = digest_of empty_blob
      · simp [stored, he]
      · have he' : is_empty_blob ⟨false, d⟩ = false := by simp [is_empty_blob, digest_equal_eq, he]
        simp only [he', Bool.false_eq_true, or_false, has, blob_map_has, ite_false] at h hs
        simp only [stored, he, ite_false]
        rw [h1] at h ⊢
        split at h
        · rename_i hx
          rw [ite_eq_left hx, blob_map_get]
          cases hc : cas.find d <;> simp [hc] at hs ⊢
        · simp at h
    simp [same_stored, server_has, read_whole_eq, e, blob_equal_self]
  · have he' : is_empty_blob ⟨true, d⟩ = false := by simp [is_empty_blob]
    simp only [he', Bool.false_eq_true, or_false, has, action_map_has, ite_true] at h hs
    have e : r.2.find d = ac.find d := by
      rw [h2] at h ⊢
      split at h
      · rename_i hx
        rw [ite_eq_left hx, action_map_get]
        cases hc : ac.find d <;> simp [hc] at hs ⊢
      · simp at h
    simp [same_stored, server_has, action_map_has, action_map_get, e, results_agree_self]

/-- The index has the size of what was just stored. -/
theorem Put.size {ix key size r g} (h : Put ix key size r g) (hd : (r.2.ents.map (·.key)).Nodup) :
    index_size r.2 key = size := by
  rw [index_size_eq _ _ h.wf hd]
  exact look_of_mem hd ((h.mem ⟨key, size, ix.newest⟩).mpr (.inr rfl))

/-- After `key` was stored, it is there, and all that is there is what was stored. -/
theorem stored_after_put {limit k key size r g} {s : server_state} (h : Good limit k s) (p : Put s.1 key size r g)
    (cas : blob_map) (ac : action_map) (keeps : ∀ o, has s o = true → has (r.2, cas, ac) o = true)
    (new : has (r.2, cas, ac) key = true) :
    let d := (server_drop_evicted r.2 cas ac).2
    server_has d.1 d.2 key = true ∧
      ∀ o i, server_has d.1 d.2 o = true → same_stored d.1 d.2 cas ac o i = true := by
  have hs := dropped_same _ p.wf cas ac
  have h1 := fun o => server_has_eq (r.2, (server_drop_evicted r.2 cas ac).2) o
  refine ⟨?_, fun o i ho => ?_⟩
  · refine (h1 key).trans ?_
    rw [hs, (index_has_iff _ _ p.wf).mpr ⟨_, (p.mem _).mpr (.inr rfl), rfl⟩]
    rfl
  · have h2 := (h1 o).symm.trans ho
    rw [Bool.or_eq_true] at h2
    refine same_stored_dropped _ p.wf cas ac o i h2 (h2.imp_left fun h3 => ?_)
    rw [hs, index_has_iff _ _ p.wf] at h3
    obtain ⟨e, he, rfl⟩ := h3
    rcases (p.mem e).mp he with ⟨he, -⟩ | rfl
    · exact keeps _ ((h.same _).trans ((index_has_iff _ _ h.tidy.wf).mpr ⟨e, he, rfl⟩))
    · exact new

/-- `Write` removes nothing, and has the blob if it succeeds. -/
theorem Write_has {T : Type} [CArray T WriteRequest] (cas : blob_map) (rs : T) (n : uint32_t) (x : WriteResponse) :
    (∀ d, blob_map_has cas d = true → blob_map_has (Write cas rs n x).2.1 d = true) ∧
      ((Write cas rs n x).1 = RPC_OK → cas_has cas (CArray.get rs 0).resource = false →
        blob_map_has (Write cas rs n x).2.1 (CArray.get rs 0).resource = true) := by
  constructor
  · intro d hd
    rcases Write_store cas rs n x with h | ⟨b, -, h⟩ <;> rw [h]
    · exact hd
    · by_cases he : d = digest_of b <;> simp [blob_map_has, blob_map_put, he] at hd ⊢
      exact hd
  · rw [Write_eq]
    intro h1 h2
    rw [cas_has_eq] at h2
    revert h1
    have h3 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
    repeat' split
    all_goals simp_all [blob_map_has, blob_map_put]

#property prop_Write_stores_as_the_service by
  intro limit S _ events n T _ requests m key i
  have h := good_run limit events n
  simp only [prop_Write_stores_as_the_service, index_key_equal_eq]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = s at h ⊢
  rw [server_Write_eq, has_named]
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  obtain ⟨w1, w2⟩ := Write_has s.2.1 requests m default
  generalize Write s.2.1 requests m default = w at w1 w2 ⊢
  by_cases h1 : w.1 = RPC_OK
  · by_cases h2 : cas_has s.2.1 (CArray.get requests 0).resource = true
    · simp [h1, h2, same_stored_self]
    · rcases server_put_spec h.tidy (blob_key (CArray.get requests 0).resource)
        (CArray.get requests 0).resource.size_bytes.toUInt64 with ⟨-, hb, g, p⟩ | ⟨-, hp⟩
      · have hz := p.size (h.tidy.puts p hb).keys
        obtain ⟨n1, n2⟩ := stored_after_put h p w.2.1 s.2.2 (fun o ho => by
          cases hr : o.is_result <;> simp only [has, hr, Bool.false_eq_true, ite_false, ite_true] at ho ⊢
          · exact w1 _ ho
          · exact ho) (w2 h1 (by simpa using h2))
        have n2 := n2 key i
        have p1 := p.ok
        simp only [ne_eq, h1, not_true_eq_false, ite_false, h2, p1, ite_true]
        generalize server_put s.1 (blob_key (CArray.get requests 0).resource)
          (CArray.get requests 0).resource.size_bytes.toUInt64 = q at *
        generalize (server_drop_evicted q.2 w.2.1 s.2.2).2 = u at *
        by_cases hk : key = blob_key (CArray.get requests 0).resource
        · subst hk
          simp [h2, hz, n1, n2 n1, ENTRY_OVERHEAD, CStyle.CCast.cast,
            show ∀ d, (blob_key d).digest = d from fun _ => rfl]
        · cases hu : server_has u.1 u.2 key
          · simp [h2, hk, hu]
          · simp [h2, hk, hu, n2 hu]
      · simp [h1, h2, hp, h0, same_stored_self]
  · simp [h1, same_stored_self]

#property prop_UpdateActionResult_stores_as_the_service by
  intro limit S _ events n request size key i
  have h := good_run limit events n
  simp only [prop_UpdateActionResult_stores_as_the_service, index_key_equal_eq, UpdateActionResult_eq]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = s at h ⊢
  rw [server_UpdateActionResult_eq]
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  rcases server_put_spec h.tidy (result_key request.action_digest) size with ⟨-, hb, g, p⟩ | ⟨-, hp⟩
  · have hz := p.size (h.tidy.puts p hb).keys
    obtain ⟨n1, n2⟩ := stored_after_put h p s.2.1 (action_map_put s.2.2 request.action_digest request.action_result)
      (fun o ho => by
        cases hr : o.is_result <;> simp only [has, hr, Bool.false_eq_true, ite_false, ite_true] at ho ⊢
        · exact ho
        · by_cases he : o.digest = request.action_digest <;> simp [action_map_has, action_map_put, he] at ho ⊢
          exact ho)
      (by simp [has_result, action_map_has, action_map_put])
    have n2 := n2 key i
    have p1 := p.ok
    simp only [p1, ite_true]
    generalize server_put s.1 (result_key request.action_digest) size = q at *
    generalize (server_drop_evicted q.2 s.2.1 _).2 = u at *
    by_cases hk : key = result_key request.action_digest
    · subst hk
      simp [hz, n1, n2 n1, ENTRY_OVERHEAD]
    · cases hu : server_has u.1 u.2 key
      · simp [hk]
      · simp [hk, n2 hu]
  · simp [hp, h0, same_stored_self]

/-- What takes more than fits next to the others, without what `key0` had, is all that evicts. -/
theorem evicts {limit k e key} {s r : server_state} (h : Good limit k s) (f : Effect (event_stores limit e) s r)
    (h1 : server_has s.2.1 s.2.2 key = true) (h2 : server_has r.2.1 r.2.2 key = false) :
    ∃ key0 size, (key0.is_result = false → index_size s.1 key0 = 0) ∧ event_stores limit e key0 (size + 256) ∧
      can_fit (limit - (index_bytes s.1 - index_size s.1 key0)) size = false := by
  rw [server_has_eq] at h1 h2
  rw [Bool.or_eq_false_iff] at h2
  rw [h2.2, Bool.or_false] at h1
  cases f with
  | use q t same => rw [has, same] at h2; exact absurd (h1.symm.trans h2.1) (by decide)
  | group eq => subst eq; exact absurd (h1.symm.trans h2.1) (by decide)
  | put key0 size0 g big p same st new =>
    have hst : ∃ size, size0 = size + 256 ∧ fits size limit := by
      rcases st with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ <;> exact ⟨_, h3, h4⟩
    obtain ⟨size, rfl, hf⟩ := hst
    have hz := index_size_eq s.1 key0 h.tidy.wf h.tidy.keys
    refine ⟨key0, size, fun hr => ?_, st, Bool.eq_false_iff.mpr fun hc => ?_⟩
    · rw [hz]
      refine look_none fun a ha hk => ?_
      have := new ((index_has_iff _ _ h.tidy.wf).mpr ⟨a, ha, hk⟩)
      rw [hr] at this; cases this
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
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = s at h ⊢
  have e := server_apply_effect h event
  generalize (server_apply s.1 s.2.1 s.2.2 event).2 = r at e ⊢
  have hk : SERVER_WRITE ≠ SERVER_UPDATE_RESULT := by decide
  cases h1 : server_has s.2.1 s.2.2 key
  · simp
  cases h2 : server_has r.2.1 r.2.2 key
  · obtain ⟨key0, size, h3, h4, h5⟩ := evicts h e h1 h2
    rcases h4 with ⟨he, rfl, h6, -⟩ | ⟨he, rfl, h6, -⟩
    · obtain rfl := (UInt64.add_left_inj 256).mp h6
      rw [h3 rfl, UInt64.sub_zero] at h5
      simp [he, CStyle.CCast.cast]
      exact h5
    · obtain rfl := (UInt64.add_left_inj 256).mp h6
      simp [he, hk.symm, h5]
  · by_cases hw : event.kind = SERVER_WRITE <;> by_cases hu : event.kind = SERVER_UPDATE_RESULT <;> simp [hw, hu]

/-! ## What counts as a use -/

theorem blob_in_eq {T : Type} [CArray T Digest] (ds : T) (n : uint32_t) (key : index_key) :
    blob_in ds n.toNat key = (!key.is_result && digests_contain ds n key.digest) := by
  rw [Bool.eq_iff_iff, blob_in, decide_eq_true_iff, Bool.and_eq_true, digests_contain_iff]
  simp only [blob_key_iff, UInt32.lt_iff_toNat_lt]
  cases key.is_result <;> simp

/-- The server after a call that only used something. -/
theorem goes_first_touched {limit k p} {s : server_state} (h : Good limit k s) (hf : Fresh (fun _ => false) s.1)
    {ix : storage_index} (t : Touch p s.1 ix) {used other : index_key} (hu : p used = true) (ho : p other = false)
    (later : server_event) : goes_first ix s.2.1 s.2.2 other used later = true := by
  have h' : Good limit k (ix, s.2) :=
    ⟨h.tidy.touch t, fun key => (h.same key).trans (index_has_touch h.tidy.wf t key).symm⟩
  exact goes_first_true h' (hf.touch t) (by simp [hu]) (by simp [ho]) later

#property prop_FindMissingBlobs_uses_what_is_there by
  intro limit S _ events n request later d other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_FindMissingBlobs_uses_what_is_there, hn]
  obtain ⟨s, hs, h, hf⟩ := group_started limit events hn
  simp only [prop_FindMissingBlobs_uses_what_is_there, server_FindMissingBlobs_eq]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = r at hs ⊢
  subst hs
  have g := goes_first_touched h hf (server_use_blobs_touch h.tidy.wf h.tidy.keys request.blob_digests
    request.n_blob_digests) (used := blob_key d) (other := other) (later := later)
  rw [blob_in_eq, blob_in_eq] at g
  by_cases h1 : digests_contain request.blob_digests request.n_blob_digests d = true
  · cases h2 : other.is_result <;>
      cases h3 : digests_contain request.blob_digests request.n_blob_digests other.digest <;>
        simp [hn, h1, h2, h3, show (blob_key d).is_result = false from rfl, show (blob_key d).digest = d from rfl] at g ⊢ <;>
          exact g
  · simp [hn, h1]

#property prop_Read_uses_the_blob by
  intro limit S _ events n request later other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_Read_uses_the_blob, hn]
  obtain ⟨s, hs, h, hf⟩ := group_started limit events hn
  simp only [prop_Read_uses_the_blob, server_Read_eq, index_key_equal_eq]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = r at hs ⊢
  subst hs
  have g := goes_first_touched h hf (index_use_touch h.tidy.wf h.tidy.keys (blob_key request.resource))
    (used := blob_key request.resource) (other := other) (later := later) (by simp)
  by_cases h1 : (Read r.2.1 request default).1 = RPC_OK
  · by_cases h2 : other = blob_key request.resource
    · simp [hn, h1, h2]
    · simp [hn, h1, h2] at g ⊢
      exact g
  · simp [hn, h1]

/-- The server after a call that stored something. -/
theorem goes_first_put {limit k size g} {s : server_state} (h : Good limit k s) (hf : Fresh (fun _ => false) s.1)
    {ix : storage_index} {cas : blob_map} {ac : action_map} {used other : index_key} (hb : 256 ≤ size.toNat)
    (p : Put s.1 used size (true, ix) g) (hs : ∀ key, has (ix, cas, ac) key = index_has ix key) (ho : other ≠ used)
    (later : server_event) : goes_first ix cas ac other used later = true :=
  goes_first_true (s := (ix, cas, ac)) ⟨h.tidy.puts p hb, hs⟩ (hf.puts p) (by simp) (by simp [ho]) later

theorem Put.pair {ix key size r g} (p : Put ix key size r g) : Put ix key size (true, r.2) g :=
  ⟨rfl, p.wf, p.newest, p.limit, p.ents, p.bytes, p.all, p.least⟩

#property prop_Write_uses_the_blob by
  intro limit S _ events n T _ requests m later other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_Write_uses_the_blob, hn]
  obtain ⟨s, hs, h, hf⟩ := group_started limit events hn
  simp only [prop_Write_uses_the_blob, index_key_equal_eq]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = r at hs ⊢
  subst hs
  rw [server_Write_eq]
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  by_cases ho : other = blob_key (CArray.get requests 0).resource
  · simp [ho]
  generalize Write r.2.1 requests m default = w
  by_cases h1 : w.1 = RPC_OK
  · by_cases h2 : cas_has r.2.1 (CArray.get requests 0).resource = true
    · have g := goes_first_touched h hf (index_use_touch h.tidy.wf h.tidy.keys (blob_key (CArray.get requests 0).resource))
        (used := blob_key (CArray.get requests 0).resource) (other := other) (later := later) (by simp) (by simp [ho])
      simp [hn, h1, h2, ho]
      exact g
    · rcases server_put_spec h.tidy (blob_key (CArray.get requests 0).resource)
        (CArray.get requests 0).resource.size_bytes.toUInt64 with ⟨-, hb, g, p⟩ | ⟨-, hp⟩
      · have g := goes_first_put h hf hb p.pair (dropped_same _ p.wf w.2.1 r.2.2) ho later
        have p1 := p.ok
        simp only at p1 g
        simp [hn, h1, h2, ho, p1]
        exact g
      · simp only at hp
        simp [hn, h1, h2, hp, h0]
  · simp [hn, h1]

#property prop_UpdateActionResult_uses_the_result by
  intro limit S _ events n request size later other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_UpdateActionResult_uses_the_result, hn]
  obtain ⟨s, hs, h, hf⟩ := group_started limit events hn
  simp only [prop_UpdateActionResult_uses_the_result, index_key_equal_eq]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = r at hs ⊢
  subst hs
  rw [server_UpdateActionResult_eq]
  have h0 : RPC_RESOURCE_EXHAUSTED ≠ RPC_OK := by decide
  by_cases ho : other = result_key request.action_digest
  · simp [ho]
  rcases server_put_spec h.tidy (result_key request.action_digest) size with ⟨-, hb, g, p⟩ | ⟨-, hp⟩
  · have g := goes_first_put h hf hb p.pair (dropped_same _ p.wf r.2.1
      (action_map_put r.2.2 request.action_digest request.action_result)) ho later
    have p1 := p.ok
    simp only at p1 g
    simp [hn, ho, p1]
    exact g
  · simp only at hp
    simp [hn, hp, h0]

/-- `trees_contain` finds a tree with the file. -/
theorem trees_contain_iff {T : Type} [CArray T Digest] (cas : blob_map) (ds : T) (n : uint32_t) (d : Digest) :
    trees_contain cas ds n d = true ↔ ∃ i : uint32_t, i < n ∧
      let tree := tree_at cas (CArray.getU ds (UInt32.toUSize i))
      digests_contain tree.files tree.n_files d = true := by
  unfold trees_contain
  refine (Bool.eq_iff_iff.mp (search_loop cas n (fun cas i =>
    let tree := tree_at cas (CArray.getU ds (UInt32.toUSize i))
    digests_contain tree.files tree.n_files d) true (fun s => ?_) fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> simp [searching, hi, tree_at]
  · cases s.1 <;> rfl
  · simp

theorem tree_file_in_eq {T : Type} [CArray T Digest] (cas : blob_map) (ds : T) (n : uint32_t) (key : index_key) :
    tree_file_in cas ds n.toNat key = (!key.is_result && trees_contain cas ds n key.digest) := by
  rw [Bool.eq_iff_iff, tree_file_in, decide_eq_true_iff, Bool.and_eq_true, trees_contain_iff]
  simp only [blob_in_eq, UInt32.lt_iff_toNat_lt]
  cases key.is_result <;> simp

theorem result_refers_to_eq (cas : blob_map) (r : ActionResult) (d : Digest) :
    result_refers_to cas r d = ((r.has_stdout_digest && decide (r.stdout_digest = d)) ||
      (r.has_stderr_digest && decide (r.stderr_digest = d)) ||
      digests_contain r.output_files r.n_output_files d ||
      (digests_contain r.output_directories r.n_output_directories d ||
        trees_contain cas r.output_directories r.n_output_directories d)) := by
  simp only [result_refers_to, digest_equal_eq]
  generalize digests_contain r.output_files r.n_output_files d = b1
  generalize digests_contain r.output_directories r.n_output_directories d = b2
  generalize trees_contain cas r.output_directories r.n_output_directories d = b3
  cases r.has_stdout_digest <;> cases r.has_stderr_digest <;> by_cases h1 : r.stdout_digest = d <;>
    by_cases h2 : r.stderr_digest = d <;> cases b1 <;> cases b2 <;> simp [h1, h2]

/-- What `server_GetActionResult` uses is what the result needs. -/
theorem needs_eq (cas : blob_map) (d : Digest) (r : ActionResult) (key : index_key) :
    needs cas d r key = result_needs cas d r key := by
  obtain ⟨kind, x⟩ := key
  simp only [needs, result_needs, result_refers_to_eq, blob_in_eq, tree_file_in_eq, digest_equal_eq]
  cases kind <;> simp [blob_key_iff, result_key_iff, eq_comm (a := x)]

#property prop_GetActionResult_uses_the_result_and_its_blobs by
  intro limit S _ events n request later used other
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_GetActionResult_uses_the_result_and_its_blobs, hn]
  obtain ⟨s, hs, h, hf⟩ := group_started limit events hn
  simp only [prop_GetActionResult_uses_the_result_and_its_blobs]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = r at hs ⊢
  subst hs
  obtain ⟨ix', h1, t⟩ := server_GetActionResult_eq h.tidy.wf h.tidy.keys r.2.1 r.2.2 request default
  simp only at h1
  simp only [h1]
  by_cases h2 : (GetActionResult r.2.2 r.2.1 request default).1 = RPC_OK
  · simp only [h2, decide_true, Bool.true_and, needs_eq] at t
    have g := goes_first_touched h hf t (used := used) (other := other) (later := later)
    cases h3 : result_needs r.2.1 request.action_digest (GetActionResult r.2.2 r.2.1 request default).2 used
    · simp [hn, h2]
    · cases h4 : result_needs r.2.1 request.action_digest (GetActionResult r.2.2 r.2.1 request default).2 other
      · simp [hn, h2, h3, h4] at g ⊢
        exact g
      · simp [hn, h2]
  · simp [hn, h2]

/-! ## Something is evicted -/

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.
set_option maxRecDepth 100000

#witness witness_FindMissingBlobs_keeps_the_blob
#witness witness_Read_keeps_the_blob
#witness witness_Write_keeps_the_blob
#witness witness_GetActionResult_keeps_the_result
#witness witness_GetActionResult_keeps_its_blobs
#witness witness_UpdateActionResult_keeps_the_result
