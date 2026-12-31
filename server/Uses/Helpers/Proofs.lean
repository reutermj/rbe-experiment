module

public import CStyle
public import server.Uses.Helpers
public import server.Uses.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs

/-! Proves the properties of `server.Uses.Helpers`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_blob_key_names_a_blob by
  intro d
  simp [prop_blob_key_names_a_blob, digest_equal_eq, show blob_key d = ⟨false, d⟩ from rfl]

#pins blob_key from prop_blob_key_names_a_blob by
  intro g h d
  have h := h d
  cases hk : (g d).is_result <;> simp [prop_blob_key_names_a_blob, digest_equal_eq, hk] at h
  exact index_key.ext _ _ hk h

#property prop_result_key_names_a_result by
  intro d
  simp [prop_result_key_names_a_result, digest_equal_eq, show result_key d = ⟨true, d⟩ from rfl]

#pins result_key from prop_result_key_names_a_result by
  intro g h d
  have h := h d
  cases hk : (g d).is_result <;> simp [prop_result_key_names_a_result, digest_equal_eq, hk] at h
  exact index_key.ext _ _ hk h

#property prop_is_empty_blob_is_true_of_one_key by
  intro key
  simp [prop_is_empty_blob_is_true_of_one_key, is_empty_blob_eq, index_key_equal_eq]

#pins is_empty_blob from prop_is_empty_blob_is_true_of_one_key by
  intro g h key
  have h := h key
  simpa [prop_is_empty_blob_is_true_of_one_key, is_empty_blob_eq, index_key_equal_eq] using h

theorem can_fit_eq (limit size : uint64_t) : can_fit limit size =
    (decide (size ≤ size + ENTRY_OVERHEAD) && decide (size + ENTRY_OVERHEAD ≤ limit)) := by
  have h : ENTRY_OVERHEAD.toNat = 256 := rfl
  have h1 := UInt64.toNat_lt size
  have h2 := UInt64.toNat_lt limit
  rw [Bool.eq_iff_iff, can_fit_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_add, h, fits]
  omega

#property prop_can_fit_counts_the_overhead by
  intro limit size
  simp [prop_can_fit_counts_the_overhead, can_fit_eq]

#pins can_fit from prop_can_fit_counts_the_overhead by
  intro g h limit size
  have h := h limit size
  rw [can_fit_eq]
  simpa [prop_can_fit_counts_the_overhead] using h

#property prop_goes_first_compares_what_is_left by
  intro ix cas ac other used later
  have h := goes_first_eq (ix, cas, ac) other used later
  simp only at h
  simp only [prop_goes_first_compares_what_is_left, h, index_key_equal_eq]
  generalize server_has cas ac used = b1
  generalize server_has cas ac other = b2
  generalize is_empty_blob other = b3
  generalize server_has _ _ used = b4
  generalize server_has _ _ other = b5
  by_cases h1 : later.kind = SERVER_UPDATE_RESULT <;>
    by_cases h2 : other = result_key later.update_result.action_digest <;>
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [h1, h2]

#pins goes_first from prop_goes_first_compares_what_is_left by
  intro g h ix cas ac other used later
  have h := h ix cas ac other used later
  have h0 := goes_first_eq (ix, cas, ac) other used later
  simp only at h0
  rw [h0]
  simp only [index_key_equal_eq] at h
  revert h
  generalize g ix cas ac other used later = b
  generalize server_has cas ac used = b1
  generalize server_has cas ac other = b2
  generalize is_empty_blob other = b3
  generalize server_has _ _ used = b4
  generalize server_has _ _ other = b5
  by_cases h1 : later.kind = SERVER_UPDATE_RESULT <;>
    by_cases h2 : other = result_key later.update_result.action_digest <;>
      cases b <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [h1, h2]

/-! ## What a result needs -/

theorem trees_contain_succ {T : Type} [CArray T Digest] (cas : blob_map) (ds : T) (d : Digest) (n : uint32_t)
    (hn : n ≠ 4294967295) : trees_contain cas ds (n + 1) d = (trees_contain cas ds n d ||
      digests_contain (tree_at cas (CArray.getU ds (UInt32.toUSize n))).files
        (tree_at cas (CArray.getU ds (UInt32.toUSize n))).n_files d) := by
  obtain ⟨h1, h2⟩ := lt_next hn
  rw [Bool.eq_iff_iff, Bool.or_eq_true, trees_contain_iff, trees_contain_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    rcases (h2 i).mp hi with h3 | rfl
    · exact .inl ⟨i, h3, h⟩
    · exact .inr h
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, (h2 i).mpr (.inl hi), h⟩
    · exact ⟨n, h1, h⟩

theorem trees_contain_zero {T : Type} [CArray T Digest] (cas : blob_map) (ds : T) (d : Digest) :
    trees_contain cas ds 0 d = false := by
  rw [Bool.eq_false_iff, Ne, trees_contain_iff]
  rintro ⟨i, hi, -⟩
  simp at hi

#property prop_trees_contain_looks_at_each by
  intro cas S _ digests n d
  by_cases hn : n = 4294967295
  · simp [prop_trees_contain_looks_at_each, trees_contain_zero, hn]
  · simp only [prop_trees_contain_looks_at_each, trees_contain_zero, trees_contain_succ _ _ _ _ hn]
    simp [tree_at]

#pins trees_contain from prop_trees_contain_looks_at_each by
  intro g h cas ds n d
  have h0 : g cas ds 0 d = false := by
    have h := h cas ds 4294967295 d
    cases h0 : g cas ds 0 d <;> simp [h0] at h ⊢
  refine same_searches (f := (trees_contain cas ds · d)) (g := (g cas ds · d)) (trees_contain_zero cas ds d) h0
    (trees_contain_succ cas ds d) (fun n hn => ?_) n
  have h := h cas ds n d
  simpa [prop_trees_contain_looks_at_each, h0, hn, tree_at] using h

#property prop_result_refers_to_looks_at_every_part by
  intro cas result d
  simp only [prop_result_refers_to_looks_at_every_part, result_refers_to_eq, digest_equal_eq]
  cases result.has_stdout_digest <;> cases result.has_stderr_digest <;> simp [Bool.or_assoc]

#pins result_refers_to from prop_result_refers_to_looks_at_every_part by
  intro g h cas r d
  have h := h cas r d
  rw [result_refers_to_eq]
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    simpa [prop_result_refers_to_looks_at_every_part, digest_equal_eq, Bool.or_assoc, h1, h2] using h

theorem result_needs_eq (cas : blob_map) (d : Digest) (r : ActionResult) (key : index_key) :
    result_needs cas d r key = (decide (key = result_key d) || (!key.is_result && result_refers_to cas r key.digest)) := by
  obtain ⟨kind, x⟩ := key
  cases kind <;> simp [result_needs, result_key_iff, digest_equal_eq, eq_comm (a := d)]

#property prop_result_needs_itself_and_its_blobs by
  intro cas d result key
  cases h : key.is_result <;> simp [prop_result_needs_itself_and_its_blobs, result_needs_eq, index_key_equal_eq, h]

#pins result_needs from prop_result_needs_itself_and_its_blobs by
  intro g h cas d r key
  have h := h cas d r key
  rw [result_needs_eq]
  cases h1 : key.is_result <;>
    simpa [prop_result_needs_itself_and_its_blobs, index_key_equal_eq, h1] using h

/-! ## Histories -/

theorem same_after (s : server_state) (key : index_key) (i : uint32_t) :
    (same_stored s.2.1 s.2.2 s.2.1 s.2.2 key i && index_size s.1 key == index_size s.1 key) = true := by
  simp [same_stored_self]

#property prop_server_apply_makes_the_call by
  intro limit S _ events n event T _ later m key i
  simp only [prop_server_apply_makes_the_call]
  generalize (server_run (index_new limit) cas_new ac_new events n).2 = s
  rw [server_apply_eq s event]
  simp_all [same_stored_self]

#property prop_server_histories_apply_every_event by
  intro limit S _ events n T _ later m key i
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_server_histories_apply_every_event, hn]
  have h : (server_run (index_new limit) cas_new ac_new events (n + 1)).2 =
      (server_apply (server_run (index_new limit) cas_new ac_new events n).2.1
        (server_run (index_new limit) cas_new ac_new events n).2.2.1
        (server_run (index_new limit) cas_new ac_new events n).2.2.2 (CArray.get events n.toNat)).2 := by
    rw [server_run_eq, server_run_eq, next_toNat hn, server_after]
  simp only [prop_server_histories_apply_every_event, h]
  simp [same_stored_self]

/-- Nothing is missing of one blob if it is there. -/
theorem one_missing (cas : blob_map) (r : FindMissingBlobsRequest) (d : Digest) (hn : r.n_blob_digests = 1)
    (hd : r.blob_digests[0]! = d) :
    ((FindMissingBlobs cas r).n_missing_blob_digests == 0) = cas_has cas d := by
  have h (x : Digest) : digests_contain r.blob_digests r.n_blob_digests x = decide (d = x) := by
    rw [Bool.eq_iff_iff, digests_contain_array, decide_eq_true_iff, hn, ← hd]
    refine ⟨fun ⟨i, hi, h⟩ => ?_, fun h => ⟨0, by decide, h⟩⟩
    have : i = 0 := by have : (1 : uint32_t).toNat = 1 := rfl; omega
    rw [← h, this]
  have h1 := FindMissingBlobs_contain cas r
  simp only [h] at h1
  generalize FindMissingBlobs cas r = f at h1 ⊢
  cases hc : cas_has cas d
  · have h2 := h1 d
    rw [hc] at h2
    refine beq_eq_false_iff_ne.mpr fun h3 => ?_
    rw [h3, digests_contain_zero] at h2
    simp at h2
  · refine beq_iff_eq.mpr (Decidable.byContradiction fun h3 => ?_)
    have h4 : 0 < f.n_missing_blob_digests.toNat := by
      have : f.n_missing_blob_digests.toNat ≠ 0 := fun h => h3 (UInt32.toNat_inj.mp h)
      omega
    have h2 := h1 f.missing_blob_digests[0]!
    rw [(digests_contain_array _ _ _).mpr ⟨0, h4, rfl⟩] at h2
    obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp h2.symm
    rw [← of_decide_eq_true h5, hc] at h6
    cases h6

#property prop_server_has_is_what_clients_find by
  intro cas ac key
  simp only [prop_server_has_is_what_clients_find]
  rw [one_missing cas _ key.digest rfl rfl]
  cases h : key.is_result <;> simp [server_has, h, read_whole_ok]

#pins server_has from prop_server_has_is_what_clients_find by
  intro g h cas ac key
  have h1 := h cas ac key
  have h2 := prop_server_has_is_what_clients_find.holds cas ac key
  simp only [prop_server_has_is_what_clients_find] at h1 h2
  exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm

theorem same_stored_eq (cas : blob_map) (ac : action_map) (cas2 : blob_map) (ac2 : action_map) (key : index_key)
    (i : uint32_t) : same_stored cas ac cas2 ac2 key i =
      if server_has cas ac key != server_has cas2 ac2 key then false
      else if key.is_result then results_agree_at (action_map_get ac key.digest) (action_map_get ac2 key.digest) i
      else blob_equal (read_whole cas key.digest default).2 (read_whole cas2 key.digest default).2 := by
  cases h : key.is_result <;> cases h1 : server_has cas ac key <;> cases h2 : server_has cas2 ac2 key <;>
    simp [same_stored, h, h1, h2]

/-- Nothing is the same as nothing. -/
theorem same_stored_nothing (cas : blob_map) (ac : action_map) (cas2 : blob_map) (ac2 : action_map) (key : index_key)
    (i : uint32_t) (h1 : server_has cas ac key = false) (h2 : server_has cas2 ac2 key = false) :
    same_stored cas ac cas2 ac2 key i = true := by
  rw [same_stored_eq, h1, h2]
  cases hr : key.is_result
  · simp only [server_has, hr] at h1 h2
    simp [read_whole_ok, cas_has_eq] at h1 h2
    simp [read_whole_eq, h1, h2, blob_equal_self]
  · simp only [server_has, hr] at h1 h2
    simp [action_map_has] at h1 h2
    simp [action_map_get, h1, h2, results_agree_self]

#property prop_same_stored_compares_what_is_stored by
  intro cas ac cas2 ac2 key i
  simp only [prop_same_stored_compares_what_is_stored]
  cases h1 : server_has cas ac key <;> cases h2 : server_has cas2 ac2 key
  · simp [same_stored_nothing _ _ _ _ _ _ h1 h2]
  · simp [same_stored_eq, h1, h2]
  · simp [same_stored_eq, h1, h2]
  · cases hr : key.is_result <;> simp [same_stored_eq, h1, h2, hr]

#pins same_stored from prop_same_stored_compares_what_is_stored by
  intro g h cas ac cas2 ac2 key i
  have h := h cas ac cas2 ac2 key i
  cases h1 : server_has cas ac key <;> cases h2 : server_has cas2 ac2 key
  · rw [same_stored_nothing _ _ _ _ _ _ h1 h2]; simpa [h1, h2] using h
  · simpa [same_stored_eq, h1, h2] using h
  · simpa [same_stored_eq, h1, h2] using h
  · cases hr : key.is_result <;> simpa [same_stored_eq, h1, h2, hr] using h
