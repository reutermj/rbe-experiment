module

public import CStyle
public import spec.model.cluster.Cas.Properties
public import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do

/-! Proof helpers: the shards hold together what the one store holds, after any history. Nobody
reviewing the model or its properties has to read them: the build checks them. -/

open Std.Do CStyle.Ext.Api
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- Each blob's shard holds for it what the one store does. A blob on another shard, which nothing
would find, is allowed. -/
def shards_hold (shards : Array blob_map) (one : blob_map) : Prop :=
  shards.size = 4 ∧ ∀ d, shards[(shard_of d).toNat]!.find d = one.find d

theorem shard_of_lt (d : Digest) : (shard_of d).toNat < 4 := by
  simp [shard_of, NUM_SHARDS, UInt32.toNat_mod]
  omega

theorem cluster_new_hold :
    shards_hold (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS) #[]) cas_new := by
  have hs : (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS) #[] : Array blob_map) =
      #[default, default, default, default] := by rfl
  rw [hs]
  refine ⟨rfl, fun d => ?_⟩
  have := shard_of_lt d
  generalize (shard_of d).toNat = k at this
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- Replacing the shard of `d` by `m`, which differs from it for `d` alone, as the one store
changes. C-style code takes the shard out of the array while a call works on it, hence two writes. -/
theorem shards_hold_replace {shards : Array blob_map} {one one' m : blob_map} {d : Digest}
    (h : shards_hold shards one) (hd : m.find d = one'.find d)
    (hm : ∀ x, x ≠ d → m.find x = shards[(shard_of d).toNat]!.find x)
    (h1 : ∀ x, x ≠ d → one'.find x = one.find x) :
    shards_hold ((shards.modify (shard_of d).toNat fun _ => default).modify (shard_of d).toNat
      fun _ => m) one' := by
  refine ⟨by simp [h.1], fun x => ?_⟩
  have hx : (shard_of x).toNat < shards.size := h.1 ▸ shard_of_lt x
  rw [getElem!_pos _ _ (by simpa using hx), Array.getElem_modify]
  by_cases hxd : x = d
  · subst hxd
    simpa using hd
  · rw [h1 x hxd, ← h.2 x]
    split
    · rename_i hk
      rw [hm x hxd, hk]
    · rename_i hk
      simp [Array.getElem_modify, hk, getElem!_pos, hx]

/-- Clients see the same blobs. -/
theorem shards_hold_stored {shards : Array blob_map} {one : blob_map} (h : shards_hold shards one)
    (d : Digest) : stored shards[(shard_of d).toNat]! d = stored one d := by
  simp [stored, h.2 d]

theorem cluster_Write_hold {S : Type} [CArray S WriteRequest] {shards : Array blob_map}
    {one : blob_map} (rs : S) (n : uint32_t) (out : WriteResponse) (h : shards_hold shards one) :
    (cluster_Write shards rs n out).1 = (Write one rs n out).1 ∧
      (cluster_Write shards rs n out).2.2 = (Write one rs n out).2.2 ∧
      shards_hold (cluster_Write shards rs n out).2.1 (Write one rs n out).2.1 := by
  have hs := shards_hold_stored h (CArray.get rs 0).resource
  by_cases hn : write_names_blob rs n = false
  · simpa [cluster_Write, Write_eq, hn] using h
  · by_cases h1 : (stored one (CArray.get rs 0).resource).isSome = true
    · simp [cluster_Write, Write_eq, hn, hs, h1]
      exact shards_hold_replace h (h.2 _) (fun _ _ => rfl) fun _ _ => rfl
    · by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get rs 0).resource.size_bytes
      · simp [cluster_Write, Write_eq, hn, hs, h1, hz]
        exact shards_hold_replace h (h.2 _) (fun _ _ => rfl) fun _ _ => rfl
      by_cases h2 : write_is_whole rs n = true ∧
          (CArray.get rs 0).resource = digest_of (write_data rs n)
      · simp only [cluster_Write, Write_eq, eq_false hz]
        simp [hn, hs, h1, h2.1, ← h2.2]
        exact shards_hold_replace h (by simp [blob_map_put])
          (fun x hx => by simp [blob_map_put, hx]) fun x hx => by simp [blob_map_put, hx]
      · simp only [cluster_Write, Write_eq, eq_false hz]
        simp [hn, hs, h1, h2]
        exact shards_hold_replace h (h.2 _) (fun _ _ => rfl) fun _ _ => rfl

theorem cluster_evict_hold {shards : Array blob_map} {one : blob_map} (d : Digest)
    (h : shards_hold shards one) :
    shards_hold (cluster_evict shards d).2 (cas_evict one d).2 := by
  simp [cluster_evict, cas_evict]
  exact shards_hold_replace h (by simp [blob_map_remove])
    (fun x hx => by simp [blob_map_remove, hx]) fun x hx => by simp [blob_map_remove, hx]

theorem cluster_Read_eq {shards : Array blob_map} {one : blob_map} (q : ReadRequest)
    (out : ReadResponse) (h : shards_hold shards one) :
    (cluster_Read shards q out).1 = (Read one q out).1 ∧
      (cluster_Read shards q out).2 = (Read one q out).2 := by
  simp [cluster_Read, Read_eq, shards_hold_stored h]

theorem cluster_FindMissingBlobs_contain {shards : Array blob_map} {one : blob_map}
    (r : FindMissingBlobsRequest) (d : Digest) (h : shards_hold shards one) :
    digests_contain (cluster_FindMissingBlobs shards r).missing_blob_digests
      (cluster_FindMissingBlobs shards r).n_missing_blob_digests d =
    (digests_contain r.blob_digests r.n_blob_digests d && !cas_has one d) := by
  have hc : ∀ x, cas_has shards[(shard_of x).toNat]! x = cas_has one x := fun x => by
    rw [cas_has_eq, cas_has_eq, shards_hold_stored h]
  apply lists_missing_end
  generalize h : cluster_FindMissingBlobs shards r = out
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (r.n_blob_digests.toNat - s.2.2.toNat)
  | inv2 => ⇓ x => match x with
    | .inl s => ⌜s.1 = shards ∧ s.2.2 ≤ r.n_blob_digests ∧
        lists_missing (cas_has one) r d s.2.1 s.2.2⌝
    | .inr s => ⌜lists_missing (cas_has one) r d s.2.1 r.n_blob_digests⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i s _ sh _ resp i hi _ _ _ _ hm hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hsh, hle, h⟩ := hinv
    obtain ⟨hsum, hle'⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, hsh, hle', ?_⟩
    · simp +zetaDelta [hsum] at hv ⊢
      omega
    · simp +zetaDelta [hsh, hc] at hm
      first
      | exact lists_missing_push hi (by simpa using hm) h
      | exact lists_missing_skip hi (by simpa using hm) h
  case vc5 =>
    rename_i s _ _ _ _ i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hi
    rw [← UInt32.le_antisymm hinv.2.2.1 hi]
    exact hinv.2.2.2
  case vc6 => exact ⟨trivial, by simp [UInt32.le_iff_toNat_le], lists_missing_start⟩

/-- The shards after `n` events hold what the one store does after them. -/
theorem cluster_run_hold {S : Type} [CArray S cas_event] (shards : Array blob_map) (one : blob_map)
    (events : S) (n : uint32_t) (h0 : shards_hold shards one) :
    shards_hold (cluster_run shards events n).2 (cas_run one events n).2 := by
  rw [cas_run_eq]
  generalize h : cluster_run shards events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜shards_hold s.1 (cas_after one events s.2.2.toNat) ∧ s.2.1 = events ∧ s.2.2 ≤ n⌝
    | .inr s => ⌜shards_hold s.1 (cas_after one events n.toNat)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ i hi _ _ _ hk hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi hk
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, hinv.2.2.1, hle⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rw [hinv.2.2.1] at hk
      simp +zetaDelta only [hsum, cas_after, hinv.2.2.1, UInt32.ofNat_toNat, cas_step, hk]
      exact (cluster_Write_hold _ _ _ hinv.2.1).2.2
  case vc2 | vc3 =>
    rename_i s _ _ _ _ i hi _ _ _ hw hk hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi hw hk
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, hinv.2.2.1, hle⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rw [hinv.2.2.1] at hw hk
      simp +zetaDelta only [hsum, cas_after, hinv.2.2.1, UInt32.ofNat_toNat, cas_step, hw, hk]
      first
      | exact cluster_evict_hold _ hinv.2.1
      | exact hinv.2.1
  case vc6 =>
    rename_i s _ _ _ _ i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    rw [← UInt32.le_antisymm hinv.2.2.2 hge]
    exact hinv.2.1
  case vc7 => exact ⟨h0, trivial, by simp [UInt32.le_iff_toNat_le]⟩

#property prop_cluster_Read_looks_like_one_store by
  intro S _ events n request
  have h := cluster_run_hold _ _ events n cluster_new_hold
  simp only [prop_cluster_Read_looks_like_one_store]
  generalize (cluster_run (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS)
    (#[] : Array blob_map)) events n).2 = shards at h
  generalize (cas_run cas_new events n).2 = one at h
  simp [cluster_Read_eq request _ h, blob_equal_self]

#property prop_cluster_Write_looks_like_one_store by
  intro S _ events n T _ requests n_requests
  have h := cluster_run_hold _ _ events n cluster_new_hold
  simp only [prop_cluster_Write_looks_like_one_store]
  generalize (cluster_run (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS)
    (#[] : Array blob_map)) events n).2 = shards at h
  generalize (cas_run cas_new events n).2 = one at h
  simp [cluster_Write_hold requests n_requests _ h]

#property prop_cluster_FindMissingBlobs_looks_like_one_store by
  intro S _ events n request d
  have h := cluster_run_hold _ _ events n cluster_new_hold
  simp only [prop_cluster_FindMissingBlobs_looks_like_one_store]
  generalize (cluster_run (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS)
    (#[] : Array blob_map)) events n).2 = shards at h
  generalize (cas_run cas_new events n).2 = one at h
  simp [cluster_FindMissingBlobs_contain request d h, FindMissingBlobs_contain]

theorem cluster_step_hold {shards : Array blob_map} {one : blob_map} (e : cas_event)
    (h : shards_hold shards one) :
    shards_hold (if e.kind == CAS_WRITE then
        (cluster_Write shards e.requests e.n_requests default).2.1
      else if e.kind == CAS_EVICT then (cluster_evict shards e.evicted).2 else shards)
      (cas_step one e) := by
  unfold cas_step
  split
  · exact (cluster_Write_hold _ _ _ h).2.2
  · split
    · exact cluster_evict_hold _ h
    · exact h

#property prop_cluster_histories_apply_every_event by
  intro S _ events n d
  by_cases hn : n = 4294967295
  · simp [prop_cluster_histories_apply_every_event, hn]
  · have h1 := cluster_run_hold _ _ events (n + 1) cluster_new_hold
    have h2 := cluster_step_hold (CArray.getU events (UInt32.toUSize n))
      (cluster_run_hold _ _ events n cluster_new_hold)
    rw [cas_run_succ _ _ _ hn] at h1
    simp only [prop_cluster_histories_apply_every_event]
    generalize (cluster_run (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS)
      (#[] : Array blob_map)) events (n + 1)).2 = all at h1
    generalize (cluster_run (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS)
      (#[] : Array blob_map)) events n).2 = shards at h2
    by_cases hw : ((CArray.getU events (UInt32.toUSize n)).kind == CAS_WRITE) = true
    · rw [ite_eq_left hw] at h2
      simp only [hw]
      simp [hn, cluster_Read_eq _ _ h1, cluster_Read_eq _ _ h2, blob_equal_self]
    · rw [ite_eq_right hw] at h2
      by_cases he : ((CArray.getU events (UInt32.toUSize n)).kind == CAS_EVICT) = true
      · rw [ite_eq_left he] at h2
        simp only [hw, he]
        simp [hn, cluster_Read_eq _ _ h1, cluster_Read_eq _ _ h2, blob_equal_self]
      · rw [ite_eq_right he] at h2
        simp only [hw, he]
        simp [hn, cluster_Read_eq _ _ h1, cluster_Read_eq _ _ h2, blob_equal_self]
