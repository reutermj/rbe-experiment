module

public import CStyle
public import spec.model.cluster.Cas.Properties
public import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do

/-! Proof helpers: the shards hold together what the one store holds, after any history. Nobody reviewing the model or its properties has to
read them: the build checks them. -/

open Std.Do CStyle.Ext.Api
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- Each blob's shard holds for it what the one store does. A blob on another shard, which nothing would find, is allowed. -/
def shards_hold (shards : Array blob_map) (one : blob_map) : Prop :=
  shards.size = 4 ∧ ∀ d, shards[(shard_of d).toNat]!.find d = one.find d

theorem shard_of_lt (d : Digest) : (shard_of d).toNat < 4 := by
  simp [shard_of, NUM_SHARDS, UInt32.toNat_mod]
  omega

theorem cluster_new_hold :
    shards_hold (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS) #[]) Cas.new := by
  have hs : (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS) #[] : Array blob_map) =
      #[default, default, default, default] := by rfl
  rw [hs]
  refine ⟨rfl, fun d => ?_⟩
  have := shard_of_lt d
  generalize (shard_of d).toNat = k at this
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- Replacing the shard of `d` by `m`, which differs from it for `d` alone, as the one store changes. C-style code takes the shard out of
the array while a call works on it, hence two writes. -/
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
  by_cases hn : Upload.names_blob rs n = false
  · simpa [cluster_Write, Write_eq, hn] using h
  · by_cases h1 : (stored one (CArray.get rs 0).resource).isSome = true
    · simp [cluster_Write, Write_eq, hn, hs, h1]
      exact shards_hold_replace h (h.2 _) (fun _ _ => rfl) fun _ _ => rfl
    · by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get rs 0).resource.size_bytes
      · simp [cluster_Write, Write_eq, hn, hs, h1, hz]
        exact shards_hold_replace h (h.2 _) (fun _ _ => rfl) fun _ _ => rfl
      by_cases h2 : Upload.is_whole rs n = true ∧
          (CArray.get rs 0).resource = Digest.of (Upload.data rs n)
      · simp only [cluster_Write, Write_eq, eq_false hz]
        simp [hn, hs, h1, h2.1, ← h2.2]
        exact shards_hold_replace h (by simp [blob_map_put])
          (fun x hx => by simp [blob_map_put, hx]) fun x hx => by simp [blob_map_put, hx]
      · simp only [cluster_Write, Write_eq, eq_false hz]
        simp [hn, hs, h1, h2]
        exact shards_hold_replace h (h.2 _) (fun _ _ => rfl) fun _ _ => rfl

theorem cluster_evict_hold {shards : Array blob_map} {one : blob_map} (d : Digest)
    (h : shards_hold shards one) :
    shards_hold (cluster_evict shards d).2 (Cas.evict one d).2 := by
  simp [cluster_evict, Cas.evict]
  exact shards_hold_replace h (by simp [blob_map_remove])
    (fun x hx => by simp [blob_map_remove, hx]) fun x hx => by simp [blob_map_remove, hx]

theorem cluster_Read_eq {shards : Array blob_map} {one : blob_map} (q : ReadRequest)
    (out : ReadResponse) (h : shards_hold shards one) :
    (cluster_Read shards q out).1 = (Read one q out).1 ∧
      (cluster_Read shards q out).2 = (Read one q out).2 := by
  simp [cluster_Read, Read_eq, shards_hold_stored h]

theorem cluster_FindMissingBlobs_contain (shards : cluster_store) (one : blob_map)
    (r : FindMissingBlobsRequest) (d : Digest) (h : shards_hold shards.toArray one) :
    Digest.is_among (cluster_FindMissingBlobs shards r).missing_blob_digests
      (cluster_FindMissingBlobs shards r).n_missing_blob_digests d =
    (Digest.is_among r.blob_digests r.n_blob_digests d && !Cas.has one d) := by
  have hc : ∀ x, Cas.has (CArray.getU shards (UInt32.toUSize (shard_of x))) x = Cas.has one x := fun x => by
    have : CArray.getU shards (UInt32.toUSize (shard_of x)) = shards.toArray[(shard_of x).toNat]! :=
      CArray.getU_array shards.toArray _ |>.trans (by simp)
    rw [cas_has_eq, cas_has_eq, this, shards_hold_stored h]
  apply lists_missing_end
  generalize h : cluster_FindMissingBlobs shards r = out
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (r.n_blob_digests.toNat - s.2.2.toNat)
  | inv2 => ⇓ x => match x with
    | .inl s => ⌜s.1 = shards ∧ s.2.2 ≤ r.n_blob_digests ∧
        lists_missing (Cas.has one) r d s.2.1 s.2.2⌝
    | .inr s => ⌜lists_missing (Cas.has one) r d s.2.1 r.n_blob_digests⌝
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

/-! The shards as one server. Its state is an array with a fixed size, and what is above is about any array. The calls do the
same to both. -/

/-- The one store that the shards are together. -/
def one_store (shards : cluster_store) : blob_map := ⟨fun d => (CArray.get shards (shard_of d).toNat).find d⟩

theorem one_store_hold (shards : cluster_store) : shards_hold shards.toArray (one_store shards) := ⟨by simp, fun _ => rfl⟩

theorem one_store_eq {shards : cluster_store} {one : blob_map} (h : shards_hold shards.toArray one) : one_store shards = one := by
  have : (one_store shards).find = one.find := funext fun d => h.2 d
  cases one; exact congrArg blob_map.mk this

theorem one_store_new : one_store cas_server.new = Cas.new := by
  refine one_store_eq ⟨by simp, fun d => ?_⟩
  have := shard_of_lt d
  simp [cas_server.new, getElem!_pos, this]

theorem one_store_evict (shards : cluster_store) (d : Digest) :
    one_store (cas_server.evict shards d).2 = (Cas.evict (one_store shards) d).2 :=
  one_store_eq (cluster_evict_hold d (one_store_hold shards))

theorem one_store_Read (shards : cluster_store) (q : ReadRequest) (out : ReadResponse) :
    cas_server.Read shards q out = Read (one_store shards) q out :=
  have h := cluster_Read_eq q out (one_store_hold shards)
  Prod.ext h.1 h.2

theorem cluster_Write_toArray {S : Type} [CArray S WriteRequest] (shards : cluster_store) (rs : S) (n : uint32_t) (out : WriteResponse) :
    (cluster_Write shards rs n out).1 = (cluster_Write shards.toArray rs n out).1 ∧
      (cluster_Write shards rs n out).2.2 = (cluster_Write shards.toArray rs n out).2.2 ∧
      (cluster_Write shards rs n out).2.1.toArray = (cluster_Write shards.toArray rs n out).2.1 := by
  unfold cluster_Write
  by_cases h : (!CStyle.CCond.isTrue (Upload.names_blob rs n)) = true <;> simp only [h] <;> exact ⟨rfl, rfl, rfl⟩

theorem one_store_Write {S : Type} [CArray S WriteRequest] (shards : cluster_store) (rs : S) (n : uint32_t) (out : WriteResponse) :
    (cas_server.Write shards rs n out).1 = (Write (one_store shards) rs n out).1 ∧
      (cas_server.Write shards rs n out).2.2 = (Write (one_store shards) rs n out).2.2 ∧
      one_store (cas_server.Write shards rs n out).2.1 = (Write (one_store shards) rs n out).2.1 := by
  obtain ⟨h1, h2, h3⟩ := cluster_Write_toArray shards rs n out
  obtain ⟨g1, g2, g3⟩ := cluster_Write_hold rs n out (one_store_hold shards)
  exact ⟨h1.trans g1, h2.trans g2, one_store_eq (h3 ▸ g3)⟩

theorem one_store_FindMissingBlobs (shards : cluster_store) (r : FindMissingBlobsRequest) (d : Digest) :
    Digest.is_among (cas_server.FindMissingBlobs shards r).missing_blob_digests
      (cas_server.FindMissingBlobs shards r).n_missing_blob_digests d =
    Digest.is_among (FindMissingBlobs (one_store shards) r).missing_blob_digests
      (FindMissingBlobs (one_store shards) r).n_missing_blob_digests d := by
  rw [FindMissingBlobs_contain]
  exact cluster_FindMissingBlobs_contain shards _ r d (one_store_hold shards)

theorem one_store_step (shards : cluster_store) (e : cas_event) : one_store (cas_step shards e) = cas_step (one_store shards) e := by
  unfold cas_step
  simp only [cas_server_Write, cas_server_evict]
  split
  · exact (one_store_Write _ _ _ _).2.2
  · split
    · exact one_store_evict _ _
    · rfl

theorem one_store_run {S : Type} [CArray S cas_event] (shards : cluster_store) (events : S) (n : uint32_t) :
    one_store (Cas.run shards events n).2 = (Cas.run (one_store shards) events n).2 := by
  rw [cas_run_eq, cas_run_eq]
  induction n.toNat with
  | zero => rfl
  | succ k ih => rw [cas_after, cas_after, one_store_step, ih]

#property prop_cluster_Read_looks_like_one_store by
  intro S _ events n request
  have h (s : cluster_store) (q out) : cluster_Read s q out = Read (one_store s) q out := one_store_Read s q out
  simp [prop_cluster_Read_looks_like_one_store, h, one_store_run, one_store_new, is_same_blob_self]

#property prop_cluster_Write_looks_like_one_store by
  intro S _ events n T _ requests n_requests
  have h (s : cluster_store) (out) :
      (cluster_Write s requests n_requests out).1 = _ ∧ (cluster_Write s requests n_requests out).2.2 = _ ∧ _ :=
    one_store_Write s requests n_requests out
  simp [prop_cluster_Write_looks_like_one_store, h, one_store_run, one_store_new]

#property prop_cluster_FindMissingBlobs_looks_like_one_store by
  intro S _ events n request d
  have h (s : cluster_store) (d) : Digest.is_among (cluster_FindMissingBlobs s request).missing_blob_digests
    (cluster_FindMissingBlobs s request).n_missing_blob_digests d = _ := one_store_FindMissingBlobs s request d
  simp [prop_cluster_FindMissingBlobs_looks_like_one_store, h, one_store_run, one_store_new]
