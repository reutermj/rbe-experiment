module

public import CStyle
public import spec.model.storage.Server
public import impl.proofs.spec.model.storage.History
public import impl.proofs.spec.model.service.ActionCache
import Std.Tactic.Do

/-! What the loops in `spec.model.storage.Server` compute. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-! ## Several uses at once -/

/-- An entry after uses of all keys that `p` accepts. -/
def touched (p : index_key → Bool) (g : UInt64) (e : index_entry) : index_entry :=
  if p e.key then { e with group := g } else e

theorem touched_key (p : index_key → Bool) (g : UInt64) (e : index_entry) : (touched p g e).key = e.key := by
  unfold touched; split <;> rfl

theorem touched_size (p : index_key → Bool) (g : UInt64) (e : index_entry) : (touched p g e).size = e.size := by
  unfold touched; split <;> rfl

/-- `ix'` is `ix` after uses of all keys that `p` accepts. -/
structure Touch (p : index_key → Bool) (ix ix' : storage_index) : Prop where
  ents : ix'.ents = ix.ents.map (touched p ix.newest)
  wf : ix'.Wf
  newest : ix'.newest = ix.newest
  limit : ix'.limit = ix.limit

theorem Touch.none {ix : storage_index} (hw : ix.Wf) : Touch (fun _ => false) ix ix :=
  ⟨(List.map_id _).symm, hw, rfl, rfl⟩

theorem Touch.of_eq {p q : index_key → Bool} {ix ix' : storage_index} (h : Touch p ix ix') (hpq : p = q) :
    Touch q ix ix' := hpq ▸ h

theorem Touch.keys {p ix ix'} (h : Touch p ix ix') : ix'.ents.map (·.key) = ix.ents.map (·.key) := by
  rw [h.ents, List.map_map]
  exact List.map_congr_left fun e _ => touched_key p _ e

theorem Touch.and {p q ix ix' ix''} (h : Touch p ix ix') (h' : Touch q ix' ix'') :
    Touch (fun k => p k || q k) ix ix'' := by
  refine ⟨?_, h'.wf, h'.newest.trans h.newest, h'.limit.trans h.limit⟩
  rw [h'.ents, h.ents, h.newest, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  by_cases hp : p e.key = true <;> by_cases hq : q e.key = true <;> simp [touched, hp, hq]

theorem index_use_touch {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup) (key : index_key) :
    Touch (fun k => decide (k = key)) ix (index_use ix key).2 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := index_use_spec ix key hw hd
  exact ⟨h1.trans (List.map_congr_left fun e _ => by simp [touched, used]), h2, h3, h4⟩

section
variable {S : Type} [CArray S Digest]

/-- Whether a key is that of one of the first `k` blobs. -/
def blob_in (ds : S) (k : Nat) (key : index_key) : Bool :=
  decide (∃ i : uint32_t, i.toNat < k ∧ key = Server.blob_key (CArray.getU ds (UInt32.toUSize i)))

/-- Something is among the first `k + 1` if it is among the first `k`, or it is the next. -/
theorem exists_one_more {p : uint32_t → Prop} (k : uint32_t) :
    (∃ i : uint32_t, i.toNat < k.toNat + 1 ∧ p i) ↔ (∃ i : uint32_t, i.toNat < k.toNat ∧ p i) ∨ p k := by
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases he : i = k
    · exact .inr (he ▸ h)
    · have : i.toNat ≠ k.toNat := fun e => he (UInt32.toNat_inj.mp e)
      exact .inl ⟨i, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem blob_in_succ (ds : S) (k : uint32_t) (key : index_key) :
    blob_in ds (k.toNat + 1) key =
      (blob_in ds k.toNat key || decide (key = Server.blob_key (CArray.getU ds (UInt32.toUSize k)))) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, blob_in, blob_in, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  exact exists_one_more k

theorem server_use_blobs_touch {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup) (ds : S)
    (n : uint32_t) : Touch (blob_in ds n.toNat) ix (Server.use_blobs ix ds n).2 := by
  generalize h : Server.use_blobs ix ds n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ n ∧ Touch (blob_in ds s.2.toNat) ix s.1⌝
    | .inr s => ⌜Touch (blob_in ds n.toNat) ix s.1⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ hinv
    obtain ⟨hv, h1, h2⟩ := hinv
    have hi' : s.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u32 hi'
    have := UInt32.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · refine (h2.and (index_use_touch h2.wf (h2.keys ▸ hd) _)).of_eq (funext fun key => ?_)
      show _ = blob_in ds (s.2 + 1).toNat key
      rw [hs]
      exact (blob_in_succ ds s.2 key).symm
  case vc4 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h1, h2⟩ := hinv
    have hi' : n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt32.le_antisymm h1 hi'] at h2
    exact h2
  case vc5 =>
    refine ⟨by simp [UInt32.le_iff_toNat_le], (Touch.none hw).of_eq (funext fun key => ?_)⟩
    simp [blob_in]

/-- The tree that a digest names, as far as it can be read. -/
def tree_at (cas : blob_map) (d : Digest) : tree_files := tree_of (Cas.read_whole cas d default).2

/-- Whether a key is that of a file in one of the first `k` trees. -/
def tree_file_in (cas : blob_map) (ds : S) (k : Nat) (key : index_key) : Bool :=
  decide (∃ i : uint32_t, i.toNat < k ∧
    blob_in (tree_at cas (CArray.getU ds (UInt32.toUSize i))).files
      (tree_at cas (CArray.getU ds (UInt32.toUSize i))).n_files.toNat key = true)

theorem tree_file_in_succ (cas : blob_map) (ds : S) (k : uint32_t) (key : index_key) :
    tree_file_in cas ds (k.toNat + 1) key = (tree_file_in cas ds k.toNat key ||
      blob_in (tree_at cas (CArray.getU ds (UInt32.toUSize k))).files
        (tree_at cas (CArray.getU ds (UInt32.toUSize k))).n_files.toNat key) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, tree_file_in, tree_file_in, decide_eq_true_iff, decide_eq_true_iff]
  exact exists_one_more k

theorem server_use_trees_touch {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup)
    (cas : blob_map) (ds : S) (n : uint32_t) :
    Touch (fun key => blob_in ds n.toNat key || tree_file_in cas ds n.toNat key) ix
      (Server.use_trees ix cas ds n).2 := by
  have h0 := server_use_blobs_touch hw hd ds n
  generalize h : Server.use_trees ix cas ds n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2.1 = cas ∧ s.2.2 ≤ n ∧
        Touch (fun key => blob_in ds n.toNat key || tree_file_in cas ds s.2.2.toNat key) ix s.1⌝
    | .inr s => ⌜Touch (fun key => blob_in ds n.toNat key || tree_file_in cas ds n.toNat key) ix s.1⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ i hi _ _ _ _ _ _ _ _ hinv
    obtain ⟨hv, hc, h1, h2⟩ := hinv
    have hi' : s.2.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u32 hi'
    have := UInt32.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hc, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · refine (h2.and (server_use_blobs_touch h2.wf (h2.keys ▸ hd) _ _)).of_eq (funext fun key => ?_)
      show _ = (_ || tree_file_in cas ds (s.2.2 + 1).toNat key)
      rw [hs, tree_file_in_succ, ← Bool.or_assoc, tree_at, ← hc]
  case vc4 =>
    rename_i s _ _ _ _ i hi hinv
    obtain ⟨-, -, h1, h2⟩ := hinv
    have hi' : n ≤ s.2.2 := by simpa +zetaDelta using hi
    rw [UInt32.le_antisymm h1 hi'] at h2
    exact h2
  case vc5 =>
    refine ⟨trivial, by simp [UInt32.le_iff_toNat_le], h0.of_eq (funext fun key => ?_)⟩
    simp [tree_file_in]

end

/-! ## What is evicted -/

/-- What is left of the map after the first `k` entries, if only what they name is kept. -/
def blobs_of (ix : storage_index) (cas : blob_map) (k : Nat) : blob_map :=
  ⟨fun d => if ∃ e ∈ ix.entries.toList.take k, e.key = Server.blob_key d then some (blob_map_get cas d) else none⟩

/-- The same for results. -/
def results_of (ix : storage_index) (ac : action_map) (k : Nat) : action_map :=
  ⟨fun d => if ∃ e ∈ ix.entries.toList.take k, e.key = Server.result_key d then some (action_map_get ac d) else none⟩

theorem blob_key_iff (key : index_key) (d : Digest) : key = Server.blob_key d ↔ key.is_result = false ∧ d = key.digest := by
  cases key; simp [show Server.blob_key d = ⟨false, d⟩ from rfl, eq_comm]

theorem result_key_iff (key : index_key) (d : Digest) : key = Server.result_key d ↔ key.is_result = true ∧ d = key.digest := by
  cases key; simp [show Server.result_key d = ⟨true, d⟩ from rfl, eq_comm]

theorem blobs_of_next (ix : storage_index) (hw : ix.Wf) (cas : blob_map) {i : UInt64} (hi : i < ix.n) :
    blobs_of ix cas (i.toNat + 1) =
      if ix.entries[i.toNat]!.key.is_result then blobs_of ix cas i.toNat
      else blob_map_put (blobs_of ix cas i.toNat) ix.entries[i.toNat]!.key.digest
        (blob_map_get cas ix.entries[i.toNat]!.key.digest) := by
  rw [blobs_of, ix.next hw hi]
  generalize ix.entries[i.toNat]! = e
  cases hr : e.key.is_result
  · simp only [blobs_of, blob_map_put, Bool.false_eq_true, ite_false, blob_map.mk.injEq]
    funext d
    by_cases hd : d = e.key.digest <;> simp [or_and_right, exists_or, blob_key_iff, hr, hd]
  · simp [blobs_of, or_and_right, exists_or, blob_key_iff, hr]

theorem results_of_next (ix : storage_index) (hw : ix.Wf) (ac : action_map) {i : UInt64} (hi : i < ix.n) :
    results_of ix ac (i.toNat + 1) =
      if ix.entries[i.toNat]!.key.is_result then
        action_map_put (results_of ix ac i.toNat) ix.entries[i.toNat]!.key.digest
          (action_map_get ac ix.entries[i.toNat]!.key.digest)
      else results_of ix ac i.toNat := by
  rw [results_of, ix.next hw hi]
  generalize ix.entries[i.toNat]! = e
  cases hr : e.key.is_result
  · simp [results_of, or_and_right, exists_or, result_key_iff, hr]
  · simp only [results_of, action_map_put, ite_true, action_map.mk.injEq]
    funext d
    by_cases hd : d = e.key.digest <;> simp [or_and_right, exists_or, result_key_iff, hr, hd]

theorem server_drop_evicted_of (ix : storage_index) (hw : ix.Wf) (cas : blob_map) (ac : action_map) :
    (Server.drop_evicted ix cas ac).2 = (blobs_of ix cas ix.n.toNat, results_of ix ac ix.n.toNat) := by
  generalize h : Server.drop_evicted ix cas ac = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2.2 ≤ ix.n ∧ s.1 = blobs_of ix cas s.2.2.toNat ∧ s.2.1 = results_of ix ac s.2.2.toNat⌝
    | .inr s => ⌜s.1 = blobs_of ix cas ix.n.toNat ∧ s.2.1 = results_of ix ac ix.n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ i hi _ _ _ _ hk _ _ _ hinv
    obtain ⟨hv, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta using hi
    have hk' : ix.entries[s.2.2.toNat]!.key.is_result = true := by simpa +zetaDelta using hk
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show s.1 = blobs_of ix cas (s.2.2 + 1).toNat
      rw [hs, blobs_of_next ix hw cas hi', ite_eq_left hk', h2]
    · show _ = results_of ix ac (s.2.2 + 1).toNat
      rw [hs, results_of_next ix hw ac hi', ite_eq_left hk', ← h3]
      rfl
  case vc2 =>
    rename_i s _ _ _ _ i hi _ _ _ _ hk _ _ _ hinv
    obtain ⟨hv, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta using hi
    have hk' : ¬ ix.entries[s.2.2.toNat]!.key.is_result = true := by simpa +zetaDelta using hk
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = blobs_of ix cas (s.2.2 + 1).toNat
      rw [hs, blobs_of_next ix hw cas hi', ite_eq_right hk', ← h2]
      rfl
    · show s.2.1 = results_of ix ac (s.2.2 + 1).toNat
      rw [hs, results_of_next ix hw ac hi', ite_eq_right hk', h3]
  case vc5 =>
    rename_i s _ _ _ _ i hi hinv
    obtain ⟨-, h1, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h2 h3
    exact ⟨h2, h3⟩
  case vc6 =>
    refine ⟨by simp [UInt64.le_iff_toNat_le], ?_, ?_⟩
    · simp [blobs_of, Cas.new, blob_map_empty]; rfl
    · simp [results_of, ActionCache.new, action_map_empty]; rfl
  case vc7 =>
    rename_i hinv
    exact Prod.ext hinv.1 hinv.2

/-- What `Server.drop_evicted` keeps. -/
theorem server_drop_evicted_eq (ix : storage_index) (hw : ix.Wf) (cas : blob_map) (ac : action_map) :
    let r := Server.drop_evicted ix cas ac
    (∀ d, r.2.1.find d = if index_has ix (Server.blob_key d) then some (blob_map_get cas d) else none) ∧
      ∀ d, r.2.2.find d = if index_has ix (Server.result_key d) then some (action_map_get ac d) else none := by
  simp only [server_drop_evicted_of ix hw, blobs_of, results_of, index_has_iff _ _ hw]
  exact ⟨fun _ => rfl, fun _ => rfl⟩
