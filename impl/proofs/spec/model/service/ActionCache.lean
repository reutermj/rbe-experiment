module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.History
public import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do
import Std.Tactic.Do
/-! What the calls of `spec.model.service.ActionCache` do, as equations and without loops. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- `Read` finds a blob if the store has it. -/
theorem read_whole_ok (cas : blob_map) (d : Digest) (x : blob) :
    ((read_whole cas d x).1 == RPC_OK) = cas_has cas d := by
  rw [read_whole_eq, cas_has_eq]
  cases stored cas d <;> simp [RPC_OK, RPC_NOT_FOUND]

theorem read_whole_ok_iff (cas : blob_map) (d : Digest) (x : blob) :
    (read_whole cas d x).1 = RPC_OK ↔ cas_has cas d = true := by
  rw [← read_whole_ok cas d x, beq_iff_eq]

/-- What comes before `n + 1`, unless that overflows. -/
theorem lt_next {n : uint32_t} (hn : n ≠ 4294967295) :
    n < n + 1 ∧ ∀ i : uint32_t, i < n + 1 ↔ i < n ∨ i = n := by
  have h : (n + 1).toNat = n.toNat + 1 := by
    have h1 := UInt32.toNat_lt n
    have h2 : n.toNat ≠ 4294967295 := fun h => hn (UInt32.toNat_inj.mp h)
    rw [UInt32.toNat_add]
    simp
    omega
  constructor
  · rw [UInt32.lt_iff_toNat_lt]; omega
  · intro i
    rw [UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
    omega

/-- `cas_has_all` finds that every blob is there. -/
theorem cas_has_all_iff {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) (n : uint32_t) :
    cas_has_all cas ds n = true ↔
      ∀ i : uint32_t, i < n → cas_has cas (CArray.getU ds (UInt32.toUSize i)) = true := by
  unfold cas_has_all
  refine (Bool.eq_iff_iff.mp (search_loop cas n (fun cas i => !cas_has cas (CArray.getU ds (UInt32.toUSize i))) false
    (fun s => ?_) fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> simp [searching, hi]
  · cases s.1 <;> rfl
  · simp

/-- No elements pass, and one more does if it and those before do. -/
theorem cas_has_all_succ {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) (n : uint32_t)
    (hn : n ≠ 4294967295) : cas_has_all cas ds (n + 1) =
      (cas_has_all cas ds n && cas_has cas (CArray.getU ds (UInt32.toUSize n))) := by
  obtain ⟨h1, h2⟩ := lt_next hn
  rw [Bool.eq_iff_iff, Bool.and_eq_true, cas_has_all_iff, cas_has_all_iff]
  refine ⟨fun h => ⟨fun i hi => h i ((h2 i).mpr (.inl hi)), h n h1⟩, fun h i hi => ?_⟩
  rcases (h2 i).mp hi with hi | rfl
  · exact h.1 i hi
  · exact h.2

theorem cas_has_all_zero {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) :
    cas_has_all cas ds 0 = true := (cas_has_all_iff cas ds 0).mpr fun i hi => absurd hi (by simp)

/-- `cas_has_all_trees` finds that every tree is there. -/
theorem cas_has_all_trees_iff {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) (n : uint32_t) :
    cas_has_all_trees cas ds n = true ↔
      ∀ i : uint32_t, i < n → cas_has_tree cas (CArray.getU ds (UInt32.toUSize i)) = true := by
  unfold cas_has_all_trees
  refine (Bool.eq_iff_iff.mp (search_loop cas n (fun cas i => !cas_has_tree cas (CArray.getU ds (UInt32.toUSize i))) false
    (fun s => ?_) fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> simp [searching, hi]
  · cases s.1 <;> rfl
  · simp

/-- No elements pass, and one more does if it and those before do. -/
theorem cas_has_all_trees_succ {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) (n : uint32_t)
    (hn : n ≠ 4294967295) : cas_has_all_trees cas ds (n + 1) =
      (cas_has_all_trees cas ds n && cas_has_tree cas (CArray.getU ds (UInt32.toUSize n))) := by
  obtain ⟨h1, h2⟩ := lt_next hn
  rw [Bool.eq_iff_iff, Bool.and_eq_true, cas_has_all_trees_iff, cas_has_all_trees_iff]
  refine ⟨fun h => ⟨fun i hi => h i ((h2 i).mpr (.inl hi)), h n h1⟩, fun h i hi => ?_⟩
  rcases (h2 i).mp hi with hi | rfl
  · exact h.1 i hi
  · exact h.2

theorem cas_has_all_trees_zero {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) :
    cas_has_all_trees cas ds 0 = true := (cas_has_all_trees_iff cas ds 0).mpr fun i hi => absurd hi (by simp)

/-- `cas_has_tree`, by what `Read` answers. -/
theorem cas_has_tree_eq (cas : blob_map) (d : Digest) (x : blob) :
    cas_has_tree cas d = (cas_has cas d && ((tree_of (read_whole cas d x).2).valid &&
      cas_has_all cas (tree_of (read_whole cas d x).2).files
        (tree_of (read_whole cas d x).2).n_files)) := by
  rw [← read_whole_ok cas d x]
  simp only [cas_has_tree, read_whole]
  generalize Read cas _ _ = r
  by_cases h : r.1 = RPC_OK <;> by_cases h2 : (tree_of r.2.data).valid = true <;> simp [h, h2]

/-- `cas_has_result` checks stdout, stderr, the files and the trees. -/
theorem cas_has_result_eq (cas : blob_map) (r : ActionResult) :
    cas_has_result cas r = ((!r.has_stdout_digest || cas_has cas r.stdout_digest) &&
      (!r.has_stderr_digest || cas_has cas r.stderr_digest) &&
      cas_has_all cas r.output_files r.n_output_files &&
      cas_has_all_trees cas r.output_directories r.n_output_directories) := by
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    cases h3 : cas_has cas r.stdout_digest <;> cases h4 : cas_has cas r.stderr_digest <;>
    cases h5 : cas_has_all cas r.output_files r.n_output_files <;>
    simp [cas_has_result, h1, h2, h3, h4, h5]

theorem GetActionResult_eq (ac : action_map) (cas : blob_map) (q : GetActionResultRequest)
    (x : ActionResult) : GetActionResult ac cas q x =
      match ac.find q.action_digest with
      | none => (RPC_NOT_FOUND, x)
      | some r => if cas_has_result cas r then (RPC_OK, r) else (RPC_NOT_FOUND, x) := by
  cases h : ac.find q.action_digest with
  | none => simp [GetActionResult, action_map_has, h]
  | some r =>
    by_cases h2 : cas_has_result cas r = true <;>
      simp [GetActionResult, action_map_has, action_map_get, h, h2]

theorem UpdateActionResult_eq (ac : action_map) (q : UpdateActionResultRequest) (x : ActionResult) :
    UpdateActionResult ac q x =
      (RPC_OK, action_map_put ac q.action_digest q.action_result, q.action_result) := by
  simp [UpdateActionResult, action_map_get, action_map_put]
