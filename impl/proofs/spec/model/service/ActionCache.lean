module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.Server
public import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do
import Std.Tactic.Do
/-! What the calls of `spec.model.service.ActionCache` do, as equations and without loops. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- `Read` finds a blob if the store has it. -/
theorem read_whole_ok (cas : blob_map) (d : Digest) (x : Blob) :
    ((Cas.read_whole cas d x).1 == RPC_OK) = Cas.has cas d := by
  rw [read_whole_eq, cas_has_eq]
  cases stored cas d <;> simp [RPC_OK, RPC_NOT_FOUND]

theorem read_whole_ok_iff (cas : blob_map) (d : Digest) (x : Blob) :
    (Cas.read_whole cas d x).1 = RPC_OK ↔ Cas.has cas d = true := by
  rw [← read_whole_ok cas d x, beq_iff_eq]

theorem can_be_read_has (cas : blob_map) (d : Digest) : Cas.can_be_read cas d = Cas.has cas d := by
  rw [can_be_read_eq, cas_has_eq]

section
variable {Server : Type} [cas_server Server]

theorem can_all_be_read_iff {S : Type} [CArray S Digest] (server : Server) (ds : S) (n : uint32_t) :
    Cas.can_all_be_read server ds n = true ↔
      ∀ i : uint32_t, i < n → Cas.can_be_read server (CArray.getU ds (UInt32.toUSize i)) = true := by
  unfold Cas.can_all_be_read
  refine (Bool.eq_iff_iff.mp (search_loop server n (fun server i => !Cas.can_be_read server (CArray.getU ds (UInt32.toUSize i)))
    false (fun s => ?_) fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> simp [searching, hi]
  · cases s.1 <;> rfl
  · simp

theorem are_complete_iff {S : Type} [CArray S Digest] (server : Server) (ds : S) (n : uint32_t) :
    Tree.are_complete server ds n = true ↔
      ∀ i : uint32_t, i < n → Tree.is_complete server (CArray.getU ds (UInt32.toUSize i)) = true := by
  unfold Tree.are_complete
  refine (Bool.eq_iff_iff.mp (search_loop server n (fun server i => !Tree.is_complete server (CArray.getU ds (UInt32.toUSize i)))
    false (fun s => ?_) fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> simp [searching, hi]
  · cases s.1 <;> rfl
  · simp

/-- What is complete depends on what can be read alone. -/
theorem is_complete_congr {Other : Type} [cas_server Other] {server : Server} {other : Other}
    (h : ∀ d, Cas.read_whole server d default = Cas.read_whole other d default) (r : ActionResult) :
    ActionResult.is_complete server r = ActionResult.is_complete other r := by
  have h1 (d : Digest) : Cas.can_be_read server d = Cas.can_be_read other d := by simp only [Cas.can_be_read, h]
  have h2 {S : Type} [CArray S Digest] (ds : S) (n : uint32_t) :
      Cas.can_all_be_read server ds n = Cas.can_all_be_read other ds n := by
    rw [Bool.eq_iff_iff, can_all_be_read_iff, can_all_be_read_iff]; simp only [h1]
  have h3 (d : Digest) : Tree.is_complete server d = Tree.is_complete other d := by simp only [Tree.is_complete, h, h2]
  have h4 : Tree.are_complete server r.output_directories r.n_output_directories =
      Tree.are_complete other r.output_directories r.n_output_directories := by
    rw [Bool.eq_iff_iff, are_complete_iff, are_complete_iff]; simp only [h3]
  simp only [ActionResult.is_complete, h1, h2, h4]

end

/-- `Cas.can_all_be_read` finds that every blob is there. -/
theorem cas_has_all_iff {S : Type} [CArray S Digest] (cas : blob_map) (ds : S) (n : uint32_t) :
    Cas.can_all_be_read cas ds n = true ↔
      ∀ i : uint32_t, i < n → Cas.has cas (CArray.getU ds (UInt32.toUSize i)) = true := by
  simp only [can_all_be_read_iff, can_be_read_has]

/-- `Tree.is_complete`, by what `Read` answers. -/
theorem cas_has_tree_eq (cas : blob_map) (d : Digest) (x : Blob) :
    Tree.is_complete cas d = (Cas.has cas d && ((tree_of (Cas.read_whole cas d x).2).valid &&
      Cas.can_all_be_read cas (tree_of (Cas.read_whole cas d x).2).files
        (tree_of (Cas.read_whole cas d x).2).n_files)) := by
  have hx : (Cas.read_whole cas d x).2 = (Cas.read_whole cas d default).2 ∨ Cas.has cas d = false := by
    rw [read_whole_eq, read_whole_eq, cas_has_eq]
    cases stored cas d <;> simp
  rcases hx with hx | hx
  · rw [hx, ← read_whole_ok cas d default]
    simp only [Tree.is_complete]
    generalize Cas.read_whole cas d default = r
    by_cases h : r.1 = RPC_OK <;> by_cases h2 : (tree_of r.2).valid = true <;> simp [h, h2]
  · simp [Tree.is_complete, hx, read_whole_ok_iff]

/-- `ActionResult.is_complete` checks stdout, stderr, the files and the trees. -/
theorem cas_has_result_eq (cas : blob_map) (r : ActionResult) :
    ActionResult.is_complete cas r = ((!r.has_stdout_digest || Cas.has cas r.stdout_digest) &&
      (!r.has_stderr_digest || Cas.has cas r.stderr_digest) &&
      Cas.can_all_be_read cas r.output_files r.n_output_files &&
      Tree.are_complete cas r.output_directories r.n_output_directories) := by
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    cases h3 : Cas.has cas r.stdout_digest <;> cases h4 : Cas.has cas r.stderr_digest <;>
    cases h5 : Cas.can_all_be_read cas r.output_files r.n_output_files <;>
    simp [ActionResult.is_complete, can_be_read_has, h1, h2, h3, h4, h5]

/-! Comparing results. -/

theorem same_digests_self {S : Type} [CArray S Digest] (ds : S) (n : uint32_t) : Digest.are_same ds n ds n = true := by
  generalize h : Digest.are_same ds n ds n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none⌝
    | .inr s => ⌜s.1 = none⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  all_goals try simp_all [is_same_digest_eq]
  case vc3 =>
    rename_i s _ hi _
    obtain ⟨hsum, -⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    simp +zetaDelta at hsum hi' ⊢
    omega

theorem same_result_self (r : ActionResult) : ActionResult.is_same r r = true := by
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    simp [ActionResult.is_same, is_same_digest_eq, is_same_blob_self, same_digests_self, h1, h2]

theorem GetActionResult_eq (ac : action_map) (cas : blob_map) (q : GetActionResultRequest)
    (x : ActionResult) : ActionCache.GetActionResult ac cas q x =
      match ac.find q.action_digest with
      | none => (RPC_NOT_FOUND, x)
      | some r => if ActionResult.is_complete cas r then (RPC_OK, r) else (RPC_NOT_FOUND, x) := by
  cases h : ac.find q.action_digest with
  | none => simp [ActionCache.GetActionResult, action_map_has, h]
  | some r =>
    by_cases h2 : ActionResult.is_complete cas r = true <;>
      simp [ActionCache.GetActionResult, action_map_has, action_map_get, h, h2]

theorem UpdateActionResult_eq (ac : action_map) (q : UpdateActionResultRequest) (x : ActionResult) :
    ActionCache.UpdateActionResult ac q x =
      (RPC_OK, action_map_put ac q.action_digest q.action_result, q.action_result) := by
  simp [ActionCache.UpdateActionResult, action_map_get, action_map_put]
