module

public import CStyle
public import model.cluster.Cas.Properties
public import model.service.Cas.Proofs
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

theorem shard_of_lt (d : digest) : (shard_of d).toNat < 4 := by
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
theorem shards_hold_replace {shards : Array blob_map} {one one' m : blob_map} {d : digest}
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

theorem cluster_update_hold {shards : Array blob_map} {one : blob_map} (d : digest) (b : blob)
    (h : shards_hold shards one) :
    (cluster_update shards d b).1 = (cas_update one d b).1 ∧
      shards_hold (cluster_update shards d b).2 (cas_update one d b).2 := by
  simp only [cluster_update, cas_update_eq]
  by_cases hd : d = digest_of b
  · simp [← hd]
    exact shards_hold_replace h (by simp [blob_map_put]) (fun x hx => by simp [blob_map_put, hx])
      fun x hx => by simp [blob_map_put, hx]
  · simp [hd]
    exact shards_hold_replace h (h.2 d) (fun _ _ => rfl) fun _ _ => rfl

theorem cluster_evict_hold {shards : Array blob_map} {one : blob_map} (d : digest)
    (h : shards_hold shards one) :
    shards_hold (cluster_evict shards d).2 (cas_evict one d).2 := by
  simp [cluster_evict, cas_evict]
  exact shards_hold_replace h (by simp [blob_map_remove])
    (fun x hx => by simp [blob_map_remove, hx]) fun x hx => by simp [blob_map_remove, hx]

theorem cluster_read_eq {shards : Array blob_map} {one : blob_map} (d : digest) (out : blob)
    (h : shards_hold shards one) :
    (cluster_read shards d out).1 = (cas_read one d out).1 ∧
      (cluster_read shards d out).2 = (cas_read one d out).2 := by
  have := h.2 d
  simp [cluster_read, cas_read_eq, this]

theorem cluster_is_missing_eq {shards : Array blob_map} {one : blob_map} (d : digest)
    (h : shards_hold shards one) : cluster_is_missing shards d = cas_is_missing one d := by
  have := h.2 d
  simp [cluster_is_missing, cas_is_missing_eq, this]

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
  case vc1 | vc2 =>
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
      first
      | exact (cluster_update_hold _ _ hinv.2.1).2
      | exact cluster_evict_hold _ hinv.2.1
  case vc5 =>
    rename_i s _ _ _ _ i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    rw [← UInt32.le_antisymm hinv.2.2.2 hge]
    exact hinv.2.1
  case vc6 => exact ⟨h0, trivial, by simp [UInt32.le_iff_toNat_le]⟩

#property prop_cluster_looks_like_one_store by
  intro S _ events n d b
  have h := cluster_run_hold _ _ events n cluster_new_hold
  simp only [prop_cluster_looks_like_one_store]
  generalize (cluster_run (CStyle.arrayInit (CStyle.CIndex.toNat NUM_SHARDS)
    (#[] : Array blob_map)) events n).2 = shards at h
  generalize (cas_run cas_new events n).2 = one at h
  simp [cluster_is_missing_eq d h, cluster_read_eq d _ h, cluster_update_hold d b h,
    blob_equal_self]
