module

public import impl.Placement
public import spec.requirements.Placement
public import impl.proofs.Placement
import all impl.Placement
import all impl.proofs.Placement
import Std.Tactic.Do

/-! Proof that `Placement.place` finds devices that do by `spec.requirements.Placement`, and finds them whenever there are any: what the
loops there compute, and that this is what `impl.proofs.Placement` is about. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

namespace Placement

/-! ## The loops -/

theorem forall_next {P : Nat → Prop} {n : Nat} (h : ∀ i < n, P i) (hn : P n) : ∀ i < n + 1, P i := fun i hi => by
  by_cases e : i = n
  · exact e ▸ hn
  · exact h i (by omega)

theorem next_mod {d n : Nat} (h : d < n) (hn : n < 4294967296) : (d + 1) % 4294967296 = d + 1 := Nat.mod_eq_of_lt (by omega)

theorem part_gets_eq (shape : worker_shape) (given : Array UInt32) (part kind : UInt32) :
    (Placement.part_gets shape given part kind).toNat = (List.range shape.n_devices.toNat).countP fun d =>
      given[d]! == part + 1 && shape.kinds[d]! == kind := by
  generalize h : Placement.part_gets shape given part kind = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_devices
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_devices.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.2.toNat ≤ shape.n_devices.toNat ∧ s.1.toNat = (List.range s.2.toNat).countP fun d =>
        given[d]! == part + 1 && shape.kinds[d]! == kind⌝
    | .inr s => ⌜s.1.toNat = (List.range shape.n_devices.toNat).countP fun d =>
        given[d]! == part + 1 && shape.kinds[d]! == kind⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc hinv
    obtain ⟨hm, h1, h2⟩ := hinv
    have h3 := h2 ▸ List.countP_le_length
    rw [next_mod (by omega) hn]
    rw [List.length_range] at h3
    refine ⟨by omega, by omega, ?_⟩
    rw [List.range_succ, List.countP_append, ← h2, List.countP_singleton, if_pos (by simpa using hc)]
    omega
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h1, h2⟩ := hinv
    rw [next_mod (by omega) hn]
    refine ⟨by omega, by omega, ?_⟩
    rw [List.range_succ, List.countP_append, ← h2, List.countP_singleton, if_neg (by simpa using hc)]
    rfl
  case vc4 => omega
  case vc5 =>
    rename_i hinv
    obtain ⟨hm, h1, h2⟩ := hinv
    rw [h2]; congr 2; omega
  case vc7 => assumption

theorem takes_only_free_ones_iff (shape : worker_shape) (free : Array Bool) (request : device_request) (given : Array UInt32) :
    Placement.takes_only_free_ones shape free request given = true ↔ ∀ d < shape.n_devices.toNat, given[d]! ≠ 0 →
      free[d]! = true ∧ given[d]!.toNat ≤ request.n_parts.toNat ∧
        part_asks request.parts[(given[d]! - 1).toNat]! shape.kinds[d]! ≠ 0 := by
  generalize h : Placement.takes_only_free_ones shape free request given = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_devices
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_devices.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.toNat ≤ shape.n_devices.toNat ∧ ∀ d < s.2.toNat, given[d]! ≠ 0 →
      free[d]! = true ∧ given[d]!.toNat ≤ request.n_parts.toNat ∧
        part_asks request.parts[(given[d]! - 1).toNat]! shape.kinds[d]! ≠ 0⌝
    | .inr s => ⌜(s.1 = none ∧ ∀ d < shape.n_devices.toNat, given[d]! ≠ 0 →
      free[d]! = true ∧ given[d]!.toNat ≤ request.n_parts.toNat ∧
        part_asks request.parts[(given[d]! - 1).toNat]! shape.kinds[d]! ≠ 0) ∨ (s.1 = some false ∧
      ∃ d < shape.n_devices.toNat, given[d]! ≠ 0 ∧ (free[d]! = false ∨ request.n_parts.toNat < given[d]!.toNat ∨
        part_asks request.parts[(given[d]! - 1).toNat]! shape.kinds[d]! = 0))⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc hinv
    exact ⟨_, by omega, by simpa [or_assoc] using hc⟩
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h0, h1, h2⟩ := hinv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, by omega, forall_next h2 (by simpa [and_assoc] using hc)⟩
  case vc4 => omega
  case vc5 =>
    rename_i hinv
    obtain ⟨hm, h0, h1, h2⟩ := hinv
    exact fun d hd => h2 d (by omega)
  case vc7 | vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> first | exact h2 | cases hx
    all_goals
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      obtain ⟨d, hd, h3⟩ := h2
      have := h d hd
      grind

theorem part_asks_eq (part : request_part) (kind : UInt32) :
    (part_asks part kind).toNat = ((List.range part.n_demands.toNat).map fun i =>
      if part.demands[i]!.kind = kind then part.demands[i]!.count.toNat else 0).sum := by
  generalize h : part_asks part kind = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt part.n_demands
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (part.n_demands.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.2.toNat ≤ part.n_demands.toNat ∧ s.1.toNat ≤ s.2.toNat * 4294967295 ∧
      s.1.toNat = ((List.range s.2.toNat).map fun i =>
        if part.demands[i]!.kind = kind then part.demands[i]!.count.toNat else 0).sum⌝
    | .inr s => ⌜s.1.toNat = ((List.range part.n_demands.toNat).map fun i =>
        if part.demands[i]!.kind = kind then part.demands[i]!.count.toNat else 0).sum⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i s _ _ _ _ _ _ _ hc hinv
    obtain ⟨hm, h1, h2, h3⟩ := hinv
    have h4 := UInt32.toNat_lt part.demands[s.2.toNat]!.count
    have h5 : UInt64.toNat (CStyle.CCast.cast part.demands[s.2.toNat]!.count) = part.demands[s.2.toNat]!.count.toNat :=
      UInt32.toNat_toUInt64 _
    rw [next_mod (by omega) hn, h5, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [List.range_succ, List.map_append, List.sum_append, ← h3]
    simp [hc]
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h1, h2, h3⟩ := hinv
    rw [next_mod (by omega) hn]
    refine ⟨by omega, by omega, Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    rw [List.range_succ, List.map_append, List.sum_append, ← h3]
    simp [hc]
  case vc4 => omega
  case vc5 =>
    rename_i hinv
    obtain ⟨hm, h1, h2, h3⟩ := hinv
    rw [h3]; congr 3; omega
  case vc7 => assumption

theorem in_group_iff (p : Problem) (shape : worker_shape) (hpar : ∀ g, 0 < g → g < shape.n_groups.toNat →
    p.parent g = shape.parents[g]!.toNat ∧ p.parent g < g) (device group : UInt32)
    (hd : shape.homes[device.toNat]!.toNat < shape.n_groups.toNat) :
    in_group shape device group = true ↔ p.climb group.toNat shape.homes[device.toNat]!.toNat = group.toNat := by
  generalize h : in_group shape device group = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_groups
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_groups.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1.toNat + s.2.toNat ≤ shape.homes[device.toNat]!.toNat ∧
      p.climb group.toNat s.1.toNat = p.climb group.toNat shape.homes[device.toNat]!.toNat⌝
    | .inr s => ⌜s.1.toNat = p.climb group.toNat shape.homes[device.toNat]!.toNat⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i s _ _ _ _ _ hinv
    obtain ⟨hm, h1, h2⟩ := hinv
    obtain ⟨h3, h4⟩ := hpar s.1.toNat (by omega) (by omega)
    rw [next_mod (by omega) hn]
    refine ⟨by omega, by omega, ?_⟩
    rw [← h2, climb_of_lt (v := group.toNat) (g := s.1.toNat) (by omega), h3, Nat.min_eq_left (by omega)]
  case vc2 => omega
  case vc3 =>
    rename_i hinv
    obtain ⟨hm, h1, h2⟩ := hinv
    rw [← h2, climb_of_le (by omega)]
  case vc5 =>
    rename_i hinv
    rw [← hinv, UInt32.toNat_inj]

theorem is_in_group_iff (shape : worker_shape) (request : device_request) (given : Array UInt32) (part group : UInt32) :
    Placement.is_in_group shape request given part group = true ↔ ∀ d < shape.n_devices.toNat,
      (if part = request.n_parts then given[d]! ≠ 0 else given[d]! = part + 1) → in_group shape d.toUInt32 group = true := by
  generalize h : Placement.is_in_group shape request given part group = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_devices
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_devices.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.toNat ≤ shape.n_devices.toNat ∧ ∀ d < s.2.toNat,
      (if part = request.n_parts then given[d]! ≠ 0 else given[d]! = part + 1) → in_group shape d.toUInt32 group = true⌝
    | .inr s => ⌜(s.1 = none ∧ ∀ d < shape.n_devices.toNat,
      (if part = request.n_parts then given[d]! ≠ 0 else given[d]! = part + 1) → in_group shape d.toUInt32 group = true) ∨
      (s.1 = some false ∧ ∃ d < shape.n_devices.toNat,
      (if part = request.n_parts then given[d]! ≠ 0 else given[d]! = part + 1) ∧ in_group shape d.toUInt32 group = false)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc hinv
    exact ⟨_, by omega, hc.1, by simpa using hc.2⟩
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h0, h1, h2⟩ := hinv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, by omega, forall_next h2 (by simpa using hc)⟩
  case vc3 => omega
  case vc4 =>
    rename_i hinv
    obtain ⟨hm, h0, h1, h2⟩ := hinv
    exact fun d hd => h2 d (by omega)
  case vc6 | vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> first | exact h2 | cases hx
    all_goals
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      obtain ⟨d, hd, h3⟩ := h2
      have := h d hd
      grind

theorem is_together_iff (shape : worker_shape) (request : device_request) (given : Array UInt32) (part type : UInt32) :
    Placement.is_together shape request given part type = true ↔ ∃ g < shape.n_groups.toNat, shape.types[g]! = type ∧
      Placement.is_in_group shape request given part g.toUInt32 = true := by
  generalize h : Placement.is_together shape request given part type = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_groups
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_groups.toNat - s.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = given ∧ s.2.2.toNat ≤ shape.n_groups.toNat ∧ ∀ g < s.2.2.toNat, shape.types[g]! = type →
      Placement.is_in_group shape request given part g.toUInt32 = false⌝
    | .inr s => ⌜(s.1 = none ∧ ∀ g < shape.n_groups.toNat, shape.types[g]! = type →
      Placement.is_in_group shape request given part g.toUInt32 = false) ∨ (s.1 = some true ∧
      ∃ g < shape.n_groups.toNat, shape.types[g]! = type ∧ Placement.is_in_group shape request given part g.toUInt32 = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hv _ _ hc hinv
    obtain ⟨hm, h0, ha, h1, h2⟩ := hinv
    rw [ha] at hv
    exact ⟨_, by omega, hc, by simpa using hv⟩
  case vc2 =>
    rename_i hc hv hinv
    obtain ⟨hm, h0, ha, h1, h2⟩ := hinv
    rw [ha] at hv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, ha, by omega, forall_next h2 fun _ => by simpa using hv⟩
  case vc3 =>
    rename_i hn hc _
    exact absurd hc hn
  case vc4 =>
    rename_i hc hinv
    obtain ⟨hm, h0, ha, h1, h2⟩ := hinv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, ha, by omega, forall_next h2 fun h => absurd h hc⟩
  case vc5 => omega
  case vc6 =>
    rename_i hinv
    obtain ⟨hm, h0, ha, h1, h2⟩ := hinv
    exact fun d hd => h2 d (by omega)
  case vc8 | vc9 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> first | exact h2 | cases hx
    all_goals simpa using h2

theorem shape_valid_spec {shape : worker_shape} (h : shape_valid shape = true) :
    0 < shape.n_groups.toNat ∧ (∀ g, 0 < g → g < shape.n_groups.toNat → shape.parents[g]!.toNat < g) ∧
      ∀ d < shape.n_devices.toNat, shape.homes[d]!.toNat < shape.n_groups.toNat := by
  have hn := UInt32.toNat_lt shape.n_groups
  have hd := UInt32.toNat_lt shape.n_devices
  revert h
  generalize h : shape_valid shape = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_groups.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ 0 < s.2.toNat ∧ ∀ g < s.2.toNat, 0 < g → shape.parents[g]!.toNat < g⌝
    | .inr s => ⌜s.1 = some false ∨ (s.1 = none ∧ ∀ g < shape.n_groups.toNat, 0 < g → shape.parents[g]!.toNat < g)⌝
  case inv3 => exact fun s => ULift.up (shape.n_devices.toNat - s.2.toNat)
  case inv4 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ d < s.2.toNat, shape.homes[d]!.toNat < shape.n_groups.toNat⌝
    | .inr s => ⌜s.1 = some false ∨ (s.1 = none ∧ ∀ d < shape.n_devices.toNat, shape.homes[d]!.toNat < shape.n_groups.toNat)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *

  case vc3 =>
    rename_i hc hinv
    obtain ⟨hm, h0, h1, h2⟩ := hinv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, by omega, forall_next h2 fun _ => hc.2⟩
  case vc4 => omega
  case vc5 => omega
  case vc6 =>
    rename_i hinv
    obtain ⟨hm, h0, h1, h2⟩ := hinv
    exact fun d hd => h2 d (by omega)
  case vc8 =>
    rename_i hx hinv _
    rcases hinv with h1 | ⟨h1, -⟩ <;> rw [h1] at hx <;> cases hx
    exact fun h => (by cases h)
  case vc10 =>
    rename_i hc hinv
    obtain ⟨hm, h0, h2⟩ := hinv
    rw [next_mod (by omega) hd]
    exact ⟨by omega, forall_next h2 hc⟩
  case vc12 => omega
  case vc13 =>
    rename_i hinv
    obtain ⟨hm, h0, h2⟩ := hinv
    exact fun d hd => h2 d (by omega)
  case vc15 =>
    rename_i hx hinv _
    rcases hinv with h1 | ⟨h1, -⟩ <;> rw [h1] at hx <;> cases hx
    exact fun h => (by cases h)
  case vc16 =>
    rename_i _ h1 h2 _ h3 h4 h5
    have h6 : shape.n_groups.toNat ≠ 0 := fun h => h5.1 (UInt32.toNat_inj.mp h)
    refine ⟨by omega, fun g h7 h8 => ?_, ?_⟩
    · rcases h2 with h | h
      · rw [h1] at h; cases h
      · exact h.2 g h8 h7
    · rcases h4 with h | h
      · rw [h3] at h; cases h
      · exact h.2

/-- A shape is valid if it has the whole worker, every other group has a type and is in one before it, and every device is in a group. -/
theorem shape_valid_of {shape : worker_shape} (h0 : shape.n_groups.toNat ≠ 0) (ht : shape.types[0]! = WHOLE_WORKER)
    (hg : ∀ g, 0 < g → g < shape.n_groups.toNat → shape.types[g]! ≠ WHOLE_WORKER ∧ shape.parents[g]!.toNat < g)
    (hd : ∀ d < shape.n_devices.toNat, shape.homes[d]!.toNat < shape.n_groups.toNat) : shape_valid shape = true := by
  have hn := UInt32.toNat_lt shape.n_groups
  have hm := UInt32.toNat_lt shape.n_devices
  generalize h : shape_valid shape = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_groups.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ 0 < s.2.toNat⌝
    | .inr s => ⌜s.1 = none⌝
  case inv3 => exact fun s => ULift.up (shape.n_devices.toNat - s.2.toNat)
  case inv4 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none⌝
    | .inr s => ⌜s.1 = none⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc
    rcases hc with e | e
    · exact h0 (by rw [e]; rfl)
    · exact e ht
  case vc2 =>
    rename_i h4 h3 h2 h1 hinv
    have := hg _ h2 h4
    rcases h1 with e | e
    · exact this.1 e
    · omega
  case vc3 =>
    rename_i h4 h3 h2 h1 hinv
    rw [next_mod h4 hn]
    omega
  case vc5 => omega
  case vc8 | vc15 =>
    rename_i hx hnone _
    rw [hnone] at hx
    cases hx
  case vc9 =>
    rename_i h4 h3 h2 h1 hinv
    have := hd _ h4
    omega
  case vc10 =>
    rename_i h4 h3 h2 h1 hinv
    rw [next_mod h4 hm]
    omega
  case vc12 => omega

theorem part_valid_spec {part : request_part} (h : part_valid part = true) :
    ∃ i < part.n_demands.toNat, part.demands[i]!.count.toNat ≠ 0 := by
  have hn := UInt32.toNat_lt part.n_demands
  revert h
  generalize h : part_valid part = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (part.n_demands.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none⌝
    | .inr s => ⌜s.1 = some true → ∃ i < part.n_demands.toNat, part.demands[i]!.count.toNat ≠ 0⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc2 =>
    rename_i hc _
    exact ⟨_, ‹_›, by simpa [← UInt32.toNat_inj] using hc⟩
  case vc3 =>
    rename_i hinv
    rw [next_mod (by omega) hn]; omega
  case vc5 => omega
  case vc8 =>
    rename_i hx h1 _
    intro e; exact h1 (by rw [hx, e])

/-- A part that is valid has no more demands than it may. -/
theorem part_valid_few {part : request_part} (h : part_valid part = true) : part.n_demands.toNat ≤ 16 := by
  have hn := UInt32.toNat_lt part.n_demands
  revert h
  generalize h : part_valid part = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (part.n_demands.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜part.n_demands.toNat ≤ 16⌝
    | .inr s => ⌜part.n_demands.toNat ≤ 16⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  all_goals (have h16 : MAX_PART_DEMANDS.toNat = 16 := rfl; omega)

/-- A part is valid if it has no more demands than it may, and one of them is for something. -/
theorem part_valid_of {part : request_part} (hm : part.n_demands.toNat ≤ 16)
    (hi : ∃ i < part.n_demands.toNat, part.demands[i]!.count.toNat ≠ 0) : part_valid part = true := by
  have hn := UInt32.toNat_lt part.n_demands
  generalize h : part_valid part = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (part.n_demands.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ j < s.2.toNat, part.demands[j]!.count.toNat = 0⌝
    | .inr s => ⌜s.1 = some true ∨ (s.1 = none ∧ ∀ j < part.n_demands.toNat, part.demands[j]!.count.toNat = 0)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  have h16 : MAX_PART_DEMANDS.toNat = 16 := rfl
  case vc1 => omega
  case vc3 =>
    rename_i h4 h3 h2 h1 hinv
    rw [next_mod h4 hn]
    exact ⟨by omega, forall_next hinv.2.2 (by rw [h1]; rfl)⟩
  case vc5 => omega
  case vc6 =>
    rename_i h1 hinv
    exact fun j hj => hinv.2.2 j (by omega)
  case vc8 =>
    rename_i hx hinv _
    rcases hinv with e | ⟨e, -⟩ <;> rw [e] at hx <;> cases hx
    rfl
  case vc9 =>
    rename_i hx hinv _
    rcases hinv with e | ⟨-, e⟩
    · rw [e] at hx; cases hx
    · obtain ⟨i, h1, h2⟩ := hi
      exact h2 (e i h1)

/-- A request is valid if it has no more parts than it may, and each is valid. -/
theorem request_valid_of {request : device_request} (hm : request.n_parts.toNat ≤ 8)
    (hp : ∀ p < request.n_parts.toNat, part_valid request.parts[p]! = true) : request_valid request = true := by
  have hn := UInt32.toNat_lt request.n_parts
  generalize h : request_valid request = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (request.n_parts.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none⌝
    | .inr s => ⌜s.1 = none⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  have h8 : MAX_REQUEST_PARTS.toNat = 8 := rfl
  case vc1 => omega
  case vc2 =>
    rename_i h4 h3 h2 h1 hinv
    rw [hp _ h4] at h1
    cases h1
  case vc3 =>
    rename_i h4 h3 h2 h1 hinv
    rw [next_mod h4 hn]
    omega
  case vc5 => omega
  case vc8 =>
    rename_i hx hnone _
    rw [hnone] at hx
    cases hx

theorem request_valid_spec {request : device_request} (h : request_valid request = true) :
    request.n_parts.toNat ≤ 8 ∧ ∀ i < request.n_parts.toNat, part_valid request.parts[i]! = true := by
  have hn := UInt32.toNat_lt request.n_parts
  revert h
  generalize h : request_valid request = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (request.n_parts.toNat - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ i < s.2.toNat, part_valid request.parts[i]! = true⌝
    | .inr s => ⌜(s.1 = some false ∧ ¬ ∀ i < request.n_parts.toNat, part_valid request.parts[i]! = true)
        ∨ (s.1 = none ∧ ∀ i < request.n_parts.toNat, part_valid request.parts[i]! = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h0, h2⟩ := hinv
    exact ⟨_, by omega, by simpa using hc⟩
  case vc3 =>
    rename_i hc hinv
    obtain ⟨hm, h0, h2⟩ := hinv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, forall_next h2 (by simpa using hc)⟩
  case vc5 => omega
  case vc6 =>
    rename_i hinv
    obtain ⟨hm, h0, h2⟩ := hinv
    exact fun d hd => h2 d (by omega)
  case vc8 =>
    rename_i hx h3 hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx <;> cases hx
    exact fun h => (by cases h)
  case vc9 =>
    rename_i hx h3 hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hx; cases hx
    · exact ⟨h3, h2⟩

theorem part_gets_iff (shape : worker_shape) (part : request_part) (given : Array UInt32) (p : UInt32) :
    Placement.part_gets_what_it_asks_for shape part given p = true ↔ ∀ i < part.n_demands.toNat,
      Placement.part_gets shape given p part.demands[i]!.kind = part_asks part part.demands[i]!.kind := by
  have hn := UInt32.toNat_lt part.n_demands
  generalize h : Placement.part_gets_what_it_asks_for shape part given p = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (part.n_demands.toNat - s.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = given ∧ ∀ i < s.2.2.toNat,
        Placement.part_gets shape given p part.demands[i]!.kind = part_asks part part.demands[i]!.kind⌝
    | .inr s => ⌜(s.1 = some false ∧ ¬ ∀ i < part.n_demands.toNat,
        Placement.part_gets shape given p part.demands[i]!.kind = part_asks part part.demands[i]!.kind)
        ∨ (s.1 = none ∧ s.2.1 = given ∧ ∀ i < part.n_demands.toNat,
        Placement.part_gets shape given p part.demands[i]!.kind = part_asks part part.demands[i]!.kind)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc hinv
    obtain ⟨hm, h0, e0, h2⟩ := hinv
    rw [e0] at hc
    exact ⟨_, by omega, by simpa using hc⟩
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h0, e0, h2⟩ := hinv
    rw [e0] at hc
    rw [next_mod (by omega) hn]
    exact ⟨by omega, e0, forall_next h2 (by simpa using hc)⟩
  case vc4 => omega
  case vc5 =>
    rename_i hinv
    obtain ⟨hm, h0, e0, h2⟩ := hinv
    exact ⟨e0, fun d hd => h2 d (by omega)⟩
  case vc7 | vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> rw [h1] at hx <;> first | exact h2 | cases hx
    all_goals simpa using h2

theorem gives_iff (shape : worker_shape) (request : device_request) (given : Array UInt32) :
    Placement.gives_what_was_asked_for shape request given = true ↔ ∀ i < request.n_parts.toNat,
      Placement.part_gets_what_it_asks_for shape request.parts[i]! given i.toUInt32 = true := by
  have hn := UInt32.toNat_lt request.n_parts
  generalize h : Placement.gives_what_was_asked_for shape request given = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (request.n_parts.toNat - s.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = given ∧ ∀ i < s.2.2.toNat,
        Placement.part_gets_what_it_asks_for shape request.parts[i]! given i.toUInt32 = true⌝
    | .inr s => ⌜(s.1 = some false ∧ ¬ ∀ i < request.n_parts.toNat,
        Placement.part_gets_what_it_asks_for shape request.parts[i]! given i.toUInt32 = true)
        ∨ (s.1 = none ∧ s.2.1 = given ∧ ∀ i < request.n_parts.toNat,
        Placement.part_gets_what_it_asks_for shape request.parts[i]! given i.toUInt32 = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc hinv
    obtain ⟨hm, h0, e0, h2⟩ := hinv
    rw [e0] at hc
    exact ⟨_, by omega, by simpa using hc⟩
  case vc2 =>
    rename_i hc hinv
    obtain ⟨hm, h0, e0, h2⟩ := hinv
    rw [e0] at hc
    rw [next_mod (by omega) hn]
    exact ⟨by omega, e0, forall_next h2 (by simpa using hc)⟩
  case vc3 => omega
  case vc4 =>
    rename_i hinv
    obtain ⟨hm, h0, e0, h2⟩ := hinv
    exact ⟨e0, fun d hd => h2 d (by omega)⟩
  case vc6 | vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> rw [h1] at hx <;> first | exact h2 | cases hx
    all_goals simpa using h2

theorem ok_iff (shape : worker_shape) (free : Array Bool) (request : device_request) (given : Array UInt32) :
    Placement.is_good shape free request given = true ↔ Placement.takes_only_free_ones shape free request given = true ∧
      Placement.gives_what_was_asked_for shape request given = true ∧
      (∀ i < request.n_parts.toNat, Placement.is_together shape request given i.toUInt32 request.parts[i]!.type = true) ∧
      Placement.is_together shape request given request.n_parts request.within = true := by
  have hn := UInt32.toNat_lt request.n_parts
  generalize h : Placement.is_good shape free request given = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (request.n_parts.toNat - s.2.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = request ∧ s.2.2.1 = given ∧ ∀ i < s.2.2.2.toNat,
        Placement.is_together shape request given i.toUInt32 request.parts[i]!.type = true⌝
    | .inr s => ⌜(s.1 = some false ∧ ¬ ∀ i < request.n_parts.toNat,
        Placement.is_together shape request given i.toUInt32 request.parts[i]!.type = true)
        ∨ (s.1 = none ∧ s.2.1 = request ∧ s.2.2.1 = given ∧ ∀ i < request.n_parts.toNat,
        Placement.is_together shape request given i.toUInt32 request.parts[i]!.type = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 => rename_i h; intro h1; simp [h] at h1
  case vc2 => rename_i h; intro _ h1; simp [h] at h1
  case vc3 =>
    rename_i hc hinv
    obtain ⟨hm, h0, e0, e1, h2⟩ := hinv
    have e2 := congrArg (fun r => r.n_parts.toNat) e0
    rw [e0, e1] at hc
    exact ⟨_, Nat.lt_of_lt_of_eq ‹_› e2, by simpa using hc⟩
  case vc4 =>
    rename_i hc hinv
    obtain ⟨hm, h0, e0, e1, h2⟩ := hinv
    have e2 := congrArg (fun r => r.n_parts.toNat) e0
    rw [e0, e1] at hc
    rw [next_mod (by omega) hn]
    exact ⟨by omega, e0, e1, forall_next h2 (by simpa using hc)⟩
  case vc5 =>
    rename_i hinv
    obtain ⟨hm, h0, e0, e1, h2⟩ := hinv
    have e2 := congrArg (fun r => r.n_parts.toNat) e0
    omega
  case vc6 =>
    rename_i hinv
    obtain ⟨hm, h0, e0, e1, h2⟩ := hinv
    have e2 := congrArg (fun r => r.n_parts.toNat) e0
    exact ⟨e0, e1, fun d hd => h2 d (by omega)⟩
  case vc8 =>
    rename_i hx h3 h4 hinv
    rcases hinv with ⟨h1, d, hd, h2⟩ | ⟨h1, -⟩ <;> rw [h1] at hx <;> cases hx
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    rw [h.2.2.1 d hd] at h2; exact h2.symm
  case vc9 =>
    rename_i hx h3 h4 hinv
    rcases hinv with ⟨h1, -⟩ | ⟨h1, e0, e1, h2⟩
    · rw [h1] at hx; cases hx
    · rw [e0, e1]; exact ⟨fun h => ⟨h3, h4, h2, h⟩, fun h => h.2.2.2⟩

/-! ## The two ways to say it -/

theorem breaks_group_iff (shape : worker_shape) (free : Array Bool) (given : Array UInt32) (group : UInt32) :
    Placement.breaks_group shape free given group = true ↔
      (∀ d < shape.n_devices.toNat, in_group shape d.toUInt32 group = true → free[d]! = true) ∧
      ∃ d < shape.n_devices.toNat, in_group shape d.toUInt32 group = true ∧ given[d]! ≠ 0 := by
  generalize h : Placement.breaks_group shape free given group = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_devices
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_devices.toNat - s.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.2.toNat ≤ shape.n_devices.toNat ∧
      (∀ d < s.2.2.toNat, in_group shape d.toUInt32 group = true → free[d]! = true) ∧
      (s.2.1 = true ↔ ∃ d < s.2.2.toNat, in_group shape d.toUInt32 group = true ∧ given[d]! ≠ 0)⌝
    | .inr s => ⌜(s.1 = none ∧ (∀ d < shape.n_devices.toNat, in_group shape d.toUInt32 group = true → free[d]! = true) ∧
      (s.2.1 = true ↔ ∃ d < shape.n_devices.toNat, in_group shape d.toUInt32 group = true ∧ given[d]! ≠ 0)) ∨
      (s.1 = some false ∧ ∃ d < shape.n_devices.toNat, in_group shape d.toUInt32 group = true ∧ free[d]! = false)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hc _
    exact ⟨_, by omega, by simpa using hc⟩
  case vc2 =>
    rename_i hf hc hinv
    obtain ⟨hm, h0, h1, h2, h3⟩ := hinv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, by omega, forall_next h2 (by simpa using hf), _, Nat.lt_succ_self _, by simpa using hc⟩
  case vc3 =>
    rename_i hf hc hinv
    obtain ⟨hm, h0, h1, h2, h3⟩ := hinv
    rw [next_mod (by omega) hn]
    refine ⟨by omega, by omega, forall_next h2 (by simpa using hf), h3.trans ⟨fun ⟨d, hd, h⟩ => ⟨d, by omega, h⟩, ?_⟩⟩
    intro ⟨d, hd, h⟩
    refine ⟨d, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hd) ?_, h⟩
    rintro rfl
    exact h.2 (hc (by simpa using h.1))
  case vc4 => omega
  case vc5 =>
    rename_i hinv
    obtain ⟨hm, h0, h1, h2, h3⟩ := hinv
    rw [Nat.le_antisymm (by assumption) h1]
    exact ⟨h2, h3⟩
  case vc7 | vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2, h3⟩ | ⟨h1, d, hd, h2, h3⟩ <;> rw [h1] at hx <;> cases hx
    all_goals first
      | exact h3.trans ⟨fun h => ⟨h2, h⟩, And.right⟩
      | exact ⟨fun h => (by cases h), fun h => by have := h.1 d hd h2; rw [h3] at this; cases this⟩

theorem breaks_none_iff (shape : worker_shape) (free : Array Bool) (given : Array UInt32) :
    Placement.breaks_no_group shape free given = true ↔ ∀ g < shape.n_groups.toNat,
      Placement.breaks_group shape free given g.toUInt32 = false := by
  generalize h : Placement.breaks_no_group shape free given = r
  apply Id.of_wp_run_eq h
  have hn := UInt32.toNat_lt shape.n_groups
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (shape.n_groups.toNat - s.2.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = free ∧ s.2.2.1 = given ∧ s.2.2.2.toNat ≤ shape.n_groups.toNat ∧ ∀ g < s.2.2.2.toNat,
      Placement.breaks_group shape free given g.toUInt32 = false⌝
    | .inr s => ⌜(s.1 = none ∧ ∀ g < shape.n_groups.toNat, Placement.breaks_group shape free given g.toUInt32 = false) ∨
      (s.1 = some false ∧ ∃ g < shape.n_groups.toNat, Placement.breaks_group shape free given g.toUInt32 = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
  case vc1 =>
    rename_i hv _ _ hinv
    obtain ⟨hm, h0, hf, hg, h1, h2⟩ := hinv
    rw [hf, hg] at hv
    exact ⟨_, by omega, by simpa using hv⟩
  case vc2 =>
    rename_i hv hinv
    obtain ⟨hm, h0, hf, hg, h1, h2⟩ := hinv
    rw [hf, hg] at hv
    rw [next_mod (by omega) hn]
    exact ⟨by omega, hf, hg, by omega, forall_next h2 (by simpa using hv)⟩
  case vc3 => omega
  case vc4 =>
    rename_i hinv
    obtain ⟨hm, h0, hf, hg, h1, h2⟩ := hinv
    exact fun g hg => h2 g (by omega)
  case vc6 | vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, g, hg, h2⟩ <;> rw [h1] at hx <;> cases hx
    all_goals first
      | exact h2
      | exact ⟨fun h => (by cases h), fun h => by have := h g hg; rw [h2] at this; cases this⟩

theorem nodup_eraseDups (l : List UInt32) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      rw [← h, List.length_cons]; omega

theorem sum_ne_zero {α : Type} (l : List α) (f : α → Nat) : (l.map f).sum ≠ 0 ↔ ∃ x ∈ l, f x ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp, ← ih]; omega

section
variable {shape : worker_shape} {free : Array Bool} {request : device_request}

theorem mem_kinds {k : UInt32} : k ∈ (Problem.new shape free request).kinds ↔ ∃ i < request.n_parts.toNat,
    ∃ j < request.parts[i]!.n_demands.toNat, request.parts[i]!.demands[j]!.kind = k := by
  simp [Problem.new, List.mem_eraseDups]

theorem asks_eq (i : Nat) (k : UInt32) :
    (Problem.new shape free request).asks i k = (part_asks request.parts[i]! k).toNat := by rfl

theorem asks_ne_zero {i : Nat} {k : UInt32} (h : (Problem.new shape free request).asks i k ≠ 0) :
    ∃ j < request.parts[i]!.n_demands.toNat, request.parts[i]!.demands[j]!.kind = k := by
  rw [asks_eq, part_asks_eq, sum_ne_zero] at h
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, List.mem_range.mp hj, Decidable.byContradiction fun hk => h (if_neg hk)⟩

theorem new_valid (hs : shape_valid shape = true) (hr : request_valid request = true) :
    (Problem.new shape free request).Valid := by
  obtain ⟨-, h1, h0⟩ := shape_valid_spec hs
  obtain ⟨h2, h3⟩ := request_valid_spec hr
  refine ⟨h1, h0, Nat.lt_of_le_of_lt h2 (by omega), nodup_eraseDups _, fun i hi => ?_⟩
  obtain ⟨j, h4, h5⟩ := part_valid_spec (h3 i hi)
  refine ⟨request.parts[i]!.demands[j]!.kind, mem_kinds.mpr ⟨i, hi, j, h4, rfl⟩, ?_⟩
  rw [asks_eq, part_asks_eq, sum_ne_zero]
  exact ⟨j, List.mem_range.mpr h4, by rw [if_pos rfl]; exact h5⟩

theorem toNat_toUInt32 {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n := by
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem group_has (hs : shape_valid shape = true) {d g : Nat} (hd : d < shape.n_devices.toNat) (hg : g < shape.n_groups.toNat) :
    in_group shape d.toUInt32 g.toUInt32 = true ↔
      (Problem.new shape free request).climb g ((Problem.new shape free request).home d) = g := by
  obtain ⟨-, h1, h2⟩ := shape_valid_spec hs
  have h3 := UInt32.toNat_lt shape.n_devices
  have h4 := UInt32.toNat_lt shape.n_groups
  rw [in_group_iff (Problem.new shape free request) shape (fun g h5 h6 => ⟨rfl, h1 g h5 h6⟩) _ _
    (by rw [toNat_toUInt32 (by omega)]; exact h2 d hd), toNat_toUInt32 (by omega), toNat_toUInt32 (by omega)]
  rfl

theorem gets_eq (given : Array UInt32) (i : Nat) (k : UInt32) :
    (Placement.part_gets shape given i.toUInt32 k).toNat = (Problem.new shape free request).gets (given[·]!) i k := by
  rw [part_gets_eq]
  refine List.countP_congr fun d _ => ?_
  simp [Problem.new]

theorem together_iff (hs : shape_valid shape = true) (given : Array UInt32) (part type : UInt32) :
    Placement.is_together shape request given part type = true ↔ ∃ g < shape.n_groups.toNat, shape.types[g]! = type ∧
      ∀ d < shape.n_devices.toNat, (if part = request.n_parts then given[d]! ≠ 0 else given[d]! = part + 1) →
        (Problem.new shape free request).climb g ((Problem.new shape free request).home d) = g := by
  rw [is_together_iff]
  refine exists_congr fun g => and_congr_right fun hg => and_congr_right fun _ => ?_
  rw [is_in_group_iff]
  exact forall_congr' fun d => imp_congr_right fun hd => imp_congr_right fun _ => group_has hs hd hg

/-- What `Placement.is_good` asks for is what the search solves. -/
theorem ok_iff_does (hs : shape_valid shape = true) (hr : request_valid request = true) (given : Array UInt32) :
    Placement.is_good shape free request given = true ↔ (Problem.new shape free request).Does (given[·]!) := by
  have hn := (request_valid_spec hr).1
  have hne {i : Nat} (hi : i < request.n_parts.toNat) : i.toUInt32 ≠ request.n_parts := fun h => by
    have := congrArg UInt32.toNat h
    rw [toNat_toUInt32 (by omega)] at this; omega
  have hnext (i : Nat) : (i + 1).toUInt32 = i.toUInt32 + 1 := by simp
  have hnum {i : Nat} (hi : i < request.n_parts.toNat) : ((i + 1).toUInt32 - 1).toNat = i := by
    rw [hnext, UInt32.add_sub_cancel, toNat_toUInt32 (by omega)]
  rw [ok_iff, takes_only_free_ones_iff, gives_iff, together_iff (free := free) hs]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hgiven {d : Nat} (hd : d < shape.n_devices.toNat) (h0 : given[d]! ≠ 0) :
        ∃ i < request.n_parts.toNat, given[d]! = (i + 1).toUInt32 ∧ (given[d]! - 1).toNat = i := by
      have h5 := (h1 d hd h0).2.1
      have h6 : given[d]!.toNat ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp h)
      have h7 : given[d]! = (given[d]!.toNat - 1 + 1).toUInt32 := by
        rw [Nat.sub_add_cancel (by omega)]; simp
      refine ⟨given[d]!.toNat - 1, by omega, h7, ?_⟩
      have := hnum (i := given[d]!.toNat - 1) (by omega)
      rwa [← h7] at this
    refine ⟨fun d hd h0 => ?_, fun i hi k hk => ?_, fun i hi => ?_, ?_⟩
    · obtain ⟨i, hi, h5, h6⟩ := hgiven hd h0
      obtain ⟨h7, -, h8⟩ := h1 d hd h0
      rw [h6] at h8
      exact ⟨h7, i, hi, h5, fun h => h8 (UInt64.toNat_inj.mp h)⟩
    · by_cases ha : (Problem.new shape free request).asks i k = 0
      · rw [ha]
        refine List.countP_eq_zero.mpr fun d hd h => ?_
        have hd := List.mem_range.mp hd
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have h0 : given[d]! ≠ 0 := by
          rw [h.1]; exact number_ne_zero (Nat.lt_of_lt_of_le hi (Nat.le_trans hn (by omega)))
        have h5 := (h1 d hd h0).2.2
        rw [h.1, hnum hi] at h5
        have h6 : shape.kinds[d]! = k := h.2
        rw [h6] at h5; exact h5 (UInt64.toNat_inj.mp ha)
      · obtain ⟨j, hj, rfl⟩ := asks_ne_zero ha
        rw [← gets_eq, (part_gets_iff ..).mp (h2 i hi) j hj]; rfl
    · obtain ⟨g, h5, h6, h7⟩ := (together_iff (free := free) hs ..).mp (h3 i hi)
      refine ⟨g, h5, h6, fun d hd h => h7 d hd ?_⟩
      rw [if_neg (hne hi), ← hnext]; exact h
    · obtain ⟨g, h5, h6, h7⟩ := h4
      exact ⟨g, h5, h6, fun d hd h => h7 d hd (by rw [if_pos rfl]; exact h)⟩
  · intro h
    refine ⟨fun d hd h0 => ?_, fun i hi => (part_gets_iff shape _ given _).mpr fun j hj => ?_, fun i hi => ?_, ?_⟩
    · obtain ⟨h1, i, hi, h2, h3⟩ := h.free d hd h0
      have hi : i < request.n_parts.toNat := hi
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, toNat_toUInt32 (by omega)]; exact hi
      · rw [h2, hnum hi]; exact fun h4 => h3 (congrArg UInt64.toNat h4)
    · refine UInt64.toNat_inj.mp ?_
      rw [gets_eq (free := free) (request := request)]
      exact h.counts i hi _ (mem_kinds.mpr ⟨i, hi, j, hj, rfl⟩)
    · obtain ⟨g, h5, h6, h7⟩ := h.together i hi
      refine (together_iff (free := free) hs given _ _).mpr ⟨g, h5, h6, fun d hd h => h7 d hd ?_⟩
      rw [if_neg (hne hi), ← hnext] at h; exact h
    · obtain ⟨g, h5, h6, h7⟩ := h.all
      exact ⟨g, h5, h6, fun d hd h => h7 d hd (by rw [if_pos rfl] at h; exact h)⟩

theorem place_spec (hs : shape_valid shape = true) (hr : request_valid request = true) :
    (∀ given, place shape free request = some given → Placement.is_good shape free request given = true) ∧
      ((∃ given : Array UInt32, Placement.is_good shape free request given = true) → (place shape free request).isSome) := by
  obtain ⟨h1, h2⟩ := solve_right (new_valid (free := free) hs hr)
  have h3 : place shape free request = (Problem.new shape free request).solve := by simp [place, hs, hr]
  rw [h3]
  exact ⟨fun given h => (ok_iff_does hs hr given).mpr (h1 given h),
    fun ⟨given, h⟩ => h2 ⟨_, (ok_iff_does hs hr given).mp h⟩⟩

theorem loose_iff (hs : shape_valid shape = true) (given : Array UInt32) :
    Placement.breaks_no_group shape free given = true ↔ ∀ d < shape.n_devices.toNat, given[d]! ≠ 0 →
      (Problem.new shape free request).isLoose d = true := by
  obtain ⟨-, -, hh⟩ := shape_valid_spec hs
  have htaken {g : Nat} (hg : g < shape.n_groups.toNat) : (Problem.new shape free request).taken g = 0 ↔
      ∀ d < shape.n_devices.toNat, in_group shape d.toUInt32 g.toUInt32 = true → free[d]! = true := by
    rw [Problem.taken, Problem.within', List.countP_eq_zero]
    refine forall_congr' fun d => ?_
    rw [List.mem_range]
    refine imp_congr_right fun hd => ?_
    rw [group_has (free := free) (request := request) hs hd hg]
    simp only [Problem.new, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, not_and]
    cases free[d]! <;> simp
  rw [breaks_none_iff]
  constructor
  · intro h d hd h0
    refine (isLoose_iff (hh d hd)).mpr fun g hg hc ht => ?_
    refine Bool.eq_false_iff.mp (h g hg) ((breaks_group_iff ..).mpr ⟨(htaken hg).mp ht, d, hd, ?_, h0⟩)
    exact (group_has (free := free) (request := request) hs hd hg).mpr hc
  · intro h g hg
    refine Bool.eq_false_iff.mpr fun hb => ?_
    obtain ⟨h1, d, hd, h2, h3⟩ := (breaks_group_iff ..).mp hb
    exact (isLoose_iff (hh d hd)).mp (h d hd h3) g hg
      ((group_has (free := free) (request := request) hs hd hg).mp h2) ((htaken hg).mpr h1)

theorem leavesWhole_iff (hs : shape_valid shape = true) (given : Array UInt32) :
    leavesWhole shape free request given = true ↔ Placement.breaks_no_group shape free given = true := by
  obtain ⟨-, -, hh⟩ := shape_valid_spec hs
  rw [loose_iff (request := request) hs, leavesWhole]
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun d => imp_congr_right fun hd => ?_
  rw [count_eq rfl _ (hh d hd)]
  by_cases h0 : given[d]! = 0 <;> simp [h0, Problem.isLoose, Problem.taken]

theorem place_breaks_none (hs : shape_valid shape = true) (hr : request_valid request = true) (hp : request.n_parts = 1)
    {given : Array UInt32} (h : place shape free request = some given) {other : Array UInt32}
    (ho : Placement.is_good shape free request other = true) (hn : Placement.breaks_no_group shape free other = true) :
    Placement.breaks_no_group shape free given = true := by
  have h1 : place shape free request = (Problem.new shape free request).solve := by simp [place, hs, hr]
  refine (loose_iff (request := request) hs given).mpr ?_
  exact solve_neat (new_valid hs hr) (congrArg UInt32.toNat hp) (h1 ▸ h) ((ok_iff_does hs hr other).mp ho)
    ((loose_iff hs other).mp hn)

theorem place_gives (shape : worker_shape) (free : Array Bool) (request : device_request) (given : Array UInt32)
    (h : place shape free request = some given) : Placement.is_good shape free request given = true := by
  by_cases hv : (!request_valid request || !shape_valid shape) = true
  · simp [place, hv] at h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hv
    exact (place_spec hv.2 hv.1).1 given h

theorem give_size (p : Problem) (arounds : Array (List Nat)) (sizes : Array Nat) (wants : List Want) :
    ∀ (left : Array Nat) (out : Array UInt32), (p.give arounds sizes wants left out).size = out.size := by
  induction wants with
  | nil => exact fun _ _ => rfl
  | cons w wants ih =>
    intro left out
    simp only [Problem.give]
    split <;> simp [ih]

theorem place_size (h : place shape free request = some given) : given.size = shape.n_devices.toNat := by
  simp only [place, Problem.solve] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rw [← Option.some.inj h, give_size]; simp [Problem.new]

/-- What a part asks for is there, free: devices that do for a request have a free one of each kind that a demand of a part asks
for. -/
theorem good_needs {given : Array UInt32} (h : Placement.is_good shape free request given = true) {p : Nat}
    (hp : p < request.n_parts.toNat) {i : Nat} (hi : i < request.parts[p]!.n_demands.toNat)
    (hc : request.parts[p]!.demands[i]!.count.toNat ≠ 0) :
    ∃ d < shape.n_devices.toNat, free[d]! = true ∧ shape.kinds[d]! = request.parts[p]!.demands[i]!.kind := by
  obtain ⟨h1, h2, -⟩ := (ok_iff ..).mp h
  have h3 := congrArg UInt64.toNat ((part_gets_iff ..).mp ((gives_iff ..).mp h2 p hp) i hi)
  rw [part_gets_eq, part_asks_eq] at h3
  have h4 : (List.range shape.n_devices.toNat).countP (fun d => given[d]! == p.toUInt32 + 1 &&
      shape.kinds[d]! == request.parts[p]!.demands[i]!.kind) ≠ 0 := by
    rw [h3, sum_ne_zero]
    exact ⟨i, List.mem_range.mpr hi, by simpa using hc⟩
  obtain ⟨d, hd, hg⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h4)
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  have h0 : given[d]! ≠ 0 := fun e => by
    have := congrArg UInt32.toNat (e.symm.trans hg.1)
    have hlt := UInt32.toNat_lt request.n_parts
    simp at this
    omega
  exact ⟨d, List.mem_range.mp hd, ((takes_only_free_ones_iff ..).mp h1 d (List.mem_range.mp hd) h0).1, hg.2⟩

theorem place_none (hs : shape_valid shape = true) (hr : request_valid request = true)
    (h : place shape free request = none) (given : Array UInt32) : Placement.is_good shape free request given = false := by
  refine Bool.eq_false_iff.mpr fun hg => ?_
  have := (place_spec hs hr).2 ⟨given, hg⟩
  rw [h] at this; cases this

end

end Placement
