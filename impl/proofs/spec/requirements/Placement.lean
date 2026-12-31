module

public import CStyle
public import spec.requirements.Placement
public import impl.proofs.Placement.Model
import all impl.Placement
import all impl.proofs.Placement

/-! Proves the properties of `spec.requirements.Placement`. The build checks these proofs: review the properties. What the
loops compute is proved in `impl.proofs.Placement.Model`, for the search. -/

open CStyle.Ext.Api

public section

#property prop_requests_are_neither_too_small_nor_slow by decide

theorem part_asks_none (part : request_part) (kind : UInt32) (h : part.n_demands = 0) : part_asks part kind = 0 := by
  refine UInt64.toNat_inj.mp ?_
  rw [Placement.part_asks_eq, h]; rfl

theorem part_asks_last (part : request_part) (kind : UInt32) (h : part.n_demands ≠ 0) :
    part_asks part kind = part_asks { part with n_demands := part.n_demands - 1 } kind +
      if part.demands[(part.n_demands - 1).toNat]!.kind = kind
        then part.demands[(part.n_demands - 1).toNat]!.count.toUInt64 else 0 := by
  have h0 : part.n_demands.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  have h1 : (part.n_demands - 1).toNat = part.n_demands.toNat - 1 :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))
  have hb (n : Nat) : ((List.range n).map fun i =>
      if part.demands[i]!.kind = kind then part.demands[i]!.count.toNat else 0).sum ≤ n * 4294967295 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := UInt32.toNat_lt part.demands[n]!.count
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [Nat.succ_mul]
      refine Nat.add_le_add ih ?_
      split
      · exact Nat.le_of_lt_succ this
      · exact Nat.zero_le _
  have hn := UInt32.toNat_lt part.n_demands
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_add, Placement.part_asks_eq, Placement.part_asks_eq]
  obtain ⟨n, hm⟩ : ∃ n, part.n_demands.toNat = n + 1 := ⟨part.n_demands.toNat - 1, by omega⟩
  have h2 := hb n
  have h3 := UInt32.toNat_lt part.demands[n]!.count
  simp only [h1, hm, Nat.add_sub_cancel, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  split
  · rw [UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  · rw [UInt64.toNat_zero, Nat.mod_eq_of_lt (by omega)]

#property prop_part_asks_adds_up_the_demands by
  intro part kind
  by_cases h : part.n_demands = 0
  · simp [prop_part_asks_adds_up_the_demands, h, part_asks_none part kind h]
  · have h1 : part.modify_n_demands (fun x => x - 1) = { part with n_demands := part.n_demands - 1 } := rfl
    have h2 (x : uint32_t) : (CStyle.CCast.cast x : uint64_t) = x.toUInt64 := rfl
    have h3 : UInt32.toUInt64 0 = 0 := rfl
    by_cases hk : part.demands[(part.n_demands - 1).toNat]!.kind = kind <;>
      simp [prop_part_asks_adds_up_the_demands, h, part_asks_last part kind h, hk, h1, h2, h3]

#pins part_asks from prop_part_asks_adds_up_the_demands by
  intro g h part kind
  have h1 (part : request_part) : part.modify_n_demands (fun x => x - 1) = { part with n_demands := part.n_demands - 1 } := rfl
  have h2 (x : uint32_t) : (CStyle.CCast.cast x : uint64_t) = x.toUInt64 := rfl
  have h3 : UInt32.toUInt64 0 = 0 := rfl
  generalize hn : part.n_demands.toNat = n
  induction n generalizing part with
  | zero =>
    have h0 : part.n_demands = 0 := UInt32.toNat_inj.mp hn
    have := h part kind
    simp [prop_part_asks_adds_up_the_demands, h0] at this
    rw [part_asks_none part kind h0, this]
  | succ n ih =>
    have h0 : part.n_demands ≠ 0 := fun e => by rw [e] at hn; cases hn
    have := h part kind
    have hs := ih { part with n_demands := part.n_demands - 1 } (by
      show (part.n_demands - 1).toNat = n
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hn]; simp))]; simp [hn])
    rw [part_asks_last part kind h0, ← hs]
    by_cases hk : part.demands[(part.n_demands - 1).toNat]!.kind = kind <;>
      simpa [prop_part_asks_adds_up_the_demands, h0, hk, h1, h2, h3] using this

#property prop_in_group_goes_from_parent_to_parent by
  intro shape device group
  simp only [prop_in_group_goes_from_parent_to_parent]
  by_cases hs : shape_valid shape = true
  case neg => simp [hs]
  by_cases hd : shape.n_devices ≤ device
  · simp [hs, hd]
  by_cases hg : shape.n_groups ≤ group
  · simp [hs, hg]
  obtain ⟨h0, h1, h2⟩ := Placement.shape_valid_spec hs
  have h3 := h2 device.toNat (by rw [UInt32.le_iff_toNat_le] at hd; omega)
  let p := Placement.Problem.new shape #[] default
  have e1 := Placement.in_group_iff p shape (fun g h4 h5 => ⟨rfl, h1 g h4 h5⟩) device group h3
  by_cases h4 : shape.homes[device.toNat]! = group
  · have : in_group shape device group = true := e1.mpr (by rw [h4]; exact Placement.climb_of_le (Nat.le_refl _))
    simp [hs, hd, hg, h4, this]
  have h4' : shape.homes[device.toNat]!.toNat ≠ group.toNat := fun e => h4 (UInt32.toNat_inj.mp e)
  by_cases h5 : shape.homes[device.toNat]! = 0
  · have : in_group shape device group = false := Bool.eq_false_iff.mpr fun h => by
      have := e1.mp h
      rw [Placement.climb_of_le (by rw [h5]; exact Nat.zero_le _)] at this
      exact h4' this
    have h6 : ¬(0 : uint32_t) = group := fun e => h4 (h5.trans e)
    simp [hs, hd, hg, h5, h6, this]
  have h6 : 0 < shape.homes[device.toNat]!.toNat := Nat.pos_of_ne_zero fun e => h5 (UInt32.toNat_inj.mp e)
  have h7 := h1 _ h6 h3
  have hsize : device.toNat < shape.homes.size := Decidable.byContradiction fun hn => by
    exact h5 (by rw [getElem!_neg shape.homes device.toNat hn]; rfl)
  let moved := shape.modify_homes fun x => x.modify device.toNat fun _ => shape.parents[shape.homes[device.toNat]!.toNat]!
  have h8 : moved.homes[device.toNat]! = shape.parents[shape.homes[device.toNat]!.toNat]! := by
    show (shape.homes.modify device.toNat fun _ => shape.parents[shape.homes[device.toNat]!.toNat]!)[device.toNat]! = _
    have hb : device.toNat < (shape.homes.modify device.toNat fun _ =>
      shape.parents[shape.homes[device.toNat]!.toNat]!).size := by simpa using hsize
    rw [getElem!_pos _ device.toNat hb, Array.getElem_modify, if_pos rfl]
  have e2 := Placement.in_group_iff p moved (fun g h4 h5 => ⟨rfl, h1 g h4 h5⟩) device group
    (by rw [h8]; exact Nat.lt_trans h7 h3)
  have e3 : in_group shape device group = in_group moved device group := by
    refine Bool.eq_iff_iff.mpr (e1.trans (Iff.trans ?_ e2.symm))
    rw [h8]
    by_cases h9 : shape.homes[device.toNat]!.toNat ≤ group.toNat
    · rw [Placement.climb_of_le h9, Placement.climb_of_le (by omega)]
      exact ⟨fun e => absurd e h4', fun e => by omega⟩
    · rw [Placement.climb_of_lt (by omega)]
      show p.climb _ (min shape.parents[shape.homes[device.toNat]!.toNat]!.toNat _) = _ ↔ _
      rw [Nat.min_eq_left (by omega)]
  have e4 : ∀ b : Bool, CStyle.CCond.isTrue b = b := fun _ => rfl
  simp only [e4, hs]
  rw [dif_neg (by simp [hd, hg]), dif_neg (by simpa using h4), dif_neg (by simpa using h5)]
  exact beq_iff_eq.mpr e3
