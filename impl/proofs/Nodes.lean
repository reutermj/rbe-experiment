module

public import spec.claims.Nodes.History
public import impl.proofs.Placement.Model
import all impl.Nodes
import all spec.claims.Nodes.History
import all impl.Placement

/-! Proof of what `spec.claims.Machines` says of the machines for actions that run on several. -/

public section

namespace Nodes

open Placement

variable {nodes : List Node} {free : Node → Bool} {g : Gang} {names : List String}

/-- What `find` gives does, as a request for devices of one large worker. -/
theorem find_gives (h : find nodes free g = some names) :
    ∃ gets, Placement.is_good (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
        (requestOf (nodes.map (·.location)) g.count g.within) gets = true ∧ names = named nodes gets := by
  simp only [find] at h
  split at h
  · cases h
  · obtain ⟨gets, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨gets, place_gives _ _ _ _ hp, rfl⟩

theorem shape_devices (locations : List (List String)) (h : locations.length < UInt32.size) :
    (shapeOf locations).n_devices.toNat = locations.length := by
  simp only [shapeOf]
  exact Nat.mod_eq_of_lt h

theorem mem_named {gets : Array UInt32} {name : String} (h : name ∈ named nodes gets) :
    ∃ (i : Nat) (n : Node), nodes[i]? = some n ∧ n.name = name ∧ gets[i]! ≠ 0 := by
  simp only [named, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨n, i⟩, ⟨hm, h0⟩, rfl⟩ := h
  exact ⟨i, n, List.mem_zipIdx_iff_getElem?.mp hm, rfl, by simpa using h0⟩

/-- A machine that is given was free. -/
theorem find_free (hn : nodes.length < UInt32.size) (h : find nodes free g = some names) :
    ∀ name ∈ names, ∃ n ∈ nodes, n.name = name ∧ free n = true := by
  obtain ⟨gets, ok, rfl⟩ := find_gives h
  intro name hm
  obtain ⟨i, n, hi, rfl, h0⟩ := mem_named hm
  have hlt : i < nodes.length := (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨n, List.mem_of_getElem? hi, rfl, ?_⟩
  rw [ok_iff, takes_only_free_ones_iff] at ok
  have := (ok.1 i (by rw [shape_devices _ (by simpa using hn)]; simpa using hlt) h0).1
  obtain rfl : nodes[i] = n := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hi)
  simpa [hlt] using this

/-! ## The machines as a shape, and what is asked of it -/

theorem eraseDups_length_le {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (eraseDups_length_le _) (List.length_filter_le _ _))
termination_by l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_sublist {α : Type} [BEq α] (l : List α) : l.eraseDups.Sublist l := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons]
    exact ((eraseDups_sublist _).trans List.filter_sublist).cons₂ a
termination_by l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- No machine is in more places than `depth` says. -/
theorem le_depth {locations : List (List String)} {l : List String} (h : l ∈ locations) : l.length ≤ depth locations := by
  have key : ∀ (ls : List (List String)) (m : Nat), m ≤ ls.foldl (fun most l => max most l.length) m ∧
      ∀ l ∈ ls, l.length ≤ ls.foldl (fun most l => max most l.length) m := by
    intro ls
    induction ls with
    | nil => intro m; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons a ls ih =>
      intro m
      have := ih (max m a.length)
      simp only [List.foldl_cons]
      refine ⟨by omega, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · omega
      · exact this.2 l hl
  exact (key locations 0).2 l h

theorem mem_placesAt {locations : List (List String)} {i : Nat} {p : List String} :
    p ∈ placesAt locations i ↔ ∃ l ∈ locations, i < l.length ∧ p = l.take (i + 1) := by
  simp only [placesAt, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, h⟩
    split at h
    · next hi => exact ⟨l, hl, hi, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨l, hl, hi, rfl⟩
    exact ⟨l, hl, by rw [if_pos hi]⟩

/-- As many places are in so many others as machines are in more. -/
theorem placesAt_length (locations : List (List String)) (i : Nat) :
    (placesAt locations i).length = locations.countP fun l => i < l.length := by
  induction locations with
  | nil => rfl
  | cons a ls ih =>
    simp only [placesAt, List.filterMap_cons, List.countP_cons] at ih ⊢
    split <;> simp_all

theorem sum_min_succ (locations : List (List String)) (d : Nat) :
    (locations.map fun l => min (d + 1) l.length).sum =
      (locations.map fun l => min d l.length).sum + locations.countP fun l => d < l.length := by
  induction locations with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, decide_eq_true_eq]
    split <;> omega

theorem sum_min_le (locations : List (List String)) (d : Nat) :
    (locations.map fun l => min d l.length).sum ≤ (locations.map (·.length)).sum := by
  induction locations with
  | nil => exact Nat.le_refl _
  | cons a ls ih => simp only [List.map_cons, List.sum_cons]; omega

/-- There are no more places than the machines say they are in, all together. -/
theorem places_length (locations : List (List String)) : (places locations).length ≤ (locations.map (·.length)).sum := by
  have key : ∀ d, ((List.range d).flatMap (placesAt locations)).length = (locations.map fun l => min d l.length).sum := by
    intro d
    induction d with
    | zero => induction locations with
      | nil => rfl
      | cons a ls ih => simpa using ih
    | succ d ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_min_succ]; simp [placesAt_length]
  unfold places
  exact Nat.le_trans (eraseDups_length_le _) (key _ ▸ sum_min_le _ _)

/-- A place is the first so many of the places that some machine is in, one at least. -/
theorem mem_places {locations : List (List String)} {p : List String} :
    p ∈ places locations ↔ ∃ l ∈ locations, ∃ i < l.length, p = l.take (i + 1) := by
  unfold places
  rw [List.mem_eraseDups]
  simp only [List.mem_flatMap, List.mem_range, mem_placesAt]
  constructor
  · rintro ⟨i, -, l, hl, hi, rfl⟩; exact ⟨l, hl, i, hi, rfl⟩
  · rintro ⟨l, hl, i, hi, rfl⟩; exact ⟨i, Nat.lt_of_lt_of_le hi (le_depth hl), l, hl, hi, rfl⟩

/-- The places are in the order of how many places each is in. -/
theorem places_sorted (locations : List (List String)) : (places locations).Pairwise fun a b => a.length ≤ b.length := by
  have len {i : Nat} {p : List String} (h : p ∈ placesAt locations i) : p.length = i + 1 := by
    obtain ⟨l, -, hi, rfl⟩ := mem_placesAt.mp h
    rw [List.length_take]; omega
  unfold places
  refine List.Pairwise.sublist (eraseDups_sublist _) (List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩)
  · exact List.pairwise_of_forall_mem_list fun a ha b hb => by rw [len ha, len hb]; exact Nat.le_refl _
  · exact List.pairwise_lt_range.imp fun hij a ha b hb => by rw [len ha, len hb]; omega

theorem types_length (ps : List (List String)) : (types ps).length ≤ ps.length := by
  unfold types
  refine Nat.le_trans (eraseDups_length_le _) ?_
  rw [List.length_map]
  exact List.length_filterMap_le _ _

/-- The number of a name is one more than where it is, if the names are not too many for a number. -/
theorem numberOf_toNat {α : Type} [BEq α] [LawfulBEq α] (names : List α) (x : α) (h : names.length + 1 < UInt32.size) :
    (numberOf names x).toNat = names.idxOf x + 1 := by
  have hs : UInt32.size = 4294967296 := rfl
  have := List.idxOf_le_length (l := names) (a := x)
  simp only [numberOf, Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The machines are a valid shape, if the places that they say they are in are not too many for a number: the whole worker, then
each place with its type, in a place before it, and each machine in a place. -/
theorem shape_valid_nodes (locations : List (List String)) (hb : (locations.map (·.length)).sum + 1 < UInt32.size)
    (hl : locations.length < UInt32.size) : shape_valid (shapeOf locations) = true := by
  have hs : UInt32.size = 4294967296 := rfl
  have hP := places_length locations
  have hT := types_length (places locations)
  have hn : (shapeOf locations).n_groups.toNat = (places locations).length + 1 := by
    simp only [shapeOf, Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hd : (shapeOf locations).n_devices.toNat = locations.length := shape_devices locations hl
  refine shape_valid_of (by omega) (by simp [shapeOf]) (fun g g0 gn => ?_) fun d hdev => ?_
  · rw [hn] at gn
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    have hk : k < (places locations).length := by omega
    have e1 : (shapeOf locations).types[k + 1]! =
        numberOf (types (places locations)) (typeOf ((places locations)[k].getLast?.getD "")) := by
      simp [shapeOf, hk]
    have e2 : (shapeOf locations).parents[k + 1]! =
        if (places locations)[k].length ≤ 1 then 0 else numberOf (places locations) (places locations)[k].dropLast := by
      simp [shapeOf, hk]
    constructor
    · rw [e1]
      intro e
      have := numberOf_toNat (types (places locations)) (typeOf ((places locations)[k].getLast?.getD "")) (by omega)
      rw [e] at this
      simp [WHOLE_WORKER] at this
    · rw [e2]
      split
      · simp
      · rename_i hlen
        rw [numberOf_toNat _ _ (by omega)]
        obtain ⟨l, hl', i, hi, hpe⟩ := mem_places.mp (List.getElem_mem hk)
        have plen : (places locations)[k].length = i + 1 := by rw [hpe, List.length_take]; omega
        have hdm : (places locations)[k].dropLast ∈ places locations :=
          mem_places.mpr ⟨l, hl', i - 1, by omega, by
            rw [hpe, List.dropLast_take (by omega)]
            congr 1
            omega⟩
        have dlen : (places locations)[k].dropLast.length = i := by rw [List.length_dropLast, plen]; rfl
        have hj := List.idxOf_lt_length_of_mem hdm
        have hget := List.getElem_idxOf hj
        have : (places locations).idxOf (places locations)[k].dropLast < k := by
          refine Nat.lt_of_not_le fun hge => ?_
          rcases Nat.eq_or_lt_of_le hge with e | e
          · have := congrArg List.length hget
            simp only [← e] at this
            omega
          · have h1 := List.pairwise_iff_getElem.mp (places_sorted locations) k _ hk hj e
            have h2 := congrArg List.length hget
            omega
        omega
  · rw [hd] at hdev
    rw [hn]
    have e : (shapeOf locations).homes[d]! = if locations[d].isEmpty then 0 else numberOf (places locations) locations[d] := by
      simp [shapeOf, hdev]
    rw [e]
    split
    · simp
    · rename_i hne
      rw [numberOf_toNat _ _ (by omega)]
      have hlen : locations[d].length ≠ 0 := fun e => hne (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp e))
      have hmem : locations[d] ∈ places locations :=
        mem_places.mpr ⟨_, List.getElem_mem hdev, locations[d].length - 1, by omega, by
          rw [show locations[d].length - 1 + 1 = locations[d].length by omega, List.take_length]⟩
      have := List.idxOf_lt_length_of_mem hmem
      omega

/-- What is asked of the machines is a valid request, for a machine or more. -/
theorem request_valid_nodes (locations : List (List String)) (count : Nat) (within : Option String) (h0 : count ≠ 0)
    (hc : count < UInt32.size) : request_valid (requestOf locations count within) = true := by
  have hs : UInt32.size = 4294967296 := rfl
  refine request_valid_of (by simp [requestOf]) fun p hp => ?_
  have : p = 0 := by
    simp only [requestOf] at hp
    have : (1 : UInt32).toNat = 1 := rfl
    omega
  subst this
  refine part_valid_of (by simp [requestOf]) ⟨0, by simp [requestOf], ?_⟩
  simpa [requestOf, Nat.toUInt32, Nat.mod_eq_of_lt (show count < 4294967296 by omega)] using h0

/-! ## What the shape and the request have -/

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨fun h => by simpa using (List.mem_filter.mp (List.mem_eraseDups.mp h)).2, eraseDups_nodup _⟩
termination_by l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- No place is there twice. -/
theorem places_nodup (locations : List (List String)) : (places locations).Nodup := by
  exact eraseDups_nodup _

/-- A place is one just if some machine is in it: its location begins with the place. -/
theorem mem_places_iff_prefix {locations : List (List String)} {p : List String} :
    p ∈ places locations ↔ p ≠ [] ∧ ∃ l ∈ locations, p <+: l := by
  rw [mem_places]
  constructor
  · rintro ⟨l, hl, i, hi, rfl⟩
    refine ⟨fun e => ?_, l, hl, List.take_prefix _ _⟩
    have := congrArg List.length e
    simp only [List.length_take, List.length_nil] at this
    omega
  · rintro ⟨h0, l, hl, hp⟩
    have h1 : p.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.mp e)
    have h2 := hp.length_le
    refine ⟨l, hl, p.length - 1, by omega, ?_⟩
    rw [show p.length - 1 + 1 = p.length by omega]
    exact List.prefix_iff_eq_take.mp hp

/-- Where a name is among some tells it from all others, if it is there. -/
theorem idxOf_inj {α : Type} [BEq α] [LawfulBEq α] {names : List α} {a b : α} (ha : a ∈ names) :
    names.idxOf a = names.idxOf b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have h1 := List.idxOf_lt_length_of_mem ha
  have h2 : names.idxOf b < names.length := e ▸ h1
  have e1 := List.getElem_idxOf h1
  have e2 := List.getElem_idxOf h2
  simp only [e] at e1
  exact e1.symm.trans e2

/-- And so does its number, if the names are not too many for a number. -/
theorem numberOf_inj {α : Type} [BEq α] [LawfulBEq α] {names : List α} {a b : α} (ha : a ∈ names)
    (h : names.length + 1 < UInt32.size) : numberOf names a = numberOf names b ↔ a = b := by
  refine ⟨fun e => (idxOf_inj ha).mp ?_, fun e => e ▸ rfl⟩
  have := congrArg UInt32.toNat e
  rw [numberOf_toNat _ _ h, numberOf_toNat _ _ h] at this
  omega

/-- The number of a name is not that of the whole worker. -/
theorem numberOf_ne_whole {α : Type} [BEq α] [LawfulBEq α] (names : List α) (a : α) (h : names.length + 1 < UInt32.size) :
    numberOf names a ≠ WHOLE_WORKER := by
  intro e
  have := numberOf_toNat names a h
  rw [e] at this
  simp [WHOLE_WORKER] at this

/-- The type of a place is among the types. -/
theorem type_mem {ps : List (List String)} {p : List String} (hp : p ∈ ps) (h0 : p ≠ []) :
    typeOf (p.getLast?.getD "") ∈ types ps := by
  unfold types
  rw [List.mem_eraseDups]
  refine List.mem_map.mpr ⟨p.getLast h0, List.mem_filterMap.mpr ⟨p, hp, List.getLast?_eq_some_getLast h0⟩, ?_⟩
  rw [List.getLast?_eq_some_getLast h0]
  rfl

theorem shape_groups (locations : List (List String)) : (shapeOf locations).n_groups = ((places locations).length + 1).toUInt32 := by
  simp [shapeOf]

/-- The group of a place has the number of its type, and is in the group of the place around it. -/
theorem shape_type {locations : List (List String)} {k : Nat} (hk : k < (places locations).length) :
    (shapeOf locations).types[k + 1]! = numberOf (types (places locations)) (typeOf ((places locations)[k].getLast?.getD "")) := by
  simp [shapeOf, hk]

theorem shape_parent {locations : List (List String)} {k : Nat} (hk : k < (places locations).length) :
    (shapeOf locations).parents[k + 1]! =
      if (places locations)[k].length ≤ 1 then 0 else numberOf (places locations) (places locations)[k].dropLast := by
  simp [shapeOf, hk]

/-- A machine is in the group of the place where it says it is, and is of the one kind. -/
theorem shape_home {locations : List (List String)} {d : Nat} (hd : d < locations.length) :
    (shapeOf locations).homes[d]! = if locations[d].isEmpty then 0 else numberOf (places locations) locations[d] := by
  simp [shapeOf, hd]

theorem shape_kind {locations : List (List String)} {d : Nat} (hd : d < locations.length) : (shapeOf locations).kinds[d]! = 1 := by
  simp [shapeOf, hd]

/-! ## Which machines are in which place -/

/-- Two of the places are the same only if they are at the same position. -/
theorem places_getElem_inj {locations : List (List String)} {i k : Nat} (hi : i < (places locations).length)
    (hk : k < (places locations).length) (e : (places locations)[i] = (places locations)[k]) : i = k := by
  have hn := List.pairwise_iff_getElem.mp (places_nodup locations)
  rcases Nat.lt_trichotomy i k with lt | eq | gt
  · exact absurd e (hn i k hi hk lt)
  · exact eq
  · exact absurd e.symm (hn k i hk hi gt)

/-- The place around a place is one, too. -/
theorem dropLast_mem_places {locations : List (List String)} {p : List String} (h : p ∈ places locations) (hlen : 1 < p.length) :
    p.dropLast ∈ places locations := by
  obtain ⟨-, l, hl, hp⟩ := mem_places_iff_prefix.mp h
  refine mem_places_iff_prefix.mpr ⟨fun e => ?_, l, hl, (List.dropLast_prefix p).trans hp⟩
  have := congrArg List.length e
  simp only [List.length_dropLast, List.length_nil] at this
  omega

theorem prefix_dropLast_iff {a q : List String} (ne : a ≠ q) : a <+: q.dropLast ↔ a <+: q := by
  refine ⟨fun h => h.trans (List.dropLast_prefix q), fun ⟨t, e⟩ => ?_⟩
  subst e
  have ht : t ≠ [] := fun e => ne (by simp [e])
  rw [List.dropLast_append_of_ne_nil ht]
  exact List.prefix_append _ _

/-- The group of a place is that of another, or is in it, just if all of the other is said before it. -/
theorem climb_places (locations : List (List String)) (hb : (locations.map (·.length)).sum + 1 < UInt32.size)
    (hl : locations.length < UInt32.size) (p : Problem) (hp : ∀ g, p.parent g = (shapeOf locations).parents[g]!.toNat)
    {k : Nat} (hk : k < (places locations).length) :
    ∀ (n : Nat) (q : List String), q.length = n → q ∈ places locations →
      (p.climb (k + 1) ((places locations).idxOf q + 1) = k + 1 ↔ (places locations)[k] <+: q) := by
  have hs : UInt32.size = 4294967296 := rfl
  have hP := places_length locations
  have valid := (shape_valid_spec (shape_valid_nodes locations hb hl)).2.1
  have hn : (shapeOf locations).n_groups.toNat = (places locations).length + 1 := by
    rw [shape_groups]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have k0 : (places locations)[k] ≠ [] := (mem_places_iff_prefix.mp (List.getElem_mem hk)).1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hq hm
    have hi := List.idxOf_lt_length_of_mem hm
    have hget : (places locations)[(places locations).idxOf q] = q := List.getElem_idxOf hi
    generalize (places locations).idxOf q = i at hi hget
    by_cases hle : i + 1 ≤ k + 1
    · rw [climb_of_le hle]
      constructor
      · intro e
        obtain rfl : i = k := by omega
        rw [hget]
        exact List.prefix_refl _
      · intro pre
        have : ¬i < k := fun lt => by
          have h1 := List.pairwise_iff_getElem.mp (places_sorted locations) i k hi hk lt
          rw [hget] at h1
          have h2 := pre.length_le
          have := places_getElem_inj hi hk (hget.trans (pre.eq_of_length (by omega)).symm)
          omega
        omega
    · have ne : (places locations)[k] ≠ q := fun e => by
        have := places_getElem_inj hk hi (e.trans hget.symm)
        omega
      have par := shape_parent (locations := locations) hi
      rw [hget] at par
      have below := valid (i + 1) (by omega) (by omega)
      rw [climb_of_lt (by omega), hp, Nat.min_eq_left (by omega), par]
      by_cases h1 : q.length ≤ 1
      · rw [if_pos h1, show (0 : UInt32).toNat = 0 from rfl, climb_of_le (Nat.zero_le _)]
        refine ⟨fun e => by omega, fun pre => ?_⟩
        have := pre.length_le
        have : (places locations)[k].length ≠ 0 := fun e => k0 (List.length_eq_zero_iff.mp e)
        exact absurd (pre.eq_of_length (by omega)) ne
      · rw [if_neg h1, numberOf_toNat _ _ (by omega),
          ih q.dropLast.length (by rw [List.length_dropLast]; omega) q.dropLast rfl (dropLast_mem_places hm (by omega))]
        exact prefix_dropLast_iff ne

/-- From the group of a machine one comes to that of a place just if the machine says that place. -/
theorem climb_home_iff (locations : List (List String)) (hb : (locations.map (·.length)).sum + 1 < UInt32.size)
    (hl : locations.length < UInt32.size) (p : Problem) (hp : ∀ g, p.parent g = (shapeOf locations).parents[g]!.toNat)
    {d : Nat} (hd : d < locations.length) {k : Nat} (hk : k < (places locations).length) :
    p.climb (k + 1) (shapeOf locations).homes[d]!.toNat = k + 1 ↔ (places locations)[k] <+: locations[d] := by
  have hs : UInt32.size = 4294967296 := rfl
  have hP := places_length locations
  have home : (shapeOf locations).homes[d]!.toNat =
      if locations[d].isEmpty then 0 else (places locations).idxOf locations[d] + 1 := by
    rw [shape_home hd]
    split
    · rfl
    · exact numberOf_toNat _ _ (by omega)
  rw [home]
  by_cases he : locations[d].isEmpty = true
  · have k0 : (places locations)[k] ≠ [] := (mem_places_iff_prefix.mp (List.getElem_mem hk)).1
    rw [if_pos he, climb_of_le (Nat.zero_le _), List.isEmpty_iff.mp he]
    exact ⟨fun e => by omega, fun pre => absurd (List.prefix_nil.mp pre) k0⟩
  · rw [if_neg he]
    exact climb_places locations hb hl p hp hk _ _ rfl
      (mem_places_iff_prefix.mpr ⟨by simpa using he, _, List.getElem_mem hd, List.prefix_refl _⟩)

/-- Machines that are not in too many places, and are not too many, do not say more places than a number can count. -/
theorem places_fit (hm : nodes.length ≤ 2 * maxNodes) (hd : ∀ n ∈ nodes, n.location.length ≤ maxDepth) :
    ((nodes.map (·.location)).map (·.length)).sum + 1 < UInt32.size ∧ (nodes.map (·.location)).length < UInt32.size := by
  have hs : UInt32.size = 4294967296 := rfl
  have h8 : maxDepth = 8 := rfl
  have h400 : maxNodes = 400 := rfl
  have : ∀ l : List Node, (∀ n ∈ l, n.location.length ≤ 8) → ((l.map (·.location)).map (·.length)).sum ≤ l.length * 8 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have h1 := h a (.head _)
      have h2 := ih fun n hn => h n (.tail _ hn)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := this nodes (h8 ▸ hd)
  simp only [List.length_map]
  omega

/-- If it gives none, there are none that do, for a machine or more, of machines that are not too many nor in too many places. -/
theorem find_none (hm : nodes.length ≤ 2 * maxNodes) (hd : ∀ n ∈ nodes, n.location.length ≤ maxDepth)
    (h0 : g.count ≠ 0) (hc : g.count ≤ nodes.length) (h : find nodes free g = none) (gets : Array UInt32) :
    Placement.is_good (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
      (requestOf (nodes.map (·.location)) g.count g.within) gets = false := by
  have hs : UInt32.size = 4294967296 := rfl
  have h400 : maxNodes = 400 := rfl
  obtain ⟨h1, h2⟩ := places_fit hm hd
  simp only [find] at h
  rw [if_neg (by simp; omega)] at h
  exact place_none (shape_valid_nodes _ h1 h2) (request_valid_nodes _ _ _ h0 (by omega)) (Option.map_eq_none_iff.mp h) gets

theorem zipIdx_count {α : Type} (l : List α) (k : Nat) (q : Nat → Bool) :
    ((l.zipIdx k).filter fun p => q p.2).length = (List.range' k l.length).countP q := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    simp only [List.zipIdx_cons, List.length_cons, List.range'_succ, List.filter_cons, List.countP_cons]
    split <;> simp_all

/-- An action gets as many machines as it asks for. -/
theorem find_count (hn : nodes.length < UInt32.size) (h : find nodes free g = some names) : names.length = g.count := by
  obtain ⟨gets, ok, rfl⟩ := find_gives h
  have hc : g.count ≤ nodes.length := by
    simp only [find] at h
    split at h
    · cases h
    · next hc => simp at hc; omega
  have hd := shape_devices (nodes.map (·.location)) (by simpa using hn)
  rw [ok_iff, takes_only_free_ones_iff, gives_iff] at ok
  obtain ⟨h1, h2, -⟩ := ok
  have hparts : (requestOf (nodes.map (·.location)) g.count g.within).n_parts.toNat = 1 := by simp [requestOf]
  have hp := (part_gets_iff _ _ _ _).mp (h2 0 (by rw [hparts]; exact Nat.one_pos)) 0 (by simp [requestOf])
  have hp := congrArg (·.toNat) hp
  simp only [] at hp
  rw [part_gets_eq, part_asks_eq] at hp
  simp only [named, List.length_map]
  have hz := zipIdx_count nodes 0 (fun i => gets[i]! != 0)
  rw [← List.range_eq_range'] at hz
  refine hz.trans ?_
  have hsum : ((List.range (requestOf (nodes.map (·.location)) g.count g.within).parts[0]!.n_demands.toNat).map fun i =>
      if (requestOf (nodes.map (·.location)) g.count g.within).parts[0]!.demands[i]!.kind =
          (requestOf (nodes.map (·.location)) g.count g.within).parts[0]!.demands[0]!.kind
        then (requestOf (nodes.map (·.location)) g.count g.within).parts[0]!.demands[i]!.count.toNat else 0).sum = g.count := by
    have : g.count < UInt32.size := Nat.lt_of_le_of_lt hc hn
    simp [requestOf, Nat.toUInt32, Nat.mod_eq_of_lt this]
  rw [hsum, hd] at hp
  rw [← hp]
  simp only [List.length_map]
  refine List.countP_congr fun d hd' => ?_
  have hd' := List.mem_range.mp hd'
  have hk : (shapeOf (nodes.map (·.location))).kinds[d]! = 1 := by simp [shapeOf, hd']
  have hk1 : (requestOf (nodes.map (·.location)) g.count g.within).parts[0]!.demands[0]!.kind = 1 := by simp [requestOf]
  simp only [hk, hk1, beq_self_eq_true, Bool.and_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · intro h0
    have := (h1 d (by rw [hd]; simpa using hd') h0).2.1
    rw [hparts] at this
    have h3 : gets[d]!.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp e)
    exact UInt32.toNat_inj.mp (by simp; omega)
  · intro e; rw [e]; decide

/-- Machines that do for a request still do when more machines are there, which get nothing. -/
theorem ok_of_fewer (L E : List (List String)) (hb : ((L ++ E).map (·.length)).sum + 1 < UInt32.size)
    (hl : (L ++ E).length < UInt32.size) (count : Nat) (within : Option String) (h0 : count ≠ 0) (hc : count < UInt32.size)
    (free free' : Array Bool) (hfree : ∀ d < (L ++ E).length, free'[d]! = true) (gets : Array UInt32)
    (ok : Placement.is_good (shapeOf L) free (requestOf L count within) gets = true) :
    ∃ gets' : Array UInt32, Placement.is_good (shapeOf (L ++ E)) free' (requestOf (L ++ E) count within) gets' = true := by
  have hs : UInt32.size = 4294967296 := rfl
  have hsum : ((L ++ E).map (·.length)).sum = (L.map (·.length)).sum + (E.map (·.length)).sum := by simp
  have hlen : (L ++ E).length = L.length + E.length := List.length_append
  have hbL : (L.map (·.length)).sum + 1 < UInt32.size := by omega
  have hlL : L.length < UInt32.size := by omega
  have valid := shape_valid_nodes L hbL hlL
  have valid' := shape_valid_nodes (L ++ E) hb hl
  have dS := shape_devices L hlL
  have dS' := shape_devices (L ++ E) hl
  have hP := places_length L
  have hP' := places_length (L ++ E)
  have hT' := types_length (places (L ++ E))
  have hT := types_length (places L)
  have groups (X : List (List String)) (h : (places X).length + 1 < UInt32.size) :
      (shapeOf X).n_groups.toNat = (places X).length + 1 := by
    rw [shape_groups]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt h
  have parts (X : List (List String)) : (requestOf X count within).n_parts.toNat = 1 := by simp [requestOf]
  have asks (X : List (List String)) : (part_asks (requestOf X count within).parts[0]! 1).toNat = count := by
    rw [part_asks_eq]
    simp [requestOf, Nat.toUInt32, Nat.mod_eq_of_lt (show count < 4294967296 by omega)]
  let gets' : Array UInt32 := ((List.range (L ++ E).length).map fun i => if i < L.length then gets[i]! else 0).toArray
  have get' (d : Nat) : gets'[d]! = if d < L.length then gets[d]! else 0 := by
    by_cases hd : d < L.length + E.length
    · simp [gets', List.getElem?_range hd]
    · have h1 : ¬d < L.length := by omega
      have h2 : (List.range (L.length + E.length))[d]? = none := List.getElem?_eq_none (by simp only [List.length_range]; omega)
      simp [gets', h1, h2, show (default : UInt32) = 0 from rfl]
  obtain ⟨o1, o2, o3, -⟩ := (ok_iff _ _ _ _).mp ok
  have one (d : Nat) (hd : d < L.length) (hg : gets[d]! ≠ 0) : gets[d]! = 1 := by
    have := ((takes_only_free_ones_iff _ _ _ _).mp o1 d (by omega) hg).2.1
    rw [parts] at this
    have h3 : gets[d]!.toNat ≠ 0 := fun e => hg (UInt32.toNat_inj.mp e)
    exact UInt32.toNat_inj.mp (show gets[d]!.toNat = 1 by omega)
  have zero (p : Problem) : p.climb 0 = fun _ => 0 := funext fun x => Nat.le_antisymm (climb_le 0 x) (Nat.zero_le _)
  have whole (X : List (List String)) : (shapeOf X).types[0]! = WHOLE_WORKER := by simp [shapeOf]
  refine ⟨gets', (ok_iff _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (takes_only_free_ones_iff _ _ _ _).mpr fun d hd hg => ?_
    rw [dS'] at hd
    rw [get'] at hg ⊢
    by_cases hlt : d < L.length
    · rw [if_pos hlt] at hg ⊢
      rw [one d hlt hg, parts, shape_kind hd]
      exact ⟨hfree d hd, Nat.le_refl _, fun e => h0 (by rw [← asks (L ++ E)]; exact congrArg UInt64.toNat e)⟩
    · rw [if_neg hlt] at hg
      exact absurd rfl hg
  · refine (gives_iff _ _ _).mpr fun i hi => ?_
    obtain rfl : i = 0 := by rw [parts] at hi; omega
    refine (part_gets_iff _ _ _ _).mpr fun j hj => ?_
    have same : (requestOf (L ++ E) count within).parts[0]!.demands = (requestOf L count within).parts[0]!.demands ∧
        (requestOf (L ++ E) count within).parts[0]!.n_demands = (requestOf L count within).parts[0]!.n_demands := by
      simp [requestOf]
    have old := (part_gets_iff _ _ _ _).mp ((gives_iff _ _ _).mp o2 0 (by rw [parts]; exact Nat.one_pos)) j (same.2 ▸ hj)
    have asked (k : UInt32) : part_asks (requestOf (L ++ E) count within).parts[0]! k = part_asks (requestOf L count within).parts[0]! k :=
      UInt64.toNat_inj.mp (by rw [part_asks_eq, part_asks_eq, same.1, same.2])
    have got (k : UInt32) : Placement.part_gets (shapeOf (L ++ E)) gets' (0 : Nat).toUInt32 k =
        Placement.part_gets (shapeOf L) gets (0 : Nat).toUInt32 k := by
      refine UInt64.toNat_inj.mp ?_
      rw [part_gets_eq, part_gets_eq, dS, dS', hlen, List.range_add, List.countP_append]
      have rest : ((List.range E.length).map (L.length + ·)).countP
          (fun d => gets'[d]! == (0 : Nat).toUInt32 + 1 && (shapeOf (L ++ E)).kinds[d]! == k) = 0 := by
        refine List.countP_eq_zero.mpr fun d hd => ?_
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hd
        rw [get', if_neg (by omega)]
        simp
      rw [rest, Nat.add_zero]
      refine List.countP_congr fun d hd => ?_
      have hd := List.mem_range.mp hd
      rw [get', if_pos hd, shape_kind hd, shape_kind (show d < (L ++ E).length by omega)]
    rw [same.1, asked, got]
    exact old
  · intro i hi
    obtain rfl : i = 0 := by rw [parts] at hi; omega
    have no : (0 : Nat).toUInt32 ≠ (requestOf (L ++ E) count within).n_parts := by simp [requestOf]
    have no' : (0 : Nat).toUInt32 ≠ (requestOf L count within).n_parts := by simp [requestOf]
    refine (together_iff (free := free') valid' gets' _ _).mpr ?_
    cases within with
    | none =>
      refine ⟨0, by rw [groups _ (by omega)]; omega, by simp [shapeOf, requestOf], fun d _ _ => ?_⟩
      rw [zero]
    | some t =>
      obtain ⟨g, hg, ht, hin⟩ := (together_iff (free := free) valid gets _ _).mp (o3 0 (by rw [parts]; exact Nat.one_pos))
      rw [groups _ (by omega)] at hg
      have ht : (shapeOf L).types[g]! = numberOf (types (places L)) t := by rw [ht]; simp [requestOf]
      have g0 : g ≠ 0 := fun e => numberOf_ne_whole (types (places L)) t (by omega) (by rw [← ht, e, whole])
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      have hk : k < (places L).length := by omega
      obtain ⟨ne, l, hl', pre⟩ := mem_places_iff_prefix.mp (List.getElem_mem hk)
      have typ : typeOf ((places L)[k].getLast?.getD "") = t :=
        (numberOf_inj (type_mem (List.getElem_mem hk) ne) (by omega)).mp ((shape_type hk).symm.trans ht)
      have hq : (places L)[k] ∈ places (L ++ E) := mem_places_iff_prefix.mpr ⟨ne, l, List.mem_append_left _ hl', pre⟩
      have hk' := List.idxOf_lt_length_of_mem hq
      have hget : (places (L ++ E))[(places (L ++ E)).idxOf (places L)[k]] = (places L)[k] := List.getElem_idxOf hk'
      generalize (places (L ++ E)).idxOf (places L)[k] = k' at hk' hget
      refine ⟨k' + 1, by rw [groups _ (by omega)]; omega, ?_, fun d hd hgiven => ?_⟩
      · rw [shape_type hk', hget, typ]
        simp [requestOf]
      · rw [dS'] at hd
        rw [if_neg no, get'] at hgiven
        by_cases hlt : d < L.length
        · rw [if_pos hlt] at hgiven
          have was := hin d (by omega) (by rw [if_neg no']; exact hgiven)
          have says := (climb_home_iff L hbL hlL _ (fun _ => rfl) hlt hk).mp was
          refine (climb_home_iff (L ++ E) hb hl _ (fun _ => rfl) hd hk').mpr ?_
          rw [hget, List.getElem_append_left hlt]
          exact says
        · rw [if_neg hlt] at hgiven
          exact absurd hgiven (by decide)
  · refine (together_iff (free := free') valid' gets' _ _).mpr
      ⟨0, by rw [groups _ (by omega)]; omega, by simp [shapeOf, requestOf], fun d _ _ => ?_⟩
    rw [zero]

/-- If machines are found among some, then some are found among these and more. -/
theorem find_of_fewer {extra : List Node} (hm : (nodes ++ extra).length ≤ 2 * maxNodes)
    (hd : ∀ n ∈ nodes ++ extra, n.location.length ≤ maxDepth) (h : (find nodes free g).isSome = true) :
    (find (nodes ++ extra) (fun _ => true) g).isSome = true := by
  have hs : UInt32.size = 4294967296 := rfl
  have h400 : maxNodes = 400 := rfl
  obtain ⟨names, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨gets, ok, -⟩ := find_gives h
  have hc : g.count ≠ 0 ∧ g.count ≤ nodes.length := by
    simp only [find] at h
    split at h
    · cases h
    · next hc => simp at hc; omega
  have hlen : (nodes ++ extra).length = nodes.length + extra.length := List.length_append
  cases hf : find (nodes ++ extra) (fun _ => true) g with
  | some _ => rfl
  | none =>
    obtain ⟨h1, h2⟩ := places_fit hm hd
    rw [List.map_append] at h1 h2
    obtain ⟨gets', ok'⟩ := ok_of_fewer _ _ h1 h2 g.count g.within hc.1 (by omega) _ ((nodes ++ extra).map fun _ => true).toArray
      (fun d hd => by have hd : d < (nodes ++ extra).length := by simpa using hd
                      simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hd]
                      rfl) gets ok
    have no := find_none hm hd hc.1 (by omega) hf gets'
    rw [List.map_append, ok'] at no
    cases no

/-! ## Which machines do, in plain words -/

/-- Of as many things as are enough, there are exactly so many. -/
theorem pick (q : Nat → Bool) (n c : Nat) (h : c ≤ (List.range n).countP q) :
    ∃ q' : Nat → Bool, (∀ d, q' d = true → q d = true) ∧ (List.range n).countP q' = c := by
  induction n generalizing c with
  | zero => exact ⟨fun _ => false, (fun _ h => nomatch h), by simp at h; simp [h]⟩
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton] at h
    have only (q' : Nat → Bool) (b : Bool) : (List.range (n + 1)).countP (fun d => if d = n then b else q' d) =
        (List.range n).countP q' + if b then 1 else 0 := by
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      congr 1
      · exact List.countP_congr fun d hd => by simp [Nat.ne_of_lt (List.mem_range.mp hd)]
      · simp
    by_cases hc : c ≤ (List.range n).countP q
    · obtain ⟨q', h1, h2⟩ := ih c hc
      refine ⟨fun d => if d = n then false else q' d, fun d hd => ?_, by rw [only, h2]; simp⟩
      by_cases e : d = n <;> simp [e] at hd
      exact h1 d hd
    · have hq : q n = true := by by_cases hq : q n = true <;> simp_all
      obtain ⟨q', h1, h2⟩ := ih (c - 1) (by simp [hq] at h; omega)
      refine ⟨fun d => if d = n then true else q' d, fun d hd => ?_, by rw [only, h2]; simp; omega⟩
      by_cases e : d = n
      · rw [e]; exact hq
      · simp [e] at hd; exact h1 d hd

/-- How many of a list are such, by their places in it. -/
theorem countP_places {α : Type} (l : List α) (q : α → Bool) : l.countP q = (List.range l.length).countP fun i => (l[i]?).any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons, List.countP_map, ih]
    simp [Function.comp_def]

/-- Whether a place is one that an action asks for: any, which is no place, or one of a type that some machine says. -/
@[expose] def Asked (locations : List (List String)) : Option String → List String → Prop
  | none, p => p = []
  | some t, p => p ∈ places locations ∧ typeOf (p.getLast?.getD "") = t

/-- So many machines do if they are free and say one place that is asked for, and only then. -/
theorem does_iff (L : List (List String)) (hb : (L.map (·.length)).sum + 1 < UInt32.size) (hl : L.length < UInt32.size)
    (count : Nat) (within : Option String) (h0 : count ≠ 0) (hc : count < UInt32.size) (free : Array Bool) (gets : Array UInt32) :
    Placement.is_good (shapeOf L) free (requestOf L count within) gets = true ↔
      (∀ d < L.length, gets[d]! ≠ 0 → free[d]! = true ∧ gets[d]! = 1) ∧
      (List.range L.length).countP (fun d => gets[d]! == 1) = count ∧
      ∃ p, Asked L within p ∧ ∀ d (hd : d < L.length), gets[d]! ≠ 0 → p <+: L[d] := by
  have hs : UInt32.size = 4294967296 := rfl
  have valid := shape_valid_nodes L hb hl
  have dS := shape_devices L hl
  have hP := places_length L
  have hT := types_length (places L)
  have groups : (shapeOf L).n_groups.toNat = (places L).length + 1 := by
    rw [shape_groups]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have parts : (requestOf L count within).n_parts.toNat = 1 := by simp [requestOf]
  have asks : (part_asks (requestOf L count within).parts[0]! 1).toNat = count := by
    rw [part_asks_eq]
    simp [requestOf, Nat.toUInt32, Nat.mod_eq_of_lt (show count < 4294967296 by omega)]
  have zero (p : Problem) : p.climb 0 = fun _ => 0 := funext fun x => Nat.le_antisymm (climb_le 0 x) (Nat.zero_le _)
  have whole : (shapeOf L).types[0]! = WHOLE_WORKER := by simp [shapeOf]
  have no : (0 : Nat).toUInt32 ≠ (requestOf L count within).n_parts := by simp [requestOf]
  have kind0 : (requestOf L count within).parts[0]!.demands[0]!.kind = 1 := by simp [requestOf]
  have got : (Placement.part_gets (shapeOf L) gets (0 : Nat).toUInt32 1).toNat = (List.range L.length).countP fun d => gets[d]! == 1 := by
    rw [part_gets_eq, dS]
    refine List.countP_congr fun d hd => ?_
    rw [shape_kind (List.mem_range.mp hd)]
    simp
  have first : Placement.takes_only_free_ones (shapeOf L) free (requestOf L count within) gets = true ↔
      ∀ d < L.length, gets[d]! ≠ 0 → free[d]! = true ∧ gets[d]! = 1 := by
    rw [takes_only_free_ones_iff, dS]
    refine forall_congr' fun d => imp_congr_right fun hd => imp_congr_right fun hg => and_congr_right fun _ => ?_
    rw [parts]
    constructor
    · intro h
      have h3 : gets[d]!.toNat ≠ 0 := fun e => hg (UInt32.toNat_inj.mp e)
      exact UInt32.toNat_inj.mp (show gets[d]!.toNat = 1 by omega)
    · intro h
      rw [h, shape_kind hd]
      exact ⟨Nat.le_refl _, fun e => h0 (by rw [← asks]; exact congrArg UInt64.toNat e)⟩
  have second : Placement.gives_what_was_asked_for (shapeOf L) (requestOf L count within) gets = true ↔
      (List.range L.length).countP (fun d => gets[d]! == 1) = count := by
    have one : (requestOf L count within).parts[0]!.n_demands.toNat = 1 := by simp [requestOf]
    rw [gives_iff, parts, ← got]
    constructor
    · intro h
      have := (part_gets_iff _ _ _ _).mp (h 0 Nat.one_pos) 0 (by omega)
      rw [kind0] at this
      rw [this, asks]
    · intro h i hi
      obtain rfl : i = 0 := by omega
      refine (part_gets_iff _ _ _ _).mpr fun j hj => ?_
      obtain rfl : j = 0 := by omega
      rw [kind0]
      exact UInt64.toNat_inj.mp (h.trans asks.symm)
  rw [ok_iff, first, second]
  refine and_congr_right fun h1 => and_congr_right fun _ => ?_
  have all : Placement.is_together (shapeOf L) (requestOf L count within) gets (requestOf L count within).n_parts
      (requestOf L count within).within = true :=
    (together_iff (free := free) valid gets _ _).mpr ⟨0, by omega, by simp [shapeOf, requestOf], fun d _ _ => by rw [zero]⟩
  rw [and_iff_left all]
  have part : (∀ i < (requestOf L count within).n_parts.toNat, Placement.is_together (shapeOf L) (requestOf L count within) gets
      i.toUInt32 (requestOf L count within).parts[i]!.type = true) ↔ Placement.is_together (shapeOf L) (requestOf L count within) gets
      (0 : Nat).toUInt32 (requestOf L count within).parts[0]!.type = true :=
    ⟨fun h => h 0 (by omega), fun h i hi => by obtain rfl : i = 0 := by omega
                                               exact h⟩
  rw [part, together_iff (free := free) valid, dS, groups]
  have given {d : Nat} (hd : d < L.length) : gets[d]! ≠ 0 ↔ gets[d]! = (0 : Nat).toUInt32 + 1 :=
    ⟨fun h => (h1 d hd h).2, fun h => by rw [h]; decide⟩
  simp only [if_neg no]
  cases within with
  | none =>
    exact ⟨fun _ => ⟨[], rfl, fun _ _ _ => List.nil_prefix⟩,
      fun _ => ⟨0, by omega, by simp [shapeOf, requestOf], fun d _ _ => by rw [zero]⟩⟩
  | some t =>
    have type : (requestOf L count (some t)).parts[0]!.type = numberOf (types (places L)) t := by simp [requestOf]
    rw [type]
    constructor
    · rintro ⟨g, hg, ht, hin⟩
      have g0 : g ≠ 0 := fun e => numberOf_ne_whole (types (places L)) t (by omega) (by rw [← ht, e, whole])
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      have hk : k < (places L).length := by omega
      have ne := (mem_places_iff_prefix.mp (List.getElem_mem hk)).1
      refine ⟨(places L)[k], ⟨List.getElem_mem hk, (numberOf_inj (type_mem (List.getElem_mem hk) ne) (by omega)).mp
        ((shape_type hk).symm.trans ht)⟩, fun d hd h => ?_⟩
      exact (climb_home_iff L hb hl _ (fun _ => rfl) hd hk).mp (hin d hd ((given hd).mp h))
    · rintro ⟨p, ⟨hp, ht⟩, hin⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      refine ⟨k + 1, by omega, by rw [shape_type hk, ht], fun d hd h => ?_⟩
      exact (climb_home_iff L hb hl _ (fun _ => rfl) hd hk).mpr (hin d hd ((given hd).mpr h))

/-- An action that is given machines is given free ones, in one place that it asks for. -/
theorem find_in_place (hm : nodes.length ≤ 2 * maxNodes) (hd : ∀ n ∈ nodes, n.location.length ≤ maxDepth)
    (h : find nodes free g = some names) :
    ∃ p, Asked (nodes.map (·.location)) g.within p ∧ ∀ name ∈ names, ∃ n ∈ nodes, n.name = name ∧ free n = true ∧ p <+: n.location := by
  have h400 : maxNodes = 400 := rfl
  have hs : UInt32.size = 4294967296 := rfl
  obtain ⟨h1, h2⟩ := places_fit (by omega) hd
  have hc : g.count ≠ 0 ∧ g.count ≤ nodes.length := by
    simp only [find] at h
    split at h
    · cases h
    · next hc => simp at hc; omega
  obtain ⟨gets, ok, rfl⟩ := find_gives h
  obtain ⟨o1, -, p, hp, o3⟩ := (does_iff _ h1 h2 _ _ hc.1 (by omega) _ _).mp ok
  refine ⟨p, hp, fun name hn => ?_⟩
  obtain ⟨i, n, hi, rfl, hg⟩ := mem_named hn
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hlt' : i < (nodes.map (·.location)).length := by simpa using hlt
  exact ⟨_, List.getElem_mem hlt, rfl, by simpa [hlt] using (o1 i hlt' hg).1, by simpa using o3 i hlt' hg⟩

/-- If as many are free in such a place as it asks for, it is given some. -/
theorem find_if_enough (hm : nodes.length ≤ 2 * maxNodes) (hd : ∀ n ∈ nodes, n.location.length ≤ maxDepth) (h0 : g.count ≠ 0)
    {p : List String} (hp : Asked (nodes.map (·.location)) g.within p)
    (enough : g.count ≤ nodes.countP fun n => free n && p.isPrefixOf n.location) : (find nodes free g).isSome = true := by
  have h400 : maxNodes = 400 := rfl
  have hs : UInt32.size = 4294967296 := rfl
  obtain ⟨h1, h2⟩ := places_fit (by omega) hd
  have hc := Nat.le_trans enough List.countP_le_length
  cases hf : find nodes free g with
  | some _ => rfl
  | none =>
    rw [countP_places] at enough
    obtain ⟨q, q1, q2⟩ := pick _ _ _ enough
    let gets : Array UInt32 := ((List.range nodes.length).map fun d => if q d then 1 else 0).toArray
    have get {d : Nat} (hd : d < nodes.length) : gets[d]! = if q d then 1 else 0 := by simp [gets, hd]
    have picked {d : Nat} (hd : d < nodes.length) (h : gets[d]! ≠ 0) : q d = true ∧ free nodes[d] = true ∧ p <+: nodes[d].location := by
      have hq : q d = true := by
        by_cases hq : q d = true
        · exact hq
        · rw [get hd, if_neg hq] at h; exact absurd rfl h
      have := q1 d hq
      simp only [List.getElem?_eq_getElem hd, Option.any_some, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at this
      exact ⟨hq, this⟩
    have no := find_none (by omega) hd h0 hc hf gets
    refine absurd ((does_iff _ h1 h2 _ _ h0 (by omega) _ _).mpr ⟨fun d hd h => ?_, ?_, p, hp, fun d hd h => ?_⟩) (by rw [no]; decide)
    · have hd : d < nodes.length := by simpa using hd
      obtain ⟨a, b, -⟩ := picked hd h
      exact ⟨by simpa [hd] using b, by rw [get hd, if_pos a]⟩
    · rw [List.length_map, ← q2]
      refine List.countP_congr fun d hd => ?_
      rw [get (List.mem_range.mp hd)]
      by_cases hq : q d = true <;> simp [hq]
    · have hd : d < nodes.length := by simpa using hd
      simpa using (picked hd h).2.2

theorem unlike {nodes : List Node} (hu : (nodes.map (·.name)).Nodup) {a b : Node} (ha : a ∈ nodes) (hb : b ∈ nodes)
    (e : a.name = b.name) : a = b := by
  induction nodes with
  | nil => cases ha
  | cons n nodes ih =>
    rw [List.map_cons] at hu
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have : a.name ∈ nodes.map (·.name) := List.mem_map.mpr ⟨b, hb', e.symm⟩
      exact absurd this h1
    · have : b.name ∈ nodes.map (·.name) := List.mem_map.mpr ⟨a, ha', e⟩
      exact absurd this h1
    · exact ih h2 ha' hb'

/-! ## Places that are left whole -/

/-- A machine is in the group of all, and in the group of a place just if it says that place. -/
theorem in_place_iff (locations : List (List String)) (hb : (locations.map (·.length)).sum + 1 < UInt32.size)
    (hl : locations.length < UInt32.size) {d : Nat} (hd : d < locations.length) :
    in_group (shapeOf locations) d.toUInt32 (0 : Nat).toUInt32 = true ∧ ∀ k (hk : k < (places locations).length),
      (in_group (shapeOf locations) d.toUInt32 (k + 1).toUInt32 = true ↔ (places locations)[k] <+: locations[d]) := by
  have hs : UInt32.size = 4294967296 := rfl
  have hP := places_length locations
  have valid := shape_valid_nodes locations hb hl
  have hdev := shape_devices locations hl
  have hn : (shapeOf locations).n_groups.toNat = (places locations).length + 1 := by
    rw [shape_groups]; simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have has {g : Nat} (hg : g < (places locations).length + 1) := group_has (free := #[]) (request := requestOf locations 1 none) valid
    (d := d) (g := g) (by omega) (by omega)
  constructor
  · exact (has (g := 0) (by omega)).mpr (Nat.le_antisymm (climb_le 0 _) (Nat.zero_le _))
  · intro k hk; rw [has (g := k + 1) (by omega)]; exact climb_home_iff locations hb hl _ (fun _ => rfl) hd hk

/-- Whether machines of some names leave all places whole that are: where one of them is, there is one that is not free. That is also so
of no place in particular, where all machines are. -/
@[expose] def LeavesWhole (nodes : List Node) (free : Node → Bool) (names : List String) : Prop :=
  ∀ n ∈ nodes, n.name ∈ names → ∀ p, p <+: n.location → ∃ m ∈ nodes, p <+: m.location ∧ free m = false

/-- Places that are left whole are groups that are. -/
theorem leaves_whole_iff (h1 : ((nodes.map (·.location)).map (·.length)).sum + 1 < UInt32.size)
    (h2 : (nodes.map (·.location)).length < UInt32.size) (gets : Array UInt32)
    (are : ∀ d (hd : d < nodes.length), gets[d]! ≠ 0 ↔ nodes[d].name ∈ names) :
    Placement.breaks_no_group (shapeOf (nodes.map (·.location))) (nodes.map free).toArray gets = true ↔ LeavesWhole nodes free names := by
  have hs : UInt32.size = 4294967296 := rfl
  have hP := places_length (nodes.map (·.location))
  have hdev : (shapeOf (nodes.map (·.location))).n_devices.toNat = nodes.length := by rw [shape_devices _ h2, List.length_map]
  have hn : (shapeOf (nodes.map (·.location))).n_groups.toNat = (places (nodes.map (·.location))).length + 1 := by
    rw [shape_groups]; simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have isFree {d : Nat} (hd : d < nodes.length) : (nodes.map free).toArray[d]! = free nodes[d] := by simp [hd]
  have whole {d : Nat} (hd : d < nodes.length) := (in_place_iff _ h1 h2 (d := d) (by simpa using hd)).1
  have inside {d : Nat} (hd : d < nodes.length) {k : Nat} (hk : k < (places (nodes.map (·.location))).length) :=
    (in_place_iff _ h1 h2 (d := d) (by simpa using hd)).2 k hk
  rw [breaks_none_iff, hn]
  simp only [← Bool.not_eq_true, breaks_group_iff, hdev]
  constructor
  · intro h n hm named p pre
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hm
    have got := (are d hd).mpr named
    refine Classical.byContradiction fun none_ => ?_
    have all {e : Nat} (he : e < nodes.length) (pre : p <+: nodes[e].location) : free nodes[e] = true := by
      cases hf : free nodes[e] with
      | true => rfl
      | false => exact absurd ⟨_, List.getElem_mem he, pre, hf⟩ none_
    by_cases h0 : p = []
    · subst h0
      exact h 0 (by omega) ⟨fun e he _ => (isFree he).trans (all he List.nil_prefix), d, hd, whole hd, got⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp
        (mem_places_iff_prefix.mpr ⟨h0, _, List.mem_map.mpr ⟨_, hm, rfl⟩, pre⟩)
      exact h (k + 1) (Nat.succ_lt_succ hk)
        ⟨fun e he i => (isFree he).trans (all he (by simpa using (inside he hk).mp i)), d, hd, (inside hd hk).mpr (by simpa using pre), got⟩
  · rintro h g hg ⟨all, d, hd, i, got⟩
    have named := (are d hd).mp got
    have no {p : List String} (pre : p <+: nodes[d].location)
        (to : ∀ e (he : e < nodes.length), p <+: nodes[e].location →
          in_group (shapeOf (nodes.map (·.location))) e.toUInt32 g.toUInt32 = true) : False := by
      obtain ⟨m, hm, pre', taken⟩ := h _ (List.getElem_mem hd) named p pre
      obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hm
      have := (isFree he).symm.trans (all e he (to e he pre'))
      rw [taken] at this; cases this
    cases g with
    | zero => exact no List.nil_prefix fun e he _ => whole he
    | succ k =>
      have hk : k < (places (nodes.map (·.location))).length := by omega
      exact no (by simpa using (inside hd hk).mp i) fun e he pre => (inside he hk).mpr (by simpa using pre)

/-- An action leaves all places whole that are, if there are other machines for it that do. -/
theorem find_leaves_whole (hm : nodes.length ≤ 2 * maxNodes) (hd : ∀ n ∈ nodes, n.location.length ≤ maxDepth)
    (hu : (nodes.map (·.name)).Nodup) (h : find nodes free g = some names) {other : List String} (many : other.length = g.count)
    (once : other.Nodup) {p : List String} (hp : Asked (nodes.map (·.location)) g.within p)
    (there : ∀ name ∈ other, ∃ n ∈ nodes, n.name = name ∧ free n = true ∧ p <+: n.location) (whole : LeavesWhole nodes free other) :
    LeavesWhole nodes free names := by
  have h400 : maxNodes = 400 := rfl
  have hs : UInt32.size = 4294967296 := rfl
  obtain ⟨h1, h2⟩ := places_fit (by omega) hd
  simp only [find] at h
  split at h
  · cases h
  next hc =>
  have hc : g.count ≠ 0 ∧ g.count ≤ nodes.length := by simp at hc; omega
  obtain ⟨gets, found, rfl⟩ := Option.map_eq_some_iff.mp h
  -- The others, as devices.
  let others : Array UInt32 := (nodes.map fun n => if n.name ∈ other then 1 else 0).toArray
  have get {d : Nat} (hd : d < nodes.length) : others[d]! = if nodes[d].name ∈ other then 1 else 0 := by simp [others, hd]
  have is {n : Node} (hn : n ∈ nodes) (ho : n.name ∈ other) : free n = true ∧ p <+: n.location := by
    obtain ⟨m, hm, e, r⟩ := there _ ho
    exact unlike hu hm hn e ▸ r
  have count : nodes.countP (fun n => n.name ∈ other) = other.length := by
    have e : nodes.countP (fun n => n.name ∈ other) = ((nodes.map (·.name)).filter (· ∈ other)).length := by
      rw [← List.countP_eq_length_filter, List.countP_map]; rfl
    rw [e]
    refine Nat.le_antisymm (List.Nodup.length_le_of_subset (hu.filter _) fun x hx => by simpa using (List.mem_filter.mp hx).2)
      (once.length_le_of_subset fun x hx => ?_)
    obtain ⟨n, hn, e, -⟩ := there x hx
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨n, hn, e⟩, by simpa using hx⟩
  have good : Placement.is_good (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
      (requestOf (nodes.map (·.location)) g.count g.within) others = true := by
    refine (does_iff _ h1 h2 _ _ hc.1 (by omega) _ _).mpr ⟨fun d hd h => ?_, ?_, p, hp, fun d hd h => ?_⟩
    · have hd : d < nodes.length := by simpa using hd
      rw [get hd] at h ⊢
      have ho : nodes[d].name ∈ other := Classical.byContradiction fun no => h (if_neg no)
      exact ⟨by simpa [hd] using (is (List.getElem_mem hd) ho).1, if_pos ho⟩
    · rw [List.length_map, ← many, ← count, countP_places nodes]
      refine List.countP_congr fun d hd => ?_
      have hd := List.mem_range.mp hd
      rw [get hd, List.getElem?_eq_getElem hd]
      by_cases ho : nodes[d].name ∈ other <;> simp [ho]
    · have hd : d < nodes.length := by simpa using hd
      rw [get hd] at h
      have ho : nodes[d].name ∈ other := Classical.byContradiction fun no => h (if_neg no)
      simpa using (is (List.getElem_mem hd) ho).2
  refine (leaves_whole_iff h1 h2 gets fun d hd => ⟨fun h0 => ?_, fun hn => ?_⟩).mp
    (place_breaks_none (shape_valid_nodes _ h1 h2) (request_valid_nodes _ _ _ hc.1 (by omega)) (by simp [requestOf]) found good
      ((leaves_whole_iff h1 h2 others fun d hd => ?_).mpr whole))
  · exact List.mem_map.mpr ⟨(nodes[d], d), List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hd), by simpa using h0⟩, rfl⟩
  · obtain ⟨i, n, hi, e, h0⟩ := mem_named hn
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain rfl : i = d := (List.getElem_inj (i := i) (j := d) (h₀ := by simpa using hlt) (h₁ := by simpa using hd) hu).mp (by simpa using e)
    exact h0
  · rw [get hd]
    by_cases ho : nodes[d].name ∈ other <;> simp [ho]

/-! ## Giving machines -/

theorem reserved_same (id : Nat) (names : List String) (n : Node) :
    (n.reserved id names).name = n.name ∧ (n.reserved id names).location = n.location ∧
      (n.gang.isSome → n.reserved id names = n) ∧ ((n.reserved id names).gang = none → n.gang = none) ∧
      (n.name ∈ names → (n.reserved id names).gang.isSome) ∧
      (n.gang = none → n.name ∈ names → (n.reserved id names).gang = some id) := by
  unfold Node.reserved
  cases hg : n.gang <;> by_cases hc : names.contains n.name = true <;> simp_all

theorem reserve_locations (nodes : List Node) (id : Nat) (names : List String) :
    (reserve nodes id names).map (·.location) = nodes.map (·.location) := by
  simp only [reserve, List.map_map]
  exact List.map_congr_left fun n _ => (reserved_same id names n).2.1

theorem reserve_names (nodes : List Node) (id : Nat) (names : List String) :
    (reserve nodes id names).map (·.name) = nodes.map (·.name) := by
  simp only [reserve, List.map_map]
  exact List.map_congr_left fun n _ => (reserved_same id names n).1

/-- A machine apart from who has it. -/
def Node.bare (n : Node) : Node := { n with gang := none }

theorem bare_same (n : Node) : n.bare.name = n.name ∧ n.bare.location = n.location := ⟨rfl, rfl⟩

/-- Giving machines changes nothing of them but who has them. -/
theorem grantAll_bare (nodes : List Node) (waiting : List Gang) :
    (grantAll nodes waiting).1.map Node.bare = nodes.map Node.bare := by
  induction waiting generalizing nodes with
  | nil => rfl
  | cons g rest ih =>
    simp only [grantAll]
    split
    · refine (ih _).trans ?_
      simp only [reserve, List.map_map]
      refine List.map_congr_left fun n _ => ?_
      simp only [Function.comp, Node.reserved]; split <;> rfl
    · split
      · rfl
      · exact ih _

/-- Nor does an action that is done. -/
theorem release_bare (s : State) (id : Nat) : (s.release id).nodes.map Node.bare = s.nodes.map Node.bare := by
  simp only [State.release, List.map_map]
  refine List.map_congr_left fun n _ => ?_
  simp only [Function.comp]; split <;> rfl

/-- So each machine after is one of before, apart from who has it. -/
theorem of_bare {a b : List Node} (h : a.map Node.bare = b.map Node.bare) {n : Node} (hn : n ∈ a) :
    ∃ m ∈ b, m.name = n.name ∧ m.location = n.location ∧ m.went = n.went := by
  have : n.bare ∈ b.map Node.bare := h ▸ List.mem_map.mpr ⟨n, hn, rfl⟩
  obtain ⟨m, hm, e⟩ := List.mem_map.mp this
  simp only [Node.bare, Node.mk.injEq] at e
  exact ⟨m, hm, e.1, e.2.1, e.2.2.2⟩

theorem named_congr {a b : List Node} (h : a.map (·.name) = b.map (·.name)) (gets : Array UInt32) :
    named a gets = named b gets := by
  have key (l : List Node) : named l gets =
      (((l.map (·.name)).zipIdx.filter fun (p : String × Nat) => gets[p.2]! != 0).map (·.1)) := by
    simp only [named, List.zipIdx_map, List.filter_map, List.map_map]
    rfl
  rw [key a, key b, h]

/-- Whether an action could have machines at all is the same once some are given. -/
theorem could_reserve (nodes : List Node) (id : Nat) (names : List String) (g : Gang) :
    find (reserve nodes id names) (fun _ => true) g = find nodes (fun _ => true) g := by
  simp only [find, reserve_locations]
  have hl : (reserve nodes id names).length = nodes.length := by simp [reserve]
  rw [hl]
  split
  · rfl
  · have : (reserve nodes id names).map (fun _ => true) = nodes.map fun _ => true := by simp [reserve]
    rw [this]
    cases place _ _ _ with
    | none => rfl
    | some gets => simp only [Option.map_some]; rw [named_congr (reserve_names nodes id names)]

/-- What comes of giving machines: who has which ones then. -/
structure Granted (before after : List Node) (granted : List (Nat × List String)) : Prop where
  /-- The machines are the same, and who had one has it still. -/
  names : after.map (·.name) = before.map (·.name)
  locations : after.map (·.location) = before.map (·.location)
  kept : ∀ (i : Nat) (n m : Node), before[i]? = some n → after[i]? = some m → n.gang.isSome → m = n
  /-- What is given was free, and is somebody's then. -/
  unused : ∀ p ∈ granted, ∀ name ∈ p.2, ∃ n ∈ before, n.name = name ∧ n.gang = none
  taken : ∀ p ∈ granted, ∀ m ∈ after, m.name ∈ p.2 → m.gang = some p.1
  /-- No machine is given to two. -/
  apart : granted.Pairwise fun a b => ∀ name ∈ a.2, name ∉ b.2

theorem Granted.refl (nodes : List Node) : Granted nodes nodes [] :=
  { names := rfl, locations := rfl
    kept := fun i n m h1 h2 _ => by rw [h1] at h2; exact (Option.some.inj h2).symm
    unused := fun _ h => (nomatch h), taken := fun _ h => (nomatch h), apart := List.Pairwise.nil }

/-- The machines that are named are different ones, if no two have one name. -/
theorem named_nodup (hu : (nodes.map (·.name)).Nodup) (gets : Array UInt32) : (named nodes gets).Nodup := by
  have key : named nodes gets =
      ((((nodes.map (·.name)).zipIdx.filter fun (p : String × Nat) => gets[p.2]! != 0)).map (·.1)) := by
    simp only [named, List.zipIdx_map, List.filter_map, List.map_map]
    rfl
  rw [key]
  have hs : (((nodes.map (·.name)).zipIdx.filter fun (p : String × Nat) => gets[p.2]! != 0).map (·.1)).Sublist
      (((nodes.map (·.name)).zipIdx).map (·.1)) := (List.filter_sublist).map _
  have e : ((nodes.map (·.name)).zipIdx).map (·.1) = nodes.map (·.name) := by simp
  exact (e ▸ hs).nodup hu

theorem grantAll_right (hn : nodes.length < UInt32.size) (hu : (nodes.map (·.name)).Nodup) (waiting : List Gang) :
    Granted nodes (grantAll nodes waiting).1 (grantAll nodes waiting).2.2 := by
  induction waiting generalizing nodes with
  | nil => exact Granted.refl nodes
  | cons g rest ih =>
    simp only [grantAll]
    split
    · next names hf =>
      have hl : (reserve nodes g.id names).length < UInt32.size := by simpa [reserve] using hn
      have h := ih (nodes := reserve nodes g.id names) hl (by rw [reserve_names]; exact hu)
      have hfree := find_free hn hf
      have get (i : Nat) (n : Node) (h1 : nodes[i]? = some n) :
          (reserve nodes g.id names)[i]? = some (n.reserved g.id names) := by simp [reserve, h1]
      have mem {k : Node} (hk : k ∈ reserve nodes g.id names) : ∃ n ∈ nodes, k = n.reserved g.id names := by
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk; exact ⟨n, hn, rfl⟩
      simp only []
      refine ⟨h.names.trans (reserve_names ..), h.locations.trans (reserve_locations ..), ?_, ?_, ?_, ?_⟩
      · intro i n m h1 h2 h3
        have e := (reserved_same g.id names n).2.2.1 h3
        have := h.kept i _ m (get i n h1) h2 (by rw [e]; exact h3)
        rw [this, e]
      · intro p hp name hm
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨n, hn', e, hf'⟩ := hfree name hm
          exact ⟨n, hn', e, by simpa using hf'⟩
        · obtain ⟨k, hk, e, h0⟩ := h.unused p hp name hm
          obtain ⟨n, hn', rfl⟩ := mem hk
          exact ⟨n, hn', (reserved_same g.id names n).1 ▸ e, (reserved_same g.id names n).2.2.2.1 h0⟩
      · intro p hp m hm hmn
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
          have hlen : i < nodes.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1
            have e := congrArg List.length (h.names.trans (reserve_names ..))
            simp only [List.length_map] at e; omega
          have h1 : nodes[i]? = some nodes[i] := List.getElem?_eq_getElem hlen
          have hname : m.name = nodes[i].name := by
            have := congrArg (·[i]?) (h.names.trans (reserve_names ..))
            simpa [hi, h1] using this
          have hs := (reserved_same g.id names nodes[i]).2.2.2.2.1 (hname ▸ hmn)
          rw [h.kept i _ m (get i _ h1) hi hs]
          obtain ⟨n, hn', e, hf'⟩ := hfree nodes[i].name (hname ▸ hmn)
          obtain rfl := unlike hu hn' (List.getElem_mem hlen) e
          exact (reserved_same g.id names nodes[i]).2.2.2.2.2 (by simpa using hf') (hname ▸ hmn)
        · exact h.taken p hp m hm hmn
      · refine List.pairwise_cons.mpr ⟨fun b hb name hm hm' => ?_, h.apart⟩
        obtain ⟨k, hk, e, h0⟩ := h.unused b hb name hm'
        obtain ⟨n, -, rfl⟩ := mem hk
        have := (reserved_same g.id names n).2.2.2.2.1 ((reserved_same g.id names n).1 ▸ e ▸ hm)
        rw [h0] at this; cases this
    · split
      · exact Granted.refl nodes
      · exact ih hn hu

/-- An action waits, though it could have machines if no other had any, only if it does not fit on those that are free, or an older one that
could have machines does not. Nothing younger than that one is given any. -/
theorem grantAll_order (waiting : List Gang) (g : Gang) (hg : g ∈ (grantAll nodes waiting).2.1)
    (hc : (find nodes (fun _ => true) g).isSome) :
    ∃ pre first post, waiting = pre ++ first :: post ∧ g ∈ first :: post ∧
      (find nodes (fun _ => true) first).isSome ∧ find (grantAll nodes waiting).1 (·.gang.isNone) first = none ∧
      (∀ p ∈ (grantAll nodes waiting).2.2, ∃ o ∈ pre, o.id = p.1) ∧
      ∃ before, (grantAll nodes waiting).2.1 = before ++ first :: post := by
  induction waiting generalizing nodes with
  | nil => cases hg
  | cons w rest ih =>
    simp only [grantAll] at hg ⊢
    split at hg
    · next names hf =>
      simp only [hf]
      obtain ⟨pre, first, post, h1, h2, h3, h4, h5, h6⟩ := ih hg (by rw [could_reserve]; exact hc)
      refine ⟨w :: pre, first, post, by rw [h1]; rfl, h2, by rw [← could_reserve nodes w.id names]; exact h3, h4,
        ?_, h6⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w, .head _, rfl⟩
      · obtain ⟨o, ho, e⟩ := h5 p hp; exact ⟨o, .tail _ ho, e⟩
    · next hf =>
      split at hg
      · next hw =>
        rw [if_pos hw]
        exact ⟨[], w, rest, rfl, hg, hw, hf, fun _ h => (nomatch h), [], rfl⟩
      · next hw =>
        rw [if_neg hw]
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd hc hw
        · obtain ⟨pre, first, post, h1, h2, h3, h4, h5, before, h6⟩ := ih hg hc
          refine ⟨w :: pre, first, post, by rw [h1]; rfl, h2, h3, h4, ?_, w :: before, by rw [h6]; rfl⟩
          intro p hp
          obtain ⟨o, ho, e⟩ := h5 p hp; exact ⟨o, .tail _ ho, e⟩

/-- What an action is given is what `find` found for it, among the same machines once those before it in the list have theirs: `had` says
how each machine is then. -/
theorem grantAll_found (waiting : List Gang) : ∀ p ∈ (grantAll nodes waiting).2.2, ∃ g ∈ waiting, g.id = p.1 ∧
    ∃ before after, (grantAll nodes waiting).2.2 = before ++ p :: after ∧ ∃ had : Node → Node,
      (∀ n, (had n).name = n.name ∧ (had n).location = n.location ∧
        ((had n).gang = none ↔ n.gang = none ∧ ∀ q ∈ before, n.name ∉ q.2)) ∧
      find (nodes.map had) (·.gang.isNone) g = some p.2 := by
  induction waiting generalizing nodes with
  | nil => exact fun _ h => nomatch h
  | cons w rest ih =>
    simp only [grantAll]
    split
    · next names hf =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w, .head _, rfl, [], _, rfl, id, fun n => by simp, by simpa using hf⟩
      · obtain ⟨g, hg, e, before, after, e', had, h1, h2⟩ := ih p hp
        refine ⟨g, .tail _ hg, e, (w.id, names) :: before, after, by simp only [e']; rfl, had ∘ (·.reserved w.id names), fun n => ?_,
          by rw [← List.map_map]; exact h2⟩
        obtain ⟨r1, r2, -, r3, r4, -⟩ := reserved_same w.id names n
        obtain ⟨a, b, c⟩ := h1 (n.reserved w.id names)
        refine ⟨a.trans r1, b.trans r2, c.trans ?_⟩
        rw [r1, List.forall_mem_cons, ← and_assoc]
        refine and_congr_left fun _ => ⟨fun h => ⟨r3 h, fun hn => ?_⟩, fun ⟨h, hn⟩ => ?_⟩
        · have := r4 hn; rw [h] at this; cases this
        · simp [Node.reserved, hn, h]
    · split
      · exact fun _ h => nomatch h
      · intro p hp
        obtain ⟨g, hg, h⟩ := ih p hp
        exact ⟨g, .tail _ hg, h⟩

/-- Whoever waited is given machines, or still waits. -/
theorem grantAll_keeps (waiting : List Gang) :
    ∀ g ∈ waiting, g ∈ (grantAll nodes waiting).2.1 ∨ ∃ p ∈ (grantAll nodes waiting).2.2, p.1 = g.id := by
  induction waiting generalizing nodes with
  | nil => exact fun _ h => nomatch h
  | cons w rest ih =>
    intro g hg
    simp only [grantAll]
    split
    · next names hf =>
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inr ⟨_, .head _, rfl⟩
      · exact (ih g hg).imp_right fun ⟨p, hp, e⟩ => ⟨p, .tail _ hp, e⟩
    · split
      · exact .inl hg
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl (.head _)
        · exact (ih g hg).imp_left (.tail _)

/-- Those that wait afterwards are some of those that waited, in their order, and so are the numbers of those that are given machines. -/
theorem grantAll_sublists (nodes : List Node) (waiting : List Gang) : (grantAll nodes waiting).2.1.Sublist waiting ∧
    ((grantAll nodes waiting).2.2.map (·.1)).Sublist (waiting.map (·.id)) := by
  induction waiting generalizing nodes with
  | nil => exact ⟨.slnil, .slnil⟩
  | cons w rest ih =>
    simp only [grantAll]
    split
    · exact ⟨(ih _).1.cons _, (ih _).2.cons_cons _⟩
    · split
      · exact ⟨.refl _, List.nil_sublist _⟩
      · exact ⟨(ih _).1.cons_cons _, (ih _).2.cons _⟩

/-- Whoever is given machines does not wait afterwards, if no two that wait have one number. -/
theorem grantAll_not_both (waiting : List Gang) (once : (waiting.map (·.id)).Nodup) :
    ∀ p ∈ (grantAll nodes waiting).2.2, ∀ g ∈ (grantAll nodes waiting).2.1, p.1 ≠ g.id := by
  induction waiting generalizing nodes with
  | nil => exact fun _ h => nomatch h
  | cons w rest ih =>
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    simp only [grantAll]
    split
    · next names _ =>
      intro p hp g hg
      rcases List.mem_cons.mp hp with rfl | hp
      · exact fun e => new (List.mem_map.mpr ⟨g, (grantAll_sublists _ _).1.subset hg, Eq.symm e⟩)
      · exact ih once p hp g hg
    · split
      · exact fun _ h => nomatch h
      · intro p hp g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact fun e => new ((grantAll_sublists _ _).2.subset (List.mem_map.mpr ⟨p, hp, e⟩))
        · exact ih once p hp g hg

/-- A machine that is given to nobody is as it was. -/
theorem grantAll_others (waiting : List Gang) {n : Node} (hn : n ∈ nodes) (none_ : ∀ p ∈ (grantAll nodes waiting).2.2, n.name ∉ p.2) :
    n ∈ (grantAll nodes waiting).1 := by
  induction waiting generalizing nodes with
  | nil => exact hn
  | cons w rest ih =>
    simp only [grantAll] at none_ ⊢
    split at none_
    · next names hf =>
      simp only [hf]
      have no := none_ _ (.head _)
      refine ih ?_ fun p hp => none_ p (.tail _ hp)
      exact List.mem_map.mpr ⟨n, hn, by simp [Node.reserved, no]⟩
    · split at none_ <;> next hw =>
      first
      | rw [if_pos hw]; exact hn
      | rw [if_neg hw]; exact ih hn none_

/-- No two machines have one name, also once another has come. -/
theorem join_unlike {s s' : State} {name : String} {location : List String} {gang : Option Nat}
    (h : s.join name location gang = .ok s')
    (hu : (s.nodes.map (·.name)).Nodup) : (s'.nodes.map (·.name)).Nodup := by
  unfold State.join at h
  split at h
  · cases h
  · next hany =>
    split at h
    · cases h
    · split at h
      · cases h
      · obtain rfl := Except.ok.inj h
        simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hu, by simp, fun a ha b hb e => ?_⟩
        obtain rfl := List.mem_singleton.mp hb
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
        exact hany (List.any_eq_true.mpr ⟨n, hn, by simpa using e⟩)

/-- Once an action is done, it has no machine, and the others have theirs. -/
theorem release_right (s : State) (id : Nat) :
    (s.release id).nodes.map (·.name) = s.nodes.map (·.name) ∧
      (∀ n ∈ (s.release id).nodes, n.gang ≠ some id) ∧
      ∀ (i : Nat) (n : Node), s.nodes[i]? = some n → n.gang ≠ some id → (s.release id).nodes[i]? = some n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [State.release, List.map_map]
    refine List.map_congr_left fun n _ => ?_
    simp only [Function.comp]; split <;> rfl
  · intro n hn
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hn
    by_cases h : m.gang = some id <;> simp [h]
  · intro i n h1 h2
    simp [State.release, h1, h2]

theorem few_enough : maxNodes < UInt32.size := by decide

theorem grant_right (s : State) (hn : s.nodes.length ≤ maxNodes) (hu : (s.nodes.map (·.name)).Nodup) :
    Granted s.nodes s.grant.2.nodes s.grant.1 :=
  grantAll_right (Nat.lt_of_le_of_lt hn few_enough) hu s.waiting

theorem grant_order (s : State) (g : Gang) (hg : g ∈ s.grant.2.waiting) (hc : s.could g = true) :
    ∃ pre first post, s.waiting = pre ++ first :: post ∧ g ∈ first :: post ∧ s.could first = true ∧
      find s.grant.2.nodes (·.gang.isNone) first = none ∧ (∀ p ∈ s.grant.1, ∃ o ∈ pre, o.id = p.1) ∧
      ∃ before, s.grant.2.waiting = before ++ first :: post :=
  grantAll_order s.waiting g hg hc

theorem grant_found (s : State) : ∀ p ∈ s.grant.1, ∃ g ∈ s.waiting, g.id = p.1 ∧
    ∃ before after, s.grant.1 = before ++ p :: after ∧ ∃ had : Node → Node,
      (∀ n, (had n).name = n.name ∧ (had n).location = n.location ∧
        ((had n).gang = none ↔ n.gang = none ∧ ∀ q ∈ before, n.name ∉ q.2)) ∧
      find (s.nodes.map had) (·.gang.isNone) g = some p.2 :=
  grantAll_found s.waiting

theorem grant_keeps (s : State) : ∀ g ∈ s.waiting, g ∈ s.grant.2.waiting ∨ ∃ p ∈ s.grant.1, p.1 = g.id :=
  grantAll_keeps s.waiting

/-- The names that are given are different ones. -/
theorem find_nodup (hu : (nodes.map (·.name)).Nodup) (h : find nodes free g = some names) : names.Nodup := by
  obtain ⟨gets, -, rfl⟩ := find_gives h
  exact named_nodup hu gets

theorem arrive_nodes (s : State) (count : Nat) (within : Option String) : (s.arrive count within).2.nodes = s.nodes := by
  simp only [State.arrive]; split <;> rfl

/-! ## Whatever happens -/

/-- What is so of the machines at all times. -/
structure Sound (s : State) : Prop where
  unlike : (s.nodes.map (·.name)).Nodup
  few : s.nodes.length ≤ maxNodes

theorem Sound.then {s : State} (h : Sound s) (e : Event) : Sound (s.then e) := by
  cases e with
  | join name location gang =>
    simp only [State.then]
    cases hj : s.join name location gang with
    | error _ => exact h
    | ok s' =>
      refine ⟨join_unlike hj h.unlike, ?_⟩
      unfold State.join at hj
      split at hj
      · cases hj
      · split at hj
        · cases hj
        · next hl =>
          split at hj
          · cases hj
          · obtain rfl := Except.ok.inj hj
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
  | lose name now =>
    simp only [State.then, State.lose]
    split
    · exact h
    · exact ⟨(List.filter_sublist.map _).nodup h.unlike, Nat.le_trans (List.length_filter_le ..) h.few⟩
  | expire now grace => exact ⟨h.unlike, h.few⟩
  | arrive count within =>
    have := arrive_nodes s count within
    exact ⟨by simp only [State.then, this]; exact h.unlike, by simp only [State.then, this]; exact h.few⟩
  | grant =>
    have hg := grant_right s h.few h.unlike
    simp only [State.then]
    refine ⟨hg.names ▸ h.unlike, ?_⟩
    have := congrArg List.length hg.names
    simp only [List.length_map] at this
    rw [this]; exact h.few
  | release id =>
    simp only [State.then]
    refine ⟨(release_right s id).1 ▸ h.unlike, ?_⟩
    have := congrArg List.length (release_right s id).1
    simp only [List.length_map] at this
    rw [this]; exact h.few
  | fresh => exact ⟨h.unlike, h.few⟩
  | remove name =>
    simp only [State.then, State.remove]
    split
    · exact h
    · exact ⟨(List.filter_sublist.map _).nodup h.unlike, Nat.le_trans (List.length_filter_le ..) h.few⟩

theorem Sound.fresh {s : State} (h : Sound s) : Sound s.fresh.2 := ⟨h.unlike, h.few⟩

theorem after_sound (events : List Event) : Sound (after events) := by
  have : ∀ s, Sound s → Sound (events.foldl .then s) := by
    induction events with
    | nil => exact fun _ h => h
    | cons e events ih => exact fun s h => ih _ (h.then e)
  exact this {} ⟨.nil, Nat.zero_le _⟩

/-- What is so of where the machines are at all times, also of those that went, and of where one was before it came: none is in too many
places, and those that went are not too many. -/
structure Shallow (s : State) : Prop where
  nodes : ∀ n ∈ s.nodes, n.location.length ≤ maxDepth
  went : ∀ n ∈ s.nodes, ∀ w ∈ n.went, w.1.length ≤ maxDepth
  gone : ∀ g ∈ s.gone, g.1.location.length ≤ maxDepth
  fewGone : s.gone.length ≤ maxNodes

theorem Shallow.then {s : State} (hs : Sound s) (h : Shallow s) (e : Event) : Shallow (s.then e) := by
  cases e with
  | join name location gang =>
    simp only [State.then]
    cases hj : s.join name location gang with
    | error _ => exact h
    | ok s' =>
      unfold State.join at hj
      split at hj
      · cases hj
      · split at hj
        · cases hj
        · split at hj
          · cases hj
          · next hl =>
            obtain rfl := Except.ok.inj hj
            refine ⟨fun n hn => ?_, fun n hn w hw => ?_, fun g hg => h.gone g (List.mem_filter.mp hg).1,
              Nat.le_trans (List.length_filter_le ..) h.fewGone⟩
            · rcases List.mem_append.mp hn with hn | hn
              · exact h.nodes n hn
              · obtain rfl := List.mem_singleton.mp hn
                exact Nat.le_of_not_lt hl
            · rcases List.mem_append.mp hn with hn | hn
              · exact h.went n hn w hw
              · obtain rfl := List.mem_singleton.mp hn
                obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hw
                exact h.gone g (List.mem_of_find?_eq_some hg)
  | lose name now =>
    simp only [State.then, State.lose]
    split
    · exact h
    · next node hf =>
      refine ⟨fun n hn => h.nodes n (List.mem_filter.mp hn).1, fun n hn => h.went n (List.mem_filter.mp hn).1, fun g hg => ?_,
        List.length_take_le ..⟩
      rcases List.mem_cons.mp (List.mem_of_mem_take hg) with rfl | hg
      · exact h.nodes node (List.mem_of_find?_eq_some hf)
      · exact h.gone g (List.mem_filter.mp hg).1
  | expire now grace =>
    exact ⟨h.nodes, h.went, fun g hg => h.gone g (List.mem_filter.mp hg).1, Nat.le_trans (List.length_filter_le ..) h.fewGone⟩
  | arrive count within =>
    simp only [State.then, State.arrive]
    split
    · exact ⟨h.nodes, h.went, h.gone, h.fewGone⟩
    · exact h
  | grant =>
    refine ⟨fun n hn => ?_, fun n hn => ?_, h.gone, h.fewGone⟩ <;> obtain ⟨m, hm, -, e1, e2⟩ := of_bare (grantAll_bare _ _) hn
    · exact e1 ▸ h.nodes m hm
    · exact e2 ▸ h.went m hm
  | release id =>
    refine ⟨fun n hn => ?_, fun n hn => ?_, h.gone, h.fewGone⟩ <;> obtain ⟨m, hm, -, e1, e2⟩ := of_bare (release_bare s id) hn
    · exact e1 ▸ h.nodes m hm
    · exact e2 ▸ h.went m hm
  | fresh => exact ⟨h.nodes, h.went, h.gone, h.fewGone⟩
  | remove name =>
    simp only [State.then, State.remove]
    split
    · exact h
    · next node hf =>
      refine ⟨fun n hn => h.nodes n (List.mem_filter.mp hn).1, fun n hn => h.went n (List.mem_filter.mp hn).1, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · split at hg
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
            exact h.went node (List.mem_of_find?_eq_some hf) w (Option.mem_toList.mp hw)
          · cases hg
        · exact h.gone g hg
      · have := h.fewGone
        cases node.went <;> simp only [Option.toList, List.map_nil, List.map_cons, List.length_append] <;> split <;> simp <;> omega

theorem after_shallow (events : List Event) : Shallow (after events) := by
  have : ∀ s, Sound s → Shallow s → Shallow (events.foldl .then s) := by
    induction events with
    | nil => exact fun _ _ h => h
    | cons e events ih => exact fun s hs h => ih _ (hs.then e) (h.then hs e)
  exact this {} ⟨.nil, Nat.zero_le _⟩ ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), Nat.zero_le _⟩

end Nodes
