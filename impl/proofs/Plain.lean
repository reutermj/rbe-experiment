module

public import impl.Plain

/-! What `Plain.of` leaves of a text, and so of a line of the log. -/

public section

namespace Plain

theorem clean_plain (c : Char) : isControl (clean c) = false := by
  unfold clean; split
  · decide
  · rename_i h; simpa using h

theorem of_short (most : Nat) (s : String) : (of most s).length ≤ most + 3 := by
  unfold of; dsimp only; split
  · rename_i h; rw [String.length_ofList]; omega
  · rw [String.length_ofList, List.length_append, List.length_take]; simp; omega

theorem of_plain (most : Nat) (s : String) : ∀ c ∈ (of most s).toList, isControl c = false := by
  unfold of; dsimp only; split
  · intro c hc; rw [String.toList_ofList] at hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; exact clean_plain x
  · intro c hc; rw [String.toList_ofList, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hc); exact clean_plain x
    · simp at hc; subst hc; decide

theorem of_same (most : Nat) (s : String) (short : s.length ≤ most) (plain : ∀ c ∈ s.toList, isControl c = false) :
    of most s = s := by
  have : s.toList.map clean = s.toList := by
    rw [List.map_congr_left (g := id) fun c hc => by simp [clean, plain c hc]]; simp
  unfold of; dsimp only; rw [this, ite_eq_left (by rw [String.length_toList]; exact short)]; simp

theorem of_start (most : Nat) (s : String) : (of most s).toList.take most = (s.toList.map clean).take most := by
  unfold of; dsimp only; split
  · rw [String.toList_ofList]
  · rw [String.toList_ofList, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take]; simp

theorem of_marked (most : Nat) (s : String) (long : most < s.length) : most < (of most s).length := by
  unfold of; dsimp only
  have : ¬(s.toList.map clean).length ≤ most := by rw [List.length_map, String.length_toList]; omega
  simp only [this, ↓reduceIte]
  rw [String.length_ofList, List.length_append, List.length_take, List.length_map, String.length_toList]
  simp; omega

theorem of_length (most : Nat) (s : String) (short : s.length ≤ most) : (of most s).length = s.length := by
  unfold of; dsimp only
  have : (s.toList.map clean).length ≤ most := by rw [List.length_map, String.length_toList]; omega
  simp only [this, ↓reduceIte]
  rw [String.length_ofList, List.length_map, String.length_toList]

theorem of_keeps (most : Nat) (s : String) (i : Nat) (c : Char) (first : i < most) (there : s.toList[i]? = some c)
    (plain : isControl c = false) : (of most s).toList[i]? = some c := by
  have h := congrArg (·[i]?) (of_start most s)
  simp only [List.getElem?_take, first, ↓reduceIte, List.getElem?_map, there, Option.map_some] at h
  rw [h]; simp [clean, plain]

end Plain
