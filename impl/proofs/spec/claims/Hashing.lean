module

public import spec.claims.Hashing
import all spec.claims.Hashing
import impl.proofs.Sha256

/-! Proves the properties of `spec.claims.Hashing`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Hashing

#property prop_the_hash_is_sha256 by
  intro b
  cases h : has_its_size b
  · simp [prop_the_hash_is_sha256, CStyle.CCond.isTrue, h]
  · have : is_same_hash (hash_computed b) (sha256 b) = true := beq_iff_eq.mpr (Sha256.hash_eq b (beq_iff_eq.mp h))
    simp [prop_the_hash_is_sha256, CStyle.CCond.isTrue, this]

#property prop_the_first_line_of_flags_says_which_instructions_there_are by
  intro said before line after
  cases h : are_lines (lines_of said) before line after
  · simp [prop_the_first_line_of_flags_says_which_instructions_there_are, CStyle.CCond.isTrue, h]
  cases h1 : has_one_of_flags before
  rotate_left
  · simp [prop_the_first_line_of_flags_says_which_instructions_there_are, CStyle.CCond.isTrue, h1]
  cases h2 : is_of_flags line
  · simp [prop_the_first_line_of_flags_says_which_instructions_there_are, CStyle.CCond.isTrue, h2]
  have first : (said.splitOn "\n").find? (·.startsWith "flags") = some line :=
    List.find?_eq_some_iff_append.mpr ⟨h2, before, after, beq_iff_eq.mp h, fun o ho => by
      have := List.any_eq_false.mp h1 o ho
      simpa [is_of_flags] using this⟩
  have : takes_it_to_have_them said = (has_word line SSSE3 && has_word line SHA_NI) := by
    rw [takes_it_to_have_them, Sha256.Asm.offers, first]
    simp [Sha256.Asm.instructions, has_word, SSSE3, SHA_NI]
  simp [prop_the_first_line_of_flags_says_which_instructions_there_are, CStyle.CCond.isTrue, this]

#property prop_without_a_line_of_flags_there_are_no_such_instructions by
  intro said
  cases h : has_one_of_flags (lines_of said)
  · have : takes_it_to_have_them said = false := by
      have none : (said.splitOn "\n").find? (·.startsWith "flags") = none := List.find?_eq_none.mpr (List.any_eq_false.mp h)
      rw [takes_it_to_have_them, Sha256.Asm.offers, none]
    simp [prop_without_a_line_of_flags_there_are_no_such_instructions, CStyle.CCond.isTrue, this]
  · simp [prop_without_a_line_of_flags_there_are_no_such_instructions, CStyle.CCond.isTrue, h]
