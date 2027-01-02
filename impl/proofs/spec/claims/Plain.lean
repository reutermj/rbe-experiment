module

public import spec.claims.Plain
public import impl.proofs.Plain
import all spec.claims.Plain

/-! Proves the properties of `spec.claims.Plain`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Plain

public section

namespace Plain

theorem is_control_eq (c : Char) : is_control_character c = isControl c := by
  have a : decide (c.toNat < 0x20) = decide (c.val < 0x20) := decide_eq_decide.mpr (UInt32.lt_iff_toNat_lt (b := 0x20)).symm
  have b : (c.toNat == 0x7f) = (c.val == 0x7f) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact UInt32.toNat_inj (b := 0x7f)
  have d : decide (0x80 ≤ c.toNat) = decide (0x80 ≤ c.val) := decide_eq_decide.mpr (UInt32.le_iff_toNat_le (a := 0x80)).symm
  have e : decide (c.toNat ≤ 0x9f) = decide (c.val ≤ 0x9f) := decide_eq_decide.mpr (UInt32.le_iff_toNat_le (b := 0x9f)).symm
  unfold is_control_character isControl
  rw [a, b, d, e]

theorem has_no_control (most : Nat) (t : String) : has_control_character (of most t) = false := by
  simp only [has_control_character, List.any_eq_false, is_control_eq, Bool.not_eq_true]
  exact of_plain most t

/-- What short text becomes: a space for each control character. -/
theorem of_short_text {most : Nat} {t : String} (h : t.length ≤ most) : (of most t).toList = t.toList.map clean := by
  have : (t.toList.map clean).length ≤ most := by rw [List.length_map, String.length_toList]; exact h
  unfold of; dsimp only
  rw [ite_eq_left this, String.toList_ofList]

theorem longer_iff {t : String} {count : Nat} : is_longer_than t count = true ↔ count < t.length := decide_eq_true_iff

theorem at_most_iff {t : String} {count more : Nat} : has_at_most_and t count more = true ↔ t.length ≤ count + more := decide_eq_true_iff

theorem ends_with_dots {most : Nat} {t : String} (long : most < t.length) : ends_with (of most t) THREE_DOTS = true := by
  have : ¬(t.toList.map clean).length ≤ most := by rw [List.length_map, String.length_toList]; omega
  rw [ends_with, List.isSuffixOf_iff_suffix]
  unfold of; dsimp only
  rw [ite_eq_right this, String.toList_ofList]
  exact List.suffix_append _ _

theorem bytes_eq (reply : Grpc.Reply) : reply.bytes = bytes_of_reply reply := by
  rw [Grpc.Reply.bytes, bytes_of_reply, ← Array.foldl_toList]
  generalize (reply.rest.map (·.size)).getD 0 = n
  generalize reply.messages.toList = l
  induction l generalizing n with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons]; omega

theorem logged_eq (reply : Grpc.Reply) (method : String) (ms : Nat) : reply.logged method ms =
    of 1000 (name_status_bytes_and_time method reply ms ++ words_of_status reply) := by
  cases h : reply.told <;>
    simp [Grpc.Reply.logged, Grpc.maxLogged, name_status_bytes_and_time, words_of_status, status_for_client, bytes_eq, h, toString,
      String.append_assoc]

end Plain

#property prop_plain_text_is_short by
  intro t most
  exact at_most_iff.mpr (of_short most t)

#property prop_plain_text_has_no_control_character by
  intro t most
  simp [prop_plain_text_has_no_control_character, CStyle.CCond.isTrue, plain_text, has_no_control]

#property prop_plain_text_keeps_what_is_plain by
  intro t most i c
  simp only [prop_plain_text_keeps_what_is_plain]
  by_cases h1 : i < most <;> by_cases h2 : t.toList[i]? = some c <;> cases h3 : is_control_character c <;>
    simp [CStyle.CCond.isTrue, is_among_first, has_at, plain_text, h1, h2, h3]
  exact of_keeps most t i c h1 h2 (is_control_eq c ▸ h3)

#property prop_plain_text_has_a_space_for_each_control_character by
  intro t most i c
  simp only [prop_plain_text_has_a_space_for_each_control_character]
  by_cases h1 : i < most <;> by_cases h2 : t.toList[i]? = some c <;> cases h3 : is_control_character c <;>
    simp [CStyle.CCond.isTrue, is_among_first, has_at, plain_text, SPACE, h1, h2, h3]
  exact of_spaces most t i c h1 h2 (is_control_eq c ▸ h3)

#property prop_plain_text_is_as_long_as_short_text by
  intro t most
  cases h : is_longer_than t most
  · have short : t.length ≤ most := Nat.not_lt.mp fun long => by simp [longer_iff.mpr long] at h
    simp [prop_plain_text_is_as_long_as_short_text, CStyle.CCond.isTrue, h, has_same_length, plain_text, of_length most t short]
  · simp [prop_plain_text_is_as_long_as_short_text, CStyle.CCond.isTrue, h]

#property prop_a_cut_is_marked by
  intro t most
  cases h : is_longer_than t most
  · simp [prop_a_cut_is_marked, CStyle.CCond.isTrue, h]
  · have long := longer_iff.mp h
    simp [prop_a_cut_is_marked, CStyle.CCond.isTrue, h, plain_text, longer_iff.mpr (of_marked most t long), ends_with_dots long]

#witness witness_two_lines_become_one

#property prop_a_line_of_the_log_is_short by
  intro reply method ms
  exact at_most_iff.mpr (of_short 1000 _)

#property prop_a_line_of_the_log_has_no_control_character by
  intro reply method ms
  simp [prop_a_line_of_the_log_has_no_control_character, CStyle.CCond.isTrue, log_line, Grpc.Reply.logged, has_no_control]

#property prop_a_line_of_the_log_that_is_cut_is_marked by
  intro reply method ms
  cases hl : is_longer_than (log_line reply method ms) MAX_LOGGED_CHARACTERS
  · simp [prop_a_line_of_the_log_that_is_cut_is_marked, CStyle.CCond.isTrue, hl]
  · have h := logged_eq reply method ms
    have long : 1000 < (name_status_bytes_and_time method reply ms ++ words_of_status reply).length := Nat.not_le.mp fun short => by
      have := longer_iff.mp hl
      rw [log_line, h, of_length _ _ short] at this
      exact absurd this (Nat.not_lt.mpr short)
    simp [prop_a_line_of_the_log_that_is_cut_is_marked, CStyle.CCond.isTrue, log_line, h, ends_with_dots long]

#property prop_a_line_of_the_log_begins_with_the_call_and_how_it_went by
  intro reply method ms
  cases hl : is_longer_than (name_status_bytes_and_time method reply ms) MAX_LOGGED_CHARACTERS
  · have short : (name_status_bytes_and_time method reply ms).length ≤ 1000 :=
      Nat.not_lt.mp fun long => by simp [show is_longer_than _ MAX_LOGGED_CHARACTERS = true from longer_iff.mpr long] at hl
    simp only [prop_a_line_of_the_log_begins_with_the_call_and_how_it_went, hl]
    suffices begins_with (of 1000 (name_status_bytes_and_time method reply ms ++ words_of_status reply))
        (of 1000 (name_status_bytes_and_time method reply ms)) = true by
      simpa [CStyle.CCond.isTrue, log_line, logged_eq, plain_text, MAX_LOGGED_CHARACTERS] using this
    rw [begins_with, List.isPrefixOf_iff_prefix, of_short_text short]
    refine List.IsPrefix.trans ?_ (List.take_prefix 1000 _)
    rw [of_start, String.toList_append, List.map_append, List.take_append,
      List.take_of_length_le (by rw [List.length_map, String.length_toList]; exact short)]
    exact List.prefix_append _ _
  · simp [prop_a_line_of_the_log_begins_with_the_call_and_how_it_went, CStyle.CCond.isTrue, hl]

#property prop_a_line_of_the_log_ends_with_the_words_of_the_status by
  intro reply method ms
  cases hl : is_longer_than (log_line reply method ms) MAX_LOGGED_CHARACTERS
  · simp only [prop_a_line_of_the_log_ends_with_the_words_of_the_status, hl]
    have all : (name_status_bytes_and_time method reply ms ++ words_of_status reply).length ≤ 1000 := Nat.not_lt.mp fun long => by
      have := longer_iff.mpr (of_marked 1000 _ long)
      rw [← logged_eq] at this
      simp [show is_longer_than (log_line reply method ms) MAX_LOGGED_CHARACTERS = true from this] at hl
    suffices ends_with (of 1000 (name_status_bytes_and_time method reply ms ++ words_of_status reply))
        (of 1000 (words_of_status reply)) = true by
      simpa [CStyle.CCond.isTrue, log_line, logged_eq, plain_text, MAX_LOGGED_CHARACTERS] using this
    rw [ends_with, List.isSuffixOf_iff_suffix, of_short_text all,
      of_short_text (by rw [String.length_append] at all; omega), String.toList_append, List.map_append]
    exact List.suffix_append _ _
  · simp [prop_a_line_of_the_log_ends_with_the_words_of_the_status, CStyle.CCond.isTrue, hl]

#property prop_a_line_of_the_log_has_all_of_short_words by
  have code : (toString (status_for_client without_a_worker).code).length ≤ 2 := by
    show (14 : Int).repr.length ≤ 2
    rw [Int.repr_eq_if, if_pos (by decide)]
    exact (Nat.length_repr_le_iff (by decide)).mpr (by decide)
  have bytes : (toString (bytes_of_reply without_a_worker)).length ≤ 1 := (Nat.length_repr_le_iff (by decide)).mpr (by decide)
  have time : (toString 52).length ≤ 2 := (Nat.length_repr_le_iff (by decide)).mpr (by decide)
  have words : words_of_status without_a_worker = ": no worker\nis there" := by decide
  have short : (name_status_bytes_and_time Execute without_a_worker 52 ++ words_of_status without_a_worker).length ≤ 1000 := by
    have h1 : Execute.length = 7 := by decide
    have h2 : (words_of_status without_a_worker).length = 20 := by rw [words]; decide
    have h3 : " ".length = 1 ∧ "B ".length = 2 ∧ "ms".length = 2 := by decide
    simp only [name_status_bytes_and_time, String.length_append]
    omega
  have uncut : is_longer_than (log_line without_a_worker Execute 52) MAX_LOGGED_CHARACTERS = false := by
    rw [log_line, logged_eq, Bool.eq_false_iff, Ne, longer_iff, of_length _ _ short]
    exact Nat.not_lt.mpr short
  have ending := prop_a_line_of_the_log_ends_with_the_words_of_the_status.holds without_a_worker Execute 52
  simp only [prop_a_line_of_the_log_ends_with_the_words_of_the_status, uncut] at ending
  have same : plain_text (words_of_status without_a_worker) MAX_LOGGED_CHARACTERS = end_without_a_worker := by rw [words]; decide
  rw [same] at ending
  simpa [prop_a_line_of_the_log_has_all_of_short_words, CStyle.CCond.isTrue, uncut] using ending
