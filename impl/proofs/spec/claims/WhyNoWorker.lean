module

public import spec.claims.WhyNoWorker
public import impl.proofs.Pool
import all spec.claims.WhyNoWorker
import all impl.Pool.Steps

/-! Proves the properties of `spec.claims.WhyNoWorker`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api WhyNoWorker

namespace WhyNoWorker

theorem is_about_eq (a : action_answer) : is_about_workers a =
    (Pool.Steps.isRefusal Pool.Steps.noWorkers a || Pool.Steps.isRefusal Pool.Steps.workersWent a ||
      Pool.Steps.isRefusal Pool.Steps.fitsNowhere a) := by
  simp [is_about_workers, Pool.Steps.isRefusal, words_of, Bool.or_assoc]

/-- An answer about workers is told in one of the two words for the platform. -/
theorem told_words_of {a : action_answer} (h : is_about_workers a = true) (properties : platform_properties) :
    words_of (told_to_client properties a) = Pool.Steps.noWorkersFor (Platform.linesOf properties) ∨
      words_of (told_to_client properties a) = Pool.Steps.fitsNowhereFor (Platform.linesOf properties) := by
  rw [is_about_eq] at h
  unfold told_to_client Pool.Steps.worded
  split
  · exact .inl rfl
  · rename_i h1
    rw [if_pos (by simpa [h1] using h)]
    exact .inr rfl

theorem listed_eq : ∀ lines : List String, Pool.Steps.listed lines = ", ".intercalate lines
  | [] => by rw [String.intercalate_nil]; rfl
  | [line] => by simp [Pool.Steps.listed, String.intercalate_singleton]
  | line :: next :: rest => by
    rw [Pool.Steps.listed, listed_eq (next :: rest), String.intercalate_cons_cons]; intro h; cases h

theorem all_eq (properties : platform_properties) : all_in_quotes properties = Pool.Steps.listed (Platform.linesOf properties) := by
  rw [listed_eq]; rfl

theorem within {words part a b : String} (h : words = a ++ part ++ b) : has_within words part = true :=
  decide_eq_true ⟨a.toList, b.toList, by rw [h]; simp⟩

/-- What is in both of the words for the platform is in what is told. -/
theorem told_within {a : action_answer} (h : is_about_workers a = true) {properties : platform_properties} {part : String}
    (both : (∃ a b, Pool.Steps.noWorkersFor (Platform.linesOf properties) = a ++ part ++ b) ∧
      ∃ a b, Pool.Steps.fitsNowhereFor (Platform.linesOf properties) = a ++ part ++ b) :
    has_within (words_of (told_to_client properties a)) part = true := by
  obtain ⟨⟨a1, b1, h1⟩, a2, b2, h2⟩ := both
  rcases told_words_of h properties with e | e <;> rw [e]
  · exact within h1
  · exact within h2

theorem longer_iff {words : told_words} {count : Nat} : is_longer_than words count = true ↔ count < words.length := decide_eq_true_iff

end WhyNoWorker

public section

#property prop_a_client_is_told_an_answer_in_other_words_at_most by
  intro properties answer
  suffices is_same_but_for_words (told_to_client properties answer) answer = true by
    simp [prop_a_client_is_told_an_answer_in_other_words_at_most, this]
  rw [told_to_client, Pool.Steps.worded_words]
  simp [is_same_but_for_words]

#property prop_answers_that_are_not_about_workers_keep_their_words by
  intro properties answer
  cases h : is_about_workers answer
  · have h' := h
    simp only [is_about_eq, Bool.or_eq_false_iff] at h'
    have : told_to_client properties answer = answer := by
      rw [told_to_client, Pool.Steps.worded_same _ _ h'.1.1 h'.1.2 h'.2]
    simp [prop_answers_that_are_not_about_workers_keep_their_words, CStyle.CCond.isTrue, h, this]
  · simp [prop_answers_that_are_not_about_workers_keep_their_words, CStyle.CCond.isTrue, h]

#property prop_an_answer_about_missing_workers_has_each_platform_property by
  intro properties p answer
  cases h : is_about_workers answer
  · simp [prop_an_answer_about_missing_workers_has_each_platform_property, CStyle.CCond.isTrue, h]
  cases hl : is_longer_than (all_in_quotes properties) SHOWN_OF_PROPERTIES
  · cases hp : is_one_of p properties
    · simp [prop_an_answer_about_missing_workers_has_each_platform_property, CStyle.CCond.isTrue, h, hl, hp]
    · have fits : (Pool.Steps.listed (Platform.linesOf properties)).length ≤ Pool.Steps.maxShown := by
        rw [← all_eq]
        exact Nat.not_lt.mp fun long => absurd (longer_iff.mpr long)
          (by rw [show Pool.Steps.maxShown = SHOWN_OF_PROPERTIES from rfl, hl]; simp)
      have := told_within h (Pool.Steps.words_have_properties properties fits p (by simpa [is_one_of] using hp))
      simp [prop_an_answer_about_missing_workers_has_each_platform_property, CStyle.CCond.isTrue, h, hl, hp, in_quotes, this]
  · simp [prop_an_answer_about_missing_workers_has_each_platform_property, CStyle.CCond.isTrue, h, hl]

#property prop_an_answer_about_missing_workers_marks_properties_that_are_cut by
  intro properties answer
  cases h : is_about_workers answer
  · simp [prop_an_answer_about_missing_workers_marks_properties_that_are_cut, CStyle.CCond.isTrue, h]
  cases hl : is_longer_than (all_in_quotes properties) SHOWN_OF_PROPERTIES
  · simp [prop_an_answer_about_missing_workers_marks_properties_that_are_cut, CStyle.CCond.isTrue, h, hl]
  · have long := longer_iff.mp hl
    have cut : has_within (words_of (told_to_client properties answer))
        (first_of (all_in_quotes properties) SHOWN_OF_PROPERTIES ++ "...") = true := by
      rw [all_eq] at long ⊢
      exact told_within h (Pool.Steps.cut_in_words _ _ "" "" (fun e => by rw [e] at long; simp [Pool.Steps.listed] at long)
        (by simp [Pool.Steps.cut, Nat.not_le.mpr (show Pool.Steps.maxShown < _ from long)]; rfl))
    have : has_cut_within (words_of (told_to_client properties answer)) (all_in_quotes properties) SHOWN_OF_PROPERTIES = true :=
      List.any_eq_true.mpr ⟨SHOWN_OF_PROPERTIES, List.mem_range.mpr (Nat.lt_succ_of_lt long), by simp [cut]⟩
    simp [prop_an_answer_about_missing_workers_marks_properties_that_are_cut, CStyle.CCond.isTrue, h, hl, this]

#property prop_an_answer_about_missing_workers_says_if_there_are_no_properties by
  intro properties answer
  cases h : is_about_workers answer
  · simp [prop_an_answer_about_missing_workers_says_if_there_are_no_properties, CStyle.CCond.isTrue, h]
  cases hn : has_none properties
  · simp [prop_an_answer_about_missing_workers_says_if_there_are_no_properties, CStyle.CCond.isTrue, h, hn]
  · obtain rfl : properties = #[] := by simpa [has_none] using hn
    have : has_within (words_of (told_to_client #[] answer)) WITHOUT_PROPERTIES = true :=
      told_within h Pool.Steps.words_without_properties
    simp [prop_an_answer_about_missing_workers_says_if_there_are_no_properties, CStyle.CCond.isTrue, h, hn, this]

#property prop_an_answer_about_missing_workers_has_at_most_500_characters by
  intro properties answer
  cases h : is_about_workers answer
  · simp [prop_an_answer_about_missing_workers_has_at_most_500_characters, CStyle.CCond.isTrue, h]
  · have : is_longer_than (words_of (told_to_client properties answer)) MOST_WORDS = false := by
      rw [Bool.eq_false_iff, Ne, longer_iff]
      rcases told_words_of h properties with e | e <;> rw [e]
      · exact Nat.not_lt.mpr (Pool.Steps.noWorkersFor_short _)
      · exact Nat.not_lt.mpr (Pool.Steps.fitsNowhereFor_short _)
    simp [prop_an_answer_about_missing_workers_has_at_most_500_characters, CStyle.CCond.isTrue, h, this]
