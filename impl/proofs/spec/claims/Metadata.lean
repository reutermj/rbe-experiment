module

public import spec.claims.Metadata
import all spec.claims.Metadata
import all spec.claims.Metadata.Rules

/-! Proves the properties of `spec.claims.Metadata`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Metadata

public section

namespace Metadata

theorem le_later_left (a b : UInt64) : a ≤ later a b := by
  unfold later
  split
  · assumption
  · exact UInt64.le_refl a

theorem le_later_right (a b : UInt64) : b ≤ later a b := by
  unfold later
  split
  · exact UInt64.le_refl b
  · next h => exact UInt64.le_of_lt (UInt64.not_le.mp h)

theorem later_eq (a b : UInt64) : later a b = b ∨ later a b = a := by
  unfold later
  split <;> simp

theorem earlier_le_right (a b : UInt64) : earlier a b ≤ b := by
  unfold earlier
  split
  · assumption
  · exact UInt64.le_refl b

theorem moment_cases (i : UInt32) (h : i.toNat < 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  simp only [← UInt32.toNat_inj]
  simp
  omega

end Metadata

#property prop_the_times_of_a_result_are_in_order by
  intro queued told i
  simp only [prop_the_times_of_a_result_are_in_order]
  split
  · rfl
  · next h =>
    have h : i.toNat < 8 := by simpa [MOMENTS, UInt32.lt_iff_toNat_lt] using h
    rcases moment_cases i (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd h (by decide)
      | simp [time_at, stamped, moments, ordered, le_later_left, earlier_le_right]

#property prop_a_workers_time_is_its_reading_or_the_time_before by
  intro queued told i
  simp only [prop_a_workers_time_is_its_reading_or_the_time_before]
  split
  · rfl
  · next h =>
    have h : ¬i = 0 ∧ i.toNat < 9 := by simpa [MOMENTS, UInt32.lt_iff_toNat_lt] using h
    rcases moment_cases i h.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h.1
    · simp [time_at, reading_at, stamped, moments, ordered]
    all_goals
      simp [time_at, reading_at, stamped, moments, ordered]
      split
      · next hlt => exact absurd hlt (UInt64.not_lt.mpr (le_later_right _ _))
      · simp only [Id.run_pure, Bool.or_eq_true, beq_iff_eq]
        exact later_eq _ _

#property prop_queued_is_the_earlier_of_the_servers_reading_and_the_workers_first by
  intro queued told
  simp only [prop_queued_is_the_earlier_of_the_servers_reading_and_the_workers_first]
  by_cases h : queued ≤ told.readings.workerStart <;>
    simp [time_at, reading_at, stamped, moments, ordered, earlier, h]

#property prop_the_workers_times_are_its_own by
  intro queued other told i
  simp only [prop_the_workers_times_are_its_own]
  split
  · rfl
  · next h =>
    have h : ¬i = 0 ∧ i.toNat < 9 := by simpa [MOMENTS, UInt32.lt_iff_toNat_lt] using h
    rcases moment_cases i h.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h.1
      | simp [time_at, stamped, moments, ordered]

#witness witness_a_clock_that_was_set_back
#witness witness_a_worker_whose_clock_is_behind

#property prop_a_time_is_a_timestamp by
  intro time
  simp only [prop_a_time_is_a_timestamp]
  have hs : (seconds_of time).toNat = time.toNat / 1000000000 := by simp [seconds_of, seconds]
  have hn : (nanos_of time).toNat = time.toNat % 1000000000 := by simp [nanos_of, nanos]
  have hlt := UInt64.toNat_lt time
  have h1 : ¬seconds_of time > 253402300799 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hs]
    simp
    omega
  have h2 : ¬nanos_of time > 999999999 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hn]
    simp
    omega
  have h3 : seconds_of time * 1000000000 + nanos_of time = time := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_mul, hs, hn]
    simp
    omega
  simp [h1, h2, h3]

#property prop_a_worker_has_the_name_of_its_machine_or_else_of_its_host by
  intro machine host name
  simp only [prop_a_worker_has_the_name_of_its_machine_or_else_of_its_host]
  cases machine with
  | none => simp [CStyle.CCond.isTrue, has_name, is_same_name, name_of_worker, called]
  | some m =>
    by_cases hm : m = name <;>
      simp [CStyle.CCond.isTrue, has_name, is_name, is_same_name, name_of_worker, called, hm]

namespace Metadata

theorem unnamed_bytes : unnamed.utf8ByteSize = 7 := by decide

theorem unnamed_plain : has_no_control_character unnamed = true := by decide

/-- What the claims call a control character is what the rules do. -/
theorem plain_iff (name : String) : has_no_control_character name = name.toList.all (!isControl ·) := by
  unfold has_no_control_character
  congr 1
  funext c
  have a : decide (c.val < 32) = decide (c.val.toNat < 32) := decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have b : decide (127 ≤ c.val) = decide (127 ≤ c.val.toNat) := decide_eq_decide.mpr UInt32.le_iff_toNat_le
  have d : decide (c.val < 160) = decide (c.val.toNat < 160) := decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  simp only [isControl, Char.toNat, a, b, d]
  rw [Bool.eq_iff_iff]
  simp

theorem named_ok (said : String) :
    has_bytes_up_to (named said) 255 = true ∧ has_no_control_character (named said) = true := by
  unfold named
  split
  · next h =>
    refine ⟨?_, by rw [plain_iff]; exact h.2.2⟩
    simp only [has_bytes_up_to, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, h.2.1⟩
  · exact ⟨by simp [has_bytes_up_to, unnamed_bytes], unnamed_plain⟩

theorem named_kept {said : String} (h1 : has_bytes_up_to said 255 = true) (h2 : has_no_control_character said = true) :
    named said = said := by
  simp only [has_bytes_up_to, Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [plain_iff] at h2
  unfold named
  rw [if_pos ⟨h1.1, h1.2, h2⟩]

end Metadata

#property prop_a_name_in_a_result_is_short_and_plain by
  intro queued told
  simp [prop_a_name_in_a_result_is_short_and_plain, CStyle.CCond.isTrue, MAX_WORKER_NAME_BYTES, name_in_result, stamped,
    named_ok]

#property prop_a_short_and_plain_name_of_a_worker_is_kept by
  intro queued told
  simp only [prop_a_short_and_plain_name_of_a_worker_is_kept]
  split
  · rfl
  · next h =>
    have h : has_bytes_up_to told.worker 255 = true ∧ has_no_control_character told.worker = true := by
      simpa [CStyle.CCond.isTrue, MAX_WORKER_NAME_BYTES, name_told] using h
    simp [is_same_name, name_in_result, name_told, stamped, named_kept h.1 h.2]

#witness witness_a_name_is_kept
#witness witness_a_name_with_an_escape_is_not_kept

#property prop_a_clock_reads_what_it_says_or_nothing by
  intro said nanoseconds
  simp only [prop_a_clock_reads_what_it_says_or_nothing]
  cases said with
  | none => simp [CStyle.CCond.isTrue, said_nothing, reading_of, reading]
  | some n =>
    by_cases hn : n < 0
    · have : ¬0 ≤ n := by omega
      simp [CStyle.CCond.isTrue, said_nothing, said_before_1970, reading_of, reading, hn, this]
    · have e1 : (CStyle.CCond.isTrue (said_nothing (some n)) || CStyle.CCond.isTrue (said_before_1970 (some n))) = false := by
        simp [CStyle.CCond.isTrue, said_nothing, said_before_1970, hn]
      simp only [e1, Bool.false_eq_true, dite_false]
      by_cases hs : said_nanoseconds (some n) nanoseconds = true
      · have e2 : (!CStyle.CCond.isTrue (said_nanoseconds (some n) nanoseconds)) = false := by simp [CStyle.CCond.isTrue, hs]
        have h : n = (nanoseconds.toNat : Int) := by simpa [said_nanoseconds] using hs
        have := UInt64.toNat_lt nanoseconds
        have h0 : (0 : Int) ≤ n := by omega
        have hlt : n < 18446744073709551616 := by omega
        have hr : reading (some n) = nanoseconds := by
          simp only [reading, h0, hlt, and_self, if_true]
          subst h
          simp
        simp [e2, reading_of, hr]
      · have hs : said_nanoseconds (some n) nanoseconds = false := by simpa using hs
        simp [CStyle.CCond.isTrue, hs]

#property prop_a_worker_tells_of_commands_that_exited_or_were_stopped by
  intro how
  cases how <;> simp [prop_a_worker_tells_of_commands_that_exited_or_were_stopped, finished_as, tells_of_its_run, Finished.tells,
    EXITED, TIMED_OUT, STOPPED]

#property prop_each_way_in_which_a_command_finishes_has_its_status by
  intro how
  cases how <;> simp [prop_each_way_in_which_a_command_finishes_has_its_status, finished_as,
    status_it_ends_with, Finished.status, EXITED, TIMED_OUT, STOPPED,
    CStyle.CCond.isTrue]

#property prop_a_result_that_tells_of_a_run_by_itself_is_refused by
  intro queued h
  obtain ⟨own, ran⟩ := h
  cases own <;> cases ran <;>
    simp [prop_a_result_that_tells_of_a_run_by_itself_is_refused, is_not_believed, says_something_itself, made]

#property prop_a_result_tells_of_its_run_if_a_run_is_told by
  intro queued h
  obtain ⟨own, ran⟩ := h
  cases own <;> cases ran <;>
    simp [prop_a_result_tells_of_its_run_if_a_run_is_told, CStyle.CCond.isTrue, stamps_result,
      says_something_itself, tells_of_run, made]

#property prop_a_result_tells_what_is_made_of_the_run_told by
  intro queued h told
  obtain ⟨own, ran⟩ := h
  cases own <;> cases ran <;>
    simp [prop_a_result_tells_what_is_made_of_the_run_told, CStyle.CCond.isTrue, stamps_result, stamps_result_with,
      tells_of, made] <;>
    (split <;> simp_all)

#witness witness_a_run_that_is_told_is_in_the_result
