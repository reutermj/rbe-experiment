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

theorem later_of_le {a b : UInt64} (h : a ≤ b) : later a b = b := by simp [later, h]

theorem earlier_of_le {a b : UInt64} (h : a ≤ b) : earlier a b = a := by simp [earlier, h]

theorem earlier_le_right (a b : UInt64) : earlier a b ≤ b := by
  unfold earlier
  split
  · assumption
  · exact UInt64.le_refl b

theorem earlier_eq (a b : UInt64) : earlier a b = a ∨ earlier a b = b := by
  unfold earlier
  split <;> simp

theorem moment_cases (i : UInt32) (h : i.toNat < 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  simp only [← UInt32.toNat_inj]
  simp
  omega

end Metadata

#property prop_the_times_are_in_order by
  intro queued told i
  simp only [prop_the_times_are_in_order]
  split
  · rfl
  · next h =>
    have h : i.toNat < 8 := by simpa [MOMENTS, UInt32.lt_iff_toNat_lt] using h
    rcases moment_cases i (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd h (by decide)
      | simp [time_at, stamped, moments, ordered, le_later_left, earlier_le_right]

#property prop_readings_in_order_are_the_times by
  intro queued told i
  simp only [prop_readings_in_order_are_the_times]
  split
  · rfl
  · next h =>
    have h : i.toNat < 9 ∧ readings_are_in_order queued told = true := by
      simpa [CStyle.CCond.isTrue, MOMENTS, UInt32.lt_iff_toNat_lt] using h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :
        queued ≤ told.readings.workerStart ∧ told.readings.workerStart ≤ told.readings.fetchStart
        ∧ told.readings.fetchStart ≤ told.readings.fetchEnd ∧ told.readings.fetchEnd ≤ told.readings.executionStart
        ∧ told.readings.executionStart ≤ told.readings.executionEnd ∧ told.readings.executionEnd ≤ told.readings.uploadStart
        ∧ told.readings.uploadStart ≤ told.readings.uploadEnd ∧ told.readings.uploadEnd ≤ told.readings.workerCompleted := by
      simpa [readings_are_in_order, moments, and_assoc] using h.2
    rcases moment_cases i h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [time_at, reading_at, stamped, moments, ordered, later_of_le, earlier_of_le, h1, h2, h3, h4, h5, h6, h7, h8]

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

#property prop_queued_is_the_servers_reading_or_the_workers_first by
  intro queued told
  simp only [prop_queued_is_the_servers_reading_or_the_workers_first]
  rcases earlier_eq queued told.readings.workerStart with h | h <;> simp [time_at, stamped, moments, ordered, h]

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
  | none => simp [CStyle.CCond.isTrue, has_a_name, same_name, name_of_worker, called]
  | some m =>
    by_cases hm : m = name <;>
      simp [CStyle.CCond.isTrue, has_a_name, is_the_name, same_name, name_of_worker, called, hm]

namespace Metadata

theorem unnamed_bytes : unnamed.utf8ByteSize = 7 := by decide

theorem named_within (said : String) : has_bytes_up_to (named said) 255 = true := by
  unfold named
  split
  · next h => simpa [has_bytes_up_to, maxName] using h
  · simp [has_bytes_up_to, unnamed_bytes]

end Metadata

#property prop_a_name_has_1_to_255_bytes by
  intro queued told
  simp [prop_a_name_has_1_to_255_bytes, name_in_result, stamped, named_within]

#property prop_a_name_within_the_limit_is_kept by
  intro queued told
  simp only [prop_a_name_within_the_limit_is_kept]
  split
  · rfl
  · next h =>
    have h : has_bytes_up_to told.worker 255 = true := by simpa [CStyle.CCond.isTrue, name_told] using h
    simp only [has_bytes_up_to, Bool.and_eq_true, decide_eq_true_eq] at h
    have h : 1 ≤ told.worker.utf8ByteSize ∧ told.worker.utf8ByteSize ≤ 255 := h
    have hn : named told.worker = told.worker := by
      unfold named
      rw [if_pos (by simpa [maxName] using h)]
    simp [same_name, name_in_result, name_told, stamped, hn]

#witness witness_a_name_is_kept
