module

public import CStyle
public import spec.external.bazel.Capabilities

/-! Proves the properties of `spec.external.bazel.Capabilities`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

theorem bazel_supported_iff (major : uint32_t) :
    bazel_supported major = true ↔ major = 9 ∨ major = 10 := by
  simp [bazel_supported]

/-- A property that holds for each version we support, and says nothing of others, holds. -/
theorem for_bazel {p : uint32_t → Bool} (h : ∀ major, bazel_supported major = false → p major =
true)     (h9 : p 9 = true) (h10 : p 10 = true) (major : uint32_t) : p major = true := by
  by_cases hs : bazel_supported major = true
  · rcases (bazel_supported_iff major).mp hs with rfl | rfl <;> assumption
  · exact h major (by simpa using hs)

#property prop_bazel_shares_a_version by
  intro e
  cases e <;> exact for_bazel (fun m h => by simp [prop_bazel_shares_a_version, h]) (by decide) (by decide)

#property prop_bazel_uses_output_paths by
  intro e
  cases e <;> exact for_bazel (fun m h => by simp [prop_bazel_uses_output_paths, h]) (by decide) (by decide)

#property prop_bazel_finds_its_digest_function by intro e; cases e <;> c_eval
#property prop_bazel_may_upload_results by intro e; cases e <;> decide
#property prop_bazel_may_execute by c_eval
#property prop_bazel_may_upload_absolute_symlinks by intro e; cases e <;> decide

/-- `semver_at_least`, in whole numbers. -/
theorem semver_iff (a b : SemVer) : semver_at_least a b = true ↔
    b.major.toInt < a.major.toInt ∨ b.major.toInt = a.major.toInt ∧ (b.minor.toInt < a.minor.toInt ∨
      b.minor.toInt = a.minor.toInt ∧ b.patch.toInt ≤ a.patch.toInt) := by
  by_cases h1 : a.major = b.major <;> by_cases h2 : a.minor = b.minor <;>
    simp [semver_at_least, h1, h2, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le] <;>
    simp only [← Int32.toInt_inj] at h1 h2 <;> omega

theorem bazel_both_speak_iff (c : bazel_client) (s : ServerCapabilities) (v : SemVer) :
    bazel_both_speak c s v = true ↔ (semver_at_least v c.low = true ∧ semver_at_least c.high v = true) ∧
      semver_at_least v s.low_api_version = true ∧ semver_at_least s.high_api_version v = true := by
  cases h1 : semver_at_least v c.low <;> cases h2 : semver_at_least c.high v <;>
    cases h3 : semver_at_least v s.low_api_version <;> simp [bazel_both_speak, h1, h2, h3]

theorem bazel_common_version_eq (c : bazel_client) (s : ServerCapabilities) (x : SemVer) :
    bazel_common_version c s x =
      let low := if semver_at_least c.low s.low_api_version then c.low else s.low_api_version
      let high := if semver_at_least c.high s.high_api_version then s.high_api_version else c.high
      if semver_at_least high low then (true, high) else (false, x) := by
  cases h1 : semver_at_least c.low s.low_api_version <;>
    cases h2 : semver_at_least c.high s.high_api_version <;>
    simp only [bazel_common_version, h1, h2] <;> simp <;> split <;> simp_all

/-- What `bazel_common_version` finds, both speak, and it is the highest such version. -/
theorem common_is_highest (c : bazel_client) (s : ServerCapabilities) (x v : SemVer) :
    let r := bazel_common_version c s x
    (r.1 = true → bazel_both_speak c s r.2 = true) ∧
      (bazel_both_speak c s v = true → r.1 = true ∧ semver_at_least r.2 v = true) := by
  simp only [bazel_common_version_eq, bazel_both_speak_iff]
  split <;> split <;> split <;> rename_i h1 h2 h3 <;> simp only [semver_iff] at * <;>
    simp only [Bool.false_eq_true, false_implies, true_implies, true_and, false_and] <;> omega

#property prop_bazel_common_version_is_the_highest by
  intro client server v
  have h := common_is_highest client server default v
  simp only [prop_bazel_common_version_is_the_highest] at h ⊢
  generalize bazel_common_version client server default = r at h
  cases h1 : r.1 <;> cases h2 : bazel_both_speak client server v <;> simp_all

#witness witness_bazel_agrees_on_a_version_or_not

#witness witness_bazel_9_and_10_are_supported

#property prop_bazel_both_speak_checks_every_end by
  intro c s v
  cases h1 : semver_at_least v c.low <;> cases h2 : semver_at_least c.high v <;>
    cases h3 : semver_at_least v s.low_api_version <;>
    simp [prop_bazel_both_speak_checks_every_end, bazel_both_speak, h1, h2, h3]

#pins bazel_both_speak from prop_bazel_both_speak_checks_every_end by
  intro g h c s v
  have h := h c s v
  cases h1 : semver_at_least v c.low <;> cases h2 : semver_at_least c.high v <;>
    cases h3 : semver_at_least v s.low_api_version <;>
    simpa [prop_bazel_both_speak_checks_every_end, bazel_both_speak, h1, h2, h3] using h
