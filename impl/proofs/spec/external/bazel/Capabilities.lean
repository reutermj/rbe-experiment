module

public import CStyle
public import spec.external.bazel.Capabilities
public import spec.model.service.Capabilities
public import impl.proofs.Rules
public meta import impl.proofs.Rules

/-! Proves the properties of `spec.external.bazel.Capabilities`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

theorem bazel_supported_iff (major : uint32_t) :
    Bazel.is_supported major = true ↔ major = 9 ∨ major = 10 := by
  simp [Bazel.is_supported]

/-- A property that holds for each version we support, and says nothing of others, holds. -/
theorem for_bazel {p : uint32_t → Bool} (h : ∀ major, Bazel.is_supported major = false → p major = true)
    (h9 : p 9 = true) (h10 : p 10 = true) (major : uint32_t) : p major = true := by
  by_cases hs : Bazel.is_supported major = true
  · rcases (bazel_supported_iff major).mp hs with rfl | rfl <;> assumption
  · exact h major (by simpa using hs)

#property prop_bazel_shares_a_version of GetCapabilities by
  intro e
  cases e <;> exact for_bazel (fun m h => by simp [prop_bazel_shares_a_version, h]) (by decide) (by decide)

#property prop_bazel_uses_output_paths of GetCapabilities by
  intro e
  cases e <;> exact for_bazel (fun m h => by simp [prop_bazel_uses_output_paths, h]) (by decide) (by decide)

#property prop_bazel_finds_its_digest_function of GetCapabilities by intro e; cases e <;> c_eval
#property prop_bazel_may_upload_results of GetCapabilities by intro e; cases e <;> decide
#property prop_bazel_may_execute of GetCapabilities by intro e; cases e <;> c_eval
#property prop_bazel_may_upload_absolute_symlinks of GetCapabilities by intro e; cases e <;> decide

/-- `SemVer.is_at_least`, in whole numbers. -/
theorem semver_iff (a b : SemVer) : SemVer.is_at_least a b = true ↔
    b.major.toInt < a.major.toInt ∨ b.major.toInt = a.major.toInt ∧ (b.minor.toInt < a.minor.toInt ∨
      b.minor.toInt = a.minor.toInt ∧ b.patch.toInt ≤ a.patch.toInt) := by
  by_cases h1 : a.major = b.major <;> by_cases h2 : a.minor = b.minor <;>
    simp [SemVer.is_at_least, h1, h2, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le] <;>
    simp only [← Int32.toInt_inj] at h1 h2 <;> omega

theorem bazel_both_speak_iff (c : bazel_client) (s : ServerCapabilities) (v : SemVer) :
    Bazel.both_speak c s v = true ↔ (SemVer.is_at_least v c.low = true ∧ SemVer.is_at_least c.high v = true) ∧
      SemVer.is_at_least v s.low_api_version = true ∧ SemVer.is_at_least s.high_api_version v = true := by
  cases h1 : SemVer.is_at_least v c.low <;> cases h2 : SemVer.is_at_least c.high v <;>
    cases h3 : SemVer.is_at_least v s.low_api_version <;> simp [Bazel.both_speak, h1, h2, h3]

theorem bazel_common_version_eq (c : bazel_client) (s : ServerCapabilities) (x : SemVer) :
    Bazel.common_version c s x =
      let low := if SemVer.is_at_least c.low s.low_api_version then c.low else s.low_api_version
      let high := if SemVer.is_at_least c.high s.high_api_version then s.high_api_version else c.high
      if SemVer.is_at_least high low then (true, high) else (false, x) := by
  cases h1 : SemVer.is_at_least c.low s.low_api_version <;>
    cases h2 : SemVer.is_at_least c.high s.high_api_version <;>
    simp only [Bazel.common_version, h1, h2] <;> simp <;> split <;> simp_all

/-- What `Bazel.common_version` finds, both speak, and it is the highest such version. -/
theorem common_is_highest (c : bazel_client) (s : ServerCapabilities) (x v : SemVer) :
    let r := Bazel.common_version c s x
    (r.1 = true → Bazel.both_speak c s r.2 = true) ∧
      (Bazel.both_speak c s v = true → r.1 = true ∧ SemVer.is_at_least r.2 v = true) := by
  simp only [bazel_common_version_eq, bazel_both_speak_iff]
  split <;> split <;> split <;> rename_i h1 h2 h3 <;> simp only [semver_iff] at * <;>
    simp only [Bool.false_eq_true, false_implies, true_implies, true_and, false_and] <;> omega

#property prop_bazel_common_version_is_spoken_by_both by
  intro client server
  have h := (common_is_highest client server default default).1
  simp only [prop_bazel_common_version_is_spoken_by_both] at h ⊢
  generalize Bazel.common_version client server default = r at h
  cases h1 : r.1 <;> simp_all

#property prop_bazel_common_version_is_the_highest by
  intro client server v
  have h := (common_is_highest client server default v).2
  simp only [prop_bazel_common_version_is_the_highest] at h ⊢
  generalize Bazel.common_version client server default = r at h
  cases h2 : Bazel.both_speak client server v <;> simp_all

#witness witness_bazel_agrees_on_a_version_or_not

#witness witness_bazel_9_and_10_are_supported
