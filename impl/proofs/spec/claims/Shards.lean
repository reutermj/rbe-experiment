module

public import spec.claims.Shards
public import impl.proofs.Shards
public import impl.proofs.ActionCache
import all impl.Messages
import all spec.claims.Shards

/-! Proves the properties of `spec.claims.Shards`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Shards

public section

namespace Shards

theorem said_eq (shards : blobs_of_shards) (digests : digests_asked) :
    said_by_shards shards digests = digests.map fun d => is_of_no_bytes d || is_on_its_shard shards d := by
  show withEmpty digests (asked_of_all shards (digests.filter (· != Store.emptyDigest))) = _
  rw [asked_of_all, merge_split, ← ActionCache.withEmpty_filter (fun d => is_of_no_bytes d || is_on_its_shard shards d)
    (by simp [is_of_no_bytes])]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  have : is_of_no_bytes d = false := by simpa [is_of_no_bytes] using (List.mem_filter.mp hd).2
  rw [this, Bool.false_or, is_on_its_shard]

/-- The digest at a place has no answer left, whatever those before it took. -/
theorem merge_without (n : Nat) (digests : List Digest) (said : Array (List Bool)) (i : Nat) (d : Digest) (hd : digests[i]? = some d)
    (h : (said[shardOf n d]?.getD []).length ≤ (digests.take i).countP fun e => shardOf n e == shardOf n d) :
    (merge n digests said)[i]? = some false := by
  induction digests generalizing said i with
  | nil => simp at hd
  | cons e digests ih =>
    cases i with
    | zero =>
      obtain rfl : e = d := by simpa using hd
      have h : said[shardOf n e]?.getD [] = [] := by simpa using h
      simp only [merge]
      split
      · next ha => rw [ha] at h; simp at h
      · rfl
    | succ i =>
      have hd : digests[i]? = some d := by simpa using hd
      rw [List.take_succ_cons, List.countP_cons] at h
      simp only [merge]
      split
      · next a rest ha =>
        rw [List.getElem?_cons_succ]
        refine ih _ i hd ?_
        rw [Array.getElem?_setIfInBounds]
        by_cases he : shardOf n e = shardOf n d
        · have hs : shardOf n e < said.size := (Array.getElem?_eq_some_iff.mp ha).1
          rw [he] at ha hs
          simp only [he, ha, beq_self_eq_true, if_true, Option.getD_some, List.length_cons] at h
          simp only [he, hs, if_true, Option.getD_some]
          omega
        · have : (shardOf n e == shardOf n d) = false := by simpa using he
          simp only [this, Bool.false_eq_true, if_false, Nat.add_zero] at h
          simpa only [he, if_false] using h
      · next ha =>
        rw [List.getElem?_cons_succ]
        refine ih _ i hd ?_
        by_cases he : shardOf n e = shardOf n d
        · have : said[shardOf n d]?.getD [] = [] := by
            rw [he] at ha
            cases hc : said[shardOf n d]? with
            | none => rfl
            | some l => cases l with
              | nil => rfl
              | cons a rest => exact absurd hc (ha a rest)
          rw [this]; exact Nat.zero_le _
        · have : (shardOf n e == shardOf n d) = false := by simpa using he
          simpa only [this, Bool.false_eq_true, if_false, Nat.add_zero] using h

end Shards

#property prop_a_blob_is_there_if_its_own_shard_has_it by
  intro shards digests i d
  simp only [prop_a_blob_is_there_if_its_own_shard_has_it, said_eq]
  by_cases h : digests[i]? = some d <;> cases h1 : is_of_no_bytes d <;> cases h2 : is_on_its_shard shards d <;>
    simp [CStyle.CCond.isTrue, is_asked_at, says_there, says_missing, h, h1, h2]

#property prop_shards_say_one_thing_for_each_digest by
  intro shards digests
  simp [prop_shards_say_one_thing_for_each_digest, CStyle.CCond.isTrue, has_one_for_each, said_eq]

#property prop_a_digest_belongs_to_the_shard_of_the_models by
  intro d
  simp [prop_a_digest_belongs_to_the_shard_of_the_models, CStyle.CCond.isTrue, is_of_shard, shardOf_eq]

#property prop_a_blob_without_an_answer_is_missing by
  intro said digests i
  cases h : has_no_answer said digests i
  · simp [prop_a_blob_without_an_answer_is_missing, CStyle.CCond.isTrue, h]
  · cases hd : digests[i]? with
    | none => simp [has_no_answer, hd] at h
    | some d =>
    have hn := h
    simp only [has_no_answer, hd, Option.any_some] at hn
    have := merge_without said.size digests said i _ hd (of_decide_eq_true hn)
    simp [prop_a_blob_without_an_answer_is_missing, CStyle.CCond.isTrue, h, says_missing, put_together, this]

#property prop_a_digest_belongs_to_one_of_the_shards by
  intro d n
  by_cases hn : n = 0
  · simp [prop_a_digest_belongs_to_one_of_the_shards, CStyle.CCond.isTrue, hn]
  · have : 0 < n.toNat := Nat.pos_of_ne_zero fun h => hn (UInt32.toNat_inj.mp h)
    simp [prop_a_digest_belongs_to_one_of_the_shards, CStyle.CCond.isTrue, is_of_some_shard, shardOf, Nat.mod_lt _ this]

#property prop_each_shard_has_some_digests by
  intro n shard
  by_cases h : n ≤ shard
  · simp [prop_each_shard_has_some_digests, CStyle.CCond.isTrue, h]
  · have hlt : shard.toNat < n.toNat := Nat.not_le.mp fun hle => h (UInt32.le_iff_toNat_le.mpr hle)
    have hd : shardOf n.toNat (digest_numbered (shard.toNat * 256 ^ 0)) = shard.toNat := by
      rw [Nat.pow_zero, Nat.mul_one]
      show shard.toNat.toUInt64.toNat % n.toNat = _
      have := n.toNat_lt
      rw [show shard.toNat.toUInt64.toNat = shard.toNat from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    have : has_some_digest n shard = true := List.any_eq_true.mpr ⟨shard.toNat, List.mem_range.mpr (by omega),
      List.any_eq_true.mpr ⟨0, List.mem_range.mpr (by decide), beq_iff_eq.mpr hd⟩⟩
    simp [prop_each_shard_has_some_digests, CStyle.CCond.isTrue, this]
