module

public import impl.Shards
public import spec.model.cluster.Cas

/-! Asking several shards comes to asking one. -/

@[expose] public section

namespace Shards

theorem merge_answers (n : Nat) (hn : 0 < n) (has : Digest → Bool) (digests : List Digest) (answers : Array (List Bool))
    (hs : answers.size = n) (h : ∀ i (hi : i < answers.size), answers[i] = (split n digests i).map has) :
    merge n digests answers = digests.map has := by
  induction digests generalizing answers with
  | nil => rfl
  | cons d digests ih =>
    have hi : shardOf n d < answers.size := by rw [hs]; exact Nat.mod_lt _ hn
    have hd : answers[shardOf n d]? = some (has d :: (split n digests (shardOf n d)).map has) := by
      rw [Array.getElem?_eq_getElem hi, h _ hi]; simp [split]
    simp only [merge, hd, List.map_cons, List.cons.injEq, true_and]
    refine ih _ (by simpa using hs) fun i hi' => ?_
    have hi' : i < answers.size := by simpa using hi'
    rw [Array.getElem_setIfInBounds hi']
    split
    · rename_i he; rw [he]
    · rename_i he
      rw [h i hi']; simp [split, he]

theorem merge_none (n : Nat) (digests : List Digest) : merge n digests #[] = digests.map fun _ => false := by
  induction digests with
  | nil => rfl
  | cons d digests ih => simp [merge, ih]

/-- Each shard has what `shards` says, and is asked about its own digests: then each digest has the answer of its own shard. -/
theorem merge_split (shards : Array (Digest → Bool)) (digests : List Digest) :
    merge shards.size digests (shards.mapIdx fun i has => (split shards.size digests i).map has) =
      digests.map fun d => shards[shardOf shards.size d]?.any (· d) := by
  by_cases hn : shards.size = 0
  · have : shards = #[] := Array.eq_empty_of_size_eq_zero hn
    subst this
    simpa using merge_none 0 digests
  · refine merge_answers _ (Nat.pos_of_ne_zero hn) _ digests _ (by simp) fun i hi => ?_
    have hi : i < shards.size := by simpa using hi
    rw [Array.getElem_mapIdx]
    refine List.map_congr_left fun d hd => ?_
    have : shardOf shards.size d = i := by simpa [split] using (List.mem_filter.mp hd).2
    simp [this, hi]

theorem shardOf_eq (d : Digest) : shardOf NUM_SHARDS.toNat d = (shard_of d).toNat := by
  obtain ⟨⟨⟨w0, w1, w2, w3⟩, wf⟩, size⟩ := d
  simp [shardOf, shard_of, hash, NUM_SHARDS, CStyle.CValue.read, CStyle.CStorage.readBits, CStyle.getWordBits,
    CStyle.Words.get, CStyle.elemOffset]
  have h : UInt32.toNat (CStyle.CCast.cast (CStyle.CBitField.ofBits 8 (w0 &&& CStyle.lowBits 8) : uint8_t)) =
      w0.toNat % 256 := by
    show (w0 &&& CStyle.lowBits 8).toUInt8.toUInt32.toNat = _
    rw [show CStyle.lowBits 8 = 255 from by decide]
    simp
    omega
  omega

end Shards
