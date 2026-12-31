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

theorem merge_split (n : Nat) (hn : 0 < n) (digests : List Digest) (has : Digest → Bool) :
    merge n digests ((Array.range n).map fun shard => (split n digests shard).map has) = digests.map has :=
  merge_answers n hn has digests _ (by simp) fun i hi => by simp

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
