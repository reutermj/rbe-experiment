module

public import impl.Sha256
public import impl.proofs.asm.Sha256
import all spec.model.service.Sha256

/-! Proof that `Sha256.Stream` computes `sha256`. The spec works on natural numbers and lists, kept below `2 ^ 32` by masks; each lemma
takes one of its functions to ours. -/

public section

namespace Sha256

open Sha2

theorem and_mask (n : Nat) : n &&& 0xffffffff = n % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod n 32

theorem mask_mod_or (a b : Nat) : (a ||| b) % 2 ^ 32 = a % 2 ^ 32 ||| b % 2 ^ 32 := by
  simp only [← and_mask, Nat.and_or_distrib_right]

theorem rotr_toNat (x n m : UInt32) (hn : n.toNat < 32) (hm : m.toNat < 32) :
    (rotr x n m).toNat = (x.toNat >>> n.toNat ||| x.toNat <<< m.toNat) &&& 0xffffffff := by
  rw [and_mask, mask_mod_or]
  have : x.toNat >>> n.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.toNat_lt
  simp [rotr, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt this]

@[expose] def Words.list (w : Words) : List UInt32 :=
  [w.w0, w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8, w.w9, w.w10, w.w11, w.w12, w.w13, w.w14,
    w.w15]

@[expose] def State.list (s : State) : List UInt32 := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

@[expose] def nats (l : List UInt32) : List Nat := l.map UInt32.toNat

/-- The spec's rounds, from our state. -/
@[expose] def specRounds (s : State) (ks ws : List Nat) : List Nat :=
  sha256Rounds s.a.toNat s.b.toNat s.c.toNat s.d.toNat s.e.toNat s.f.toNat s.g.toNat s.h.toNat ks ws

theorem specRounds_cons (s : State) (k w : UInt32) (ks ws : List Nat) :
    specRounds s (k.toNat :: ks) (w.toNat :: ws) = specRounds (round s k w) ks ws := by
  have r (x n m : UInt32) (hn : n.toNat < 32) (hm : m.toNat < 32) := (rotr_toNat x n m hn hm).symm
  have h6 := r s.e 6 26 (by decide) (by decide)
  have h11 := r s.e 11 21 (by decide) (by decide)
  have h25 := r s.e 25 7 (by decide) (by decide)
  have h2 := r s.a 2 30 (by decide) (by decide)
  have h13 := r s.a 13 19 (by decide) (by decide)
  have h22 := r s.a 22 10 (by decide) (by decide)
  simp only [UInt32.reduceToNat] at h6 h11 h25 h2 h13 h22
  simp only [specRounds, sha256Rounds, h6, h11, h25, h2, h13, h22]
  congr 1 <;>
    simp only [round, UInt32.toNat_add, UInt32.toNat_xor, UInt32.toNat_and, and_mask,
      UInt32.reduceToNat] <;> omega

theorem specRounds_rounds (s : State) (k w : Words) (ks ws : List Nat) :
    specRounds s (nats k.list ++ ks) (nats w.list ++ ws) = specRounds (rounds s k w) ks ws := by
  simp only [nats, Words.list, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    specRounds_cons]
  rfl

theorem scheduleRev_cons (n : Nat) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 : UInt32)
    (rest : List Nat) :
    sha256ScheduleRev (n + 1) (w1.toNat :: w2.toNat :: w3.toNat :: w4.toNat :: w5.toNat ::
      w6.toNat :: w7.toNat :: w8.toNat :: w9.toNat :: w10.toNat :: w11.toNat :: w12.toNat ::
      w13.toNat :: w14.toNat :: w15.toNat :: w16.toNat :: rest) =
    sha256ScheduleRev n ((nextWord w16 w15 w7 w2).toNat :: w1.toNat :: w2.toNat :: w3.toNat ::
      w4.toNat :: w5.toNat :: w6.toNat :: w7.toNat :: w8.toNat :: w9.toNat :: w10.toNat ::
      w11.toNat :: w12.toNat :: w13.toNat :: w14.toNat :: w15.toNat :: w16.toNat :: rest) := by
  have r (x n m : UInt32) (hn : n.toNat < 32) (hm : m.toNat < 32) := (rotr_toNat x n m hn hm).symm
  have h7 := r w15 7 25 (by decide) (by decide)
  have h18 := r w15 18 14 (by decide) (by decide)
  have h17 := r w2 17 15 (by decide) (by decide)
  have h19 := r w2 19 13 (by decide) (by decide)
  simp only [UInt32.reduceToNat] at h7 h18 h17 h19
  rw [sha256ScheduleRev]
  simp only [h7, h18, h17, h19]
  congr 2
  simp only [nextWord, UInt32.toNat_add, UInt32.toNat_xor, and_mask, UInt32.toNat_shiftRight,
    UInt32.reduceToNat, Nat.reduceMod]
  omega

theorem scheduleRev_words (n : Nat) (w : Words) (rest : List Nat) :
    sha256ScheduleRev (n + 16) (nats w.list.reverse ++ rest) =
      sha256ScheduleRev n (nats (nextWords w).list.reverse ++ (nats w.list.reverse ++ rest)) := by
  simp only [nats, Words.list, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  rw [show n + 16 = n + 15 + 1 from rfl]
  iterate 16 rw [scheduleRev_cons]
  rfl

theorem kNat_eq : sha256KNat = nats k0.list ++ (nats k1.list ++ (nats k2.list ++ (nats k3.list ++ []))) := by
  decide +kernel

theorem schedule_eq (w : Words) :
    sha256ScheduleRev 48 (nats w.list.reverse) =
      nats w.list ++ (nats (nextWords w).list ++ (nats (nextWords (nextWords w)).list ++
        (nats (nextWords (nextWords (nextWords w))).list ++ []))) := by
  have h := scheduleRev_words 32 w []
  rw [List.append_nil] at h
  rw [h, scheduleRev_words 16, scheduleRev_words 0, sha256ScheduleRev]
  simp [nats, List.map_reverse]

theorem compress_eq (s : State) (w : Words) :
    sha256CompressNat (nats s.list) (nats w.list.reverse) = nats (compress s w).list := by
  have h : specRounds s sha256KNat (sha256ScheduleRev 48 (nats w.list.reverse)) =
      nats (rounds (rounds (rounds (rounds s k0 w) k1 (nextWords w)) k2 (nextWords (nextWords w))) k3
        (nextWords (nextWords (nextWords w)))).list := by
    rw [schedule_eq, kNat_eq]
    simp only [specRounds_rounds]
    simp [specRounds, sha256Rounds, nats, State.list]
  simp only [specRounds] at h
  simp only [nats, State.list, List.map_cons, List.map_nil, sha256CompressNat] at h ⊢
  rw [h]
  simp only [and_mask, ← UInt32.toNat_add]
  rfl

/-- A list of bytes, as the spec has them. -/
@[expose] def fins (l : List UInt8) : List Byte := l.map UInt8.toFin

/-- The block a list starts with. -/
@[expose] def listLoad (l : List UInt8) : Words :=
  let at' (k : Nat) : UInt8 := l[k]?.getD 0
  ⟨word (at' 0) (at' 1) (at' 2) (at' 3), word (at' 4) (at' 5) (at' 6) (at' 7),
   word (at' 8) (at' 9) (at' 10) (at' 11), word (at' 12) (at' 13) (at' 14) (at' 15),
   word (at' 16) (at' 17) (at' 18) (at' 19), word (at' 20) (at' 21) (at' 22) (at' 23),
   word (at' 24) (at' 25) (at' 26) (at' 27), word (at' 28) (at' 29) (at' 30) (at' 31),
   word (at' 32) (at' 33) (at' 34) (at' 35), word (at' 36) (at' 37) (at' 38) (at' 39),
   word (at' 40) (at' 41) (at' 42) (at' 43), word (at' 44) (at' 45) (at' 46) (at' 47),
   word (at' 48) (at' 49) (at' 50) (at' 51), word (at' 52) (at' 53) (at' 54) (at' 55),
   word (at' 56) (at' 57) (at' 58) (at' 59), word (at' 60) (at' 61) (at' 62) (at' 63)⟩

theorem size_eq (data : ByteArray) : data.size = data.data.toList.length := rfl

theorem fins_ofFin (l : List UInt8) : (fins l).map UInt8.ofFin = l := by
  simp [fins, Function.comp_def]

theorem load_eq (data : ByteArray) (i : Nat) : load data i = listLoad (data.data.toList.drop i) := by
  simp [load, listLoad, List.getElem?_drop]

theorem takeWords_cons (l : List UInt8) (n i : Nat) (acc : List Nat) (h : i + 4 ≤ l.length) :
    takeWords32Rev (n + 1) (fins (l.drop i)) acc =
      takeWords32Rev n (fins (l.drop (i + 4)))
        ((word (l[i]?.getD 0) (l[i + 1]?.getD 0) (l[i + 2]?.getD 0) (l[i + 3]?.getD 0)).toNat :: acc) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := i + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 1 + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 1 + 1 + 1) (by omega)]
  simp only [fins, List.map_cons, takeWords32Rev, Asm.word_toNat]
  simp [show i < l.length by omega, show i + 1 < l.length by omega, show i + 2 < l.length by omega,
    show i + 3 < l.length by omega]

theorem takeWords_block (l : List UInt8) (h : 64 ≤ l.length) :
    takeWords32Rev 16 (fins l) [] = (nats (listLoad l).list.reverse, fins (l.drop 64)) := by
  have step := fun n i acc h => takeWords_cons l n i acc h
  have h0 : fins l = fins (l.drop 0) := by simp
  rw [h0, step 15 0 _ (by omega), step 14 4 _ (by omega), step 13 8 _ (by omega),
    step 12 12 _ (by omega), step 11 16 _ (by omega), step 10 20 _ (by omega),
    step 9 24 _ (by omega), step 8 28 _ (by omega), step 7 32 _ (by omega),
    step 6 36 _ (by omega), step 5 40 _ (by omega), step 4 44 _ (by omega),
    step 3 48 _ (by omega), step 2 52 _ (by omega), step 1 56 _ (by omega),
    step 0 60 _ (by omega), takeWords32Rev]
  rfl

/-- `blocks`, on a list. -/
@[expose] def listBlocks : Nat → List UInt8 → State → State
  | 0, _, s => s
  | n + 1, l, s => listBlocks n (l.drop 64) (compress s (listLoad l))

theorem blocks_eq (data : ByteArray) (n i : Nat) (s : State) :
    blocks data n i s = listBlocks n (data.data.toList.drop i) s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [blocks, ih, load_eq, listBlocks, List.drop_drop]

theorem listBlocks_spec (n : Nat) (l : List UInt8) (s : State) (h : 64 * n ≤ l.length) :
    sha256BlocksLoop n (nats s.list) (fins l) = nats (listBlocks n l s).list := by
  induction n generalizing l s with
  | zero => rfl
  | succ n ih =>
    rw [sha256BlocksLoop, takeWords_block l (by omega)]
    simp only [compress_eq]
    rw [ih _ _ (by simp; omega), listBlocks]

theorem listLoad_append (l r : List UInt8) (h : 64 ≤ l.length) : listLoad (l ++ r) = listLoad l := by
  have (k : Nat) (hk : k < 64) : (l ++ r)[k]? = l[k]? := List.getElem?_append_left (by omega)
  simp [listLoad, this]

theorem listBlocks_append (n m : Nat) (l r : List UInt8) (s : State) (h : l.length = 64 * n) :
    listBlocks (n + m) (l ++ r) s = listBlocks m r (listBlocks n l s) := by
  induction n generalizing l s with
  | zero => simp [List.length_eq_zero_iff.mp h, listBlocks]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega, listBlocks, listLoad_append _ _ (by omega),
      List.drop_append_of_le_length (by omega), ih _ _ (by simp; omega), listBlocks]

/-- Only the blocks compressed matter, and not what follows them. -/
theorem listBlocks_take (n : Nat) (l : List UInt8) (s : State) (h : 64 * n ≤ l.length) :
    listBlocks n (l.take (64 * n)) s = listBlocks n l s := by
  have := listBlocks_append n 0 (l.take (64 * n)) (l.drop (64 * n)) s (by simp; omega)
  rw [List.take_append_drop] at this
  exact this.symm

theorem byteAt_eq (data : ByteArray) (i : USize) (h : i.toNat + 64 ≤ data.size)
    (hs : data.size < USize.size) (k : USize) (hk : k.toNat < 64) :
    byteAt data i h hs k hk = data.data[i.toNat + k.toNat]?.getD 0 := by
  have e : (i + k).toNat = i.toNat + k.toNat := by
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]
  have hd : i.toNat + k.toNat < data.data.size := by
    have : data.data.size = data.size := rfl
    omega
  rw [Array.getElem?_eq_getElem hd, Option.getD_some]
  show data.data[(i + k).toNat]'_ = _
  simp only [e]

theorem loadFast_eq (data : ByteArray) (i : USize) (h : i.toNat + 64 ≤ data.size)
    (hs : data.size < USize.size) : loadFast data i h hs = load data i.toNat := by
  simp only [loadFast, load, byteAt_eq, USize.toNat_ofNat]
  have m (k : Nat) (hk : k < 64) : k % 2 ^ System.Platform.numBits = k := by
    apply Nat.mod_eq_of_lt
    have := USize.size_eq
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  simp [m]

theorem blocksFast_eq (data : ByteArray) (hs : data.size < USize.size) (n : Nat) (i : USize)
    (h : i.toNat + 64 * n ≤ data.size) (s : State) :
    blocksFast data hs n i h s = blocks data n i.toNat s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have e : (i + 64).toNat = i.toNat + 64 := by
      have h64 : (64 : USize).toNat = 64 := by simp
      rw [USize.toNat_add, h64, Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]
    rw [blocksFast, ih, blocks, loadFast_eq, e]

theorem Asm.blocksBytes_eq (data : ByteArray) (hs : data.size < USize.size) (i n : Nat) (h0 : n ≠ 0)
    (h : i + 64 * n ≤ data.size) (s : State) :
    Asm.decode (Asm.blocksBytes (Asm.encode s) data i.toUSize n.toUSize) = blocks data n i s := by
  have hn : n.toUSize.toNat = n := USize.toNat_ofNat_of_lt' (by omega)
  have hi : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by omega)
  have hz : n.toUSize ≠ 0 := fun h => h0 (by rw [← hn, h]; rfl)
  rw [Asm.blocksBytes, Asm.blocksPlain, ite_eq_left ⟨rfl, hz, by rw [hn, hi]; exact h⟩, Asm.decode_encode,
    Asm.decode_encode, hn, hi]

theorem blocksFrom_eq (data : ByteArray) (i n : Nat) (s : State) :
    blocksFrom data i n s = listBlocks n (data.data.toList.drop i) s := by
  unfold blocksFrom
  split
  · next h =>
    split
    · next h' => rw [Asm.blocksBytes_eq data h.1 i n h'.1 h.2, blocks_eq]
    · rw [blocksFast_eq, blocks_eq, show i.toUSize.toNat = i from USize.toNat_ofNat_of_lt' (by omega)]
  · rw [blocks_eq]

theorem blocksAll_eq (data : ByteArray) (s : State) :
    blocksAll data s = listBlocks (data.size / 64) data.data.toList s := by
  rw [blocksAll, blocksFrom_eq, List.drop_zero]

/-! ## Streams -/

/-- That `s` is the hash in progress of `l`. -/
structure Stream.Of (s : Stream) (l : List UInt8) : Prop where
  state : s.state = listBlocks (l.length / 64) l initial
  rest : s.rest.data.toList = l.drop (64 * (l.length / 64))
  size : s.size = l.length

theorem Stream.Of.empty : ({} : Stream).Of [] := ⟨rfl, rfl, rfl⟩

/-- Compressing what is left of `l`, and then `r`, after the blocks of `l`. -/
theorem listBlocks_rest (l r : List UInt8) :
    listBlocks ((l.drop (64 * (l.length / 64)) ++ r).length / 64) (l.drop (64 * (l.length / 64)) ++ r)
      (listBlocks (l.length / 64) l initial) = listBlocks ((l ++ r).length / 64) (l ++ r) initial := by
  have hlen : (l ++ r).length / 64 =
      l.length / 64 + (l.drop (64 * (l.length / 64)) ++ r).length / 64 := by
    simp only [List.length_append, List.length_drop]; omega
  have hsplit : l ++ r = l.take (64 * (l.length / 64)) ++ (l.drop (64 * (l.length / 64)) ++ r) := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [hlen]
  conv => rhs; rw [hsplit]
  rw [listBlocks_append _ _ _ _ _ (by simp; omega), listBlocks_take _ _ _ (by omega)]

/-- That `s` is what the blocks of `l` compress to. -/
@[expose] def State.Of (s : State) (l : List UInt8) : Prop := s = listBlocks (l.length / 64) l initial

theorem State.Of.empty : initial.Of [] := by
  simp [State.Of, listBlocks]

theorem State.Of.advance {s : State} {old new : ByteArray} (h : s.Of old.data.toList) :
    (Sha256.advance s (old ++ new) old.size).Of (old ++ new).data.toList := by
  have h1 : (old ++ new).data.toList = old.data.toList ++ new.data.toList := by
    simp [ByteArray.data_append]
  have h2 : (old ++ new).size = (old.data.toList ++ new.data.toList).length := by rw [← h1, size_eq]
  have h3 : old.size = old.data.toList.length := rfl
  have h4 : (old.data.toList.drop (64 * (old.data.toList.length / 64)) ++ new.data.toList).length / 64 =
      (old.data.toList ++ new.data.toList).length / 64 - old.data.toList.length / 64 := by
    simp only [List.length_append, List.length_drop]; omega
  unfold State.Of at h ⊢
  rw [Sha256.advance, blocksFrom_eq, h1, h2, h3, List.drop_append_of_le_length (by omega), ← h4, h]
  exact listBlocks_rest _ _

theorem Stream.Of.update {s : Stream} {l : List UInt8} (h : s.Of l) (data : ByteArray) :
    (s.update data).Of (l ++ data.data.toList) := by
  have hall : (s.rest ++ data).data.toList = l.drop (64 * (l.length / 64)) ++ data.data.toList := by
    simp [ByteArray.data_append, h.rest]
  have hsize : (s.rest ++ data).size = (l.drop (64 * (l.length / 64)) ++ data.data.toList).length := by
    rw [← hall, size_eq]
  constructor
  · simp only [Stream.update, blocksAll_eq, hsize, hall, h.state]
    exact listBlocks_rest l data.data.toList
  · simp only [Stream.update, ByteArray.data_extract, Array.toList_extract, hall, hsize,
      List.extract_eq_take_drop]
    rw [List.take_of_length_le (by simp)]
    rw [show 64 * ((l ++ data.data.toList).length / 64) = 64 * (l.length / 64) +
      64 * ((l.drop (64 * (l.length / 64)) ++ data.data.toList).length / 64) by
        simp only [List.length_append, List.length_drop]; omega]
    rw [← List.drop_drop, List.drop_append_of_le_length (l₁ := l) (by omega)]
  · simp only [Stream.update, h.size, size_eq, List.length_append]

theorem toByte_eq (n : Nat) : toByte n = n.toUInt8.toFin := by
  apply Fin.ext
  simp [toByte, Nat.and_two_pow_sub_one_eq_mod n 8]

theorem pad_eq (l : List UInt8) :
    Sha2.sha256Pad (fins l) = fins (l ++ (padding l.length).data.toList) := by
  simp only [Sha2.sha256Pad, padding, fins, natBytesBE, natBytesBEAux, toByte_eq,
    List.length_map, ← Nat.shiftRight_add, Nat.reduceAdd]
  simp

theorem wordBytes_eq (w : UInt32) : word32ToBytes w.toNat = fins (wordBytes w) := by
  simp only [word32ToBytes, toByte_eq, wordBytes, fins, List.map_cons, List.map_nil]
  have (n : UInt32) (h : n.toNat < 32) : (w.toNat >>> n.toNat).toUInt8 = (w >>> n).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt h]
  have h24 := this 24 (by decide)
  have h16 := this 16 (by decide)
  have h8 := this 8 (by decide)
  simp only [UInt32.reduceToNat] at h24 h16 h8
  rw [h24, h16, h8]
  simp

theorem Stream.Of.finish {s : Stream} {l : List UInt8} (h : s.Of l) :
    s.finish = sha256_hash.modify_bytes default fun _ =>
      ((Sha2.sha256Bytes (fins l)).map UInt8.ofFin).toArray := by
  have hall : (s.rest ++ padding s.size).data.toList =
      l.drop (64 * (l.length / 64)) ++ (padding l.length).data.toList := by
    simp [ByteArray.data_append, h.rest, h.size]
  have hsize : (s.rest ++ padding s.size).size =
      (l.drop (64 * (l.length / 64)) ++ (padding l.length).data.toList).length := by
    rw [← hall, size_eq]
  have hinit : sha256InitNat = nats initial.list := by decide
  have hlen (l : List UInt8) : (fins l).length = l.length := by simp [fins]
  simp only [Stream.finish, blocksAll_eq, hsize, hall, h.state, Sha2.sha256Bytes]
  rw [listBlocks_rest, pad_eq, hinit, hlen, listBlocks_spec _ _ _ (by omega)]
  congr 2
  funext _
  simp only [nats, State.list, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    wordBytes_eq, List.map_append, fins_ofFin]

theorem blob_bytes_eq (b : blob) (h : b.size.toNat = b.data.size) :
    blob_bytes b = fins b.data.data.toList := by
  apply List.ext_getElem
  · simp [blob_bytes, fins, h]
  · intro i h1 h2
    have hi : i < b.data.data.size := by simpa [fins] using h2
    simp only [blob_bytes, fins, List.getElem_map, List.getElem_range]
    show (b.data.data[i]!).toFin = _
    rw [getElem!_pos b.data.data i hi]
    simp

/-- The hash in progress of `b`'s bytes ends in `sha256 b`, whatever pieces they came in. -/
theorem Stream.Of.finish_eq {s : Stream} {b : blob} (h : s.Of b.data.data.toList)
    (hb : b.size.toNat = b.data.size) : s.finish = sha256 b := by
  rw [h.finish]
  unfold sha256
  rw [blob_bytes_eq b hb]

/-- The state after the blocks of `b`'s bytes gives `sha256 b`. -/
theorem State.Of.finishAll_eq {s : State} {b : blob} (h : s.Of b.data.data.toList)
    (hb : b.size.toNat = b.data.size) : finishAll s b.data = sha256 b := by
  refine Stream.Of.finish_eq ⟨h, ?_, rfl⟩ hb
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, size_eq]
  rw [List.take_of_length_le (by simp)]

theorem hash_eq (b : blob) (hb : b.size.toNat = b.data.size) : hash b.data = sha256 b :=
  Stream.Of.finish_eq (by simpa using Stream.Of.empty.update b.data) hb

theorem Asm.offers_iff (text : String) :
    Asm.offers text = true ↔ ∃ before line after, text.splitOn "\n" = before ++ line :: after ∧
      (∀ other ∈ before, other.startsWith "flags" = false) ∧ line.startsWith "flags" = true ∧
      ∀ set ∈ ["ssse3", "sha_ni"], set ∈ line.splitOn " " := by
  rw [Asm.offers]
  split
  · next line h =>
    obtain ⟨hl, before, after, e, hb⟩ := List.find?_eq_some_iff_append.mp h
    constructor
    · intro h'
      exact ⟨before, line, after, e, fun o ho => by simpa using hb o ho, hl, by simpa [Asm.instructions] using h'⟩
    · rintro ⟨before', line', after', e', hb', hl', hs⟩
      have h' : (text.splitOn "\n").find? (·.startsWith "flags") = some line' :=
        List.find?_eq_some_iff_append.mpr ⟨hl', before', after', e', fun o ho => by simpa using hb' o ho⟩
      cases h.symm.trans h'
      simpa [Asm.instructions] using hs
  · next h =>
    refine ⟨nofun, ?_⟩
    rintro ⟨before, line, after, e, -, hl, -⟩
    have := List.find?_eq_none.mp h line (by rw [e]; simp)
    exact absurd hl this

end Sha256
