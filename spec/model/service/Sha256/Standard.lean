module

public import CStyle
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import spec.model.service.Sha256

/-! `sha256` is the standard's, as cslib-frontier has it. Nothing but the checks imports this, since it
takes a thousand modules of Mathlib. -/

@[expose] public section

namespace Sha2

open Cslib.Crypto.SHA2

private theorem natBytesBEAux_eq (k v : Nat) (acc : List Byte) :
    natBytesBEAux k v acc = Internal.natBytesBEAux k v acc := by
  induction k generalizing v acc with
  | zero => rfl
  | succ k ih => exact ih _ _

private theorem schedule_eq (n : Nat) (rev : List Nat) : sha256ScheduleRev n rev = Internal.sha256ScheduleRev n rev := by
  fun_induction sha256ScheduleRev n rev <;> simp_all +zetaDelta [Internal.sha256ScheduleRev]

private theorem rounds_eq (a b c d e f g h : Nat) (ks ws : List Nat) :
    sha256Rounds a b c d e f g h ks ws = Internal.sha256Rounds a b c d e f g h ks ws := by
  fun_induction sha256Rounds a b c d e f g h ks ws <;> simp_all +zetaDelta [Internal.sha256Rounds]

private theorem compress_eq (st w : List Nat) : sha256CompressNat st w = Internal.sha256CompressNat st w := by
  unfold sha256CompressNat Internal.sha256CompressNat
  simp only [schedule_eq, rounds_eq]
  rfl

private theorem words_eq (n : Nat) (bs : List Byte) (acc : List Nat) :
    takeWords32Rev n bs acc = Internal.takeWords32Rev n bs acc := by
  fun_induction takeWords32Rev n bs acc <;> simp_all +zetaDelta [Internal.takeWords32Rev]

private theorem blocks_eq (n : Nat) (st : List Nat) (bs : List Byte) :
    sha256BlocksLoop n st bs = Internal.sha256BlocksLoop n st bs := by
  induction n generalizing st bs with
  | zero => rfl
  | succ n ih => simp only [sha256BlocksLoop, Internal.sha256BlocksLoop, words_eq, compress_eq, ih]

theorem sha256Bytes_is_cslibs (input : List Byte) :
    Sha2.sha256Bytes input = Cslib.Crypto.SHA2.sha256Bytes input := by
  simp only [Sha2.sha256Bytes, Cslib.Crypto.SHA2.sha256Bytes, Sha2.sha256Pad, Cslib.Crypto.SHA2.sha256Pad,
    natBytesBE, Internal.natBytesBE, natBytesBEAux_eq, blocks_eq]
  rfl

end Sha2

/-- The 32 bytes of `sha256 b` are the ones cslib-frontier computes, none dropped or added. -/
theorem sha256_is_cslibs (b : blob) :
    (sha256 b).bytes.toList.map UInt8.toFin =
      (Cslib.Crypto.SHA2.sha256 (blob_bytes b)).toList := by
  rw [← Cslib.Crypto.SHA2.sha256Bytes_eq_toList, sha256, Sha2.sha256Bytes_is_cslibs,
    sha256_hash.bytes_modify_bytes _ _
      (by simp only [List.size_toArray, List.length_map]; exact Cslib.Crypto.SHA2.length_sha256Bytes _)]
  simp [Function.comp_def]
