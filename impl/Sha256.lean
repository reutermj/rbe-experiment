module

public import model.service.Sha256
public import asm.Sha256.Call

/-! SHA-256 on 32-bit words, taking the message in pieces. `impl.Sha256.Proofs` proves that it is
`sha256`, cslib-frontier's spec. -/

@[expose] public section

namespace Sha256

/-- A hash in progress. -/
structure Stream where
  /-- What the blocks so far were compressed to. -/
  state : State := initial
  /-- The bytes after them, fewer than a block. -/
  rest : ByteArray := .empty
  /-- How many bytes there were in all. -/
  size : Nat := 0
deriving Inhabited

/-- Compresses all blocks of `data`, whatever its size, with the SHA instructions if there are any. -/
def blocksAll (data : ByteArray) (s : State) : State :=
  if hs : data.size < USize.size then
    if data.size / 64 ≠ 0 ∧ Asm.hasInstructions () then
      Asm.decode (Asm.blocksBytes (Asm.encode s) data 0 (data.size / 64).toUSize)
    else blocksFast data hs (data.size / 64) 0 (by simp; omega) s
  else blocks data (data.size / 64) 0 s

/-- Takes in more of the message. -/
def Stream.update (s : Stream) (data : ByteArray) : Stream :=
  let all := s.rest ++ data
  { state := blocksAll all s.state
    rest := all.extract (64 * (all.size / 64)) all.size
    size := s.size + data.size }

/-- The bytes of a word, big-endian. -/
def wordBytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- What follows a message of `size` bytes: a one bit, zeros, and its length in bits. -/
def padding (size : Nat) : ByteArray :=
  let bits := 8 * size
  ⟨((0x80 : UInt8) :: (List.replicate ((120 - (size + 1) % 64) % 64) (0 : UInt8) ++
    [(bits >>> 56).toUInt8, (bits >>> 48).toUInt8, (bits >>> 40).toUInt8, (bits >>> 32).toUInt8,
     (bits >>> 24).toUInt8, (bits >>> 16).toUInt8, (bits >>> 8).toUInt8, bits.toUInt8])).toArray⟩

/-- The hash of all of the message. -/
def Stream.finish (s : Stream) : sha256_hash :=
  let t := blocksAll (s.rest ++ padding s.size) s.state
  sha256_hash.modify_bytes default fun _ =>
    ([t.a, t.b, t.c, t.d, t.e, t.f, t.g, t.h].flatMap wordBytes).toArray

/-- The SHA-256 of `data`. -/
def hash (data : ByteArray) : sha256_hash := (({} : Stream).update data).finish

end Sha256
