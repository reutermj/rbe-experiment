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

/-- Compresses the `n` blocks of `data` from byte `i` on, with the SHA instructions if there are any. -/
def blocksFrom (data : ByteArray) (i n : Nat) (s : State) : State :=
  if h : data.size < USize.size ∧ i + 64 * n ≤ data.size then
    if n ≠ 0 ∧ Asm.hasInstructions () then
      Asm.decode (Asm.blocksBytes (Asm.encode s) data i.toUSize n.toUSize)
    else blocksFast data h.1 n i.toUSize
      (by rw [show i.toUSize.toNat = i from USize.toNat_ofNat_of_lt' (by omega)]; exact h.2) s
  else blocks data n i s

/-- Compresses all blocks of `data`. -/
def blocksAll (data : ByteArray) (s : State) : State := blocksFrom data 0 (data.size / 64) s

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

/-! Hashing bytes that are kept in one array as they come, which need not be copied for it. -/

/-- What all blocks of `data` compress to, given what those of its first `old` bytes did. -/
def advance (s : State) (data : ByteArray) (old : Nat) : State :=
  blocksFrom data (64 * (old / 64)) (data.size / 64 - old / 64) s

/-- The hash of `data`, given what its blocks compress to. -/
def finishAll (s : State) (data : ByteArray) : sha256_hash :=
  ({ state := s, rest := data.extract (64 * (data.size / 64)) data.size, size := data.size } : Stream).finish

end Sha256
