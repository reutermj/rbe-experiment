module

public import CStyle
public import impl.Sha256
public import spec.claims.Affinity

/-! What is proved of how the server computes the SHA-256 of a blob, `impl.Sha256`, and of when it does so with the processor's own
instructions for that, which are written in assembly.

What is proved of the assembly is in `spec.claims.Claims`, "SHA-256", as theorems of Lean: that section says why. That the spec's `sha256`
is the one of the standard is proved in `spec.external.fips.Sha256.Standard`.

Not proved:

- What compiled Lean does with the assembly, and what the processor does with it: `spec.claims.Claims` says what is taken for granted. In
  Lean the function that the assembly stands for is `Sha256.Asm.blocksPlain`. The hash is proved for both answers to whether the processor
  has the instructions: with that function, and with the ones that do without them.
- That the system says what is so of the processor, and that no more than the first 16 KiB of what it says are looked at. With a wrong
  answer the program ends at an instruction that is not there, or is slower: it computes no other hash.
- That all processors of the machine have what the first one has: only its line is looked at. If another has not, as may be in a virtual
  machine, the program ends when it runs there.

Not covered: an upload is hashed piece by piece as it comes, by other functions of `impl.Sha256`. That this gives the same hash is part of
`Write_is_the_models` in `spec.claims.Claims`.

There is no example of what the system says, as Lean's kernel does not split a text into lines. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace Hashing

/-! ## What the properties ask of the Lean code -/

/-- Whether the size that a blob says is that of its data. The hash that the server computes of its data, and whether two hashes are the
same. -/
def has_its_size (b : Blob) : Bool := b.size.toNat == b.data.size
def hash_computed (b : Blob) : sha256_hash := Sha256.hash b.data
def is_same_hash (a b : sha256_hash) : Bool := a == b

/-- Whether the server takes the processor to have the instructions, if the system says this of it, which is the text of
`/proc/cpuinfo`. -/
def takes_it_to_have_them (said : text) : Bool := Sha256.Asm.offers said

/-- The lines of a text, and whether they are some lines, then this one, and then some more. -/
def lines_of (said : text) : text_list := said.splitOn "\n"
def are_lines (lines before : text_list) (line : text) (after : text_list) : Bool := lines == before ++ line :: after

/-- Whether a line starts with `flags`, and whether one of some lines does. Whether a line has a word, between spaces. -/
def is_of_flags (line : text) : Bool := line.startsWith "flags"
def has_one_of_flags (lines : text_list) : Bool := lines.any is_of_flags
def has_word (line word : text) : Bool := (line.splitOn " ").contains word
def SSSE3 : text := "ssse3"
def SHA_NI : text := "sha_ni"

end Hashing

open Hashing

-- The hash that the server computes is the spec's SHA-256, for every blob whose size is that of its data.
--
-- Why: clients compute it too, and whatever is stored has it for a name. This one is for what the server has as a whole: what an action
-- leaves, and what comes to a shard.
bool prop_the_hash_is_sha256(Blob b) {
  return !has_its_size(b) || is_same_hash(hash_computed(b), sha256(b));
}

-- The server takes the processor to have the instructions if the first line that starts with `flags` has the words `ssse3` and `sha_ni`,
-- and not otherwise. `before` are any lines without such a one, and `after` any lines.
--
-- Example: `flags : fpu sse2 ssse3 sha_ni` is enough, and `flags : fpu sse2 sha_ni` is not.
--
-- Why: the assembly uses SSE2, which is part of every x86-64 processor, `pshufb` and `palignr`, which are SSSE3, and the SHA instructions.
-- Linux has a line for each processor, with these names.
bool prop_the_first_line_of_flags_says_which_instructions_there_are(text said, text_list before, text line, text_list after) {
  if (!are_lines(lines_of(said), before, line, after) || has_one_of_flags(before) || !is_of_flags(line)) return true;
  return takes_it_to_have_them(said) == (has_word(line, SSSE3) && has_word(line, SHA_NI));
}

-- Without a line that starts with `flags` the processor is taken not to have them.
--
-- Why: the server then hashes without them, which is slower and always works.
bool prop_without_a_line_of_flags_there_are_no_such_instructions(text said) {
  return has_one_of_flags(lines_of(said)) || !takes_it_to_have_them(said);
}
