// Between Lean and the assembly of impl/asm/Sha256.lean. Nothing here is proved: that these functions do
// what impl/asm/Sha256/Call.lean says of them is assumed.

#include <lean/lean.h>
#include <string.h>

#if defined(__x86_64__) && defined(__linux__)

#include <cpuid.h>

// `Sha256.Asm.program`. The state is 32 bytes. `n` is not 0.
void rbe_sha256_blocks(uint8_t *state, const uint8_t *data, uint64_t n);

uint8_t rbe_has_sha_instructions(lean_object *unit) {
  unsigned a, b, c, d;
  // SSSE3 is bit 9 and SSE4.1 bit 19 of ECX; SHA is bit 29 of leaf 7's EBX.
  if (!__get_cpuid(1, &a, &b, &c, &d) || !(c & 1u << 9) || !(c & 1u << 19)) return 0;
  return __get_cpuid_count(7, 0, &a, &b, &c, &d) && (b & 1u << 29);
}

#else

// Never called, as there are no instructions to call it for.
static void rbe_sha256_blocks(uint8_t *state, const uint8_t *data, uint64_t n) {
  lean_internal_panic("no SHA instructions");
}

uint8_t rbe_has_sha_instructions(lean_object *unit) { return 0; }

#endif

// Takes `state`, and borrows `data`.
lean_object *rbe_sha256_blocks_bytes(lean_object *state, lean_object *data, size_t i, size_t n) {
  size_t size = lean_sarray_size(data);
  if (lean_sarray_size(state) != 32 || n == 0 || i > size || n > (size - i) / 64) return state;
  // Others may hold the state too, and must not see it change.
  if (!lean_is_exclusive(state)) state = lean_copy_sarray(state, 32);
  rbe_sha256_blocks(lean_sarray_cptr(state), lean_sarray_cptr(data) + i, n);
  return state;
}
