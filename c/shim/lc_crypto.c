/*
 * lean-chat: C side of the cryptographic primitive bindings.
 *
 * Every function here is declared in LeanChat/Trust/FFI.lean (the only Lean module allowed to contain
 * `@[extern]` declarations) and documented there, including its preconditions.
 *
 * Rules (docs/PLAN.md §4):
 *  - one function per primitive, no parsing, no state, no logic beyond calling the library;
 *  - inputs are borrowed (`b_lean_obj_arg`), and lengths are checked in Lean before the call;
 *  - outputs are freshly allocated Lean byte arrays.
 */
#include <lean/lean.h>
#include "bearssl_hash.h"

/* A fresh Lean ByteArray of `size` bytes (contents uninitialised). */
static lean_obj_res lc_alloc_bytes(size_t size)
{
	return lean_alloc_sarray(1, size, size);
}

/* SHA-256 (FIPS 180-4) of a whole byte array. Output: 32 bytes. */
LEAN_EXPORT lean_obj_res lc_sha256(b_lean_obj_arg data)
{
	br_sha256_context ctx;
	br_sha256_init(&ctx);
	br_sha256_update(&ctx, lean_sarray_cptr(data), lean_sarray_size(data));
	lean_object *out = lc_alloc_bytes(br_sha256_SIZE);
	br_sha256_out(&ctx, lean_sarray_cptr(out));
	return out;
}
