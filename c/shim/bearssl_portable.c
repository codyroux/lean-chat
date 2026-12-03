/*
 * BearSSL, portable build: what the hardware-specific source files compile to with their features off.
 *
 * lean-chat compiles BearSSL with every CPU- and OS-specific backend disabled (see BEARSSL_FLAGS in
 * lakefile.lean): no AES-NI, PCLMUL, SSE2 or RDRAND, no OS randomness, no OS clock. Randomness comes from
 * the Lean runtime, and timestamps are always passed in explicitly.
 *
 * Even with those features off, the source files below include compiler intrinsic headers
 * (x86intrin.h, cpuid.h), which Lean's bundled clang does not provide. So they are excluded from the
 * build (EXCLUDED_BEARSSL_SOURCES in lakefile.lean), and this file provides exactly the functions
 * they define when their feature macro is 0, copied from their `#else` branches:
 *
 *   src/symcipher/aes_x86ni.c          (empty when BR_AES_X86NI = 0)
 *   src/symcipher/aes_x86ni_cbcdec.c   br_aes_x86ni_cbcdec_get_vtable  -> NULL
 *   src/symcipher/aes_x86ni_cbcenc.c   br_aes_x86ni_cbcenc_get_vtable  -> NULL
 *   src/symcipher/aes_x86ni_ctr.c      br_aes_x86ni_ctr_get_vtable     -> NULL
 *   src/symcipher/aes_x86ni_ctrcbc.c   br_aes_x86ni_ctrcbc_get_vtable  -> NULL
 *   src/hash/ghash_pclmul.c            br_ghash_pclmul_get             -> 0
 *   src/symcipher/chacha20_sse2.c      br_chacha20_sse2_get            -> 0
 *   src/rand/sysrng.c                  br_prng_seeder_system           -> 0, name "none"
 *
 * Callers inside BearSSL treat these values as "not available" and fall back to the portable,
 * constant-time implementations.
 */
#include "inner.h"

const br_block_cbcdec_class *
br_aes_x86ni_cbcdec_get_vtable(void)
{
	return NULL;
}

const br_block_cbcenc_class *
br_aes_x86ni_cbcenc_get_vtable(void)
{
	return NULL;
}

const br_block_ctr_class *
br_aes_x86ni_ctr_get_vtable(void)
{
	return NULL;
}

const br_block_ctrcbc_class *
br_aes_x86ni_ctrcbc_get_vtable(void)
{
	return NULL;
}

br_ghash
br_ghash_pclmul_get(void)
{
	return 0;
}

br_chacha20_run
br_chacha20_sse2_get(void)
{
	return 0;
}

br_prng_seeder
br_prng_seeder_system(const char **name)
{
	if (name != NULL) {
		*name = "none";
	}
	return 0;
}
