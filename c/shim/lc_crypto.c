/*
 * lean-chat: C side of the cryptographic primitive bindings.
 *
 * Every function here is declared in LeanChat/Trust/FFI.lean (the only Lean module allowed to contain
 * `@[extern]` declarations) and documented there.
 *
 * Rules (docs/PLAN.md §4):
 *  - one function per primitive, no parsing, no state, no logic beyond calling the library;
 *  - inputs are borrowed (`b_lean_obj_arg`): never decremented, never retained, never written to;
 *  - outputs are freshly allocated Lean objects;
 *  - every function checks its input lengths and returns an empty byte array (or false) when they
 *    are wrong, so no input from Lean can cause an out-of-bounds access. The Lean wrappers in
 *    LeanChat/Crypto enforce the preconditions statically, so this fallback is never reached in practice;
 *  - secret intermediate values (key schedules, expanded keys) are wiped before returning.
 */
#include <lean/lean.h>
#include <string.h>
#include "bearssl_hash.h"
#include "bearssl_block.h"
#include "monocypher.h"
#include "monocypher-ed25519.h"

/* A fresh Lean ByteArray of `size` bytes (contents uninitialised). */
static lean_obj_res lc_alloc_bytes(size_t size)
{
	return lean_alloc_sarray(1, size, size);
}

static lean_obj_res lc_empty(void)
{
	return lc_alloc_bytes(0);
}

static const uint8_t *lc_bytes(b_lean_obj_arg a)
{
	return lean_sarray_cptr(a);
}

static size_t lc_size(b_lean_obj_arg a)
{
	return lean_sarray_size(a);
}

/* ---------------------------------------------------------------------------------------------- */
/* Hashes (BearSSL). No preconditions. */

LEAN_EXPORT lean_obj_res lc_sha1(b_lean_obj_arg data)
{
	br_sha1_context ctx;
	br_sha1_init(&ctx);
	br_sha1_update(&ctx, lc_bytes(data), lc_size(data));
	lean_object *out = lc_alloc_bytes(br_sha1_SIZE);
	br_sha1_out(&ctx, lean_sarray_cptr(out));
	return out;
}

LEAN_EXPORT lean_obj_res lc_sha256(b_lean_obj_arg data)
{
	br_sha256_context ctx;
	br_sha256_init(&ctx);
	br_sha256_update(&ctx, lc_bytes(data), lc_size(data));
	lean_object *out = lc_alloc_bytes(br_sha256_SIZE);
	br_sha256_out(&ctx, lean_sarray_cptr(out));
	return out;
}

LEAN_EXPORT lean_obj_res lc_sha512(b_lean_obj_arg data)
{
	br_sha512_context ctx;
	br_sha512_init(&ctx);
	br_sha512_update(&ctx, lc_bytes(data), lc_size(data));
	lean_object *out = lc_alloc_bytes(br_sha512_SIZE);
	br_sha512_out(&ctx, lean_sarray_cptr(out));
	return out;
}

/* ---------------------------------------------------------------------------------------------- */
/*
 * AES single-block encryption and decryption (BearSSL aes_ct64: constant-time, portable).
 *
 * BearSSL exposes AES only through modes. One block of CBC with an all-zero IV is exactly one
 * application of the block cipher: CBC-encrypt computes E(k, P xor 0) = E(k, P), and CBC-decrypt
 * computes D(k, C) xor 0 = D(k, C).
 *
 * Preconditions: key is 16, 24 or 32 bytes; block is 16 bytes. Otherwise: empty result.
 */

static int lc_aes_key_ok(size_t n)
{
	return n == 16 || n == 24 || n == 32;
}

LEAN_EXPORT lean_obj_res lc_aes_encrypt_block(b_lean_obj_arg key, b_lean_obj_arg block)
{
	if (!lc_aes_key_ok(lc_size(key)) || lc_size(block) != 16) {
		return lc_empty();
	}
	br_aes_ct64_cbcenc_keys ctx;
	unsigned char iv[16] = {0};
	br_aes_ct64_cbcenc_init(&ctx, lc_bytes(key), lc_size(key));
	lean_object *out = lc_alloc_bytes(16);
	memcpy(lean_sarray_cptr(out), lc_bytes(block), 16);
	br_aes_ct64_cbcenc_run(&ctx, iv, lean_sarray_cptr(out), 16);
	crypto_wipe(&ctx, sizeof ctx);
	return out;
}

LEAN_EXPORT lean_obj_res lc_aes_decrypt_block(b_lean_obj_arg key, b_lean_obj_arg block)
{
	if (!lc_aes_key_ok(lc_size(key)) || lc_size(block) != 16) {
		return lc_empty();
	}
	br_aes_ct64_cbcdec_keys ctx;
	unsigned char iv[16] = {0};
	br_aes_ct64_cbcdec_init(&ctx, lc_bytes(key), lc_size(key));
	lean_object *out = lc_alloc_bytes(16);
	memcpy(lean_sarray_cptr(out), lc_bytes(block), 16);
	br_aes_ct64_cbcdec_run(&ctx, iv, lean_sarray_cptr(out), 16);
	crypto_wipe(&ctx, sizeof ctx);
	return out;
}

/* ---------------------------------------------------------------------------------------------- */
/*
 * X25519 (RFC 7748) via Monocypher: scalar multiplication of a u-coordinate.
 * Monocypher clamps the scalar and ignores the top bit of `point`, as RFC 7748 requires.
 * Preconditions: scalar and point are 32 bytes. Otherwise: empty result.
 */
LEAN_EXPORT lean_obj_res lc_x25519(b_lean_obj_arg scalar, b_lean_obj_arg point)
{
	if (lc_size(scalar) != 32 || lc_size(point) != 32) {
		return lc_empty();
	}
	lean_object *out = lc_alloc_bytes(32);
	crypto_x25519(lean_sarray_cptr(out), lc_bytes(scalar), lc_bytes(point));
	return out;
}

/* ---------------------------------------------------------------------------------------------- */
/*
 * Ed25519 (RFC 8032) via Monocypher's SHA-512 variant (crypto_ed25519_*; the crypto_eddsa_* functions
 * use BLAKE2b and are *not* RFC 8032).
 *
 * The secret key is the 32-byte seed, as stored by OpenPGP. crypto_ed25519_key_pair *wipes its seed
 * argument*, so it is always given a local copy, never the borrowed Lean array.
 */

/* Expand a borrowed 32-byte seed into Monocypher's 64-byte secret key and the public key. */
static void lc_ed25519_expand(uint8_t secret_key[64], uint8_t public_key[32], b_lean_obj_arg seed)
{
	uint8_t s[32];
	memcpy(s, lc_bytes(seed), 32);
	crypto_ed25519_key_pair(secret_key, public_key, s); /* wipes s */
}

/* Preconditions: seed is 32 bytes. Output: 32-byte public key, or empty. */
LEAN_EXPORT lean_obj_res lc_ed25519_public_key(b_lean_obj_arg seed)
{
	if (lc_size(seed) != 32) {
		return lc_empty();
	}
	uint8_t sk[64];
	lean_object *out = lc_alloc_bytes(32);
	lc_ed25519_expand(sk, lean_sarray_cptr(out), seed);
	crypto_wipe(sk, sizeof sk);
	return out;
}

/* Preconditions: seed is 32 bytes. Output: 64-byte signature of `message`, or empty. */
LEAN_EXPORT lean_obj_res lc_ed25519_sign(b_lean_obj_arg seed, b_lean_obj_arg message)
{
	if (lc_size(seed) != 32) {
		return lc_empty();
	}
	uint8_t sk[64];
	uint8_t pk[32];
	lc_ed25519_expand(sk, pk, seed);
	lean_object *out = lc_alloc_bytes(64);
	crypto_ed25519_sign(lean_sarray_cptr(out), sk, lc_bytes(message), lc_size(message));
	crypto_wipe(sk, sizeof sk);
	return out;
}

/* Preconditions: public key 32 bytes, signature 64 bytes (otherwise: false). Returns 1 iff valid. */
LEAN_EXPORT uint8_t lc_ed25519_verify(b_lean_obj_arg public_key, b_lean_obj_arg message,
	b_lean_obj_arg signature)
{
	if (lc_size(public_key) != 32 || lc_size(signature) != 64) {
		return 0;
	}
	return crypto_ed25519_check(lc_bytes(signature), lc_bytes(public_key),
		lc_bytes(message), lc_size(message)) == 0;
}
