/*
 * lean-chat: operating-system randomness.
 *
 * Declared in LeanChat/Trust/FFI.lean as `randomBytes`. We bind the OS CSPRNG ourselves instead of using
 * Lean's `IO.getRandomBytes`, whose documentation says it is "not guaranteed to be cryptographically
 * secure". Every key, nonce and session key in lean-chat comes from here.
 *
 *   Windows  BCryptGenRandom(NULL, ..., BCRYPT_USE_SYSTEM_PREFERRED_RNG)  (bcrypt, already linked by Lean)
 *   Linux    getrandom(..., 0): blocks only until the kernel pool is initialised, then never
 *   macOS    getentropy
 *
 * The build is freestanding (no system headers), so the three functions are declared here with their
 * documented signatures. Requests are made in chunks of at most 256 bytes: for such sizes, getrandom and
 * getentropy always return the full amount and are not interrupted by signals, so no errno handling
 * is needed. Any failure is reported as an IO error; partial output is never returned.
 */
#include <lean/lean.h>
#include <string.h>
#include "monocypher.h"

#if defined(_WIN32)
/* bcrypt.h: NTSTATUS BCryptGenRandom(BCRYPT_ALG_HANDLE, PUCHAR, ULONG, ULONG); STATUS_SUCCESS == 0. */
long __stdcall BCryptGenRandom(void *algorithm, unsigned char *buffer, unsigned long size,
	unsigned long flags);
#define LC_BCRYPT_USE_SYSTEM_PREFERRED_RNG 0x00000002UL
#elif defined(__APPLE__)
/* <sys/random.h>: int getentropy(void *buf, size_t buflen); 0 on success, buflen <= 256. */
int getentropy(void *buf, size_t buflen);
#else
/* <sys/random.h> (glibc >= 2.25): ssize_t getrandom(void *buf, size_t buflen, unsigned int flags); */
long getrandom(void *buf, size_t buflen, unsigned int flags);
#endif

/* Largest request we serve. lean-chat needs at most a few hundred bytes at a time. */
#define LC_RANDOM_MAX (1u << 20)

/* Fill `buf` with `len <= 256` bytes from the OS CSPRNG. Returns 1 on success. */
static int lc_os_random_chunk(uint8_t *buf, size_t len)
{
#if defined(_WIN32)
	return BCryptGenRandom(NULL, buf, (unsigned long)len, LC_BCRYPT_USE_SYSTEM_PREFERRED_RNG) == 0;
#elif defined(__APPLE__)
	return getentropy(buf, len) == 0;
#else
	return getrandom(buf, len, 0) == (long)len;
#endif
}

static lean_obj_res lc_io_error(const char *msg)
{
	return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

/* `n` bytes from the OS CSPRNG, as an IO action. Fails for n > 1 MiB or if the OS source fails. */
LEAN_EXPORT lean_obj_res lc_random_bytes(size_t n)
{
	if (n > LC_RANDOM_MAX) {
		return lc_io_error("randomBytes: request too large");
	}
	lean_object *out = lean_alloc_sarray(1, n, n);
	uint8_t *p = lean_sarray_cptr(out);
	for (size_t off = 0; off < n; off += 256) {
		size_t len = n - off < 256 ? n - off : 256;
		if (!lc_os_random_chunk(p + off, len)) {
			crypto_wipe(p, n);
			lean_dec(out);
			return lc_io_error("randomBytes: the operating system's random number generator failed");
		}
	}
	return lean_io_result_mk_ok(out);
}
