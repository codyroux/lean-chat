# Vendored C code

lean-chat's only C code is cryptographic primitives (and, from Stage 20, the TLS engine). It comes from
two vendored libraries plus our thin binding shims. Everything under `c/vendor/` is **unmodified
upstream code**. Every change in behaviour comes from build flags and from files in `c/shim/`.

## Libraries

| Library | Version | Licence | Used for | Upstream archive |
|---|---|---|---|---|
| Monocypher | 4.0.3 | BSD-2-Clause or CC0-1.0 | Ed25519, X25519 | https://monocypher.org/download/monocypher-4.0.3.tar.gz |
| BearSSL | 0.6 | MIT | SHA-1/256/512, AES, TLS 1.2 (Stage 20) | https://bearssl.org/bearssl-0.6.tar.gz |

### Archive hashes and how they were verified (2026-12-03)

| Archive | SHA-256 | Independent check |
|---|---|---|
| `monocypher-4.0.3.tar.gz` | `8cc9bc341a66249016db9bd70e9142d8d0aef9945973744b1ac05dbc55d8ee66` | Matches the SHA-512 published at https://monocypher.org/download/ (`40904ada…8f8965`) |
| `bearssl-0.6.tar.gz` | `6705bba1714961b41a728dfc5debbe348d2966c117649392f8c8139efc83ff14` | BearSSL publishes no checksum or signature. Matches the SHA-256 and size (765094 bytes) recorded independently in FreeBSD ports, `security/bearssl/distinfo` (2018) |

### What is vendored

- Monocypher: `src/monocypher.{c,h}`, `src/optional/monocypher-ed25519.{c,h}`, `LICENCE.md`, `README.md`.
- BearSSL: `inc/`, `src/`, `LICENSE.txt`, `README.txt`.

Not vendored: documentation, tests, tools, build scripts, and BearSSL's prebuilt `T0Comp.exe`. The
`.c` files that T0Comp generates are part of BearSSL's `src/` and are vendored as shipped.

## Re-vendoring and verifying

```bash
bash scripts/vendor-c.sh                                  # download, check pinned hashes, copy, write manifest
(cd c/vendor && sha256sum -c --quiet MANIFEST.sha256)     # check the tree without downloading
```

`.gitattributes` marks `c/vendor/**` as `-text`, so Git never changes these files' line endings and the
manifest keeps verifying on every platform.

To upgrade a library: change the version and pinned hash in `scripts/vendor-c.sh`, record how the new
hash was checked (above and in the script), run it, and review the diff of `c/vendor/`.

## How it is built (`extern_lib leanchat_c` in `lakefile.lean`)

- **Compiler:** the clang bundled with the Lean toolchain, with the toolchain's own C flags. No system
  compiler is needed.
- **Freestanding:** no system C headers are used. `c/include/string.h` declares the only libc functions
  the code calls: `memcpy`, `memmove`, `memset`, `memcmp` and `strlen`. They are resolved at link time
  from the C runtime that Lean executables already link. The only other external functions are the
  OS randomness calls declared in `c/shim/lc_random.c`. Together, these two files list everything the
  C code needs from outside.
- **BearSSL, portable configuration:** every CPU- and OS-specific backend is off (`-DBR_AES_X86NI=0
  -DBR_SSE2=0 -DBR_RDRAND=0 -DBR_POWER8=0 -DBR_USE_URANDOM=0 -DBR_USE_WIN32_RAND=0 -DBR_USE_UNIX_TIME=0
  -DBR_USE_WIN32_TIME=0`). Randomness comes from the OS CSPRNG through `c/shim/lc_random.c` (the TLS
  engine is seeded with 32 bytes from it per connection), and time is always passed in explicitly
  (the TLS client's certificate check with trust anchors is given the date by Lean).
- **Excluded BearSSL files:** eight files include compiler intrinsic headers even when their feature is
  off. Lean's clang doesn't ship those headers, so the files are left out and replaced by
  `c/shim/bearssl_portable.c`, which contains exactly what they compile to with the feature off.
  Their callers then fall back to the portable constant-time code. The files are:
  - `symcipher/aes_x86ni*.c` (five files)
  - `hash/ghash_pclmul.c`
  - `symcipher/chacha20_sse2.c`
  - `rand/sysrng.c`
- **Warnings:** vendored files are compiled with `-w` (we don't edit upstream code). Our shims are
  compiled with `-Wall -Wextra -Werror`.
- **Rebuilds:** every `.h` file under `c/` is part of each object's build trace, so editing a header
  rebuilds the library.

## Our C: `c/shim/`

| File | Contents |
|---|---|
| `lc_crypto.c` | The binding functions declared in `LeanChat/Trust/FFI.lean`: one function per primitive, with no parsing and no state. Input lengths are checked in C as well |
| `lc_random.c` | OS randomness: `BCryptGenRandom` (Windows), `getrandom` (Linux), `getentropy` (macOS). Declared locally because the build is freestanding |
| `lc_tls.c` | The TLS bindings (Stages 20, 21): BearSSL's SSL engine (server with an EC key; client checking the server with `x509_minimal` and trust anchors, or capturing the server's key for Lean to check against a pin, through a small X.509 class over `br_x509_decoder`), its buffer calls, and its memory: one structure per connection inside a Lean `ByteArray` held by an external object, wiped when freed. The only stateful C; it parses nothing itself (BearSSL's engine parses the TLS traffic) |
| `bearssl_portable.c` | Replacements for the excluded BearSSL files (see above) |
