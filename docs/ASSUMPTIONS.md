# Assumptions register

Every assumption that lean-chat's correctness or security relies on, and that is not proved in Lean, is
listed here. Each one has a formal counterpart in `LeanChat/Trust/` (see `docs/PLAN.md` §6.4). The
`trust-report` executable checks mechanically that:

- foreign code (`@[extern]`), implementation overrides (`@[implemented_by]`) and `opaque` constants appear
  only in `LeanChat.Trust.*`;
- no `axiom` is declared, so assumptions enter theorems only as explicit hypotheses;
- no declaration depends on `sorry` or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## Status

`lake exe trust-report` prints the current list from the compiled library. The table below must match it.

### C bindings (`LeanChat/Trust/FFI.lean` → `c/shim/`)

Each binding is assumed to call the named library function correctly. Inputs are borrowed (never freed,
retained or written to), outputs are fresh, input lengths are checked in C, and secrets are wiped. This
rests on review of `c/shim/` plus the tests listed.

| Lean name | C | Library | Evidence |
|---|---|---|---|
| `sha1`, `sha256`, `sha512` | `lc_sha*` | BearSSL 0.6 | FIPS 180-4 examples (`Test/Vectors/Hash.lean`, `Primitives.lean`) |
| `aesEncryptBlock`, `aesDecryptBlock` | `lc_aes_*_block` | BearSSL 0.6 `aes_ct64` | FIPS 197 C.1–C.3 |
| `x25519` | `lc_x25519` | Monocypher 4.0.3 | RFC 7748 §5.2 (incl. 1,000 iterations), §6.1; agrees with OpenSSL |
| `ed25519PublicKey`, `ed25519Sign`, `ed25519Verify` | `lc_ed25519_*` | Monocypher 4.0.3 | RFC 8032 §7.1 (all 5 vectors); interoperates with OpenSSL both ways |
| `randomBytes` | `lc_random_bytes` | OS: `BCryptGenRandom` / `getrandom` / `getentropy` | Size, distinctness and bit-balance tests. Its unpredictability is an assumption about the OS |
| `tlsServerNew`, `tlsClientNew`, `tlsServerKey`, `tlsState`, `tlsLastError`, `tlsTakeRecords`, `tlsPutRecords`, `tlsTakeApp`, `tlsPutApp`, `tlsFlush`, `tlsClose` (and the opaque type `TlsEngine.Pointed`) | `lc_tls_*` (`c/shim/lc_tls.c`) | BearSSL 0.6 SSL engine (TLS 1.2) | Handshakes with curl and OpenSSL; in-memory engine pairs: data both ways, the captured server key re-encoding to the certificate's, trust anchors (name, date, issuer), a changed record rejected; bad parameters refused; pins equal to openssl's and accepted by curl (`Test/Net/Tls.lean`). **Not used by any theorem**: TLS is defence in depth (`docs/PLAN.md` §4) |

All primitive bindings: `Test/Unit/Contracts.lean` checks length guards (`c-guards`) and that inputs
are not modified (`borrowing`). The borrowing test was checked to catch a shim that passes Monocypher the
borrowed seed.

### Functional contracts (`LeanChat/Trust/Contracts.lean`)

Stated as `Prop`s and used only as explicit hypotheses (bundled as `Contracts.Primitives`). Each is
checked on random inputs by the `contracts` suite, in a check of the same name.

| Lean name | Statement |
|---|---|
| `HashSizes` | SHA-1/256/512 digests are 20/32/64 bytes |
| `AesSizes` | AES maps 16-byte blocks to 16-byte blocks under valid keys |
| `AesInverse` | AES decryption and encryption are inverse permutations |
| `X25519Size` | X25519 outputs 32 bytes |
| `X25519Agree` | `X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9))` |
| `Ed25519Sizes` | Public keys are 32 bytes, signatures 64 |
| `Ed25519Correct` | Honest signatures verify under the matching public key |

Theorems currently using them: `Crypto.Aes.decryptBlock_encryptBlock`,
`Crypto.Aes.encryptBlock_decryptBlock`, `Crypto.X25519.agree`, `Crypto.Ed25519.verify_sign`,
`Crypto.Cfb.encryptList_isSome`, `Crypto.KeyWrap.unwrapList_wrapList` and `Crypto.KeyWrap.unwrap_wrap`.

CFB decryption's correctness (`Crypto.Cfb.decryptList_encryptList`) needs no contract. CFB uses only
the cipher's encryption direction, and only needs it to be a function.

## Planned entries

| Assumption | Lean name | Stage |
|---|---|---|
| OS randomness is fresh and unpredictable (in the model: freshness of generated atoms) | `LeanChat.Trust.Environment.rngFresh` | 25 |
| Pinned contact keys are genuine | `LeanChat.Trust.Environment.keyBinding` | 18 |
| Honest users' secret-key files are not readable by the attacker | `LeanChat.Trust.Environment.localSecrecy` | 15 |
| An honest client's seen-set is never rolled back or deleted; one client state (device) per key | `LeanChat.Trust.Environment.localStateIntegrity` | 15 |
| Honest users never produce lean-chat-tagged signatures outside lean-chat | `LeanChat.Trust.Environment.signatureDomain` | 14 |
| Concrete executions correspond to symbolic Dolev–Yao traces | `LeanChat.Trust.DolevYao.DolevYaoSound` | 30 |

The user-facing assumptions (`keyBinding`, `localSecrecy`, `localStateIntegrity`) are explained to
users, with what they must do, in `docs/USER-GUIDE.md` ("What lean-chat protects, and what it does
not").

## Outside the formal register (trusted computing base, prose only)

- The Lean kernel, the Lean compiler and runtime (including libuv), and `Std`. lean-chat does not use
  `IO.getRandomBytes`, which Lean documents as not necessarily cryptographically secure.
- The clang/lld bundled with the Lean toolchain.
- The vendored C libraries themselves (Monocypher 4.0.3, BearSSL 0.6, including its TLS engine), compiled as described in
  `c/VENDORED.md`; the five libc functions declared in `c/include/string.h`; and the OS randomness
  function declared in `c/shim/lc_random.c`.
- The operating system.
