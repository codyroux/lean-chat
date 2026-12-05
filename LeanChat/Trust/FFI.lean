/-!
# Foreign function interface — the C trust boundary

**Every `@[extern]` declaration in lean-chat lives in this file**, and nowhere else. `trust-report`
enforces this (see `Audit/TrustBoundary.lean`).

Each declaration below is an `opaque` constant. Inside Lean's logic it is an *arbitrary* function of the
stated type: proofs can assume nothing about it except the properties stated as explicit hypotheses in
`LeanChat.Trust.Contracts`. At run time it calls the named C function in `c/shim/`, which calls the
vendored library.

Conventions (checked by review of `c/shim/`; see `docs/ASSUMPTIONS.md`):
* Inputs are borrowed (`@&`): the C side never frees, retains or modifies them.
* Every C function checks its input lengths and returns an empty array (or `false`) if they are
  wrong, so no input can cause an out-of-bounds memory access. The *meaningful* preconditions are
  stated per declaration. The typed wrappers in `LeanChat.Crypto.*` enforce them statically, and the
  rest of the code base uses only the wrappers.
* Outputs are fresh `ByteArray`s.
* Secret intermediate values are wiped in C before returning.

| Lean | C symbol | Library | Specification |
|---|---|---|---|
| `sha1` | `lc_sha1` | BearSSL 0.6 | FIPS 180-4 |
| `sha256` | `lc_sha256` | BearSSL 0.6 | FIPS 180-4 |
| `sha512` | `lc_sha512` | BearSSL 0.6 | FIPS 180-4 |
| `aesEncryptBlock`, `aesDecryptBlock` | `lc_aes_encrypt_block`, `lc_aes_decrypt_block` | BearSSL 0.6 `aes_ct64` | FIPS 197 |
| `x25519` | `lc_x25519` | Monocypher 4.0.3 | RFC 7748 §5 |
| `ed25519PublicKey`, `ed25519Sign`, `ed25519Verify` | `lc_ed25519_*` | Monocypher 4.0.3 (SHA-512 variant) | RFC 8032 §5.1 |
| `randomBytes` | `lc_random_bytes` | the OS CSPRNG | `BCryptGenRandom` / `getrandom` / `getentropy` |
| `tlsServerNew`, `tlsClientNew`, `tlsServerKey`, `tlsState`, `tlsLastError`, `tlsTakeRecords`, `tlsPutRecords`, `tlsTakeApp`, `tlsPutApp`, `tlsFlush`, `tlsClose` | `lc_tls_*` (`c/shim/lc_tls.c`) | BearSSL 0.6 SSL engine | TLS 1.2 (RFC 5246) |

**TLS** is the exception to "no state": a `TlsEngine` is a BearSSL engine, a state machine over buffers
that never touches the network (`LeanChat.Net.Tls` moves the bytes). Its functions are `IO` actions,
since each one changes the engine. TLS is defence in depth (`docs/PLAN.md` §4): no theorem depends on
it, so `LeanChat.Trust.Contracts` states nothing about these functions.
-/

namespace LeanChat.Trust.FFI

/-! ## Hashes -/

/-- SHA-1 (FIPS 180-4). No preconditions. Output: 20 bytes. C: `lc_sha1`. -/
@[extern "lc_sha1"]
opaque sha1 (data : @& ByteArray) : ByteArray

/-- SHA-256 (FIPS 180-4). No preconditions. Output: 32 bytes. C: `lc_sha256`. -/
@[extern "lc_sha256"]
opaque sha256 (data : @& ByteArray) : ByteArray

/-- SHA-512 (FIPS 180-4). No preconditions. Output: 64 bytes. C: `lc_sha512`. -/
@[extern "lc_sha512"]
opaque sha512 (data : @& ByteArray) : ByteArray

/-! ## AES -/

/--
AES block encryption (FIPS 197) of one 16-byte block.
* Preconditions: `key.size ∈ {16, 24, 32}` (AES-128/192/256), `block.size = 16`.
* Output: 16 bytes (empty if the preconditions fail).
* C: `lc_aes_encrypt_block` → BearSSL `br_aes_ct64_cbcenc_*` on one block with a zero IV.
-/
@[extern "lc_aes_encrypt_block"]
opaque aesEncryptBlock (key block : @& ByteArray) : ByteArray

/--
AES block decryption (FIPS 197) of one 16-byte block. Preconditions and output as `aesEncryptBlock`.
C: `lc_aes_decrypt_block` → BearSSL `br_aes_ct64_cbcdec_*` on one block with a zero IV.
-/
@[extern "lc_aes_decrypt_block"]
opaque aesDecryptBlock (key block : @& ByteArray) : ByteArray

/-! ## Curve25519 -/

/--
X25519 (RFC 7748 §5): the u-coordinate of `[clamp(scalar)] · point`.
* Preconditions: `scalar.size = 32`, `point.size = 32`.
* Output: 32 bytes (empty if the preconditions fail).
* C: `lc_x25519` → Monocypher `crypto_x25519`.
-/
@[extern "lc_x25519"]
opaque x25519 (scalar point : @& ByteArray) : ByteArray

/--
Ed25519 public key (RFC 8032 §5.1.5) of a 32-byte secret seed.
* Preconditions: `seed.size = 32`. Output: 32 bytes (empty if the precondition fails).
* C: `lc_ed25519_public_key` → Monocypher `crypto_ed25519_key_pair` (on a copy of the seed, which it wipes).
-/
@[extern "lc_ed25519_public_key"]
opaque ed25519PublicKey (seed : @& ByteArray) : ByteArray

/--
Ed25519 signature (RFC 8032 §5.1.6) of `message` under the 32-byte secret seed.
* Preconditions: `seed.size = 32`. Output: 64 bytes (empty if the precondition fails).
* C: `lc_ed25519_sign` → Monocypher `crypto_ed25519_key_pair` + `crypto_ed25519_sign`.
-/
@[extern "lc_ed25519_sign"]
opaque ed25519Sign (seed message : @& ByteArray) : ByteArray

/--
Ed25519 verification (RFC 8032 §5.1.7). `true` iff `signature` is a valid signature of `message` under
`publicKey`. Returns `false` unless `publicKey.size = 32` and `signature.size = 64`.
C: `lc_ed25519_verify` → Monocypher `crypto_ed25519_check`.
-/
@[extern "lc_ed25519_verify"]
opaque ed25519Verify (publicKey message signature : @& ByteArray) : Bool

/-! ## Randomness -/

/--
`n` bytes from the operating system's cryptographically secure random number generator
(Windows `BCryptGenRandom`, Linux `getrandom`, macOS `getentropy`).

Used instead of `IO.getRandomBytes`, which Lean documents as not necessarily cryptographically secure.
Fails (as an IO error) if `n > 2^20` or if the OS source fails; never returns partial output.
It is an `IO` action so the compiler can never merge two calls into one.
C: `lc_random_bytes`.
-/
@[extern "lc_random_bytes"]
opaque randomBytes (n : USize) : IO ByteArray

/-! ## TLS (BearSSL's SSL engine) -/

/-- A BearSSL TLS 1.2 engine (server or client) with its buffers, certificates and keys. Freed, and
    its memory wiped, when no longer referenced. Used by one task at a time. -/
opaque TlsEngine.Pointed : NonemptyType

/-- A BearSSL TLS engine (see `TlsEngine.Pointed`). -/
def TlsEngine : Type := TlsEngine.Pointed.type

instance : Nonempty TlsEngine := TlsEngine.Pointed.property

/--
A TLS 1.2 server engine, ready for a client's hello (`br_ssl_server_init_full_ec`, then
`br_ssl_server_reset`). Renegotiation is disabled.
* `chain`: the certificate chain, DER, the server's certificate first (1 to 8, at most 32 KiB in all).
* `issuerRsa`: `1` if the server's certificate was signed with an RSA key, `0` for EC (it matters only
  for the static-ECDH suites).
* `curve`, `key`: the server's EC private key: curve (23 P-256, 24 P-384, 25 P-521) and scalar
  (big-endian).
* `seed`: at least 32 bytes from the OS CSPRNG (BearSSL's own OS source is compiled out).
Fails (IO error) on anything else. C: `lc_tls_server_new`.
-/
@[extern "lc_tls_server_new"]
opaque tlsServerNew (chain : @& Array ByteArray) (issuerRsa : UInt8) (curve : UInt32) (key : @& ByteArray)
  (seed : @& ByteArray) : IO TlsEngine

/--
A TLS 1.2 client engine. How it checks the server depends on `anchors`:
* **Trust anchors** (`anchors` non-empty: CA certificates, DER, at most 8): BearSSL's `x509_minimal`
  validates the server's chain up to one of them, at the date `days` (since 1 January of year 0,
  Gregorian) and `seconds` (since midnight), and checks that the certificate names `serverName`.
* **Capture** (`anchors` empty): the server's key is accepted, whatever certificate carries it, and
  can be read with `tlsServerKey` once the handshake is done. **The caller must check it before
  sending or accepting any data** (`LeanChat.Net.Tls` compares its hash with the pin).
`serverName` is also sent as SNI unless empty (at most 255 bytes). `seed` as for `tlsServerNew`.
Fails (IO error) if an anchor cannot be decoded. C: `lc_tls_client_new`.
-/
@[extern "lc_tls_client_new"]
opaque tlsClientNew (serverName : @& String) (anchors : @& Array ByteArray) (days seconds : UInt32)
  (seed : @& ByteArray) : IO TlsEngine

/-- The server's public key, as the client engine's certificate check passed it to the engine:
    `[2, curve] ++ point` for EC, `[1, len(n) / 256, len(n) % 256] ++ n ++ e` for RSA; empty for a
    server engine or before the check. C: `lc_tls_server_key`. -/
@[extern "lc_tls_server_key"]
opaque tlsServerKey (e : @& TlsEngine) : IO ByteArray

/-- The engine's state flags (`br_ssl_engine_current_state`): 1 closed, 2 records to send, 4 ready for
    records, 8 ready for plaintext to send, 16 plaintext received. C: `lc_tls_state`. -/
@[extern "lc_tls_state"]
opaque tlsState (e : @& TlsEngine) : IO UInt32

/-- The engine's error code, 0 if none (`br_ssl_engine_last_error`). C: `lc_tls_last_error`. -/
@[extern "lc_tls_last_error"]
opaque tlsLastError (e : @& TlsEngine) : IO UInt32

/-- The records the engine has ready to send, now taken out of it (empty if none). C:
    `lc_tls_take_records` (`sendrec_buf` + `sendrec_ack`). -/
@[extern "lc_tls_take_records"]
opaque tlsTakeRecords (e : @& TlsEngine) : IO ByteArray

/-- Give the engine received bytes `data[offset..]`, as many as it takes now; returns how many (0 if
    it takes none, or `offset ≥ data.size`). C: `lc_tls_put_records` (`recvrec_buf` + `recvrec_ack`). -/
@[extern "lc_tls_put_records"]
opaque tlsPutRecords (e : @& TlsEngine) (data : @& ByteArray) (offset : USize) : IO USize

/-- The plaintext the engine has received, now taken out of it (empty if none). C: `lc_tls_take_app`. -/
@[extern "lc_tls_take_app"]
opaque tlsTakeApp (e : @& TlsEngine) : IO ByteArray

/-- Give the engine plaintext to send, `data[offset..]`, as much as it takes now; returns how much.
    C: `lc_tls_put_app` (`sendapp_buf` + `sendapp_ack`). -/
@[extern "lc_tls_put_app"]
opaque tlsPutApp (e : @& TlsEngine) (data : @& ByteArray) (offset : USize) : IO USize

/-- Make the buffered plaintext into a record now (`br_ssl_engine_flush`). C: `lc_tls_flush`. -/
@[extern "lc_tls_flush"]
opaque tlsFlush (e : @& TlsEngine) : IO Unit

/-- Start closing: queue a `close_notify` alert (`br_ssl_engine_close`). C: `lc_tls_close`. -/
@[extern "lc_tls_close"]
opaque tlsClose (e : @& TlsEngine) : IO Unit

end LeanChat.Trust.FFI
