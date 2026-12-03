/-!
# Foreign function interface — the C trust boundary

**Every `@[extern]` declaration in lean-chat lives in this file**, and nowhere else. `trust-report`
enforces this (see `Audit/TrustBoundary.lean`).

Each declaration below is an `opaque` constant. Inside Lean's logic it is an *arbitrary* function of the
stated type: proofs can assume nothing about it except what `LeanChat.Trust.Contracts` (Stage 4) states
as explicit hypotheses. At run time it calls the named C function in `c/shim/lc_crypto.c`, which calls
the vendored library.

Conventions:
* Inputs are borrowed (`@&`), and the C side never retains them.
* The C side does not check lengths. Callers must meet each declaration's stated preconditions. The typed
  wrappers in `LeanChat.Crypto.*` do that, and the rest of the code base uses only the wrappers.
* Outputs are fresh `ByteArray`s.

| Lean | C symbol | Library | Specification |
|---|---|---|---|
| `sha256` | `lc_sha256` | BearSSL 0.6 `br_sha256_*` | FIPS 180-4 |
-/

namespace LeanChat.Trust.FFI

/--
SHA-256 (FIPS 180-4) of `data`.
* C: `lc_sha256` → BearSSL `br_sha256_init` / `br_sha256_update` / `br_sha256_out`.
* Preconditions: none.
* Output: 32 bytes.
-/
@[extern "lc_sha256"]
opaque sha256 (data : @& ByteArray) : ByteArray

end LeanChat.Trust.FFI
