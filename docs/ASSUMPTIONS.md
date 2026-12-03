# Assumptions register

Every assumption that lean-chat's correctness or security relies on, and that is not proved in Lean, is
listed here. Each one has a formal counterpart in `LeanChat/Trust/` (see `docs/PLAN.md` §6.4). The
`trust-report` executable checks mechanically that:

- foreign code (`@[extern]`), implementation overrides (`@[implemented_by]`) and `opaque` constants appear
  only in `LeanChat.Trust.*`;
- no `axiom` is declared, so assumptions enter theorems only as explicit hypotheses;
- no declaration depends on `sorry` or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## Status

Stage 1: the audit exists and passes, and the register is empty. The library has no trust-boundary
declarations yet.

| Assumption | Lean name | Kind | Introduced | Justification |
|---|---|---|---|---|
| — | — | — | — | — |

## Planned entries

| Assumption | Lean name | Stage |
|---|---|---|
| Hash, AES, X25519 and Ed25519 bindings call the vendored C correctly | `LeanChat.Trust.FFI.*` | 3–4 |
| Functional contracts of the primitives (AES inverse, Ed25519 correctness, X25519 agreement, output sizes) | `LeanChat.Trust.Contracts.*` | 4 |
| OS randomness is fresh and unpredictable | `LeanChat.Trust.Environment.rngFresh` | 4 |
| Pinned contact keys are genuine | `LeanChat.Trust.Environment.keyBinding` | 18 |
| Honest users' secret-key files are not readable by the attacker | `LeanChat.Trust.Environment.localSecrecy` | 15 |
| An honest client's seen-set is never rolled back or deleted; one client state (device) per key | `LeanChat.Trust.Environment.localStateIntegrity` | 15 |
| Honest users never produce lean-chat-tagged signatures outside lean-chat | `LeanChat.Trust.Environment.signatureDomain` | 14 |
| TLS engine bindings | `LeanChat.Trust.FFI.Tls*` | 20 |
| Concrete executions correspond to symbolic Dolev–Yao traces | `LeanChat.Trust.DolevYao.DolevYaoSound` | 30 |

## Outside the formal register (trusted computing base, prose only)

- The Lean kernel, the Lean compiler and runtime (including libuv and `IO.getRandomBytes`), and `Std`.
- The clang/lld bundled with the Lean toolchain.
- The operating system.
