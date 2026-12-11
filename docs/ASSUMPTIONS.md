# Assumptions register

Every assumption that lean-chat's correctness or security relies on, and that is not proved in Lean, is
listed here. Each one has a formal counterpart in `LeanChat/Trust/` (see `docs/PLAN.md` §6.4). The
`trust-report` executable checks mechanically that:

- foreign code (`@[extern]`), implementation overrides (`@[implemented_by]`) and `opaque` constants appear
  only in `LeanChat.Trust.*`;
- no `axiom` is declared, so assumptions enter theorems only as explicit hypotheses;
- no declaration depends on `sorry` or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

It lists every stated assumption: each `Prop`-valued definition or structure under `LeanChat.Trust`.
For each documented theorem of `LeanChat.Security`, it prints the assumptions its statement takes and
its axioms.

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

Stated as `Prop`s and used only as explicit hypotheses (bundled as `Primitives`). Each is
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

### The environment and the cryptography (`LeanChat/Trust/Assumptions.lean`)

The security theorems of `LeanChat/Security.lean` are about runs of the concrete code in a deployment
(`Security.World`, `Security.Exec`, in `LeanChat/Security/Execution.lean`, which states no
assumption). These are the assumptions they take. `Assumptions` bundles those that `authenticity`,
`confidentiality` and `delivered_only_to` need. What each theorem takes is printed by `trust-report`
("Theorems of LeanChat.Security").

| Lean name | Statement | How it is justified |
|---|---|---|
| `Environment.keyBinding` | Every key a user has pinned **out of band** is the genuine key of the user whose fingerprint it is pinned under | Users compare the lean-chat fingerprint out of band (D7; `contact fetch` asks for it, Stage 18). Relies on SHA-256 second-preimage resistance. Keys pinned later by rotation need no assumption: they are keys of the deployment (`Exec.pins_genuine`), and, as long as no key they were rotated from is leaked, keys of the same person (`pins_owned`, Stage 45) |
| `Environment.localSecrecy` | Honest users' secret keys are not leaked | OS file permissions on the profile; out of lean-chat's control |
| `Environment.rngFresh` | No sender uses a message id twice | 16-byte ids from the OS CSPRNG (`Crypto.Random`, over `randomBytes`; since Stage 48 also for `freshId`, and a reference rule keeps `IO.getRandomBytes` and `IO.rand` out of `LeanChat`); a repeat has probability about n²/2¹²⁹ |
| `Environment.signatureDomain` | Signatures an honest key makes outside lean-chat never carry a lean-chat tag: neither the chat tag nor (Stage 45) the rotation tag | The tags (`protocol@lean-chat=v1`, `rotation@lean-chat=v1`) are notations that ordinary gpg signing never adds. Within lean-chat (Stage 48, red-team F3), only the protocol makes them: the chat tag only through `Concrete.scheme` (called by `compose`, on an envelope it encoded) and the guarded developer signing, the rotation tag only through `rotateTo` (`trust-report`'s reference rules). `lean-chat dev pgp-sign` and `dev seal` sign without a tag unless given `--chat-tag`, which refuses envelopes and notices (`devSignTagged_not_received`: no client accepts a message holding such a signature). What remains is a user who signs envelope bytes by hand with gpg and the lean-chat notation |
| `Environment.localStateIntegrity` | An honest client's state records every message it delivered with a key (so the number it expects from each sender at that key is the run's) | Durable atomic writes of the inbox, from which the counters are read, and the profile lock (Stage 15). Since Stage 47 the inbox counts per sender and receiving key, so one profile holds it for its current key and its former ones at once (`receiveOne_exec`). The assumption covers what the code cannot: restoring an old backup, or using a key from two profiles or devices |
| `Environment.sendStateIntegrity` | An honest client numbers its next message to each contact with how many it sent that contact (Stage 34) | `sent.json` holds the counters and is written, with the message in the outbox, before the message leaves (D11). The assumption covers what the code cannot: restoring an old backup, or sending from two profiles or devices with one key |
| `Environment.wellFormedKeys` | Honest users' keys are as `lean-chat keygen` makes them: a consistent Ed25519 primary key and exactly one decryption subkey, a consistent Cv25519 key the public key offers for encryption (`Concrete.SenderOk`, `Concrete.RecipientOk`) | Used only by `readDerivable_replay` and `readDerivable_of_rest` (Stage 40), not by the security theorems. `keygen` makes such keys, and the `protocol-honest` suite checks the test keys, including a gpg-made one (Dana). A gpg key with several encryption subkeys does not meet it: replays to such a user fall back on `ReadDerivableRest` |
| `DolevYao.ReadDerivable` | In deployment `w`, in every run of the concrete code (with `keyBinding`, `localSecrecy`, `signatureDomain`), whatever bytes an honest client accepts at the next step read (`readWire`, with that step's `readingAt`) as a term the attacker can build from what it has seen in the run's abstraction (`abstract`), after inventing the step's fresh values. About one message at a time (Stage 39, in place of `DolevYaoSound`) | **The cryptographic assumption**; it cannot be proved in Lean. Justified by the security of Ed25519 (EUF-CMA), ECDH Cv25519 with AES key wrap, and SEIPDv1 with a strict MDC check (as authenticated encryption), with fresh unpredictable randomness, and by computational-soundness results for Dolev–Yao models, whose simulators read bytes the same way. What used to be assumed with it is proved: `Security.dolevYaoSound` derives `DolevYaoSound` (every run has a symbolic counterpart with the same `sent`, `delivered` and `skipped` events, the attacker holding exactly the leaked keys) from it, by `compose_read` and `receive_read` (Stage 37: honest messages simulate) and the abstraction of a run (Stage 38). Of the assumption itself, Stage 40 proves the cases that need no cryptography: a message whose sender is leaked (`readDerivable_leaked`) and a replay of an honest send's bytes to its recipient (`readDerivable_replay`, under the primitive contracts and `wellFormedKeys`). `readDerivable_of_rest` shows that what remains, `ReadDerivableRest`, suffices: an accepted message from a sender that is not leaked, whose bytes are not an honest send's. For an honest sender that is **unforgeability** (an envelope it never composed is never accepted) and **IND-CCA** (another encryption of its envelope reads as a term the attacker can build only if it learned the plaintext or the session key). A user who is neither honest nor leaked is, for the model, one who never signs chat messages, and should be counted as leaked. It also takes the data honest keys sign outside lean-chat to be known to the attacker, as the symbolic `oracle` rule does |
| `DolevYao.RotationDerivable` | In deployment `w`, in every run of the concrete code (with `keyBinding`, `localSecrecy`, `signatureDomain`), a rotation notice an honest client adopts, moving its pin of `A` to `A'`, has a term the attacker can build from the run's abstraction: `rotSig A A'` (Stage 44) | **Cryptographic**, like `ReadDerivable`: the unforgeability of Ed25519, the rotation tag keeping notices apart from chat messages and from what keys sign elsewhere. Proved for a key that is leaked (`rotationDerivable_leaked`) and for a notice the key's owner made (`rotationDerivable_honest`); `rotationDerivable_of_rest` shows that what remains, `RotationDerivableRest`, suffices: a notice from a key that is not leaked, naming a successor it never named, is never adopted |
| `Assumptions` | The bundle: `ReadDerivable`, `RotationDerivable`, `keyBinding`, `localSecrecy`, `signatureDomain`, `rngFresh` | — |

**Known problem (red-team round 2, S1).** `ReadDerivable` and `RotationDerivable`, as stated, are
false in every deployment where two honest users talk. Each claims, for every run of the concrete
code, that what a client accepts is something the attacker could build. But `Exec` lets a client
receive any bytes, and a valid forgery exists as a byte string even though no one can compute it.
Cryptography says such a run occurs with negligible probability; these statements say it never
occurs. So `Assumptions` cannot hold, and the theorems that take it are vacuous. Stage 53 (PLAN
§10.6) replaces both with `NoForgery w evs`, a property of one run, and proves it can hold.

**Clocks** (Stage 36) are not an assumption of any theorem. `delivered_fresh` and
`delivered_within` are about the clock readings the run records: the receiver's at delivery, and
the time the sender signed. That a message is refused when it is more than 30 days old *in real time*
holds if both users' clocks are roughly right; a receiver whose clock is far behind accepts old
messages, and one far ahead refuses recent ones.

`no_replay` and `deliveries_le_one` take no assumption: they follow from check 6 of the concrete
code. `accept_exec` takes `localStateIntegrity`: under it, the client's `accept` is the receiving
step of the model; `receiveOne_exec`, `release_exec` and `skipRelease_exec` take it for every key of
a profile (Stage 47); `send_exec` takes `sendStateIntegrity`: under it, the client's `prepareSend` is the
sending step. The ordering theorems on bytes (`delivered_prefix`, `delivered_except_skips`) take
`Assumptions`, through `authenticity`; that delivered numbers increase takes none.
`docs/SECURITY_PROOF.md` explains each theorem and what is not claimed.

The user-facing assumptions (`keyBinding`, `localSecrecy`, `localStateIntegrity`) are explained to
users, with what they must do, in `docs/USER-GUIDE.md` ("What lean-chat protects, and what it does
not").

The test suite checks this file against the report: every assumption `trust-report` lists is named
here (`trust-boundary` suite).

## Outside the formal register (trusted computing base, prose only)

- The Lean kernel, the Lean compiler and runtime (including libuv), and `Std`. lean-chat does not use
  `IO.getRandomBytes` or `IO.rand`, which Lean documents as not necessarily cryptographically secure
  (checked by `trust-report` since Stage 48; before it, `freshId` did, red-team F7a).
- The clang/lld bundled with the Lean toolchain.
- The vendored C libraries themselves (Monocypher 4.0.3, BearSSL 0.6, including its TLS engine), compiled as described in
  `c/VENDORED.md`; the five libc functions declared in `c/include/string.h`; and the OS randomness
  function declared in `c/shim/lc_random.c`.
- The operating system.
