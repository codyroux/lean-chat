# lean-chat — Project Plan

A simple but fully working end-to-end-encrypted chat **server + client**, written almost entirely
in Lean 4. It uses **OpenPGP (PGP) keys** to sign and encrypt messages over HTTP/HTTPS, and comes with a
**machine-checked proof**. Under an explicit Dolev–Yao assumption about the cryptography, the proof shows:

1. **Confidentiality:** a chat message can only be read by its intended recipient.
2. **Authenticity:** a signed message cannot be forged. If Bob's client accepts a message as coming from
   Alice, then Alice really sent that exact message, to Bob.

Every assumption about code or systems outside Lean is stated as a Lean definition and kept in **one
place** (`LeanChat/Trust/`), and a tool checks this mechanically.

> Toolchain is pinned to `leanprover/lean4:v4.36.0` (see `lean-toolchain`).

**Progress**

| Stage | Status | Notes |
|---|---|---|
| S01 Project skeleton & CI | ✅ done | The trust-boundary audit already enforces rules 1–3 of §6.4 and is tested against a violation fixture |
| S02 Bytes, encodings, ASCII armor | ✅ done | `dev dearmor` and `dev armor` match gpg in both directions; roundtrip proofs for hex, base64 and big-endian |
| S03 C build pipeline + first primitive | ✅ done | Monocypher 4.0.3 + BearSSL 0.6 vendored with verified hashes; compiled freestanding with the bundled clang (`c/VENDORED.md`); `dev sha256` matches `sha256sum` |
| S04 All primitives + trust boundary tooling | ✅ done | **M1 reached:** every primitive passes official vectors, and Ed25519/X25519 agree with OpenSSL both ways. Contracts stated and used in proofs. `trust-report` lists externs and stated assumptions. OS CSPRNG bound directly (see §4) |
| S05 Block-cipher modes in Lean | ✅ done | CFB-128 + SEIPDv1 framing, AES-KW + PKCS#5, constant-time compare, all with inverse proofs (CFB's needs no contract). Match OpenSSL and RFC 3394 |
| S06 Packet framing, MPIs, OIDs, packet dump | ✅ done | Both header formats, all length forms incl. partial chunks; `pgp-dump` header lines identical to `gpg --list-packets` on every fixture; packet-stream, MPI and OID roundtrip proofs |
| S07 Public key packets & fingerprints | ✅ done | Profile keys (EdDSALegacy, ECDH Cv25519 + KDF) parsed fail-closed; fingerprints, key IDs and `--list-packets` key details identical to gpg's; RFC 9580 §A.1 sample key; parse/encode proofs (a parsed key re-encodes to its input, so its fingerprint is that of the input) |
| S08 Signatures (parse, hash, verify) | ✅ done | Subpackets (hashed/unhashed, critical, notations, chat tag), hashing for document, certification and subkey-binding signatures, EdDSALegacy sign and verify. gpg's self-signatures, detached, inline and text-mode signatures verify; signature listings identical to gpg's; RFC 9580 §A.2 passes; bit-flip sweep. Proofs: subpacket and signature roundtrips, canonical re-encoding, honest signatures verify (under the Ed25519 contract) |
| S09 Key generation & transferable keys | ✅ done | `lean-chat keygen`; unprotected secret keys parsed fail-closed (checksum, canonical form, secret must match public key); gpg imports our public and secret keys, reports all signatures good, lists our packets exactly as we do, signs with our key (we verify) and decrypts to our subkey. lean-chat fingerprint (D7). Proofs: secret key roundtrip and canonical re-encoding |
| S10 Signed messages | ✅ done | One-pass signature + literal data + signature, read strictly (compression refused). Our signed messages carry the chat tag; gpg verifies them, shows the notation and lists them as we do. gpg's signed messages (binary, text mode, streamed) verify and are reported as untagged. Proofs: literal, one-pass and signed-message roundtrips; honest messages verify and carry the tag (under the Ed25519 contract) |
| S11 Encryption & decryption | ✅ done | ECDH Cv25519 session keys (X25519, KDF, AES key wrap) and SEIPDv1 with MDC, checked in constant time before any plaintext is released. gpg decrypts ours (good MDC); we decrypt gpg's: streamed, hidden recipient, two recipients, signed and encrypted. Refused: compressed content, data without MDC, AEAD, password encryption, every bit flip that would change the plaintext. Proofs: PKESK roundtrip; the recipient recovers the session key and the plaintext (under the contracts) |
| S12 Strict message grammar + codec proofs | ✅ done | **M2 reached.** `PKESK⁺ SEIPD{ OPS Literal Sig }` parsed strictly outside and inside (gpg's framings accepted, everything else refused); `dev seal`/`dev open`. gpg opens our sealed message (good MDC, good signature, notation), and we open gpg's. Proofs: parse ∘ serialize = id, so serialization is injective; seal/open theorem: a sealed message parses back, opens to the sealed data, and passes `verifyChatMessage` under the sender's key (under the contracts) |
| S13 Interop matrix & mutation testing | ✅ done | `scripts/interop-gpg.sh`: all 8 cells green (and lean-chat using gpg-made secret keys), also run in CI. Cross-context replay: a gpg-signed valid envelope (no tag) and a tag patched into the unhashed area are rejected at check 3. 11 058 mutations of four sample messages: none yields a different accepted message. Fuzzing of every parser. The chat envelope codec (from S14) with proofs. Plausible replaced by fuzzing (see S13) |
| S14 Protocol core (generic) + concrete instance | ✅ done | `Protocol.Scheme`, `Protocol.Core` (`compose`; `receive` with checks 1–6 and a reason for each rejection), `Protocol.Concrete` over OpenPGP, with contacts and a JSON seen-set. Attack suite: every attack rejected by its check, reasons printed. Proofs: `receive` accepts exactly when checks 1–6 hold (for any scheme); honest runs are accepted (for any correct scheme), and the OpenPGP scheme is correct (under the contracts), so the client's own code accepts honest messages |
| S15 Client store & offline mode | ✅ done | Profiles in `~/.lean-chat/<profile>/`; `keygen` (or `keygen --import` of a gpg key), `whoami`, `export-key`, `contact add/list/remove` (pinning a checked fingerprint), `seal`, `open`. Keys checked before use: good self-signatures only, expiration enforced. Pure `accept`, proved: the seen-set contains every delivered message, none is delivered twice. Seen-set written (temp file, rename) before the inbox, both before showing; crash injection at every step; a profile lock, tested across processes. Offline chat with a gpg-made key in the interop script |
| S16 HTTP server | ✅ done | `lean-chat-server serve` on `Std.Http.Server`: the §2.1 API as a pure function (`Server.route`) behind a thin handler, in-memory store under a mutex, body and message size limits, one JSON log line per request. Tested pure, through the HTTP/1.1 parser in memory, and as a separate process over TCP; `curl` demo. Proof: a stored message is in the next fetch |
| S17 HTTP client | ✅ done | `Net.HttpClient` on `Std.Http`'s H1 machine in its client direction, over `Std.Async.TCP`: one request per connection, fixed-length, chunked and read-to-end bodies, time limits on lookup, connect and the whole exchange, a response size limit. `Net.Url` (strict `http://`/`https://` URLs), `Client.Remote` (typed calls to the §2.1 API), `dev http-get`/`http-post`. Tested pure (byte by byte, malformed, truncated, oversized), over sockets against the server and fake servers (silent, slow, hanging up, flooding), and as processes. Proof: the body kept in memory never exceeds the limit |
| S18 Online chat (MVP) | ✅ done | **M3 reached:** `register`, `contact fetch` (pinned only with the fingerprint the contact gave: `--fingerprint`, or `yes` at a terminal), `send`, `inbox`; two profiles chat through `lean-chat-server`. Every fetched message goes through `Client.accept`: a re-delivered message is a replay, a non-contact's is rejected, losing the cursor shows nothing twice. Tested in process and as separate processes. Proof: the saved mailbox cursor is the one read back |
| S19 Server hardening & automated end-to-end tests | ✅ done | `lean-chat-server serve --data DIR`: every change appended to a JSON-lines log before it is applied, replayed and compacted on start (a torn last line dropped, damage refused). One name per key and one key per name; messages only for registered keys; mailboxes capped (the newest kept). End-to-end suites with real processes: happy path, forwarding, a server restart, two `inbox` processes at once, and a test-only evil server (tampering, injection, replay in a session and after a client restart, a server that never advances). Proofs: the state is the replay of the log; a capped mailbox keeps the newest message |
| S20 TLS: engine bindings + HTTPS server | ✅ done | BearSSL's SSL engine bound (`lc_tls.c`: server with an EC key, client pinned to one key; buffers in, buffers out); `Net.Tls` reads PEM certificate chains and EC keys (PKCS #8, SEC1) in Lean, drives the engine from `Std.Async` sockets with one pump task per connection, and is a `Std.Http.Transport`, so the unchanged server runs over it. `lean-chat-server serve --tls-cert --tls-key`; `scripts/gen-dev-cert.sh`. curl and OpenSSL connect (TLS 1.2, ECDHE-ECDSA-AES-GCM); a wrong pin, a changed record and a plain-HTTP client are refused. Outside the proofs by design |
| S21 HTTPS client with pinning | ✅ done | **M4 reached:** chat over HTTPS. `--server-pin 'sha256//…'` (curl's `--pinnedpubkey` format: SHA-256 of the key's `SubjectPublicKeyInfo`; `lean-chat-server` prints its pin) or `--server-ca FILE` (BearSSL's chain validation, date and server name), saved by `register` in `server.json`. A pin is checked before any request byte is sent, against the key BearSSL used, re-encoded in Lean. `dev tls-pin`, `dev http-get --server-pin/--server-ca`. Pins match openssl's and curl's. A wrong pin, a wrong CA, another name, a date outside the validity, an `https://` server without pin or CA: refused |
| S22 Interactive chat & polish | ✅ done | `lean-chat chat NAME`: typed lines sent, the mailbox polled by a task (every `--interval` seconds), each message through `Client.accept` and saved before it is shown, under the profile lock for the whole session (`inbox` refused meanwhile). Sender's signed time shown; rejected messages and server failures reported (once, then the recovery); `/who`, `/help`, `/quit`. Message text shown safely everywhere (`displayLines`: control and bidirectional characters escaped, lines indented; proved). Tested in process against the evil server and as two chat processes. `docs/USER-GUIDE.md`; BUILD and TESTING finalized |
| S23 Dolev–Yao message algebra & closures | ✅ done | `Model.Msg` (agents, keys with `invKey`, tags, terms) and `Model.Closure`: `parts`, `analz`, `synth` as inductive sets, `keysFor`. Proved: increasing, monotone, idempotent, transitive; `analz ⊆ parts`, `parts ∘ analz = parts`, `analz ∘ parts = parts`; the insertion rules for atoms, pairs and signatures (and ciphertexts for `parts`); `synth` inversion. Sets as predicates (`Model.Set`; no Mathlib). Standard axioms only |
| S24 Closure lemma library | ✅ done | `Model.ClosureLemmas`: `parts (synth H) = parts H ∪ synth H`, `analz (synth H) = analz H ∪ synth H`, `analz (synth G ∪ H) = analz (G ∪ H) ∪ synth G`, `synth ∘ analz` idempotent; a ciphertext under `analz` with its key extractable or not (`analz_insert_decrypt`, `analz_insert_crypt`, `analz_crypt_if`); absorption and cut rules, `analz_insert_cong`; fake messages teach nothing (`synth_analz_insert_eq`) and add no key, nonce, signature or ciphertext the attacker could not make; `keysFor_synth`, `keysFor_parts_insert`. Examples: what the attacker learns from a chat message, computed by the rewrite rules. Standard axioms only |
| S25 Symbolic instance & trace semantics | ✅ done | `Model.Symbolic : Scheme` (envelopes as nested pairs, `sign A ⦃tag chat, p⦄`, sealing as `⦃crypt (pubEK B) (key (sess k)), crypt (sess k) s⦄`), correct for every pair of agents; `Sym.receive_eq_ok`: what `Core.receive` accepts, as terms. `Model.Trace`: events, `spies`, `used`, the seen-set read from the trace, and the rules `fake`, `gen`, `send` (runs `Core.compose`), `recv` (runs `Core.receive`), `oracle`. `honest_run_possible`; `#eval honestTrace`. `Model.Attacks`: forwarding without check 5 and cross-context replay without check 3, each an explicit trace; the real `Core.receive` refuses both. Texts made unguessable (the attacker invents its own with `gen`). Symbolic attack suite in `lake test`. Standard axioms only |
| S26 Long-term key secrecy & regularity | ✅ done | `Model.KeySecrecy`, for runs with any receive function: no long-term key enters the traffic (`longTerm_parts_spies`), so an agent's private keys are seen, or learned, exactly when it is compromised (`priEK_parts_spies`, `priSK_analz_spies`, …); a chat signature by an honest agent anywhere in the traffic signs an envelope that agent sent as is (`chatSig_parts_spies`, `chatSig_encodeEnv_parts_spies`), and `oracle` signatures are never chat signatures; `sent_says`, `sent_honest`, `delivered_honest`; freshness: what an event contains is used from then on, so an id or a body belongs to at most one `sent` event (`sent_unique_nonce`, `sent_unique_text`). Standard axioms only |
| S27 Session-key secrecy | ✅ done | `Model.SessionKeys`, for runs with any receive function: the session key of a message sent to an honest recipient is never learned (`sessKey_secret`, `sent_sessKey_secret`); to a compromised one it is (`sessKey_analz_of_bad`). Single-message lemmas (`analz_insert_sealed`, `analz_insert_sealed_open`, `analz_send_key`) and two invariants (`key_used_of_crypt`: no ciphertext under an unused key; `analz_insert_fresh`) compute each rule's effect on `analz` exactly, so Paulson's `analz_image_freshK` is not needed. `sent_suffix`: a `sent` event lies just below its message. Standard axioms only. |
| S28 Confidentiality theorem | ✅ done | `Model.Confidentiality`: `confidentiality` — when an agent sends body `t` to an honest `B`, the attacker never learns `text t` (`text_secret`, for runs with any receive function) and no client but `B`'s delivers it (`delivered_only_to`, for `Trace`: check 5 plus `chatSig_parts_spies_origin`, every chat signature in the traffic is on an envelope its signer sent or on something the attacker can build). Sharpness: `text_analz_of_bad`. Standard axioms only; the `Assumptions` hypothesis of §6.3 comes with S30's concrete statements. |
| S29 Authenticity & no-replay | ✅ done | `Model.Authenticity`, for `Trace`, with the `oracle` rule: `authenticity` (a message delivered as from honest `A` was sent by `A` to that recipient with the same id, time and body), `no_replay` (§6.3's form) from the stronger `deliveries_le_one` (an id from a sender is delivered at most once, by check 6), and `injective_agreement`. `seenIn` is now built from `isDeliveryOf`, the predicate the count uses. `Model.Attacks.replay_attack`: without check 6 a message is delivered twice. Standard axioms only. |
| S30 Assumption consolidation, concrete corollaries, release | ✅ done | **M5.** `Security.Execution`: deployments (`World`) and runs of the concrete code on bytes (`Exec`), no assumption. `Trust.Assumptions`: `Environment.{keyBinding, localSecrecy, rngFresh, signatureDomain, localStateIntegrity}`, `DolevYao.DolevYaoSound` (every concrete run has a `Model.Trace` with the same `sent`/`delivered` events), bundled as `Assumptions`. `Security`: the symbolic theorems restated; concrete `authenticity`, `delivered_only_to`, `confidentiality` under `Assumptions`; concrete `no_replay`/`deliveries_le_one` with no assumption; `accept_exec` (`Client.accept` is `Exec`'s `recv` step, under `localStateIntegrity`). `trust-report` lists every Prop-valued assumption and, for each theorem of `LeanChat.Security`, the assumptions it takes and its axioms; a test checks `ASSUMPTIONS.md` names them all. `docs/SECURITY_PROOF.md`. |
| S31 Sequence numbers in the protocol and the client | ✅ done | Stretch goal: ordered delivery (§10.1). Envelope v2 with `seq`; check 6 compares it with the number expected (`replay` below, `early` above); `receive` = `authenticate` (1–5) then `inOrder` (6). The client counts what it received from its inbox (no seen-set), holds early messages and releases them in order, and saves its sent counters before a message leaves. Proved: the inbox holds each sender's messages 0, 1, …, k−1 in order; every S25–S30 theorem re-proved with numbered events, no-replay now from the counter (`delivered_seq_lt`). `open` holds and releases offline; an evil server that reorders a page: shown as written |
| S32 Skips and the outbox | ✅ done | §10.1. `lean-chat skip NAME` and `/skip`: the gap before a contact's lowest held message is recorded in the inbox (an entry of its own) and the held messages shown. The outbox: a message is composed and saved with its number (one write, `sent.json`) before it is posted; `send`, `inbox` and `chat` post what it holds first; a message the server refuses (4xx) is dropped and reported. The model and `Exec` gain a `skip` rule; `skip_exec`: `Client.State.skipGap` is that step. Proved: the inbox's entries from each sender cover 0, 1, …, k−1, each once, in order. Evil-server `dropFirst` mode |
| S33 The ordering theorem (symbolic) | ✅ done | §10.1. `Model.Ordering`: `sentSeq`/`deliveredSeq` (oldest first); `sent_numbered` (the `send` rule now numbers each sender's messages to a recipient 0, 1, 2, …), `delivered_increasing`, `delivered_mem_sent`, **`delivered_prefix`** (honest sender, no skip: delivered is a prefix of sent), **`delivered_except_skips`** (every number below the counter delivered exactly as sent, or inside a skip). `reorder_attack` and `drop_attack` without check 6. `Exec.send` numbers likewise, so `DolevYaoSound` stays satisfiable |
| S34 Ordering on bytes, and release | ✅ done | §10.1 complete. On bytes: `Exec.sent_numbered`, `Exec.delivered_increasing`, `Exec.delivered_or_skipped` (no assumption), `delivered_prefix` and `delivered_except_skips` (under `Assumptions`, through `authenticity`). `send_exec`: the client's `State.prepareSend` is `Exec.send`, under the new `Environment.sendStateIntegrity`. `SECURITY_PROOF.md` and `PROTOCOL_MODEL.md` rewritten for stages 31–36 (23 diagrams) |
| S35 Bounding the inbox | ✅ done | §10.2. `State.archived` (per sender, the number archived entries reached) is the base of the counters; `State.archive n` drops the first `n` entries. Proved: `archive_next` (no counter changes), `archive_inv`, `Security.archive_integrity`; `inbox_in_order` now covers `archived f` to `next f`. `lean-chat archive [--keep N \| --days D]`, and automatic archiving above 2000 entries (down to 1000); archived entries go to `archive.jsonl` first |
| S36 Freshness cutoff | ✅ done | §10.2. Check 7: `Core.receive` takes a window (`window now`: at most `maxAge` = 30 days before the receiver's clock, at most `maxSkew` = 5 minutes after it), checked after 1–5 and before 6, so a message refused for its time is never held (`stale`, `fromTheFuture`). Delivery events record the receiver's clock. Proved: `delivered_fresh` (model and bytes, no assumption) and `delivered_within` (with authenticity: sent as is, at most 30 days before delivery). A held message stale by its turn is dropped. Evil-server demo: a month-old message refused, the next held, shown by `skip` |
| S37 Reading a message as a term | ✅ done | Stretch goal: the simulation half of `DolevYaoSound` (§10.3). `Security.Reading`: fingerprints as agents (`agentOf`, `fprOf`), messages read as terms with the recipient's key (`readWire`, the tag read from the hashed area). Proved, under the primitive contracts only: `compose_read` (what `Concrete.compose` produces reads as exactly what `Core.compose Symbolic` produces) and `receive_read` (what `Concrete.receive` accepts reads as a term `Core.receive Symbolic` accepts, with the read envelope). Underneath: decryption that also gives the session key (`decryptWithKey`, `unsealParts`). `simulation-read` suite: refused messages are refused by the same check when read |
| S38 The abstraction of a run | ✅ done | §10.3. `Security.Abstraction`: `abstract`, a concrete run as symbolic events with indices by position (an envelope an honest user composed keeps its send's indices; anything else gets fresh ones its step `gen`s); `concretize`; `readingAt`, the Stage 37 reading of a step (session keys found by reading each send's bytes with its recipient's key). Proved, with no assumption: `obs_abstract` (same `sent`/`delivered`/`skipped` events), `used_abstract_below` (every index below the run's length: the next step's values are fresh), `nextIn_abstract`, `sentCount_abstract`, `abstract_delivered`. `simulation-abstract` suite on a real run |
| S39 The narrower assumption; `DolevYaoSound` proved | ✅ done | §10.3. `Trust.DolevYao.ReadDerivable`: what an honest client accepts reads (`readWire`, `readingAt`) as a term in `synth (analz (spies …))` of the abstraction plus the step's `gens`. `Security.Simulation`: `DolevYaoSound` moved there and proved, `dolevYaoSound : ReadDerivable → DolevYaoSound`, by `trace_abstract` (induction on `Exec`, one lemma per step). `Assumptions` takes `ReadDerivable` in place of `DolevYaoSound`; every concrete theorem keeps its statement. No primitive contract and no key assumption needed (they move to S40) |
| S40 What the assumption still says | ✅ done | §10.3. `Security.ReadCases`: `readDerivable_leaked` (a leaked sender's message is the attacker's; only `localSecrecy`) and `readDerivable_replay` (an honest send's bytes, read by their recipient, are the term the send said; contracts and `Environment.wellFormedKeys`); `readDerivable_of_rest`: these and `ReadDerivableRest` (non-leaked sender, not a replay: unforgeability and IND-CCA) give `ReadDerivable`. A session key now reads with its send's index only with its send's envelope. `ReadDerivable` is per deployment. Docs: SECURITY_PROOF, ASSUMPTIONS, PROTOCOL_MODEL (the simulation, as a diagram and statements) |
| S41 Revocation certificates and rotation notices | ✅ done | Stretch goal: key rotation and revocation (§10.4). Formats: OpenPGP key revocations (make, verify, read; gpg's certificates), and lean-chat rotation notices signed by the old key with their own tag; a rotation is never a chat message and the reverse |
| S42 Rotation and revocation in the client and server | ✅ done | §10.4. Contacts with a status; `lean-chat revoke`, `rotate`, `contact import`; the server stores and serves revocations and notices; gpg interop rows |
| S43 Rotation in the model | ✅ done | §10.4. A rotation tag and events; `rotation_authentic`: a rotation adopted from an honest key was made by it |
| S44 Pins in the run | ✅ done | §10.4. `Exec` with pins that change; no delivery from a key after its revocation or rotation is recorded (no assumption); the bridge extended |
| S45 Persons | ✅ done | §10.4. Keys have owners; pins obtained by rotation from unleaked keys belong to the contact's owner; authenticity per person. Docs |
| S46 Safe output | ✅ done | §10.5, red-team F1. All client output through `Client.Out`: no printed line holds a control character, and only messages start like one (proved, for any output); a `trust-report` reference rule keeps the rest of the client from printing. `contact fetch` asks for the fingerprint's last group (D25) |
| S47 Counters per receiving key | ✅ done | §10.5, red-team F2. The inbox, held messages, skips and archived counters are per stream (sender, our receiving key), as the run counts them; `inbox.jsonl` version 3, version 2 read into streams. Proved: `receiveOne_exec` (one state, any of a profile's keys, any interleaving: a run of `Exec` with `localStateIntegrity` for every key), `release_accounted` (no held message lost unreported, D27), `release_other_key`. The report's reproduction is a test |
| S48 One way to make a lean-chat signature | ✅ done | §10.5, red-team F3, F7. Only the protocol tags: the chat tag through `Concrete.scheme` (for `compose`) and a guarded `--chat-tag` that refuses envelopes and notices, the rotation tag through `rotateTo` (reference rules); `dev pgp-sign`/`dev seal` sign without a tag; `dev compose`. Chat and rotation signatures must be binary, messages AES-256, ids from `Crypto.Random` (audited). Proved: `devSignTagged_not_received`, `signPlainMessage_no_tags`, `receive_binary_aes256`, `verifyRotation_binary` |
| S49 Mailbox access | ✅ done | §10.5, red-team F4a/b, D30. Reads and deletes signed by the mailbox key over a one-time server challenge (`Protocol.Access`, a fourth tag); posts stay anonymous; a full mailbox refuses posts (507) and the sender's outbox keeps the message; ids per mailbox; `inbox` deletes what it saved. Proved on the server's `handle`: `read_authorized`, `delete_authorized`, `handle_deleted`, `stored_until_deleted`, `read_isolated` |
| S50 Server resources | ✅ done | §10.5, red-team F4c/d. Each request is read and checked (JSON, armor, packets, a new key's checks) by `prepare`, outside the lock; only `commit` runs under it, and `commit_prepare` proves the two are `handle`. Limits: bytes per mailbox (507), registrations per client address per hour (429), open challenges per mailbox, all flags of `serve`. F4d: names are first come, first served; pinning by fingerprint (D25) is the mitigation, in the user guide |
| S51 Rotation hygiene | ✅ done | §10.5, red-team F5/F6, D31, D32. An honest key names one successor (premise of both `rotate` rules); `two_successors_leaked`, symbolic and concrete. A notice from a key a contact moved away from, naming another key, suspends the contact (`applyRotation_conflict`). `rotate` keeps its notice until the server has it, `rotate --republish` brings the server to the profile's key (signing a lost chain again), retry hints per command; former keys deleted 30 days after the rotation (`--keep-former`). `lean-chat-server rebind` (operator, offline, logged); `keygen` says what the certificate locks |
| S52 Re-test and close | ✅ done | §10.5. Every reproduction in the red-team report is a regression test (`red-team`, `red-team-live`: 36 checks, named by finding); `docs/RED_TEAM.md` has the resolution table (finding, stage, outcome, theorems and rules, tests, what remains); SECURITY_PROOF §5 names what remains (availability, timing, squatting, a stolen retired key) |
| S53 Assumptions that can hold | ✅ done | §10.6, red-team round 2 S1, D33–D35. The cryptographic assumption is a property of the run (`DolevYao.NoForgery w evs`: each message accepted and each notice adopted in this run is one the attacker could build), not of every run; `recv` takes the bytes it accepts from the `wire` event just before it. `dolevYaoSound` needs no assumption. Proved: non-vacuity (`assumptions_satisfiable`, a run with an honest delivery and rotation), sharpness (`noForgery_excludes_forgery`, the red team's run). `trust-report`'s witness rule: every assumption a theorem takes appears in a witness's conclusion. Docs restated |
| S54 Confidentiality, stated precisely | ✅ done | §10.6, red-team round 2 S2, D36–D38. Byte-level secrecy is probabilistic (IND-CCA) and this model cannot state it: the docs present concrete confidentiality as symbolic, and the register names IND-CCA as a claim with no Lean counterpart. `confidentiality` is stated of the run's own abstraction. Proved on bytes: `compose_bytes`, `sent_bytes_sealed` (an honest send's bytes: one PKESK for the recipient's genuine encryption subkey, then the SEIPD encryption of the signed envelope). The limit as a theorem: `secrecy_ignores_wire` |
| S55 Access bound to a server | ✅ done | §10.6, red-team round 2 S3, D39–D41. An access statement names the server's URL (`"LCa2"`, the SHA-256 of the canonical URL), and the server accepts only its own URLs (`--public-url`), so a signature made for one server cannot be used at another (`authorize_other_server`). The client's cursor, and what it deletes, come from the ids it received, not from the server's `next` (`pageCursor_received`). Plain HTTP only on loopback, in the client and the server |
| S56 Contacts in the run | ✅ done | §10.6, red-team round 2 S4, D42–D46. The client's contacts agree with the run's pins by lookup (`ContactsAgree`; as list equality, the hypothesis was false after a contact's rotation). `Exec.pin` (an out-of-band pin during a run) with `keyBinding` over the run; a user's own rotation carries its pins. Each contact operation is proved to be `pin`, `adopt` or `unpin` steps, and `contactsIntegrity` is registered, with a witness. Per person: the hypothesis is about the chain of the sender's pin, so a re-pin after D23 restores the guarantee |
| S57 Escaping | ✅ done | §10.6, red-team round 2 S5, D47–D49. `unsafeChar` also escapes the Unicode line and paragraph separators and the invisible format characters (categories Zl, Zp, Cf, as explicit ranges of Unicode 16.0), and code points above U+FFFF escape correctly. Line wrapping by the terminal (S5a) is a stated caveat, and F1 is "Mitigated"; S5c is not planned |

---

## 0. Decisions to confirm before Stage 1

These are my recommendations. Each one can be changed, but changing it later costs more.

| # | Decision | Recommendation | Alternative | Why |
|---|----------|----------------|-------------|-----|
| D1 | OpenPGP profile | **v4 keys: Ed25519 signing primary key (EdDSALegacy, algo 22) + Curve25519 ECDH subkey (algo 18), AES‑256, SEIPDv1 + MDC, no compression** | RFC 9580 v6 keys + SEIPDv2 (AES‑OCB AEAD) | v4 is what users' existing PGP keys are. GnuPG 2.2/2.4 (installed here) supports exactly this, so every stage can be checked against `gpg`. v6/AEAD maps onto the formal model more cleanly but cannot be tested against the local gpg. It is listed as a stretch goal (§10). |
| D2 | Crypto library | **Vendored Monocypher 4.x (Ed25519, X25519) + vendored BearSSL 0.6 (AES, SHA‑1/256/512, TLS 1.2 engine)**, compiled by Lake with Lean's bundled clang | System OpenSSL 3 (`libcrypto`/`libssl`) | Needs no system dependencies on Windows, Linux or macOS. Both libraries are small, portable C with permissive licences (CC0/BSD‑2, MIT). BearSSL's TLS engine is sans‑IO, so it fits Lean's `Std.Async` sockets. OpenSSL is better maintained but painful to build on Windows; we can switch later because every binding sits behind `LeanChat/Trust/FFI.lean`. |
| D3 | Server trust | **The server is untrusted.** It is modelled as part of the attacker. | Trusted server | This makes the theorems strong and the server simple: it is just a key directory and mailbox relay. |
| D4 | Key authenticity | **Out-of-band fingerprint verification (pinning).** The server's key directory is only a convenience. | TOFU, web of trust | This is the only option that keeps D3 meaningful. The "pinned key is genuine" premise becomes an explicit assumption. |
| D5 | Proof technique | **Paulson's inductive method** (`parts` / `analz` / `synth` over a trace semantics), ported to Lean 4 | Rank functions, Tamarin/ProVerif + manual link | Well understood, fully in Lean, and it covers both secrecy (`analz`) and origin authentication (`parts`). |
| D7 | Key identity | **The lean-chat fingerprint: SHA‑256(`99` ‖ length (2 bytes) ‖ primary key packet body)**, 32 bytes. It is what users compare out of band, what contacts are pinned by, what the envelope's `fromFpr`/`toFpr` carry and what mailboxes are addressed by. The v4 (SHA‑1) fingerprint is still computed and shown, for gpg users, but no lean-chat decision depends on it. | The v4 fingerprint (SHA‑1) | v4 OpenPGP mandates SHA‑1 in fingerprints, the SEIPDv1 MDC and the ECDH KDF input, and only a switch to v6 removes it (which loses gpg interop, see D1). Using SHA‑256 for our own identities removes SHA‑1 from every check lean-chat makes itself. What remains is inside the OpenPGP formats: the MDC (encrypted, collision attacks do not apply) and a KDF input (no security role). SHA‑1 is never accepted as a signature hash. The input differs from v5/v6 fingerprints (prefix `9A`/`9B`, 4-byte length), so the values cannot be confused. |
| D6 | Not in the 30 stages | Passphrase-protected secret keys, groups, key revocation/rotation, forward secrecy | — | They don't serve the core goal. They are listed as stretch goals (§10). |

---

## 1. Goals and non-goals

**Goals**
- `lean-chat-server`: an HTTP/HTTPS service with user registration (publish a public key), key lookup and
  per-recipient mailboxes (post and poll).
- `lean-chat`: a CLI client with key generation, contact pinning, send, inbox and an interactive chat mode.
- All protocol logic, OpenPGP packet handling, encodings, HTTP, the client and the server are written in Lean.
  C is limited to cryptographic primitives (Monocypher, BearSSL) and a thin shim. Sockets come from Lean's
  own runtime (libuv).
- Interoperability with GnuPG at the OpenPGP level: our keys import into gpg, gpg can decrypt and verify our
  messages, and we can decrypt and verify gpg's.
- A Lean proof of confidentiality and authenticity, with all assumptions explicit and centralized.

**Non-goals (explicitly out of scope, documented in `docs/THREAT_MODEL.md`)**
- Metadata privacy (the server sees who messages whom, when, and how large the messages are), traffic
  analysis and availability/DoS.
- Forward secrecy and post-compromise security (OpenPGP has neither).
- Compromised endpoints, side channels and timing. Exception: we use constant-time primitives where the
  library provides them.
- Message ordering or delivery guarantees. The attacker may drop, delay or reorder messages, and the
  theorems don't claim otherwise.
- Using one key from several devices. Replay protection relies on a single client state per key (§2.3).

---

## 2. Architecture

```
┌──────────────────────── lean-chat (client exe) ─────────────────────────┐
│ CLI / chat REPL           (LeanChat/Client)       IO shell, thin        │
│ Client store              contacts, pinned fprs, seen-ids, inbox (JSON) │
│ ── pure core ────────────────────────────────────────────────────────── │
│ Protocol.Core             compose / receive, generic over `Scheme`  ◄───┼── proofs run on THIS code
│ Protocol.Concrete         Scheme instance built from OpenPGP            │   (instantiated symbolically)
│ OpenPGP                   packets, keys, sigs, PKESK, SEIPD, armor      │
│ Crypto (Lean)             CFB mode, AES key wrap, ECDH KDF, ct-compare  │
│ ── trust boundary ───────────────────────────────────────────────────── │
│ Trust.FFI                 @[extern] → c/shim → Monocypher / BearSSL     │
└───────────────┬─────────────────────────────────────────────────────────┘
                │ HTTP/1.1 (+ optional TLS: BearSSL engine driven from Lean)
┌───────────────▼──────── lean-chat-server (exe) ─────────────────────────┐
│ Std.Http.Server handler → routes → Store (in-memory + append-only log)  │
│ Untrusted: never sees plaintext or secret keys                          │
└─────────────────────────────────────────────────────────────────────────┘
```

**Pure core, IO shell.** Everything security-relevant is a pure function that takes its randomness as
an argument. `Protocol.Core.compose` gets a pre-generated session key and message id; it does not call the
RNG. The IO shell only reads files, talks to the network, and calls `IO.getRandomBytes`. This is what lets
the proof reason about the code that actually runs.

**One protocol, two instances.** `Protocol.Core` is written once, against an abstract interface
`Scheme`, a structure of types and operations: seal/unseal, sign/verify, envelope encode/decode. It is
instantiated twice:
- `Protocol.Concrete`: bytes and real OpenPGP. This is what the executables use.
- `Model.Symbolic`: Dolev–Yao terms. This is what the theorems are about.

The bridge between the two is the single named assumption `DolevYaoSound` (§6.4).

### 2.1 HTTP API (server)

All bodies are JSON (`Lean.Json`). Keys and messages are carried as ASCII-armored OpenPGP.

| Method | Path | Body / query | Result |
|---|---|---|---|
| `POST` | `/v1/users` | `{name, publicKey}` | `201`, or `409` if the name is taken. The server checks self-signatures as a convenience only. |
| `GET`  | `/v1/users/{name}` | — | `{name, fingerprint, publicKey}` |
| `POST` | `/v1/mailbox/{recipientFpr}` | `{message}` (armored OpenPGP) | `201 {id}` |
| `GET`  | `/v1/mailbox/{recipientFpr}?after={id}&limit={n}` | — | `{messages:[{id, message}], next}` |
| `GET`  | `/v1/health` | — | `200` |

Reading a mailbox needs no authentication. That only exposes ciphertext and metadata, both of which are
already out of scope. Signed mailbox requests are a stretch goal.

### 2.2 Chat message format (inside OpenPGP)

The wire message is the standard OpenPGP sign-then-encrypt structure:

```
PKESKv3(recipient Cv25519 subkey)
  SEIPDv1{ OnePassSig  Literal(envelope)  Signature(sender primary Ed25519; hashed notation chat tag) }
```

`envelope` is a canonical binary record with a proven decode/encode roundtrip and injectivity:

```
"LCv1" | fromFpr[32] | toFpr[32] | msgId[16] | timestamp:u64 | bodyLen:u32 | body (UTF-8)
```

`fromFpr` and `toFpr` are lean-chat fingerprints (D7): SHA‑256, not the v4 SHA‑1 fingerprint.

```
```

**Chat tag (domain separation).** Every chat signature carries the notation `protocol@lean-chat` = `v1`
in its **hashed** subpacket area, so the signature covers it. Without the tag, a signature Alice made for
any other purpose could be replayed into chat. For example, if she runs `gpg --sign` on bytes someone else
prepared, and those bytes happen to form a valid envelope, the attacker could present that signature as a
chat message from her. The `"LCv1"` magic doesn't prevent this, because those are just bytes the attacker
can choose.
- The tag must be a signature subpacket, not the literal packet's filename, because v4 signatures don't
  cover literal-packet metadata.
- It is marked **non-critical**. GnuPG rejects signatures with critical notations it doesn't recognise,
  which would break interop. Criticality doesn't affect security here, because our receiver requires the
  tag to be present.

The receiver accepts a message only if **all** of these hold:
1. It unseals with our secret key (the MDC check passes).
2. The signature verifies under the **pinned** key of the contact whose fingerprint is `fromFpr`.
3. The signature carries the chat tag in its hashed area. This blocks *cross-context replay*.
4. `fromFpr` equals the signer's lean-chat fingerprint.
5. `toFpr` is **our** lean-chat fingerprint. This blocks *surreptitious forwarding*, where Bob re-encrypts Alice's
   signed message to Carol.
6. `(fromFpr, msgId)` is not in the seen-set. This blocks replay (§2.3). **Since S31** (§10.1): the
   envelope's sequence number `seq` is the next one expected from `fromFpr`. Below it is a replay;
   above it, the message is early and the client holds it.

The proof treats checks 3–6 as load-bearing. Stage 25 includes two Lean demonstrations, each an explicit
attack trace: removing check 5, or removing check 3, makes the authenticity theorem false.

### 2.3 Replay protection

> Since S31 (§10.1), check 6 compares sequence numbers, and the number expected from each sender is
> read from the inbox (the count of messages delivered from it). The principles below still hold,
> with the inbox in the role of the seen-set. It is bounded by one number per contact, so the
> "don't prune" point no longer applies.

Check 6 is only as strong as the seen-set behind it. The model's seen-set is the full trace history, so it
never forgets anything. The client must match that:

- **Save before showing.** The id is written to disk durably before the message is displayed or
  acknowledged. Writes go to a temp file, which is flushed and then renamed over the old one, so a crash
  can never leave a corrupt or partial seen-set.
- **Check and insert as one step.** Each profile has a lock file, so only one process writes to it at a
  time. In the chat REPL (S22), concurrent polling goes through the same `Store.accept`. Two readers
  therefore can't both accept the same message.
- **Don't prune.** At about 36 bytes per message, a million messages is 36 MB. Dropping old entries would
  reopen replay for those messages. A bounded seen-set needs a signed-timestamp cutoff and a
  clock-monotonicity assumption, so it is a stretch goal (§10).
- **Prove the link.** `Store.accept` is a pure function `State → Message → State × Decision`. A lemma
  shows that the stored seen-set always contains every `(from, msgId)` the client has delivered. That links
  the model's seen-set to the file on disk.
- **State the rest.** What the code can't guarantee becomes the assumption
  `Environment.localStateIntegrity` (§6.4): the seen-set is never rolled back (for example by restoring a
  backup or reinstalling), and each key has exactly one client state (one device).

Replay protection does **not** detect messages that are dropped or reordered (§1 non-goals). Per-
conversation sequence numbers or a hash chain could do that later (§10). S31–S34 do it with sequence
numbers (§10.1): reordering is undone, and a dropped message is noticed once a later one arrives.

---

## 3. Repository layout (target)

```
lakefile.lean                 -- replaces lakefile.toml (custom C targets need the Lean DSL)
lean-toolchain
c/
  vendor/monocypher/          -- pinned release, unmodified
  vendor/bearssl/             -- pinned release, unmodified
  vendor/MANIFEST.sha256      -- SHA-256 of every vendored file
  VENDORED.md                 -- versions, archive hashes and how they were checked, build configuration
  include/string.h            -- freestanding libc shim: the C code's entire libc surface
  shim/lc_crypto.c            -- ByteArray <-> C wrappers for primitives (thin, no logic)
  shim/bearssl_portable.c     -- replaces BearSSL's hardware-specific files (intrinsics unavailable)
  shim/lc_tls.c               -- BearSSL engine wrappers (Stage 20)
LeanChat/
  Trust/                      -- ★ THE trust boundary: every external assumption lives here
    FFI.lean                  -- every @[extern] declaration in the project, and nothing else
    Contracts.lean            -- functional contracts of the externs, as Props
    Environment.lean          -- RNG freshness, key binding (pinning), local storage integrity
    DolevYao.lean             -- the symbolic-abstraction assumption DolevYaoSound
    Assumptions.lean          -- `structure Assumptions` bundling all of the above
  Util/                       -- Bytes, Hex, BigEndian, Base64, CRC24, constant-time compare
  Crypto/                     -- Lean wrappers + Lean-implemented modes: Cfb, KeyWrap, EcdhKdf
  OpenPGP/                    -- Header, Mpi, Oid, Armor, Key, Fingerprint, Subpacket, Signature,
                              --   Literal, OnePass, Pkesk, Seipd, Message (strict grammar), KeyGen
  Protocol/                   -- Scheme, Envelope, Core, Concrete
  Net/                        -- HttpClient, Tls, TlsTransport
  Client/                     -- Store, Commands, Chat
  Server/                     -- Store, Routes, Config
  Model/                      -- Msg, Closure, ClosureLemmas, Symbolic, Trace,
                              --   KeySecrecy, SessionKeys, Confidentiality, Authenticity
  Security.lean               -- the final theorem statements (the "read me first" of the proof)
Main.lean                     -- `lean-chat` client
ServerMain.lean               -- `lean-chat-server`
TrustReport.lean              -- `trust-report` exe: audits the trust boundary + axioms
Audit/TrustBoundary.lean      -- the audit logic (shared by trust-report and the tests)
Test/                         -- `lake test` driver: Framework, Unit/, Vectors/, Protocol/, E2E/,
                              --   Fixtures/ (deliberately bad modules the audit must catch)
scripts/vendor-c.sh           -- re-vendor the C libraries from pinned, verified archives
scripts/gen-gpg-fixtures.sh   -- regenerate the GnuPG test fixtures
scripts/gen-lean-chat-fixtures.sh -- regenerate the lean-chat-made key fixtures and gpg's view of them
scripts/interop-gpg.sh        -- gpg interop matrix (isolated GNUPGHOME)
scripts/gen-dev-cert.sh       -- self-signed dev TLS cert via openssl CLI
docs/  PLAN.md BUILD.md TESTING.md THREAT_MODEL.md ASSUMPTIONS.md SECURITY_PROOF.md
```

---

## 4. Cryptography and the C boundary

| Need | Source | Where |
|---|---|---|
| Ed25519 sign/verify/keypair | Monocypher `crypto_ed25519_*` (RFC 8032) | C |
| X25519 | Monocypher `crypto_x25519` | C |
| SHA‑1 (only where v4 OpenPGP mandates it: v4 fingerprints for display and the ECDH KDF input, the SEIPDv1 MDC; see D7), SHA‑256 (lean-chat fingerprints, signatures), SHA‑512 | BearSSL `br_sha*` | C |
| AES‑256 single-block encrypt/decrypt | BearSSL `br_aes_ct64_*` (constant-time) | C |
| OpenPGP CFB mode (SEIPDv1) | written by us | **Lean**, with a proof that decrypt∘encrypt = id |
| AES Key Wrap (RFC 3394) | written by us | **Lean**, with a proof that unwrap∘wrap = some |
| ECDH KDF (RFC 6637 §7) | written by us | **Lean** |
| Randomness | OS CSPRNG bound directly: `BCryptGenRandom` / `getrandom` / `getentropy`. (`IO.getRandomBytes` is documented by Lean as not necessarily cryptographically secure, so it is not used.) | C shim `lc_random.c` |
| TLS 1.2 (HTTPS) | BearSSL engine, sans-IO, driven from Lean sockets | C engine, Lean I/O |
| TCP, HTTP/1.1 | `Std.Async.TCP`, `Std.Http` (server, and H1 `Direction.sending` for the client) | Lean |

Rules for the shim:
- One C function per primitive. It does no parsing, no allocation policy beyond output buffers, and has
  no state.
- Inputs are length-checked in Lean *before* the call. Each extern's docstring states its preconditions.
- Every `@[extern]` declaration lives in `LeanChat/Trust/FFI.lean`. The `trust-report` tool fails the build
  otherwise (Stage 4).

TLS is defence-in-depth only. It hides metadata from passive observers. The security theorems assume an
attacker who fully controls the network and the server, so they **do not depend on TLS at all**.

---

## 5. Threat model (summary — full version in `docs/THREAT_MODEL.md`)

The attacker (Dolev–Yao) controls the network and the server. It can read, drop, replay, redirect and
inject any message. It can register any keys and users. It fully controls an arbitrary set `bad` of
compromised users, whose secret keys it knows. It can also get honest users to sign **arbitrary data
outside lean-chat**, as happens when they use the same key with gpg. It cannot break the primitives: it
can only decrypt with keys it knows and sign with keys it knows.

Honest users' clients run our code faithfully. Honest users:
- keep their secret keys private;
- pin genuine keys for their contacts;
- never let their client's seen-set be rolled back, and use each key from one client state only;
- never produce chat-tagged signatures outside lean-chat.

---

## 6. Formal model and proof plan

### 6.1 Symbolic messages (Paulson style)

```lean
inductive Key
  | pubEK (a : Agent) | priEK (a : Agent)   -- encryption keypair (Cv25519 subkey)
  | pubSK (a : Agent) | priSK (a : Agent)   -- signing keypair (Ed25519 primary)
  | sess  (n : Nat)                          -- symmetric session key (fresh per message)

inductive Tag
  | chat                           -- the lean-chat notation (§2.2)
  | other (n : Nat)                -- any other signing context (gpg documents, other apps, ...)

inductive Msg
  | agent (a : Agent) | nonce (n : Nat) | text (n : Nat) | key (k : Key) | tag (t : Tag)
  | mpair (x y : Msg)
  | crypt (k : Key) (x : Msg)      -- PKESK when k = pubEK b; SEIPD when k = sess n
  | sign  (a : Agent) (x : Msg)    -- signature; conservatively reveals x.
                                   -- Chat signatures are `sign a (mpair (tag .chat) envelope)`:
                                   -- the hashed notation is part of the signed data.

-- closure operators (inductive sets), with the standard lemma library:
-- parts H  : every subterm reachable without keys
-- analz H  : what can be extracted using keys in analz H
-- synth H  : what can be built from H
```

### 6.2 Traces

```lean
-- as built in Stage 25 (LeanChat/Model/Trace.lean); see S25's notes for the changes
inductive Event
  | says      (a b : Agent) (x : Msg)                  -- on the wire (the spy sees it)
  | sent      (a b : Agent) (id time t : Nat)          -- honest a composed body t for b
  | delivered (b a : Agent) (id time t : Nat)          -- honest b's client accepted & displayed
  | gen       (x : Msg)                                -- the attacker invented a fresh value

inductive Run (rcv : Receiver) (bad : Set Agent) : List Event → Prop   -- Trace bad := Run (Core.receive Symbolic) bad
  | nil    : Run rcv bad []
  | fake   : Run rcv bad evs → X ∈ synth (analz (spies bad evs)) → Run rcv bad (.says .spy B X :: evs)
  | gen    : Run rcv bad evs → x.Inventable → x ∉ used evs → Run rcv bad (.gen x :: evs)
  | send   : Run rcv bad evs → A ∉ bad → nonce n ∉ used evs → key (sess k) ∉ used evs →
             text t ∉ used evs → Core.compose Symbolic A B n time k t = .ok X →
             Run rcv bad (.says A B X :: .sent A B n time t :: evs)
  | recv   : Run rcv bad evs → B ∉ bad → X ∈ synth (analz (spies bad evs)) →
             rcv B contacts (seenIn evs B) X = .ok e →
             Run rcv bad (.delivered B e.fromFpr e.msgId e.timestamp e.body :: evs)
  | oracle : Run rcv bad evs → A ∉ bad → X ∈ synth (analz (spies bad evs)) →
             Run rcv bad (.says A .spy (sign A ⦃tag (.other j), X⦄) :: evs)
             -- honest users sign anything the attacker asks for, in any context except chat
```

`Core.compose` and `Core.receive` are **the same definitions** that `lean-chat` executes. Here they are
instantiated with the symbolic `Scheme`.
- The replay check reads the seen-set from the trace (`seenIn evs B`, i.e. everything B has delivered).
  This matches the real client because of the `Store.accept` lemma and `localStateIntegrity` (§2.3).
- The `oracle` rule gives the attacker honest signatures on arbitrary data outside chat. The theorems must
  hold anyway, which proves the chat tag is sufficient domain separation.

### 6.3 Theorems (`LeanChat/Security.lean`)

The original sketch follows. The theorems as built are listed below.
- Events carry the time.
- The symbolic theorems take no `Assumptions`: in the model, the assumptions are built into the
  rules.
- The concrete theorems, in `Security.lean`, take `Trust.Assumptions` and are about runs on bytes.
- No-replay on bytes takes no assumption.

See S28–S30's "As built", and `docs/SECURITY_PROOF.md`.

```lean
/-- Only the intended recipient can read a message. -/
theorem confidentiality (asm : Assumptions) (h : Trace evs)
    (hs : .sent A B n t ∈ evs) (hA : A ∉ bad) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies evs) ∧
    ∀ C a m, .delivered C a m t ∈ evs → C = B

/-- Signed messages cannot be forged: acceptance implies the claimed sender really sent
    exactly this body, with this id, to this recipient. -/
theorem authenticity (asm : Assumptions) (h : Trace evs)
    (hd : .delivered B A n t ∈ evs) (hA : A ∉ bad) :
    .sent A B n t ∈ evs

/-- Injective agreement: no message is accepted twice. -/
theorem no_replay (asm : Assumptions) (h : Trace evs) :
    (evs.filter (· = .delivered B A n t)).length ≤ 1

/-- Non-vacuity: the model allows a successful honest run (so the theorems are not trivially true). -/
theorem honest_run_possible : ∃ evs, Trace evs ∧ .delivered Bob Alice n t ∈ evs
```

Supporting lemmas: honest long-term private keys never appear in `analz (spies evs)`. Session keys of
honest-to-honest messages stay secret. Any **chat-tagged** `sign A (mpair (tag .chat) x) ∈ parts (spies evs)`
with `A ∉ bad` comes from an honest `send` event. Signatures from the `oracle` rule are never chat-tagged,
so they cannot be accepted.

### 6.4 Assumptions: formalized and centralized

Nothing in the project uses the `axiom` keyword. Every assumption is a **named `Prop` or structure in
`LeanChat/Trust/`**, and the main theorems take it as an explicit hypothesis `(asm : Assumptions)`.
`#print axioms` on every theorem in `Security.lean` must show only `propext`, `Classical.choice` and
`Quot.sound`. CI enforces this, so `sorry` and `native_decide` are excluded as well.

| Assumption (Lean name) | Content | How it is justified |
|---|---|---|
| `Trust.FFI.*` | The exact list of externs and their C symbols | Trust-boundary lint |
| `Contracts.AesInverse`, `AesSizes` | AES decryption and encryption are inverse permutations of 16-byte blocks | FIPS‑197 vectors, random-input checks; used in the CFB/KW proofs |
| `Contracts.Ed25519Correct`, `Ed25519Sizes` | `verify (pub sk) m (sign sk m) = true` | RFC 8032 vectors, random-input checks |
| `Contracts.X25519Agree`, `X25519Size` | `x25519 a (x25519 b G) = x25519 b (x25519 a G)` | RFC 7748 vectors, random-input checks |
| `Contracts.HashSizes` | SHA output sizes | NIST vectors |
| `Environment.rngFresh` | Generated keys and nonces are fresh and unpredictable (symbolically: fresh atoms) | OS CSPRNG via Lean runtime |
| `Environment.keyBinding` | The key an honest user pinned for B is B's genuine key | Out-of-band check of the lean-chat fingerprint (D7; UX in Stage 18). This relies on SHA‑256 second-preimage resistance, not on SHA‑1 |
| `Environment.localSecrecy` | Honest users' secret-key files are not read by the attacker | OS file permissions; out of scope |
| `Environment.localStateIntegrity` | An honest client's seen-set is never rolled back or deleted, and each key has exactly one client state (one device) | Durable atomic writes and a profile lock (§2.3). The proved `Store.accept` lemma covers what the code itself does; this assumption covers the rest (backups, reinstalls, multiple devices) |
| `Environment.signatureDomain` | Honest users never produce signatures carrying the lean-chat tag outside lean-chat | The tag is a dedicated notation that ordinary gpg signing never adds. The `oracle` rule (§6.2) models every other use of the key |
| `DolevYao.DolevYaoSound` | Every execution of the **concrete** client code against an arbitrary network/server corresponds, under an abstraction relation `α : Bytes → Msg`, to a symbolic `Trace`. Equivalently, the attacker learns only what `synth ∘ analz` allows. | The cryptographic assumption. It cannot be proved in Lean. It is justified by the security of Ed25519 (EUF‑CMA), X25519/ECDH + AES‑KW and SEIPDv1 with a strict MDC check (treated as authenticated encryption), plus computational-soundness literature. Partly discharged by proofs: codec roundtrip and injectivity, so no confusion between message fields or packet types. |
| Runtime TCB (prose only, `docs/ASSUMPTIONS.md`) | Lean kernel and compiler, Lean runtime/libuv, the bundled clang, the OS | Standard |

In Stage 30, `Security.lean` derives concrete-level corollaries:
`DolevYaoSound → (symbolic theorem) → (statement about concrete executions)`. That makes it a formal fact
that the theorems apply to the shipped code under exactly the listed assumptions.

`lake exe trust-report` prints this table from the actual environment. It lists every extern, opaque
constant and assumption Prop, plus the axioms of each top-level theorem. It **fails** if any `@[extern]`,
`opaque` or `axiom` appears outside `LeanChat.Trust`.

---

## 7. Stages

There are 30 stages, each roughly 1/30 of the total effort. Each one ends with something that can be
**run or checked**, and leaves `lake build && lake test` green on Windows and Linux CI. "Demo" lists the
commands that show progress.

### Phase A — Foundations

**S01 · Project skeleton & CI**
- Replace `lakefile.toml` with `lakefile.lean`. Add libraries `LeanChat` and `Test`; executables
  `lean-chat`, `lean-chat-server` and `trust-report` (stubs); and the `lake test` driver.
- CI: a matrix of `ubuntu-latest` and `windows-latest` running `lake build`, `lake test` and
  `lake exe trust-report`.
- Add stub docs: `BUILD.md`, `TESTING.md`, `ASSUMPTIONS.md`.
- *Demo:* `lake exe lean-chat --version`, `lake exe lean-chat-server --version`, `lake test` → "0 failures".

**S02 · Bytes, encodings, ASCII armor**
- `Util`: hex, big-endian integers, base64 (RFC 4648), CRC‑24, constant-time equality, and a tiny test
  framework (`check`, `checkEq`, grouped reports).
- OpenPGP ASCII armor: encode, decode and CRC check.
- Proofs: `Base64.decode (encode b) = some b`, and the big-endian roundtrip.
- *Demo:* `lean-chat dev dearmor key.asc | sha256sum` matches `gpg --dearmor`. Tests use the RFC 4648
  vectors.

**S03 · C build pipeline + first primitive**
- Vendor Monocypher and BearSSL, recording version and archive SHA‑256 in `c/VENDORED.md`.
- `extern_lib` target in `lakefile.lean`: compile `c/**/*.c` with Lake's `buildO` and the bundled clang,
  then `buildStaticLib`.
- Bind SHA‑256 in `Trust/FFI.lean`.
- *Demo:* `lake exe lean-chat dev sha256 README.md` equals `sha256sum README.md`. NIST vectors pass on both
  OSes.
- *Risk:* the bundled clang on Windows needs the right flags. Fix those here, once.

**S04 · All primitives + trust boundary tooling**
- Bind SHA‑1, SHA‑512, AES‑256 block encrypt/decrypt, X25519 and Ed25519 (keypair from seed, sign,
  verify). Wrap `IO.getRandomBytes`.
- `Trust/Contracts.lean`: the contracts as Props.
- `trust-report`: enumerate `@[extern]`, `opaque` and `axiom` constants by module; fail on any outside
  `LeanChat.Trust`; print axioms of listed theorems.
- *Demo:* `lake exe trust-report` prints the boundary table. Vectors pass: FIPS 180‑4, FIPS‑197 Appendix C,
  RFC 7748 §5.2/§6.1, RFC 8032 §7.1.
- **Milestone M1: all primitives verified against official vectors.**

### Phase B — OpenPGP in Lean (profile D1)

**S05 · Block-cipher modes in Lean**
- OpenPGP CFB as used by SEIPDv1: zero IV, random prefix plus 2 repeat bytes, no resync.
- AES Key Wrap (RFC 3394) with PKCS#5 padding as used by OpenPGP ECDH.
- Proofs: `cfbDecrypt k (cfbEncrypt k iv m) = m` (needs no contract) and `unwrap k (wrap k m) = some m`
  (from `AesInverse`).
- *Demo/tests:* RFC 3394 §4 vectors, plus CFB cross-checked with the `openssl enc -aes-256-cfb` CLI.

**S06 · Packet framing, MPIs, OIDs, packet dump**
- New and old packet headers. All length encodings, including partial body lengths, which gpg emits when
  streaming.
- MPI and curve OID codecs.
- Proofs: header and length encode/decode roundtrip.
- *Demo:* `lean-chat dev pgp-dump msg.gpg` lists packets (tag, length, nested) the way
  `gpg --list-packets` does, on files produced by gpg.

**S07 · Public key packets & fingerprints**
- v4 public key and subkey packets for EdDSALegacy (22) and ECDH Cv25519 (18), including KDF parameters.
- v4 fingerprint (SHA‑1) and key ID.
- *Demo:* for a key exported from gpg, `lean-chat dev pgp-dump` prints the same primary and subkey
  fingerprints as `gpg --with-subkey-fingerprints --fingerprint`.

**S08 · Signatures (parse, hash, verify)**
- v4 signature packets and subpackets: creation time, issuer fingerprint, key flags, features, preferred
  algorithms, **notation data**. The parser records whether each subpacket is in the hashed or unhashed
  area; only hashed subpackets count for the chat tag.
- Hashing rules for signature types 0x00/0x01 (documents), 0x13 (user ID certification) and 0x18 (subkey
  binding).
- EdDSALegacy verification.
- *Demo:* our tool reports "good" for all self-signatures of a gpg-generated ed25519/cv25519 key, and
  verifies a `gpg --detach-sign` signature. It rejects a 1-bit-flipped signature. RFC 9580 Appendix A v4
  Ed25519Legacy sample key and signature pass.

**S09 · Key generation & transferable keys**
- Generate a primary Ed25519 key (certify + sign), a Cv25519 subkey (encrypt), a user ID, a positive
  certification and a subkey binding.
- Preferences: AES‑256, SHA‑256/512, **compression: none**, MDC feature flag.
- Serialize and parse public and (unprotected) secret transferable keys.
- The lean-chat fingerprint (D7).
- *Demo:* `lean-chat keygen alice` → `gpg --import` accepts both keys; `gpg --check-sigs` reports all good;
  gpg signs with our secret key and we verify, and gpg decrypts what it encrypts to our subkey.

**S10 · Signed messages**
- Literal data packet, one-pass signature and signature: sign and verify.
- Our signatures carry the chat tag as a hashed, non-critical notation (§2.2).
- The literal packet's format, file name and date are not signed (RFC 9580 §5.2.4), so receivers
  ignore them. Ours are `b`, empty, and the signature time.
- *Demo:* our signed message passes `gpg --verify`, which shows the notation and still accepts the
  signature. A `gpg --sign -z0` message passes our *signature* verification, and our tag check reports it
  as untagged.

**S11 · Encryption & decryption**
- ECDH Cv25519 PKESKv3: ephemeral X25519, KDF, AES-KW of the session key with checksum.
- SEIPDv1 with MDC (SHA‑1). The MDC is checked **before any plaintext is released**.
- PKESKs addressed to other keys are skipped unread, so messages with several recipients decrypt. All
  session-key failures after parsing give one error, and so do all MDC failures, so the decryptor is
  not an oracle.
- *Demo:* `gpg --decrypt` reads our ciphertext; we decrypt `gpg --encrypt -z0 -r alice`. Tampered
  ciphertext is rejected.

**S12 · Strict message grammar + codec proofs**
- `OpenPGP.Message`: a parser that accepts **exactly** the profile grammar
  `PKESK⁺ SEIPD{ OPS Literal Sig }` and rejects everything else (compression, unknown critical packets,
  trailing data). Encoder for the same.
- Proofs: `parse (serialize m) = some m` for profile messages, so `serialize` is injective.
- *Demo:* `lean-chat dev seal/open` (sign+encrypt / decrypt+verify) round trips with gpg in both directions.
- Sealing checks that its result is a valid profile message (rather than assuming it), so
  `openMessage_sealMessage` can rely on it.
- **Milestone M2: full OpenPGP interoperability with GnuPG for our profile.**

**S13 · Interop matrix & mutation testing**
- `scripts/interop-gpg.sh`: in a temporary `GNUPGHOME`, run every direction of {keygen, sign, encrypt,
  sign+encrypt} × {us→gpg, gpg→us}.
- **Cross-context replay:** gpg signs and encrypts the bytes of a valid envelope from Alice to Bob, with
  Alice's key but without the chat tag. Bob's client must reject it at check 3. A second case puts the tag
  in the *unhashed* area (`gpg` cannot do this, so the test patches the packet directly); it must also be
  rejected.
- Mutation tests: every single-byte change and truncation of sample messages must produce an error, never
  a crash or acceptance.
- Property tests (Plausible) for the codecs. *Done differently:* every codec's roundtrip and
  canonical-encoding properties are theorems by now, so random roundtrip tests would only re-check
  proved facts, at the cost of a new dependency. Instead a fuzz suite feeds every parser hostile input
  (noise, corrupted and truncated encodings) and checks that nothing throws and that whatever is
  accepted re-encodes to its input.
- The replay test needs a valid envelope, so `Protocol.Envelope` (codec and proofs, planned for S14)
  was written here, with `lean-chat dev envelope`.
- *Demo:* `bash scripts/interop-gpg.sh` prints the matrix, all green. `lake test` runs a few thousand
  mutations.

### Phase C — Application

**S14 · Protocol core (generic) + concrete instance**
- `Protocol.Scheme` (the interface), `Protocol.Envelope` (codec + roundtrip proof), `Protocol.Core`
  (`compose`, `receive` with checks 1–6 from §2.2) and `Protocol.Concrete`.
- In-process tests: Alice→Bob succeeds. Each of these is rejected with its specific reason:
  - tampering;
  - wrong recipient;
  - a forwarded message (Bob→Carol re-encryption);
  - an unknown sender;
  - a key mismatch;
  - a missing chat tag, or a tag only in the unhashed area;
  - a replay, both in the same session and after saving and reloading the seen-set.
- *Demo:* `lake test` shows the attack suite with each rejection reason.
- *As built:*
  - `seal` and `unseal` are Lean keywords, so the `Scheme` operations are `sealFor` and `unsealWith`.
    The others: `encode`/`decode` (envelope), `sign` (with the chat tag), `content` (the signed data,
    unverified), `verify` (check 2), `checkTag` (check 3), `pubOf`, `fingerprint`. Operations return
    `Except String`, so `compose` returns `Except String Wire`; the symbolic instance always succeeds.
    `compose` also takes the time (the envelope's timestamp and the signature's creation time).
  - `Envelope` is generic over its field types (`Envelope Fpr Id Time Body`); the wire codec is the
    instance `ByteEnvelope`, and S25 can choose its own.
  - Contacts and the seen-set are functions (`Fpr → Option PubKey`, `Fpr → MsgId → Bool`), so the client
    backs them with files and the model with the trace. Lookup is by the envelope's `fromFpr`; check 4
    then checks that the pinned key really has that fingerprint, which catches an inconsistent contact
    list. Mallory signing an envelope that names Alice fails check 2.
  - `Concrete.SeenSet` and its JSON form (planned for S15) were needed for the reload test.
  - Proved: `Core.receive_eq_ok`, what acceptance means, for any scheme; `Core.receive_compose`, honest
    runs are accepted, for any scheme that is `Scheme.Correct`; `Concrete.correct`, the OpenPGP scheme is
    correct (under the contracts) for keys as lean-chat makes them.

**S15 · Client store & offline mode**
- `~/.lean-chat/<profile>/`: `secret.asc` (created with 0600 permissions), `contacts.json` (name →
  pinned lean-chat fingerprint + key), `seen.json`, `inbox.jsonl`, `lock`.
- Seen-set handling as in §2.3:
  - pure `Store.accept`, with a proved lemma that the seen-set contains every delivered id;
  - durable temp-file-and-rename writes, completed before a message is displayed;
  - an exclusive profile lock, so only one process writes at a time;
  - no pruning.
- CLI: `keygen`, `whoami`, `export-key`, `contact add <name> <key.asc> --fingerprint <lean-chat fingerprint>`,
  `seal <name>`, `open <file>`.
- Key import (`contact add`) requires valid self-signatures (S08) and enforces key and signature
  expiration times, which S08 parses but does not yet check.
- Tests:
  - opening the same file twice shows the message once, then reports a replay;
  - fault injection: a simulated crash at each step of `accept` never leaves a state that would accept
    the message again;
  - a second process on a locked profile is refused.
- *Demo:* **Alice and Bob chat by exchanging files**, with no server. Their keys can come from gpg.
  Running `open` on the same file twice is rejected as a replay.
- *As built:*
  - The home is `--home`, else `$LEAN_CHAT_HOME`, else `~/.lean-chat`; the profile is `--profile`/`-p`
    (default `default`). `keygen USERID` creates the profile's key, `keygen --import FILE` takes an
    existing secret key (from gpg: `gpg --export-secret-keys` of a key without passphrase), and
    `keygen USERID PREFIX` still writes two files.
  - `OpenPGP.KeyCheck.checkKey` runs at `contact add`, at `keygen --import`, and on both keys at `seal`.
    It is fail-closed: every signature in the key must be a good self-signature, so revocations and
    third-party certifications are refused rather than interpreted.
  - `Client.State.accept` is the pure step; the proofs are over `acceptAll` from the empty state
    (`acceptAll_inv`, `acceptAll_nodup`), and the store checks the invariant when it loads a profile.
  - The inbox is rewritten (temp file, rename) like the seen-set, instead of appended to, so it can
    never hold a partial line. A crash after the seen-set is saved but before the inbox is loses the
    message (never shown): at most once, never twice.
  - Lean exposes no `fsync`: `flush` and `rename` make the files safe against a process crash, not
    against power loss. That is part of `Environment.localStateIntegrity`.

**S16 · HTTP server**
- `lean-chat-server` on `Std.Http.Server`: router, JSON, the API from §2.1, an in-memory store, request
  size limits and structured logging.
- *Demo:* `lake exe lean-chat-server serve --port 8080`, then `curl` registers a key, posts to a mailbox and
  polls it.
- *As built:*
  - The command is `lean-chat-server serve [--host H] [--port P] [--max-body N] [--quiet]`. It listens
    on `127.0.0.1` unless `--host 0.0.0.0` is given; `--port 0` picks a free port, and the server prints
    the address it listens on.
  - `Server.route : now → State → Request → State × Response` is the whole API, so it is tested without
    sockets; `Server.Http` only reads the body, runs `route` under a mutex, logs, and writes the JSON.
  - The server's checks are hygiene only (D3): names, keys (`checkKey`: usable now), fingerprints, and
    that a posted message is an armored lean-chat message (`parseMessage`). Keys and messages are stored
    re-armored from their bytes. Message ids are increasing across all mailboxes.
  - A body over the limit is refused by `Std.Http`'s parser with a bare `413` (no JSON body).
  - Mailboxes accept messages for any fingerprint, registered or not (S19: only registered keys, and
    mailboxes are capped).
  - `OpenPGP.KeyFile` now holds the key-file helpers that client and server share.

**S17 · HTTP client**
- A small HTTP/1.1 client over `Std.Async.TCP`. It reuses the H1 machine in `Direction.sending` if that
  works out; otherwise it is a minimal Content-Length-only client written by hand. Includes URL parsing,
  timeouts and JSON.
- *Demo:* `lean-chat dev http-get http://127.0.0.1:8080/v1/health`.
- *As built:*
  - The H1 machine worked out. `Std.Http` has no client of its own, but its machine is pure and
    direction-aware, so `Net.HttpClient` uses it as is: `Exchange.start` gives the request bytes,
    `Exchange.feed` takes the bytes received, and only `request` does I/O. Responses may be
    fixed-length, chunked, or read to the end of the stream; interim `1xx` heads are skipped.
  - One request per connection (`Connection: close`). Time limits: looking up the host and connecting
    (10 s each by default), and the exchange itself (30 s). A read is cancelled when its time is up
    (`Selectable.one` over `recvSelector` and a timer, as `Std.Http`'s server does): a read abandoned
    by `Async.race` on a silent server never finishes and kept the process from exiting. Host names go to the OS resolver
    (`Std.Async.DNS`) and each address is tried in turn. Responses over 16 MiB are refused; proved:
    `Exchange.feed_bounded`, the body held in memory never exceeds the limit, whatever the server sends.
  - `Net.Url`: `http://` and `https://` only, no user names, fragments or IPv6 literals, visible ASCII
    paths (no percent-decoding). A base path is allowed (`http://host/chat`) and prefixed to API paths.
    `https://` URLs parse but are refused until S21 (which serves them over TLS).
  - `Client.Remote`: `health`, `register`, `lookup` (`none` on 404), `post`, `fetch`; a refusal is an
    error with the server's message and the status. Answers are only checked for shape: the client
    checks keys and messages itself (S18).
  - `lean-chat dev http-get [-i] [--timeout MS] URL` and `dev http-post … URL [FILE]`: exit 0 on 2xx.
  - `parseIPv4` moved from `Server.Http` to `Net.Url`.

**S18 · Online chat (MVP)**
- Client commands:
  - `register --server URL`
  - `contact fetch <name>`: shows the fingerprint and requires `--fingerprint` to match or an explicit
    interactive confirmation. This is the key-binding UX.
  - `send <name> <text>`
  - `inbox`
- *Demo:* **two terminals, Alice and Bob chatting through the server.**
- **Milestone M3: working encrypted chat over HTTP.**
- *As built:*
  - `lean-chat register NAME [--server URL]`, `contact fetch NAME [--fingerprint FPR]`,
    `send NAME [TEXT...]`, `inbox`, in `Client.Online`. `register` saves the server and the name in the
    profile's `server.json`; the other commands use it unless `--server` is given. Registering again
    with the same key is accepted; a name held by another key is refused, and so is a server that
    reports a fingerprint other than the key's.
  - `contact fetch` checks the key the server sends (`checkKey`, and that it has the fingerprint the
    server reported), then pins it only if the user confirms the fingerprint: `--fingerprint` must
    match, or, at a terminal, the user sees it and types `yes`. Without either nothing is pinned, and
    the instructions do not offer the server's fingerprint for copying. `contact add` and
    `contact fetch` share the pinning code.
  - `inbox` holds the profile lock throughout; it pages through the mailbox from the cursor and passes
    every message to the pure `Client.accept` (checks 1–6, the seen-set). A delivered message is saved
    (seen-set, then inbox) before it is shown; a rejected one is reported with its reason and the exit
    code is 1. The cursor (per server and mailbox) is saved after each page, so a crash means messages
    are fetched again and rejected as replays: the cursor saves work, the seen-set gives the guarantee.
    Proved: `ServerConfig.cursor_setCursor`.
  - Not yet: forwarding and the evil server are S19's end-to-end tests; the interactive `chat` is S22.

**S19 · Server hardening & automated end-to-end tests**
- Server: append-only JSON-lines persistence that survives a restart; names, fingerprints and armor are
  validated; mailbox caps; pagination.
- `Test/E2E`: spawns the server on an ephemeral port in a temp directory and creates three client
  profiles. Scenarios:
  - the happy path;
  - a server that injects or modifies messages (a test-only "evil server" mode);
  - forwarding;
  - **replay:** the evil server re-delivers old messages, both within a session and after the client
    restarts;
  - **concurrent clients:** two `inbox` processes on the same profile; exactly one shows each message, and
    the other waits for the lock or is refused.
- *Demo:* `lake test` includes E2E. Restart the server and the mailboxes are still there.
- *As built:*
  - `lean-chat-server serve --data DIR [--max-mailbox N]`. `Server.handle` returns the response and
    the change (`Event`: a user registered, a message stored); `State.apply` makes the change, and
    `route` is the two. With `--data`, the handler appends the event to `DIR/log.jsonl` and flushes it
    before applying it, under the mutex; if the write fails, nothing changes and the answer is `500`.
    On start the log is replayed, then rewritten compacted (temp file, rename). A torn last line is
    dropped; any other bad line stops the server with its line number. Without `--data` the state is
    in memory, as before. Proved: `Server.route_log`, the state after a request is the replay of the
    log with its event.
  - Hardening: a key can be registered under one name only (`409`); messages are accepted only for
    registered keys (`404`), so there are as many mailboxes as users; a mailbox keeps its newest
    `--max-mailbox` messages (default 10 000). Dropping the oldest rather than refusing new messages,
    because there is no way to delete messages and a refusing mailbox would stay full for good; a
    reader that far behind loses messages, which the threat model allows. Proved: `keepLast_push`,
    and `fetch_store` restated for capped mailboxes. Names, fingerprints, armor and pagination were
    already validated in S16.
  - Not done: the log is compacted only at start, so it grows between restarts (disk use is
    availability, out of scope).
  - `Test/E2E/Scenarios.lean`: suites `e2e` (a `lean-chat-server --data` process, restarted on the same
    port) and `e2e-evil`; every client is a `lean-chat` process with a time limit. Concurrency: two
    `inbox` processes on one profile, three rounds; in practice one of each pair finds the profile in
    use, and each message is shown by exactly one.
  - The evil server (`Test/E2E/Evil.lean`) is the real handler with a hostile mailbox read (tamper,
    duplicate, ignore the cursor, never advance) and unchecked injection. It lives in `Test/`, never in
    `lean-chat-server`. Forwarding is done by bob, a user, against the honest server.
  - Found by the tests, as designed: after a tampered copy is rejected, the genuine message is still
    accepted when it arrives intact, because a rejected copy is not recorded as seen.

**S20 · TLS: engine bindings + HTTPS server**
- Bind the BearSSL engine API (sans-IO buffers) in `Trust/FFI.lean`.
- `Net.Tls`: drive the engine from Lean sockets. `TlsTransport` instance for `Std.Http.Transport`.
- Server flags `--tls-cert`/`--tls-key`. `scripts/gen-dev-cert.sh` uses the openssl CLI to make an EC P‑256
  self-signed certificate.
- *Demo:* `curl --cacert dev-cert.pem https://localhost:8443/v1/health`.

- *As built:*
  - `c/shim/lc_tls.c`: ten functions over one opaque `TlsEngine` (`TlsEngine.Pointed` in
    `Trust/FFI.lean`): `tlsServerNew` (`br_ssl_server_init_full_ec`), `tlsClientNew`
    (`br_ssl_client_init_full` with `br_x509_knownkey` for the pin), and the engine's state, error,
    and record/plaintext buffer calls (each one call plus its acknowledgement), `flush` and `close`.
    TLS 1.2 only, renegotiation off, 32 bytes of OS randomness per engine. The engine, its buffers and
    copies of the certificates and key live in one structure inside a Lean `ByteArray` held by an
    external object (no `malloc`, no new libc function), wiped when freed. No contracts: no theorem
    uses TLS.
  - `Net.Tls`: PEM and the DER structures needed (SEC1 and PKCS #8 EC keys; a certificate's public
    key and signature algorithm) decoded in Lean, so the shim parses nothing; EC keys on P-256, P-384
    and P-521; RSA and encrypted keys refused; a key file that names its public key must match the
    certificate. `Conn`: a pump task owns engine and socket (records out, records in, plaintext through
    two channels; `Selectable.one` over the socket and the outgoing channel, so nothing is left
    pending). It is the `Std.Http.Transport` (no separate `TlsTransport` module). `Tls.serve` is
    `Std.Http.Server.serve` with each accepted socket wrapped, reusing `Std.Http.Server`'s
    shutdown; a TLS failure is reported to the handler's `onFailure` (logged by the server).
  - Found while building it: BearSSL may offer the records to send in several pieces; the pump takes
    them until none are left before waiting (the first version stalled the handshake).
  - The client side (`Tls.connect`, pinned to the server's EC public key) is in place for the tests;
    S21 builds the HTTPS client and its pin format on it.
  - `scripts/gen-dev-cert.sh` (self-signed P-256 for localhost and 127.0.0.1, one year) and
    `scripts/gen-tls-fixtures.sh` (the test keys and certificates, 100 years).

**S21 · HTTPS client with pinning**
- Client TLS with BearSSL `x509_knownkey`, which pins the server's public key from
  `--server-pin <sha256>`, or with trust anchors loaded from a PEM file.
- *Demo:* the S18 scenario over `https://`. A mismatched pin is refused.
- **Milestone M4: chat over HTTPS.**
- *As built:*
  - Not `x509_knownkey`: it needs the whole key, and a pin is a hash. The client engine has two modes
    (`tlsClientNew`). *Capture*: a small X.509 class in `lc_tls.c` decodes the server's certificate with
    BearSSL's `br_x509_decoder` and gives its key to the engine, which then checks the server's
    handshake signature with it. Once the handshake is done, and before any plaintext moves, the pump
    runs `Trust.verify`: Lean reads that key (`tlsServerKey`), re-encodes it as a DER
    `SubjectPublicKeyInfo` (EC or RSA), hashes it and compares with the pins. Hashing the key BearSSL
    actually used, rather than parsing the certificate a second time in Lean, leaves no room for the
    two parsers to disagree. *Anchors*: BearSSL's `x509_minimal` with the CA certificates (decoded by
    `br_x509_decoder`), the date from Lean (`x509Time`), and the server name.
  - Pins: `sha256//BASE64` (or 64 hex digits), several separated by `;` for a change of key; the same
    format as curl's `--pinnedpubkey`, and the tests check against openssl's pins and curl's
    acceptance. `lean-chat-server` prints its pin at startup; `lean-chat dev tls-pin CERT.pem`
    computes it from a certificate.
  - No system certificate store: an `https://` server needs `--server-pin` or `--server-ca`, or the
    request is refused before connecting. With `--server-ca`, the URL must use a host name the
    certificate names (BearSSL matches DNS names, not IP addresses).
  - `Net.HttpClient` reads the response from a socket or a TLS connection through one function; when
    a TLS connection ends early, the error is the TLS reason (for example, the pin check). `register`
    saves `--server-pin` (or the absolute path of `--server-ca`) with the server in `server.json`; a
    value given on the command line wins.

**S22 · Interactive chat & polish**
- `lean-chat chat <name>`: a REPL that sends typed lines and polls concurrently (`Std.Async` tasks).
  Shows timestamps and verification status, and handles errors clearly. It holds the profile lock for the
  whole session, and every received message goes through `Store.accept`.
- `docs/BUILD.md` and `docs/TESTING.md` finalized, plus a user guide.
- *Demo:* a live two-party chat session.
- *As built:*
  - The session is `Client.chatSession` over a `ChatIO` (read a line, print a line on either stream),
    so the tests drive it in process; the command gives it the terminal. The polling task is a
    dedicated `IO` task (a blocking `getLine` and HTTP time limits make plain tasks simpler than
    `Std.Async` here); it is the only writer of the profile while the session holds the lock, and
    leaving waits for its current fetch, saves included. `receiveNew` became `receiveHeld` (lock held
    by the caller) plus the locked wrapper.
  - Messages from other contacts are shown in the session too (marked), since fetching reads the
    whole mailbox and they would not appear in a later `inbox`.
  - The sender's signed time is shown in UTC (`HH:MM UTC`, with the date if not today); Lean's
    standard library has no time zones.
  - Polish found on the way: a contact could forge lines of the client's display with line breaks or
    terminal escape sequences in a message. `Client.Display.displayLines` now escapes control and
    bidirectional characters, and `inbox`, `open` and `chat` indent message text, with the proof
    `displayLines_safe`. The evil server gained an `unavailable` mode, for the session's failure and
    recovery reports.

### Phase D — Security proof

**S23 · Dolev–Yao message algebra & closures**
- `Model.Msg` and `Key` (§6.1); `invKey`; `parts`, `analz`, `synth` as inductive sets.
- Basic lemmas: monotonicity, idempotence, `analz ⊆ parts`, and the behaviour of `parts` and `analz` on
  `insert` for atoms and pairs.
- *Check:* `lake build LeanChat.Model.Closure`, with no `sorry` (trust-report).
- *As built:*
  - No Mathlib, so `Model.Set α := α → Prop`, with the core notation classes (`∈`, `⊆`, `∪`,
    `insert`, `{x}`, `∅`), `image`, `setOf` and the lemmas the proofs use. Inductive predicates are
    declared with type `Set Msg` directly.
  - `Agent` is `user n | spy` (the server is part of the spy, D3); which users are compromised will
    be a parameter (`bad`) of the trace semantics.
  - `Msg` has one atom more than §6.1: `number n`, a public value, for the envelope's time (S25's
    symbolic `Scheme` needs one). `agent`, `tag` and `number` are public in `synth`; `nonce` and
    `key` cannot be guessed. (S23 also made `text` public; S25 reverted that, see there.)
  - `keysFor H` is stated as `{k | ∃ x, crypt (invKey k) x ∈ H}`, equal to Paulson's form since
    `invKey` is an involution (`invKey_invKey`).
  - Beyond the plan: `analz_insert_key` (a key that opens nothing extractable adds only itself),
    `analz_insert_sign` (signatures hide nothing), the `keysFor` insertion rules, and the `synth`
    inversion lemmas (`key_mem_synth`, `nonce_mem_synth`, `crypt_mem_synth`, `sign_mem_synth`,
    `mpair_mem_synth`), which S24's interaction lemmas start from.

**S24 · Closure lemma library**
- Paulson's core results: `parts (synth H)`, `analz (synth H)`, `synth (analz H)` interactions; `analz`
  under insertion of `crypt` and `sign` terms (key known or not known); `parts_insert_*` rewrite set.
- *Check:* all lemmas proved. Small `example`s document typical use.
- *As built:*
  - In `Model.ClosureLemmas`. Signatures need no case split under `analz` (they hide nothing):
    `analz_insert_sign` (S23) is unconditional.
  - Beyond Paulson's list, the `fake` lemmas the trace inductions will use directly:
    `synth_analz_insert_eq` (after a fake message the attacker can build exactly what it could
    before), `fake_analz_key`, `fake_analz_nonce`, `fake_parts_key`, `fake_parts_nonce`,
    `fake_parts_sign` (no new signature by an agent whose signing key is not extractable),
    `fake_parts_crypt`.
  - `Model.Set` gained `union_self`, `union_eq_left`, `union_eq_right`.
  - The main example computes, with the rewrite rules, that an attacker holding Bob's public key
    and its own private key learns neither the session key nor the text of a (simplified) chat
    message from Alice to Bob.

**S25 · Symbolic instance & trace semantics**
- `Model.Symbolic : Scheme`, then `Trace` (§6.2), using `Core.compose`/`Core.receive` instantiated
  symbolically.
- Unfolding lemmas for the Core functions at the symbolic instance.
- The trace includes the `oracle` rule (§6.2), so honest keys also sign arbitrary data outside chat.
- `honest_run_possible` (non-vacuity).
- **Attack demos**, each an `example` with an explicit trace:
  - *Forwarding:* a copy of Core *without* the `to = me` check (check 5) admits a trace in which Carol
    accepts a message from Alice that Alice sent to Bob.
  - *Cross-context replay:* a copy *without* the tag check (check 3) admits a trace in which the attacker
    uses the `oracle` rule to get Alice's signature on an envelope, and Bob accepts it.
- *Check:* `#eval` prints an honest trace; both attack examples compile.
- *Risk control:* this stage validates the Scheme/Core design against the model **early**. Do it right
  after S14 (see the recommended order).
- *As built:*
  - **The Scheme/Core design fit without changes.** `Symbolic` is an `abbrev` of `Scheme`, and
    every check of `Core.receive` is one symbolic operation. `Sym.receive_eq_ok` turns
    `Core.receive_eq_ok` into a statement about terms. `Core.receive_compose` gives the honest
    delivery of `honest_run_possible` directly, through `Sym.correct`.
  - Symbolic choices:
    - Keys and fingerprints are agents. Fingerprints identify keys, which is what the
      assumption `keyBinding` provides for the real ones.
    - The envelope is `⦃agent from, ⦃agent to, ⦃nonce id, ⦃number time, text body⦄⦄⦄⦄`.
    - The randomness is the session key's index.
    - Unsealing accepts only a session key (`sess k`) in the PKESK. The abstraction maps any
      symmetric key to one.
  - **Texts are unguessable.** S23 made `text` public in `synth`. Then the attacker could send any
    text, which puts it in `analz (spies evs)`, and §6.3's confidentiality would be false. Now
    texts, like nonces, are had only by learning them.
    - A new rule `gen` lets the attacker invent fresh nonces, texts and session keys. This is how
      its own messages get ids and bodies, and it keeps the attacker as strong as intended (it
      can make as many distinct values as it likes).
    - `synth.text` was removed. `text_mem_synth`, `fake_analz_text` and `fake_parts_text` were
      added.
  - Changes to §6.2:
    - Events carry the time (`sent a b id time t`, `delivered b a id time t`), so the theorems
      can also state agreement on it.
    - There is an event `gen x`.
    - `send` requires the id, the session key and the body to be fresh (`∉ used evs`).
    - `recv` lets `B` use any contact list, since check 4 makes wrong pins harmless at this
      instance.
  - `Run rcv bad` takes the receive function as a parameter, and `Trace bad` is
    `Run (Core.receive Symbolic) bad`. The attack demos run copies of `Core.receive` without
    check 5 or check 3 under the same rules. For each attack, an `example` shows by `rfl` that the
    real `Core.receive` refuses its message, with the missing check's reason.
  - `spy` is an agent name. It is normally in `bad`, but nothing requires it. The attacker's
    initial knowledge is every public key and the private keys of `bad`.
  - `used []` is the long-term keys. `parts_spies_subset_used` shows that a fresh value has not
    been seen.
  - `Model.Msg` and `Model.Trace` print in the papers' notation (`#eval honestTrace`). The test
    suite `model-symbolic` runs the S14 attack list as terms.

**S26 · Long-term key secrecy & regularity**
- Honest private keys never appear in `parts (spies evs)`.
- *Chat-tagged* signatures by honest agents in traffic originate from `send` events. Signatures from
  `oracle` are never chat-tagged.
- Freshness lemmas (fresh atoms are unused in earlier events).
- *Check:* lemmas proved.
- *As built:*
  - In `Model.KeySecrecy`. A `recv` event adds nothing to the traffic, so every lemma is proved for
    `Run rcv bad` with any receive function, and holds for `Trace bad` in particular.
  - **Key secrecy** is proved for every long-term key at once: a long-term key is a part of the
    traffic only if the attacker had it from the start (`longTerm_parts_spies`). So an agent's
    private keys are seen, or learned, exactly when the agent is in `bad`. Each of these is an iff.
  - **Signature origin.** `chatSig_parts_spies`: a chat signature by an honest agent in
    `parts (spies evs)` signs `encodeEnv ⟨A, B, n, time, t⟩` for some `sent A B n time t ∈ evs`.
    - The `fake` and `oracle` cases rest on `fake_parts_sign` (S24): the attacker can't make the
      signature without the signing key, which it doesn't learn.
    - `oracle` signatures carry `tag (other j)`, so they are never chat signatures
      (`oracle_not_chatSig`).
    - `Sym.encodeEnv_injective` turns the conclusion into `chatSig_encodeEnv_parts_spies`. This is
      the form S29 uses.
  - **Regularity.** `sent_says`: every `sent` is next to the message it composed. `sent_honest`
    and `delivered_honest`: only honest agents send and deliver.
  - **Freshness.** What an event contains is `used` from then on (`used_of_says`, `used_of_sent`,
    `used_of_delivered`). With the `send` rule's freshness premises, this gives:
    - `sent_unique_nonce`: an id belongs to at most one `sent` event (S29's injectivity);
    - `sent_unique_text`: a body belongs to at most one `sent` event (S28 identifies a message by
      its body).
  - `Model.Trace` gained `spies` equation lemmas (`spies_says`, …) for `simp`.

**S27 · Session-key secrecy**
- For `send A B` with `B ∉ bad`, `key (sess k) ∉ analz (spies evs)`. This is the analogue of Paulson's
  `analz_image_freshK` / session-key compromise argument, and it is the hardest proof in the project.
- *Check:* proved. If it overruns, split it into "single-message lemma" and "trace induction".
- *As built:*
  - In `Model.SessionKeys`, for `Run rcv bad` with any receive function. It did not overrun: the
    two halves are two sections of one file.
  - **Single message.** `analz_insert_sealed`: sealed to a recipient whose private key the attacker
    lacks, under a session key it lacks, a message teaches its two ciphertexts and nothing more.
    `analz_insert_sealed_open`: with the recipient's private key, the attacker also gets the
    session key and what the signed envelope gives. `analz_send_key` combines them for the message
    of a `send`: the keys learned are the old ones, plus the session key exactly when the
    recipient is in `bad`.
  - **No `analz_image_freshK`.** Paulson needs it because his session keys travel under other
    session keys. Here an honest message carries only its own fresh session key, and the attacker
    sends only what it can build. So each rule's effect on `analz` is computed exactly, given two
    invariants:
    - `key_used_of_crypt`: no ciphertext in the traffic is under an unused key;
    - so `analz_insert_fresh`: a value `gen` invents, or a fresh session key, opens nothing.
  - **Naming the send.** The theorem's hypothesis is the trace's shape,
    `says A B (sealed B k s) :: sent A B n time t :: evs₀ <:+ evs`, because only `send` produces a
    `sent` event and `sent_suffix` shows its message lies just above it. A `says` event alone would
    not do: when `spy ∉ bad`, the attacker's `says spy B …` looks like an honest message from
    `spy`. `sent_sessKey_secret` is the form from a `sent` event.
  - `sessKey_analz_of_bad`: a message to a compromised agent gives up its session key, so the
    hypothesis `B ∉ bad` is needed.
  - Text secrecy (S28) can use the same step lemmas; it does not need session-key secrecy as a
    separate invariant.

**S28 · Confidentiality theorem**
- `confidentiality` (§6.3): text secrecy from session-key secrecy, plus "delivered only to B", from the
  unseal semantics and the `to = me` check.
- *Check:* `#print axioms confidentiality` → standard axioms only.
- *As built:*
  - In `Model.Confidentiality`. The statement is §6.3's, with the time added to the events (S25):
    `sent A B n time t ∈ evs → B ∉ bad → text t ∉ analz (spies bad evs) ∧
    ∀ C a m time', delivered C a m time' t ∈ evs → C = B`.
    - `A ∉ bad` is not a hypothesis, because `sent` implies it (`sent_honest`).
    - There is no `(asm : Assumptions)` yet. In the symbolic model the assumptions are built into
      the rules: keys are agents (`keyBinding`), and the `oracle` rule never makes chat signatures
      (`signatureDomain`). S30 states them and derives the concrete corollaries in
      `Security.lean`.
  - **Text secrecy** (`text_secret`) holds for runs with any receive function. It is proved like
    S27, with `analz_send_text` in place of `analz_send_key`. The body is fresh at its `send`, so
    it identifies the send, and no trace-shape hypothesis is needed. It does not use session-key
    secrecy: each step's effect on `analz` is computed exactly.
  - **Delivered only to `B`** (`delivered_only_to`) is about the client's code, so it is stated for
    `Trace`. The delivering client `C` is the envelope's recipient (check 5, via
    `Sym.receive_eq_ok`). The signed envelope it opened falls into one of two cases, by the new
    `chatSig_parts_spies_origin` (for any signer, honest or not):
    - an envelope its signer sent: bodies belong to one `sent` event (`sent_unique_text`), so
      that send went to `C`, and `C = B`;
    - something the attacker can build: building an envelope needs its body
      (`body_mem_analz_of_synth`), which contradicts text secrecy.
  - `text_analz_of_bad`: a body sent to a compromised agent is learned, so the hypothesis `B ∉ bad`
    is needed.

**S29 · Authenticity & no-replay**
- `authenticity`: origin from `parts` and the signature lemma, plus agreement on sender, recipient, id and
  body via the envelope checks.
- `no_replay`: from the seen-set check (check 6) and the definition of `seenIn`.
- Both theorems hold with the `oracle` rule in the model.
- *Check:* `#print axioms` clean for all three.
- *As built:*
  - In `Model.Authenticity`, for `Trace` (they are about the client's checks). As with S28, there
    is no `Assumptions` hypothesis yet (S30).
  - `authenticity`: `delivered B A n time t ∈ evs → A ∉ bad → sent A B n time t ∈ evs`. The
    agreement covers sender, recipient, id, time and body.
    - Checks 2–4 make the opened signature `A`'s chat signature on the envelope.
    - The attacker lacks `A`'s signing key, so the signature was already in the traffic
      (`fake_parts_sign`).
    - Then S26's `chatSig_encodeEnv_parts_spies` gives `A`'s `send` of exactly that envelope, and
      check 5 makes its recipient `B`.
  - `no_replay` is §6.3's form: a `delivered` event occurs at most once. It follows from the
    stronger `deliveries_le_one`: `B` delivers id `n` from `A` at most once, whatever the time and
    body. That is counted with `isDeliveryOf`, now also the predicate `seenIn` is built from, so
    check 6 refuses exactly what is counted.
    - The injectivity comes from check 6 alone. S26's `sent_unique_nonce` turned out not to be
      needed.
  - `injective_agreement` combines the two: a delivery as from an honest agent matches its send
    and is the only delivery of that id from that agent.
  - **A third attack**, `replay_attack` in `Model.Attacks`: with a receiver whose seen-set is always
    empty, the attacker resends Alice's message and Bob delivers it twice. Each of checks 3, 5
    and 6 now has a trace showing what goes wrong without it. The `model-symbolic` suite gained
    the matching two checks (18 in all).

**S30 · Assumption consolidation, concrete corollaries, release**
- Finalize `Trust/Assumptions.lean`. State `DolevYaoSound` precisely over executions of the concrete Core.
- Connect the `Store.accept` lemma (S15) and `localStateIntegrity` to the model's `seenIn`, so that
  `no_replay` carries over to the concrete client.
- Derive the concrete-level corollaries in `Security.lean`.
- `docs/SECURITY_PROOF.md`: an English rendering of each theorem and assumption, and what is *not* claimed.
- `docs/ASSUMPTIONS.md`, generated or checked against `trust-report` output.
- *Demo:* `lake exe trust-report` prints the final TCB plus axiom audit, and CI enforces it.
- **Milestone M5: machine-checked security theorems with audited assumptions.**
- *As built:*
  - **The concrete world** (`LeanChat/Security/Execution.lean`, no assumption):
    - A `World` gives each user's key under its lean-chat fingerprint (filed consistently, a proof
      field), who is honest, whose keys are leaked, and what each user has pinned.
    - `Exec w` is the runs over bytes. The attacker puts any bytes on the wire. Honest users run
      `Concrete.compose` to a pinned contact, and `Concrete.receive` with a seen-set holding what
      they delivered. Honest keys sign anything outside lean-chat (the concrete `oracle`).
    - A `Concretization` maps symbolic agents, ids and texts to bytes. It need not be injective:
      two messages saying "hello" are distinct symbolic texts.
  - **The assumptions** (`LeanChat/Trust/Assumptions.lean`) are §6.4's, as `Prop`s:
    - `keyBinding` and `localSecrecy` are about the `World`;
    - `rngFresh` (no sender repeats an id) and `signatureDomain` (outside signatures lack the chat
      tag) are about the run;
    - `localStateIntegrity` is about a client's state: it records everything that user delivered;
    - `DolevYaoSound` is closed. Every run, with `keyBinding`, `localSecrecy` and
      `signatureDomain`, has a `Model.Trace` with `bad` = the leaked users and the same `sent` and
      `delivered` events in the same order (`filterMap` equality).
    - `Assumptions w evs` bundles what the concrete theorems take. `Contracts.Primitives` is not
      in it: the security theorems do not use it.
  - **The theorems** (`LeanChat/Security.lean`):
    - `authenticity`: pulled back from `Model.authenticity` through the correspondence, with
      `localSecrecy` making the sender symbolically honest.
    - `delivered_only_to`: concrete. Messages are identified by sender and id, because bodies on
      bytes may repeat; it follows from `authenticity` and `rngFresh`.
    - `confidentiality`: stated of the run's symbolic counterpart. The text standing for each
      message to an honest recipient is never learned, and no other client delivers it. What
      that means for bytes is what `DolevYaoSound` asserts.
    - `no_replay` and `deliveries_le_one` take **no assumption**. They follow from check 6 of the
      concrete code (`Client.receive_not_seen'`) and `Exec`'s seen-set.
    - `accept_exec` links them to the client: from a state with `State.Inv` (checked by the store
      on load) and `localStateIntegrity`, a delivery by `Client.accept` is an `Exec.recv` step, and
      the new state again satisfies `localStateIntegrity`. This is the S15 lemma connected as
      planned. The connection goes to `Exec`'s seen-set rather than to `Model.seenIn`, because the
      model is reached only through `DolevYaoSound`.
  - **trust-report changes:**
    - It now lists every `Prop`-valued definition or structure under `LeanChat.Trust`, with
      parameters or not, so the environment assumptions appear. Abbreviations are helpers and are
      not listed (`Contracts.ValidAesKey` became an `abbrev`).
    - It prints, for each documented theorem of `LeanChat.Security`, the assumptions its statement
      takes and its axioms.
    - The `trust-boundary` suite checks that `docs/ASSUMPTIONS.md` names every listed assumption.
    - The fixture gained a parameterized assumption, a structure, and an `abbrev`.
  - `docs/SECURITY_PROOF.md` renders the theorems and assumptions in English. It also lists what is
    not claimed: metadata, delivery, forward secrecy, deniability, accuracy of times, guessing and
    length, the bridge itself, careless pinning, several devices.

### Recommended execution order and dependencies

```
S01 → S02 → S03 → S04 → S05 → S06 → S07 → S08 → S09 → S10 → S11 → S12 → S14
                                                                          │
           ┌──────────────────────────────────────────────────────────────┤
           ▼                                                              ▼
   S23 → S24 → S25  (de-risk proof/Core fit)             S15 → S16 → S17 → S18 → S19
           │                                                              │
           ▼                                                              ▼
   S26 → S27 → S28 → S29                                   S13, S20 → S21 → S22
           └──────────────────────────────► S30 ◄─────────────────────────┘
```

S23–S24 depend on nothing else and can start at any time, for example alongside Phase B.
S25 needs S14. If S25 shows that the `Scheme` interface is awkward to reason about, change S14 *before*
the client and server are built on it.

---

## 8. Building and testing (target state — maintained in `docs/BUILD.md` / `docs/TESTING.md`)

**Prerequisites**
- Git and [elan](https://github.com/leanprover/elan). The toolchain is installed automatically from
  `lean-toolchain`.
- **No system C compiler is needed.** Lake compiles the vendored C with the clang that ships with Lean.
- Optional: GnuPG ≥ 2.2 (interop tests; Git for Windows ships one), the `openssl` CLI (dev TLS
  certificates), and `curl`.

**Build**
```bash
lake build                         # library, lean-chat, lean-chat-server, trust-report, all proofs
lake build LeanChat.Security       # just the security theorems (and everything they depend on)
```

**Test**
```bash
lake test                          # vectors + unit + protocol attack suite + E2E (spawns a server)
lake exe trust-report              # trust-boundary + axiom audit; non-zero exit on violation
bash scripts/interop-gpg.sh        # GnuPG interop matrix (uses a throwaway GNUPGHOME)
```

**Run**
```bash
# server (HTTP, or HTTPS with a dev cert)
lake exe lean-chat-server serve --port 8080 --data ./server-data
bash scripts/gen-dev-cert.sh ./dev-tls
lake exe lean-chat-server serve --port 8443 --data ./server-data \
    --tls-cert ./dev-tls/cert.pem --tls-key ./dev-tls/key.pem

# clients (each profile is a separate key + store)
lake exe lean-chat --profile alice keygen 'Alice <alice@example.org>'
lake exe lean-chat --profile alice register alice --server http://127.0.0.1:8080
lake exe lean-chat --profile bob   keygen 'Bob <bob@example.org>'
lake exe lean-chat --profile bob   register bob --server http://127.0.0.1:8080
lake exe lean-chat --profile alice whoami          # prints the lean-chat fingerprint, give it to Bob out of band
lake exe lean-chat --profile bob   contact fetch alice --fingerprint <ALICE_FPR>
lake exe lean-chat --profile alice contact fetch bob   --fingerprint <BOB_FPR>
lake exe lean-chat --profile alice send bob "hello"
lake exe lean-chat --profile bob   inbox
lake exe lean-chat --profile bob   chat alice          # interactive
```

**What each test layer covers**

| Layer | Location | Covers |
|---|---|---|
| Known-answer vectors | `Test/Vectors` | Every primitive and mode (NIST, RFC 3394/7748/8032/9580) |
| Unit/property | `Test/Unit` | Codecs, armor, packets, envelope; Plausible roundtrips |
| Mutation | `Test/Unit/Mutation` | Every byte flip and truncation is rejected cleanly |
| Protocol attacks | `Test/Protocol` | Tamper, forward, replay (including after reloading the store), impersonation, unknown sender, missing or unhashed chat tag |
| Store | `Test/Unit/Store` | Seen-set durability under simulated crashes, profile lock |
| End-to-end | `Test/E2E` | Real server process + clients, including "evil server" mode, replay across client restarts, concurrent clients |
| Interop | `scripts/interop-gpg.sh` | Bidirectional compatibility with GnuPG; cross-context replay of gpg signatures is rejected |
| Proof audit | `trust-report` | No `sorry`/axioms; externs only in `LeanChat.Trust` |

---

## 9. Risks and mitigations

| Risk | Impact | Mitigation |
|---|---|---|
| Compiling vendored C with the bundled clang on Windows | Blocks S03 | Kept to one stage; fallback is MSYS2 clang/mingw. BearSSL and Monocypher are plain C99. |
| `Std.Http` is new and its API may change on toolchain bumps | Rework of S16/S17 | Toolchain is pinned; HTTP code stays behind a thin adapter; fallback is our own minimal H1 (small). |
| OpenPGP encoding details (0x40-prefixed points, reversed Cv25519 secret, KDF param layout, MPI bit counts) | Interop failures | gpg on every stage from S06, and RFC 9580 sample data. |
| Session-key secrecy proof (S27) is long | Schedule | S25 early to fix the shape of the model; Paulson's Isabelle proofs as a blueprint; split the stage if needed. |
| Generic `Core` turns out awkward to reason about | Proof friction | Keep Core tiny (≈100 lines), first-order, with no IO; S25 directly after S14. |
| SEIPDv1 (CFB + MDC) is a weaker basis for "ideal authenticated encryption" than AEAD | Strength of `DolevYaoSound` | Strict MDC-before-release and reject-all-errors; documented caveat; v6/SEIPDv2 stretch goal. |
| The seen-set is lost or rolled back (crash, backup restore, second device) | Replays accepted | Durable atomic writes, profile lock and crash fault-injection tests (S15). What remains is stated as `localStateIntegrity`; the user guide (S22) warns against restoring old profiles or sharing a key across devices |
| BearSSL is no longer actively released | TLS maintenance | TLS is outside the proof's trust base; alternatives are a TLS-terminating reverse proxy, or swapping to OpenSSL behind the same FFI module. |

---

## 10. Stretch goals (after S30)

- RFC 9580 v6 profile (Ed25519/X25519 algorithms 27/25, SEIPDv2 with AES‑OCB, OCB mode in Lean), which
  makes `DolevYaoSound` cleaner.
- Passphrase-protected secret keys (S2K iterated+salted, or Argon2 via Monocypher).
- Authenticated mailbox access (signed requests) and server-side deletion. **Planned as S49
  (§10.5), with the red-team findings.**
- Group messages (multi-recipient PKESK) with a corresponding multi-party theorem.
- Detecting dropped or reordered messages: per-conversation sequence numbers or a hash chain, with a
  theorem that the delivered sequence is a prefix of the sent one. **Done as S31–S34 (§10.1).**
- Bounded seen-set: reject messages whose signed timestamp is older than a cutoff, and prune ids older
  than that cutoff. Needs a clock-monotonicity assumption and time in the model. (S31's counters
  replace the seen-set with one number per contact, which bounds the state without using time.) **Done as S35–S36 (§10.2).**
- Multi-device support: a seen-set synchronized between devices, or per-device subkeys.
- Key rotation and revocation, and a theorem about accepting only non-revoked keys. **Done as
  S41–S45 (§10.4).**
- Proving more of `DolevYaoSound`'s simulation half for the concrete Scheme (functional correctness
  of `open ∘ seal` from the primitive contracts). **Done as S37–S40 (§10.3).**

### 10.1 Ordered delivery (S31–S34)

**Goal.** Bob's client shows Alice's messages in the order Alice wrote them, without gaps. A message
the server drops or delays is detected: the later ones are held, and Bob is told which message is
missing. The theorem: what Bob's client delivered from Alice is a prefix of what Alice sent to Bob,
except for gaps Bob explicitly accepted.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D8 | **Sequence numbers per direction.** The envelope (v2, magic `LCv2`) gains `seq`, 8 bytes big-endian, after `msgId`. Alice's n-th message to Bob has `seq = n`, counting from 0. | A hash chain (each message carries the hash of the previous one) | With authenticity, a signed counter gives the same guarantee: the signature binds `seq`, and authenticity says the message with that `seq` is exactly the one Alice sent. A counter is one number of state per contact. It is a public `number` in the model, and it tells the size of a gap. |
| D9 | **Strict order: check 6 becomes the counter check.** The receiver keeps, per contact, the next expected `seq`. Below it: `replay`. Above it: `early` (the message is held). Equal: accepted, and the counter moves on. **The seen-set is retired.** | Keep the seen-set and add a seventh check; or accept any unseen `seq` and only report gaps | Strictness is what makes the delivered sequence a *prefix*. Counters subsume the seen-set: nothing is delivered twice, and the state is bounded. `msgId` stays, as the message's identifier. |
| D10 | **Held messages and explicit skips.** An early message that passes checks 1–5 is kept in the profile and retried after each delivery from that contact. A gap that never fills (a message dropped by the server, or by its mailbox cap) is reported, and `lean-chat skip NAME` (`/skip` in `chat`) accepts it: the counter jumps to the lowest held `seq`, and the inbox records the skip. | Block forever; or skip automatically after a timeout | Blocking forever would let one lost message silence a contact. An automatic skip would turn drops back into something the user does not see. A skip is an event in the model, so the theorem accounts for it. |
| D11 | **The sender's counter is written before the message leaves**, together with the composed message in an outbox, which is re-posted until the server acknowledges it. | Increment after a successful post | A counter written after posting could repeat a `seq` after a crash, and the second message would be refused as a replay. Writing the counter first, without an outbox, could lose a message after a crash, and Bob would have to skip it. With the outbox, neither happens. |

Retrying a held message runs `Client.accept` again on its stored bytes. In the model this is an
ordinary `recv` step: the attacker could have delivered those bytes at that moment. So holding needs
no new rule, and the client theorems already cover it.

**S31 · Sequence numbers in the protocol and the client**
- Envelope v2: magic `LCv2` and `seq` (u64 BE). Codec proofs updated (decode ∘ encode, canonical
  re-encoding, injectivity).
- `Envelope` gains `seq : Nat`. `Core.compose` takes it. `Core.receive` takes `next : Fpr → Nat`
  instead of the seen-set; check 6 compares `seq` with `next fromFpr` (`replay` below, new
  `early expected` above). `receive_eq_ok`, `receive_compose` and the one-check lemmas restated.
- `Concrete.Counters` (with a JSON form) replaces `SeenSet`.
- `Client.State`: per-contact received counters, per-contact sent counters, the inbox, and held
  messages. `accept` advances the counter and holds early messages (bounded per contact); after a
  delivery, held messages from that sender are retried. Proved: from each sender, the inbox has
  `seq` 0, 1, …, k−1 in order and the counter is k (so nothing is delivered twice).
- Store: `counters.json` (written before the inbox) replaces `seen.json`; `held.jsonl`. `seal`,
  `send` and `chat` take `seq` from the sent counter and save it before the message is output.
  `open`, `inbox` and `chat` report held messages and the missing `seq`.
- The model is kept building with the new shapes: the symbolic envelope carries `number seq`;
  `sent`/`delivered` events carry `seq`; `send` takes `seq` from the trace (the number of earlier
  `sent A B` events) and `recv` its counters (`nextIn`). Every theorem of S26–S30 re-proved;
  `no_replay`/`deliveries_le_one` now come from the counter check, and `replay_attack` runs
  against a receiver without it. `Exec` and `accept_exec` likewise; `localStateIntegrity` restated
  over counters.
- *Demo:* seal three messages, open the third (held: "message 1 is missing"), then the first
  (delivered, and the held messages that follow it); an evil server that reorders a mailbox.

- *As built:*
  - **Envelope v2** (`Protocol.Envelope`): `"LCv2"`, then `seq` (u64 BE) after `msgId`; 104 bytes
    plus the body. Version 1 is refused as malformed. The decode/encode proofs carry over.
  - **The core** (`Protocol.Core`): `receive` is `authenticate` (checks 1–5) followed by `inOrder`
    (check 6), so a client that gets `early` can ask `authenticate` who sent the message and what it
    says, in order to hold it. `Rejection.early expected got`. Proved: `receive_eq_ok` (with
    `e.seq = next e.fromFpr`), `receive_eq_early`, `receive_in_order`, `receive_compose` (the
    recipient accepts what the sender composed if it expects that number).
  - **One change to the plan: there is no received-counter file.** The number expected from each
    sender is *read from the inbox* (`State.next`: how many messages from that sender it holds).
    With a separate `counters.json`, a crash between writing it and writing the inbox leaves them
    disagreeing: either the profile is refused, or a message is counted but never shown. Delivering
    now writes one file, the inbox, which is the commit point. `sent.json` holds only the numbers this
    profile uses for its own messages, and `takeSeq` writes it before a message leaves (D11; the
    outbox is S32). Receiving never writes `sent.json` and sending never writes the inbox, so
    `chat`'s sender and poller cannot overwrite each other.
  - **Held messages** (`Client.State`): an `early` message that passes checks 1–5 is held
    (`held.jsonl`), once per sender and number, at most 1000 per sender. `receiveOne` is `accept`
    then `release`, which retries held messages whose turn has come, with `accept`, so they pass
    the same checks again (in the model this is an ordinary `recv` step). Stale held messages are
    dropped on load. `open`, `inbox` and `chat` report what was held and which number is missing.
  - **The client's invariant** is now "each inbox message carries the number of earlier messages
    from its sender" (`State.Inv`, decidable, checked on load). `inbox_in_order`: from each sender,
    0, 1, …, k−1 in order. `Inv.nodup` gives no replay. `accept_inv`, `release_inv`,
    `receiveOne_inv`, `acceptAll_inv` and `acceptAll_nodup` hold for any sequence of messages.
  - **The model** follows: the symbolic envelope has `number seq`; `sent`/`delivered` events carry
    `seq`; `recv` reads its counters from the trace (`nextIn`: deliveries from each sender). The
    `send` rule leaves `seq` free (S33 constrains it). Every theorem of S26–S30 is re-proved, mostly
    by adding the field. No-replay is now `delivered_seq_lt` (each delivery's number is below the
    count), which gives `deliveries_le_one`, now counted by number rather than id. The weakened
    receivers of `Model.Attacks` reuse `inOrder`, and "without check 6" is `authenticate` alone.
  - **On bytes** (`Security`): `Exec.send` takes any `seq` (S34 constrains it); `Exec.recv` takes
    counters equal to the run's (`nextOf`). `accept_exec` needs only `localStateIntegrity`, now
    "the state's counters are the run's", and no longer `State.Inv`.
  - **Tests:** the envelope fixture and gpg's untagged copy regenerated (the other fixtures
    unchanged); held and released messages offline and in process; crash injection on the inbox and
    held files; `e2e-evil` with a new `reorder` mode (a page served last message first is shown as
    written). A message destroyed by the evil server now holds the later ones, and its genuine copy
    releases them.

**S32 · Skips and the outbox**
- `lean-chat skip NAME` and `/skip`: accept a reported gap. The inbox records it, and held messages
  are retried.
- The outbox (D11): composed messages saved with the counter, re-posted by `send`, `inbox` and
  `chat` until the server acknowledges them.
- The model gains a `skip` event (honest receiver, counter moves forward), and `Exec` a `skip`
  rule. `Client.skip` is proved to be that step.
- *Demo:* an evil server drops message 1 of 3; `inbox` shows "message 1 is missing, 1 held";
  `skip` delivers message 2 with the gap shown. A crash between composing and posting loses nothing.

- *As built:*
  - **The inbox is a list of entries**: a message, or a skip (`Entry.skip sender fpr first upto`).
    The number expected from a sender is one past its last entry. The invariant is now that each
    entry starts at the number expected and covers at least one number. `inbox_in_order` states the
    result: the entries from each sender cover 0, 1, …, k−1, each once, in order (`Entry.covers`), so
    every number is a message delivered or a gap the user accepted. `Inv.nodup` gives no replay.
  - **Skips** (`Client.skip`, `State.skipGap`): the gap from the number expected to the lowest held
    number, then `release`. Only a reported gap can be skipped: with nothing held there is nothing to
    skip, so a skip never jumps past numbers no message has shown to exist. A skipped message
    arriving later is a replay. `lean-chat skip NAME` (offline, so it is with `open` in
    `Client.Commands`), and `/skip` in `chat`, where the poller and `/skip` write the inbox under one
    mutex.
  - **The outbox** lives in `sent.json` with the counters, so taking a number and keeping the message
    it went into are one atomic write (`queueLocked`). The message is posted, then removed
    (`unqueueLocked`). `Remote.tryPost` tells a refusal (an HTTP status) from a failure to reach the
    server (thrown). A refusal in 4xx drops the message with a report, since retrying cannot help and
    it would block the outbox. A failure or a 5xx keeps it. `send`, `inbox` and `chat` (at start and
    before each line) post the outbox first. A message posted whose removal is lost to a crash is
    posted again and refused by the recipient as a replay. `seal` takes its number without the outbox:
    its message leaves as a file.
  - **The model**: event `skipped b a j` and rule `skip` (honest `B`, `nextIn evs B A < j`).
    `nextIn` is now a step function (a delivery adds one, a skip sets `j`), so `delivered_seq_lt`
    gained a case, and every induction over runs a branch. **On bytes**: `CEvent.skipped`, `Exec.skip`,
    `nextOf` likewise; `skipped` events are observed, so `DolevYaoSound` now also matches them.
    `skip_exec`: from `localStateIntegrity`, `skipGap` is an `Exec.skip` step and the integrity
    holds after it. `accept_exec` carries over.
  - **Tests**: skips in the pure state (one and two numbers, a late message after a skip is a
    replay, malformed skips refused), `skip` offline and in `chat`, the outbox and skip end to end
    against the evil server (`dropFirst`; the server unreachable for `send`, then `inbox` posting the
    kept message once), the model's `skip` in `model-symbolic`.

**S33 · The ordering theorem (symbolic)**
- `Model.Ordering`. `sentSeq evs A B`: what `A` sent to `B`, oldest first. `deliveredSeq evs B A`:
  what `B` delivered as from `A`, oldest first.
  - `delivered_in_order`: the delivered `seq`s from a sender increase, and each is the counter at
    the time (for any sender, honest or not).
  - `delivered_prefix`: for honest `A` and no skips, `deliveredSeq evs B A` is a prefix of
    `sentSeq evs A B`.
  - `delivered_except_skips`: in general, every `seq` below `B`'s counter for `A` is either
    delivered (exactly as sent) or covered by a skip.
- Attacks: without the counter check (a receiver with a seen-set only), a reordering trace and a
  drop that goes unnoticed.
- *Demo:* the new symbolic attack checks in `lake test`.

- *As built:*
  - **The `send` rule** requires `q = (sentSeq evs A B).length`: honest `A` numbers its messages to
    `B` in the order it sends them. `Exec.send` got the matching premise
    (`seq = sentCount evs A B`) in this stage rather than in S34. A concrete run with an honest sender
    numbering freely would have no symbolic counterpart, which would make `DolevYaoSound` false.
  - **`delivered_prefix`** combines three facts. Without skips, deliveries are numbered 0, 1, 2, …
    (`delivered_numbered`, through `nextIn_eq_length`), and so are sends (`sent_numbered`). Each
    delivery from an honest sender is one of its sends (`authenticity`). A pure lemma
    (`prefix_of_numbered`) turns those into the prefix. **`delivered_except_skips`** is
    `delivered_or_skipped` (an induction over the run, which holds for any sender) plus
    authenticity. It names the skip by where it sits in the trace and what it covered.
  - **Attacks**: against `receiveNoCheck6`, so checks 1–5 and 7 but no counter, rather than a
    seen-set receiver. A `Receiver` gets counters, not the trace. Freshness of the second message's
    id, key and text is shown with `occurs`, a decidable subterm test that bounds `parts`
    (`parts_occurs`). The real `Core.receive` finds the second message `early`.

**S34 · Ordering on bytes, and release**
- `Exec.send` requires `seq` = the number of earlier `sent A B` events. `send_exec`: the client's
  send is that step, under a sender-side `localStateIntegrity`.
- `Security.delivered_prefix` and `delivered_except_skips` on bytes under `Assumptions`;
  `delivered_in_order` with no assumption. `DolevYaoSound` restated with `seq` and skips.
- Docs: `SECURITY_PROOF.md`, `PROTOCOL_MODEL.md` (new diagrams: held message, skip, reordering
  attack), `ASSUMPTIONS.md`, `USER-GUIDE.md`.
- *Demo:* `lake exe trust-report` lists the new theorems with their assumptions.
- *As built:*
  - **The ordering theorems on bytes are proved on `Exec` directly**, by the same arguments as in
    the model: `CEvent.sentBy`/`deliveredFrom`, `sentSeq`/`deliveredSeq` (oldest first, `Item` =
    id × number × time × body), `sentCount` as `sentSeq`'s length. Transporting the symbolic ones
    through `DolevYaoSound` would need the `Concretization` to be injective on agents, which it
    need not be. Only "a delivery from an honest sender is one of its sends" uses the assumptions,
    through `Security.authenticity`. `Model.prefix_of_numbered` was generalized to any element
    type to serve both.
  - **`State.prepareSend`** is the client's send step as a pure function: compose with the next
    number, count it, and add the message to the outbox. `queueLocked` (used by `send` and `chat`)
    calls it with fresh randomness. `send_exec` proves it is `Exec.send`, from
    `sendStateIntegrity` (the sent counters are the run's), which is a new assumption, the sender's
    counterpart of `localStateIntegrity`. `seal` still takes its number with `takeSeq`, with no
    outbox, since its message leaves as a file.
  - `DolevYaoSound` needed no restatement: its `obs` already compares `sent`, `delivered` and
    `skipped` events, which carry the numbers and the clock.

### 10.2 The bounded cutoff (S35–S36)

S31 replaced the seen-set with one number per contact, so the replay state is bounded already. Two
things in this goal still matter: the inbox, which grows forever and which every delivery rewrites,
and a freshness bound on what a server can deliver late.

| # | Decision | Alternative | Why |
|---|---|---|---|
| D12 | **Archiving drops a prefix of the inbox** and keeps, per sender, the number its archived entries reached (`archived`, stored as the first line of `inbox.jsonl`). The number expected from a sender is unchanged. Archived messages are appended to `archive.jsonl` first, which is never read for replay. | Keep the last N entries per sender; or summarize each sender in an entry of its own | A prefix of the whole inbox is the simplest cut that keeps every sender's entries contiguous. The counters, `localStateIntegrity` and every theorem are unaffected, so no new model rule is needed. |
| D13 | **Freshness: check 7.** A message whose signed time is more than `maxAge` (default 30 days) before the receiver's clock, or more than `maxSkew` (5 minutes) after it, is refused (`stale`, `fromTheFuture`). Held messages that grow stale are dropped. | Leave it to the counters | The counters keep messages in order, but a server can still withhold one and deliver it months later. With a cutoff, a withheld message expires: the user sees the gap instead. |

**S35 · Bounding the inbox**
- `Client.State.archived : Counters`; `nextAfter` starts from it. `State.archive n` drops the first
  `n` entries and moves their numbers into `archived`. Proved: `archive_next` (the counters are
  unchanged), `archive_inv`, `inbox_in_order` restated as "the entries cover `archived f` to
  `next f`"; `Security.archive_integrity` (`localStateIntegrity` is kept).
- `lean-chat archive [--keep N | --days D]` (default: keep the newest 100 entries), and automatic
  archiving when the inbox passes 2000 entries (down to 1000). Archived messages are appended to
  `archive.jsonl` before `inbox.jsonl` is rewritten.
- *Demo:* 3000 messages through `acceptAll`; the inbox stays under 2000 entries, a replay of the
  first message is still refused, and `archive.jsonl` holds the rest.

- *As built:* as planned. The base lives in the first line of `inbox.jsonl`, so archiving writes
  one file for the state (after appending to `archive.jsonl`, which is never read back; a crash in
  between only duplicates entries there). `nextAfter` takes the base, and `orderedFrom_congr` and
  `orderedFrom_append_list` show that cutting a prefix off an ordered inbox leaves an ordered inbox
  whose base is what the prefix reached. `Profile.saveReceived` archives automatically and returns
  the state it wrote, so `inbox`'s loop goes on from it. `--days` archives the longest prefix of
  entries signed before the cutoff. Tests: the pure archive, `archive --keep`/`--days` in a profile
  (replays still refused, the next number accepted), and 2001 entries archived to 1000 on save with
  the counters unchanged after a reload.

**S36 · Freshness cutoff**
- `Core.receive` takes the receiver's time. Check 7 refuses a signed time outside
  `[now − maxAge, now + maxSkew]`. Held messages are re-checked when released, so stale ones are
  dropped and reported.
- The model gets time: `recv` takes the time it happens, and `Clock` events are monotonic per agent.
  The assumption `Environment.clockMonotonic` covers honest clocks. Theorem: every delivered
  message was signed no more than `maxAge` before the receiver's clock at delivery.
- *Demo:* an evil server that withholds a message past the cutoff: refused as stale, the gap shown,
  `skip` shows what follows it.
- *As built:*
  - **The window is a parameter of `Core.receive`** (`clock : Time → Timeliness`), which the client
    fills with `window now` from its clock and the model with `window now` for any `now`. Order:
    checks 1–5, then 7 (`onTime`), then 6. A stale message is not authentic evidence of a gap, so it
    is refused rather than held, and a held message is checked again when its turn comes: if it has
    gone stale it is dropped, the gap stays, and `skip` passes it.
  - **No clock assumption in the theorems.** The plan had `Environment.clockMonotonic`, but every
    statement is about the clock readings the run records (`delivered … at`), and none needs them
    to be monotonic. `delivered_fresh`: a delivery's reading is within the window of the signed time,
    for any sender, with no assumption (it is check 7). `delivered_within`: for an honest sender, also
    `sent` with that exact signed time (`authenticity`). What this means in real time depends on the
    two clocks being roughly right, which `docs/ASSUMPTIONS.md` says in words. An assumption no
    proof uses would only clutter `trust-report`.
  - **Changes that ripple:** `Event.delivered` and `CEvent.delivered` gained the clock reading, and
    `Receiver` and `Exec.recv` a clock argument; `Client.accept`, `release`, `receiveOne`, `skip` and
    `acceptAll` take `now`, and `Delivered` records `receivedAt`. Every theorem was re-proved. The
    weakened receivers of `Model.Attacks` keep check 7. Their `rfl` proofs needed the `match` form
    instead of `Except.bind` to stay within Lean's recursion limit.
  - **Tests** composing at the fixture date (2026-01-01) and receiving through the store, at the
    real clock, now compose at the real clock: check 7 refuses the old date, as it should.

### 10.3 The simulation half of `DolevYaoSound` (S37–S40)

**Goal.** `DolevYaoSound` assumes, in one statement, that every run of the concrete code has a
symbolic counterpart. It combines two kinds of claim:
- **Honest steps simulate.** What the code composes is the symbolic message, and what it accepts,
  the symbolic receiver accepts. This is functional correctness: parsers invert encoders, decryption
  undoes encryption, verification accepts what was signed. It can be proved.
- **The attacker's messages are symbolic ones.** Whatever bytes a client accepts can be built from
  what the attacker has learned. This is cryptography (unforgeability, IND-CCA, fresh randomness), and
  it cannot be proved in Lean.

These stages prove the first kind and keep only the second as an assumption,
`DolevYao.ReadDerivable`, which is about one message at a time. `DolevYaoSound` becomes a theorem.
A bug in a codec, in decryption or in how `Core.receive` handles bytes then breaks a proof, instead
of hiding inside an assumption.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D14 | **The simulator reads bytes as terms, by parsing them with the recipient's key** (`readWire`). It decrypts, reads the signed message and the envelope, and builds `sealed B k (sign A ⦃tag, encodeEnv e⦄)`. | A relation "these bytes realise this term", defined from the term down to the primitives | Reading is a function of what the code itself computes. So "an accepted message reads as a term the symbolic receiver accepts" is functional correctness. With a relation, that direction would need facts about wrong keys (that AES key unwrapping under a wrong key fails, say), and those are cryptographic. Computational-soundness proofs use the same parsing simulator. |
| D15 | **Indices by position.** The step at position *i* of a run owns nonce, text and session key *i*. A message reads with the indices of the honest send that composed its envelope, and with that send's session key index if its session key is that send's. Otherwise it reads with its own step's indices, which the abstraction `gen`s. γ maps each index back to its bytes and need not be injective. | Indices computed from the bytes (byte strings coded as numbers) | Texts are unguessable in the model, but bytes are not: the attacker can send "hello" too. Its "hello" must be a fresh text of its own, not the honest one. Positions also make freshness (`∉ used`) a counting argument. |
| D16 | **The remaining assumption is about one message** (`ReadDerivable`). In every run the code can reach, whatever bytes an honest client would accept read as a term the attacker can build from the abstraction of the run so far (`synth (analz (spies …))`). | Keep `DolevYaoSound`; or assume unforgeability on bytes (an accepted message from an honest sender was sent) | This is the statement computational soundness justifies, and it says nothing about traces. Unforgeability on bytes would assume `authenticity` itself, and confidentiality has no statement on bytes to assume. Like `DolevYaoSound`, it is a plain implication where the cryptography gives "except with negligible probability". |
| D17 | **Signatures made outside lean-chat stay in the abstraction**, as `oracle` signatures on a public datum (`sign A ⦃tag (other 0), number 0⦄`). | Leave them out, since no theorem observes them | Left out, the abstraction's attacker would know less than the real one, and the assumption would be stronger than it needs to be. |

**S37 · Reading a message as a term** (one message, both directions)
- Fingerprints as agents: `agentOf` (bijective base-256 numeration) and `fprOf`, with
  `fprOf (agentOf f) = f`.
- `decryptWithKey`, decryption that also returns the session key, and `Concrete.unsealParts`.
  `decryptPackets` and `unsealBytes` are their second components.
- `Security.Reading`: a `Reading` gives the indices of an envelope's id and body and of a session key.
  `readWire ρ me w` is the term `w` reads as.
- Proved, with no assumption beyond the primitive contracts:
  - `compose_read`: for keys as lean-chat makes them, reading what `Concrete.compose` produced gives
    exactly what `Core.compose Symbolic` produces, on the read agents and indices.
  - `receive_read`: if `Concrete.receive` accepts `w` with `e`, then `w` reads as a term that
    `Core.receive Symbolic` accepts, with the read envelope of `e`, for symbolic contacts and
    counters that agree with the concrete ones.
- Tests: a composed message reads as its term; tampered, re-addressed and outside-chat messages.
- *As built:* as planned, with these details.
  - **The tag is read, not assumed.** `readTag` gives `chat` exactly when the hashed area carries
    the lean-chat tag. So a message signed outside chat reads as a non-chat signature, and the
    symbolic receiver refuses it at check 3, as the client does. The signer is the sender the
    envelope names: checks 2 and 4 make it the signer whenever the message is accepted, and the
    simulation reads only accepted messages.
  - **Decryption keeps its definition.** `decryptWithKey` and `Concrete.unsealParts` are new
    functions, and `decryptPackets_eq` and `unsealBytes_eq` show the old ones are their second
    components. `decryptPackets_encryptParts` is now a corollary of `decryptWithKey_encryptParts`,
    and the unsealing part of `Concrete.correct` a corollary of `unsealParts_sealSigned`, so the
    proofs are not duplicated.
  - **`receive_read` takes the symbolic contacts and counters as parameters**, with hypotheses that
    they agree with the concrete ones on the agents of fingerprints. S39 passes the run's counters
    (`nextIn`), which agree there but say nothing about `spy`.
  - The `simulation-read` suite (13 checks) runs both theorems on real messages, and checks that the
    messages the client refuses are refused by the same check when read (5, 3, 6), or do not read
    at all (a message to someone else, a tampered one).

**S38 · The abstraction of a run**
- `abstract w evs : List Model.Event`, by step:

  | Concrete step | Symbolic events |
  |---|---|
  | `send` | `says A B X` and `sent`, with `X` the symbolic compose at the step's indices |
  | `recv` | `gen` of the step's nonce, text and session key, then `delivered` with the read envelope |
  | `skip` | `skipped` |
  | `outside` | an `oracle` signature (D17) |
  | `net` | nothing: what the attacker sends is accounted for where a client accepts it |

  It uses the table of honest sends (envelope ↦ position, session key ↦ position), with each session
  key read from the send's wire bytes with the recipient's key. `Concretization` of a run.
- Proved:
  - `obs` of the abstraction is `obs` of the run;
  - every index in `used (abstract …)` is below the run's length, which gives freshness;
  - `nextIn` and `sentSeq` of the abstraction are `nextOf` and `sentSeq` of the run, through
    `agentOf`.
- *As built:* as planned, with these details.
  - **The abstraction needs no keys.** A position is the number of events before it, so a send's
    nonce, text and session key are all its `sent` event's position, and the `says` term
    (`sentTerm`) is built without reading the wire. `abstract evs` is a function of the events
    alone; the `World` enters only through `readingAt w evs`, the reading of the next step, whose
    session-key table (`sessPos`) reads each send's bytes (the `wire` event just after its `sent`)
    with the recipient's key. (S40 replaced `sessPos` by `sendKeyAt`, see there.)
  - **A delivery always `gen`s** the nonce, text and session key of its step (`gens`), even when the
    message reads with an honest send's indices. The values are fresh, so this is always a legal
    `Run.gen`, and S39 does not need to know which case it is in.
  - **The envelope is looked up with the receiver**, as `delivered` records it, not with the
    envelope's `toFpr`. `abstract_delivered` takes `e.toFpr = b`, which check 5 gives in S39.
  - **Freshness is a bound.** `msgBelow L x` says every nonce, text and session-key index in `x` is
    below `L`; it is closed under `parts`, so `used_abstract_below` is an induction on the run, and
    `nonce_fresh`, `text_fresh` and `sess_fresh` follow by irreflexivity.
  - **Counters by length.** `sentCount_abstract` equates the lengths of the sent sequences, which is
    what `Run.send` checks; the observations themselves are `obs_abstract`.
  - **`obs_abstract` is proved for any concretization** that maps agents back and each position's
    indices to its id and body (`obs_abstract_of`), and `concretize evs` is one.
  - The `simulation-abstract` suite (15 checks) runs a real nine-event run: a send, its delivery,
    the attacker's message from a leaked key with the same id and body (delivered with fresh
    indices, concretized to the same bytes), a skip, an outside signature, a second send.

**S39 · The narrower assumption; `DolevYaoSound` proved**
- `DolevYao.ReadDerivable` in `Trust.Assumptions`. `Environment.wellFormedKeys`: honest users' keys
  are as `compose_read` needs them (`SenderOk`, `RecipientOk`). `keygen` makes them so; what this asks
  of imported gpg keys (one encryption subkey) is checked when the stage starts.
- `dolevYaoSound`: the contracts, `wellFormedKeys` and `ReadDerivable` give `DolevYaoSound`, which
  becomes a statement proved in `Security` rather than an assumption. The proof is by induction on
  `Exec`: S37 for each step, S38 for the bookkeeping.
- `Assumptions` takes `ReadDerivable`, the contracts and `wellFormedKeys` in place of
  `DolevYaoSound`. Every concrete theorem keeps its statement. `trust-report` and `ASSUMPTIONS.md`
  follow.
- *As built:* simpler than planned.
  - **No contracts and no key assumption.** The send step needs no reading of bytes: its `says`
    term is the symbolic compose by construction (`abstract_send`, `compose_sentTerm`). The receive
    step needs `receive_read`, which holds whatever the bytes. So `dolevYaoSound` takes only
    `ReadDerivable`, and `Assumptions` takes `ReadDerivable` in place of `DolevYaoSound` and nothing
    more. The contracts and `wellFormedKeys` are what make `ReadDerivable` plausible for honest
    messages (their bytes read as the term their send said, `compose_read`), so they belong to
    S40's proved cases, not to the bridge.
  - **`DolevYaoSound` moved** from `Trust.Assumptions` to `Security.Simulation`, unchanged:
    `trust-report` counts every `Prop` definition under `LeanChat.Trust` as an assumption, so it had
    to leave the trust modules to stop being one. `Trust.Assumptions.dolevYao` is now a theorem, so
    the concrete theorems' proofs did not change. The `trust-boundary` suite checks that
    `ReadDerivable` is listed and `DolevYaoSound` is not.
  - **`ReadDerivable` has the hypotheses `DolevYaoSound` had** (`keyBinding`, `localSecrecy`,
    `signatureDomain`, a run of `Exec`), and then one accepted message: honest `B`, its key, counters
    that are the run's, `Concrete.receive` accepting `x`, and the term `x` reads as. Its conclusion is
    about the abstraction with the step's `gens` in front, the knowledge `Run.recv` checks.
  - **The induction.** `recv` uses `receive_toFpr` (check 5 gives the envelope's recipient, which
    `abstract_delivered` needs), `receive_read` with symbolic contacts that pin `a` when
    `fprOf a` is pinned, and `trace_gens` for the three fresh values. `outside` is `Run.oracle` on
    `number 0`; `skip` and `send` use the counters of S38.

**S40 · What the assumption still says**
- Proved instances of `ReadDerivable`, which need no cryptography:
  - a replay of an honest message's bytes reads as the term that send put in `spies`;
  - a message whose signer's key is leaked, with an envelope no honest user composed, reads as a term
    the attacker builds: it holds the signing key and `gen`s the rest.

  What remains is exactly: for an honest sender, an envelope it did not compose (unforgeability), or
  its envelope under a session key the attacker should not know (IND-CCA of the hybrid encryption).
- *As built:* as planned, with these details.
  - **A session key is a send's only with its envelope.** As built in S38, `readingAt` gave a
    session key the position of the newest send that chose the same bytes. Had two sends ever drawn
    the same session key, a replay of the older one would have read with the newer one's index, and
    the replay case would have needed session keys never to repeat. `Reading.sess` now also takes the
    envelope, and `readingAt` gives a session key its send's index only if the envelope is that
    send's and reading that send's bytes (`sendKeyAt`: the `wire` event after its `sent`) gives the
    same key. A re-encryption of an honest envelope under a new key reads with the send's nonce and
    text but a fresh session key. This is D15 as written.
  - **`ReadDerivable` is per deployment** (`ReadDerivable w`), so that the decomposition can take
    `wellFormedKeys w`. `dolevYaoSound` takes it for every deployment; the concrete theorems get
    their counterpart from `Assumptions.counterpart`, under `ReadDerivable w` for their own `w`.
  - **The leaked case needs no extra hypothesis.** Only honest users send (`Exec.sent_honest`), and
    honest users are not leaked, so a leaked sender's envelope always reads with the step's fresh
    indices. The attacker builds the term from `pubEK`, the leaked `priSK`, and its `gens`.
  - **The replay case** uses `Exec.send_at` (the event after a `sent` is its bytes, composed by an
    honest user with a key it holds, to a key it pinned), `keyBinding` (that key is the
    recipient's), `Exec.count_sent_le_one` (each `sent` event occurs once, from the numbering, so
    `posOf` finds that send) and `compose_unsealParts`.
  - **`ReadDerivableRest` is a definition in `Security.ReadCases`, not an assumption**: no theorem
    takes it except `readDerivable_of_rest`. `Assumptions` still takes `ReadDerivable`, which needs
    neither the contracts nor `wellFormedKeys`; taking `ReadDerivableRest` instead would add both to
    every concrete theorem. `Environment.wellFormedKeys` is in the register, used only here.
  - The `simulation-abstract` suite gained five checks (19): `sendKeyAt`, a re-encryption of
    Alice's envelope reading with a fresh session key, each `sent` event occurring once, and the
    bytes after each send.
- Docs: `SECURITY_PROOF.md`, `ASSUMPTIONS.md` (what each part of the assumption rests on), and
  `PROTOCOL_MODEL.md` (the simulation, as a diagram).

**Risks.**
- S39's induction is the largest proof of the four. S38 front-loads the bookkeeping lemmas so that
  each step of the induction is one lemma.
- `RecipientOk` asks for exactly one decryption subkey. A gpg key with several would need
  `compose_read` for the subkey the sender chose (`encryptionKey`), which is a generalisation of
  the same proof.

### 10.4 Key rotation and revocation (S41–S45)

**Goal.** A user can retire a key and name its successor (**rotation**), or disown it
(**revocation**), and their contacts follow. Rotation needs no new out-of-band fingerprint check: the
old key vouches for the new one. Two theorems:
- nothing is delivered from a key after its client recorded the key's revocation or rotation (no
  assumption, like `no_replay`);
- a pin obtained by rotation from a key that was not leaked belongs to the same person as the key
  it replaces, so `keyBinding`, assumed for the pins made out of band, carries over to rotated pins
  (Dolev–Yao, like `authenticity`).

**Decisions.** (D20 and D22 were the user's choices.)

| # | Decision | Alternative | Why |
|---|---|---|---|
| D18 | **Revocation is OpenPGP's key revocation signature** (type `0x20`, made by the key over its own primary key, with a reason). `keygen` writes one ahead, as gpg does, so a lost key can still be revoked. | A lean-chat format | gpg's revocation certificates then work in lean-chat and ours in gpg. A revocation needs no protection from forgery to be safe: anyone able to revoke a key can only stop it being used. |
| D19 | **Rotation is a lean-chat notice signed by the old key**: a signed message whose literal data is `"LCr1" ‖ old fingerprint ‖ new fingerprint`, with its own notation `rotation@lean-chat=v1` in the hashed area. The new key travels with it. | An OpenPGP certification of the new key by the old one | Certifications are made in ordinary gpg use (key signing), so one cannot mean "this is my successor". A tag of its own keeps rotations apart from chat messages and from what keys sign elsewhere, as the chat tag does (§2.2). |
| D20 | **Everything from a revoked or rotated-away key is refused** once the client has recorded it, whatever time the message is signed with. The contact stays, marked, so the refusal says why and the key cannot be pinned again. | Accept messages signed before the revocation | Signed times are the signer's claim: with a compromised key the attacker backdates. |
| D21 | **Pins become part of the run.** `Exec` gets steps that change them (a rotation adopted, a revocation recorded); `keyBinding` is about the pins made out of band; keys get owners (`World.owner`), so that "the same person" can be stated. Agents stay keys. | Static `World.contacts` | Rotation changes what a client has pinned; a theorem about rotated pins must see that. |
| D22 | **The server stores and serves revocations and rotation notices** next to registered keys, checking them as hygiene; clients look at contact fetch, inbox and send, and import them from files. | Files only | Contacts learn without being told. The server can withhold them; the theorems are about what holds once a client has recorded one. |
| D23 | **A revocation for compromise also drops the pins rotated from that key**, with a warning: the rotation may have been the attacker's. Revocations saying the key was superseded or retired keep them. | Keep rotated pins always | With the old key leaked, a rotation proves nothing; the theorem's hypothesis (the old key not leaked) is what the user asserts by not revoking for compromise. |

**S41 · Revocation certificates and rotation notices** (formats, no client change)
- `OpenPGP.Revocation`: the reason subpacket (type 29), `makeRevocation`, `verifyRevocation`,
  reading and armoring a certificate (a single signature packet, as gpg writes it), the revocations
  of a key block. `checkKey` names a revocation as such. Proved: a revocation made by a key verifies
  under it (contracts), and a certificate reads back as written.
- `Protocol.Rotation`: the notice (`encode`, `decode`, with `decode_encode` and injectivity),
  `signRotation`, `verifyRotation` (signed by the old key, rotation tag present, fingerprints as
  stated). Proved: a notice made by a key verifies (contracts); a rotation notice never passes check
  3 (it has no chat tag), and a chat message never passes `verifyRotation` (it has no rotation tag).
- Tests: made and verified, tampered, wrong key, wrong tag; a revocation certificate made by gpg for
  Dana (fixture, `scripts/gen-revocation-fixtures.sh`) verifies.
- *As built:* as planned, with these details.
  - **gpg's fixtures.** gpg's `--gen-revoke` needs a terminal on Windows, so
    `scripts/gen-revocation-fixtures.sh` revokes Dana's key in a throwaway keyring
    (`--edit-key revkey save`) and exports it, and cuts the revocation packet out of the export. It
    also keeps the certificate gpg writes when it makes a key (Greg), with its explanatory text and
    the `:` before `BEGIN`, which `readRevocation` strips.
  - **Reasons.** `Signature.revokedForCompromise` is true for "compromised" and for no reason given
    (gpg's certificates written ahead give none): only "superseded" and "retired" say the key was
    given up rather than lost. That is what D23 will use.
  - **`checkKey`** now names a revocation first ("the key was revoked on DATE (reason)"); any other
    direct-key signature is still refused as unsupported.
  - **The rotation tag is a known critical notation**, like the chat tag, so `checkSubpackets`
    accepts it; check 3 still requires the chat tag, and `checkRotationTag` requires the rotation tag
    and refuses a signature that carries both. Subpacket 29 is a known type.
  - **Notices name lean-chat fingerprints**, so their encoding has fixed lengths; that they are 32
    bytes comes from the hash-size contract (`fingerprint_length`).
  - Suites `revocation` (23 checks) and `rotation` (10).

**S42 · Rotation and revocation in the client and server**
- Contacts: a status (pinned, revoked, rotated away) and where the pin came from (out of band, or
  rotated from a key). `pinned` gives `Concrete.receive` only the live ones.
- Commands: `lean-chat revoke` (publishes the certificate `keygen` wrote, or makes one), `rotate`
  (new key, notice, publish; the profile keeps the old key to read messages in flight),
  `contact import FILE`; `contact fetch`, `inbox` and `send` pick up what the server has.
- Server: `POST /keys/{fpr}/revocation`, `POST /keys/{fpr}/rotation`, served with the key; log
  events, replayed.
- Interop rows: gpg imports our revocation and shows the key revoked; we import gpg's.
- *As built:* as planned, with these details.
  - **`Client.Contacts`** holds the contact model and every change to it, as pure functions:
    `applyRevocation`, `applyRotation`, `applyKeyBlock`, `applyUpdate`. A contact keeps its former
    keys (each with the notice that ended it, and where it came from), how its key was pinned
    (`rotatedFrom`), a suspension (D23) and the server name it was fetched under. `pinned` gives
    `Concrete.receive` only live keys, so the protocol did not change: a message from a revoked or
    rotated-away key fails check 2 ("not one of your contacts"), and `explainRejection` adds why,
    from the sender its envelope claims.
  - **D23 follows the rotation chain**: the keys pinned by rotation since the last key pinned out
    of band (`rotationChain`). "Compromised" and no reason count as compromise.
  - **The profile's own key carries its revocation** (in `secret.asc`), so `checkOwnKey`,
    `export-key` and `whoami` see it with no new file. `keygen` writes `revocation.asc` ahead.
    `rotate` and `revoke` replace `secret.asc` atomically (`replaceSecretFile`); `keygen` still
    never overwrites it.
  - **`rotate` restarts the sent counters** (the new key is a new sender, so each contact expects
    number 0 from it) and refuses while the outbox holds messages composed with the old key. The old
    secret key is kept under `former/`, and `inbox` also reads its mailbox.
  - **Updates from the server**: `send` checks its contact first, `inbox` every contact fetched from
    the server, `contact fetch` an existing contact (it used to refuse). Notices are replayed oldest
    first; those about keys a contact already left are stale, those about keys nobody pinned
    unknown, and both are skipped.
    If the server cannot be reached, `send` warns and goes on, so the message waits in the outbox as
    before (D11): a server can always withhold updates, so this gives nothing away.
  - **Server**: `rotate` and `revoke` endpoints; the name moves to the new key and the old key's
    mailbox stays open. The state records its key events in order (`keyEvents`), which is what
    compaction now writes, so the log keeps every key a name held.
  - **The notice file** format and `readNoticeFile` live in `Protocol.Rotation`, shared by client and
    server; contacts JSON is version 2 (version 1 still read).
  - Suites `contacts-update` (18 checks), `server-rotation` (5), `rotation-cli` (16),
    `rotation-online` (6); `online-chat` changed for `contact fetch` of an existing contact. The
    interop matrix gained a revoke row in both directions.

**S43 · Rotation in the model**
- `Tag.rotate`; events `rotated A A'` (honest `A` names `A'`) and `adopted B A A'` (honest `B`
  accepted it); rules `rotate` and `adopt` (any derivable term signed by `A` with the rotation tag,
  verified with `B`'s pin for `A`). The `oracle` rule keeps excluding lean-chat tags.
- `rotation_authentic`: if `B` adopted `A → A'` and `A ∉ bad`, then `rotated A A'` is in the trace.
  Non-vacuity.
- *As built:* with these details.
  - **No `rotated` event.** A notice is a `says A spy (rotSig A A')` event, `rotSig A A' =
    sign A ⦃tag rotate, ⦃agent A, agent A'⦄⦄`, so `rotation_authentic` concludes that this event is
    in the trace. A separate event would have said the same thing twice.
  - **`adopt` has no contacts parameter.** It needs only that `B` is honest and that the notice is
    derivable: who `B` had pinned does not matter to the theorem, which is about who made the
    notice.
  - **Every proof over runs gained two cases**, 21 in all: `rotate` follows the `oracle` case with
    the notice's payload (public atoms, `rotPayload_synth`) as the synthesizable part, and `adopt`
    changes no knowledge. No statement changed.
  - Also proved: `rotSig_parts_spies` (where rotation signatures come from), `rotation_possible`
    (non-vacuity) and `adopted_of_bad` (sharpness: with `A`'s key, any rotation is adopted).
    `rotation_authentic` is restated in `Security.Symbolic`, so trust-report lists it.
  - The `model-rotation` suite (6 checks) runs the terms: a notice is neither a chat nor an
    `oracle` signature, and the symbolic receiver refuses it.

**S44 · Pins in the run**
- `Exec` with pins read from the run (`pinsOf evs b`: the out-of-band pins, changed by adoption and
  revocation steps); the steps `rotate`, `adopt`, `revoke`, `recordRevocation`. Every theorem of
  Stages 30–40 re-proved; the abstraction, `ReadDerivable` and `dolevYaoSound` extended to the new
  steps.
- `no_delivery_after_revocation`, `no_delivery_after_rotation`: no assumption.
- *As built:* with these details.
  - **Three steps**: `rotate` (honest `A`'s key signs a notice naming `A'`; its bytes go on the
    wire), `adopt` (honest `B` moves its pin of `A` to `A'`, the notice verifying under the pin), and
    `unpin`, which stands for every way a client stops using a pin: a revocation recorded, a
    suspension (D23), a contact removed. A client dropping a pin can only refuse more, so `unpin`
    needs no condition, and no separate step is needed for recording a revocation.
  - **Successors are keys of the deployment**: `rotate` and `adopt` take `w.secretKey A' = some skA'`
    (the attacker's keys belong to leaked users). So events hold fingerprints only, `CEvent` keeps
    decidable equality, and `Exec.pins_genuine` (every pin is the key of its fingerprint) follows from
    `keyBinding` by induction, with no cryptography. The replay case of Stage 40 now uses it.
  - **One theorem for both**: `no_delivery_after_unpin` covers an `unpinned B A` and an
    `adopted B A A'` with `A' ≠ A`: after it, nothing is delivered from `A` until an adoption pins
    `A` again. It rests on `Exec.delivered_pinned` (a delivery needs a pin, check 2) and on how
    `pinsOf` evolves.
  - **The bridge**: `rotated` abstracts to the symbolic notice, `adopted` to the symbolic `adopted`,
    `unpinned` to nothing. The `adopt` case needs the attacker to be able to build the notice's term:
    a new assumption, `DolevYao.RotationDerivable`, beside `ReadDerivable` (and in `Assumptions`).
    Its cases with no cryptography are proved (a leaked key, an honest notice); what remains,
    `RotationDerivableRest`, is unforgeability.
  - **Rotations and adoptions are observed** (`CEvent.obs`, `Concretization.obs`: a symbolic
    `says a spy (rotSig a a')` is a `rotated`), so S45 can carry `rotation_authentic` to bytes.
  - The `simulation-pins` suite (8 checks) runs it on a real run.

**S45 · Persons**
- `World.owner`; honest users rotate only to keys they own; `keyBinding` about the out-of-band pins.
  `signatureDomain` also for the rotation tag.
- `pins_genuine`: under `Assumptions`, every pin a client holds belongs to the person it was first
  pinned for, as long as no key it was rotated from was leaked. Authenticity per person: a message
  delivered as from a contact was sent by one of that person's keys.
- Docs: SECURITY_PROOF, ASSUMPTIONS, PROTOCOL_MODEL, the user guide.
- *As built:* with these details.
  - **Owners are numbers** (`World.owner : Fpr → Nat`): only equality of owners matters.
  - **`pins_owned` is stated at every point of the run** (every suffix `l` of `evs`), because the
    delivery a theorem is about happened at some earlier point. Its hypothesis is that no key the
    client adopted a rotation from was leaked; it rests on the concrete `rotation_authentic`
    (Stage 43's theorem carried to bytes through the observations of Stage 44) and on
    `Exec.rotated_owner`.
  - **"Belongs to someone pinned out of band"**: the conclusion is that each pin's owner is the
    owner of some out-of-band pin of the same client, not of a particular contact name: `Exec` does
    not model names. With one out-of-band pin per person, that is the person.
  - **`authenticity_person`** combines `authenticity`, `Exec.delivered_pinned` and `pins_owned`.
  - **`signatureDomain`** now also excludes the rotation tag from signatures made outside
    lean-chat; no proof used its content, which justifies `ReadDerivable` and `RotationDerivable`.

**Risks.**
- S44 changes `Exec`, as S32 did: every concrete proof is touched. The bridge of Stages 37–40 gets
  three new steps.
- A user who rotates while the old key is already compromised gets no guarantee; D23 is the
  mitigation, and the docs say so.

### 10.5 Red-team findings (S46–S52)

**Source.** `red-team-report/` (audit of `206ec22`, Stage 45): seven findings, F1–F7. All were
checked against the code before this plan was written. Each is real as described, with the root
causes below.

| # | Root cause in the code | Why the proofs missed it |
|---|---|---|
| F1 | `displayLines` is applied only to message text. Server errors (`Remote.refusal`), user IDs (`contactFetch`, `printIdentity`, `contact list`), revocation texts (`revocationLine`) and echoed parse errors reach `IO.println`/`eprintln` raw. About 80 print sites outside `Dev` and `Dump`. | The theorems are about what `receive` accepts, not about what the terminal shows. |
| F2 | `State.next f` and `Held` are keyed by the sender only. `inbox` runs `receiveHeld` for the current key and every `former/` key against one `State`. `release` erases a held message before retrying it, and drops it on any failure. | `Exec` counts per (receiving key, sender) (`nextOf evs b a`). `localStateIntegrity evs B st` cannot hold for two keys sharing one state, so the deployed `inbox` falls outside `accept_exec`. |
| F3 | `dev pgp-sign` and `dev seal` call `signMessage` (chat tag) on any bytes. | `signatureDomain` is an assumption, justified by "ordinary gpg signing never adds the tag", which is not true of lean-chat's own tools. |
| F4 | `Server.Api.handle` has no authentication. `keepLast maxMailbox` evicts the oldest messages, `nextId` is global, and `handle` (parsing, `checkKey`) runs inside `h.state.atomically`. | The server is the adversary in the model, so an honest server's properties were never stated. |
| F5 | `former/` keys are kept forever and stay rotation authorities for contacts who have not moved. Re-running `rotate` after a failed publish rotates a second time. | `pins_owned` assumes the keys rotated from are not leaked, and a retired key that is stolen later is leaked. |
| F6 | The server refuses `rotate` and `register` for a revoked name. A certificate made ahead (`noReason`) counts as compromise (D23). | Availability only; not in scope of any theorem. |
| F7 | (a) `Concrete.freshId` uses `IO.getRandomBytes`. (b) `verifyDocument` accepts text signatures (`0x01`) for chat and rotation. (c) `findSessionKey`'s cipher algorithm is ignored. | (a) is a false statement in ASSUMPTIONS. (b) and (c) are looser than the model's correspondence needs. |

**Goal.** Each finding ends as one of the following.
- **Eliminated, with a proof.** A theorem about the pure function the deployed code runs, plus, where
  the property is "all code goes through X", an audit rule checked by `trust-report`.
- **Mitigated.** The remaining exposure is stated in SECURITY_PROOF or ASSUMPTIONS, with a test.

A new kind of audit rule makes the "all code goes through X" properties mechanical. **Reference
rules** (`Audit/References.lean`) walk every constant of the `LeanChat` environment and check
which constants mention a given constant directly. Examples: only `Client.Out` may mention
`IO.println`; only `Concrete.compose` may mention `signEnvelope`; nothing may mention
`IO.getRandomBytes`. `trust-report` lists violations as it does for the trust boundary, and a test
suite runs the rules on a fixture that breaks each one.

**Decisions.** D30 trades metadata for availability, which is the user's call: confirmed by the
user after Stage 48 (a full mailbox refuses new posts; old messages are never dropped).

| # | Decision | Alternative | Why |
|---|---|---|---|
| D24 | **All client output goes through `Client.Out`.** A line is a list of pieces: trusted literals, and `Untrusted` strings (from the server, a key, a signature subpacket, a file, an error that echoes input). An untrusted piece renders on one line, quoted, escaped with `escapeChar`. Server errors render as `server said: "…"`. A reference rule keeps `IO.println`, `eprintln`, `print`, `eprint` and `putStrLn` out of every other `Client` constant. | Escape at each of the ~80 call sites | One function to prove, and one rule makes the next print site safe too. |
| D25 | **`contact fetch` without `--fingerprint`** shows the user IDs first, escaped, and the fingerprint last. It asks the user to type the fingerprint's last group, not `yes`. | `yes` | The user must read the fingerprint to type it, and nothing untrusted comes after it. |
| D26 | **Receive counters, held messages and skips are per (sender key, our receiving key)**, as `Exec` has them. Inbox entries record `toFpr`. A contact's messages to our old key and to our new key are two streams, each in order. The inbox notes where a contact's stream moves to our new key. | Carry the sender's numbering across our rotation | This matches the model, so `accept_exec` covers the deployed client with all its keys. A rotation already starts a new stream on the sender's side (S42). |
| D27 | **`release` never drops a message silently.** A held message that fails on release (wrong key, or stale after a long hold) is reported as rejected, with its reason. The user can then skip its number. Held messages for another receiving key are not touched. | Keep retrying it | A message that failed once fails again. The user must be told, and D10's skip is the remedy. |
| D28 | **Only the protocol path makes lean-chat tags.** `signEnvelope` takes a `ByteEnvelope` and is the only signer that adds the chat tag. A reference rule allows it only in `Concrete.compose`, and likewise `signRotation` only in `rotateTo`. `dev pgp-sign` and `dev seal` sign without tags by default. With `--chat-tag` (kept so the fixtures stay reproducible), they refuse data that decodes as an envelope or a notice, or starts with `LCv2` or `LCr1`. `dev compose` builds a real message from fields, as `send` does. | Remove the dev tools from release builds | The fixtures and interop rows use them. The guard plus the rule leaves no way, within lean-chat, to tag attacker-chosen envelope bytes. |
| D29 | **Chat and rotation signatures must be binary** (`0x00`), and **a chat message's PKESK must name AES-256** (algorithm 9). `freshId` uses `Crypto.Random`. | Status quo | They narrow what is accepted to what lean-chat and its key preferences make. |
| D30 | **Mailbox reads and deletions are signed by the mailbox key** over a one-time server challenge. This is a new signature kind (`"LCa1" ‖ nonce ‖ mailbox ‖ action`, notation `access@lean-chat=v1`). **Posts stay anonymous.** A full mailbox refuses new posts (`507`) instead of evicting old ones. The sender's outbox keeps the message (D11) and says why. Message ids are per mailbox. **Confirmed** (after Stage 48). | Signed posts with a quota per sender: strangers could no longer fill a mailbox, but the server would learn who writes to whom, which today it does not | A flood then causes a refusal the sender sees, not a silent loss. Who writes to whom stays hidden from the server. |
| D31 | **A key names one successor.** An honest client never rotates the same key twice (`Exec.rotate` gains that premise). A client that sees two notices from one key naming different successors treats the key as compromised (D23's suspension). `rotate` records its notice until it is published. `rotate --republish` re-sends it, and `rotate` refuses while a notice is unpublished. `former/` keys are deleted `maxAge` (30 days) after the rotation, with a notice, unless `--keep-former`. | Keep `former/` keys forever | Two successors are evidence of a leak (provable). After `maxAge`, messages sealed to the old key before the rotation are stale anyway. |
| D32 | **A name locked by a revocation is rebound only by the operator** (`lean-chat-server rebind NAME KEYFILE`, offline, a logged event). `keygen` explains that its certificate locks the name and suspends rotated pins if it leaks. | Rebind in the protocol | Once a key is revoked, the server cannot tell its owner from whoever revoked it. Only an out-of-band check can. |

**S46 · Safe output** (F1)
- `Client.Out`: `Piece` (`lit`, `untrusted`), `Line`, `render`, and `say`/`warn`, the only printing
  functions. Every print site in `Client` and `Main` moves to it. `Remote.refusal` carries the
  server's text as `Untrusted`. `revocationLine`, `whyRefused`, `explainRejection` and the
  user-ID printers return lines, not strings.
- `contact fetch` follows D25.
- Proved:
  - `render_untrusted_safe`: no character an untrusted piece contributes is unsafe, and a rendered
    line has no line break.
  - `inboxLines_provenance`: in the lines `inbox` prints for any list of reports (updates,
    delivered, held, rejected, server errors), every line that starts like a message heading
    (`From `) or a message text line (two spaces) comes from a `.delivered` report.
  - `chatLines_provenance`: the same for `chat`'s timestamped lines.
- Audit: the D24 reference rule.
- Tests: the report's confirmations. A stub server answers with a multi-line `error` holding
  `From alice …`, and no output line starts with `From ` except real headings. The report also asks
  for checks of `revocationLine`, `Remote.refusal` and `explainRejection` with control characters.
- *As built:* simpler than planned, and stronger: one theorem covers every command at once.
  - **Every printed line is cleaned, not only untrusted pieces.** `Display.clean` escapes the whole
    line, so no `Piece` type is needed: a line holding an error that echoes its input is as safe as
    any. Text wholly from outside (a server's error, a user ID, a revocation's reason) is also
    quoted (`Display.quote`, with `"` and `\` escaped), so where it ends is unambiguous.
  - **One guard instead of per-command reports.** Messages are shown only as `Out.Event.shown`
    (`inbox`/`open` headings and text, `chat` lines); every other line is a `note`, and
    `Display.guard` prefixes `! ` to a note that would start like a message: `From `, `[` or a
    space (`reserved`). `Out.Event.provenance` is then proved for any list of events, so for
    every command and any interleaving. Fingerprints (shown indented) and usage texts are their
    own events, also allowed to start with a space.
  - **Output changed only where it had to.** Notes that started with spaces (instructions,
    fingerprints, `chat`'s help) were reformatted; `checkTypedFingerprint`'s multi-line error is
    one line. `ChatIO` now takes events, so the tests see exactly the lines a terminal would.
  - **Reference rules** (`Audit.References`): a rule names a scope (module prefix), forbidden
    constants and allowed name prefixes; a constant in scope whose type or value mentions a
    forbidden constant, outside the allowed prefixes, is a violation. `partial def` bodies
    (`_unsafe_rec`) and `where` functions are named under their definition, so they are covered.
    The rule for F1: in `LeanChat.Client`, only `LeanChat.Client.Out` mentions `IO.println`,
    `IO.eprintln`, `IO.print`, `IO.eprint`, `IO.getStdout`, `IO.getStderr`.
  - **D25** as planned: user IDs quoted, then the fingerprint, then a question asking for its last
    group.
  - **Not covered:** the developer tools (`lean-chat dev`, outside `LeanChat.Client`), and lines
    wider than the terminal, which it wraps (SECURITY_PROOF §5).
  - Suites `safe-output` (19 checks), `safe-output-server` (15), `reference-rules` (4).

**S47 · Counters per receiving key** (F2)
- Data: `Entry.skip`, `Held` and `archived` gain the receiving key. `State.next f t` and
  `State.ready` (for one receiving key) change accordingly. `inbox.json` goes to version 3. On
  migration, each version-2 skip is placed in the stream its numbers fit (refused, with a message,
  if ambiguous).
- `localStateIntegrity evs B st` becomes `∀ a, st.next a B = nextOf evs B a`: one state holds it
  for every key of the profile at once.
- Proved:
  - `accept_exec` restated.
  - `accept_next_other`: receiving with key B' changes no counter of another key B.
  - `profile_exec`: a profile that receives with any of its keys (current and former, in any
    interleaving) extends the run with a `recv` step, and keeps `localStateIntegrity` for all its
    keys. That is the deployed `inbox` loop.
  - `release_accounted`: every held message leaving `held` is delivered, reported rejected (D27),
    or already covered by the inbox.
  - `release_other_key`: held messages for another key are unchanged.
- Tests:
  - The report's live reproduction becomes a test: Bob rotates, and Alice's next messages are
    delivered.
  - Interleaved streams to B and B' are both delivered in their own order.
  - A message held for B is not retried with B'.
  - A stale held message is reported.
- *As built:* as planned, with these choices.
  - **A stream** is `(fromFpr, toFpr)` (`StreamKey`). `State.next t f` is what our key `t` expects
    from `f`, read from the inbox as before; `archived` is a counter per stream (`Archived`). A
    message entry already held its `toFpr`; a skip and a held message now carry it.
    `localStateIntegrity evs B st` is `∀ a, st.next B a = nextOf evs B a`.
  - **`release`** retries only messages held for its key, and reports each one it retries:
    `Released.delivered` or `Released.rejected` with the reason (D27). It drops only messages
    whose number the inbox already covers, and only for its key. `receiveOne` now releases after
    every message, not only after a delivery, so a message left ready by a crash is not stuck.
    `inbox`, `open`, `skip` and `chat` print a rejected held message as a warning, and count it as
    rejected.
  - **Proved** (`Client.State`, no assumption): `accept_next_other`, `release_other_key`
    (counters and held messages of another key unchanged), `release_accounted` (every message held
    before `release` is still held, or reported, or its number is in the inbox), `skipGap_next_other`,
    and the invariant and no-replay theorems per stream. (`Security`, under `localStateIntegrity`
    for every key of the profile): `accept_exec_keys`, `release_exec` (each delivery `release`
    reports is a `recv` step, in order), `receiveOne_exec` (the plan's `profile_exec`: the deployed
    step with any of the profile's keys extends the run by one `recv` per message shown, in the
    order shown, and keeps the integrity for every key), `skipRelease_exec` (`lean-chat skip`).
    `accept_exec` and `skip_exec` are restated for the stream counters.
  - **The loop over keys** is `Commands.receiveAllKeys`: the current key's mailbox, then each former
    key's, each with its own key; `chat` now polls it too, so a `chat` session also reads former
    keys. `skip NAME` skips the gap in each stream from that contact that has one. What is still
    held is reported once, for all keys, after the loop; a stream to a former key says so.
  - **Version 2 files** are read: `migrateInbox` gives each archived counter the stream of the
    sender's first message in the inbox (else the current key), and each skip the one stream whose
    number it starts at, refusing a skip that fits none or two; `placeHeld` gives a held message
    the key that opens it (else the current key, so it is reported when retried). The next save
    writes version 3. D26's "the inbox notes where a stream moves to our new key" is the held
    report's note; a delivered message is shown as before.
  - Not claimed, as planned: the order between a contact's messages to our old key and to our new
    key.
  - Suites `streams` (33 checks) and `streams-online` (7, the report's live reproduction);
    `client-state` updated (a stale held message is now reported, not dropped).

**S48 · One way to make a lean-chat signature** (F3, F7)
- `signEnvelope` / `signPlain` replace `signMessage`. The dev tools follow D28: `--chat-tag` and
  its guard, and `dev compose`. `verifyMessage` requires type `0x00` for chat and rotation.
  `findSessionKey` returns the cipher, and `open` requires AES-256. `freshId` uses `Crypto.Random`.
- Proved:
  - `signPlain_no_tags`.
  - `signEnvelope_data`: the data signed is `e.encode`.
  - `devTag_guard`: a dev-tagged signature is over data that is not an envelope, so it never
    passes `receive`.
  - `receive_binary`, `verifyRotation_binary`.
  - `receive_aes256`.
- Audit: reference rules for `signEnvelope`, `signRotation`, and `IO.getRandomBytes`/`IO.rand`
  (F7a).
- Docs: `signatureDomain`'s justification gains "lean-chat itself tags only through `compose`
  and `rotateTo` (audited)".
- Tests:
  - The output of `dev pgp-sign` fails check 3.
  - `--chat-tag` on envelope bytes is refused.
  - A text-mode signature and an AES-128 message are refused.
  - The fixtures regenerate byte for byte.
  - Every interop row still passes.
- *As built:* the same guarantees with less change to the signing API.
  - **No `signEnvelope`.** The protocol already signs only what `Core.compose` encoded
    (`S.sign me time (S.encode env)`), so instead of a new type, the reference rule names who may
    call the tagging functions (`OpenPGP.signMessage`, `SecretKey.signMessage`, `sealMessage`, and
    the scheme's `sign`): `Concrete.scheme`, `Core.compose`, the guarded `Protocol.devSignTagged`, the
    tagging functions themselves, and `Scheme.Correct` (a proposition about `sign`). `signRotation`
    only `rotateTo`. Theorems are not checked by reference rules (a proof never runs); the rule
    tests show each new rule finds its fixture's violations (`Test/Fixtures/SigningRefs.lean`).
    `sealMessage` is kept for its theorem and no longer run: `dev seal` signs, then `encryptSigned`.
  - **The developer tools.** `SecretKey.signPlain` signs with issuer and time only. `dev pgp-sign`
    and `dev seal` use it unless `--chat-tag`; `--chat-tag` goes through `devSignTagged`, which
    refuses data starting with `LCv2` or `LCr1`, or decoding as an envelope or a notice. The fixture
    and interop scripts pass `--chat-tag` where they check the notation, so the fixtures are
    unchanged (the in-process regeneration tests pass byte for byte). `dev compose` builds a chat
    message with `Concrete.compose`.
  - **Binary only:** `checkChatTag` (check 3) and `checkRotationTag` refuse a signature whose type is
    not 0x00, with the reason. General verification (`verifyMessage`, `dev pgp-verify`) still
    accepts gpg's text signatures.
  - **AES-256 only:** `decryptPackets` and `decryptWithKey` refuse a session key for another cipher,
    for chat and for `dev pgp-decrypt` alike; lean-chat keys prefer only AES-256, so gpg uses it
    (the interop rows pass).
  - **Proved:** `checkChatTag_binary`, `verifyRotation_binary`, `decryptWithKey_aes256`,
    `Concrete.receive_binary_aes256`, `signPlainMessage_no_tags`, `SecretKey.signPlain_no_tags`,
    `devSignTagged_not_protocol`, `devSignTagged_not_received` (for any receiver, contacts, clock and
    counters, a message whose signed content is dev-tagged is refused).
  - Suites `signing-domain` (23 checks); `reference-rules` 9 checks (was 4); `signed-verify` updated.


**S49 · Mailbox access** (F4a, F4b)
- Server:
  - `POST /v1/mailbox/{fpr}/challenge` (a nonce, single use, with an expiry).
  - `GET` and `DELETE …?upto=N` need an access signature (D30).
  - Per-mailbox ids; no eviction; `507` when full.
- Client: `Remote.fetch` signs. `inbox` deletes up to what it has saved. The outbox reports `507`.
- `Protocol.Access`:
  - the access statement and `signAccess`, with theorems that it never passes check 3 or
    `verifyRotation`;
  - the access tag joins `signatureDomain`.
- Proved, on the pure `handle`:
  - `read_authorized`: a 2xx answer to a read or delete carries the mailbox key's signature over
    a challenge the server issued and had not used.
  - `stored_until_deleted`: a stored message stays until an authorized delete by its owner, so
    nothing is evicted.
  - `read_isolated`: the answer to a read of mailbox m is the same in two states that agree on m's
    mailbox and challenges. No other mailbox's traffic shows through ids.
- Docs:
  - SECURITY_PROOF gains "what an honest server adds", with these theorems.
  - The README's TLS sentence is reworded: a hostile server still sees everything it relays.
- Tests: the report's F4a and F4b reproductions (no `401`, eviction, global ids) become tests
  that now fail as the attacker would want them not to.
- *As built:* as planned, with these choices.
  - **Endpoints.** `POST …/challenge` (201 `{nonce, expires}`), `POST …/read` with
    `{access, after, limit}` and `POST …/delete` with `{access, upto}`: POSTs with JSON bodies
    rather than a `GET` with a signature in the query. `access` is the hex of the access signature.
    A `GET` of a mailbox is answered 401, asking to upgrade. The nonce comes from 16 random bytes
    `Server.Http` draws for each request (`Request.fresh`), so `handle` stays pure. A challenge is
    valid 300 s; at most 8 are open per mailbox (429 beyond; expired ones are forgotten).
  - **The access statement** is `"LCa1" ‖ nonce ‖ mailbox ‖ action ‖ upto` (61 bytes), signed with
    the access tag `access@lean-chat=v1` (binary, and neither of the other tags). The access check
    (`authorize`) verifies it under the key registered with the mailbox's fingerprint, then checks
    the mailbox, the action (a delete's `upto` included), and that the challenge is open, for that
    mailbox, unexpired. Access signatures carry neither lean-chat tag (`signAccess_no_tags`), so
    `signatureDomain` needs no change: for the model they are signatures outside chat.
  - **The log** keeps deletes, and (from compaction) each mailbox's next id (`idsFrom`), so ids
    never repeat, even for an emptied mailbox. Challenges and reads are not written
    (`Event.durable`): a restart closes open challenges.
  - **The client** signs each page's read (a challenge per page) and, after saving a page's cursor,
    asks the server to delete up to it; if that fails, the next `inbox` does. A 507 is a new outbox
    outcome, `Posted.kept`: the message stays and the flush goes on, so `inbox` keeps working while a
    contact's mailbox is full.
  - **Proved** on the pure server (no assumption): `authorize_ok`, `authorize_error_status`,
    `read_authorized`, `delete_authorized`, `handle_deleted` (every event `handle` makes that removes
    messages is an authorized delete), `read_single_use`, `stored_until_deleted`, `stored_other`,
    `read_isolated`, and `fetch_store` restated. `keepLast` is gone.
  - **The evil test server** answers challenges and deletes itself and serves reads unchecked (a
    hostile server keeps everything); access control is tested against the real server.
  - Suites: `mailbox-access` (14 checks, the report's reproductions end to end); `server-api` 56
    checks (was 38); `server-store`, `online-chat`, `http-client`, `e2e`, `tls-server` updated.


**S50 · Server resources** (F4c, F4d)
- `handle` splits into `prepare` (stateless: parsing, armor, `checkKey`, signature checks) and
  `commit` (the state).
  - Proved: `commit st (prepare req) = handle st req`.
  - `Http` runs `prepare` outside `atomically`.
- Limits (configurable):
  - bytes per mailbox;
  - registrations per client address per hour;
  - open challenges per mailbox.
- F4d (name squatting) cannot be fixed by a server without identity checks. D25 is the mitigation,
  and the user guide says so.
- Tests: limits, and a concurrent-load test, which shows that slow requests no longer hold the lock.
- *As built:* as planned, with these choices.
  - **The split.** Each operation that reads a body is a `pre…` part without the state and a
    `…With` part with it (`post st box body := postWith st box (prePost st.limits body)`), and
    `handle` routes through an `Endpoint` value. `prepare now limits req` builds a `Prepared` (the
    endpoint with its body read), `commit now st` finishes it, and `commit_prepare` (`commit now st
    (prepare now st.limits req) = handle now st req`) holds by `rfl` for each endpoint. `prepare` is
    `@[noinline]`, so the compiler cannot move its work under the lock. Every other theorem is still
    about `handle`, re-proved through the split (`authorize` is now `authorizeWith` on an access
    signature already read, `readAccess`).
  - **What stays under the lock:** looking up the state, reading a stored key (a few hundred bytes),
    and checking a signature against it (Ed25519, in C): an access signature, a rotation notice or a
    revocation. An answer that needs no state (health, a bad target, a wrong method) never takes the
    lock.
  - **Limits** (`Limits`, and flags of `serve`): `maxMailboxBytes` (64 MiB; `--max-mailbox-bytes`;
    507 saying so, like the message count), `maxRegistrations` per `registrationWindow` (10 an hour;
    `--max-registrations`; 429), `maxChallenges` (8; `--max-challenges`). Only accepted
    registrations count. The client address is `Request.client`: the IPv4 address, or the /64
    prefix of an IPv6 one; `Server.Http` takes it from the connection, and `Net.Tls.serve` now passes
    it as `Std.Http.Server.serve` does. The counts are in `State.registrations`, carried by the
    `registered` event but not written to the log (a restart forgets them), and compaction keeps the
    events without them.
  - **The test** of the lock is deterministic rather than a load: a hook (`Handler.onPrepared`, for
    tests) shows a 100 KB post read and checked while another task holds the lock, health answered
    meanwhile, and a challenge and a registration answered while a post waits between `prepare`
    and `commit`.
  - Suites: `server-resources` (23 checks); `server-process` 10 checks (was 6: the new flags, and
    bad values refused); `tls-server` 15 checks (was 14: the client address over TLS).

**S51 · Rotation hygiene** (F5, F6)
- Model: `Exec.rotate` and the symbolic `rotate` gain "A has not rotated before".
  - Proved: `two_successors_leaked`, symbolic and concrete. Two notices from A naming different
    keys mean A is leaked.
  - Client: `applyRotation` on a conflicting notice suspends, with `applyRotation_conflict` proving
    it.
- Client: `rotate --republish`, the pending notice, command-specific retry hints. `former/` keys
  expire as in D31. Server: a notice chain from the name's current key is accepted in one post, so
  a republished second rotation still lands.
- Server: `lean-chat-server rebind` (D32). `keygen`'s text about the certificate.
- Tests:
  - A forged second notice suspends the contact.
  - A double `rotate` before publishing is refused, and `--republish` works.
  - `former/` keys expire.
  - `rebind` works.

- *As built:* as planned, with these choices.
  - **The premise** is "an honest key names at most one successor": `Run.rotate` and `Exec.rotate`
    require every earlier notice of `A` to name the same key, so a key may sign its notice again
    (`rotate --republish` does, for a lost notice) but never name another. `trace_abstract` carries
    it to the abstraction (`says_rotSig_abstract`). Every earlier proof needed one more `_`.
  - **Proved** (no new assumption): `Model.rotSig_synth` (a notice by an honest agent the attacker
    can show is one it made), `Model.rotSig_unique`, `Model.two_successors_leaked` (two notices by `A`
    the attacker can show, naming different keys: `A ∈ bad`), `Model.two_adoptions_leaked`,
    `Model.rotation_twice` (non-vacuity: the same notice twice is a run); `Exec.rotated_unique` and
    `Security.two_successors_leaked` (honest clients adopted rotations of `A` to two different keys:
    `A` is leaked, under `Assumptions`).
  - **The client.** A notice that is no contact's current key's, verifies under a key contact `c` moved
    away from, and names another successor than the one pinned (`Contact.successorOf`) is a
    `conflict`: `c` is suspended when its key was pinned by rotation through that key
    (`applyRotation_conflict`, proved: no contact of that name is live after), otherwise told. Both
    orders are covered: the genuine notice first, or the attacker's adopted first and the genuine one
    after. A notice that does not verify under the former key changes nothing.
  - **`rotate`** records its notice (`rotation-pending.json`) after replacing the key, so a notice is
    never pending for a key the profile does not hold, and clears it once published; while one is
    pending, `rotate` refuses. **`rotate --republish`** asks the server which key the name holds and
    posts the notices from it to the profile's key, one at a time (the server's API is unchanged: each
    notice is signed by the name's current key when it arrives). Without the pending notices (a crash,
    or a profile that rotated twice before this stage, the report's case), the former keys sign them
    again, each naming the key recorded as its successor (`former/FPR.json`; before this stage, the
    next key rotated away). So the plan's "chain in one post" is a chain of posts.
  - **Expiry.** `inbox` deletes a former key `maxAge` (30 days) after its rotation (recorded; before
    this stage, the file's time), with a notice; not while a notice is pending, and never with
    `rotate --keep-former`. Retry hints: `revoke` says to run it again, `rotate` names `--republish`.
  - **The server.** `lean-chat-server rebind NAME KEYFILE --data DIR` (`Server.rebind`, a `rebind` line
    in the log): the key must be usable and not registered; the server must be stopped, and serves it
    from its next start. It prints that contacts must check the fingerprint out of band. `keygen`'s
    certificate text says that publishing it locks the name and suspends rotated pins.
  - Suites: `rotation-conflict` (8 checks), `server-rebind` (13), `rotation-republish` (21).

**S52 · Re-test and close**
- Every reproduction in the report becomes a regression test (`red-team` suite).
- The report gets a resolution table: finding, stage, theorem or test, and what remains.
- SECURITY_PROOF's "what the proofs do not cover" is updated: terminal output is covered by S46.
  What remains:
  - a hostile server's availability attacks;
  - a stolen retired key used against a contact who never saw the genuine notice;
  - timing metadata.
- *As built:* as planned, with these choices.
  - **The resolution table is in `docs/RED_TEAM.md`**, not in the report: the report is not in the
    repository. The table gives, for each finding, the stage, the outcome (eliminated or mitigated),
    the theorems and reference rules, the tests (the `red-team` checks and the stage suites), and what
    remains. It also revisits the report's headline: both halves (what `receive` accepts, what the
    terminal shows) are now proved, for the deployed multi-key client.
  - **The regression suites rerun the report**, not the stage tests. Each check is a reproduction the
    report gives ("How to confirm", "Confirmed live", or the attack it describes), named by its
    finding: `red-team` (16 checks: pure, and the commands without a server) and `red-team-live` (20:
    an evil server for F1, then an honest one keeping its log, with mailboxes of 3). Two were not
    tested before: `explainRejection` of an armor error echoing CR LF, C0 and C1 controls and a bidi
    override (F1), and F6 end to end (the locked name, the operator's `rebind` with the server
    stopped, the restart, and Alice writing to Bob from her new key).
  - **SECURITY_PROOF §5** now points to the table, and states the residuals: availability even
    with an honest server (a filled mailbox refuses posts, the senders are told), timing (nothing
    pads messages or hides when users read), name squatting (`yes` pins nothing), and that the
    server is modelled only as the attacker (§4b's theorems are on its code). Terminal output was
    already covered (S46), as were the residuals of F5 and F6 (S51).

**Expected outcome per finding.**

| Finding | Stage | Outcome |
|---|---|---|
| F1 | S46 | Eliminated: what untrusted parties send cannot make a line that looks like a message (proved for the rendered output). All output goes through the renderer (audited). |
| F2 | S47 | Eliminated: the deployed multi-key `inbox` is a run of `Exec` with integrity for each key, and no held message is lost unreported (proved). The honest-run loss is a regression test. Ordering across a recipient's rotation is not claimed (D26). |
| F3 | S48 | Eliminated within lean-chat: tags only from `compose`/`rotateTo` (audited), dev tags only over non-envelopes (proved). Signing envelope bytes by hand with gpg and the notation stays an assumption failure (`signatureDomain`). |
| F4a, F4b | S49 | Eliminated for an honest server: reads need the owner, nothing is evicted, ids reveal nothing across mailboxes (proved). A flood still blocks new posts, but visibly. |
| F4c, F4d | S50 | Mitigated (limits, the lock split proved behaviour-preserving, D25). |
| F5 | S51 | Mitigated: a conflicting notice is detected (proved), retired keys expire, the publish failure is recoverable. Residual stated. |
| F6 | S51 | Mitigated: operator rebind, documented. |
| F7a, b, c | S48 | Eliminated (audited; proved; proved). |

**Risks.**
- S47 changes the inbox format and `localStateIntegrity`, and so every bridge theorem. S46 touches
  every command's output and so most client tests' expected text.
- S49 changes the server API. Old clients cannot read mailboxes. The server answers them with a
  message saying to upgrade.
- If AES-256-only (D29) refuses messages that gpg encrypts to lean-chat keys, the interop rows will
  show it. lean-chat keys prefer AES-256, so gpg should pick it.

### 10.6 Red-team round 2 (S53–)

**Source.** `red-team-report/` round 2 (audit of `498d2f3`, 2026-12-10): five findings about the
specification, S1–S5. This section plans them, one stage each (S53–S57).

**S1, checked.** The report's `proofs/Vacuity.lean` compiles against `498d2f3`, with standard
axioms only. In any deployment where honest `B` has pinned honest `A`, and `A`'s client can compose a
message to `B`:
- `ReadDerivable w` is false;
- so is `RotationDerivable w`, if the deployment holds another key;
- so is `Assumptions w evs`, for every run `evs`.

So the 11 theorems of `Security` that take `Assumptions` are vacuous for every deployment that
matters, as is `dolevYaoSound`:
- `authenticity`, `authenticity_person`, `confidentiality`, `delivered_only_to`;
- `delivered_prefix`, `delivered_except_skips`, `delivered_mem_sent`, `delivered_within`;
- `pins_owned`, `rotation_authentic`, `two_successors_leaked`.

The symbolic theorems, those with no assumption or only environment assumptions, and the honest
server's theorems are unaffected.

**Root cause.** `ReadDerivable` quantifies over every run of `Exec`. `Exec.recv` lets a client
receive any bytes, and nothing bounds the attacker. A valid message from Alice that she never sent
is a byte string, so "Bob accepts it at step 0" is a run, and there the assumption says the
attacker could build her signature. Cryptography says such a run happens only with negligible
probability; the assumption said it never happens, which is false. The register's justification
named the gap ("a plain implication where cryptography gives 'except with negligible
probability'") but not its consequence. Two checks could have caught it, and neither existed:
- `trust-report` checks that assumptions are hypotheses, not that they can hold;
- the non-vacuity guard (`Model.honest_run_possible`) is symbolic only.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D33 | **The cryptographic assumption is a property of the run.** `DolevYao.NoForgery w evs`: each message an honest client accepted in `evs`, and each notice it adopted, reads as a term the attacker could build from the run before that step. It replaces `ReadDerivable` and `RotationDerivable` in `Assumptions`. The theorems then say "in every run in which nothing was forged". | Bound the attacker inside `Exec` (the report's fix 1): `recv` takes only bytes a byte-level Dolev–Yao attacker produces | This is what computational soundness gives: for an efficient attacker, with overwhelming probability, the run that happens is one where nothing was forged. A property of one run can hold. Bounding the attacker means formalizing a Dolev–Yao attacker over OpenPGP bytes, and the attacker must still send bytes it chose, which include forgeries. Excluding those puts back a condition on the run. |
| D34 | **`recv` records the bytes it accepted**, as a separate event: `CEvent.accepted b x`, under the `delivered` event. `obs`, `nextOf`, `sentCount`, `pinsOf` and `abstract` ignore it. | A bytes field on `delivered` | `NoForgery` needs the bytes, but no theorem about deliveries does. A separate event keeps `delivered` and the observed events as they are. |
| D35 | **Every assumption a theorem takes must be shown satisfiable.** Each has a witness theorem: a deployment and a run where it holds, with an honest delivery. `trust-report` fails if a theorem of `Security` takes a stated assumption no registered witness covers. The primitive contracts are exempt: they are statements about foreign functions, which Lean cannot evaluate, and test vectors check them. | A witness theorem without the rule | The rule makes the next vacuous assumption a build failure, as the reference rules did for output and signing. |

**S53 · Assumptions that can hold** (S1)
- **The run records what was accepted.**
  - `CEvent.accepted (b : Fpr) (x : List UInt8)`. `Exec.recv` now gives
    `.delivered … :: .accepted B x :: evs`.
  - Every function by cases on `CEvent` ignores it.
  - Every induction on `Exec` gets the new shape of the `recv` case, as with S51's premise.
- **The assumption.**
  - `DolevYao.NoForgery (w) : List CEvent → Prop`, by recursion on the run, closed under tails:
    - at `.accepted B x :: evs`: for `B`'s key, `readWire (readingAt w evs) skB x = .ok X` gives
      `X ∈ synth (analz (spies (badAgents w) (gens … ++ abstract evs)))`, with the reading and fresh
      values of that step;
    - at `.adopted B A A' :: evs`: `rotSig (agentOf A) (agentOf A')` is derivable from
      `abstract evs`.
  - `Assumptions w evs` gets the field `noForgery`, which replaces `readDerivable` and
    `rotationDerivable`. `ReadDerivable`, `RotationDerivable` and their `…Rest` forms are deleted.
- **The bridge needs no assumption.**
  - `trace_abstract` and `counterpart` take `NoForgery w evs`.
  - `DolevYaoSound` is restated, with `NoForgery w evs` as a hypothesis.
  - `dolevYaoSound : DolevYaoSound` is proved, with no assumption.
  - The 11 theorems keep their statements: they take `Assumptions`, and only the bundle changes.
- **The proved cases, now per step.**
  - `noForgery_of_rest`: `NoForgeryRest w evs` gives `NoForgery w evs` (under the primitive
    contracts, `wellFormedKeys` and `keyBinding`, for a run of `Exec`).
  - `NoForgeryRest` asks only about steps the proved cases leave:
    - an accepted message whose sender is not leaked and that is not a replay of an honest send;
    - an adopted notice from an unleaked key that never named that successor.
  - The proved cases are `readDerivable_leaked`, `readDerivable_replay`, `rotationDerivable_leaked`
    and `rotationDerivable_honest`, restated per step.
- **Non-vacuity** (`Security/Witness.lean`), proved.
  - `assumptions_satisfiable`. Under the primitive contracts, take:
    - keys `skA`, `skB` as `keygen` makes them (`SenderOk`, `RecipientOk`), with different
      fingerprints;
    - any message `compose` makes from `A` to `B`.

    Then there is a deployment where `A` and `B` are honest, not leaked, and have pinned each
    other, with a run of `Exec` in which:
    - `A` sends, `B` delivers, `A` rotates to a third key and `B` adopts it;
    - `Assumptions` holds, with `keyBinding`, `localSecrecy`, `signatureDomain`, `rngFresh` and
      `NoForgery`. The accepted message is a replay of the send, and the notice is honest.

    These are the hypotheses the report's counterexample uses. The `protocol-honest` suite checks
    them on real keys (`meetsTheorem`).
  - Witnesses for the other stated assumptions: `localStateIntegrity` and `sendStateIntegrity`
    (the client state computed from the run), `wellFormedKeys`.
- **Sharpness**, proved: `noForgery_excludes_forgery`. The report's run is a run of `Exec`:
  `B` accepts a message `A` could compose but never sent, with nothing on the wire. `NoForgery`
  fails for it. So the assumption excludes exactly the forgery, and the report's proof becomes a
  theorem of the project.
- **Audit:** `Audit/Witnesses.lean`, run by `trust-report`.
  - A list of registered witness theorems.
  - For every theorem of `LeanChat.Security`, each stated assumption it takes, other than
    `Trust.Contracts.*`, must occur in the conclusion of some witness.
  - A witness takes no stated assumption except the contracts.
  - A fixture breaks the rule; the `trust-boundary` tests run it.
- **Docs.**
  - **SECURITY_PROOF:**
    - restate "In one paragraph", §3 (the bridge), §4 (the table) and §5 (what is not claimed);
    - the theorems are about runs in which nothing was forged;
    - the step from there to "with overwhelming probability, for an efficient attacker" is the
      computational-soundness claim, not proved in Lean;
    - say plainly that under `NoForgery`, authenticity is mostly the symbolic theorem plus the
      bridge.
  - **The other docs:** ASSUMPTIONS (the register), PROTOCOL_MODEL (§6.7, §7.14 and the listings),
    TESTING, README, and RED_TEAM (a round 2 table).
- **Tests.**
  - `simulation-abstract` and `simulation-pins` are updated for `accepted` events.
  - `protocol-honest` also checks the witness's hypotheses on the test keys.
  - A `red-team` check: the hypotheses of the report's counterexample still hold for the test keys.
    This shows the counterexample's run is real, and that `NoForgery` is what now excludes it.

**Risks.**
- **Shifted indices in `abstract`.** Its indices (`gens`, `used_abstract_below`, `readingAt`) are
  by position in the run, and the new event moves them. The lemmas about the `recv` step change
  more than the others.
- **The strength of the statements.** Under `NoForgery`, much of authenticity's content sits in the
  assumption. That is the usual shape of a computational-soundness result, and the docs must say
  so rather than call it "carried over".

*As built (S53):* as planned, with these choices.
- **No new event kind (D34, simpler).** Instead of `CEvent.accepted`, `Exec.recv` gains the premise
  `evs.head? = some (.wire x)`: the bytes it accepts are the `wire` event just before it, which the
  attacker put there (`net`), or an honest send did. The run before the step is still `evs`, so the
  abstraction's indices do not move (the risk named above did not arise), and every earlier proof
  needed one more `_` in its `recv` pattern. `NoForgery` reads the bytes at
  `.delivered … :: .wire x :: evs`.
- **The actual bytes, not some bytes.** A weaker form was considered: at each delivery, *some*
  derivable message the client would have accepted. It would make the theorems stronger on paper
  but drop the IND-CCA content: a run where the attacker re-encrypted a genuine message would
  satisfy it. The assumption is about the bytes accepted, as planned.
- **`NoForgery` and `NoForgeryRest`** are recursive on the run, closed under tails
  (`noForgery_tail`, `noForgeryRest_tail`). `trace_abstract`, `counterpart` and `dolevYaoSound` take
  it with `localSecrecy` and `signatureDomain` (no longer `keyBinding`). `noForgery_of_rest` proves
  the leaked-sender, replay, leaked-key and honest-notice cases at each step.
- **The witness needs no verification hypothesis.** `verifyRotation_rotateTo` proves that a notice
  `rotateTo` makes verifies under the old key, from `SenderOk` and the contracts, so
  `assumptions_satisfiable` assumes only what `receive_compose` does, different fingerprints, a
  `compose` and a `rotateTo` that succeed. Its conclusion lists every assumption it shows, so the
  witness rule can see them.
- **The client-state assumptions** are witnessed by the initial state
  (`localStateIntegrity_initial`, `sendStateIntegrity_initial`); `accept_exec`, `skip_exec` and
  `send_exec` show each step keeps them.
- **The client as model.** `accept_exec`, `accept_exec_keys`, `release_exec`, `receiveOne_exec` and
  `skipRelease_exec` now extend the run by two events per message shown: its bytes (`net`), then the
  delivery (`recvEvents`, `releasedEvents`).
- **The witness rule** checks every theorem of `LeanChat.Security`, not only the documented ones. A
  witness may take only the exempt contracts. The test also shows that, with no witness registered,
  `authenticity` is flagged: the rule would have caught S1.
- **Docs.** SECURITY_PROOF ("In one paragraph", §1, §3, §4, §5, how to check), ASSUMPTIONS (the
  register and its checks), PROTOCOL_MODEL (`Exec`, §6.7, §7.12, §7.14, the client listings, the
  diagrams), README, RED_TEAM (S1 eliminated), TESTING, and the module docs.
- Suites: `witness-rule` (6 checks, new); `trust-boundary` 11 (was 10); `protocol-honest` 16 (was
  15: the witness's hypotheses on real keys); `red-team` 17 (was 16: the report's run is real).
  The red team's `proofs/Vacuity.lean` no longer compiles: the definitions it refutes are gone, and
  its run is now `noForgery_excludes_forgery`.

**S2, checked.** The report's `confidentiality_blind_to_wire` still compiles against the code after
S53, as does its check that the predicate is `Security.confidentiality`'s conclusion verbatim.
Adding any `wire` event, the plaintext body included, does not change whether the conclusion holds.
Two things are wrong:
- **The statement is blind to the network.** It says there is *some* symbolic trace matching the
  run's observed events (which leave out `wire` events) in which the text is secret.
- **No assumption covers secrecy.** `NoForgery`, like `ReadDerivable` before it, is about what
  clients accept (integrity). Nothing connects the symbolic attacker's knowledge to what a real
  attacker learns from the bytes, and SECURITY_PROOF §3 claimed that `ReadDerivable` did.

**Why it cannot be fixed as S1 was.** Every possibilistic statement of byte-level secrecy tried
fails:
- a per-run assumption that the attacker never sends the body assumes the conclusion;
- putting the attacker's emissions into the abstraction needs a reading of arbitrary bytes as
  terms, and the plaintext broadcast in the clear reads as attacker junk, so it stays blind;
- a closure of what the attacker can produce (`Producible`, the report's fix) needs:
  - the attacker's fresh bytes never to equal a secret body (true only for unguessable bodies, with
    overwhelming probability);
  - ciphertexts never to contain the plaintext (true only with overwhelming probability).

  Both are probabilistic.

Confidentiality on bytes is indistinguishability (IND-CCA): probabilistic, and outside a
possibilistic model.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D36 | **Byte-level confidentiality is a named computational claim, not a Lean assumption.** The register's prose section names IND-CCA (ECDH Cv25519 with AES key wrap, SEIPDv1 with MDC, fresh session keys) as what carries symbolic confidentiality to the bytes. No `Prop` is added, since no theorem could take it. The docs present concrete confidentiality as symbolic. | A probabilistic formalization; or a Lean `Prop` no theorem takes | The first is a project of its own. The second would be listed by `trust-report` but would only be documentation, and would not pass the witness rule's spirit. |
| D37 | **Concrete confidentiality is about the run's own abstraction.** `Security.confidentiality` states secrecy of `abstract evs` concretized by `concretize evs`, the counterpart built from the run's bytes, instead of `∃ γ sevs`. | Keep the existential | The proof no longer chooses the trace. The statement stays symbolic, and the docs say so. |
| D38 | **Proved: honest code never puts the plaintext on the network.** Only network output: the inbox, outbox and archives hold plaintext on disk by design, under `localSecrecy`. | Also local files | Network output is what the attacker sees. Local files are the user's, and already an assumption. |

**S54 · Confidentiality, stated precisely** (S2)
- **Done with the plan (docs).** SECURITY_PROOF ("In one paragraph", §3, §4 table, §5), ASSUMPTIONS
  (a prose section "Claims the model cannot state" with IND-CCA), README, PROTOCOL_MODEL,
  RED_TEAM, and the `Security.lean` docs present concrete confidentiality as symbolic and name
  IND-CCA.
- **The theorem pinned to the run.** `Security.confidentiality`, restated:
  - `Model.Trace (badAgents w) (abstract evs)`;
  - `evs.filterMap obs = (abstract evs).filterMap (concretize evs).obs`;
  - for each honest send to an honest recipient, its `sent` event in `abstract evs`, the text
    secret in `analz (spies (badAgents w) (abstract evs))`, delivered by no one but the recipient.

  Through `trace_abstract` and `concretize_bad`; `Assumptions.counterpart` stays for the others.
- **Honest code never puts the plaintext on the network.**
  - `compose_bytes`, about `Concrete.compose`. If it gives `x`, then `x` is `Message.serialize ⟨[p],
    body⟩`, where:
    - `p` is the PKESK made for the recipient key's encryption subkey;
    - `body` is the SEIPD encryption, under the session key `p` wraps, of the signed envelope.

    The plaintext occurs nowhere else in the bytes. Unfolding `Core.compose`, `sealSigned` and
    `encryptParts`.
  - `Security.sent_bytes_sealed`. In a run, under `keyBinding`, the bytes of each honest send
    (the `wire` event after its `sent` event, `Exec.send_at`) are such a message to the
    recipient's *genuine* encryption subkey.
  - A note in SECURITY_PROOF on the other honest network output:
    - rotation notices and revocations carry no message text;
    - the outbox re-posts the same bytes;
    - access signatures (S49) sign a nonce, a mailbox and an action.
- **`confidentiality_blind_to_wire`**, kept as a theorem in the project (with credit). It shows,
  with no assumption, that the concrete statement holds or fails regardless of any `wire` event:
  the documented limit, made checkable.
- **Tests.** `protocol-honest` checks `compose_bytes`' shape on real messages: one PKESK whose key
  id is the recipient's encryption subkey, and an SEIPD packet; the body's bytes do not occur in
  the serialized message (a check on these runs, not a theorem). A `red-team` check for S2: a run
  with the body broadcast is a run (`Exec.net`), and the limit is documented.

**Risks.**
- None to the proofs: the restated theorem has the same proof, with `γ` and `sevs` fixed.
- The real change is in what is claimed. Readers must not take "Only Bob can read" as a byte-level
  theorem. The docs now say so in each place it appears.

*As built (S54):* as planned, with these choices.
- **The theorem pinned to the run.** `confidentiality` states its conclusion of `abstract evs`,
  `concretize evs` and `badAgents w`, through `trace_abstract` and `obs_abstract`; the proof is the
  same (`concretize_bad` is `rfl`).
- **Bytes.** `encryptParts_some` and `compose_bytes` in `Protocol.Concrete`, by unfolding
  `Core.compose`, `sealSigned` and `encryptParts`. `sent_bytes_sealed` (by position, from
  `Exec.send_at`) and `sent_bytes_sealed_of_mem` in a new module, `Security.Bytes`, with
  `secrecy_ignores_wire` and `broadcast_is_run`.
- **The limit, as a theorem.** Instead of the report's `confidentiality_blind_to_wire`, which needs
  lemmas about `concretize` across a new head event, `secrecy_ignores_wire` states its core: the
  counterpart's attacker knowledge is the same with any bytes added to the network (by `rfl`:
  `abstract` ignores `wire` events). With `broadcast_is_run`, a run with the plaintext broadcast
  is a run, and the secrecy stated holds of it just the same.
- **What "the plaintext does not occur in the bytes" means.** It is not a theorem: a ciphertext
  could contain the plaintext by chance. The theorem is structural (only inside the SEIPD
  encryption); `protocol-honest` and `red-team` check absence on real messages.
- Suites: `protocol-honest` 18 checks (was 16); `red-team` 19 (was 17).

**S3, checked**, from the code (the report did not run it).
- **The statement names no server.** The access statement (`Protocol.Access`, D30) is
  `"LCa1" ‖ nonce ‖ mailbox ‖ action ‖ upto`. `Server.Api.authorizeWith` checks:
  - the signature, by the mailbox key, with the access tag;
  - the mailbox and the action;
  - that the nonce is an open challenge it issued for that mailbox.

  `challenge` issues nonces to anyone, and the client signs whatever nonce the server it talks to
  returns (`Remote.access`).
- **The server chooses the delete.** The client deletes up to `page.next`, a number the server
  chose (`Online.receiveHeld`).

So take a hostile server S1 that Alice uses with the key she also registered on an honest S2. S1
can relay S2's challenges. Alice's signatures then read her S2 mailbox, and delete all of it, read
or not. Anyone on the path of a plain `http://` connection can do the same.

`read_authorized` and `delete_authorized` stay true. SECURITY_PROOF §4b's reading of them does not
hold, for a user of two servers or over `http://`:
- "succeeds only with … the mailbox's own key";
- "a third party can no longer drop a user's messages".

**Also found while checking.** `page.next` is also the client's cursor for that server. An attacker
on the path of a plain `http://` connection can return a huge `next`. The client then skips the
server's real messages, which are kept but never fetched, until ids pass it.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D39 | **An access statement names its server.** `"LCa2" ‖ nonce ‖ mailbox ‖ action ‖ upto ‖ SHA-256(server URL)`: 93 bytes, fixed, read strictly. The URL is the one the client connects to, in canonical form: scheme, lower-case host, port and base path. The server knows its own URLs: `--public-url URL`, repeatable. By default it uses its listen address, and also the `localhost` form when listening on loopback. It refuses any other URL (401, "signed for another server", naming the URLs it accepts). `LCa1` is refused with a request to upgrade. | A server key pinned at `register`; binding to the TLS session | A key is what the server says about itself: a hostile S1 could give S2's key at `register`, and the relay would work again. The URL is what the client knows without asking, and TLS makes it authentic. A TLS channel binding needs exporter support from BearSSL, and says nothing over plain HTTP. |
| D40 | **The client's cursor, and what it deletes, come from the ids it received.** A page must have strictly increasing ids, all after the cursor, or it is refused. The new cursor is the page's last id, and `page.next` is not used. | Trust `next`, but cap the delete at the ids received (the report's fix 2) | Capping the delete leaves the cursor poisoned. With ids from the page, every message up to the cursor was handled, or was at or below the old cursor. |
| D41 | **Plain HTTP only on loopback.** The client refuses an `http://` server unless its host is `localhost` or in 127.0.0.0/8, on every path to a server, `dev http-get` and `http-post` included. The server refuses to listen without TLS on an address that is not loopback. A TLS proxy in front of a loopback server is supported, with `--public-url https://…`. | Drop plain HTTP entirely; or only warn | Over plain HTTP, an attacker on the path can relay the owner's own access signatures, and no statement can prevent it. On loopback, that attacker is on the user's machine, which `localSecrecy` already excludes. Dropping HTTP entirely would buy nothing more, and every local test and trial would need a certificate, and code to make one. |

**S55 · Access bound to a server** (S3)
- **The statement.**
  - `Access` gains `audience : List UInt8`, 32 bytes in `Valid`, and the magic becomes `"LCa2"`.
    `Access.decode_encode` is restated.
  - `Protocol.audienceOf (u : Url)`: the SHA-256 of `Url.canonical u`.
- **The server.**
  - `State.audiences`, from the configuration. It is set at startup, after the port is bound, and
    is not logged.
  - `--public-url URL`, repeatable, with the default of D39.
  - `authorizeWith` refuses a statement whose audience is not one of them.
  - `authorize_ok` gains the conclusion that the statement names one of the server's URLs, and so
    do `read_authorized`, `delete_authorized` and `handle_deleted` with it.
  - `authorize_other_server`, the finding as a theorem: an access statement for a URL the server
    does not list is refused, whatever its signature.
  - `serve` refuses a non-loopback `--host` without `--tls-cert` (D41).
- **The client.**
  - `Remote.access` signs `accessFor srv.url me nonce action`, a pure function.
    `accessFor_audience`: it names the URL the client connects to.
  - `Online.pageCursor after page : Except String Nat` checks the page and gives the new cursor
    (D40). `pageCursor_received`: every id up to the new cursor is at most `after`, or is the id of
    a message in the page. `receiveHeld` saves the cursor, and deletes, only through it.
  - `Url.plainAllowed` (D41), checked wherever a `Remote.Server` is made, and by `dev http-get`
    and `http-post`.
- **Docs.**
  - SECURITY_PROOF: §4b restated with the server binding and D41, and §5 (what remains).
  - PROTOCOL_MODEL: the access statement.
  - USER-GUIDE and README: HTTPS for a remote server, and `--public-url` behind a proxy.
  - TESTING, RED_TEAM (the S3 row), and the module docs.
- **Tests.**
  - `server-api` and `mailbox-access`: refused, a statement naming another URL and an `LCa1`
    statement; accepted, a URL given with `--public-url`.
  - `red-team` S3, pure, with two server states:
    - Alice's signature made for S1, over S2's nonce, is refused by S2;
    - a page with a huge `next`, or with ids not after the cursor, moves the cursor no further
      than the ids received.
  - `red-team-live` S3:
    - a real server refuses an access signed for another URL;
    - the client refuses `http://` to a host that is not loopback;
    - the server refuses to listen there without TLS.

**Risks.**
- **Canonical URLs.** A server reachable under several names must list each one. A missing name
  locks its users out of their mailboxes (401), though nothing is lost. The refusal names the URLs
  the server accepts, so the operator sees what to add.
- **Existing profiles.** The URL in `server.json` becomes the audience, so they keep working. A
  profile with a non-loopback `http://` server stops working, with a message that says why.
- **What remains.** A hostile server can still drop its own users' messages, as it always could.
  Over HTTPS, everything rests on the client checking the server's key (the pin or CA given at
  `register`). No theorem covers TLS.

*As built (S55):* as planned, with these choices.
- **The cursor is the largest id received, and the page's order is not checked.** The plan refused
  a page whose ids were not strictly increasing after the cursor. The hostile-server suite
  (`e2e-evil`) has the server repeat and reorder messages within a page, which the receive layer
  already handles (numbering, holding, replays), and the check added nothing to D40: a server that
  can make up messages can as well send an increasing page ending in a huge id. What D40 needs is
  that the cursor be an id the client was handed, never a number the server chose. So
  `pageCursor after ids` is the largest of `after` and the page's ids, and `pageCursor_received`
  states: it is `after` or one of the ids, at least `after`, and at least every id of the page.
- **The URL rule in two places.** `Url.parseServer` refuses a plain `http://` URL to a host that is
  not loopback when a server is named (`Remote.Server.parse`, `--public-url`), with
  `Url.parseServer_allowed`. `Net.request` refuses it for every request, so `dev http-get` and
  `http-post` are covered too. Loopback is `localhost` or a plainly written 127.x.x.x
  (`isLoopbackHost`).
- **The server's URLs.** `State.audiences` holds canonical URLs (`Url.canonical`: scheme, host, the
  port always written, the base path without query or trailing `/`), and the statement their
  SHA-256 (`audienceOf`). `Handler.serve` sets them once the port is bound, from
  `Config.audiences`, and the server prints them. `Config.check` refuses plain HTTP off loopback,
  and `--host 0.0.0.0` without `--public-url`. `read_isolated` gains the hypothesis that the two
  states have the same URLs.
- **An old statement** (`"LCa1"`, 61 bytes) is recognized only to be refused, saying to upgrade.
- **The relay, live.** The hostile test server's `relay` mode (`Test/E2E/Evil.lean`) is the report's
  proxy: it hands out challenges fetched from an honest server, records what the client signs, and
  claims `next = 10^9`. Replayed to the honest server, the read and the delete are refused, and the
  delete was up to the one id the client received.
- PROTOCOL_MODEL needed no change: it does not describe the access statement.
- Suites: `server-api` 68 checks (was 61); `mailbox-access` 15 (was 14); `red-team` 23 (was 19);
  `red-team-live` 28 (was 20).

**S4, checked**, from the statements.
- **The hypothesis.** The theorems that tie the client to `Exec` take, at each call, a hypothesis
  that the client's contacts are the run's pins:
  - `accept_exec`, `accept_exec_keys`, `release_exec`, `receiveOne_exec` and `skipRelease_exec`
    take `hc : Client.pinned contacts = pinsOf w evs B`;
  - `send_exec` takes its lookup form.
- **Nothing maintains it.** No theorem proves that the contact operations keep it. ASSUMPTIONS.md
  does not list it, and `trust-report` cannot see it, since it is an inline hypothesis.

Checking it found it worse than the report says: **as stated, it is false after ordinary use.**
`applyRotation` changes a contact in place, while `CEvent.pinStep` removes the old pin and appends
the new one. So with contacts `[alice, bob]`, after Alice rotates, the client's `pinned` is
`[alice', bob]` and `pinsOf` is `[bob, alice']`. The lists differ, so no `*_exec` theorem applies to
such a client again. `Concrete.receive` and `prepareSend` only look keys up by fingerprint, so the
hypothesis should have been agreement by lookup.

The model also lacks three things:
- **A pin made during a run.** `pinsOf` starts from `w.contacts b` and changes only by `adopt` and
  `unpin`. A key pinned again after `unpin`, as D23 tells the user to do, matches no run.
- **The user's own rotation** (not in the report). A profile's contacts serve all its keys. In the
  model, a new key starts from `w.contacts B'`, and copying the pins in as out-of-band pins would
  put keys adopted by rotation under `keyBinding`, which the user never checked.
- **The person, after a re-pin.** `authenticity_person` asks that no key `B` adopted a rotation
  from, anywhere in the run, was leaked. After a D23 suspension and a re-pin, the adoption from the
  compromised key stays in the run, so the per-person guarantee the user paid for, by checking the
  fingerprint, cannot be stated.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D42 | **The client's contacts agree with the run's pins by lookup.** `ContactsAgree w evs B cs := ∀ f, (Client.pinned cs).lookup f = (pinsOf w evs B).lookup f` replaces `hc` in every `*_exec` theorem. | Make `pinStep` keep positions | Receiving and sending only look keys up. Agreement by lookup is what the proofs use, and it does not tie the model to the order of a file. |
| D43 | **`Exec.pin`: an out-of-band pin during a run, of any key**, as `.pinned B f k`. `keyBinding w evs` covers the initial pins and every `pinned` event: each names the genuine key of its fingerprint. | The step requires the key to be genuine | A wrong out-of-band pin (a user fooled, F4d) is then a run, and the assumption that excludes it is the registered one. A premise inside `Exec` would hide the assumption from `trust-report`. |
| D44 | **A user's own rotation carries its pins.** After `.rotated A A'`, the pins of `A'` are those of `A`, with where each came from. So `pinsOf` is computed for all keys together. | Pin the contacts again for `A'` (`pin` events) | Keys adopted by rotation would come under `keyBinding`, as if the user had checked them. |
| D45 | **Each contact operation is a sequence of `Exec` steps, classified as what it is.** `contact add` and `contact fetch --fingerprint` are `pin`, for every key of the profile. `contact remove` is `unpin`. An applied rotation is `adopt`. A revocation, a suspension (D23, D31) and the deletion of former keys are only `unpin`: they never add a live key. | One generic theorem: any change is `unpin`s, then `pin`s | Correct but empty: it would put rotation successors under `keyBinding`. The classification is the content. |
| D46 | **`Environment.contactsIntegrity`**: the profile's contacts agree with the run's pins for each of its keys (D42). Registered, like `localStateIntegrity`: what it assumes is the disk (`contacts.json` changes only through lean-chat). Its witness is a new profile (no contacts), and D45 proves that every operation keeps it. | Leave it inline | Then `trust-report` lists it, the witness rule checks it, and "every theorem uses no assumption beyond ASSUMPTIONS.md" is true again. |

**S56 · Contacts in the run** (S4)
- **The model.**
  - `CEvent.pinned (b f : Fpr) (k : KeyBlock)` and `Exec.pin : Exec w evs → w.honest B →
    Exec w (.pinned B f k :: evs)`.
  - `pinsOf w evs : Fpr → Contacts`, all keys together. `pinned` replaces `b`'s pin of `f`;
    `.rotated A A'` gives `A'` the pins of `A` (D44); `adopt` and `unpin` as before.
  - `keyBinding w evs` (D43), closed under tails. Its uses (`pinsOf` entries are genuine, the
    bridge, `sent_bytes_sealed`, the witness) take it of the run.
  - Every induction on `Exec` gets the `pin` case, and the `rotate` case changes `pinsOf`.
- **Where each pin came from.**
  - `pinChain w evs b f`: the keys `b`'s pin of `f` was adopted from, back to the out-of-band pin it
    started from (initial, or a `pinned` event). The model's counterpart of the client's
    `Contact.rotationChain`.
  - `PinsOwned` and `pins_owned` restated with it: a pin's key has the owner of its chain's
    out-of-band pin, when no key on its chain was leaked.
  - `authenticity_person` restated with the same hypothesis, about the chain of the sender's pin
    at delivery, not every adoption in the run. After a re-pin, the chain is the pin itself.
  - Test: a run where `B` adopts from a key later leaked, then pins the successor again out of
    band. The per-person conclusion holds there, and did not before.
- **The client as model (D42).** `accept_exec`, `accept_exec_keys`, `release_exec`,
  `receiveOne_exec`, `skipRelease_exec` and `send_exec` take `ContactsAgree`, and
  `contactsIntegrity` for each key in place of `hc`. The proofs change only where `hc` is
  rewritten: `Concrete.receive` depends on its contacts only by lookup (`receive_congr`).
- **Contact operations (D45)**, in `Security/Contacts.lean`, each for every key of the profile:
  - `contactAdd_exec`: adding a contact with key `k` under fingerprint `f` extends the run by
    `pinned` events and keeps `contactsIntegrity`;
  - `contactRemove_exec`: `unpinned` events;
  - `applyRotation_exec`: an applied rotation is `adopted` events. The step's premises come from
    `applyRotation`: the contact is live, and `verifyRotation` passes for its key. The new key is a
    key of the deployment (a hypothesis: `w` contains the keys in play);
  - `applyRevocation_live`, `suspendNamed_live`, `expireFormer_pinned`: these never add a live key
    nor change one, so they are `unpinned` events (or none). `applyRevocation` is rewritten as a
    pure function over the list first, if its loop resists the proof. Its behaviour stays the same,
    and the `contacts-update` suite checks that;
  - `rotate_exec`: the profile's own rotation is `rotated` and keeps `contactsIntegrity` for the
    new key (D44).
- **The register.** `contactsIntegrity` in ASSUMPTIONS (with `localStateIntegrity`), with
  `contactsIntegrity_initial` as its witness. The USER-GUIDE paragraph on local state names
  `contacts.json` too.
- **Docs.** SECURITY_PROOF ("The client is those steps", §5), PROTOCOL_MODEL (`Exec`, `pinsOf`,
  the client listings), ASSUMPTIONS, RED_TEAM (S4), TESTING, README.
- **Tests.**
  - `contacts-exec` (new), on real keys: each operation's events, checked against `pinsOf`.
  - `red-team` S4: the order counterexample (two contacts, one rotates) agrees by lookup, not as
    lists; and the re-pin run.
  - `trust-boundary`: `contactsIntegrity` listed, and covered by its witness.

**Risks.**
- **`pinsOf` for all keys together** touches every lemma about pins (`pinsOf`, `pinStep`, the
  simulation's `pinsOf` cases). Most are by cases on the event and should only grow a case.
- **`pinChain`** is new reasoning about provenance through a run. If it takes over the stage, it
  becomes S57, and S56 keeps the old per-person hypothesis with D42–D46 done.
- **`applyRevocation`'s loop.** A rewrite is planned for if needed. Behaviour must not change.

*As built (S56):* as planned, all in one stage (`pinChain` did not need S57), with these choices.
- **One registered invariant.** `contactsIntegrity` holds the uniqueness of names and fingerprints
  (`Client.ContactsWF`, what `addContact` and `applyRotation` check) as well as agreement by lookup
  (D42). There is no separate `ContactsAgree`. The client theorems take it; `send_exec` takes it
  with the contact's lookup in the client's contacts, instead of a lookup in the run's pins.
- **An adoption replaces any pin of the successor**, as a pin replaces any pin of its fingerprint
  (`pinStep` filters both fingerprints). So each fingerprint has one pin and one chain.
- **Pure functions for the commands.** `contact add` and `contact fetch` call `Client.addContact`,
  `contact remove` calls `Client.removeContact`, so the theorems are about the code that runs.
- **`applyRevocation` as a map** (`revokeContact`, then `suspendForChain`). Its messages are as
  before. One difference: a contact's current key takes the revocation only if, once recorded, it
  reads back (`revocationOf` of the new key is set), which is what makes the key no longer live.
  A signature that verifies as a revocation but does not parse back from its own serialization would
  before have been stored without effect; now it is not stored. Former keys are as before.
- **The steps of a rotation applied** are an `adopt`, then an `unpin` of the new key if it carries
  a revocation (the client would not use it): `rotationEvents`. The new key's being a key of the
  deployment is a hypothesis of `applyRotation_exec`, as every key in `Exec` is.
- **For every key of a profile**: `forKeys_exec`, for any operation whose steps for a key touch only
  that key's pins (`AboutKey`) and keep `contactsIntegrity` for it. Each operation has a per-key
  theorem and a profile theorem.
- **`no_delivery_after_unpin`** gains two hypotheses: no later `pin` of the key, and no own rotation
  into the receiving key, the two new ways a pin can come back.
- **Deleting former keys after 30 days** (`Profile.expireFormer`) deletes the profile's own keys,
  not contacts' keys, so it changes no pin.
- Suites: `contacts-exec` (13 checks, new); `red-team` 25 (was 23); `trust-boundary` 11 (the
  expected list gains `contactsIntegrity`).

**S5, checked.** Three minor items.
- **S5a: F1 survives a wrapped line.** `Out.Event.lines_safe` and `Out.Event.provenance` are about
  printed lines. A terminal wraps a line wider than itself, and the wrapped part can start with
  anything. A quoted string from outside has no length limit, so a server's error, a user ID or a
  revocation reason can wrap into a line that looks like `From alice (FPR), …`. Checking it found a
  second case: a message's text is indented but not wrapped, so a contact can send a long line whose
  wrapped part looks like another contact's message heading. RED_TEAM called F1 "Eliminated",
  which its own definition (a theorem rules the attack out) does not support.
- **S5b: `unsafeChar` is narrower than its documentation.** It escapes C0 (but tab), DEL, C1 and
  the bidi marks, embeddings, overrides and isolates. It lets through U+2028 LINE SEPARATOR and
  U+2029 PARAGRAPH SEPARATOR, which some terminals and viewers break lines at, and invisible format
  characters (U+200B–U+200D, U+2060, U+FEFF, the tag characters U+E0000–U+E007F, U+FFF9–U+FFFB),
  with which a quoted string or a contact name can look like another.
- **S5c: the register's completeness check is syntactic.** Satisfiability is checked since S53 (the
  witness rule). A hypothesis that ties the client's state to the run without being a registered
  assumption, as S4's was, would still pass `trust-report`.

**Decisions.**

| # | Decision | Alternative | Why |
|---|---|---|---|
| D47 | **`unsafeChar` escapes the Unicode categories Zl, Zp and Cf**, as well as C0 (but tab), DEL and C1. Lean has no Unicode category data, so the set is an explicit table of code-point ranges, as of Unicode 16.0, and the docs list it. It applies to every printed line, message text included. | Escape them in notes and names only, not in message text | One rule keeps `lines_safe` one statement. The cost: emoji joined with U+200D (families, some flags) show as separate emoji with `\u200d` between them. |
| D48 | **No wrapping by the client (S5a).** F1 is "Mitigated", not "Eliminated": what is proved is the lines the client prints; on the terminal, a line wider than it wraps, and its wrapped part can look like a message or a heading, whether it comes from a quoted outside string or from a contact's message text. Stated in SECURITY_PROOF §5 and RED_TEAM. | Wrap every line at 80 columns in `Out`, with a width theorem (the analysis's recommendation); or truncate quoted text (the report's fix, which leaves message text) | The decision of the project's owner. |
| D49 | **S5c is not planned.** The witness rule covers satisfiability; an unregistered hypothesis tying the client to the run is left to review, as S4 was found. | A `trust-report` rule: a hypothesis mentioning both a `LeanChat.Client` constant and a function of the run (`pinsOf`, `nextOf`, …) must be a registered assumption | Not asked for. |

**S57 · Escaping** (S5b)
- **The set.** `Client.Display.unsafeChar` gains, by explicit ranges:
  - Zl: U+2028; Zp: U+2029;
  - Cf: U+00AD, U+0600–U+0605, U+061C, U+06DD, U+070F, U+0890–U+0891, U+08E2, U+180E,
    U+200B–U+200F, U+202A–U+202E, U+2060–U+2064, U+2066–U+206F, U+FEFF, U+FFF9–U+FFFB,
    U+110BD, U+110CD, U+13430–U+1343F, U+1BCA0–U+1BCA3, U+1D173–U+1D17A, U+E0001,
    U+E0020–U+E007F.

  `escapeChar` writes a code point above U+FFFF as `\U` and six hex digits (today `\u` and four
  digits, which would be wrong above U+FFFF).
- **Proofs.** `lines_safe`, `provenance` and the escaping lemmas are about `unsafeChar` whatever
  it holds, so they should need no change; `clean_safe` again.
- **Docs.** `Display` and `Out` module docs list the set; SECURITY_PROOF §5: lookalike letters
  (Cyrillic `а` for Latin `a`) are not addressed, and a contact's name is a label: the fingerprint is
  what identifies a key. RED_TEAM S5 row; TESTING.
- **Tests.** `safe-output`: each newly escaped code point, at least one per range and both ends of
  each range, is escaped in a note, a quoted string and a message line; a code point just outside
  each range is not; `\U` escapes above U+FFFF. `red-team` S5b: a contact name and a quoted server
  error holding U+2028, U+200B, U+FEFF and a tag character print escaped.

**Risks.**
- **The table's accuracy.** It is written by hand from the Unicode 16.0 data; the tests pin each
  range, and the docs say which version.
- **Display of emoji sequences**, as said in D47.

*As built (S57):* as planned, with these choices.
- **The table from the data.** `formatRanges` was generated from Python's `unicodedata` (Unicode
  16.0.0, the code points of categories Cf, Zl and Zp, merged into ranges): it matches the planned
  list, U+2028–U+202E being one range (Zl, Zp and the bidi embeddings and overrides are adjacent).
- **Escapes by width.** `escapeChar` writes `\xHH` below U+0100, `\uHHHH` below U+10000 and
  `\UHHHHHH` above, through `hexDigits`; what it printed before is unchanged.
- **The proofs needed nothing new** beyond `hexDigits_safe` and `escapeChar_safe` for the longer
  escape: every theorem about printed lines is about `unsafeChar`, whatever it holds.
- **A doc fix.** The module doc of `Client.Display` held a literal U+202E (a right-to-left
  override) where it meant to show its escape, `‮`; it now shows the escape.
- Suites: `safe-output` 26 checks (was 19); `red-team` 27 (was 25).
