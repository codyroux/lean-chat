# Testing lean-chat

## Quick reference

```bash
lake test                    # run every test suite
lake test -- cli trust       # run only suites whose name contains "cli" or "trust"
lake test -- protocol        # the protocol core: honest runs, and the attack suite with each reason
lake test -- offline fault lock   # the client store: offline chat, crash injection, the profile lock
lake test -- server          # the server: the API, its log, over HTTP/1.1 in memory, as a process over TCP
lake test -- url http-client # the HTTP client: URLs, the exchange without a network, sockets, processes
lake test -- online          # chat through the server: in process, and as separate processes
lake test -- chat            # the interactive chat: display, sessions in process, two chat processes
lake test -- e2e             # end to end: real processes, restarts, concurrent clients, an evil server
lake test -- tls             # TLS: credentials, pins, two engines in memory, the server over TLS, curl
lake test -- e2e-https       # the chat over HTTPS, with a pin and with a CA certificate
lake exe trust-report        # audit the trust boundary and the axioms used by all declarations
```

`lake test` and `lake exe trust-report` exit non-zero on failure. CI (`.github/workflows/lean_action_ci.yml`)
runs `lake build --wfail`, `lake test`, `lake exe trust-report` and `bash scripts/interop-gpg.sh` on
Ubuntu and Windows.

## Test framework

`Test/Framework.lean` provides a tiny framework:

- `Suite` — a named group of checks with a body in `TestM` (IO plus recorded outcomes).
- `check name cond`, `checkEq name actual expected`, `checkThrows name action`.
- An exception escaping a suite body is recorded as a failure of that suite. It does not abort the run.

To add a suite: create `Test/<Area>/<Name>.lean` defining `suite : Suite`, import it in `Test/Main.lean`,
and append it to `allSuites`.

## Current suites

| Suite | File | Covers |
|---|---|---|
| `cli` | `Test/Unit/Cli.lean` | Argument parsing, exit codes, help text, version line |
| `trust-boundary` | `Test/Unit/TrustBoundary.lean` | The audit reports exactly the deliberate violations in `Test/Fixtures/TrustViolations*`, and none in `LeanChat`; it lists the fixture's assumptions (closed, with parameters, a structure; not an `abbrev`) and `LeanChat`'s environment and Dolev–Yao assumptions (`NoForgery`, `wellFormedKeys`; `ReadDerivable` and `RotationDerivable` gone since Stage 53; `DolevYaoSound`, proved since Stage 39, is not listed); `docs/ASSUMPTIONS.md` names every listed assumption; `contactsIntegrity` listed (Stage 56) |
| `witness-rule` | `Test/Unit/TrustBoundary.lean` | Stage 53 (red-team round 2, S1; D35): the witness rule (`Audit.Witnesses`). On `Test/Fixtures/Witnesses*`: it finds a theorem taking an assumption no witness covers, a registered witness that takes a stated assumption, and a registered witness that does not exist; it accepts theorems taking an exempt or a covered assumption, and reports what the good witness covers. On `LeanChat`: no violation, `Assumptions` and `NoForgery` are shown to hold; with no witnesses registered, `authenticity` is flagged (what the rule would have said before) |
| `reference-rules` | `Test/Unit/TrustBoundary.lean` | The reference rules (`Audit.References`, Stage 46): on `Test/Fixtures/References.lean`, the rule finds exactly the constants that print around the allowed namespace (directly, through a stream, in a `partial def`'s body, in a `where` function) and accepts the allowed namespace and its callers; on `LeanChat`, no rule is broken, and the rule sees `Client.Out.emit` print. Stage 48: on `Test/Fixtures/SigningRefs.lean`, the chat-tag rule finds tagging around the guard (directly, and through the scheme's `sign`), the rotation-tag rule a notice signed outside `rotateTo`, the randomness rule `IO.getRandomBytes` and `IO.rand`; the allowed paths and a theorem are accepted; `LeanChat` has four rules, and the chat-tag rule sees `Concrete.scheme` sign |
| `hex`, `base64` | `Test/Unit/Encoding.lean` | RFC 4648 §10 vectors; rejection of malformed and non-canonical input; roundtrips on pseudo-random data |
| `big-endian`, `crc24`, `ctEq` | `Test/Unit/Encoding.lean` | Fixed-width integers; CRC-24 check value `0x21CF02`; constant-time comparison |
| `armor-gpg` | `Test/Unit/Armor.lean` | Our decoding equals gpg's binary, and our encoding equals gpg's armor byte for byte, for a key, a signed message and a detached signature |
| `armor-robustness` | `Test/Unit/Armor.lean` | CRLF, trailing spaces, surrounding text, missing checksum, headers; roundtrip for every armor type |
| `armor-rejection` | `Test/Unit/Armor.lean` | A changed body character, wrong or malformed checksums, mismatched or missing END lines, unknown types, a missing blank line, non-base64 characters |
| `sha256` | `Test/Vectors/Hash.lean` | FIPS 180-4 example values (including multi-block and one-million-`a`), output length, inputs left unmodified |
| `sha1/sha512` | `Test/Vectors/Primitives.lean` | FIPS 180-4 example values, cross-checked with `sha1sum`/`sha512sum` |
| `aes` | `Test/Vectors/Primitives.lean` | FIPS 197 C.1–C.3 (AES-128/192/256), encryption and decryption; invalid key lengths rejected |
| `x25519` | `Test/Vectors/Primitives.lean` | RFC 7748 §5.2 (incl. 1 and 1,000 iterations) and §6.1; all-zero shared secret rejected |
| `ed25519` | `Test/Vectors/Primitives.lean` | RFC 8032 §7.1, all five vectors (public key, signature, verification); altered message/signature/key rejected |
| `contracts` | `Test/Unit/Contracts.lean` | Every contract in `LeanChat.Trust.Contracts`, on random inputs (check names = contract names) |
| `c-guards` | `Test/Unit/Contracts.lean` | Wrong input lengths give empty results or `false` from C, never a crash |
| `borrowing` | `Test/Unit/Contracts.lean` | C functions never modify their inputs. The test was checked against a shim that wipes the seed (it fails) |
| `random` | `Test/Unit/Contracts.lean` | OS randomness: sizes, multiple OS calls, distinct draws, bit balance, size limit |
| `cfb` | `Test/Vectors/Modes.lean` | SP 800-38A F.3.13/F.3.17 and a 37-byte partial-block vector (checked with OpenSSL); roundtrips at lengths 0..100; CFB's bit-flip behaviour |
| `cfb-openpgp` | `Test/Vectors/Modes.lean` | SEIPDv1 framing: prefix structure, roundtrip, too-short input rejected |
| `aes-keywrap` | `Test/Vectors/Modes.lean` | RFC 3394 §4.1–4.6 wrap and unwrap; every single-byte change, truncation, extension and wrong key is rejected |
| `pkcs5` | `Test/Vectors/Modes.lean` | Padding lengths and values; unpad ∘ pad = id; malformed padding rejected |
| `packets-vs-gpg` | `Test/Unit/Packet.lean` | For every gpg fixture, our packet headers equal `gpg --list-packets` line for line, including a message gpg streamed in partial chunks |
| `packet-headers` | `Test/Unit/Packet.lean` | Legacy 1/2/4-octet and indeterminate lengths; partial chunks; rejection of short first chunks, partial lengths on non-data packets, bit 7 clear, tag 0, truncation; error positions |
| `packet-serialize` | `Test/Unit/Packet.lean` | Header sizes at the length boundaries (191/192, 8383/8384); roundtrips |
| `mpi-oid` | `Test/Unit/Packet.lean` | MPI encoding, leading-zero and bit-count rejection; OID names and dotted form; the real key material in Alice's gpg key |
| `keys-vs-gpg` | `Test/Unit/Key.lean` | gpg's `--list-packets` detail lines for every key, subkey and user ID packet equal ours; fingerprints, key IDs, algorithms and creation times equal gpg's `--with-colons` listing; our key listing, including usage flags, equals gpg's `--fingerprint` output |
| `keys-rfc9580` | `Test/Unit/Key.lean` | RFC 9580 §A.1 sample Ed25519Legacy key: fingerprint, key ID, date, point; re-encodes to the packet body |
| `keys-reject` | `Test/Unit/Key.lean` | Other versions, algorithms (RSA, v6 Ed25519), curves, point shapes and KDF choices; truncation and trailing bytes; packet orders that are not a transferable public key |
| `keys-roundtrip` | `Test/Unit/Key.lean` | Encode/parse roundtrip on generated keys; our encoding equals a hand-built body; UTC date conversion |
| `sigs-vs-gpg` | `Test/Unit/Signature.lean` | gpg's `--list-packets` lines for every signature in the fixtures (7) equal ours, including hashed and critical notations |
| `sigs-verify` | `Test/Unit/Signature.lean` | gpg's self-signatures, detached, inline-signed and text-mode signatures verify (text over LF and CRLF); the chat tag is detected; changed data, the wrong key, an encryption key, a critical unknown notation and a certification used as a document signature are rejected |
| `sigs-bitflip` | `Test/Unit/Signature.lean` | All 936 single-bit changes of a gpg signature packet: every accepted one lies in the unhashed area (which no signature covers) and leaves all signed parts unchanged |
| `sigs-rfc9580` | `Test/Unit/Signature.lean` | RFC 9580 §A.2: hash input, digest, r and s of the sample signature; it verifies, and fails on other data |
| `keygen-reproducible` | `Test/Unit/KeyGen.lean` | The fixture key `lean-chat/bob.*` is regenerated byte for byte from its fixed secrets |
| `keygen-vs-gpg` | `Test/Unit/KeyGen.lean` | gpg imported our public and secret keys: all signatures good (`--check-sigs`), its packet listings of both files equal ours, fingerprints and `--fingerprint` listing equal ours, and a signature gpg made with our imported secret key verifies |
| `keygen-structure` | `Test/Unit/KeyGen.lean` | Self-signatures, usage flags, preferences (AES-256; SHA-256, SHA-512; no compression; MDC), KDF parameters, scalar clamping, reading the secret key file back, the lean-chat fingerprint |
| `secret-key-reject` | `Test/Unit/KeyGen.lean` | Passphrase-protected keys, checksum mismatches, secrets that don't match the public key, trailing bytes, public key packets in a secret key |
| `keygen-random` | `Test/Unit/KeyGen.lean` | Keys from the OS CSPRNG: distinct, self-signatures good, secrets consistent, readable back |
| `signed-vs-gpg` | `Test/Unit/SignedMessage.lean` | Our signed message is regenerated byte for byte; gpg reported it as a good signature by Bob with the notation `protocol@lean-chat=v1` (non-critical); gpg's `--list-packets` of our message and of gpg's signed messages (binary, text mode, streamed) equal ours |
| `signed-verify` | `Test/Unit/SignedMessage.lean` | Ours verifies as a chat message; gpg's (Bob's binary, text-mode and streamed with partial lengths, and Alice's) verify as signed messages, give the right data, and are reported as untagged (the text-mode one as not binary, Stage 48); compressed messages are refused |
| `signing-domain` | `Test/Protocol/Signing.lean` | Stage 48 (red-team F3, F7). A plain signature verifies, carries neither tag, fails check 3; the report's attack (Alice signs a "challenge" that is an envelope to Bob) is refused by Bob at check 3; `--chat-tag`'s guard refuses an envelope, data starting with `LCv2` or `LCr1`, a notice's data, and tags other data, which Bob refuses as not an envelope; a chat message with a text signature (0x01) and the chat tag is refused as not binary, as is gpg's text-mode fixture, and a rotation check refuses one; a message whose session key is for AES-128 is refused, the same with AES-256 accepted; `freshId` gives 16 fresh bytes; in process, `dev pgp-sign` signs without a tag, `--chat-tag` tags text and refuses an envelope file (nothing written), `dev seal --chat-tag` refuses an envelope and `dev seal` of one is refused by Bob, `dev compose` makes a message Bob accepts |
| `signed-reject` | `Test/Unit/SignedMessage.lean` | Changed data; one-pass packets that disagree with the signature (key ID, hash, type, nesting); other packet sequences; malformed one-pass and literal packets; the tag only in the unhashed area. Changed literal metadata still verifies, because it is not signed |
| `enc-vs-gpg` | `Test/Unit/Encrypted.lean` | Our encrypted message is regenerated byte for byte (fixed randomness); gpg decrypted it to exactly the input (AES-256, SEIPDv1, good MDC); gpg's `--list-packets` of every encrypted fixture equals ours |
| `enc-decrypt` | `Test/Unit/Encrypted.lean` | We decrypt gpg's messages to Bob: plain, streamed in partial chunks, hidden recipient, two recipients, gpg's defaults (it honours Bob's no-compression preference), signed and encrypted (the signature inside verifies); compressed content and messages to other keys are refused |
| `enc-reject` | `Test/Unit/Encrypted.lean` | Missing packets, data without integrity protection (SED), AEAD, password encryption, SEIPD version 2, truncation, PKESK version 6, another key, the signing key, a wrong session key; all single-bit changes of our message: only one is accepted, the top bit of the ephemeral key, which X25519 ignores, and it leaves the plaintext unchanged |
| `enc-roundtrip` | `Test/Unit/Encrypted.lean` | Encrypt, serialize, parse, decrypt at sizes 0–39 and up to 70 000 bytes; fresh keys (and nobody else can decrypt); PKESK encoding; session key blocks (checksum, cipher, length) |
| `message-vs-gpg` | `Test/Unit/Message.lean` | Dana's key and our sealed message (Dana to Bob) regenerated byte for byte; gpg opened it (good MDC, good signature by Dana, the lean-chat notation); listings equal gpg's; Bob opens ours as a chat message from Dana; Dana opens gpg's (good signature by Bob, untagged) |
| `message-grammar` | `Test/Unit/Message.lean` | The outer grammar accepts gpg's encrypted messages (legacy headers, partial lengths, two recipients, hidden recipient) and refuses missing packets, SED, AEAD, password encryption, marker packets, trailing packets or bytes, compression outside, SEIPD version 2, a non-profile session key; the inner grammar refuses unsigned data, compression, extra packets, trailing bytes, two signatures, nothing |
| `message-roundtrip` | `Test/Unit/Message.lean` | Seal, serialize, parse, open, verify at many sizes up to 70 000 bytes; fresh keys in both roles; the wrong recipient (including the sender) cannot open, the wrong sender does not verify; distinct messages have distinct encodings |
| `envelope` | `Test/Unit/Replay.lean` | The chat envelope (version 2, with `seq`): fixture regenerated byte for byte; wrong magic (a version 1 envelope), trailing bytes, truncation, a body length that does not match, a body that is not UTF-8; roundtrips (empty, multi-byte UTF-8, long) |
| `replay-cross-context` | `Test/Unit/Replay.lean` | gpg signed and encrypted a valid envelope from Dana to Bob without the chat tag: it decrypts, Dana's signature verifies, the envelope names Dana and Bob, and it is rejected (check 3). gpg's signature with the tag patched into its unhashed area (critical or not) is rejected too; the same envelope sealed by lean-chat is accepted |
| `mutation` | `Test/Unit/Mutation.lean` | Every single-bit change, truncation and `00`/`FF` byte replacement (11 058 in all) of our sealed message, gpg's sealed message, our encrypted message and our signed message: refused, or accepted with an unchanged outcome (only the ignored X25519 top bit for the encrypted ones; the literal date and the unhashed area for the signed one), never a different message. Every truncation is refused |
| `fuzz` | `Test/Unit/Mutation.lean` | 600 hostile inputs each (noise, corrupted, truncated with random tails) for the packet, key, signature, secret-key, literal, one-pass, PKESK, envelope, subpacket, signed-message, message and session-key parsers, opening, and armor: nothing throws, accepted inputs re-encode to themselves, opened messages are the original, armor never yields changed data |
| `signed-roundtrip` | `Test/Unit/SignedMessage.lean` | Sign, read back, verify at sizes 0–39 and across the packet length boundaries up to 70 000 bytes; an encryption subkey cannot sign; all single-bit changes of our message: every accepted one lies in the literal date or the unhashed area and leaves the data, hashed area and signature value unchanged |
| `sigs-sign` | `Test/Unit/Signature.lean` | Our signatures (SHA-256, SHA-512) verify and roundtrip; only the hashed area counts (moving the tag to the unhashed area drops it, unhashed additions are not signed); critical unknown subpackets, missing creation times and non-canonical lengths are rejected; subpacket length boundaries; notations |
| `keycheck` | `Test/Client/Offline.lean` | Which keys may be pinned or sealed to: lean-chat's and gpg's are usable; expired keys (as `keygen` writes them), expired self-signatures and expired encryption subkeys are refused, a renewed self-signature counts; broken, third-party and direct-key signatures, a primary key that may not sign, no encryption subkey and an encryption key as primary are refused |
| `client-state` | `Test/Client/Offline.lean` | The pure `accept`: a delivery, a replay (state unchanged), `acceptAll` keeps the invariant and the number expected next; out of order (Stage 31): messages 3 and 2 held (3 held once only, the report says message 1 is missing), message 1 delivered and then 2 and 3 released in order; `acceptAll` in any order gives the same inbox; check 7 (Stage 36): a stale message refused, a held message that went stale by its turn not shown and reported rejected as stale (D27, Stage 47), the clock of a delivery recorded; skips (Stage 32): nothing held or no gap means no skip, a gap of one and of two numbers skipped and the held messages shown, a skipped message arriving later is a replay, a skip not at the number expected or covering nothing refused; the sent counters; JSON forms of the sent counters with the outbox, held messages, the inbox (with a skip; multi-byte text) and contacts; the held report names a stream to a former key; a contact whose key does not match its pinned fingerprint is refused on loading; fingerprints as users type them; profile names |
| `offline-chat` | `Test/Client/Offline.lean` | The commands in process, in a temporary home: `keygen` (new, again refused, `--import`, a public key refused), `whoami`, `export-key`, `contact add` (without, with a wrong, with the right fingerprint; the same key twice; a gpg-made key), `list`, `remove`; `seal` and `open`: shown once, then a replay; the sender cannot open it; out of order: message 3 opened first is held (message 2 missing), message 2 then shows both in order, message 3 again is a replay; `skip` with nothing held refused, message 5 held then shown by `skip` (message 4 skipped), message 4 arriving later a replay; the counters on disk; an unknown contact, a removed contact; usage errors |
| `fault-injection` | `Test/Client/Offline.lean` | A crash at each of six steps of saving the state (writing, before and after renaming, for the inbox and the held messages): the profile loads and is consistent, the number expected is the inbox's, opening it again is a replay if it reached the inbox and a first delivery if not, and in the end it is in the inbox exactly once |
| `archive` | `Test/Client/Offline.lean` | Archiving the inbox (Stage 35): the pure `State.archive` (counters unchanged, invariant kept, a replay of an archived message refused, the next number accepted; everything archived; `olderThan`; an inbox not starting at its archived number refused); `archive --keep 1` and `--days 0` in a profile (`archive.jsonl` holds the older messages, the counter survives on disk); `--keep` with `--days` a usage error; 2001 entries archived to 1000 when saved, the counters unchanged after reloading |
| `profile-lock` | `Test/Client/Offline.lean` | While the test holds a profile's lock, a second lock in process and a second `lean-chat open` process are refused (and show nothing); once it is released, the process opens the message; a further one reports a replay |
| `server-api` | `Test/Server/Api.lean` | The pure `Server.route`: registration (taken and invalid names, a key already registered under another name, non-keys, unusable keys, malformed JSON), lookup (the key reads back), posting (ids per mailbox, upper-case fingerprints, non-messages, other armor kinds, short fingerprints, a key nobody registered, the size limit), reading signed by the mailbox key (order, `after`, `limit`, `next`, invalid parameters; a read message opens in Bob's client), health, 404, 405, malformed targets. Stage 49 (red-team F4): an unsigned `GET` (401, asking to upgrade), a read with no access signature, with Alice's signature for Bob's mailbox, with a signature for another action, a nonce never issued, an expired challenge, a changed byte, a used challenge, another mailbox's challenge: refused; at most 8 open challenges (expired ones not counted); an access signature is not a chat message nor a rotation notice, verifies under the mailbox key only, and a chat-tagged signature over an access statement is not one; the statement reads back, a read naming an upto is refused; a full mailbox refuses posts (507) and keeps every message, other mailboxes unaffected; a delete signed by another key is refused, one by the owner removes up to its `upto`, ids are not reused, a delete whose signature names another `upto` is refused. Stage 55 (red-team round 2, S3): the statement is 93 bytes and ends with the server's audience; an `LCa1` statement is refused, asking to upgrade; a read Bob signed for another server: 401, naming this server's URL; signed for this one: 200; a server listing other URLs refuses it; canonical URLs (case, default port, trailing slash, query); a loopback server's URLs (its address and `localhost`), `--public-url`'s; `Config.check` (plain HTTP on loopback only, `0.0.0.0` needs `--public-url`); the client's URL rule on seven URLs |
| `server-http` | `Test/Server/Api.lean` | The handler behind `Std.Http.Server`'s HTTP/1.1 parser over an in-memory connection: status lines and JSON, state shared between connections, malformed JSON, a body over the limit (413), 404, 405, two requests on one keep-alive connection, garbage instead of HTTP |
| `server-process` | `Test/Server/Api.lean` | `lean-chat-server serve --port 0` as its own process: it announces the port the OS chose; health, registration and lookup over real TCP. Stage 50: with `--max-registrations 1`, a second registration is refused (429); with `--max-challenges 2`, a third open challenge (429); `--max-challenges 0` and `--max-mailbox-bytes lots` refused with the usage (exit 2) |
| `server-store` | `Test/Server/Store.lean` | The server's log: the events a run of requests makes (refusals and reads make none) rebuild its state; the log reads back through JSON; a torn last line dropped, a damaged line refused with its number, unknown events and non-JSON refused, blank lines skipped; compaction rebuilds the same state, with each mailbox's next id (Stage 49: the mailbox at its cap refused the fourth post; an emptied mailbox keeps its next id through compaction); challenges and reads are not written, deletes and next ids are and read back. On disk through the HTTP handler: loading the directory again brings back users and mailboxes and ids continue; an unsigned read is refused (401); a torn last line dropped and the log rewritten; a smaller cap at the next start drops nothing; a damaged log stops the server |
| `server-resources` | `Test/Server/Resources.lean` | Stage 50, red-team F4c. Bytes per mailbox (pure): two messages fit, a third that would go over is refused (507, saying so), another mailbox is not affected, a message larger than the whole budget is refused by an empty mailbox, a delete makes room. Registrations per address (pure): the third from one address in the window refused (429, saying why), another address and the same one after the window accepted; refused registrations (a taken name, a registered key, an invalid name) do not count; the log holds no address, and a state replayed from it no counts. `prepare` answers health, a bad target, a wrong method and an unknown endpoint itself; a post is left to `commit`. The lock, in this process: while another task holds it, a 100 KB post is read and checked and health is answered, and the post is stored once the lock is free; while a post waits between `prepare` and `commit`, a challenge and a registration are answered. Over TCP, registrations are counted by `127.0.0.1`, and at the limit refused (429) |
| `mailbox-access` | `Test/Server/Access.lean` | Stage 49, the report's F4 reproductions against the server in this process (mailboxes of 3): Carol floods Bob's mailbox after Alice's message: the third post is refused (507), Alice's message is not evicted and Bob's `inbox` shows it, the junk rejected; his `inbox` deleted what it saved, so posts are accepted again; with his mailbox full again, Alice's `send` keeps her message in the outbox and says why, her `inbox` still works, and once Bob has read his mailbox her next `inbox` sends it and Bob gets it; an unsigned `GET` of Bob's mailbox is refused (401); ids are per mailbox. Stage 55: a server with `--public-url https://chat.example/lc`, read at 127.0.0.1, refuses (401) naming that URL |
| `url` | `Test/Net/HttpClient.lean` | Server URLs: hosts, ports, paths and queries, case; refused: other schemes, no host, user names, IPv6 literals, bad ports, spaces, fragments, non-ASCII; rendering (default ports omitted); API paths under a base path; IPv4 addresses |
| `http-client` | `Test/Net/HttpClient.lean` | The pure exchange: the GET and POST bytes (request line, `Host`, `Connection`, `User-Agent`, `Content-Length`); reserved and invalid headers, invalid methods refused. Responses whole and byte by byte, chunked (whole and in pieces), read to the end of the stream, after an interim `100`, `204`, empty; refused: truncated, nothing, not HTTP, two lengths; over the size limit by declared length, by chunks and to the end of the stream (the body kept stays within the limit), exactly the limit accepted |
| `http-client-tcp` | `Test/Net/HttpClient.lean` | Over sockets: `Client.Remote` against the Stage 16 server in this process (health, register, a taken name with its status, lookup, unknown and invalid names, post, fetch with paging, a refused post, a base URL); fake servers that never answer (timed out on time), answer slowly in chunked pieces, hang up mid-body, or send too much; nothing listening; `https://` without a pin or CA refused |
| `http-client-process` | `Test/Net/HttpClient.lean` | `lean-chat dev http-get`/`http-post` as processes against `lean-chat-server`: health, a 404 with `-i` (exit 1), registering a key, `-o`, a bad URL, a missing URL (exit 2) |
| `tls-credentials` | `Test/Net/Tls.lean` | PEM and DER reading on the fixtures of `scripts/gen-tls-fixtures.sh`: P-256 in PKCS #8 and SEC1 (the same scalar), P-384, a chain of two with an RSA issuer, CRLF line endings; refused with their reasons: a key that is not the certificate's, another curve, RSA, encrypted, no certificate, no key, an unclosed block, bad base64; every truncation of a certificate refused, every changed byte of a key handled |
| `tls-pins` | `Test/Net/Tls.lean` | Pins against openssl's (`*.pin` fixtures): of P-256, P-384 and RSA certificates; an RSA key re-encoded as `SubjectPublicKeyInfo` is the certificate's, byte for byte; parsing pins (`sha256//` base64, hex, several; refused: empty, not base64, not 32 bytes, short hex, another hash); BearSSL's date |
| `tls-engine` | `Test/Net/Tls.lean` | Two BearSSL engines connected in memory: the handshake, data both ways (also 100 KB), `close_notify` closing both cleanly. Pins: the key the client captured re-encodes to the certificate's `SubjectPublicKeyInfo` (P-256, P-384) and passes its pin; another pin fails, saying why. Trust anchors: the self-signed certificate and a chain with an RSA CA accepted for `localhost`; refused for another name, another anchor, a date after or before the validity. A record changed in transit fails at the receiver (bad MAC), nothing delivered; engines refused for an empty chain, a short seed, an unknown curve, an anchor that is not a certificate |
| `tls-server` | `Test/Net/Tls.lean` | The lean-chat server over TLS in this process, reached by `Net.Tls` clients over TCP: health and a clean close, registration, a 100 KB request, a response of more than 16 KB, five clients at once, another pin (no data either way, the reason given), the certificate as trust anchor; the server counts a registration over TLS by the client's address (Stage 50). The HTTPS client through `Client.Remote`: with the pin; with the CA at `https://localhost`; refused: another pin (with the TLS reason), the CA with an IP address as name, no pin or CA (before connecting); a plain HTTP client gets no answer |
| `tls-process` | `Test/Net/Tls.lean` | `lean-chat-server serve --tls-cert --tls-key` as a process: it announces `https://` and its pin (openssl's); `lean-chat dev http-get --server-pin` (and refused with another pin); `dev tls-pin`; curl with `--cacert` (and refused trusting another certificate) and with `--pinnedpubkey` given the server's pin (skipped without curl); `--tls-cert` alone, a key that is not the certificate's, a missing key file |
| `online-chat` | `Test/Client/Online.lean` | The online commands in process, against the Stage 16 server in this process: `register` (no server refused; the server remembered; again: already registered; a name taken by another key, an invalid name refused); `contact fetch` (no fingerprint: shown, nothing pinned, the server's fingerprint not suggested; a wrong one refused; the right one; again refused; at a terminal (D25, Stage 46) the user ID quoted and before the fingerprint, which is shown last; `no` and `yes` pin nothing, the fingerprint's last group pins; an unknown name); `send` (words, standard input, a non-contact refused); `inbox` (both messages in order, then none new); a message delivered again by the server: a replay, not shown; a message from someone not pinned: rejected; the cursor lost: everything rejected, nothing shown twice, the inbox on disk unchanged; paging two per page; the server down; usage errors |
| `online-process` | `Test/Client/Online.lean` | The Stage 18 demo as processes: `lean-chat-server serve` and two `lean-chat` profiles: keygen, register, `contact fetch` (refused without a fingerprint and no terminal; pinned with it), send, inbox, reply, nothing new |
| `chat-display` | `Test/Client/Chat.lean` | Showing untrusted text: line breaks (LF, CRLF) split, a lone CR, ESC, DEL, C1 controls and Unicode bidirectional controls escaped, tabs and other Unicode kept; a multi-line message indented under its heading; a message from another contact marked; the date shown for another day; parsing typed lines (messages kept verbatim, CRLF, blank lines, `/quit`, `/exit`, `/help`, `/who`, `//`, unknown commands) |
| `red-team` | `Test/RedTeam.lean` | Stage 52: the red-team report's reproductions, each named by its finding, now failing for the attacker (`docs/RED_TEAM.md`). F1: a revocation's reason, a server's refusal, a user ID and `explainRejection` of an armor error that echoes its input, with CR LF, a fake message heading, C0 and C1 controls and a bidi override: each prints as one line, nothing unsafe, not like a message; `yes` does not pin. F2.3: a message held for B is not retried with B' (nor dropped), and is delivered after B's missing one; one stale by its turn is reported. F3: Alice signs a "challenge" that is a crafted envelope with `dev pgp-sign`; sealed to Bob, refused (check 3); `--chat-tag` refuses it. F4c: registrations from one address limited. F5: a stolen retired key's notice suspends Alice, before or after her genuine one. F7a: the randomness rule holds on `LeanChat`; F7b: a text signature refused; F7c: an AES-128 session key refused. Round 2, S1: the red team's run is real: Bob's client accepts, at the start of a run, a message Alice composed but never sent (the Lean side: `noForgery_excludes_forgery`). Round 2, S2: what Alice's client puts on the network for Bob does not hold the plaintext, and is sealed for Bob alone (Carol's key does not open it, Bob's does). Round 2, S3, on two server states: a hostile S1 relays S2's challenge; Bob's read and delete, signed for S1, are refused by S2, and the message stays; the same read signed for S2 is accepted; the cursor after a page of ids 4 and 5 claiming `next = 10^9` is 5. Round 2, S4: after Alice rotates, Bob's contacts and the run's pins differ as lists and agree by lookup; after a suspension and a re-pin, the chain of Bob's pin of her key is empty. Round 2, S5b: a contact name and a server's error holding U+2028, U+200B, U+FEFF and a tag character print on one line, each escaped |
| `red-team-live` | `Test/RedTeam.lean` | Stage 52, the report's live reproductions, against servers in this process. F1: a server answering everything with a fake message: `inbox` fails, no line starts like a message. With an honest server keeping its log, mailboxes of 3: F2, the report's commands (two messages, Bob reads, rotates, two more): all shown, none a replay. F4a: Carol's flood refused once full (201, 201, 507), Alice's message shown. F4b: an unsigned read 401; Alice's mailbox numbers from 1. F4d: Mallory holds the name `dave`: typing `yes` pins nothing, Dave's real fingerprint is refused. F5: a rotation not published, then `rotate`: refused, `--republish` publishes, Bob moves. F6: `keygen` warns; Alice revokes; she cannot rotate, nor register the name with a new key; the operator stops the server, runs `rebind`, restarts it; the name is her new key's, Bob re-pins it and reads her message. Round 2, S3, the report's proxy: Bob, registered on an honest server and on a hostile one with the same key, reads the hostile one, which hands out the honest server's challenges and claims `next = 10^9`; his client signs a read and a delete, the delete up to the one id he received; replayed to the honest server, both are refused (401, another server), and he then reads his message there. D41: the client, and the HTTP client itself, refuse plain `http://` to a host that is not loopback; the server refuses to serve plain HTTP on such an address |
| `safe-output` | `Test/Client/SafeOutput.lean` | Stage 46 (red-team F1): `clean`, `quote` (quotes, backslashes, line breaks escaped), `guard` (a heading, a chat line, indented text get `! `; `Fromage` does not); a revocation's reason, a server's refusal and a user ID holding a line break, a fake heading and an escape sequence stay on one quoted, safe line; hostile notes and documents among events: every line safe, the only lines that start like a message are the message's; the fingerprint's last group (any case matches; `yes` and nothing do not). Stage 57 (red-team round 2, S5b): both ends of every range of `formatRanges` escaped, the code points just outside not; the report's examples (U+2028, U+2029, U+200B–U+200D, U+2060, U+FEFF, U+FFF9–U+FFFB, tag characters, the soft hyphen) escaped; letters, CJK, an emoji, a variation selector, a hair space, U+2065 and U+E0080 not; `\x`, `\u` and `\U` escapes; a zero-width space in a quote; a line separator in a message is escaped, not a line break |
| `safe-output-server` | `Test/Client/SafeOutput.lean` | The report's confirmation, against the evil server: a key whose user ID holds a fake message (`contact fetch`); the server refusing every request with one (`inbox`, `send`, a `chat` session); junk with one injected in the mailbox; a contact's revocation whose reason holds one. In everything printed: the server's or the key's text quoted on one line, no control character, and the only lines that start like a message are the genuine message's |
| `chat` | `Test/Client/Chat.lean` | `chatSession` in process with scripted input, against the evil server (honest unless told otherwise): alice and bob in two sessions at once, taking turns; `/who`, `/help`, `//`, an unknown command (not sent); each message shown once and on disk once. During bob's session: `inbox` and a second session on his profile refused (the lock); not a message, a replay of alice's first message, a tampered message: reported with their reasons on the error stream, not shown; carol's message shown as not in this chat; a message forged to look like a line from carol, with an escape sequence: indented and escaped, no control character printed; after the tampered message, alice's next one held (reported), shown after `/skip` with the gap reported; `/skip` again: nothing held. A server refusing mailbox reads: reported once while it lasts, its recovery reported, the message sent meanwhile shown once. No server: "not sent". An unknown contact, usage errors, `--interval 0`; the command reading standard input to its end |
| `e2e` | `Test/E2E/Scenarios.lean` | `lean-chat` processes (alice, bob, carol: keygen, register, pin each other) against a `lean-chat-server --data` process: messages between all three, each shown once; forwarding (bob encrypts alice's signed message again to carol): rejected by check 5, not shown; the server restarted on the same port and data: a message sent before is delivered, ids continue, users still registered; two `inbox` processes on one profile at once, three rounds: each message shown by exactly one, the other finds nothing or is refused (profile in use; the count is printed); bob's inbox on disk: every message once, in order |
| `e2e-evil` | `Test/E2E/Scenarios.lean`, `Test/E2E/Evil.lean` | The same clients against an evil server (the real handler with a hostile mailbox read, test-only; since Stage 49 it also issues challenges it never checks and keeps what it is asked to delete): a tampered byte (check 1); injected non-message, message from mallory, mallory signing as alice, alice's message to carol: all rejected with their reasons, none shown; after the tampered message, the next one held (twice in a page: held once), the missing number reported; the whole mailbox again to a new process: the genuine copy of the tampered message is delivered and releases the held one, in alice's order, everything else rejected; a new message among old ones is shown once; a page served last message first: shown in the order written; the outbox: `send` with the server unreachable keeps the message, the next `inbox` posts it once, bob receives it once; a server dropping the first of three messages: the other two held and reported, `skip` shows them in order, `skip` again refused; a month-old message of alice's delivered by the server: refused as stale, her next one held, shown by `skip`; a server that never advances: `inbox` stops; bob's inbox on disk in alice's order. Every client run has a time limit |
| `e2e-chat` | `Test/E2E/Scenarios.lean` | Two `lean-chat chat` processes (alice and bob) through a `lean-chat-server` process, typing on their standard input: lines both ways, `/who`; `inbox` on bob's profile refused while his session runs; `/quit` ends both with exit 0; each message shown once, both inboxes on disk; afterwards `inbox` finds nothing new |
| `e2e-https` | `Test/E2E/Scenarios.lean` | The chat over HTTPS with processes: `lean-chat-server --tls-cert --tls-key --data`; the pin it announces is openssl's; alice registers with the pin, bob with the certificate as CA at `https://localhost`; refused: no pin or CA, another pin (nothing registered), a pin for an `http://` server, another pin given later; pinning each other, messages both ways; `server.json` keeps the pin and the CA file |
| `protocol-honest` | `Test/Protocol/Attacks.lean` | `Protocol.Concrete` (the core over OpenPGP): Alice to Bob and back, accepted with exactly the envelope composed; several contacts, empty and long messages; the wire message is a profile message carrying Alice's tagged signature; composing refuses an invalid envelope. Every test key meets the hypotheses of `Concrete.receive_compose`; the other hypotheses of the witness `assumptions_satisfiable` hold too (two different fingerprints, and the notice Alice's key makes naming the next one verifies, naming both). The message's bytes (`compose_bytes`, Stage 54): one PKESK, made for Bob's encryption subkey; the plaintext does not occur in them |
| `protocol-attacks` | `Test/Protocol/Attacks.lean` | Each attack rejected by its check (§2.2), with the reason printed: tampering, truncation and garbage (1); the wrong recipient (1); an unknown sender, Mallory signing as Alice, a signed non-envelope (2); no chat tag, the tag only in the unhashed area, gpg's signed envelope (3); Mallory's key pinned under Alice's fingerprint (4); Bob forwarding Alice's message to Carol (5); replays in the same session, re-encrypted, and an old number newly signed, and a number ahead of the one expected (`early`, checks 1–5 still holding) (6); received more than 30 days after signing, or signed more than 5 minutes ahead of the receiver's clock (7), and the two limits accepted. Controls: Alice's next number, and another sender's first number, are accepted; the counters' JSON form |
| `model-symbolic` | `Test/Model/Symbolic.lean` | The same `Core.compose`/`Core.receive` at the symbolic instance (Stage 25): an honest message accepted as composed; as terms, each attack refused by its check: another session key on the body, sealed to Carol (1); an unknown sender, Mallory signing as Alice, a signed non-envelope (2); a signature made outside chat (3); Alice pinned to Mallory's key (4); forwarded to Carol (5); a replay, also with the counters read from a trace, and a number ahead (`early`) (6); Alice's next number accepted; after a skip, the next number accepted and the skipped one refused; without check 6, Alice's second message accepted first while the real receive finds it early, and the sequences sent and delivered in the reordering trace; check 7: stale and from the future refused, exactly 30 days accepted, a stale early message refused rather than held. The weakened receivers of `Model.Attacks` accept the three attack messages (forwarded, signed outside chat, delivered again), and the real receive refuses the second copy (6); the honest trace prints in paper notation |
| `simulation-abstract` | `Test/Model/Abstraction.lean` | The abstraction of a run (Stage 38, `Security.Abstraction`), on a real nine-event run: Alice sends Bob a message, Bob accepts it; the attacker, holding Mallory's key, sends Bob a message with the same id and body, Bob accepts it; Bob skips; Alice's key signs outside lean-chat; Alice sends again. The abstraction observes the run's events (`obs_abstract`); Alice's message is delivered with her send's indices, Mallory's with fresh indices of its own step, `gen`ed just before, and both texts concretize to the same bytes (D15); in every prefix every index is below the prefix's length (`used_abstract_below`); counters agree (`nextIn_abstract`, `sentCount_abstract`); Alice's bytes read at Bob's step, and again later, as the term of her send (her session key found by `sendKeyAt`), and Mallory's with their step's indices (`readingAt`); Alice's envelope re-encrypted to Bob reads with her nonce and text and a fresh session key (Stage 40); each `sent` event occurs once and is followed by its bytes; `wire` adds nothing, `outside` an oracle signature. The abstraction prints with agents by name |
| `revocation` | `Test/Unit/Revocation.lean` | Key revocations (Stage 41, `OpenPGP.Revocation`). Bob's key revokes itself: the revocation verifies, with its reason read back (superseded is not compromise, compromised is); tampered, under Alice's key, or a chat signature in its place, it does not. The certificate reads back armored and binary; two packets are refused. Bob's key with the revocation added: `KeyBlock.revocations` finds it and `checkKey` names it; Alice's revocation in Bob's key block revokes nothing. gpg (`Test/Fixtures/revocation/`): Dana's key revoked and exported by gpg (`checkKey`: revoked for compromise, with gpg's description); the revocation alone, binary, verifies under Dana's key; the certificate gpg wrote ahead for its own key Greg (text, `:` before `BEGIN`) verifies under Greg's key, not Dana's, and gives no reason, which counts as compromise; Greg's key itself is usable |
| `rotation` | `Test/Unit/Revocation.lean` | Rotation notices (Stage 41, `Protocol.Rotation`). Alice's notice naming Carol's key verifies, with both fingerprints; checked against Mallory's key as the successor, under Mallory's key as the old one, or with its data changed to name Mallory, it is refused. The data decodes strictly (wrong magic, one byte short). Domain separation: the notice fails check 3; a chat message with a notice's data is not a notice; a signature with both tags is not a notice |
| `model-rotation` | `Test/Model/Rotation.lean` | Rotation in the model (Stage 43, `Model.Rotation`), on terms: the notice prints in paper notation; it is no chat signature and no `oracle` signature (`other` tags), whatever is signed; sealed as a chat message, the symbolic receiver refuses it at check 2 (not an envelope), and a rotation-tagged signature on an envelope at check 3; the honest rotation trace prints |
| `simulation-pins` | `Test/Model/Abstraction.lean` | Pins in the run (Stage 44), on a real run: Alice sends; she rotates (`rotateTo`) and Bob adopts (the notice verifies under his pin); afterwards her old key is not pinned and a message from it is refused at check 2 (`no_delivery_after_unpin`), her new key is and its first message (number 0) is delivered; every pin is the deployment's key of its fingerprint (`pins_genuine`); Bob unpins Mallory, whose message is then refused at check 2. `obs_abstract` with rotations and adoptions observed; the rotation is the notice term in the abstraction, the adoption the symbolic `adopted`, the unpin nothing |
| `contacts-exec` | `Test/Model/Contacts.lean` | Stage 56 (red-team round 2, S4): Bob's profile through every contact operation, with the client's own functions, the run extended by the steps `Security.Contacts` says each is; after each, the contacts and the run's pins agree by lookup on every key of the deployment. `contact add` (one `pinned` event; a key already pinned refused); Alice's rotation (one `adopted` event, whose premise holds: the notice verifies under Bob's pin; the contacts and pins then differ as lists and agree by lookup); a revocation for compromise of her first key (only `unpinned` events; her current key no longer pinned); `contact remove` then `contact add` of her current key (unpin, then pin; the chain of Bob's pin of her key was her first key, then is empty); Bob's own rotation (his new key has his pins, his old key keeps them); a contact removed afterwards, unpinned for both of his keys |
| `contacts-update` | `Test/Client/Rotation.lean` | Contacts as they change (Stage 42, `Client.Contacts`, pure). Alice's rotation moves her contact to the new key (the old one no longer pinned, kept as a former key with the notice); again: stale; a notice about a key nobody pinned: unknown; to a key pinned for another contact, or from a revoked key: refused. A revocation of her key: no longer pinned, and the contact says why; a revocation of nobody's key: refused. D23: the key she rotated from revoked as compromised suspends her new key, as superseded does not. A message from her old key after the rotation: refused at check 2, with the reason (`explainRejection`). Update files: a notice file, a certificate, a revoked key (applied). Contacts JSON version 2 keeps every field; version 1 still reads |
| `server-rotation` | `Test/Client/Rotation.lean` | The server's rotation and revocation endpoints (pure `Server.route`): a notice signed by Mallory (400), to a key already registered (409), Alice's own (201; the name holds the new key; the old key's mailbox stays open); revocations of her old key (201), again (409), Mallory's (400), her new key (201); a rotation from the revoked key (409). `lookup` serves one notice and two revocations; the log compacted and replayed gives the same lookup |
| `rotation-cli` | `Test/Client/Rotation.lean` | The commands, offline (temporary home): `keygen` writes `revocation.asc`, which revokes the key; Alice rotates (the old key kept under `former/`), Bob imports the notice (`contact list`: pinned by rotation); her next message, numbered from 0 again, is accepted; one sealed with her old key before is refused with the reason. Alice revokes: she cannot send; Bob imports it: he cannot send to her, `contact list` says NOT USED; a revoked key cannot rotate |
| `rotation-online` | `Test/Client/Rotation.lean` | Against the server in this process: Alice rotates and the notice is published; her `inbox` reads her former key's mailbox (Bob's message to her old key); Bob's `inbox` moves her contact and delivers her message from the new key; Alice revokes and it is published; Bob's `send` finds the revocation and refuses |
| `rotation-conflict` | `Test/Client/RotationHygiene.lean` | Stage 51, red-team F5, D31 (`Client.applyRotation`, pure). Mallory, with Alice's stolen old key, names her own key: after Alice's genuine notice, a conflict that suspends Alice (saying the key named two successors); adopted first, then Alice's genuine notice: a conflict, and Mallory's key is no longer used. The same notice again: stale. A notice claiming Alice's old key but signed by Mallory's: nothing. A contact pinned out of band since that key: told, still used. An update file with a conflicting notice: applied |
| `server-rebind` | `Test/Client/RotationHygiene.lean` | Stage 51, red-team F6, D32. A leaked certificate (no reason) locks Alice's name: rotation and registration refused (409). `Server.rebind` binds it to her new key; the old key's revocation is still served; she can rotate from the new key; the log keeps it. Refused: a key already registered, an unknown name, a revoked key. `lean-chat-server rebind` on a data directory: done (saying contacts must check the key), the next start serves the key; again: exit 1; no `--data` or no key file: exit 2 |
| `rotation-republish` | `Test/Client/RotationHygiene.lean` | Stage 51, red-team F5, D31, against the server in this process. `keygen` says what its certificate locks. A rotation whose publication fails (a dead server): kept, with a hint naming `rotate --republish`; `rotate` then refuses; `--republish` publishes it (the server holds the new key, Bob moves); again: nothing to do. Two rotations whose notices are lost: `--republish` signs both again from the key the server holds; Bob follows both in one `inbox` and accepts Alice's message from her newest key. Former keys: none expires within 30 days, all three after (with a notice), not one rotated with `--keep-former`, none while a notice is pending. `revoke`'s retry hint |
| `streams` | `Test/Client/Streams.lean` | Stage 47 (red-team F2, D26, D27), pure. Bob reads with key B and rotates to B'; Alice's messages to B' numbered from 0 again are delivered, not replays; the two streams interleaved are each delivered in order, with a counter each; a message to B read with B' is refused and changes nothing. A message held for B is not retried when B' reaches its number, nor by `release` with B', and B's next message releases it. A skip is per stream (with B: no gap; with B': the gap, B's counter unchanged). A held message B' cannot open, and one stale by its turn: reported rejected, with the reason; `release_accounted` checked on three runs. Inbox version 3 round-trips with per-stream archived counters; an unknown version refused; a version-2 inbox (counters per sender, a skip without `toFpr`) placed into its stream, with the invariant; a version-2 skip fitting two streams, or none, refused; a held message without `toFpr` placed with the key that opens it, else the current key |
| `streams-online` | `Test/Client/Streams.lean` | The report's live reproduction of F2, against the server in this process: Alice sends Bob two messages and he reads them; a third is in flight to his old key; Bob rotates; Alice's `send` adopts the rotation and sends two more (numbered 1 and 2 again, to his new key). Bob's `inbox` shows all three new messages and calls nothing a replay or rejected; his counters for Alice are 3 at the old key and 2 at the new; `inbox.jsonl` is version 3 |
| `simulation-read` | `Test/Model/Reading.lean` | Messages read as terms (Stage 37, `Security.Reading`), on real messages. An honest message from Alice to Bob reads as exactly what `Core.compose Symbolic` composes, with the session key Alice chose (`compose_read`); the client accepts it, and the symbolic receiver accepts its reading with the read envelope (`receive_read`). Messages the client refuses are refused by the same check when read, or do not read: a message to Carol and a tampered one do not decrypt (1); Alice's signed envelope forwarded to Carol (5); a signature without the chat tag reads with `tag (other 0)` (3); a number ahead, and a replay (6). `fprOf (agentOf f) = f` on the test keys, and distinct keys are distinct agents |

Proofs checked by `lake build` (not runtime tests): `Hex.decode_encode`, `Base64.decode_encode`,
`BigEndian.decode_encode`, `BigEndian.decodeList_encodeList` and `BigEndian.encodeList_decodeList`.
The following hold under the contracts, taken as a hypothesis: `Aes.decryptBlock_encryptBlock`,
`Aes.encryptBlock_decryptBlock`, `X25519.agree` and `Ed25519.verify_sign`.

Stage 5 adds:
- **Unconditional:** `Bytes.ctEqList_iff` and `Bytes.ctEq_iff` (the constant-time comparison is
  equality); `Cfb.decryptList_encryptList`, `Cfb.decrypt_encrypt` and
  `Cfb.openpgpDecrypt_openpgpEncrypt` (CFB decryption inverts encryption for *any* block function, so
  no contract is needed); `KeyWrap.pkcs5Unpad_pkcs5Pad`.
- **Under the contracts:** `Cfb.encryptList_isSome` (encryption never fails), and
  `KeyWrap.unwrapList_wrapList` and `KeyWrap.unwrap_wrap` (unwrapping inverts wrapping).

Stage 6 adds codec proofs, all unconditional: `OpenPGP.newLength_encodeNewLength`,
`OpenPGP.packet_serialize`, `OpenPGP.parsePackets_serializeAll` (parsing a serialized packet sequence
gives it back), `OpenPGP.mpi_encodeMpi` and `OpenPGP.oid_encodeOid`.

Stage 7 adds key proofs, all unconditional: `OpenPGP.parsePublicKey_serialize` (every valid key parses
back from its encoding), `OpenPGP.serialize_of_parsePublicKey` (a parsed key re-encodes to exactly its
input), `OpenPGP.fingerprint_of_parsePublicKey` (so its fingerprint is the fingerprint of the bytes it
was parsed from) and `OpenPGP.serialize_injective`.

Stage 8 adds:
- **Unconditional:** `OpenPGP.subLength_encodeSubLength`, `OpenPGP.parseSubpackets_encodeSubpackets`,
  `OpenPGP.parseSignature_serialize` and `OpenPGP.serialize_of_parseSignature` (a parsed signature
  re-encodes to exactly its input, so the hashed area we hash is the one received);
  `OpenPGP.padLeft_stripZeros`.
- **Under the contracts:** `OpenPGP.verifyCrypto_sign` (a signature made by `sign` passes the
  cryptographic check under the signer's public key).

Stage 9 adds, unconditionally: `OpenPGP.publicKeyBody_prefix`, `OpenPGP.secretKeyBody_serialize` (every
valid secret key encoding reads back), `OpenPGP.serialize_of_parseSecretKey` (a parsed secret key
re-encodes to exactly its input) and `OpenPGP.chatFingerprint_of_parsePublicKey`.

Stage 10 adds:
- **Unconditional:** `OpenPGP.parseLiteral_serialize`, `OpenPGP.serialize_of_parseLiteral`,
  `OpenPGP.parseOnePass_serialize`, `OpenPGP.serialize_of_parseOnePass`,
  `OpenPGP.parseSignedMessage_packets` and `OpenPGP.readSignedMessage_serialize` (every valid signed
  message reads back from its bytes).
- **Under the contracts:** `OpenPGP.verifyChatMessage_signMessage`: a message made by `signMessage` with
  a key's seed passes `verifyChatMessage` under that key. It verifies, its one-pass packet agrees, and it
  carries the chat tag in the hashed area.

Stage 11 adds:
- **Unconditional:** `OpenPGP.parsePkesk_serialize`, `OpenPGP.serialize_of_parsePkesk`,
  `OpenPGP.decodeSessionKey_sessionKeyBlock`.
- **Under the contracts:** `OpenPGP.Seipd.decrypt_encrypt` (only the SHA-1 size is needed);
  `OpenPGP.decryptSessionKey_encryptSessionKey` (the holder of the recipient subkey's secret recovers the
  session key, by X25519 agreement and key-wrap inversion); `OpenPGP.decryptPackets_encryptPackets` (and
  the plaintext, through the MDC check).

Stage 12 adds:
- **Unconditional:** `OpenPGP.parseMessage_serialize` (every valid message parses back from its
  encoding) and `OpenPGP.Message.serialize_injective`; `OpenPGP.parseMessagePackets_packets`.
- **Under the contracts:** `OpenPGP.openMessage_sealMessage`. A sealed message parses back from its
  bytes, the recipient opens it to the signed message, whose data is what was sealed, and which passes
  `verifyChatMessage` under the sender's key. `OpenPGP.decryptPackets_encryptParts` is the
  decryption step.

Stage 13 adds, unconditionally: `Protocol.decode_encode` (every valid envelope decodes from its
encoding), `Protocol.encode_of_decode` (a decoded envelope re-encodes to exactly its input) and
`Protocol.encode_injective`.

Stage 14 adds:
- **Unconditional, for every scheme** (`Protocol.Core`): `Core.receive_eq_ok` (`receive` accepts
  exactly when checks 1–6 hold; the security proofs start from it), with the corollaries
  `Core.receive_not_seen`, `Core.receive_addressed_to_us` and `Core.receive_signed_by_contact`;
  `Core.receive_compose` (if the scheme is `Scheme.Correct` for two keys, the recipient accepts what
  the sender composed, given the sender is pinned and the id unseen). `Concrete.SeenSet.contains_record`
  (a recorded message's id is in the seen-set, so it is never accepted again).
- **Under the contracts:** `Concrete.correct` (the OpenPGP scheme is `Scheme.Correct` for keys as
  lean-chat makes them: a consistent Ed25519 primary key and one consistent ECDH subkey, offered for
  encryption) and so `Concrete.receive_compose`: honest runs are accepted by the code the client runs.

Stage 15 adds, unconditionally: `Client.acceptAll_inv` (from the empty state, the seen-set contains every
delivered message's sender and id) and `Client.acceptAll_nodup` (no sender and id is delivered twice),
from the single steps `Client.accept_inv` and `Client.accept_nodup`; `Client.accept_delivered`,
`Client.accept_seen_mono`.

Stage 16 adds, unconditionally: `Server.fetch_store` (a message stored in a mailbox is in the next
fetch from it, from any earlier id, if the page is large enough).

Stage 17 adds, unconditionally: `Net.Exchange.feed_bounded` (whatever bytes a server sends, the response
body the client holds stays within its limit).

Stage 18 adds `Client.ServerConfig.cursor_setCursor` (the mailbox cursor just saved is the one read
back). `inbox` relies on the Stage 15 results for what matters: every message goes through
`Client.accept`, so nothing is shown twice whatever the server re-delivers.

Stage 19 adds, unconditionally: `Server.route_log` (the state after a request is the replay of the
log with the request's event, so the state is always the replay of the log the server writes),
`Server.keepLast_push` (a capped mailbox keeps the newest message), and `Server.fetch_store` restated
for capped mailboxes. The end-to-end suites check the Stage 15 guarantees against real processes and
a hostile server.

Stage 20 adds no theorem: TLS is outside the security argument (`docs/PLAN.md` §4), and its bindings
have no contracts (`docs/ASSUMPTIONS.md`).

Stage 21 adds no theorem either; its pins are checked against openssl's and curl's.

Stage 22 adds, unconditionally, `Client.displayLines_safe`: no character of a message's text as it
is shown is a control character (line breaks included) or a bidirectional control, so a message
cannot pass for lines of the client's own or drive the terminal. The chat session itself relies on
the Stage 15 results: every message goes through `Client.accept`, under the profile lock.

Stage 23 starts the security proof (`LeanChat/Model/`), all unconditional and checked by `lake
build` and `trust-report` alone: `invKey_invKey`; for `parts`, `analz` and `synth`: increasing,
monotone (`parts_mono`, …), idempotent (`parts_idem`, `analz_idem`, `synth_idem`) and transitive;
`analz_subset_parts`, `parts_analz`, `analz_parts`; the insertion rules `parts_insert_atom`,
`parts_insert_mpair`, `parts_insert_crypt`, `parts_insert_sign`, `analz_insert_atom`,
`analz_insert_key`, `analz_insert_mpair`, `analz_insert_sign`; the `keysFor` rules; and the `synth`
inversion lemmas. Small `example`s at the end of `Model/Closure.lean` show typical use.

Stage 24 completes the closure library (`Model/ClosureLemmas.lean`), also unconditional:
`parts_synth`, `analz_synth`, `analz_synth_union`, `synth_analz_idem`; `analz_insert_crypt` (key
not extractable), `analz_insert_decrypt` (key extractable), `analz_crypt_if`; the absorption and
cut rules and `analz_insert_cong`; the fake-message lemmas (`fake_parts_insert`,
`fake_analz_insert`, `synth_analz_insert_eq`, and no new key, nonce, signature or ciphertext); and
`keysFor_synth`, `keysFor_parts_insert`. Its examples compute what an attacker learns from a chat
message.

Stage 25 instantiates the protocol core symbolically and defines the traces (`Model/Symbolic.lean`,
`Model/Trace.lean`): `Sym.correct` (so `Core.receive_compose` applies), `Sym.compose_eq` and
`Sym.receive_eq_ok` (what `Core.receive` accepts, as terms), `honest_run_possible` (non-vacuity),
`parts_spies_subset_used` (fresh values are unseen). `Model/Attacks.lean` proves the two attacks
against weakened copies of `Core.receive`: `forwarding_attack` (no check 5) and
`cross_context_attack` (no check 3, the `oracle` rule supplying the signature), each with an
explicit trace, and shows by `rfl` that the real `Core.receive` refuses both messages. To look at a
trace: `#eval LeanChat.Model.honestTrace` (in an editor, or `lake env lean` on a file importing
`LeanChat.Model.Trace`).

Stage 26 (`Model/KeySecrecy.lean`) proves, for every run: `longTerm_parts_spies` (no long-term key
enters the traffic), hence `priEK_parts_spies`, `priEK_analz_spies`, `priSK_parts_spies`,
`priSK_analz_spies` (an agent's private keys are seen exactly when it is compromised);
`chatSig_parts_spies` and `chatSig_encodeEnv_parts_spies` (an honest agent's chat signature in the
traffic signs an envelope it sent); `oracle_not_chatSig`; `sent_says`, `sent_honest`,
`delivered_honest`; the freshness lemmas `used_of_says`, `used_of_sent`, `used_of_delivered`,
`sent_unique_nonce`, `sent_unique_text`.

Stage 27 (`Model/SessionKeys.lean`) proves session-key secrecy: `sessKey_secret` (the session key of
a message sent to an honest recipient is never in `analz (spies evs)`) and its form from a `sent`
event, `sent_sessKey_secret`; `sessKey_analz_of_bad` shows the hypothesis is needed. Along the way:
`analz_insert_sealed`, `analz_insert_sealed_open` and `analz_send_key` (what one sealed message
teaches); `key_used_of_crypt` (no ciphertext under an unused key) and `analz_insert_fresh`;
`sent_suffix` (a `sent` event lies just below its message). `#print axioms` on each shows only
`propext`, `Classical.choice` and `Quot.sound`.

Stage 28 (`Model/Confidentiality.lean`) proves `confidentiality` (§6.3): for a message sent to an
honest recipient, `text_secret` (the attacker never learns the body) and `delivered_only_to` (no other
client delivers it). Supporting lemmas: `analz_send_text`, `chatSig_parts_spies_origin` (every chat
signature in the traffic, by any signer, is on an envelope its signer sent or on something the
attacker can build), `body_mem_analz_of_synth`; sharpness: `text_analz_of_bad`. `#print axioms
confidentiality` shows only `propext`, `Classical.choice` and `Quot.sound`; `trust-report` checks
the same for every declaration.

Stage 29 (`Model/Authenticity.lean`) proves `authenticity` (a message delivered as from an honest
agent was sent by that agent, to that recipient, with the same id, time and body), `no_replay` and
the stronger `deliveries_le_one` (check 6), and `injective_agreement`. `Model/Attacks.lean` adds
`replay_attack`: without check 6, a message is delivered twice. All three §6.3 theorems show only
`propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.

Stage 30 (`Security.lean`) carries the theorems over to runs of the concrete code on bytes
(`Security/Execution.lean`):
- `authenticity`, `delivered_only_to` and `confidentiality` hold under `Trust.Assumptions`, whose
  core was `DolevYaoSound` (since Stage 39, `ReadDerivable`, from which `DolevYaoSound` is proved);
- `no_replay` and `deliveries_le_one` hold with no assumption;
- `accept_exec`: `Client.accept` is the model's receiving step, under `localStateIntegrity`.

`docs/SECURITY_PROOF.md` explains them. `lake exe trust-report` prints, for each documented theorem
of `LeanChat.Security`, the assumptions it takes and its axioms.

Stage 31 (sequence numbers, `docs/PLAN.md` §10.1) changes check 6 and re-proves everything above
with it:
- `Protocol.Envelope`: the codec proofs for version 2 (with `seq`).
- `Protocol.Core`: `receive` is `authenticate` (checks 1–5) then `inOrder` (check 6);
  `receive_eq_ok`, `receive_eq_early`, `receive_in_order`, `receive_compose` (with the expected
  number).
- `Client.State`: `inbox_in_order` (from each sender, the inbox holds 0, 1, …, k−1 in order),
  `Inv.nodup`, and `accept_inv`, `release_inv`, `receiveOne_inv`, `acceptAll_inv`,
  `acceptAll_nodup`.
- The model: events carry `seq`, `recv` reads its counters from the trace (`nextIn`). Every theorem
  of Stages 25–30 holds again. `delivered_seq_lt`: each delivery carries the number of earlier
  ones, which gives `deliveries_le_one` (now by number) and `no_replay`. `replay_attack` runs
  against a receiver without check 6.
- `Security`: `Exec.recv` takes counters equal to the run's (`nextOf`); `Exec.delivered_seq_lt`,
  `deliveries_le_one` and `no_replay` with no assumption; `accept_exec` needs only
  `localStateIntegrity` (the inbox's counters are the run's), no longer `State.Inv`.

Stage 34 (`Security.lean`): the ordering theorems on bytes. `Exec.sent_numbered`,
`Exec.delivered_increasing`, `Exec.delivered_numbered` and `Exec.delivered_or_skipped` take no
assumption; `delivered_prefix` and `delivered_except_skips` take `Assumptions`. `send_exec` (the
client's `State.prepareSend` is the `Exec.send` step, under `sendStateIntegrity`).

Stage 33 (`Model/Ordering.lean`): `sent_numbered`, `delivered_increasing`, `delivered_mem_sent`,
`delivered_numbered`, `delivered_prefix` (from an honest sender, without skips, delivered is a prefix
of sent), `delivered_or_skipped` and `delivered_except_skips`. `Model/Attacks.lean` adds
`reorder_attack` and `drop_attack` (without check 6). Restated in `Security.Symbolic`.

Stage 36 (freshness): `Core.receive_on_time`, `window_eq_timely`; `Model.delivered_fresh` and
`delivered_within`; `Security.Exec.delivered_fresh` (no assumption) and `Security.delivered_within`
(under `Assumptions`). Every earlier theorem re-proved with the clock in delivery events.

Stage 37 (`Security/Reading.lean`, the simulation half of `DolevYaoSound`, `docs/PLAN.md` §10.3):
`compose_read` (under the primitive contracts, what `Concrete.compose` produces reads, with the
recipient's key, as what `Core.compose Symbolic` produces) and `receive_read` (what
`Concrete.receive` accepts reads as a term `Core.receive Symbolic` accepts, with the read envelope).
Underneath: `decryptPackets_eq` and `decryptWithKey_encryptParts` (decryption also gives the session
key), `Concrete.unsealBytes_eq` and `unsealParts_sealSigned`, `fprDecode_fprCode`.

Stage 57 (red-team round 2, S5b; D47). `Client/Display.lean`: `formatRanges` (the Unicode 16.0
categories Cf, Zl and Zp, as code-point ranges) in `unsafeChar`; `hexDigits`, `hexDigits_safe`, and
`escapeChar_safe` again for the `\U` escape above U+FFFF. `displayLines_safe`, `clean_safe`,
`quote_safe`, `Out.Event.lines_safe` and `Out.Event.provenance` are about `unsafeChar` whatever it
holds, and needed no change.

Stage 56 (red-team round 2, S4; D42–D46). `Security/Execution.lean`: the `pinned` event and the
`Exec.pin` step; `pinsOf` for all keys together, an own rotation giving the new key the old key's
pins; `pinChain`. `Trust/Assumptions.lean`: `keyBinding w evs` (with `keyBinding_tail`,
`keyBinding_suffix`), `contactsIntegrity`. `Security.lean`: `Exec.pins_genuine`,
`pinsOf_lookup_none` and `no_delivery_after_unpin` restated for pins and own rotations;
`receive_congr` (receiving depends on the contacts only by lookup); the client theorems take
`contactsIntegrity`; `PinOwned`, `PinsOwned.cons`, `Exec.pins_owned_of`, `pins_owned` and
`authenticity_person` restated with the pin's chain. `Security/Contacts.lean`: lookups
(`pinned_lookup`, `pinned_lookup_mem`, `pinned_lookup_none`), `integrity_unpins`, `forKeys_exec`,
`contactsIntegrity_initial`, and the operations: `addContact_exec`, `removeContact_exec`,
`shrink_exec`/`shrink_exec_keys` with `revokeContact_shrinks`, `applyRevocation_shrinks`,
`applyKeyBlock_shrinks`, `suspendNamed_shrinks`, `applyRotation_conflict_shrinks`;
`applyRotation_applied`, `applyRotation_exec_key`, `applyRotation_exec`; `rotate_contacts`.

Stage 55 (red-team round 2, S3; D39–D41). `Protocol/Access.lean`: `Access.decode_encode`, restated
for the 93-byte statement with its audience. `Server/Api.lean`: `authorize_ok` gains the conclusion
that the statement names one of the server's URLs (and so `read_authorized`, `delete_authorized`,
`handle_deleted` with it), `authorize_other_server` (a statement naming none of them is refused,
whatever its signature); `read_isolated` gains the hypothesis that the states have the same URLs.
`Client/Remote.lean`: `accessFor_audience` (the statement the client signs names the URL it
connects to). `Client/Online.lean`: `pageCursor_received` (the cursor after a page is the old one
or an id the page held, never a number the server chose). `Net/Url.lean`: `Url.parseServer_allowed`
(a server URL the client accepts is `https://` or loopback).

Stage 54 (red-team round 2, S2; D36–D38). `Protocol/Concrete.lean`: `encryptParts_some` (what
`encryptParts` makes: the PKESK wrapping the session key, the SEIPD encryption under it) and
`compose_bytes` (what `compose` puts on the network: one PKESK for the recipient key's encryption
subkey, then the SEIPD encryption of the signed envelope). `Security/Bytes.lean`: `sent_bytes_sealed`
and `sent_bytes_sealed_of_mem` (under `keyBinding`, an honest send's bytes in a run are such a
message to the recipient's genuine subkey), `secrecy_ignores_wire` (the counterpart's attacker
knowledge ignores `wire` events), `broadcast_is_run`. `Security.lean`: `confidentiality` restated of
the run's own abstraction.

Stage 53 (red-team round 2, S1; D33–D35). The cryptographic assumption is `Trust.DolevYao.NoForgery
w evs`, a property of the run; `Exec.recv` takes the bytes it accepts from the `wire` event just
before it. `Security/Simulation.lean`, no assumption: `noForgery_tail`, `noForgery_delivered`,
`trace_abstract` and `counterpart` (for a run with `NoForgery`), `dolevYaoSound`.
`Security/ReadCases.lean`: `noForgery_of_rest` (under the primitive contracts, `wellFormedKeys`,
`keyBinding` and `localSecrecy`, `NoForgeryRest` of a run gives `NoForgery` of it), with
`noForgeryRest_tail`. `Security/Witness.lean`: `verifyRotation_rotateTo` (a notice `rotateTo` makes
verifies under the old key, from `SenderOk` and the contracts); `assumptions_satisfiable` (a
deployment and a run with an honest send, delivery, rotation and adoption in which `Assumptions`,
`NoForgery`, `keyBinding`, `localSecrecy`, `signatureDomain`, `rngFresh` and `wellFormedKeys`
hold); `localStateIntegrity_initial`, `sendStateIntegrity_initial`; `noForgery_excludes_forgery`
(the red team's run, a client accepting a message its sender never sent, is a run of `Exec`, and
`NoForgery` fails for it). `Security.lean`: the client-as-model theorems restated with the bytes
handed over (`recvEvents`, `releasedEvents`). Every earlier proof needed one more `_`. The witness
rule (`Audit.Witnesses`) is checked by `trust-report` and the `witness-rule` suite.

Stage 51 (red-team F5, D31). `Model/Rotation.lean`, no assumption: `rotSig_synth` (a notice by an
honest agent that the attacker can show is one it made), `says_rotSig_inj`, `rotSig_unique` (an
honest agent's notices all name the same key, from the new premise of `Run.rotate`),
`two_successors_leaked` (notices by `A` naming two keys, both buildable by the attacker: `A ∈ bad`;
restated in `Security.Symbolic`), `two_adoptions_leaked`, `rotation_twice` (non-vacuity).
`Security/Simulation.lean`: `says_rotSig_abstract` (the abstraction carries the premise).
`Security.lean`: `Exec.rotated_unique` (no assumption) and `two_successors_leaked` (under
`Assumptions`: honest clients adopted rotations of `A` to different keys, so `A` is leaked).
`Client/Contacts.lean`: `applyRotation_conflict` (a verifying notice by a key the contact moved away
from, naming another successor, leaves no contact of that name live, when its key was pinned by
rotation through that key).

Stage 50 (`Server/Api.lean`; no assumption): `commit_prepare`, `commit now st (prepare now st.limits
req) = handle now st req`: the part of `handle` run outside the server's lock (reading the body) and
the part run under it give exactly `handle`. `authorize_ok`, `authorize_error_status`,
`read_authorized`, `delete_authorized`, `handle_deleted` and `read_isolated` re-proved through the
split, with `readAccess_ok` and `readAccess_error_status`.

Stage 49 (`Protocol/Access.lean`, `Server/Api.lean`; no assumption): `signAccess_no_tags` and
`checkAccessTag_ok` (an access signature is neither a chat message nor a rotation notice, and
neither of those is one), `Access.decode_encode`; on the server's pure `handle`: `authorize_ok`
(the access check, unfolded: a signature by the mailbox's registered key, for that mailbox and
action, over an open, unexpired challenge issued for it), `authorize_error_status`,
`read_authorized`, `delete_authorized`, `handle_deleted` (the only events that remove messages are
authorized deletes), `read_single_use`, `stored_until_deleted` (nothing is evicted),
`stored_other` and `read_isolated` (a read shows only its own mailbox; ids are per mailbox);
`fetch_store` restated without a cap. `keepLast_push` is gone with eviction.

Stage 48 (no assumption): `checkChatTag_binary` and `verifyRotation_binary` (whatever passes check 3,
or a rotation notice's check, is a binary signature), `decryptWithKey_aes256` and
`Concrete.receive_binary_aes256` (what `receive` accepts was signed binary and opened with an
AES-256 session key from a PKESK to one of our keys), `signPlainMessage_no_tags` and
`SecretKey.signPlain_no_tags` (a plain signature carries neither tag), `devSignTagged_not_protocol`
and `devSignTagged_not_received` (what `--chat-tag` signs is not an envelope or a notice, and no
client accepts a message holding it). The reference rules for the chat tag, the rotation tag and
randomness make these cover all of lean-chat's signing.

Stage 47 (`Client/State.lean`, no assumption): the state counts per stream (sender, our receiving
key); `inbox_in_order`, `Inv.nodup` and `archive_next` restated per stream; `accept_next_other`,
`skipGap_next_other` and `release_other_key` (receiving, skipping or releasing with one key changes
no counter, and no held message, of another key); `release_accounted` (D27: every message held
before `release` is still held, or reported delivered or rejected, or its number is in the inbox).
`Security.lean`, under `localStateIntegrity` for every key of the profile: `accept_exec` and
`skip_exec` restated, `accept_exec_keys`, `release_exec`, `receiveOne_exec` (the deployed receiving
step, with any of the profile's keys, extends the run by one `recv` per message shown, in the order
shown, and keeps the integrity for every key), `skipRelease_exec`.

Stage 46 (`Client/Display.lean`, `Client/Out.lean`; no assumption): `clean_safe`, `quote_safe`,
`guard_safe`, `guard_not_reserved`, `clean_of_safe`; `Out.Event.lines_safe` (no printed line holds an
unsafe character) and `Out.Event.provenance` (a printed line that starts like a message is a line of
a message shown, a fingerprint or a usage text). The reference rule of `Audit.References` (checked by
`trust-report` and the `reference-rules` suite) makes these cover everything the client prints.

Stage 45 (`Security.lean`): `Exec.rotated_owner` (no assumption), `obs_eq_adopted`,
`rotation_authentic` (concrete), `Exec.pins_owned_of`, `pins_owned`, `authenticity_person`. `World`
gained `owner`, the `rotate` step the premise `owner A' = owner A`, and `signatureDomain` the
rotation tag. The `simulation-pins` suite checks ownership of pins on its run (10 checks).

Stage 44 (`Security/Execution.lean`, `Security.lean`, the bridge): `Exec` with `pinsOf`, and the
steps `rotate`, `adopt`, `unpin`; `Exec.pins_genuine`, `receive_pinned`, `Exec.delivered_pinned`,
`pinsOf_lookup_none`, `pinsOf_lookup_removed`, `no_delivery_after_unpin` (no assumption); every
theorem of Stages 30–40 re-proved with the new steps. The bridge: `abstract_rotate`,
`abstract_adopted`, `trace_abstract` with `RotationDerivable`; observations include rotations and
adoptions (`Concretization.obs_says`); `Exec.send_at` gives the recipient's genuine key;
`rotationDerivable_leaked`, `rotationDerivable_honest`, `rotationDerivable_of_rest`.

Stage 43 (`Model/Rotation.lean`): `rotSig_parts_spies`, `rotation_authentic` (restated in
`Security.Symbolic`), `rotation_possible`, `adopted_of_bad`. The `rotate` and `adopt` rules were
added to every induction over runs (Stages 26–36): `rotate` as the `oracle` case with the notice's
public payload, `adopt` as a step that changes no knowledge.

Stage 41 (`OpenPGP/Revocation.lean`, `Protocol/Rotation.lean`): `verifyRevocation_makeRevocation`
and `verifyRotation_signRotation` (under the primitive contracts), `readRevocationBytes_serialize`,
`Rotation.decode_encode`, `Rotation.encode_injective`, `signRotation_not_chat` and
`signMessage_not_rotation` (domain separation), `fingerprint_length`.

Stage 40 (`Security/ReadCases.lean`): `readDerivable_leaked`, `readDerivable_replay`,
`readDerivable_of_rest`; underneath, `Exec.send_at`, `Exec.count_sent_le_one`, `Exec.sent_seq_lt`,
`posOf_of_count`, `says_mem_abstract`, and in `Security/Reading.lean` `compose_unsealParts` and
`receive_readWire`. The leaked case takes only `localSecrecy`; the replay case the primitive
contracts, `wellFormedKeys` and `keyBinding`.

Stage 39 (`Security/Simulation.lean`): `dolevYaoSound`, `DolevYaoSound` from `ReadDerivable`, by
`trace_abstract` (the abstraction of every run is a `Model.Trace`, by induction on `Exec`, one lemma
per step); `trace_gens`, `eq_of_mem_parts_atomic`; `receive_toFpr` (check 5). No other assumption,
not even the primitive contracts.

Stage 38 (`Security/Abstraction.lean`): `obs_abstract` (with `obs_abstract_of`),
`used_abstract_below` and `nonce_fresh`, `text_fresh`, `sess_fresh`, `nextIn_abstract`,
`sentCount_abstract`, `abstract_send`, `abstract_delivered`; underneath, `posOf_spec`, `msgBelow_parts`.
No assumption.

Stage 35 (archiving): `Client.archive_next` (archiving changes no counter), `archive_inv`,
`inbox_in_order` from the archived number to the next, `Security.archive_integrity`.

Stage 32 (skips) adds a `skip` rule to the model and to `Exec`, and re-proves everything with it.
`Client.State`: `inbox_in_order` now says the entries from each sender (messages and skips) cover
0, 1, …, k−1 each once, in order; `skipGap_inv`, `skip_inv`. `Security.skip_exec`: the client's
skip is an `Exec.skip` step, under `localStateIntegrity`.

The test vectors for RFC 7748, RFC 8032 and RFC 3394 are in `Test/Vectors/RfcData.lean` and
`Test/Vectors/KeyWrapData.lean`. They were extracted mechanically from the RFC texts rather than typed in.

## Comparing packet parsing with gpg by hand

`pgp-dump --gpg` prints gpg's `--list-packets` format: the header line of every packet, and the detail
lines of the packets we decode so far (keys, subkeys, user IDs, signatures, one-pass signatures,
literal data).

```bash
F=Test/Fixtures/gpg/big-enc.gpg
diff <(lake exe lean-chat dev pgp-dump --gpg $F) <(gpg --list-packets --list-only $F | grep '^# off=')
lake exe lean-chat dev pgp-dump $F          # readable listing (also accepts armored input)

# Signatures: our verdict, and gpg's listing next to ours
lake exe lean-chat dev pgp-verify Test/Fixtures/gpg/alice-pub.asc Test/Fixtures/gpg/hello-sig.asc Test/Fixtures/gpg/hello.txt
diff <(lake exe lean-chat dev pgp-dump --gpg Test/Fixtures/gpg/hello-sig-tag.gpg) Test/Fixtures/gpg/hello-sig-tag.packets

# Signed messages: ours checked by gpg, gpg's checked by us
export GNUPGHOME=$(mktemp -d)
L=Test/Fixtures/lean-chat
gpg --import $L/bob.pub.asc
lake exe lean-chat dev pgp-sign --chat-tag $L/bob.sec.asc Test/Fixtures/gpg/hello.txt -o msg.asc
gpg --verify msg.asc                       # Good signature, "Signature notation: protocol@lean-chat=v1"
lake exe lean-chat dev pgp-verify --require-tag $L/bob.pub.asc msg.asc -o out.txt   # exit 0
lake exe lean-chat dev pgp-verify $L/bob.pub.asc $L/hello-signed-by-gpg.gpg         # good, "lean-chat tag: no"
lake exe lean-chat dev pgp-verify --require-tag $L/bob.pub.asc $L/hello-signed-by-gpg.gpg   # exit 1

# Encrypted messages: ours decrypted by gpg, gpg's decrypted by us (same throwaway keyring)
gpg --import $L/bob.sec.asc
lake exe lean-chat dev pgp-encrypt $L/bob.pub.asc Test/Fixtures/gpg/hello.txt -o enc.asc
gpg --decrypt enc.asc                      # hello, lean-chat
lake exe lean-chat dev pgp-decrypt $L/bob.sec.asc $L/hello-enc-to-bob.gpg
lake exe lean-chat dev pgp-decrypt $L/bob.sec.asc $L/hello-enc-to-carol.gpg   # refused, exit 1

# Sealed messages (sign + encrypt) between Dana and Bob
gpg --import $L/dana.pub.asc $L/dana.sec.asc
lake exe lean-chat dev seal --chat-tag $L/dana.sec.asc $L/bob.pub.asc Test/Fixtures/gpg/hello.txt -o sealed.asc
gpg --decrypt sealed.asc                   # good signature by Dana, notation protocol@lean-chat=v1
lake exe lean-chat dev open --require-tag $L/bob.sec.asc $L/dana.pub.asc sealed.asc
lake exe lean-chat dev open $L/dana.sec.asc $L/bob.pub.asc $L/hello-sealed-by-gpg.gpg   # good, untagged

# Our keys in gpg: generate, import into a throwaway keyring, check
export GNUPGHOME=$(mktemp -d)
lake exe lean-chat keygen 'Carol <carol@example.org>' carol
gpg --import carol.pub.asc carol.sec.asc && gpg --check-sigs

# Keys: fingerprints as gpg shows them (use a temporary GNUPGHOME, see Fixtures below)
K=Test/Fixtures/gpg/alice-pub.asc
lake exe lean-chat dev pgp-dump $K
gpg --with-subkey-fingerprints --fingerprint --show-keys $K
```

## The GnuPG interop matrix

```bash
bash scripts/interop-gpg.sh
```

It makes a fresh lean-chat key (Lena) and a fresh gpg key (Greg) in a throwaway `GNUPGHOME`, and checks
every direction of keygen, sign, encrypt, sign+encrypt and revoke, plus lean-chat sealing and
opening with gpg-made secret keys, and offline chat (`seal`/`open`) between a profile holding Greg's
key and one holding Lena's. Revoke (Stage 42): gpg imports the certificate `lean-chat revoke` writes
and lists Lena's key as revoked; gpg revokes Greg's key, and `lean-chat contact import` of its export
stops Lena's profile using him. Each cell checks the receiving side's verdict and that the data arrives
unchanged. It prints the matrix and exits non-zero if any cell fails, printing that cell's log. A
built-in cell that must fail checks that the harness detects failures. CI runs it on Ubuntu and
Windows.

## The server by hand

```bash
lake exe lean-chat-server serve --port 8080 --data ./server-data   # logs one JSON line per request
curl -s localhost:8080/v1/health
jq -Rs '{name: "alice", publicKey: .}' alice.asc | curl -s -X POST -d @- localhost:8080/v1/users
curl -s localhost:8080/v1/users/alice
jq -Rs '{message: .}' m.asc | curl -s -X POST -d @- localhost:8080/v1/mailbox/<bob's fingerprint, hex>
curl -s 'localhost:8080/v1/mailbox/<bob's fingerprint, hex>'    # 401: reading needs Bob's signature
curl -s -X POST localhost:8080/v1/mailbox/<bob's fingerprint, hex>/challenge   # a one-time nonce
```

Reading a mailbox (Stage 49) is `POST …/read` with `{access, after, limit}`, where `access` is the hex
of an access signature by the mailbox's key over the nonce (`Protocol.Access`); `lean-chat inbox`
makes it. A mailbox takes messages only once its key is registered (`404` before). With `--data`, stopping and
starting the server keeps users and mailboxes: they are in `./server-data/log.jsonl`, one change per
line. Without it, the state is in memory only.

The same with the client's own HTTP stack (exit 0 on a 2xx status; `-i` shows the status and headers):

```bash
lake exe lean-chat dev http-get http://127.0.0.1:8080/v1/health
lake exe lean-chat dev http-get -i http://127.0.0.1:8080/v1/users/alice
jq -Rs '{name: "alice", publicKey: .}' alice.asc | lake exe lean-chat dev http-post http://127.0.0.1:8080/v1/users
```

## HTTPS by hand

```bash
bash scripts/gen-dev-cert.sh ./dev-tls        # self-signed P-256 certificate for localhost, 127.0.0.1
lake exe lean-chat-server serve --port 8443 --tls-cert ./dev-tls/cert.pem --tls-key ./dev-tls/key.pem
curl --cacert ./dev-tls/cert.pem https://localhost:8443/v1/health    # Windows' curl: add --ssl-no-revoke
openssl s_client -connect 127.0.0.1:8443 -CAfile ./dev-tls/cert.pem -brief </dev/null
```

`openssl s_client` reports TLS 1.2 and an ECDHE-ECDSA AES-GCM suite. The server prints its pin at
startup; the lean-chat client checks the server by that pin, or by CA certificates:

```bash
lake exe lean-chat dev tls-pin ./dev-tls/cert.pem                     # the same pin as the server prints
lake exe lean-chat dev http-get --server-pin 'sha256//…' https://127.0.0.1:8443/v1/health
lake exe lean-chat dev http-get --server-ca ./dev-tls/cert.pem https://localhost:8443/v1/health
curl -k --pinnedpubkey 'sha256//…' https://127.0.0.1:8443/v1/health   # curl takes the same pin
openssl x509 -in ./dev-tls/cert.pem -pubkey -noout | openssl pkey -pubin -outform der |
  openssl dgst -sha256 -binary | openssl base64                        # and so does openssl
```

## A live chat by hand

Three terminals, with profiles in a scratch directory (`LEAN_CHAT_HOME`), so your own are untouched:

```bash
export LEAN_CHAT_HOME=$(mktemp -d)                      # in each terminal: the same directory
lake exe lean-chat-server serve --port 8080            # terminal 1
lake exe lean-chat keygen 'Alice <alice@example.org>' -p alice     # terminal 2
lake exe lean-chat register alice --server http://127.0.0.1:8080 -p alice
lake exe lean-chat keygen 'Bob <bob@example.org>' -p bob           # terminal 3
lake exe lean-chat register bob --server http://127.0.0.1:8080 -p bob
lake exe lean-chat contact fetch bob -p alice     # terminal 2: compare with `whoami -p bob`, type its last group
lake exe lean-chat contact fetch alice -p bob     # terminal 3: likewise
lake exe lean-chat chat bob -p alice              # terminal 2
lake exe lean-chat chat alice -p bob              # terminal 3
```

Type in either session; the line appears in the other within the polling interval (2 s). Things to
try: `/who`, `/help`, `/quit`; `lake exe lean-chat inbox -p bob` in a fourth terminal while bob's
session runs (refused: the profile is in use); `lake exe lean-chat send alice 'hi' -p bob` there (it
appears in alice's session); stopping the server and starting it again (both sessions report the
failure once, then its return; start it with `--data DIR` so the registrations survive).

## Cross-checking against OpenSSL by hand

The `dev` commands expose the primitives, so an independent implementation can check them. With the
`openssl` CLI (3.x):

```bash
eval $(lake exe lean-chat dev ed25519-keygen | awk '{print toupper($1)"="$2}')   # SEED=..., PUBLIC=...
printf '302e020100300506032b657004220420%s' $SEED | xxd -r -p > ed.der             # PKCS#8 wrapping
openssl pkey -inform DER -in ed.der -pubout -outform DER | tail -c 32 | xxd -p -c 64  # = $PUBLIC
lake exe lean-chat dev ed25519-sign $SEED msg.txt | xxd -r -p > sig.bin
printf '302a300506032b6570032100%s' $PUBLIC | xxd -r -p > pub.der
openssl pkeyutl -verify -pubin -inkey pub.der -keyform DER -rawin -in msg.txt -sigfile sig.bin
```

## Fixtures

`Test/Fixtures/gpg/` holds GnuPG output, made by `bash scripts/gen-gpg-fixtures.sh`. The script uses a
throwaway `GNUPGHOME` and a test-only identity, `alice@example.org`, with no passphrase. Only her
*public* key is exported. The fixtures are:
- her public key;
- a signed message and detached signatures: binary, text-mode, with the lean-chat notation, and with a
  critical notation lean-chat does not know;
- messages encrypted to her (`hello-enc`), signed and encrypted (`hello-signenc`), and a 21 KB
  message gpg streams with partial lengths (`big-enc`);
- for each binary file, `gpg --list-packets` output (`*.packets`);
- gpg's listings of her key: `alice-pub.colons` (`--with-colons`) and `alice-pub.fingerprint`
  (`--fingerprint`), both with subkey fingerprints.

Regenerating the fixtures creates a new key, so tests take expected fingerprints from these files,
never from literals.

`Test/Fixtures/lean-chat/` holds a key made by lean-chat from fixed, public test secrets
(`bash scripts/gen-lean-chat-fixtures.sh`), and gpg's view of it: the script imports the public and
secret keys into a throwaway `GNUPGHOME`, fails unless gpg reports every signature good and can decrypt
a message to the subkey, and records gpg's listings, a signature gpg made with the imported key, and that
message (`hello-enc-to-bob.gpg`, for Stage 11). The key is reproducible, so this script does not change
it unless key generation changes.

The same script makes the signed-message fixtures (Stage 10):
- `hello-signed-by-us.asc`: our signed message, reproducible (fixed time, deterministic Ed25519);
- `hello-signed-by-us.verify`: gpg's `--status-fd` lines for verifying it. The script fails unless gpg
  reports a good signature and the notation, and returns the data unchanged;
- gpg's signed messages with Bob's imported key: binary, text mode, streamed from a pipe (partial
  lengths), and compressed (which lean-chat refuses);
- `*.packets` listings for the uncompressed ones.

and the encrypted-message fixtures (Stage 11):
- `hello-enc-by-us.asc`: our message to Bob, reproducible (fixed time and fixed test randomness);
- `hello-enc-by-us.decrypt`: gpg's `--status-fd` lines for decrypting it. The script fails unless gpg
  decrypts it with a good MDC to exactly the input;
- gpg's messages to Bob: streamed, with a hidden recipient, to Bob and Carol (a gpg-made key that
  exists only in the throwaway keyring), to Carol only, with gpg's defaults, with forced compression,
  and signed and encrypted;
- `*.packets`: `gpg --list-only --list-packets`, so only the outer packets are listed.

and the sealed-message fixtures (Stage 12), between Bob and Dana, a second reproducible lean-chat key
(`dana.pub.asc`, `dana.sec.asc`):
- `hello-sealed-by-us.asc`: signed by Dana and encrypted to Bob, reproducible;
- `hello-sealed-by-us.decrypt`: gpg's status lines. The script fails unless gpg decrypts it with a good
  MDC, to exactly the input, with a good signature by Dana carrying the notation;
- `hello-sealed-by-gpg.gpg`: gpg's sign + encrypt from Bob to Dana.

and the cross-context replay fixtures (Stage 13):
- `envelope-dana-to-bob.bin`: a valid chat envelope (`lean-chat dev envelope`, fixed id and time);
- `replay-untagged.gpg`: that envelope signed by Dana and encrypted to Bob by gpg, so without the chat tag.

`Test/Fixtures/revocation/` holds gpg's revocations (Stage 41), made by
`bash scripts/gen-revocation-fixtures.sh` with a throwaway `GNUPGHOME`:
- `dana-revoked.pub.asc`: Dana's lean-chat key revoked by gpg (`--edit-key revkey`, reason
  compromised, with a description) and exported, the revocation after the primary key;
- `dana.rev.gpg`: that revocation alone, one binary packet;
- `greg.pub.asc`, `greg.rev`: a key gpg made, and the certificate gpg wrote for it at the same time
  (explanatory text, and a `:` before `BEGIN`);
- `*.packets`: gpg's listings. The script fails unless each holds a `0x20` signature.

gpg's `--gen-revoke` needs a terminal on Windows, so the script revokes Dana's key in the keyring
instead. Regenerating makes a new Greg, so tests read Greg's key from the fixture, never from
literals.

`Test/Fixtures/rfc9580/` holds the RFC 9580 §A.1 sample key and §A.2 signature, copied from the RFC text.

`.gitattributes` marks `Test/Fixtures/**` as `-text`, so Git never changes line endings in them.

When running gpg by hand against fixtures, set a temporary `GNUPGHOME` (as the script does), so gpg
doesn't create or modify your own `~/.gnupg`.

## The trust-boundary audit

`trust-report` (logic in `Audit/TrustBoundary.lean`) loads the compiled `LeanChat` library and enforces
the rules of `docs/PLAN.md` §6.4:

1. `@[extern]`, `@[implemented_by]` and `opaque` declarations may only appear in `LeanChat.Trust.*`
   modules. Constructs Lean generates itself (`partial def`, `ctorIdx`) are not counted.
2. No `axiom` declarations anywhere.
3. Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. This excludes
   `sorry` and `native_decide`.

It also lists the stated assumptions: every `Prop`-valued definition or structure under
`LeanChat.Trust`, except abbreviations. For each documented theorem of `LeanChat.Security`, it prints
the assumptions its statement takes and its axioms.

The audit is itself tested against `Test/Fixtures/TrustViolations.lean`, which contains one example of
each violation and of each accepted look-alike. The same suite checks that `docs/ASSUMPTIONS.md`
names every assumption the audit lists.

Known limitation: the executables' root modules (`Main.lean`, `ServerMain.lean`) are outside the audited
library. Keep them as thin wrappers with no declarations of their own beyond the CLI spec and `main`.
