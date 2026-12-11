import LeanChat.Version
import LeanChat.Cli
import LeanChat.Trust.FFI
import LeanChat.Trust.Contracts
import LeanChat.Crypto.Hash
import LeanChat.Crypto.Aes
import LeanChat.Crypto.Curve25519
import LeanChat.Crypto.Random
import LeanChat.Crypto.Cfb
import LeanChat.Crypto.KeyWrap
import LeanChat.Crypto.EcdhKdf
import LeanChat.Util.Bytes
import LeanChat.Util.Hex
import LeanChat.Util.BigEndian
import LeanChat.Util.Base64
import LeanChat.Util.Crc24
import LeanChat.Util.Time
import LeanChat.OpenPGP.Armor
import LeanChat.OpenPGP.Parser
import LeanChat.OpenPGP.Packet
import LeanChat.OpenPGP.Mpi
import LeanChat.OpenPGP.Key
import LeanChat.OpenPGP.Subpacket
import LeanChat.OpenPGP.Signature
import LeanChat.OpenPGP.SecretKey
import LeanChat.OpenPGP.KeyGen
import LeanChat.OpenPGP.Literal
import LeanChat.OpenPGP.OnePass
import LeanChat.OpenPGP.SignedMessage
import LeanChat.OpenPGP.Seipd
import LeanChat.OpenPGP.Pkesk
import LeanChat.OpenPGP.EncryptedMessage
import LeanChat.OpenPGP.Message
import LeanChat.Protocol.Envelope
import LeanChat.Protocol.Scheme
import LeanChat.Protocol.Core
import LeanChat.Protocol.Concrete
import LeanChat.OpenPGP.KeyCheck
import LeanChat.OpenPGP.Revocation
import LeanChat.Protocol.Rotation
import LeanChat.Protocol.DevSign
import LeanChat.Protocol.Access
import LeanChat.Client.State
import LeanChat.Client.Store
import LeanChat.Client.Commands
import LeanChat.OpenPGP.KeyFile
import LeanChat.Server.Api
import LeanChat.Server.Store
import LeanChat.Server.Http
import LeanChat.Net.Url
import LeanChat.Net.HttpClient
import LeanChat.Net.Tls
import LeanChat.Client.Remote
import LeanChat.Client.Online
import LeanChat.Client.Display
import LeanChat.Client.Out
import LeanChat.Client.Chat
import LeanChat.Client.Keygen
import LeanChat.OpenPGP.Dump
import LeanChat.Dev
import LeanChat.Model.Set
import LeanChat.Model.Msg
import LeanChat.Model.Closure
import LeanChat.Model.ClosureLemmas
import LeanChat.Model.Symbolic
import LeanChat.Model.Trace
import LeanChat.Model.Attacks
import LeanChat.Model.KeySecrecy
import LeanChat.Model.SessionKeys
import LeanChat.Model.Confidentiality
import LeanChat.Model.Authenticity
import LeanChat.Model.Ordering
import LeanChat.Model.Rotation
import LeanChat.Security.Execution
import LeanChat.Security.Reading
import LeanChat.Security.Abstraction
import LeanChat.Trust.Assumptions
import LeanChat.Security.Simulation
import LeanChat.Security
import LeanChat.Security.ReadCases
import LeanChat.Security.Witness
import LeanChat.Security.Bytes
import LeanChat.Security.Contacts

/-!
# LeanChat

Root of the `LeanChat` library. Import modules here that should be built as part of the library
(and therefore be audited by `trust-report`).

Module map (see `docs/PLAN.md` §3 for the full target layout):
* `LeanChat.Version`, `LeanChat.Cli` — version string, shared command-line front end.
* `LeanChat.Util.*` — bytes, hex, big-endian integers, base64, CRC-24 (with roundtrip proofs),
  UTC dates.
* `LeanChat.Trust.FFI` — every `@[extern]` (the C trust boundary).
* `LeanChat.Trust.Contracts` — functional contracts of the C primitives (stated assumptions);
  `LeanChat.Trust.Assumptions` — the environment and Dolev–Yao assumptions (Stage 30, below).
* `LeanChat.Crypto.*` — typed wrappers: hashes, AES, X25519/Ed25519, OS randomness; CFB mode and
  AES Key Wrap written in Lean (with inverse proofs), the ECDH KDF.
* `LeanChat.OpenPGP.Armor` — ASCII armor.
* `LeanChat.OpenPGP.{Parser,Packet,Mpi,Dump}` — binary parser, packet framing, MPIs/OIDs (with
  roundtrip proofs), packet listings.
* `LeanChat.OpenPGP.Key` — v4 public keys of our profile, fingerprints, transferable public keys (with
  parse/encode proofs).
* `LeanChat.OpenPGP.{Subpacket,Signature}` — signature subpackets and v4 EdDSALegacy signatures: parse,
  encode, hash, sign, verify, self-signature checks (with roundtrip and sign/verify proofs).
* `LeanChat.OpenPGP.{Literal,OnePass,SignedMessage}` — literal data and one-pass signature packets,
  signed messages with the chat tag: sign, read, verify (with roundtrip and sign/verify proofs).
* `LeanChat.OpenPGP.{Pkesk,Seipd,EncryptedMessage}` and `LeanChat.Crypto.EcdhKdf` — ECDH session
  keys, SEIPDv1 with MDC, encrypted messages (with decrypt-after-encrypt proofs).
* `LeanChat.OpenPGP.Message` — the strict lean-chat message grammar `PKESK⁺ SEIPD{ OPS Literal Sig }`:
  parse, encode (injective), seal, open (with the seal/open theorem).
* `LeanChat.Protocol.Envelope` — the chat envelope inside a message, version 2 with the sequence
  number (with decode/encode proofs).
* `LeanChat.Protocol.{Scheme,Core}` — the protocol, generic over its cryptography: `compose`, and
  `receive` with seven checks, as `authenticate` (1–5), `onTime` (7: the signed time within the
  receiver's window) and `inOrder` (6: the expected sequence number) (with what acceptance and
  `early` mean, and that honest runs are accepted).
* `LeanChat.Protocol.Concrete` — the protocol over OpenPGP, contacts and counters (with the
  correctness of the OpenPGP scheme).
* `LeanChat.OpenPGP.{SecretKey,KeyGen}` — unprotected secret keys (with roundtrip proofs) and key
  generation; `LeanChat.Client.Keygen` — the `lean-chat keygen` command.
* `LeanChat.OpenPGP.KeyCheck` — whether a key may be used for chat at a given time (not revoked,
  self-signatures, expiration).
* `LeanChat.OpenPGP.Revocation` — key revocations (type `0x20`): make, verify, read gpg's
  certificates (with the sign/verify and read-back proofs); `LeanChat.Protocol.Rotation` — rotation
  notices signed by the old key with their own tag (with the encoding, sign/verify and
  domain-separation proofs) (Stage 41, `docs/PLAN.md` §10.4).
* `LeanChat.Protocol.DevSign` — the developer tools' `--chat-tag`, refused for envelopes and notices,
  with the proof that no client accepts a message holding such a signature (Stage 48, §10.5).
* `LeanChat.Client.Contacts` — contacts with their former keys; revocations and rotation notices
  applied to them, and the update files that carry them (Stage 42); a second successor named by a
  former key suspends the contact (`applyRotation_conflict`, Stage 51).
* `LeanChat.Client.State` — the profile's state (inbox of messages and skips, held messages, sent
  counters, outbox, archived counters), counted per stream (sender, our receiving key; Stage 47),
  `accept`, holding early messages and releasing them in order, reporting those that fail (D27),
  `skip`, `archive` (with the
  proofs that the inbox covers each stream's numbers in order without gaps, that nothing is
  delivered twice, that one key's steps leave another's counters and held messages alone, and that
  no held message is lost unreported);
  `LeanChat.Client.Store` — the profile directory: atomic writes, the lock, inbox version 3 (version 2
  read into streams); `LeanChat.Client.Commands` — `whoami`, `export-key`,
  `contact`, `seal`, `open`, `skip`, and `keygen` for profiles.
* `LeanChat.OpenPGP.KeyFile` — keys and fingerprints as files and text (shared by client and server).
* `LeanChat.Protocol.Access` — mailbox access signatures, with their own tag, over a server challenge
  (Stage 49, D30), naming the server's URL (Stage 55, D39: `audienceOf`).
* `LeanChat.Server.Api` — the server's API as a pure function, its changes as events (with mailbox and
  log lemmas; Stage 49: signed reads and deletes, no eviction, per-mailbox ids, with the proofs of what
  an honest server adds; Stage 50: `prepare` without the state and `commit` with it, `commit_prepare`,
  byte and registration limits; Stage 51: `rebind`, the operator's); `LeanChat.Server.Store` — the log of events (`--data`), replayed and compacted on start;
  `LeanChat.Server.Http` — `lean-chat-server serve` on `Std.Http.Server`, and `rebind`.
* `LeanChat.Net.Url` — server URLs; `LeanChat.Net.HttpClient` — an HTTP/1.1 client on `Std.Http`'s
  H1 machine and `Std.Async.TCP`, with time limits (and the proof that a response body stays within
  its limit); `LeanChat.Client.Remote` — typed calls to the server's API; `LeanChat.Client.Online` — the
  online commands: `register`, `contact fetch` (the key-binding step), `send`, `inbox`, `revoke`,
  `rotate` (with `--republish`, and former keys' expiry, Stage 51).
* `LeanChat.Client.Display` — message text made safe to print (with the proof that it holds no
  control character), and single lines: `clean`, `quote` and `guard` (Stage 46);
  `LeanChat.Client.Out` — everything the client prints, as events, with the proofs that no printed
  line holds a control character and that only messages start like one (the reference rule
  `Audit.References` keeps the rest of the client from printing); `LeanChat.Client.Chat` —
  `lean-chat chat`, the interactive session.
* `LeanChat.Net.Tls` — TLS on BearSSL's engine (`Trust.FFI.tls*`): PEM certificates and EC keys read in
  Lean, a pump task per connection, a `Std.Http.Transport`, the HTTPS server `Tls.serve`, and the
  client's checks of the server: pins (`sha256//…`, checked before any data) or trust anchors.
* `LeanChat.Dev` — `lean-chat dev` developer tools.
* `LeanChat.Model.Set` — sets as predicates (no Mathlib); `LeanChat.Model.Msg` — the symbolic terms
  (agents, keys, tags, messages); `LeanChat.Model.Closure` — `parts`, `analz`, `synth`, `keysFor`
  and their basic lemmas (Stage 23, the start of the security proof); `LeanChat.Model.ClosureLemmas`
  — how the operators combine, ciphertexts under `analz`, and the `fake` lemmas (Stage 24).
* `LeanChat.Model.Symbolic` — the protocol core's `Scheme` on symbolic terms, and what
  `Core.compose` and `Core.receive` do there; `LeanChat.Model.Trace` — events and the trace rules,
  running `Core.compose`/`Core.receive` (Stage 25); `LeanChat.Model.Attacks` — forwarding,
  cross-context replay and replay, as traces, against copies of `Core.receive` without checks 5, 3
  and 6.
* `LeanChat.Model.KeySecrecy` — honest private keys never seen, chat signatures by honest agents
  only from `send`, regularity of events, freshness (Stage 26); `LeanChat.Model.SessionKeys` — the
  session key of a message to an honest recipient is never learned (Stage 27).
* `LeanChat.Model.Confidentiality` — `confidentiality`: a message to an honest recipient is read by
  no one else, and delivered by no other client (Stage 28); `LeanChat.Model.Authenticity` —
  `authenticity`, `no_replay`, `injective_agreement` (Stage 29), and freshness (Stage 36);
  `LeanChat.Model.Ordering` — `delivered_prefix`, `delivered_except_skips`: what a client delivers
  from an honest sender is what it sent, in order, without gaps except those skipped (Stage 33);
  `LeanChat.Model.Rotation` — `rotation_authentic`: a rotation an honest client adopted from an
  honest key was made by it (Stage 43); `two_successors_leaked`: a key that names two successors is
  the attacker's (Stage 51).
* `LeanChat.Security.Execution` — deployments and runs of the concrete code on bytes (no assumption),
  with pins that change as clients adopt rotations and unpin keys (`pinsOf`, Stage 44), and keys'
  owners (Stage 45);
  `LeanChat.Trust.Assumptions` — the environment assumptions and `NoForgery` (the cryptographic
  assumption, a property of one run, Stage 53), bundled as `Assumptions`; `LeanChat.Security` — **the security theorems** (read first): the symbolic ones, and
  the concrete `authenticity`, `delivered_only_to`, `confidentiality`, `no_replay`, freshness,
  ordered delivery (`delivered_prefix`, `delivered_except_skips`), and the client's steps
  (`accept_exec`, `skip_exec`, `send_exec`, `archive_integrity`) (Stages 30–36;
  `docs/SECURITY_PROOF.md`, `docs/PROTOCOL_MODEL.md`).
* `LeanChat.Security.Reading` — the simulation half of `DolevYaoSound`, one message at a time:
  messages read as terms by the recipient's key, and the proofs that honest sending and receiving
  simulate (`compose_read`, `receive_read`) (Stage 37, `docs/PLAN.md` §10.3);
  `LeanChat.Security.Abstraction` — a run as symbolic events, indices by position (`abstract`,
  `concretize`, `readingAt`), with the same observations, fresh values and counters (Stage 38);
  `LeanChat.Security.Simulation` — `DolevYaoSound`: every run in which nothing was forged
  (`NoForgery`) has a symbolic counterpart (`dolevYaoSound`, no assumption; Stages 39, 53);
  `LeanChat.Security.ReadCases` — the cases of `NoForgery` that need no cryptography (a leaked
  sender, a replay, an honest or leaked key's notice) and what is left, `NoForgeryRest` (Stages 40,
  53); `LeanChat.Security.Witness` — the assumptions can hold (`assumptions_satisfiable`, a run with
  an honest delivery and rotation), and `NoForgery` excludes exactly a forgery
  (`noForgery_excludes_forgery`) (Stage 53); `LeanChat.Security.Bytes` — what is proved about the
  bytes: an honest send's bytes are sealed to the recipient's genuine encryption subkey
  (`sent_bytes_sealed`), and the limit, that the symbolic secrecy ignores what is on the network
  (`secrecy_ignores_wire`; byte-level secrecy is IND-CCA, not stated in Lean) (Stage 54);
  `LeanChat.Security.Contacts` — contacts in the run: every contact operation is `pin`, `adopt` or
  `unpin` steps of `Exec` for each key of the profile, and keeps `contactsIntegrity`
  (`addContact_exec`, `removeContact_exec`, `shrink_exec_keys`, `applyRotation_exec`; a user's own
  rotation, `rotate_contacts`), with its witness `contactsIntegrity_initial` (Stage 56).
-/
