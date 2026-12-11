# Red-team findings and their resolution

A red-team audit of revision `206ec22` (Stage 45, 2026-12-07; live confirmations 2026-12-09) found
seven issues, F1–F7. None touched the cryptographic core: each lived where the proofs did not reach.
That meant the terminal, a recipient's rotation, the dev tools, the server's access control, retired
keys and revoked names. Stages 46–52 resolved them. The plan, the decisions (D24–D32) and what was
built are in [PLAN.md](PLAN.md) §10.5. The report itself is not in the repository.

**To rerun the report:** `lake test -- red-team` runs every reproduction in the report as a
regression test (suites `red-team` and `red-team-live`, in `Test/RedTeam.lean`). Each check is named
by its finding and now fails for the attacker. `lake exe trust-report` checks the reference rules,
the audits that say all code goes through one place.

## Resolution

"Eliminated" means a theorem about the code that runs, or an audited rule, rules the attack out.
"Mitigated" means the attack is narrowed, and what remains is stated in
[SECURITY_PROOF.md](SECURITY_PROOF.md) §5. Every theorem listed uses no assumption beyond those in
[ASSUMPTIONS.md](ASSUMPTIONS.md). (Until S56, the client-as-model theorems also took an unregistered
hypothesis that the client's contacts were the run's pins: round 2, S4.)

| # | Finding (severity) | Stage | Outcome | Theorems and rules | Tests | What remains |
|---|---|---|---|---|---|---|
| F1 | Untrusted strings reach the terminal raw (High) | S46 | **Mitigated** (was "Eliminated" until round 2, S5a). Every line the client prints goes through `Client.Out`, which escapes it. Text from outside is quoted. A line that is not a message cannot start like one. `contact fetch` shows the fingerprint last and asks for its last group, not `yes` (D25). | `Out.Event.lines_safe`, `Out.Event.provenance` (for any sequence of output, so for every command); reference rule "only `Client.Out` prints" | `red-team` F1 (5), `red-team-live` F1; `safe-output`, `safe-output-server`, `reference-rules` | A line wider than the terminal is wrapped by the terminal, and the wrapped part can look like anything: a long quoted string from outside, or a contact's long message line, can wrap into what looks like another message's heading (round 2, S5a; the client does not wrap lines itself, by decision, D48). The output of `lean-chat dev` is not covered. |
| F2 | A recipient's rotation desynchronizes counters (High) | S47 | **Eliminated.** Counters, held messages and skips are kept per (sender key, receiving key), as in the model (D26). A held message that fails when its turn comes is reported, never dropped (D27). The deployed multi-key `inbox` is a run of the model. | `accept_next_other`, `release_other_key`, `release_accounted`; `accept_exec_keys`, `release_exec`, `receiveOne_exec` (under `localStateIntegrity` for each key) | `red-team` F2.3 (3), `red-team-live` F2 (2); `streams`, `streams-online` | Order across the recipient's rotation: the two streams are each in order, but the server chooses how they interleave. |
| F3 | Dev tools put the chat tag on any data (Medium) | S48 | **Eliminated within lean-chat.** `dev pgp-sign` and `dev seal` sign without a tag by default. With `--chat-tag`, they refuse an envelope or a notice (D28). Only `compose` and `rotateTo` make protocol signatures. | `signPlain_no_tags`, `devSignTagged_not_received`; reference rules for the chat and rotation tags | `red-team` F3 (2); `signing-domain`, `reference-rules` | Signing envelope bytes by hand with gpg and the lean-chat notation is outside lean-chat: it is the assumption `signatureDomain`. |
| F4a | Anyone can push a mailbox's messages out (Medium) | S49 | **Eliminated for an honest server.** Nothing is evicted. A full mailbox refuses new posts (507), and the sender's outbox keeps the message and says why (D30). Only the mailbox key deletes. | `stored_until_deleted`, `delete_authorized`, `handle_deleted` | `red-team-live` F4a (2); `mailbox-access` | A flood still blocks new posts until the owner reads, but the sender is told. Posts stay anonymous (by choice, D30). |
| F4b | Anyone can read any mailbox; global ids (Medium) | S49 | **Eliminated for an honest server.** Reads need a signature by the mailbox key over a one-time challenge. Ids are per mailbox. | `read_authorized`, `read_single_use`, `read_isolated`, `signAccess_no_tags` | `red-team-live` F4b (2); `mailbox-access` | The server itself sees who posts to which mailbox, and when (§5, metadata). |
| F4c | Unbounded resources; one global lock (Medium) | S50 | **Mitigated.** Bytes per mailbox, registrations per address and open challenges are limited. Parsing and key checks run outside the lock. | `commit_prepare` (the split changes no answer) | `red-team` F4c; `server-resources` | A distributed flood of registrations. Signature checks against stored keys stay under the lock. |
| F4d | Name squatting (Medium) | S50 | **Mitigated** by D25: a name on the server proves nothing. The user checks the fingerprint, and typing `yes` pins nothing. | none (availability and user behaviour) | `red-team-live` F4d (2); `online-chat` | Anyone can still take a free name. A user who does not check fingerprints can be fooled (`keyBinding`). |
| F5 | A retired key stays a rotation authority; a failed publish leads to a second rotation (Medium-Low) | S51 | **Mitigated.** A key names one successor (D31). A contact that sees two notices from one key naming different keys suspends the contact. Former keys are deleted 30 days after the rotation. `rotate` keeps its notice until published, and `rotate --republish` recovers, even a lost chain. | `Model.two_successors_leaked`, `Security.two_successors_leaked`, `rotSig_unique`, `Exec.rotated_unique`, `applyRotation_conflict` | `red-team` F5 (2), `red-team-live` F5 (4); `rotation-conflict`, `rotation-republish` | A contact who never sees the genuine notice can still be moved by someone who stole the old key before it was deleted, or from a backup. |
| F6 | A revocation locks a name for good (Low) | S51 | **Mitigated.** The operator rebinds a locked name (`lean-chat-server rebind`, offline, logged; D32) after checking the new fingerprint out of band. `keygen` says the certificate locks the name. | none (availability) | `red-team-live` F6 (7); `server-rebind` | Whoever holds a certificate can still lock the name until the operator acts, and contacts must re-pin the new key. |
| F7a | `freshId` uses `IO.getRandomBytes` (Low) | S48 | **Eliminated.** Ids come from `Crypto.Random`. | reference rule "no `IO.getRandomBytes`, no `IO.rand`" | `red-team` F7a; `signing-domain`, `reference-rules` | — |
| F7b | Text-mode signatures accepted (Info) | S48 | **Eliminated.** Chat and rotation signatures must be binary (D29). | `checkChatTag_binary`, `verifyRotation_binary`, `Concrete.receive_binary_aes256` | `red-team` F7b; `signing-domain` | — |
| F7c | The PKESK's cipher ignored (Info) | S48 | **Eliminated.** A chat message's session key must be for AES-256 (D29). | `decryptWithKey_aes256`, `Concrete.receive_binary_aes256` | `red-team` F7c; `signing-domain` | — |

The numbers in brackets count the checks for that finding in the `red-team` suites: 16 in
`red-team` and 20 in `red-team-live`. Some live checks are setup steps for the next.

## Round 2 (2026-12-10, revision `498d2f3`)

The second round examined the specification: the assumptions, the execution model and the
statements of the theorems. It found S1–S5.

| # | Finding (severity) | Status |
|---|---|---|
| S1 | `ReadDerivable` and `RotationDerivable` are false whenever two honest users talk, so the 11 theorems under `Assumptions` are vacuous (Critical, for the claims) | **Eliminated in S53.** The report's Lean proof checked against `498d2f3`. The assumption is now `NoForgery w evs`, a property of the run (`recv` records the bytes accepted). Proved: `assumptions_satisfiable` (a run with an honest delivery and rotation where every assumption holds), `noForgery_excludes_forgery` (the report's run fails it), and `dolevYaoSound` with no assumption. `trust-report`'s witness rule fails if a theorem takes an assumption no witness shows can hold. Tests: `witness-rule`, `protocol-honest` (the witness's hypotheses on real keys), `red-team` (the report's run is real). What remains: the step from "negligible probability" to `NoForgery` of the run that happens is the computational-soundness claim, not proved in Lean; and under `NoForgery`, much of authenticity's content sits in the assumption (SECURITY_PROOF §5). |
| S2 | Concrete `confidentiality` does not mention the bytes (High) | **Confirmed**: `confidentiality_blind_to_wire` checks against the code after S53. Byte-level secrecy is probabilistic (IND-CCA) and cannot be stated in this possibilistic model, so the docs now present confidentiality on the deployed code as symbolic, and the register names IND-CCA as a claim with no Lean counterpart. **Mitigated in S54**: `confidentiality` is stated of the run's own abstraction (built from its bytes), not "some trace"; proved on bytes: an honest send's bytes are one PKESK for the recipient's genuine encryption subkey and the SEIPD encryption of the signed envelope (`compose_bytes`, `sent_bytes_sealed`); the limit is a theorem (`secrecy_ignores_wire`, after the report's `confidentiality_blind_to_wire`). Tests: `protocol-honest` (one PKESK for Bob's subkey, plaintext absent), `red-team` (S2: sealed for Bob alone). What remains: byte-level secrecy itself (IND-CCA), named, not proved. |
| S3 | Access signatures name no server; the client signs a server-chosen delete (Medium) | **Confirmed** from the code. D30's access statement names no server, so a hostile server Alice also uses can relay an honest server's challenges: her signatures then read her mailbox there and delete all of it. Anyone on the path of a plain `http://` connection can do the same. The client also deletes up to the server's `next`. Also found: the same `next` is the client's cursor, so an attacker on a plain `http://` path can make it skip messages. **Eliminated in S55** (D39–D41). The access statement (`"LCa2"`) names the server's URL, and the server accepts only its own (`--public-url`, by default its listen address): `authorize_other_server`, `accessFor_audience`. The cursor, and what the client deletes, come from the ids it received, never the server's `next`: `pageCursor_received`. Plain HTTP only on loopback, in the client (`Url.parseServer`, `Net.request`) and the server (`Config.check`). Tests: `red-team` S3 (4: the relay refused, read and delete, on two server states; the cursor), `red-team-live` S3 (8: the report's proxy as a hostile server that relays an honest server's challenges and claims `next = 10^9`, both signatures refused by the honest server, the message still there; the refusals of plain HTTP), `server-api`, `mailbox-access`. What remains: a URL is worth what TLS makes it (no theorem covers TLS); a hostile server can still drop its own users' messages. |
| S4 | The `*_exec` theorems assume the client's contacts are the model's pins (Medium-Low) | **Confirmed**, and worse than reported: as stated (`Client.pinned contacts = pinsOf w evs B`, an equality of lists), the hypothesis is false after a contact's rotation, since the client keeps the contact's place and the model appends the new pin; so the `*_exec` theorems stopped applying to a client once any of two or more contacts rotated. It is not in ASSUMPTIONS, and no theorem shows the contact operations keep it. The model cannot pin a key during a run (D23's "pin the key again"), nor carry a user's pins to their own new key; and after a re-pin the per-person guarantee cannot be stated. **Eliminated in S56** (D42–D46). The hypothesis is now `Environment.contactsIntegrity` (agreement by lookup, names and fingerprints unique), registered, with the witness `contactsIntegrity_initial`, and `trust-report` lists it. `Exec.pin` makes a pin during the run, under `keyBinding`, now a property of the run; a user's own rotation carries the pins. Every contact operation is proved to keep it, as the steps it is, for every key of the profile (`Security.Contacts`): `addContact_exec` (pin), `removeContact_exec` (unpin), `shrink_exec_keys` with `applyRevocation_shrinks`, `applyKeyBlock_shrinks`, `applyRotation_conflict_shrinks` (unpin), `applyRotation_exec` (adopt), `rotate_contacts`. Per person, `pins_owned` and `authenticity_person` ask only about the chain of the sender's pin (`pinChain`), so a re-pin restores the guarantee. Tests: `contacts-exec` (13: every operation on real keys, the contacts agreeing with the pins), `red-team` S4 (2: lists differ and lookups agree after a rotation; a re-pin empties the chain), `trust-boundary`. What remains: `contactsIntegrity` itself, which is about the disk (`contacts.json` changed only by lean-chat, never rolled back). |
| S5 | Minor items (Low / Info) | **S5a, confirmed and accepted** (D48): the line theorems are about printed lines, and the terminal wraps long ones; checking it found that a contact's long message line wraps too, so a contact can make a fake heading appear. F1 is relabelled "Mitigated", and SECURITY_PROOF §5 states it. **S5b, confirmed, planned as S57** (D47): `unsafeChar` will also escape the Unicode line and paragraph separators and every invisible format character (categories Zl, Zp, Cf). **S5c, not planned** (D49): the witness rule (S53) checks that assumptions can hold; a hypothesis tying the client to the run without being registered would still pass `trust-report`. |

Until S53, S1 touched one entry in round 1's "Theorems and rules" column: F5's
`Security.two_successors_leaked` takes `Assumptions`, so it was vacuous. With S53 it holds for every
run in which nothing was forged, as the other theorems under `Assumptions` do. The other theorems in
that column took no assumption, or only `localStateIntegrity`, and were never affected. Since S53,
the client-as-model theorems (`accept_exec`, `receiveOne_exec`, …) extend the run by two events per
message shown: the bytes handed over, then the delivery.

S3 touched F4a and F4b. Their theorems (`read_authorized`, `delete_authorized`,
`stored_until_deleted`) held, but until S55, "eliminated for an honest server" held only for a user
of one server, over HTTPS. Since S55 it holds for a user of several servers, and plain HTTP is
allowed only on loopback.

## The report's headline, revisited

The report said: "The proved guarantees are about what `Core.receive` accepts. The user sees what
the terminal shows." Both halves are now proved, as far as a line of text goes:
- `Out.Event.provenance` says that a line starting like a message comes from a message `receive`
  accepted;
- `receiveOne_exec` says that the deployed `inbox`, with every key a profile holds, is a run of the
  model that `accept_exec` covers.

The report's other theme was that an honest server gave users little. §4b of SECURITY_PROOF now
states what an honest server adds, with theorems about the server's own code: reads and deletions
need the owner, nothing is evicted, and ids reveal nothing across mailboxes.
