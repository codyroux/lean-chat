# What lean-chat's security proof says

This document states, in English, what is proved about lean-chat, under which assumptions, and
what is not claimed. Each statement names the Lean theorem it renders. Everything named here is
checked by Lean when `lake build` runs. The audit `lake exe trust-report` prints each theorem's
assumptions and axioms (see [How to check](#how-to-check)). For readers who verify protocols,
[PROTOCOL_MODEL.md](PROTOCOL_MODEL.md) has sequence diagrams of every modelled interaction and the
theorem statements in Lean.

## In one paragraph

Consider an attacker who controls the network and the relay server, holds the keys of any users it
has compromised, and can get honest users' keys to sign anything outside lean-chat. Against such an
attacker, if Alice and Bob are not compromised:

- **Only Bob can read what Alice sends him** (for the deployed code: symbolically; see below).
- **What Bob's client shows as coming from Alice, Alice sent to Bob,** with the same id, number,
  time and text.
- **Bob's client shows each message at most once.**
- **Bob's client shows Alice's messages in the order she wrote them, with nothing missing in
  between,** except gaps Bob chose to skip after his client told him a message was missing.
- **A message signed more than 30 days before Bob's clock is not shown,** so the server cannot hold
  one back for months and deliver it later.

These are proved first for a symbolic (Dolev–Yao) model that runs lean-chat's own protocol code. They
are then carried over to the deployed code on bytes, under a short list of named assumptions. The
main one (`NoForgery`) is about the run the theorems are applied to: nothing in it was forged.
Whatever an honest client accepted in it, the symbolic attacker could have built. Cryptography says
that, for an efficient attacker, the run that happens is such a run with overwhelming probability;
that step is not proved in Lean (§5). Every assumption is shown to be able to hold
(`assumptions_satisfiable`), and `trust-report` checks that it stays so.

Confidentiality carries over less far than the others. For the deployed code it is proved of the
run's symbolic counterpart: the attacker of that counterpart never learns the text. That the bytes
on the network reveal nothing about the text beyond its length is the security of the encryption
(IND-CCA of ECDH with AES key wrap and of SEIPD with its MDC): a computational claim, named in §4,
that this possibilistic Lean model cannot state, and does not prove (red-team round 2, S2).

> **Red-team round 2, S1 (2026-12-10), fixed in Stage 53.** Until Stage 52 the cryptographic
> assumption (`ReadDerivable`, `RotationDerivable`) was stated of *every* run of the concrete code.
> Nothing bounds that code's attacker, and a valid forgery exists as a byte string even though no
> one can compute it. So the assumption was false whenever two honest users talk, and the theorems
> that took it were vacuous: `authenticity`, `confidentiality`, the ordering theorems and the
> rotation theorems. It is now a property of one run (`NoForgery`). A run with a forgery fails it
> (`noForgery_excludes_forgery`), runs with honest deliveries satisfy it
> (`assumptions_satisfiable`), and `trust-report` requires such a witness for every assumption a
> theorem takes. Under `NoForgery`, much of authenticity's content is in the assumption: the theorem
> is the symbolic one, carried over by a proved bridge, for runs in which nothing was forged. That
> is the usual shape of a computational-soundness result.

## 1. The symbolic model (`LeanChat/Model/`)

**Messages** are terms (`Model.Msg`): agent names, ids (nonces), texts, numbers, keys, tags, pairs,
encryptions and signatures. Encryption hides its content unless the key that undoes it is known.
Signatures hide nothing, but only the signer can make them. Texts and ids are unguessable: the
attacker has one only if it learns it or invents it.

**A lean-chat message** from Alice to Bob, at this level, is the envelope ⟨Alice, Bob, id, number,
time, text⟩. The number counts Alice's messages to Bob: 0, 1, 2, …. Alice signs the envelope with
the chat tag; the signed envelope is encrypted under a fresh session key, and that session key is
encrypted to Bob's public key. This is what `Core.compose` produces when run on terms
(`Model.Symbolic`). It is the same function the client runs on bytes.

**The attacker** sees everything sent, and knows every public key and the private keys of the
compromised agents (`bad`). From that it can:
- take pairs apart;
- read signed content;
- decrypt with keys it has learned;
- build new messages from what it knows (`analz`, `synth`);
- invent fresh ids, texts and session keys.

It can also have any honest key sign anything **with a tag other than the chat tag** (the `oracle`
rule), because users also use their keys with gpg.

**A run** (`Model.Trace`) is any sequence of these steps:
- the attacker sends something it can build;
- the attacker invents a fresh value;
- an honest user sends a message: it runs `Core.compose` with a fresh id, session key and text, and
  the next number for that recipient;
- an honest user's client receives anything the attacker can build, at any reading of its clock,
  running **`Core.receive`**, the client's code with its seven checks;
- an honest key signs something outside chat;
- an honest user skips a gap: it gives up on the missing messages from a sender, and its client then
  expects the number after them.

The number a client expects from each sender is read from the run: one more than the last message it
delivered from that sender, or where its last skip put it.

The model allows honest runs (`honest_run_possible`): Bob can receive what Alice sent. The theorems
are therefore not true merely because nothing can happen. The same holds of the deployed code under
its assumptions (`assumptions_satisfiable`, §3).

**The seven checks.** Bob's client accepts a message only if:
1. it decrypts with Bob's key, intact;
2. its signature verifies under the key Bob pinned for the sender it names;
3. the signature was made for lean-chat (the chat tag);
4. the sender it names is the owner of that key;
5. it is addressed to Bob;
7. it was signed at most 30 days before Bob's clock, and at most 5 minutes after it;
6. its number is the one Bob expects from that sender. A lower number is a replay. A higher one is
   early: an earlier message is missing, so the client holds this one and shows it once the gap is
   filled or skipped.

Check 7 runs before check 6, so a message refused for its time is never held.

## 2. The symbolic theorems (`LeanChat/Security.lean`, namespace `Symbolic`)

In every run:

- **Confidentiality** (`Model.confidentiality`). If an agent sent text *t* to an honest Bob, then
  the attacker never learns *t*. No client but Bob's ever delivers a message with text *t*.
  - The sender may be anyone; only honest users send.
  - Supporting results:
    - honest private keys never appear in the traffic (`priEK_parts_spies`, `priSK_parts_spies`);
    - the session key of a message to an honest recipient is never learned (`sessKey_secret`).
  - The hypothesis is needed: a message to a compromised agent is read
    (`text_analz_of_bad`, `sessKey_analz_of_bad`).
- **Authenticity** (`Model.authenticity`). If honest Bob's client delivers a message as from an
  honest Alice, with id *n*, number *q*, time *τ* and text *t*, then Alice sent exactly that
  message to Bob.
  - This holds even though Alice's key signs whatever the attacker likes outside chat. The chat
    tag is enough domain separation.
- **No replay** (`Model.no_replay`, from `deliveries_le_one`). A client delivers a given number from
  a given sender at most once.
- **Injective agreement** (`Model.injective_agreement`) combines the last two: each delivery from
  an honest sender matches one of that sender's sends, and is the only delivery of it.
- **Ordered delivery** (`Model.delivered_prefix`). From an honest sender, if Bob never skipped a
  gap, what Bob's client delivered from Alice is a *prefix* of what Alice sent to Bob: the same
  messages, in the same order, none missing in between and none added. Only Alice's most recent
  messages can still be on their way.
  - With skips (`Model.delivered_except_skips`): every number below the one Bob expects from Alice
    is either a message Bob delivered, exactly as Alice sent it, or inside a gap Bob skipped.
  - Supporting results: Alice numbers her messages to Bob 0, 1, 2, … (`sent_numbered`), and the
    numbers Bob delivers from any sender strictly increase (`delivered_increasing`).
- **Rotation is authentic** (`Model.rotation_authentic`, Stage 43). If Bob's client moves Alice's
  contact to a new key because of a rotation notice, and Alice's key was not compromised, then
  Alice made that notice, naming that key. An attacker without her key cannot move her contacts to a
  key of its choosing. With her key it can (`adopted_of_bad`).
- **A key names one successor** (`Model.two_successors_leaked`, Stage 51, D31). An honest client
  never has one key name two different successors (it may sign the same notice again). So if
  notices by Alice's key naming two different keys exist, her key is compromised. Concretely
  (`Security.two_successors_leaked`): if honest clients moved from Alice's key to two different keys,
  that key is leaked. A client that has moved from a key and is shown a notice from it naming
  another key suspends the contact (`Client.applyRotation_conflict`), whichever notice came first.
- **Freshness** (`Model.delivered_fresh`, `delivered_within`). A message is delivered only at a clock
  reading at most 30 days after its signed time. From an honest sender, it was also sent with that
  signed time.

**Why each check is there** (`Model.Attacks`). Each attack below is an explicit run against a copy
of `Core.receive` with one check removed. The real `Core.receive` refuses each one.

| Check removed | What goes wrong |
|---|---|
| Check 5 (to = me) | A compromised Bob forwards Alice's signed message to Carol, and Carol accepts it as Alice's message to her |
| Check 3 (chat tag) | A signature Alice made outside chat is accepted as a chat message |
| Check 6 (the number) | The same message is delivered twice; Alice's second message is shown before her first; her first is lost and nobody notices (`replay_attack`, `reorder_attack`, `drop_attack`) |

## 3. From the model to the deployed code

**Runs of the deployed code** (`Security.Exec`, in `LeanChat/Security/Execution.lean`) are over
bytes. A deployment (`World`) gives:
- each user's key, under its lean-chat fingerprint;
- who is honest;
- whose keys the attacker has;
- what each user has pinned.

In a run:
- the attacker puts any bytes on the network;
- an honest user runs `Concrete.compose`, the OpenPGP code, to a contact it has pinned, numbering
  the message with how many it sent that contact before;
- an honest client runs `Concrete.receive` on any bytes, at any clock reading, with its pinned
  contacts and the numbers it expects (how many messages it delivered from each sender, from its last
  skip on);
- an honest key signs anything outside lean-chat;
- an honest user skips a gap.

This model contains no assumption.

**The client is those steps.** Each theorem below also takes `contactsIntegrity`: the profile's
contacts are the run's pins of the key in use, by lookup. Until Stage 56 this was an unregistered
hypothesis, stated as an equality of lists, which failed once a contact rotated while another was
pinned (red-team round 2, S4). It is now registered, holds for a new profile
(`contactsIntegrity_initial`), and every contact operation keeps it, as the steps of `Exec` it is
(`Security.Contacts`, Stage 56):
- `contact add` and `contact fetch` are a `pin` step: an out-of-band pin, which `keyBinding` covers;
- `contact remove` is `unpin` steps;
- a rotation applied is an `adopt` step, with the premises `applyRotation` checks;
- a revocation recorded and the suspensions (D23, D31) only stop keys being used: `unpin` steps;
- the user's own rotation gives the new key the old key's pins (D44).

Each is taken for every key of the profile. What remains assumed is the disk: `contacts.json` changes
only through lean-chat.
- `Security.accept_exec`: `Client.accept` is the receiving step. It is the function that
  `lean-chat open`, `inbox` and `chat` run, also on held messages. It needs the client's saved inbox
  to record what it delivered (`localStateIntegrity`).
- A profile that rotated reads with its current key and its former ones (Stage 47). Its inbox counts
  per sender *and receiving key*, as the run does, so one inbox serves all its keys:
  `Security.receiveOne_exec` proves that the step `inbox`, `open` and `chat` run for each message
  (the message, then the held messages whose turn came), with any of the profile's keys and in any
  interleaving, extends the run by one receiving step per message shown, in the order shown, and
  keeps `localStateIntegrity` for every key. A held message that fails when its turn comes is
  reported, never dropped silently (`Client.release_accounted`), and one held for a key is never
  retried with another (`Client.release_other_key`).
- `Security.skip_exec`: `lean-chat skip` (`State.skipGap`) is the skipping step, under the same
  assumption; `Security.skipRelease_exec` covers the skip with the messages it releases.
- `Security.send_exec`: the client's sending (`State.prepareSend`, what `send` and `chat` run) is
  the sending step with the right number. It needs the client's sent counters to record what it sent
  (`sendStateIntegrity`). `seal` takes its number the same way (`takeSeq`), without the outbox,
  since its message leaves as a file.
- `Security.archive_integrity`: archiving old messages (`lean-chat archive`) changes no counter, so
  it needs no step at all.

**The bridge** is `DolevYaoSound`. Every run of the deployed code in which nothing was forged
(`NoForgery`) has a symbolic run with the same sends, deliveries, skips, rotations and adoptions, in
the same order, in which the attacker holds exactly the compromised keys. The symbolic run's ids and
texts stand for byte strings. Two messages that both say "hello" are still two different symbolic
texts.

The bridge is a theorem with no assumption (`Security.dolevYaoSound`, Stages 37–40 and 53), proved by
building the symbolic run from the real one:
- **Reading bytes as terms** (`Security.readWire`). The simulator reads a message the way its
  recipient's client does: it decrypts it with the recipient's key, reads the signed envelope, and
  builds `sealed B k (sign A ⦃tag, envelope⦄)`. Each step of a run owns the indices of its position,
  so a message an honest user composed reads with that send's indices, and anything else with fresh
  ones (`Security.abstract`, `Security.readingAt`).
- **Honest steps simulate** (proved, from the primitive contracts). What `Concrete.compose` produces
  reads as what the symbolic `Core.compose` produces (`compose_read`), and whatever
  `Concrete.receive` accepts reads as a term the symbolic `Core.receive` accepts, with the same
  envelope (`receive_read`). Counters, freshness and the observed events carry over.
- **The attacker's messages** are the part that is assumed, of the run at hand: `NoForgery`, each
  message an honest client accepted in it reads as a term the attacker could have built, and each
  rotation notice adopted is one it could have built. The run records the bytes each client accepted
  (`recv` takes the `wire` event just before it). Cases of it are proved, step by step: a message
  whose sender's key is leaked (`readDerivable_leaked`), a replay of an honest message to its
  recipient (`readDerivable_replay`), a notice from a leaked key or one its owner made. What is
  left (`NoForgeryRest`) is a message from an honest sender that is not a replay, or a notice an
  honest key never made. Accepting a new envelope from Alice would be a forgery of her Ed25519
  signature; reading a re-encryption of her envelope would need its plaintext or session key. These
  are exactly the unforgeability and IND-CCA security of the primitives.
- **The assumptions can hold** (`Security.assumptions_satisfiable`, Stage 53). Under the primitive
  contracts, for keys as `keygen` makes them, there is a deployment and a run in which Alice sends,
  Bob delivers, Alice rotates and Bob adopts, and `Assumptions` holds. **And they exclude exactly a
  forgery** (`Security.noForgery_excludes_forgery`): Bob's client accepting a message Alice could
  compose but never sent is a run of the deployed code, and `NoForgery` fails for it. That run is
  why the assumption cannot be stated of every run (red-team round 2, S1).

**The theorems about the deployed code** (`LeanChat/Security.lean`):

- **Authenticity** (`Security.authenticity`, under `Assumptions`). If honest Bob's client delivers
  a message as from honest Alice, with id, number, time and body, then Alice's client sent exactly
  that to Bob.
- **Rotation is authentic, and pins stay with their people** (Stages 43–45, under `Assumptions`).
  - `Security.rotation_authentic`: if Bob's client moved Alice's contact to a new key because of a
    rotation notice, and the key it moved from is not compromised, Alice's key made that notice.
  - `Security.pins_owned`: a key Bob has pinned, at any point, belongs to someone he pinned out of
    band, as long as no key on that pin's chain (`pinChain`: the keys it was adopted from, back to
    its out-of-band pin) is compromised. Honest users rotate only to keys they own
    (`Exec.rotated_owner`). Since Stage 56 the condition is about that pin's chain, not every
    adoption in the run, so a key Bob pins again out of band, after a suspension (D23), has the
    guarantee again (red-team round 2, S4).
  - `Security.authenticity_person`: a message Bob's client delivers as from Alice was sent by that
    key, and that key belongs to someone Bob pinned out of band. Bob checks a fingerprint once, and
    the guarantee follows his contact's rotations.
- **Delivered only to the recipient** (`Security.delivered_only_to`, under `Assumptions`). A message
  an honest user sent, identified by sender and id, is delivered as such only by its recipient,
  with its number, time and body.
- **Confidentiality** (`Security.confidentiality`, under `Assumptions`). The run's own symbolic
  counterpart, its abstraction built from the run's bytes (Stage 54: not "some trace"), keeps the
  text of every message to an honest recipient secret, and only that recipient delivers it.
  - This is a statement about the symbolic counterpart, not about the bytes. `NoForgery` is about
    what clients accept (integrity); it does not say what the attacker learns from the bytes. That
    is the IND-CCA claim of §4, which is not proved in Lean. Section 5 discusses this.
- **What honest code puts on the network** (`Security.sent_bytes_sealed`, Stage 54, with
  `keyBinding` only). The bytes of each honest send are one PKESK made for the recipient's genuine
  encryption subkey, then the SEIPD encryption of the signed envelope under the session key it wraps
  (`Concrete.compose_bytes`). So lean-chat never puts a message's plaintext on the network, and
  wraps its session key for the recipient alone. The other bytes honest clients send carry no
  message text:
  - rotation notices and revocations name keys;
  - access signatures (Stage 49) sign a nonce, a mailbox, an action and, since Stage 55, the
    server's URL;
  - the outbox re-posts a message's bytes unchanged.

  The client also keeps plaintext on disk (inbox, outbox, archives), which `localSecrecy` covers.
- **Ordered delivery** (`Security.delivered_prefix`, `Security.delivered_except_skips`, under
  `Assumptions`). The same statements as in the model, about the deployed code's runs.
- **With no assumption at all:**
  - **Nothing from a key given up** (`Security.no_delivery_after_unpin`, Stage 44). Once a client
    has recorded a revocation of a contact's key, suspended it, removed the contact, or moved the
    contact to the successor a rotation notice names, it delivers nothing from that key, whatever
    date a message carries, until the key is pinned again.
  - **No replay** (`Security.no_replay`, `Security.deliveries_le_one`). An honest client never
    delivers a given number from a given sender twice.
  - **Increasing numbers** (`Security.Exec.delivered_increasing`). The numbers an honest client
    delivers from a sender strictly increase.
  - **Freshness** (`Security.Exec.delivered_fresh`). An honest client delivers a message only at a
    clock reading at most 30 days after its signed time. With `Assumptions`,
    `Security.delivered_within` adds that an honest sender sent it with that time.

  These follow from checks 6 and 7 of the concrete code. With `accept_exec` they hold for the real
  client as long as its state is intact.

**What the user sees** (Stage 46, no assumption). The theorems above are about what the client
delivers; the user reads a terminal. Every line the client prints is a `Client.Out` event, and
`trust-report` checks that no other code in `LeanChat.Client` prints (a reference rule,
`Audit.References`).
- `Out.Event.lines_safe`: no printed line holds a control character, a line break or a
  bidirectional control. A server's error, a key's user ID, a revocation's reason or a rejected
  message's bytes can neither start a new line nor drive the terminal.
- `Out.Event.provenance`: a printed line that starts like a message (`From `, a chat line's `[`, or
  the indentation of a message's text) is a line of a message the client delivered, of a
  fingerprint, or of a usage text. Any other line that would start like one is shown after `! `.
  So a hostile server, or a contact, cannot make text that passes for a message it did not send.
- Text from outside lean-chat inside a line is shown in quotes, with quotes escaped
  (`Display.quote`).

## 4. The assumptions

Each assumption is a named Lean proposition under `LeanChat.Trust`, taken as an explicit hypothesis.
There is no `axiom` in the project, and `trust-report` fails the build if one appears. The full
register, with justifications, is [ASSUMPTIONS.md](ASSUMPTIONS.md). In short:

| Assumption | In words |
|---|---|
| `keyBinding` | The key you pinned for a contact out of band is really theirs, whether pinned before the run or during it (Stage 56). You checked the fingerprint with them. Keys pinned later by rotation need no such check (Stage 45). |
| `localSecrecy` | Honest users' secret-key files are not read by the attacker. |
| `rngFresh` | Message ids from the OS random generator do not repeat. |
| `signatureDomain` | Honest keys never make chat- or rotation-tagged signatures outside lean-chat. lean-chat itself makes them only when it composes a message or rotates a key: its developer tools sign without a tag unless asked, and never tag an envelope or a notice (Stage 48, checked by `trust-report`). What is left is signing lean-chat data by hand with gpg and the lean-chat notation. |
| `localStateIntegrity` | A client's inbox is never rolled back, and a key receives in one profile only. |
| `sendStateIntegrity` | A client's sent counters are never rolled back, and a key sends from one profile only. |
| `contactsIntegrity` | A client's contacts are changed only by lean-chat, never rolled back (Stage 56). lean-chat's own changes are proved to keep them the run's pins. |
| `wellFormedKeys` | Honest keys are as `lean-chat keygen` makes them (one encryption subkey). Used only to prove the replay case of `NoForgery`. |
| `NoForgery` | In the run at hand, nothing was forged: each message an honest client accepted could have been built by the symbolic attacker, and so could each rotation notice it adopted. The cryptography (Ed25519, X25519/ECDH with AES key wrap, OpenPGP's SEIPD with MDC, fresh randomness) makes this hold with overwhelming probability for an efficient attacker. Until Stage 52 it was stated of every run, which is false (red-team round 2, S1). |
| `Contracts.*` | The C primitives compute the right functions. These are used by the correctness proofs of the codecs and of encryption, not by the security theorems above. |
| IND-CCA (prose only) | The bytes of a message reveal nothing about its text beyond its length to anyone without the recipient's key: ECDH Cv25519 with AES key wrap, and SEIPD with its MDC, are IND-CCA secure, and session keys are fresh. **Not a Lean assumption, and no theorem takes it**: it is what carries symbolic confidentiality to the bytes, which this possibilistic model cannot state (red-team round 2, S2). |

Clocks are not an assumption of any theorem. The freshness theorems are about the clock readings the
run records. What "30 days" means in real time depends on both users' clocks being roughly right.

Beyond these, the trusted base is listed in [ASSUMPTIONS.md](ASSUMPTIONS.md) ("Outside the formal
register"). It covers:
- the Lean kernel, compiler and runtime;
- the bundled clang;
- the vendored C libraries;
- the operating system.

## 4b. What an honest server adds

None of the theorems above needs the server: it is the attacker. Since Stage 49 (red-team F4), an
*honest* server also keeps other users from taking its place. Proved on the server's pure `handle`
(`Server.Api`), with no assumption:
- `read_authorized`, `delete_authorized`, `authorize_ok`: reading a mailbox, or deleting from it,
  succeeds only with a signature by the mailbox's own key over a challenge the server issued for
  that mailbox, still open and unexpired, for that action, **naming this server** (one of its URLs,
  Stage 55); the challenge then closes (`read_single_use`). Anyone may still post to a mailbox: the
  server does not learn who writes to whom.
- `authorize_other_server` (Stage 55, red-team round 2, S3): an access statement that names none of
  the server's URLs is refused, whatever its signature. So a signature the owner's client made for
  one server, even one that relayed this server's challenge, opens nothing here.
- `stored_until_deleted` with `handle_deleted`: a message stays in its mailbox until its owner,
  signing, deletes it. Nothing is evicted: a full mailbox refuses new posts (HTTP 507), and the
  sender's client keeps the message in its outbox and says why.
- `read_isolated`, `stored_other`: what a read of a mailbox returns depends only on that mailbox,
  its key and its challenges; ids are per mailbox, so they reveal nothing of other mailboxes'
  traffic.

So a third party can no longer drop a user's messages by flooding the mailbox, nor read a mailbox's
size, timing or ciphertexts. A flood can still fill a mailbox, but the senders are told.

**Users of several servers, and the network** (Stage 55, red-team round 2, S3). Until Stage 55 an
access statement named no server, so a hostile server that Alice also used, with the same key, could
relay an honest server's challenges and read or empty her mailbox there. Now:
- the client signs the URL it connects to (`Remote.accessFor`, `accessFor_audience`), in canonical
  form, and the server accepts only its own (`--public-url`, by default its listen address), so
  `authorize_other_server` applies;
- the client's cursor, and what it deletes, come from the ids of the messages it received
  (`Online.pageCursor_received`), never from the server's `next`: a server cannot make it skip
  messages, nor sign their deletion unread, by naming a large number;
- plain HTTP is allowed only on loopback, in the client (`Url.parseServer`, and `Net.request` for
  every request) and in the server (`Config.check`). Over plain HTTP, anyone on the path could pass
  the owner's own signatures to the server; on loopback, that is someone on the user's machine,
  which `localSecrecy` already excludes.

What a URL is worth rests on TLS: that the server at an `https://` URL holds the key the client
checks (its pin, or a CA's certificate). No theorem covers TLS. A hostile server can still drop its
own users' messages, as it always could.

Stage 50 (red-team F4c, F4d) bounds what one party can make an honest server hold, and how long one
request can hold up the others. These are limits, not theorems:
- a mailbox holds at most `maxMailboxBytes` (64 MiB by default), as well as `maxMailbox` messages;
- one address registers at most `maxRegistrations` names an hour;
- a mailbox has at most `maxChallenges` open challenges.
The server reads and checks each request (JSON, armor, packets, a new key's signatures) before it
takes its lock. `commit_prepare` proves the two parts together are `handle`, so the theorems above
are about the code the server runs. Someone with many addresses can still register many names, and
names are first come, first served: a name on the server says nothing about who holds it, which is
why contacts are pinned by fingerprint (D25).

## 5. What is not claimed

The red-team findings (F1–F7), and what remains of each, are in [RED_TEAM.md](RED_TEAM.md).

- **Metadata is not hidden from the server.** The server sees who sends to whom, when, and how long
  each message is, and when each user reads. TLS hides this from onlookers on the network, and an
  honest server shows it to no one else (§4b); a hostile one sees everything it relays. Nothing
  pads messages or hides timing. No theorem uses TLS.
- **Delivery is not guaranteed.** The attacker controls the network and the server, so it can drop
  or delay messages. A dropped message is noticed once a later one from the same sender arrives
  (the later ones are held, and the user is told which is missing). The latest messages can be
  dropped unnoticed. A user who skips a gap accepts that those messages are lost; the theorems
  account for every skip. Availability is not claimed even of an honest server: anyone can fill a
  mailbox (posts are anonymous), and new posts to it are then refused until its owner reads it. The
  senders are told, and their messages wait in their outboxes (red-team F4a).
- **No forward secrecy, no post-compromise security.** If a user's key is compromised, all messages
  sent to that user can be read, past and future. The proof shows this is unavoidable in this
  design: `text_analz_of_bad`. A compromised key also lets the attacker send messages as that user.
- **No deniability.** Messages are signed, so a recipient can show others that the sender signed
  them.
- **Times are the sender's claims, within a window.** The delivered time is the time the sender put
  in the message. It is accepted only within 30 days before the receiver's clock (and 5 minutes
  after), but within that window a message can arrive late.
- **Confidentiality on bytes is not proved.** The symbolic statement says the attacker cannot
  derive the text from what it sees. It does not measure how guessable a text like "yes" is, and it
  is not about the bytes: in this model the attacker may put any bytes on the network, so a run in
  which the plaintext is broadcast is still a run, and the concrete statement holds of it just the
  same (red-team round 2, S2; in the project, `Security.secrecy_ignores_wire`: the attacker's
  symbolic knowledge does not change with any bytes added to the network). For the bytes, the claim is IND-CCA
  (§4): an efficient attacker cannot tell which of two equal-length texts was sent. That is a
  probabilistic statement, which a possibilistic model cannot express; it is named, not proved.
  Message length is visible.
- **The cryptography is an assumption about the run.** The symbolic proofs run the client's own
  `Core.compose` and `Core.receive`, and the bridge to the OpenPGP code is proved. What is assumed
  is `NoForgery`: in the run the theorems are applied to, the attacker made no honest client accept
  anything it could not build symbolically. Cryptography gives this only "except with negligible
  probability", for an efficient attacker; the step from there to `NoForgery` of the run that
  happens (unforgeability and IND-CCA, beyond the replay and leaked-key cases that are proved) is
  the computational-soundness claim, not proved in Lean. So the theorems say: in every run in which
  nothing was forged, … They say nothing about a run with a forgery, which is why the assumption
  cannot be about every run (red-team round 2, S1). It covers neither side channels (timing,
  power) nor bugs in the C libraries.
- **Pinning must be done right.** If you accept a key without checking its fingerprint with the
  contact (`keyBinding` fails), the server can impersonate the contact. So can anyone who registered
  the contact's name first: names are first come, first served (red-team F4d). `contact fetch`
  shows the fingerprint last and asks for its last group, so it must be read; `yes` pins nothing.
- **What the user sees is proved line by line** (red-team F1, Stage 46: `Out.Event.provenance`).
  A line longer than the terminal is wrapped by the terminal, and the wrapped part can start with
  anything. So a long quoted text (a server's error, a user ID, a revocation's reason) could be
  padded to look like a new line, and so could a long line of a contact's message: a contact can
  make what looks like another contact's message heading appear (red-team round 2, S5a). The client
  does not wrap lines itself (D48). The output of the developer tools (`lean-chat dev`), which
  dump packets as they are, is not covered. What is escaped (Stage 57, red-team round 2, S5b): the
  C0 controls but tab, DEL, the C1 controls, and the Unicode characters of categories Cf (format:
  bidirectional controls, zero-width spaces and joiners, the byte order mark, the tag characters,
  …), Zl and Zp (the line and paragraph separators), as of Unicode 16.0 (`Display.formatRanges`).
  Emoji joined by a zero-width joiner therefore show with `‍` between them. Lookalike letters
  (a Cyrillic `а` for a Latin `a`) are not escaped: a contact's name is a label the user chose, and
  the fingerprint is what identifies a key.
- **A rotation is only as good as the key that made it.** If a contact's key was already
  compromised when the client adopted a rotation from it, the attacker could have named its own
  key; the theorems then say nothing about that contact (`pins_owned` assumes the keys on the pin's
  chain were not leaked). A revocation for compromise of such a key makes the client stop using the
  keys rotated from it (D23), and asks for a new fingerprint check; once the user pins the key again
  out of band, the guarantee holds again (Stage 56). Since Stage 51 (red-team F5) the
  window is smaller: a client that sees both the genuine notice and the attacker's suspends the
  contact (two successors mean a leaked key), and a former key is deleted 30 days after the
  rotation. What remains: a contact who never sees the genuine notice (the server withholds it, or
  the contact does not use the server) can still be moved by someone who stole the old key before
  it was deleted, or from a backup.
- **A revocation certificate locks the name on the server** (red-team F6). Whoever publishes a
  user's certificate takes the name's key off the server: it names no successor, and the name stays
  taken. Only the server's operator can bind the name to a new key (`lean-chat-server rebind`, D32),
  after checking the new fingerprint with its owner out of band. `keygen` says to guard the
  certificate like the key.
- **Order across your own rotation is not claimed.** After you rotate, a contact's messages to your
  old key and to your new key are two streams (Stage 47). Each is delivered in the order it was
  written, with nothing missing unnoticed, but the server chooses how the two interleave.
- **One device per key.** Using a key from two profiles, or restoring an old backup of a profile,
  breaks `localStateIntegrity` or `sendStateIntegrity`. A message could then be delivered again, or
  two messages could carry the same number.
- **Not modelled:**
  - key expiry and revocation (the client checks expiry, but the theorems do not mention it);
  - passphrases;
  - group chats;
  - the outbox's re-posting, which only repeats bytes the attacker has anyway;
  - the server, which §1–3 take to be the attacker; §4b proves what an honest one adds, on its
    own code, not in the model.

## How to check

```bash
lake build                      # checks every proof, including LeanChat.Security
lake exe trust-report           # assumptions, the theorems of LeanChat.Security with what each
                                # takes and its axioms, the reference rules, and the witnesses
                                # that every assumption can hold; fails on any axiom, sorry,
                                # stray extern, broken rule or assumption without a witness
lake test -- trust-boundary     # the same audit, and that ASSUMPTIONS.md names every assumption
lake test -- witness-rule       # the witness rule, on a fixture that breaks it and on LeanChat
```

Every theorem's axioms are only `propext`, `Classical.choice` and `Quot.sound`, Lean's standard
axioms.
