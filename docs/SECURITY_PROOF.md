# What lean-chat's security proof says

This document states, in English, what is proved about lean-chat, under which assumptions, and
what is not claimed. Each statement names the Lean theorem it renders. Everything named here is
checked by Lean when `lake build` runs. The audit `lake exe trust-report` prints each theorem's
assumptions and axioms (see [How to check](#how-to-check)). For readers who verify protocols,
[PROTOCOL_MODEL.md](PROTOCOL_MODEL.md) has sequence diagrams of every modelled interaction and the
theorem statements in Lean.

> **Being updated (stages 31–34, `docs/PLAN.md` §10.1).** Messages are now numbered. Check 6
> compares the message's sequence number with the one expected from its sender, instead of looking
> it up in a seen-set; the envelope, and the model's `sent` and `delivered` events, carry the number.
> Stage 31 re-proved every theorem below in that form. Stage 32 added skips, Stage 35 archiving, and
> Stage 36 a seventh check (the signed time within 30 days of the receiver's clock, with the theorems
> `delivered_fresh` and `delivered_within`). This document still describes the seen-set, and stage
> 34 brings it up to date, with the new ordering theorem.

## In one paragraph

Consider an attacker who controls the network and the relay server, holds the keys of any users it
has compromised, and can get honest users' keys to sign anything outside lean-chat. Against such an
attacker, if Alice and Bob are not compromised:

- **Only Bob can read what Alice sends him.**
- **What Bob's client shows as coming from Alice, Alice sent to Bob,** with the same id, time and
  text.
- **Bob's client shows each message at most once.**

These are proved first for a symbolic (Dolev–Yao) model that runs lean-chat's own protocol code. They
are then carried over to the deployed code on bytes, under a short list of named assumptions. The
main one says the cryptography behaves like its symbolic model.

## 1. The symbolic model (`LeanChat/Model/`)

**Messages** are terms (`Model.Msg`): agent names, ids (nonces), texts, numbers, keys, tags, pairs,
encryptions and signatures. Encryption hides its content unless the key that undoes it is known.
Signatures hide nothing, but only the signer can make them. Texts and ids are unguessable: the
attacker has one only if it learns it or invents it.

**A lean-chat message** from Alice to Bob, at this level, is the envelope ⟨Alice, Bob, id, time,
text⟩. Alice signs it with the chat tag; the signed envelope is encrypted under a fresh session
key, and that session key is encrypted to Bob's public key. This is what `Core.compose` produces when
run on terms (`Model.Symbolic`). It is the same function the client runs on bytes.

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
- an honest user sends a message: it runs `Core.compose` with a fresh id, session key and text;
- an honest user's client receives anything the attacker can build, running **`Core.receive`**, the
  client's code with its six checks;
- an honest key signs something outside chat.

The client's seen-set is read from the run: everything that client has delivered.

The model allows honest runs (`honest_run_possible`): Bob can receive what Alice sent. The theorems
are therefore not true merely because nothing can happen.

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
  honest Alice, with id *n*, time *τ* and text *t*, then Alice sent exactly that message, with that
  id, time and text, to Bob.
  - This holds even though Alice's key signs whatever the attacker likes outside chat. The chat
    tag is enough domain separation.
- **No replay** (`Model.no_replay`, from `deliveries_le_one`). A client delivers a given id from a
  given sender at most once, whatever the time and text.
- **Injective agreement** (`Model.injective_agreement`) combines the last two: each delivery from
  an honest sender matches one of that sender's sends, and is the only delivery of it.

**Why each check is there** (`Model.Attacks`). Each attack below is an explicit run against a copy
of `Core.receive` with one check removed. The real `Core.receive` refuses each one.

| Check removed | What goes wrong |
|---|---|
| Check 5 (to = me) | A compromised Bob forwards Alice's signed message to Carol, and Carol accepts it as Alice's message to her |
| Check 3 (chat tag) | A signature Alice made outside chat is accepted as a chat message |
| Check 6 (seen-set) | The same message is delivered twice |

## 3. From the model to the deployed code

**Runs of the deployed code** (`Security.Exec`, in `LeanChat/Security/Execution.lean`) are over
bytes. A deployment (`World`) gives:
- each user's key, under its lean-chat fingerprint;
- who is honest;
- whose keys the attacker has;
- what each user has pinned.

In a run:
- the attacker puts any bytes on the network;
- an honest user runs `Concrete.compose`, the OpenPGP code, to a contact it has pinned;
- an honest client runs `Concrete.receive` on any bytes, with its pinned contacts and a seen-set
  that holds what it has delivered;
- an honest key signs anything outside lean-chat.

This model contains no assumption.

**The client is that receiving step.** `Security.accept_exec` proves that `Client.accept` is the
receiving step of `Exec`. `Client.accept` is the function that `lean-chat open`, `inbox` and
`chat` run. The proof needs one thing: the client's saved state must record what it has delivered.
That is the assumption `localStateIntegrity`.

**The bridge** is the assumption `DolevYaoSound`. Every run of the deployed code has a symbolic run
with the same sends and deliveries, in the same order, in which the attacker holds exactly the
compromised keys. The symbolic run's ids and texts stand for byte strings. Two messages that both
say "hello" are still two different symbolic texts.

**The theorems about the deployed code** (`LeanChat/Security.lean`):

- **Authenticity** (`Security.authenticity`, under `Assumptions`). If honest Bob's client delivers
  a message as from honest Alice, with id, time and body, then Alice's client sent exactly that to
  Bob.
- **Delivered only to the recipient** (`Security.delivered_only_to`, under `Assumptions`). A message
  an honest user sent, identified by sender and id, is delivered as such only by its recipient,
  with its time and body.
- **Confidentiality** (`Security.confidentiality`, under `Assumptions`). The run's symbolic
  counterpart keeps the text of every message to an honest recipient secret, and only that
  recipient delivers it.
  - What this means for the bytes is exactly what `DolevYaoSound` asserts. Section 5 discusses
    this.
- **No replay** (`Security.no_replay`, `Security.deliveries_le_one`), **with no assumption at all**.
  An honest client never delivers a given id from a given sender twice. This follows from the
  concrete code's check 6. With `accept_exec`, it holds for the real client as long as its state
  is intact.

## 4. The assumptions

Each assumption is a named Lean proposition under `LeanChat.Trust`, taken as an explicit hypothesis.
There is no `axiom` in the project, and `trust-report` fails the build if one appears. The full
register, with justifications, is [ASSUMPTIONS.md](ASSUMPTIONS.md). In short:

| Assumption | In words |
|---|---|
| `keyBinding` | The key you pinned for a contact is really theirs. You checked the fingerprint with them out of band. |
| `localSecrecy` | Honest users' secret-key files are not read by the attacker. |
| `rngFresh` | Message ids from the OS random generator do not repeat. |
| `signatureDomain` | Honest keys never make chat-tagged signatures outside lean-chat. |
| `localStateIntegrity` | A client's saved state is never rolled back, and a key is used from one profile only. |
| `DolevYaoSound` | The cryptography (Ed25519, X25519/ECDH with AES key wrap, OpenPGP's SEIPD with MDC) behaves like its symbolic model, given fresh randomness. |
| `Contracts.*` | The C primitives compute the right functions. These are used by the correctness proofs of the codecs and of encryption, not by the security theorems above. |

Beyond these, the trusted base is listed in [ASSUMPTIONS.md](ASSUMPTIONS.md) ("Outside the formal
register"). It covers:
- the Lean kernel, compiler and runtime;
- the bundled clang;
- the vendored C libraries;
- the operating system.

## 5. What is not claimed

- **Metadata is not hidden from the server.** The server sees who sends to whom, when, and how long
  each message is. TLS hides this only from onlookers on the network, and no theorem uses TLS.
- **No delivery guarantee.** The attacker controls the network and the server, so it can drop,
  delay or reorder messages. The theorems say what is delivered is genuine, not that anything is
  delivered.
- **No forward secrecy, no post-compromise security.** If a user's key is compromised, all messages
  sent to that user can be read, past and future. The proof shows this is unavoidable in this
  design: `text_analz_of_bad`. A compromised key also lets the attacker send messages as that user.
- **No deniability.** Messages are signed, so a recipient can show others that the sender signed
  them.
- **Times are the sender's claims.** Authenticity says the delivered time is the time the sender put
  in the message, not that it is accurate. A message can be delivered long after it was sent, and
  it is still accepted once.
- **Confidentiality is about learning, not guessing.** The symbolic statement says the attacker
  cannot derive the text from what it sees. It does not measure how guessable a text like "yes" is.
  For bytes, the claim rests on `DolevYaoSound`, which is justified computationally only for
  standard notions: an attacker cannot tell which of two equal-length texts was sent. Message length
  is visible.
- **The bridge is an assumption.** The symbolic proofs run the client's own `Core.compose` and
  `Core.receive`. The OpenPGP encoding and the cryptography are related to the symbolic terms only
  through `DolevYaoSound`. It is not proved in Lean, and it covers neither side channels (timing,
  power) nor bugs in the C libraries.
- **Pinning must be done right.** If you accept a key without checking its fingerprint with the
  contact (`keyBinding` fails), the server can impersonate the contact.
- **One device per key.** Using a key from two profiles, or restoring an old backup of a profile,
  breaks `localStateIntegrity`. A message could then be delivered again.
- **Not modelled:**
  - key expiry and revocation (the client checks expiry, but the theorems do not mention it);
  - passphrases;
  - group chats;
  - the server's own behaviour, which is assumed to be the attacker's.

## How to check

```bash
lake build                      # checks every proof, including LeanChat.Security
lake exe trust-report           # assumptions, the theorems of LeanChat.Security with what each
                                # takes and its axioms; fails on any axiom, sorry or stray extern
lake test -- trust-boundary     # the same audit, and that ASSUMPTIONS.md names every assumption
```

Every theorem's axioms are only `propext`, `Classical.choice` and `Quot.sound`, Lean's standard
axioms.
