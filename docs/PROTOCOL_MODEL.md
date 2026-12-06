# lean-chat: the modelled interactions and the theorem statements

This document is for readers who know protocol verification: Dolev–Yao models, Paulson's
inductive method, Lowe's agreement properties. It has a sequence diagram for every interaction
the formal model contains, at both the symbolic level (`LeanChat.Model`) and the concrete level
(`LeanChat.Security`). It then outlines every theorem statement, in Lean, without proofs.

[SECURITY_PROOF.md](SECURITY_PROOF.md) says the same things in plain English, and
[ASSUMPTIONS.md](ASSUMPTIONS.md) is the register of assumptions. `docs/PLAN.md` §5–§6 gives the
design. The Lean sources are the authority. Every statement below is copied from them, and
`lake build` checks them.

> **Being updated (stages 31–34, `docs/PLAN.md` §10.1).** Messages are now numbered. Check 6
> compares the message's sequence number with the one expected from its sender, instead of looking
> it up in a seen-set; the envelope, and the model's `sent` and `delivered` events, carry the number.
> Stage 31 re-proved every theorem below in that form. Stage 32 added skips, Stage 35 archiving, and
> Stage 36 a seventh check (the signed time within 30 days of the receiver's clock, with the theorems
> `delivered_fresh` and `delivered_within`). This document still describes the seen-set, and stage
> 34 brings it up to date, with the new ordering theorem.

**Contents**

1. [Conventions](#1-conventions)
2. [The protocol in one message](#2-the-protocol-in-one-message)
3. [The symbolic model](#3-the-symbolic-model)
4. [Symbolic interactions](#4-symbolic-interactions)
5. [Attacks against weakened receivers](#5-attacks-against-weakened-receivers)
6. [Concrete interactions](#6-concrete-interactions)
7. [Theorem statements](#7-theorem-statements)
8. [Modelling choices worth knowing](#8-modelling-choices-worth-knowing)

---

## 1. Conventions

* **Traces.** A trace is a `List Event`, newest event first, as in Paulson's work. In the diagrams,
  time runs from top to bottom, so a trace reads from the bottom of a diagram up.
* **Runs.** `Run rcv bad evs` says that `evs` is a run in which honest clients receive with `rcv`
  and the attacker holds the long-term private keys of every agent in `bad`. Lean-chat's own runs
  are `Trace bad := Run (Core.receive Symbolic) bad`. The receiver is a parameter only so that the
  attack demonstrations (§5) can run weakened copies under the same rules.
* **Participants.**
  * **A**: an honest sender.
  * **B**: an honest recipient.
  * **C**: an honest third party.
  * **Spy**: the network, the relay server and the keys of `bad`. These are one principal (decision
    D3). The server is never a separate trusted party. Every HTTP exchange with it is an exchange
    with the Spy.
* **Arrows and events.** A solid arrow carries a message the Spy sees, recorded as a `says` event,
  or a `wire` event at the concrete level. A note on an honest participant records a local event,
  `sent` or `delivered`, which the Spy does not see. Handing a message to a recipient is never
  itself an event: the `recv` rule only requires that the Spy could have built the message.
* **Notation.** `⦃x, y⦄` is pairing. `crypt k x` is encryption under `k`. `sign a x` is `a`'s
  signature on `x`, which reveals `x`. `pubEK a` and `priEK a` are an agent's encryption key pair
  (the Cv25519 subkey). `pubSK a` and `priSK a` are its signing key pair (the Ed25519 primary key).
  `sess k` is a session key.

## 2. The protocol in one message

lean-chat is a one-message protocol, which a client runs once per chat message.

**Concrete** (OpenPGP, RFC 4880 profile):

```
wire = PKESKv3( ECDH-Cv25519(pk_enc(B)) → AES-256 key wrap of K )
       ‖ SEIPDv1_K( OPS ‖ Literal(payload) ‖ Sig_Ed25519,sk(A)(payload; hashed: chat notation, time) ‖ MDC )
payload = "LCv1" ‖ fpr(A)[32] ‖ fpr(B)[32] ‖ id[16] ‖ time[8, BE] ‖ len[4, BE] ‖ body (UTF-8)
fpr(X)  = SHA-256 of X's primary key (the lean-chat fingerprint, D7)
chat notation = protocol@lean-chat=v1, in the signature's hashed subpackets
```

**Symbolic** (`Sym.compose_eq`):

```
X = ⦃ crypt (pubEK B) (key (sess k)),
      crypt (sess k) (sign A ⦃tag chat, ⦃agent A, ⦃agent B, ⦃nonce n, ⦃number time, text t⦄⦄⦄⦄⦄) ⦄
  = sealed B k (chatSig A (encodeEnv ⟨A, B, n, time, t⟩))
```

**Alice–Bob notation:**

```
A → B :  {k}pk(B) , { [chat, A, B, n, T, t]sk(A) }k        with n, k, t fresh
```

**The receiver's six checks** (`Core.receive`, the same code in both instances):

| # | check | refusal (`Rejection`) | what it rules out |
|---|---|---|---|
| 1 | unseals with our private key, with integrity (MDC) | `undecryptable` | ciphertexts not to us, tampering |
| – | content decodes as an envelope; `fromFpr` is a pinned contact | `malformed`, `unknownSender` | junk, strangers |
| 2 | the signature verifies under that contact's pinned key | `badSignature` | forgery |
| 3 | the signature carries the chat tag in its hashed area | `notForChat` | cross-context replay (§5.2) |
| 4 | the pinned key's fingerprint is `fromFpr` | `senderMismatch` | a sender named under another's key |
| 5 | `toFpr` is our own fingerprint | `notForUs` | surreptitious forwarding (§5.1) |
| 6 | `(fromFpr, msgId)` is not in the seen-set | `replay` | replay (§5.3) |

## 3. The symbolic model

### 3.1 Terms

```lean
inductive Agent where | user (n : Nat) | spy
inductive Key where
  | pubEK (a : Agent) | priEK (a : Agent)     -- encryption pair (Cv25519 subkey)
  | pubSK (a : Agent) | priSK (a : Agent)     -- signing pair (Ed25519 primary key)
  | sess (n : Nat)                            -- symmetric session key
def invKey : Key → Key                        -- pubEK a ↔ priEK a, pubSK a ↔ priSK a, sess n ↦ sess n
inductive Tag where | chat | other (n : Nat)  -- signing context
inductive Msg where
  | agent (a : Agent) | nonce (n : Nat) | text (n : Nat) | number (n : Nat)
  | key (k : Key) | tag (t : Tag)
  | mpair (x y : Msg) | crypt (k : Key) (x : Msg) | sign (a : Agent) (x : Msg)
```

`agent`, `number`, `tag` and public keys can be guessed. `nonce`, `text` and `sess` keys cannot:
the attacker gets them only by extracting them, or by inventing fresh ones with the `gen` rule.
Message bodies are `text` atoms, so confidentiality can be stated as non-derivability.

### 3.2 Closure operators

```lean
inductive parts (H : Set Msg) : Set Msg       -- every subterm, opening every ciphertext
  | inj : x ∈ H → parts H x
  | fst : parts H ⦃x, y⦄ → parts H x           | snd : parts H ⦃x, y⦄ → parts H y
  | body : parts H (.crypt k x) → parts H x    | signed : parts H (.sign a x) → parts H x

inductive analz (H : Set Msg) : Set Msg       -- what can be extracted
  | inj : x ∈ H → analz H x
  | fst : analz H ⦃x, y⦄ → analz H x           | snd : analz H ⦃x, y⦄ → analz H y
  | decrypt : analz H (.crypt k x) → analz H (.key (invKey k)) → analz H x
  | signed : analz H (.sign a x) → analz H x  -- signatures do not hide

inductive synth (H : Set Msg) : Set Msg       -- what can be built
  | inj : x ∈ H → synth H x
  | agent a : synth H (.agent a) | number n : synth H (.number n) | tag t : synth H (.tag t)
  | mpair : synth H x → synth H y → synth H ⦃x, y⦄
  | crypt : synth H x → Msg.key k ∈ H → synth H (.crypt k x)
  | sign  : synth H x → Msg.key (.priSK a) ∈ H → synth H (.sign a x)

def keysFor (H : Set Msg) : Set Key := fun k => ∃ x, Msg.crypt (invKey k) x ∈ H
```

What the attacker can send is `synth (analz (spies bad evs))`.

### 3.3 Events, knowledge, freshness

```lean
inductive Event where
  | says (a b : Agent) (x : Msg)                -- x on the network, nominally a → b
  | sent (a b : Agent) (id time t : Nat)        -- honest a composed (id, time, text t) for b
  | delivered (b a : Agent) (id time t : Nat)   -- honest b's client accepted it as from a
  | gen (x : Msg)                               -- the attacker invented a fresh value

def initSpies (bad : Set Agent) : Set Msg :=     -- all public keys; private keys of bad agents
  fun x => (∃ a, x = .key (.pubEK a)) ∨ (∃ a, x = .key (.pubSK a)) ∨
           (∃ a, a ∈ bad ∧ (x = .key (.priEK a) ∨ x = .key (.priSK a)))
def spies (bad) : List Event → Set Msg          -- initSpies, plus every `says` and `gen` payload
def used : List Event → Set Msg                 -- long-term keys, plus parts of every event
                                                --   (ids and texts of sent and delivered included)
def Msg.Inventable : Msg → Prop                 -- nonce, text, key (sess _)
def isDeliveryOf (b a : Agent) (n : Nat) : Event → Bool
def seenIn (evs : List Event) (b a : Agent) (n : Nat) : Bool := evs.any (isDeliveryOf b a n)
```

### 3.4 The symbolic instance of the protocol's interface

`Protocol.Core` is written once against `Protocol.Scheme`. `Symbolic : Scheme` interprets it on
terms. Keys and fingerprints are agents, and ids, times and bodies are `Nat`.

```lean
def encodeEnv (e : Env) : Msg :=
  ⦃.agent e.fromFpr, ⦃.agent e.toFpr, ⦃.nonce e.msgId, ⦃.number e.timestamp, .text e.body⦄⦄⦄⦄
def chatSig (a : Agent) (p : Msg) : Msg := .sign a ⦃.tag .chat, p⦄
def sealed (b : Agent) (k : Nat) (s : Msg) : Msg :=
  ⦃.crypt (.pubEK b) (.key (.sess k)), .crypt (.sess k) s⦄
-- content: sign _ ⦃_, p⦄ ↦ p        verify c: sign a _ ok iff a = c
-- checkTag: sign _ ⦃tag chat, _⦄    unsealWith b: matches sealed b k s (same k in both halves) ↦ s
```

### 3.5 The rules

Implicit arguments are left out here and in §6.1.

```lean
inductive Run (rcv : Receiver) (bad : Set Agent) : List Event → Prop
  | nil : Run rcv bad []
  | fake : Run rcv bad evs → X ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.says .spy B X :: evs)
  | gen : Run rcv bad evs → x.Inventable → x ∉ used evs → Run rcv bad (.gen x :: evs)
  | send : Run rcv bad evs → A ∉ bad →
      Msg.nonce n ∉ used evs → Msg.key (.sess k) ∉ used evs → Msg.text t ∉ used evs →
      Core.compose Symbolic A B n time k t = .ok X →
      Run rcv bad (.says A B X :: .sent A B n time t :: evs)
  | recv : Run rcv bad evs → B ∉ bad → X ∈ synth (analz (spies bad evs)) →
      rcv B contacts (seenIn evs B) X = .ok e →
      Run rcv bad (.delivered B e.fromFpr e.msgId e.timestamp e.body :: evs)
  | oracle : Run rcv bad evs → A ∉ bad → X ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.says A .spy (.sign A ⦃.tag (.other j), X⦄) :: evs)

abbrev Trace (bad : Set Agent) := Run (Core.receive Symbolic) bad
```

In `recv`, `contacts` is universally quantified: the recipient may have pinned anyone. The time
is a public `number` that the sender chooses freely in `send`.

## 4. Symbolic interactions

There is one diagram per rule (§4.1–§4.5), then the compositions the theorems are about
(§4.6–§4.7).

### 4.1 `send`: an honest agent composes

```mermaid
sequenceDiagram
    participant A as A (A ∉ bad)
    participant S as Spy (network, server, keys of bad)
    Note over A: freshness side conditions<br/>nonce n ∉ used evs<br/>key (sess k) ∉ used evs<br/>text t ∉ used evs
    Note over A: Core.compose Symbolic A B n time k t<br/>p = encodeEnv ⟨A, B, n, time, t⟩<br/>s = chatSig A p = sign A ⦃tag chat, p⦄<br/>X = sealed B k s
    Note over A: local event: sent A B n time t
    A->>S: says A B X
    Note over S: spies grows by X<br/>used grows by parts {X}
```

Both events are added in one step: `says A B X :: sent A B n time t :: evs`. The recipient `B` is
arbitrary: it may be honest, compromised, or `spy`. Nothing forces the Spy to pass `X` on.

### 4.2 `recv`: an honest agent receives

```mermaid
sequenceDiagram
    participant S as Spy
    participant B as B (B ∉ bad)
    Note over S: picks any X ∈ synth (analz (spies bad evs))
    S->>B: X (handing X over is not an event)
    Note over B: Core.receive Symbolic B contacts (seenIn evs B) X<br/>contacts : Agent → Option Agent, arbitrary
    alt 1. X is not sealed B k s for any k and s
        Note over B: undecryptable
    else s has no content, or the content is not encodeEnv e
        Note over B: malformed
    else contacts e.fromFpr = none
        Note over B: unknownSender
    else 2. s is not sign c _ for the pinned c
        Note over B: badSignature
    else 3. s is not sign _ ⦃tag chat, _⦄
        Note over B: notForChat
    else 4. c ≠ e.fromFpr
        Note over B: senderMismatch
    else 5. e.toFpr ≠ B
        Note over B: notForUs
    else 6. seenIn evs B e.fromFpr e.msgId
        Note over B: replay
    else all checks pass
        Note over B: local event: delivered B e.fromFpr e.msgId e.timestamp e.body
    end
```

Taken together, the checks accept exactly this (`Sym.receive_eq_ok`):

```
(∃ k, X = sealed B k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = B ∧
contacts e.fromFpr = some e.fromFpr ∧ seenIn evs B e.fromFpr e.msgId = false
```

A rejection adds no event. Since `delivered` adds nothing to `spies`, receiving teaches the Spy
nothing. Delivery is not observable, which is a conservative choice.

### 4.3 `fake`: the attacker sends what it can build

```mermaid
sequenceDiagram
    participant S as Spy
    participant B as anyone (nominal recipient)
    Note over S: X ∈ synth (analz (spies bad evs))
    S->>B: says spy B X
```

### 4.4 `gen`: the attacker invents a fresh value

```mermaid
sequenceDiagram
    participant S as Spy
    Note over S: x ∈ {nonce n, text t, key (sess k)}, x ∉ used evs
    Note over S: event gen x (spies grows by x)
```

This is how the attacker obtains ids, bodies and session keys for messages of its own.

### 4.5 `oracle`: honest keys sign outside chat

```mermaid
sequenceDiagram
    participant S as Spy
    participant A as A (A ∉ bad)
    S->>A: any X ∈ synth (analz (spies bad evs)), any j
    Note over A: signs X in context other j (a gpg document, another application)
    A->>S: says A spy (sign A ⦃tag (other j), X⦄)
```

This rule is an unbounded signing oracle for every context except `chat`. The domain separation
it relies on is check 3, together with the assumption `signatureDomain` at the concrete level.

### 4.6 An honest run (non-vacuity)

```mermaid
sequenceDiagram
    participant A as Alice = user 1
    participant S as Spy
    participant B as Bob = user 2
    Note over A: send, with n = 1, time = 0, k = 1, t = 1<br/>local event: sent alice bob 1 0 1
    A->>S: says alice bob (sealed bob 1 (chatSig alice (encodeEnv ⟨alice, bob, 1, 0, 1⟩)))
    S->>B: the same X (X ∈ spies ⊆ synth (analz spies))
    Note over B: recv with contacts = some, seen-set empty<br/>Core.receive_compose (Sym.correct alice bob)
    Note over B: local event: delivered bob alice 1 0 1
```

In Lean this is `honestTrace`, proved a `Trace {spy}` by `honestTrace_trace`. In general it is
`honest_run_possible`: for honest `A` and `B` and any `n`, `time` and `t`, some trace delivers
`(A, n, time, t)` to `B`.

### 4.7 Compromised parties

These are not separate rules. They are what the rules allow when a hypothesis of the main theorems
fails, and they show that each hypothesis is needed.

**(a) The recipient is compromised (`B ∈ bad`).** The Spy reads the message
(`sessKey_analz_of_bad`, `text_analz_of_bad`). It cannot reuse the message against an honest third
party, because check 5 refuses it there (§5.1).

```mermaid
sequenceDiagram
    participant A as A (A ∉ bad)
    participant S as Spy (holds priEK B)
    participant C as C (honest)
    Note over A: local event: sent A B n time t
    A->>S: says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, time, t⟩)))
    Note over S: analz: crypt (pubEK B) (key (sess k)) with priEK B gives key (sess k)<br/>crypt (sess k) s with sess k gives s<br/>signed: s gives encodeEnv ⟨A, B, n, time, t⟩, which gives text t
    S->>C: sealed C k s (a re-seal of A's signature)
    Note over C: Core.receive refuses at check 5: toFpr = B ≠ C
```

**(b) The claimed sender is compromised (`A ∈ bad`).** The Spy holds `priSK A` and can forge.
Authenticity therefore assumes `A ∉ bad`. No Lean theorem states this composition: it is a direct
use of `gen`, `synth` and `recv`.

```mermaid
sequenceDiagram
    participant S as Spy (holds priSK A)
    participant B as B (honest)
    Note over S: gen nonce n, gen text t, gen key (sess k)
    Note over S: synth: chatSig A (encodeEnv ⟨A, B, n, time, t⟩) with priSK A<br/>sealed B k (that signature) with the public key pubEK B
    S->>B: says spy B X
    Note over B: all six checks pass<br/>local event: delivered B A n time t, with no sent A B … event
```

## 5. Attacks against weakened receivers

Each attack is a closed Lean term: a `Run` under a copy of `Core.receive` with one check removed.
For each, the real `Core.receive` refuses the attack message, and this is proved by `rfl`.
Together they show that checks 3, 5 and 6 are each necessary, and that the model is strong enough
to find the attacks. The forwarding and cross-context attacks violate authenticity. The replay
attack violates no-replay.

### 5.1 Surreptitious forwarding (without check 5)

```mermaid
sequenceDiagram
    participant A as Alice = user 1 (honest)
    participant S as Spy (bad = spy, Bob)
    participant C as Carol = user 3 (honest)
    Note over A: local event: sent alice bob 1 0 1
    A->>S: says alice bob (sealed bob 1 (chatSig alice (encodeEnv ⟨alice, bob, 1, 0, 1⟩)))
    Note over S: with priEK bob: key (sess 1), then s = chatSig alice (…)<br/>re-seals s to Carol under the same session key 1
    S->>C: fwdMsg = sealed carol 1 s
    Note over C: receiveNoCheck5 accepts<br/>local event: delivered carol alice 1 0 1
    Note over A,C: Alice never sent anything to Carol
```

```lean
def fwdTrace : List Event :=
  [.delivered carol alice 1 0 1,
   .says alice bob (sealed bob 1 (chatSig alice (encodeEnv fwdEnv))),
   .sent alice bob 1 0 1]

theorem forwarding_attack :
    Run (receiveNoCheck5 Symbolic) fwdBad fwdTrace ∧ alice ∉ fwdBad ∧ carol ∉ fwdBad ∧
      Event.delivered carol alice 1 0 1 ∈ fwdTrace ∧
      ∀ n time t, Event.sent alice carol n time t ∉ fwdTrace

example : Core.receive Symbolic carol some (fun _ _ => false) fwdMsg = .error .notForUs := rfl
```

### 5.2 Cross-context replay (without check 3)

```mermaid
sequenceDiagram
    participant S as Spy (bad = spy only)
    participant A as Alice = user 1 (honest)
    participant B as Bob = user 2 (honest)
    Note over S: gen nonce 7, gen text 9, gen key (sess 5)
    Note over S: builds encodeEnv ⟨alice, bob, 7, 0, 9⟩ from public atoms and its own values
    S->>A: oracle request: sign this envelope, context other 0
    A->>S: says alice spy ccSig, with ccSig = sign alice ⦃tag (other 0), encodeEnv ccEnv⦄
    Note over S: seals ccSig to Bob under its own key sess 5
    S->>B: ccMsg = sealed bob 5 ccSig
    Note over B: receiveNoCheck3 accepts<br/>local event: delivered bob alice 7 0 9
    Note over A,B: Alice never sent a chat message
```

```lean
def ccTrace : List Event :=
  [.delivered bob alice 7 0 9, .says alice .spy ccSig,
   .gen (.key (.sess 5)), .gen (.text 9), .gen (.nonce 7)]

theorem cross_context_attack :
    Run (receiveNoCheck3 Symbolic) ccBad ccTrace ∧ alice ∉ ccBad ∧ bob ∉ ccBad ∧
      Event.delivered bob alice 7 0 9 ∈ ccTrace ∧
      ∀ b n time t, Event.sent alice b n time t ∉ ccTrace

example : Core.receive Symbolic bob some (fun _ _ => false) ccMsg =
    .error (.notForChat "not signed for lean-chat") := rfl
```

### 5.3 Replay (without check 6)

```mermaid
sequenceDiagram
    participant A as Alice = user 1 (honest)
    participant S as Spy (bad = spy)
    participant B as Bob = user 2 (honest)
    Note over A: local event: sent alice bob 1 0 1
    A->>S: says alice bob rpMsg
    S->>B: rpMsg
    Note over B: local event: delivered bob alice 1 0 1
    S->>B: rpMsg again
    Note over B: receiveNoCheck6 (seen-set always empty) accepts<br/>local event: delivered bob alice 1 0 1, a second time
```

```lean
def receiveNoCheck6 : Receiver := fun me contacts _ X =>
  Core.receive Symbolic me contacts (fun _ _ => false) X

theorem replay_attack :
    Run receiveNoCheck6 {.spy} rpTrace ∧
      (rpTrace.filter (· = .delivered bob alice 1 0 1)).length = 2

example : Core.receive Symbolic bob some (seenIn [.delivered bob alice 1 0 1] bob) rpMsg =
    .error .replay := rfl
```

## 6. Concrete interactions

### 6.1 Deployments and runs on bytes

```lean
abbrev Fpr := List UInt8                       -- users are named by lean-chat fingerprint

structure World where
  secretKey : Fpr → Option SecretKeyBlock
  named : ∀ f sk, secretKey f = some sk → Concrete.fingerprint sk.pub = f
  honest : Fpr → Prop                          -- runs lean-chat as intended
  leaked : Fpr → Prop                          -- the attacker has the secret key
  contacts : Fpr → Contacts                    -- what each user pinned: List (Fpr × KeyBlock)

inductive CEvent where
  | wire (x : List UInt8)
  | outside (a : Fpr) (sig : Signature)
  | sent (a b : Fpr) (id : List UInt8) (time : Nat) (body : List UInt8)
  | delivered (b a : Fpr) (id : List UInt8) (time : Nat) (body : List UInt8)

def Delivered (evs : List CEvent) (b a : Fpr) (n : List UInt8) : Prop :=
  ∃ time t, CEvent.delivered b a n time t ∈ evs

inductive Exec (w : World) : List CEvent → Prop
  | nil : Exec w []
  | net : Exec w evs → Exec w (.wire x :: evs)
  | send : Exec w evs → w.honest A → w.secretKey A = some skA → (w.contacts A).lookup B = some pkB →
      Concrete.compose skA pkB id time rnd body = .ok x →
      Exec w (.wire x :: .sent A B id time body :: evs)
  | recv : Exec w evs → w.honest B → w.secretKey B = some skB →
      (∀ A n, Delivered evs B A n → seen.contains A n = true) →
      Concrete.receive skB (w.contacts B) seen x = .ok e →
      Exec w (.delivered B e.fromFpr e.msgId e.timestamp e.body :: evs)
  | outside : Exec w evs → w.honest A → w.secretKey A = some sk →
      (BytesN.ofBytes? (Bytes.ofList sk.primarySecret) : Option Ed25519.Seed) = some seed →
      OpenPGP.sign seed sigType hashAlgo hashed unhashed data = some sig →
      Exec w (.outside A sig :: evs)
```

`Exec` states no assumption. `Concrete.compose` and `Concrete.receive` are `Core.compose` and
`Core.receive` at the OpenPGP scheme, the code the executables run. The `net` rule lets the
attacker put any bytes on the wire. Receiving is not restricted to bytes seen on the wire: `recv`
takes any `x`.

### 6.2 `Exec.send`: composing on bytes

```mermaid
sequenceDiagram
    participant U as User A (lean-chat send, seal or chat)
    participant K as OS CSPRNG and clock
    participant A as Client A (Concrete.compose)
    participant S as Spy (network and server)
    U->>A: contact name, body
    Note over A: pkB = (w.contacts A).lookup B, pinned under fingerprint B
    A->>K: freshId, EncryptionRandomness.generate, KeyGen.now
    K-->>A: id (16 bytes), ephemeral X25519 scalar, AES-256 session key K, prefix block, time
    Note over A: encodeEnvelope: "LCv1" ‖ fpr(A) ‖ fpr(pkB) ‖ id ‖ time ‖ len ‖ body<br/>refused unless valid (32-byte fingerprints, 16-byte id, UTF-8 body)
    Note over A: signMessage (primary Ed25519 key): OPS ‖ Literal(payload) ‖ Sig<br/>the Sig's hashed area holds the creation time and protocol@lean-chat=v1
    Note over A: sealSigned pkB: ECDH on pkB's Cv25519 subkey, then KDF and AES key wrap of K into a PKESK<br/>SEIPDv1 under K with the prefix block, and an MDC
    Note over A: local event: sent A B id time body
    A->>S: wire x = PKESK ‖ SEIPD
    Note over A,S: online, x is then posted to the server (§6.5)
```

`Concrete.correct` proves the honest path end to end on bytes, under the primitive contracts
(`Trust.Contracts.Primitives`), for keys of the shape lean-chat generates. With
`Core.receive_compose`, this gives `Concrete.receive_compose`: the recipient accepts exactly the
envelope that was composed.

### 6.3 `Exec.recv`: receiving on bytes, and `Client.accept`

```mermaid
sequenceDiagram
    participant S as Spy (network and server)
    participant B as Client B (lean-chat open, inbox or chat)
    participant F as Profile store (seen.json, inbox.jsonl)
    participant D as Terminal
    B->>F: take the profile lock, load the state, check st.Inv
    S->>B: any bytes x
    Note over B: Client.accept skB contacts st x runs Concrete.receive skB (pinned contacts) st.seen x
    Note over B: 1. parseMessage (strict profile grammar), openMessage: unwrap K, decrypt SEIPD, check the MDC<br/>decodeEnvelope (strict and canonical), look up fromFpr in the pinned contacts<br/>2. verifyMessage under the contact's primary key   3. checkChatTag in the hashed area<br/>4. fingerprint(contact) = fromFpr   5. toFpr = fpr(skB)   6. (fromFpr, msgId) not in seen
    alt a check fails
        B->>D: rejected, with the reason (in chat, a line starting with !)
    else every check passes
        Note over B: st' has seen = st.seen.record e and inbox = st.inbox ++ [d]
        B->>F: atomic write of seen.json, then of inbox.jsonl
        Note over B: local event: delivered B e.fromFpr e.msgId e.timestamp e.body
        B->>D: show the message, control characters escaped
    end
```

`Exec.recv` takes any seen-set that contains every delivery made so far, the seen-cover premise.
`accept_exec` shows that `Client.accept` supplies one: if the client's state records every
delivery of the run (`localStateIntegrity`) and satisfies `st.Inv`, then an acceptance is an
`Exec.recv` step, and the new state still records every delivery.

### 6.4 `Exec.net` and `Exec.outside`

```mermaid
sequenceDiagram
    participant S as Spy
    participant N as Network
    participant A as A (honest key, outside lean-chat, for example with gpg)
    S->>N: Exec.net: wire x, any bytes
    Note over A: Exec.outside: OpenPGP.sign with A's primary seed<br/>any signature type, hash, hashed and unhashed subpackets, data
    A->>S: outside A sig (the attacker is assumed to learn it)
    Note over A,S: signatureDomain: sig.hasChatTag = false for every outside signature
```

At the concrete level, `outside` covers the symbolic `oracle` rule. Unlike `oracle`, it lets the
honest user choose the subpackets, so the restriction to non-chat signatures has to be an
assumption (`signatureDomain`). In the symbolic model, the tag is part of the rule.

### 6.5 The deployment around these rules

None of the following is a separate rule, because the server is the Spy. The diagrams show which
model event each real exchange corresponds to, and where each environment assumption enters.

**Registration and key binding** (`register`, `contact fetch`). The key-binding step is
`Environment.keyBinding`.

```mermaid
sequenceDiagram
    participant A as Alice's client
    participant S as Relay server (= Spy)
    participant B as Bob's client
    participant H as Alice and Bob (humans)
    A->>S: POST /v1/users {name: alice, publicKey}
    S-->>A: 201 {name, fingerprint}
    H->>H: out of band (in person, or a recognised voice): Alice tells Bob fpr(A)
    B->>S: GET /v1/users/alice
    S-->>B: 200 {name, fingerprint, publicKey}, which a malicious server may replace
    Note over B: compute the SHA-256 lean-chat fingerprint of the received key<br/>pin (fpr(A), key) in contacts.json only if it equals the fingerprint typed or confirmed
    Note over A,B: model: w.contacts Bob contains (fpr(A), pkA)<br/>keyBinding: every pinned key is the genuine key of the user it is pinned under<br/>(this rests on SHA-256 second-preimage resistance and on the out-of-band channel)
```

**Relaying a message** (`send`, `inbox`, `chat`). The server can drop, reorder, duplicate or
inject messages. TLS with a pinned server key hides metadata from onlookers on the network, and
no theorem depends on it.

```mermaid
sequenceDiagram
    participant A as Alice's client
    participant S as Relay server (= Spy)
    participant B as Bob's client
    Note over A: Exec.send: sent alice bob id time body, then wire x
    A->>S: POST /v1/mailbox/{fpr(B)} {message: armored x}
    S-->>A: 201 {id}
    B->>S: GET /v1/mailbox/{fpr(B)}?after=cursor
    S-->>B: 200 {messages: [{id, message}], next}, any messages the Spy chooses
    loop each message
        Note over B: Client.accept (§6.3), which is Exec.recv when it delivers
    end
    Note over B: save the cursor in server.json after the page
```

**Crashes and rollback** (`Environment.localStateIntegrity`):

```mermaid
sequenceDiagram
    participant S as Spy
    participant B as Bob's client
    participant F as Bob's profile
    S->>B: x, a message from Alice
    B->>F: seen.json and inbox.jsonl saved, message shown
    Note over B: crash before the cursor is saved
    B->>S: GET … ?after=old cursor
    S-->>B: x again
    Note over B: check 6: (fromFpr, msgId) is in seen, so replay is refused
    Note over F: violation: the profile is restored from an old backup, or the key is used from a second profile
    S->>B: x again
    Note over B: the seen-set lacks the entry, so x is shown twice<br/>the seen-cover premise of Exec.recv fails, so this run is not in Exec<br/>localStateIntegrity excludes it, and the user guide tells users so
```

### 6.6 The bridge: `DolevYaoSound`

```mermaid
flowchart LR
    E["Exec w evs<br/>(the concrete code on bytes)"]
    T["∃ γ sevs, Model.Trace (γ.bad w) sevs<br/>∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs"]
    SY["symbolic theorems<br/>about sevs"]
    C["concrete theorems<br/>about evs"]
    E -- "DolevYaoSound<br/>under keyBinding w, localSecrecy w,<br/>signatureDomain evs" --> T
    T --> SY
    SY -- "transport along obs and γ<br/>(and rngFresh for delivered_only_to)" --> C
    E -- "check 6 and the seen-cover premise<br/>(no assumption)" --> NR["no_replay, deliveries_le_one"]
```

A `Concretization` `γ` maps symbolic agents to fingerprints, and nonces and texts to byte
strings. It need not be injective: two different messages may both say "hello". The `sent` and
`delivered` events of the run, in order, are exactly the images of the symbolic ones. `wire`,
`outside`, `says` and `gen` events are not compared.

## 7. Theorem statements

Implicit variables are those of each file: `{rcv : Receiver} {bad : Set Agent} {evs : List Event}`
in the model, and `{w : World} {evs : List CEvent}` in `LeanChat.Security`. Every theorem below
depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lake exe trust-report`).

### 7.1 The protocol core, generic over the scheme (`Protocol.Core`, `Protocol.Scheme`)

```lean
structure Scheme.Correct (sender recipient : S.SecKey) : Prop where
  decode_encode : ∀ e p, S.encode e = .ok p → S.decode p = .ok e
  content_sign  : ∀ t p s, S.sign sender t p = .ok s → S.content s = .ok p
  verify_sign   : ∀ t p s, S.sign sender t p = .ok s → S.verify (S.pubOf sender) s = .ok ()
  checkTag_sign : ∀ t p s, S.sign sender t p = .ok s → S.checkTag s = .ok ()
  unseal_seal   : ∀ r s w, S.sealFor (S.pubOf recipient) r s = .ok w → S.unsealWith recipient w = .ok s

theorem Core.receive_eq_ok :
    receive S me contacts seen w = .ok e ↔
      ∃ s c, S.unsealWith me w = .ok s ∧ (S.content s >>= S.decode) = .ok e ∧
        contacts e.fromFpr = some c ∧ S.verify c s = .ok () ∧ S.checkTag s = .ok () ∧
        S.fingerprint c = e.fromFpr ∧ e.toFpr = S.fingerprint (S.pubOf me) ∧
        seen e.fromFpr e.msgId = false

theorem Core.receive_not_seen (h : receive S me contacts seen w = .ok e) :
    seen e.fromFpr e.msgId = false
theorem Core.receive_addressed_to_us (h : receive S me contacts seen w = .ok e) :
    e.toFpr = S.fingerprint (S.pubOf me)
theorem Core.receive_signed_by_contact (h : receive S me contacts seen w = .ok e) :
    ∃ s c, S.unsealWith me w = .ok s ∧ contacts e.fromFpr = some c ∧ S.fingerprint c = e.fromFpr ∧
      S.verify c s = .ok () ∧ S.checkTag s = .ok ()

theorem Core.receive_compose (hc : S.Correct a b)
    (hw : compose S a (S.pubOf b) id time rnd body = .ok w)
    (hcon : contacts (S.fingerprint (S.pubOf a)) = some (S.pubOf a))
    (hseen : seen (S.fingerprint (S.pubOf a)) id = false) :
    receive S b contacts seen w = .ok (envelope S a (S.pubOf b) id time body)
```

### 7.2 The OpenPGP instance (`Protocol.Concrete`)

```lean
def SenderOk (a : SecretKeyBlock) : Prop :=
  a.primary.consistent = true ∧ (a.pub.primary.material matches .ed25519 _)
def RecipientOk (b : SecretKeyBlock) (k : SecretKey) : Prop :=
  b.decryptionKeys = [k] ∧ k.consistent = true ∧ b.pub.encryptionKey = .ok k.pub ∧
    (k.pub.material matches .cv25519 ..)

theorem Concrete.correct (h : Trust.Contracts.Primitives) (ha : SenderOk a) (hb : RecipientOk b k) :
    scheme.Correct a b

theorem Concrete.receive_compose (h : Trust.Contracts.Primitives) (ha : SenderOk a) (hb : RecipientOk b k)
    (hw : compose a b.pub id time rnd body = .ok w)
    (hcon : contacts.lookup (fingerprint a.pub) = some a.pub)
    (hseen : seen.contains (fingerprint a.pub) id = false) :
    receive b contacts seen w = .ok ⟨fingerprint a.pub, fingerprint b.pub, id, time, body⟩

theorem SeenSet.contains_record (s : SeenSet) (e : ByteEnvelope) :
    (s.record e).contains e.fromFpr e.msgId
```

The codec facts behind `correct` were proved in Stages 6–14: strict parsing, roundtrips,
injective encodings, and seal/open and sign/verify under the contracts. They are not repeated
here.

### 7.3 The symbolic instance (`Model.Symbolic`)

```lean
theorem Sym.correct (a b : Agent) : Symbolic.Correct a b
theorem Sym.encodeEnv_injective (h : encodeEnv e = encodeEnv e') : e = e'
theorem Sym.compose_eq (a b : Agent) (n time k t : Nat) :
    Core.compose Symbolic a b n time k t = .ok (sealed b k (chatSig a (encodeEnv ⟨a, b, n, time, t⟩)))
theorem Sym.receive_eq_ok :
    Core.receive Symbolic b contacts seen X = .ok e ↔
      (∃ k, X = sealed b k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = b ∧
        contacts e.fromFpr = some e.fromFpr ∧ seen e.fromFpr e.msgId = false
```

### 7.4 Closure algebra (`Model.Closure`, `Model.ClosureLemmas`): the lemmas the proofs rely on

```lean
theorem analz_subset_parts : analz H ⊆ parts H
@[simp] theorem parts_analz : parts (analz H) = parts H
@[simp] theorem analz_parts : analz (parts H) = parts H
@[simp] theorem parts_idem / analz_idem / synth_idem
theorem analz_insert_key (h : k ∉ keysFor (analz H)) :
    analz (insert (.key k) H) = insert (.key k) (analz H)
@[simp] theorem analz_insert_sign (a : Agent) :
    analz (insert (.sign a x) H) = insert (.sign a x) (analz (insert x H))
theorem analz_insert_crypt (hk : Msg.key (invKey k) ∉ analz H) :
    analz (insert (.crypt k x) H) = insert (.crypt k x) (analz H)
theorem analz_insert_decrypt (hk : Msg.key (invKey k) ∈ analz H) :
    analz (insert (.crypt k x) H) = insert (.crypt k x) (analz (insert x H))
theorem crypt_mem_synth : Msg.crypt k x ∈ synth H ↔ Msg.crypt k x ∈ H ∨ (x ∈ synth H ∧ Msg.key k ∈ H)
theorem sign_mem_synth :
    Msg.sign a x ∈ synth H ↔ Msg.sign a x ∈ H ∨ (x ∈ synth H ∧ Msg.key (.priSK a) ∈ H)
theorem analz_synth_union : analz (synth G ∪ H) = analz (G ∪ H) ∪ synth G
theorem parts_synth_analz : parts (synth (analz H)) = parts H ∪ synth (analz H)
theorem keysFor_synth : k ∈ keysFor (synth H) ↔ k ∈ keysFor H ∨ Msg.key (invKey k) ∈ H
-- the "fake" lemmas: inserting something the attacker built changes nothing that matters
theorem fake_parts_insert (hX : X ∈ synth (analz H)) : parts (insert X H) ⊆ synth (analz H) ∪ parts H
theorem fake_analz_insert_self (hX : X ∈ synth (analz H)) : analz (insert X H) ⊆ synth (analz H)
theorem fake_analz_key  (hX : X ∈ synth (analz H)) : Msg.key k  ∈ analz (insert X H) ↔ Msg.key k  ∈ analz H
theorem fake_analz_text (hX : X ∈ synth (analz H)) : Msg.text n ∈ analz (insert X H) ↔ Msg.text n ∈ analz H
theorem fake_parts_sign (hX : X ∈ synth (analz H)) (hk : Msg.key (.priSK a) ∉ analz H)
    (h : Msg.sign a x ∈ parts (insert X H)) : Msg.sign a x ∈ parts H
theorem fake_parts_crypt (hX : X ∈ synth (analz H)) (hk : Msg.key k ∉ analz H)
    (h : Msg.crypt k x ∈ parts (insert X H)) : Msg.crypt k x ∈ parts H
```

### 7.5 Traces (`Model.Trace`)

```lean
theorem parts_spies_subset_used : parts (spies bad evs) ⊆ used evs
theorem not_mem_analz_spies_of_fresh (h : x ∉ used evs) : x ∉ analz (spies bad evs)
theorem seenIn_eq_true : seenIn evs b a n = true ↔ ∃ time t, Event.delivered b a n time t ∈ evs
theorem honest_run_possible (hA : A ∉ bad) (hB : B ∉ bad) (n time t : Nat) :
    ∃ evs, Trace bad evs ∧ Event.delivered B A n time t ∈ evs
theorem honestTrace_trace : Trace {.spy} honestTrace
```

### 7.6 Long-term key secrecy and regularity (`Model.KeySecrecy`, Stage 26)

These hold for `Run rcv bad` with any `rcv`, because `recv` adds nothing to the traffic.

```lean
theorem longTerm_parts_spies (h : Run rcv bad evs) (hk : k.LongTerm)
    (hs : Msg.key k ∈ parts (spies bad evs)) : Msg.key k ∈ initSpies bad
theorem priEK_parts_spies (h : Run rcv bad evs) : Msg.key (.priEK a) ∈ parts (spies bad evs) ↔ a ∈ bad
theorem priEK_analz_spies (h : Run rcv bad evs) : Msg.key (.priEK a) ∈ analz (spies bad evs) ↔ a ∈ bad
theorem priSK_parts_spies (h : Run rcv bad evs) : Msg.key (.priSK a) ∈ parts (spies bad evs) ↔ a ∈ bad
theorem priSK_analz_spies (h : Run rcv bad evs) : Msg.key (.priSK a) ∈ analz (spies bad evs) ↔ a ∈ bad

theorem oracle_not_chatSig : Msg.sign a ⦃.tag (.other j), x⦄ ≠ chatSig a' y

-- regularity: an honest chat signature in the traffic comes from a `send`
theorem chatSig_parts_spies (h : Run rcv bad evs) (hA : A ∉ bad)
    (hs : chatSig A x ∈ parts (spies bad evs)) :
    ∃ B n time t, x = encodeEnv ⟨A, B, n, time, t⟩ ∧ Event.sent A B n time t ∈ evs
theorem chatSig_encodeEnv_parts_spies (h : Run rcv bad evs) (hA : A ∉ bad)
    (hs : chatSig A (encodeEnv e) ∈ parts (spies bad evs)) :
    e.fromFpr = A ∧ Event.sent A e.toFpr e.msgId e.timestamp e.body ∈ evs

theorem sent_says (h : Run rcv bad evs) (hs : Event.sent A B n time t ∈ evs) :
    ∃ k, Event.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, time, t⟩))) ∈ evs
theorem sent_honest (h : Run rcv bad evs) (hs : Event.sent A B n time t ∈ evs) : A ∉ bad
theorem delivered_honest (h : Run rcv bad evs) (hd : Event.delivered B A n time t ∈ evs) : B ∉ bad

-- freshness
theorem used_of_says (h : Event.says a b x ∈ evs) : parts {x} ⊆ used evs
theorem used_of_sent (h : Event.sent a b n time t ∈ evs) : Msg.nonce n ∈ used evs ∧ Msg.text t ∈ used evs
theorem used_of_delivered (h : Event.delivered b a n time t ∈ evs) :
    Msg.nonce n ∈ used evs ∧ Msg.text t ∈ used evs
theorem sent_unique_nonce (h : Run rcv bad evs)
    (h1 : Event.sent A B n time t ∈ evs) (h2 : Event.sent A' B' n time' t' ∈ evs) :
    A = A' ∧ B = B' ∧ time = time' ∧ t = t'
theorem sent_unique_text (h : Run rcv bad evs)
    (h1 : Event.sent A B n time t ∈ evs) (h2 : Event.sent A' B' n' time' t ∈ evs) :
    A = A' ∧ B = B' ∧ n = n' ∧ time = time'
```

### 7.7 Session-key secrecy (`Model.SessionKeys`, Stage 27)

The proof does not use Paulson's `analz_image_freshK`. Instead it computes exactly how each rule
changes `analz`, using two invariants: no ciphertext in the traffic is under a key that is not
yet `used` (`key_used_of_crypt`), and a fresh key opens nothing (`not_mem_keysFor_of_unused`). A
send is identified by a list-suffix hypothesis (`<:+`), not by a bare `says` event, because when
`spy ∉ bad` the Spy's own `says spy …` events are indistinguishable from an honest agent's.

```lean
-- one sealed message, closed form of its analz contribution
theorem analz_insert_sealed (hB : Msg.key (.priEK B) ∉ analz H) (hk : Msg.key (.sess k) ∉ analz H) :
    analz (insert (sealed B k s) H) =
      insert (sealed B k s) (insert (.crypt (.pubEK B) (.key (.sess k)))
        (insert (.crypt (.sess k) s) (analz H)))
theorem analz_insert_sealed_open (hB : Msg.key (.priEK B) ∈ analz H)
    (hk : Key.sess k ∉ keysFor (analz (insert s H))) :
    analz (insert (sealed B k s) H) =
      insert (sealed B k s) (insert (.crypt (.pubEK B) (.key (.sess k)))
        (insert (.crypt (.sess k) s) (insert (.key (.sess k)) (analz (insert s H)))))
theorem keysFor_analz_insert_chatSig (A : Agent) (e : Env) :
    keysFor (analz (insert (chatSig A (encodeEnv e)) H)) = keysFor (analz H)

-- trace invariants
theorem key_used_of_crypt (h : Run rcv bad evs) (hc : Msg.crypt K x ∈ parts (spies bad evs)) :
    Msg.key K ∈ used evs
theorem not_mem_keysFor_of_unused (h : Run rcv bad evs) (hk : Msg.key (.sess k) ∉ used evs) :
    Key.sess k ∉ keysFor (analz (spies bad evs))
theorem analz_insert_fresh (h : Run rcv bad evs) (hx : x.Inventable) (hu : x ∉ used evs) :
    analz (insert x (spies bad evs)) = insert x (analz (spies bad evs))
theorem analz_send_key (h : Run rcv bad evs) (hk : Msg.key (.sess k) ∉ used evs) :
    Msg.key K ∈ analz (insert (sealed B k (chatSig A (encodeEnv e))) (spies bad evs)) ↔
      Msg.key K ∈ analz (spies bad evs) ∨ (K = .sess k ∧ B ∈ bad)
theorem sent_suffix (h : Run rcv bad evs) (hs : Event.sent A B n time t ∈ evs) :
    ∃ k evs₀, Event.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, time, t⟩))) ::
      Event.sent A B n time t :: evs₀ <:+ evs

-- the results
theorem sessKey_secret (h : Run rcv bad evs) (hB : B ∉ bad)
    (hs : Event.says A B (sealed B k s) :: Event.sent A B n time t :: evs₀ <:+ evs) :
    Msg.key (.sess k) ∉ analz (spies bad evs)
theorem sent_sessKey_secret (h : Run rcv bad evs) (hs : Event.sent A B n time t ∈ evs) (hB : B ∉ bad) :
    ∃ k, Event.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, time, t⟩))) ∈ evs ∧
      Msg.key (.sess k) ∉ analz (spies bad evs)
theorem sessKey_analz_of_bad (h : Run rcv bad evs) (hB : B ∈ bad)
    (hs : Event.says a b (sealed B k s) ∈ evs) : Msg.key (.sess k) ∈ analz (spies bad evs)
```

### 7.8 Confidentiality (`Model.Confidentiality`, Stage 28)

```lean
theorem analz_send_text (h : Run rcv bad evs) (hk : Msg.key (.sess k) ∉ used evs) :
    Msg.text x ∈ analz (insert (sealed B k (chatSig A (encodeEnv e))) (spies bad evs)) ↔
      Msg.text x ∈ analz (spies bad evs) ∨ (x = e.body ∧ B ∈ bad)
theorem body_mem_analz_of_synth (h : encodeEnv e ∈ synth (analz H)) : Msg.text e.body ∈ analz H

-- secrecy of the body, for any receiver
theorem text_secret (h : Run rcv bad evs) (hs : Event.sent A B n time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs)
theorem text_analz_of_bad (h : Run rcv bad evs) (hs : Event.sent A B n time t ∈ evs) (hB : B ∈ bad) :
    Msg.text t ∈ analz (spies bad evs)

-- origin of any chat signature, for any signer: sent by it, or built by the attacker
theorem chatSig_parts_spies_origin (h : Run rcv bad evs) (hs : chatSig a x ∈ parts (spies bad evs)) :
    (∃ B n time t, x = encodeEnv ⟨a, B, n, time, t⟩ ∧ Event.sent a B n time t ∈ evs) ∨
      x ∈ synth (analz (spies bad evs))

theorem delivered_only_to (h : Trace bad evs)
    (hs : Event.sent A B n time t ∈ evs) (hB : B ∉ bad) (hd : Event.delivered C a m time' t ∈ evs) :
    C = B

theorem confidentiality (h : Trace bad evs) (hs : Event.sent A B n time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs) ∧
      ∀ C a m time', Event.delivered C a m time' t ∈ evs → C = B
```

The first conjunct is secrecy of the body. The second says that no honest client except B's ever
delivers that body, under any claimed sender, id or time. A copy under any other envelope would
need the text, which the attacker does not have, and the original envelope is addressed to B
(check 5).

### 7.9 Authenticity, no replay, injective agreement (`Model.Authenticity`, Stage 29)

```lean
theorem authenticity (h : Trace bad evs) (hd : Event.delivered B A n time t ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n time t ∈ evs

theorem deliveries_le_one (h : Trace bad evs) (B A : Agent) (n : Nat) :
    evs.countP (isDeliveryOf B A n) ≤ 1

theorem no_replay (h : Trace bad evs) :
    (evs.filter (· = Event.delivered B A n time t)).length ≤ 1

theorem injective_agreement (h : Trace bad evs) (hd : Event.delivered B A n time t ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n time t ∈ evs ∧ evs.countP (isDeliveryOf B A n) = 1
```

In Lowe's terms, `authenticity` is non-injective agreement of the recipient with the sender on
the data `(A, B, n, time, t)`, and `injective_agreement` adds injectivity. Since `B ∉ bad` follows
from `delivered_honest`, the recipient's honesty is not a hypothesis. `deliveries_le_one` needs no
honesty assumption at all: it is check 6 read against `seenIn`.

### 7.10 The client's state (`Client.State`)

```lean
def State.Inv (st : State) : Prop := ∀ d ∈ st.inbox, st.seen.contains d.env.fromFpr d.env.msgId = true

theorem accept_delivered (h : (accept me contacts st w).2 = .delivered d) :
    receive me (pinned contacts) st.seen w = .ok d.env ∧
      (accept me contacts st w).1.seen.contains d.env.fromFpr d.env.msgId = true
theorem accept_inv (hi : st.Inv) : (accept me contacts st w).1.Inv
theorem accept_nodup (hi : st.Inv) (hn : (st.inbox.map Delivered.key).Nodup) :
    ((accept me contacts st w).1.inbox.map Delivered.key).Nodup
theorem acceptAll_inv (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    (acceptAll me contacts {} ws).Inv
theorem acceptAll_nodup (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    ((acceptAll me contacts {} ws).inbox.map Delivered.key).Nodup
```

### 7.11 The assumptions (`Trust.Assumptions`)

Each assumption is a `Prop` definition taken as an explicit hypothesis, never an `axiom`.
`trust-report` lists them all and fails if an `axiom` appears anywhere.

```lean
def Environment.keyBinding (w : World) : Prop :=
  ∀ b f k, (f, k) ∈ w.contacts b → ∃ sk, w.secretKey f = some sk ∧ sk.pub = k
def Environment.localSecrecy (w : World) : Prop := ∀ f, w.honest f → ¬ w.leaked f
def Environment.rngFresh (evs : List CEvent) : Prop := (evs.filterMap CEvent.sentId).Nodup
def Environment.signatureDomain (evs : List CEvent) : Prop :=
  ∀ a sig, CEvent.outside a sig ∈ evs → sig.hasChatTag = false
def Environment.localStateIntegrity (evs : List CEvent) (b : Fpr) (st : Client.State) : Prop :=
  ∀ a n, Delivered evs b a n → ∃ d ∈ st.inbox, d.env.fromFpr = a ∧ d.env.msgId = n

def DolevYao.DolevYaoSound : Prop :=
  ∀ (w : World) (evs : List CEvent),
    Environment.keyBinding w → Environment.localSecrecy w → Environment.signatureDomain evs →
    Exec w evs →
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs

structure Assumptions (w : World) (evs : List CEvent) : Prop where
  dolevYao : DolevYao.DolevYaoSound
  keyBinding : Environment.keyBinding w
  localSecrecy : Environment.localSecrecy w
  signatureDomain : Environment.signatureDomain evs
  rngFresh : Environment.rngFresh evs
```

`DolevYaoSound` is the computational-soundness step, and it cannot be proved in Lean. Its
justification is:

* EUF-CMA security of Ed25519;
* IND-CCA security of ECDH-Cv25519 with AES key wrap, and of SEIPDv1 with a strict MDC check,
  treated as authenticated encryption;
* fresh, unpredictable randomness for session keys;
* soundness results for Dolev–Yao models.

The proved codec facts (strict parsing, injective encodings, the envelope inside the signature)
discharge the parts of it that are about formats. The primitive contracts
(`Trust.Contracts.Primitives`) are separate assumptions, used for the functional correctness in
§7.2.

### 7.12 The concrete theorems (`LeanChat.Security`, Stage 30)

```lean
-- helpers
theorem Exec.sent_honest (h : Exec w evs) (hs : CEvent.sent A B n time t ∈ evs) : w.honest A
theorem sent_unique (hf : Environment.rngFresh evs)
    (h1 : CEvent.sent A B n time t ∈ evs) (h2 : CEvent.sent A B' n time' t' ∈ evs) :
    B = B' ∧ time = time' ∧ t = t'

-- under the assumptions
theorem authenticity (asm : Assumptions w evs) (h : Exec w evs)
    (hd : CEvent.delivered B A n time t ∈ evs) (hA : w.honest A) :
    CEvent.sent A B n time t ∈ evs

theorem delivered_only_to (asm : Assumptions w evs) (h : Exec w evs)
    (hs : CEvent.sent A B n time t ∈ evs) (hd : CEvent.delivered C A n time' t' ∈ evs) :
    C = B ∧ time' = time ∧ t' = t

theorem confidentiality (asm : Assumptions w evs) (h : Exec w evs) :
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs ∧
      ∀ A B n time t, CEvent.sent A B n time t ∈ evs → w.honest B →
        ∃ a b n' t', Model.Event.sent a b n' time t' ∈ sevs ∧ γ.agent a = A ∧ γ.agent b = B ∧
          γ.nonce n' = n ∧ γ.text t' = t ∧
          Model.Msg.text t' ∉ Model.analz (Model.spies (γ.bad w) sevs) ∧
          ∀ C a'' m time', Model.Event.delivered C a'' m time' t' ∈ sevs → C = b

-- with no assumption
theorem deliveries_le_one (h : Exec w evs) (B A : Fpr) (n : List UInt8) :
    evs.countP (CEvent.isDeliveryOf B A n) ≤ 1
theorem no_replay (h : Exec w evs) :
    (evs.filter (· = CEvent.delivered B A n time t)).length ≤ 1

-- the client implements Exec.recv
theorem accept_inbox (h : (Client.accept me contacts st x).2 = .delivered d) :
    (Client.accept me contacts st x).1.inbox = st.inbox ++ [d]
theorem accept_exec (h : Exec w evs) (hB : w.honest B) (hsk : w.secretKey B = some skB)
    (hc : Client.pinned contacts = w.contacts B) (hi : st.Inv)
    (hint : Environment.localStateIntegrity evs B st)
    (hacc : (Client.accept skB contacts st x).2 = .delivered d) :
    Exec w (.delivered B d.env.fromFpr d.env.msgId d.env.timestamp d.env.body :: evs) ∧
      Environment.localStateIntegrity
        (.delivered B d.env.fromFpr d.env.msgId d.env.timestamp d.env.body :: evs) B
        (Client.accept skB contacts st x).1
```

Notes on the statements:

* Concrete `delivered_only_to` identifies a message by sender and id, not by body as in §7.8,
  because bodies on bytes can repeat. Uniqueness of `(A, id)` is `rngFresh`.
* Concrete confidentiality is stated of the symbolic counterpart. What derivability of `text t'`
  means for bytes is exactly what `DolevYaoSound` asserts, and nothing more is claimed.
* `no_replay` on bytes uses only check 6 of the concrete code and the seen-cover premise of
  `Exec.recv`. `accept_exec` discharges that premise for the real client from
  `localStateIntegrity`.

### 7.13 How the results depend on each other

```mermaid
flowchart TD
    CR["Core.receive_eq_ok"] --> SR["Sym.receive_eq_ok"]
    LT["longTerm_parts_spies"] --> PK["priEK_/priSK_parts_spies, analz forms"]
    PK --> CS["chatSig_parts_spies<br/>chatSig_encodeEnv_parts_spies"]
    FPS["fake_parts_sign"] --> CS
    KUC["key_used_of_crypt<br/>not_mem_keysFor_of_unused"] --> ASK["analz_send_key"]
    AIS["analz_insert_sealed(_open)"] --> ASK
    PK --> ASK
    ASK --> SKS["sessKey_secret"]
    AIS --> AST["analz_send_text"]
    PK --> AST
    AST --> TS["text_secret"]
    CSO["chatSig_parts_spies_origin"] --> DOT["delivered_only_to"]
    TS --> DOT
    SR --> DOT
    SUT["sent_unique_text"] --> DOT
    TS --> CONF["confidentiality"]
    DOT --> CONF
    SR --> AUTH["authenticity"]
    CS --> AUTH
    SR --> DLO["deliveries_le_one"]
    DLO --> NR["no_replay"]
    AUTH --> IA["injective_agreement"]
    DLO --> IA
    DYS["DolevYaoSound + Assumptions"] --> CAUTH["Security.authenticity"]
    AUTH --> CAUTH
    CAUTH --> CDOT["Security.delivered_only_to"]
    RF["sent_unique (rngFresh)"] --> CDOT
    DYS --> CCONF["Security.confidentiality"]
    CONF --> CCONF
    CRN["Core.receive_not_seen + seen-cover premise"] --> CNR["Security.no_replay"]
    ACC["Client.accept_delivered, State.Inv"] --> AEX["Security.accept_exec"]
```

## 8. Modelling choices worth knowing

* **Perfect cryptography; fingerprints are agents.** In the symbolic instance, `PubKey`, `SecKey`
  and `Fpr` are all `Agent`, and `fingerprint` is the identity. A mis-pinned key therefore fails
  check 4 symbolically. Concretely, the fingerprint is a hash, and `keyBinding` carries the
  difference.
* **Contacts are quantified, not modelled.** `recv` holds for every contact map, so the theorems
  hold whoever the recipient has pinned. Pinning is the out-of-band step of §6.5.
* **One message, no handshake.** There is no session state, and nothing is agreed beyond the
  envelope. Times are authenticated data chosen by the sender. They are not freshness evidence,
  and no theorem says they are accurate.
* **The signing oracle is unbounded** in every context except `chat`, which is stronger than any
  real use of gpg. Domain separation rests on check 3 and, concretely, on `signatureDomain`.
* **Signatures do not hide** (`analz.signed`). This matters for confidentiality: the body is
  protected only by the session-key layer, and `text_secret` is proved with that in mind.
* **The recipient is not authenticated to the sender.** The protocol gives no
  sender-to-recipient guarantee beyond confidentiality, and there are no acknowledgements.
  Delivery and liveness are not claimed: the Spy can drop messages.
* **No forward secrecy.** Once `B ∈ bad`, every message ever sent to B is readable
  (`text_analz_of_bad`). Compromise is static: `bad` is fixed for the whole run.
* **Replay protection is stateful.** It needs a seen-set that is never pruned, rolled back or
  shared between profiles. The symbolic seen-set is the trace itself (`seenIn`). Concretely it is
  the seen-cover premise, which `accept_exec` and `localStateIntegrity` connect to the client.
* **Outside the model:** metadata and traffic analysis, message length, key expiry
  (`OpenPGP.KeyCheck` is enforced by the client, but no theorem relies on it), TLS, the server's
  functional correctness (`Server.Api.fetch_store`, `route_log`, which are not security
  properties), deniability, and multiple devices.
