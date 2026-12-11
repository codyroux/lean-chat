# lean-chat: the modelled interactions and the theorem statements

This document is for readers who know protocol verification: Dolev–Yao models, Paulson's inductive
method, Lowe's agreement properties. It has a sequence diagram for every interaction the formal model
contains, at both the symbolic level (`LeanChat.Model`) and the concrete level (`LeanChat.Security`).
It then outlines every theorem statement, in Lean, without proofs.

[SECURITY_PROOF.md](SECURITY_PROOF.md) says the same things in plain English, and
[ASSUMPTIONS.md](ASSUMPTIONS.md) is the register of assumptions. `docs/PLAN.md` §5–§6 and §10 give
the design. The Lean sources are the authority. Every statement below is copied from them, and
`lake build` checks them.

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
  time runs from top to bottom, so a trace reads from the bottom of a diagram up. `sentSeq` and
  `deliveredSeq` list events oldest first.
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
  `sent`, `delivered` or `skipped`, which the Spy does not see. Handing a message to a recipient is
  never itself an event: the `recv` rule only requires that the Spy could have built the message.
* **Notation.** `⦃x, y⦄` is pairing. `crypt k x` is encryption under `k`. `sign a x` is `a`'s
  signature on `x`, which reveals `x`. `pubEK a` and `priEK a` are an agent's encryption key pair
  (the Cv25519 subkey). `pubSK a` and `priSK a` are its signing key pair (the Ed25519 primary key).
  `sess k` is a session key. `q` is a message's sequence number; `now` a receiver's clock reading.

## 2. The protocol in one message

lean-chat is a one-message protocol, which a client runs once per chat message.

**Concrete** (OpenPGP, RFC 4880 profile):

```
wire = PKESKv3( ECDH-Cv25519(pk_enc(B)) → AES-256 key wrap of K )
       ‖ SEIPDv1_K( OPS ‖ Literal(payload) ‖ Sig_Ed25519,sk(A)(payload; hashed: chat notation, time) ‖ MDC )
payload = "LCv2" ‖ fpr(A)[32] ‖ fpr(B)[32] ‖ id[16] ‖ q[8, BE] ‖ time[8, BE] ‖ len[4, BE] ‖ body (UTF-8)
fpr(X)  = SHA-256 of X's primary key (the lean-chat fingerprint, D7)
q       = how many messages A sent B before this one (D8)
chat notation = protocol@lean-chat=v1, in the signature's hashed subpackets
```

**Symbolic** (`Sym.compose_eq`):

```
X = ⦃ crypt (pubEK B) (key (sess k)),
      crypt (sess k) (sign A ⦃tag chat, ⦃agent A, ⦃agent B, ⦃nonce n, ⦃number q, ⦃number time, text t⦄⦄⦄⦄⦄⦄) ⦄
  = sealed B k (chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩))
```

**Alice–Bob notation:**

```
A → B :  {k}pk(B) , { [chat, A, B, n, q, T, t]sk(A) }k        with n, k, t fresh, q = #A→B so far
```

**The receiver's seven checks** (`Core.receive`, the same code in both instances), in the order
they run:

| # | check | refusal (`Rejection`) | what it rules out |
|---|---|---|---|
| 1 | unseals with our private key, with integrity (MDC) | `undecryptable` | ciphertexts not to us, tampering |
| – | content decodes as an envelope; `fromFpr` is a pinned contact | `malformed`, `unknownSender` | junk, strangers |
| 2 | the signature verifies under that contact's pinned key | `badSignature` | forgery |
| 3 | the signature carries the chat tag in its hashed area | `notForChat` | cross-context replay (§5.2) |
| 4 | the pinned key's fingerprint is `fromFpr` | `senderMismatch` | a sender named under another's key |
| 5 | `toFpr` is our own fingerprint | `notForUs` | surreptitious forwarding (§5.1) |
| 7 | `now − maxAge ≤ time ≤ now + maxSkew` (30 days, 5 minutes) | `stale`, `fromTheFuture` | delivery long after signing (withholding) |
| 6 | `q` is the number expected from `fromFpr` | `replay` (below), `early` (above) | replay, reordering, unnoticed drops (§5.3–5.5) |

Checks 1–5 are `Core.authenticate`, check 7 `Core.onTime`, check 6 `Core.inOrder`. A client that gets
`early` holds the message (it passed 1–5 and 7) and retries it once its turn comes.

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
Message bodies are `text` atoms, so confidentiality can be stated as non-derivability. Sequence
numbers and times are public `number`s.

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

### 3.3 Events, knowledge, freshness, counters

```lean
inductive Event where
  | says (a b : Agent) (x : Msg)                    -- x on the network, nominally a → b
  | sent (a b : Agent) (id seq time t : Nat)        -- honest a composed (id, seq, time, text t) for b
  | delivered (b a : Agent) (id seq time t at : Nat) -- honest b's client accepted it from a at clock `at`
  | gen (x : Msg)                                   -- the attacker invented a fresh value
  | skipped (b a : Agent) (upto : Nat)              -- honest b gave up on a's messages below `upto`

def initSpies (bad : Set Agent) : Set Msg       -- all public keys; private keys of bad agents
def spies (bad) : List Event → Set Msg          -- initSpies, plus every `says` and `gen` payload
def used : List Event → Set Msg                 -- long-term keys, plus parts of every event
def Msg.Inventable : Msg → Prop                 -- nonce, text, key (sess _)

-- The number b expects from a, read from the trace: a delivery moves it on by one, a skip sets it.
def nextStep (b a : Agent) (n : Nat) : Event → Nat
  | .delivered b' a' _ _ _ _ _ => if b' = b ∧ a' = a then n + 1 else n
  | .skipped b' a' j => if b' = b ∧ a' = a then j else n
  | _ => n
def nextIn : List Event → Agent → Agent → Nat
  | [], _, _ => 0
  | ev :: evs, b, a => nextStep b a (nextIn evs b a) ev

-- What A sent B and what B delivered from A, oldest first: (id, seq, time, text).
def sentSeq (evs : List Event) (A B : Agent) : List (Nat × Nat × Nat × Nat)
def deliveredSeq (evs : List Event) (B A : Agent) : List (Nat × Nat × Nat × Nat)
```

### 3.4 The symbolic instance of the protocol's interface

`Protocol.Core` is written once against `Protocol.Scheme`. `Symbolic : Scheme` interprets it on
terms. Keys and fingerprints are agents, and ids, times and bodies are `Nat`.

```lean
def encodeEnv (e : Env) : Msg :=
  ⦃.agent e.fromFpr, ⦃.agent e.toFpr, ⦃.nonce e.msgId, ⦃.number e.seq, ⦃.number e.timestamp, .text e.body⦄⦄⦄⦄⦄
def chatSig (a : Agent) (p : Msg) : Msg := .sign a ⦃.tag .chat, p⦄
def sealed (b : Agent) (k : Nat) (s : Msg) : Msg :=
  ⦃.crypt (.pubEK b) (.key (.sess k)), .crypt (.sess k) s⦄
-- content: sign _ ⦃_, p⦄ ↦ p        verify c: sign a _ ok iff a = c
-- checkTag: sign _ ⦃tag chat, _⦄    unsealWith b: matches sealed b k s (same k in both halves) ↦ s

-- The receiver's window (check 7), for both instances (times in seconds):
def maxAge : Nat := 30 * 86400
def maxSkew : Nat := 300
def window (now : Nat) (t : Nat) : Timeliness :=
  if t + maxAge < now then .stale else if now + maxSkew < t then .future else .timely
```

### 3.5 The rules

Implicit arguments are left out here and in §6.1.

```lean
abbrev Receiver :=
  Agent → (Agent → Option Agent) → (Nat → Timeliness) → (Agent → Nat) → Msg → Except Rejection Env

inductive Run (rcv : Receiver) (bad : Set Agent) : List Event → Prop
  | nil : Run rcv bad []
  | fake : Run rcv bad evs → X ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.says .spy B X :: evs)
  | gen : Run rcv bad evs → x.Inventable → x ∉ used evs → Run rcv bad (.gen x :: evs)
  | send : Run rcv bad evs → A ∉ bad →
      Msg.nonce n ∉ used evs → Msg.key (.sess k) ∉ used evs → Msg.text t ∉ used evs →
      q = (sentSeq evs A B).length →
      Core.compose Symbolic A B n q time k t = .ok X →
      Run rcv bad (.says A B X :: .sent A B n q time t :: evs)
  | recv : Run rcv bad evs → B ∉ bad → X ∈ synth (analz (spies bad evs)) →
      rcv B contacts (window now) (nextIn evs B) X = .ok e →
      Run rcv bad (.delivered B e.fromFpr e.msgId e.seq e.timestamp e.body now :: evs)
  | oracle : Run rcv bad evs → A ∉ bad → X ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.says A .spy (.sign A ⦃.tag (.other j), X⦄) :: evs)
  | skip : Run rcv bad evs → B ∉ bad → nextIn evs B A < j → Run rcv bad (.skipped B A j :: evs)
  | rotate : Run rcv bad evs → A ∉ bad → Run rcv bad (.says A .spy (rotSig A A') :: evs)
  | adopt : Run rcv bad evs → B ∉ bad → rotSig A A' ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.adopted B A A' :: evs)

-- rotSig A A' = sign A ⦃tag rotate, ⦃agent A, agent A'⦄⦄   (Stage 43)

abbrev Trace (bad : Set Agent) := Run (Core.receive Symbolic) bad
```

In `recv`, `contacts` and `now` are universally quantified: the recipient may have pinned anyone,
and its clock may read anything. The time a sender signs is a public `number` it chooses freely in
`send`; its sequence number is forced.

## 4. Symbolic interactions

There is one diagram per rule (§4.1–§4.6), then the compositions the theorems are about
(§4.7–§4.8).

### 4.1 `send`: an honest agent composes

```mermaid
sequenceDiagram
    participant A as A (A ∉ bad)
    participant S as Spy (network, server, keys of bad)
    Note over A: freshness side conditions<br/>nonce n ∉ used evs<br/>key (sess k) ∉ used evs<br/>text t ∉ used evs
    Note over A: numbering: q = (sentSeq evs A B).length<br/>(A has sent B q messages before)
    Note over A: Core.compose Symbolic A B n q time k t<br/>p = encodeEnv ⟨A, B, n, q, time, t⟩<br/>s = chatSig A p = sign A ⦃tag chat, p⦄<br/>X = sealed B k s
    Note over A: local event: sent A B n q time t
    A->>S: says A B X
    Note over S: spies grows by X<br/>used grows by parts {X}
```

Both events are added in one step: `says A B X :: sent A B n q time t :: evs`. The recipient `B` is
arbitrary: it may be honest, compromised, or `spy`. Nothing forces the Spy to pass `X` on.

### 4.2 `recv`: an honest agent receives

```mermaid
sequenceDiagram
    participant S as Spy
    participant B as B (B ∉ bad)
    Note over S: picks any X ∈ synth (analz (spies bad evs))
    S->>B: X (handing X over is not an event)
    Note over B: Core.receive Symbolic B contacts (window now) (nextIn evs B) X<br/>contacts and the clock reading now: arbitrary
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
    else 7. window now e.timestamp ≠ timely
        Note over B: stale, or fromTheFuture
    else 6. e.seq below nextIn evs B e.fromFpr
        Note over B: replay
    else 6. e.seq above it
        Note over B: early (the concrete client holds X, see 6.3)
    else all checks pass
        Note over B: local event: delivered B e.fromFpr e.msgId e.seq e.timestamp e.body now
    end
```

Taken together, the checks accept exactly this (`Sym.receive_eq_ok`):

```
(∃ k, X = sealed B k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = B ∧
contacts e.fromFpr = some e.fromFpr ∧ clock e.timestamp = .timely ∧ e.seq = next e.fromFpr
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

### 4.6 `skip`: the recipient gives up on a gap

```mermaid
sequenceDiagram
    participant B as B (B ∉ bad)
    Note over B: B expects number m = nextIn evs B A from A
    Note over B: B's user accepts that A's messages m to j − 1 are lost (any j above m)
    Note over B: local event: skipped B A j, so B now expects j from A
```

Concretely, the client allows this only up to its lowest held message from `A` (§6.4), so a skip
never jumps past numbers that no message has shown to exist. The model allows any `j`.

### 4.6a `rotate` and `adopt`: naming a successor (Stage 43)

```mermaid
sequenceDiagram
    participant A as A (A ∉ bad)
    participant S as Spy
    participant B as B (B ∉ bad)
    Note over A: retires its key, names A' as its successor
    A->>S: says A spy (sign A ⦃tag rotate, ⦃agent A, agent A'⦄⦄)
    S->>B: any rotSig A A' it can build
    Note over B: local event: adopted B A A', B moves its contact from A to A'
```

The rotation tag is a context of its own: `send` signs with `chat`, `oracle` with `other j`, and
only `rotate` with `rotate`. `rotation_authentic`: if `A` is honest, every `adopted B A A'` follows
`A`'s own notice. With `A`'s key, the attacker has any rotation adopted (`adopted_of_bad`), which is
why a revocation for compromise suspends rotated pins in the client (D23).

Since Stage 51 (D31), `rotate` has a premise: every notice `A` said before names the same `A'`. An
honest key may say its notice again, never name another key. So two notices by `A` naming different
keys mean `A ∈ bad` (`two_successors_leaked`), and a client that sees that suspends the contact.

### 4.7 An honest run (non-vacuity)

```mermaid
sequenceDiagram
    participant A as Alice = user 1
    participant S as Spy
    participant B as Bob = user 2
    Note over A: send, with n = 1, q = 0, time = 0, k = 1, t = 1<br/>local event: sent alice bob 1 0 0 1
    A->>S: says alice bob (sealed bob 1 (chatSig alice (encodeEnv ⟨alice, bob, 1, 0, 0, 1⟩)))
    S->>B: the same X (X ∈ spies ⊆ synth (analz spies))
    Note over B: recv at clock 0, contacts = some, nextIn = 0<br/>Core.receive_compose (Sym.correct alice bob)
    Note over B: local event: delivered bob alice 1 0 0 1 0
```

In Lean this is `honestTrace`, proved a `Trace {spy}` by `honestTrace_trace`. In general it is
`honest_run_possible`: for honest `A` and `B` and any `n`, `time` and `t`, some trace delivers
`(A, n, 0, time, t)` to `B` at clock `time`.

### 4.8 Compromised parties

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
    Note over A: local event: sent A B n q time t
    A->>S: says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩)))
    Note over S: analz: crypt (pubEK B) (key (sess k)) with priEK B gives key (sess k)<br/>crypt (sess k) s with sess k gives s<br/>signed: s gives the envelope, which gives text t
    S->>C: sealed C k s (a re-seal of A's signature)
    Note over C: Core.receive refuses at check 5: toFpr = B ≠ C
```

**(b) The claimed sender is compromised (`A ∈ bad`).** The Spy holds `priSK A` and can forge, with
any number. Authenticity and the ordering theorems therefore assume `A ∉ bad`. No Lean theorem
states this composition: it is a direct use of `gen`, `synth` and `recv`.

```mermaid
sequenceDiagram
    participant S as Spy (holds priSK A)
    participant B as B (honest)
    Note over S: gen nonce n, gen text t, gen key (sess k)
    Note over S: synth: chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩) with priSK A, q = nextIn evs B A<br/>sealed B k (that signature) with the public key pubEK B
    S->>B: says spy B X
    Note over B: all seven checks pass<br/>local event: delivered B A n q time t now, with no sent A B … event
```

## 5. Attacks against weakened receivers

Each attack is a closed Lean term: a `Run` under a copy of `Core.receive` with one check removed.
For each, the real `Core.receive` refuses the attack message, and this is proved by `rfl`.
Together they show that checks 3, 5 and 6 are each necessary, and that the model is strong enough
to find the attacks. The forwarding and cross-context attacks violate authenticity; the replay,
reordering and drop attacks violate no-replay and ordered delivery. Every weakened receiver keeps
check 7.

### 5.1 Surreptitious forwarding (without check 5)

```mermaid
sequenceDiagram
    participant A as Alice = user 1 (honest)
    participant S as Spy (bad = spy, Bob)
    participant C as Carol = user 3 (honest)
    Note over A: local event: sent alice bob 1 0 0 1
    A->>S: says alice bob (sealed bob 1 (chatSig alice (encodeEnv ⟨alice, bob, 1, 0, 0, 1⟩)))
    Note over S: with priEK bob: key (sess 1), then s = chatSig alice (…)<br/>re-seals s to Carol under the same session key 1
    S->>C: fwdMsg = sealed carol 1 s
    Note over C: receiveNoCheck5 accepts<br/>local event: delivered carol alice 1 0 0 1 0
    Note over A,C: Alice never sent anything to Carol
```

```lean
theorem forwarding_attack :
    Run (receiveNoCheck5 Symbolic) fwdBad fwdTrace ∧ alice ∉ fwdBad ∧ carol ∉ fwdBad ∧
      Event.delivered carol alice 1 0 0 1 0 ∈ fwdTrace ∧
      ∀ n q time t, Event.sent alice carol n q time t ∉ fwdTrace

example : Core.receive Symbolic carol some (window 0) (fun _ => 0) fwdMsg = .error .notForUs := rfl
```

### 5.2 Cross-context replay (without check 3)

```mermaid
sequenceDiagram
    participant S as Spy (bad = spy only)
    participant A as Alice = user 1 (honest)
    participant B as Bob = user 2 (honest)
    Note over S: gen nonce 7, gen text 9, gen key (sess 5)
    Note over S: builds encodeEnv ⟨alice, bob, 7, 0, 0, 9⟩ from public atoms and its own values
    S->>A: oracle request: sign this envelope, context other 0
    A->>S: says alice spy ccSig, with ccSig = sign alice ⦃tag (other 0), encodeEnv ccEnv⦄
    Note over S: seals ccSig to Bob under its own key sess 5
    S->>B: ccMsg = sealed bob 5 ccSig
    Note over B: receiveNoCheck3 accepts<br/>local event: delivered bob alice 7 0 0 9 0
    Note over A,B: Alice never sent a chat message
```

```lean
theorem cross_context_attack :
    Run (receiveNoCheck3 Symbolic) ccBad ccTrace ∧ alice ∉ ccBad ∧ bob ∉ ccBad ∧
      Event.delivered bob alice 7 0 0 9 0 ∈ ccTrace ∧
      ∀ b n q time t, Event.sent alice b n q time t ∉ ccTrace

example : Core.receive Symbolic bob some (window 0) (fun _ => 0) ccMsg =
    .error (.notForChat "not signed for lean-chat") := rfl
```

### 5.3 Replay (without check 6)

`receiveNoCheck6` is checks 1–5 and 7 (`authenticate`, then `onTime`), with no counter.

```mermaid
sequenceDiagram
    participant A as Alice = user 1 (honest)
    participant S as Spy (bad = spy)
    participant B as Bob = user 2 (honest)
    Note over A: local event: sent alice bob 1 0 0 1
    A->>S: says alice bob rpMsg
    S->>B: rpMsg
    Note over B: local event: delivered bob alice 1 0 0 1 0
    S->>B: rpMsg again
    Note over B: receiveNoCheck6 accepts<br/>local event: delivered bob alice 1 0 0 1 0, a second time
```

```lean
theorem replay_attack :
    Run receiveNoCheck6 {.spy} rpTrace ∧
      (rpTrace.filter (· = .delivered bob alice 1 0 0 1 0)).length = 2

example : Core.receive Symbolic bob some (window 0) (nextIn [.delivered bob alice 1 0 0 1 0] bob) rpMsg =
    .error .replay := rfl
```

### 5.4 Reordering (without check 6)

```mermaid
sequenceDiagram
    participant A as Alice = user 1 (honest)
    participant S as Spy (bad = spy)
    participant B as Bob = user 2 (honest)
    Note over A: sent alice bob 1 0 0 1 (number 0)
    A->>S: says alice bob ordMsg0
    Note over A: sent alice bob 2 1 0 2 (number 1)
    A->>S: says alice bob ordMsg1
    S->>B: ordMsg1 first
    Note over B: receiveNoCheck6 accepts<br/>delivered bob alice 2 1 0 2 0
    S->>B: then ordMsg0
    Note over B: delivered bob alice 1 0 0 1 0
    Note over A,B: deliveredSeq = [number 1, number 0], not a prefix of sentSeq = [number 0, number 1]
```

```lean
theorem reorder_attack :
    Run receiveNoCheck6 {.spy} reorderTrace ∧
      sentSeq reorderTrace alice bob = [(1, 0, 0, 1), (2, 1, 0, 2)] ∧
      deliveredSeq reorderTrace bob alice = [(2, 1, 0, 2), (1, 0, 0, 1)] ∧
      ¬ deliveredSeq reorderTrace bob alice <+: sentSeq reorderTrace alice bob

-- The real receive finds Alice's second message early: the client holds it.
example : Core.receive Symbolic bob some (window 0) (nextIn ordSent bob) ordMsg1 = .error (.early 0 1) :=
  rfl
```

### 5.5 An unnoticed drop (without check 6)

```mermaid
sequenceDiagram
    participant A as Alice = user 1 (honest)
    participant S as Spy (bad = spy)
    participant B as Bob = user 2 (honest)
    A->>S: ordMsg0 (number 0)
    A->>S: ordMsg1 (number 1)
    Note over S: drops ordMsg0
    S->>B: ordMsg1
    Note over B: receiveNoCheck6 accepts<br/>delivered bob alice 2 1 0 2 0, and nothing tells Bob number 0 is missing
```

```lean
theorem drop_attack :
    Run receiveNoCheck6 {.spy} dropTrace ∧
      deliveredSeq dropTrace bob alice = [(2, 1, 0, 2)] ∧
      ¬ deliveredSeq dropTrace bob alice <+: sentSeq dropTrace alice bob
```

The second send's id, key and text are shown fresh with `occurs`, a decidable subterm test that
bounds `parts` (`parts_occurs`).

## 6. Concrete interactions

### 6.1 Deployments and runs on bytes

```lean
abbrev Fpr := List UInt8                       -- users are named by lean-chat fingerprint

structure World where
  secretKey : Fpr → Option SecretKeyBlock
  named : ∀ f sk, secretKey f = some sk → Concrete.fingerprint sk.pub = f
  honest : Fpr → Prop                          -- runs lean-chat as intended
  leaked : Fpr → Prop                          -- the attacker has the secret key
  contacts : Fpr → Contacts                    -- what each user pinned out of band: List (Fpr × KeyBlock)
  owner : Fpr → Nat                            -- whose each key is (Stage 45)

inductive CEvent where
  | wire (x : List UInt8)
  | outside (a : Fpr) (sig : Signature)
  | sent (a b : Fpr) (id : List UInt8) (seq : Nat) (time : Nat) (body : List UInt8)
  | delivered (b a : Fpr) (id : List UInt8) (seq : Nat) (time : Nat) (body : List UInt8) (at : Nat)
  | skipped (b a : Fpr) (upto : Nat)
  | rotated (a a' : Fpr)                       -- Stage 44: a's key named its successor a'
  | adopted (b a a' : Fpr)                     -- b's client moved its pin of a to a'
  | unpinned (b a : Fpr)                       -- b's client stopped using its pin of a
  | pinned (b f : Fpr) (k : KeyBlock)          -- Stage 56: b's client pinned k under f, out of band

-- What b has pinned after evs: its out-of-band pins, changed by adoptions, unpins and pins (Stage 44);
-- after rotated A A', the new key A' has A's pins (Stage 56, D44), so it is computed for all keys.
def pinsOf (w : World) : List CEvent → Fpr → Contacts
-- Where b's pin of f came from: the keys it was adopted from, back to its out-of-band pin (Stage 56).
def pinChain : List CEvent → Fpr → Fpr → List Fpr

def nextOf : List CEvent → Fpr → Fpr → Nat               -- as nextIn: deliveries count, skips set
def sentSeq (evs : List CEvent) (a b : Fpr) : List Item  -- Item = id × seq × time × body
def deliveredSeq (evs : List CEvent) (b a : Fpr) : List Item
def sentCount (evs : List CEvent) (a b : Fpr) : Nat := (sentSeq evs a b).length

inductive Exec (w : World) : List CEvent → Prop
  | nil : Exec w []
  | net : Exec w evs → Exec w (.wire x :: evs)
  | send : Exec w evs → w.honest A → w.secretKey A = some skA → (pinsOf w evs A).lookup B = some pkB →
      seq = sentCount evs A B →
      Concrete.compose skA pkB id seq time rnd body = .ok x →
      Exec w (.wire x :: .sent A B id seq time body :: evs)
  | recv : Exec w evs → evs.head? = some (.wire x) →   -- the bytes, handed over (Stage 53)
      w.honest B → w.secretKey B = some skB →
      (∀ A, next A = nextOf evs B A) →
      Concrete.receive skB (pinsOf w evs B) now next x = .ok e →
      Exec w (.delivered B e.fromFpr e.msgId e.seq e.timestamp e.body now :: evs)
  | outside : Exec w evs → w.honest A → w.secretKey A = some sk →
      (BytesN.ofBytes? (Bytes.ofList sk.primarySecret) : Option Ed25519.Seed) = some seed →
      OpenPGP.sign seed sigType hashAlgo hashed unhashed data = some sig →
      Exec w (.outside A sig :: evs)
  | skip : Exec w evs → w.honest B → nextOf evs B A < j → Exec w (.skipped B A j :: evs)
  | rotate : Exec w evs → w.honest A → w.secretKey A = some skA → w.secretKey A' = some skA' →
      A' ≠ A → w.owner A' = w.owner A → skA.rotateTo skA'.pub time = .ok m →
      Exec w (.wire m.serialize :: .rotated A A' :: evs)
  | adopt : Exec w evs → w.honest B → (pinsOf w evs B).lookup A = some kA →
      w.secretKey A' = some skA' → A' ≠ A → verifyRotation kA skA'.pub m = .ok r →
      Exec w (.adopted B A A' :: evs)
  | unpin : Exec w evs → w.honest B → Exec w (.unpinned B A :: evs)
  | pin : Exec w evs → w.honest B → Exec w (.pinned B f k :: evs)   -- any key (Stage 56, D43)
```

`Exec` states no assumption.

**Pins are part of the run** (Stage 44). `send` and `recv` use `pinsOf w evs`, which starts from the
out-of-band pins and changes as `adopt` moves a pin to a successor, `unpin` drops one (a revocation
recorded, a suspension under D23, a contact removed), and `pin` adds one during the run (a contact
added, or a key pinned again after a suspension; Stage 56). A `pin` may be of any key: the user may
have been fooled, and `keyBinding` is the assumption that they were not. A user's own rotation gives
the new key the old key's pins. Every key is a key of the deployment (the
attacker's are those of leaked users), so a successor is `skA'.pub` for some user `A'`, and, under
`keyBinding`, every pin is the key of its fingerprint (`Exec.pins_genuine`). `Concrete.compose` and `Concrete.receive` are `Core.compose` and
`Core.receive` at the OpenPGP scheme (`receive` with the window `window now`), the code the
executables run. The `net` rule lets the attacker put any bytes on the wire. Receiving is not
restricted to bytes seen on the wire: `recv` takes any `x`.

### 6.2 `Exec.send`: composing on bytes, through the outbox

```mermaid
sequenceDiagram
    participant U as User A (lean-chat send or chat)
    participant F as A's profile (sent.json: counters and outbox)
    participant K as OS CSPRNG and clock
    participant A as Client A (State.prepareSend)
    participant S as Spy (network and server)
    U->>A: contact name, body
    A->>F: load: seq = st.nextSent fpr(B), the outbox
    A->>S: first, post what the outbox holds from before (removed once the server has it)
    A->>K: freshId, EncryptionRandomness.generate, KeyGen.now
    K-->>A: id (16 bytes), ephemeral X25519 scalar, AES-256 session key K, prefix block, time
    Note over A: Concrete.compose skA pkB id seq time rnd body<br/>"LCv2" ‖ fpr(A) ‖ fpr(pkB) ‖ id ‖ seq ‖ time ‖ len ‖ body, signed with the chat tag,<br/>sealed: PKESK (ECDH, KDF, AES key wrap of K) ‖ SEIPDv1 under K with an MDC
    A->>F: one atomic write: counter for B plus one, the message in the outbox
    Note over A: local event: sent A B id seq time body
    A->>S: wire x (POST to B's mailbox)
    alt the server has it (201)
        A->>F: take it out of the outbox
    else the server refuses it (4xx)
        A->>F: take it out of the outbox, report it dropped
    else unreachable, or a server error
        Note over A,F: it stays in the outbox, posted by the next send, inbox or chat
    end
```

`Security.send_exec` proves that `State.prepareSend` is the `Exec.send` step, under
`sendStateIntegrity`. `Concrete.correct` proves the honest path end to end on bytes, under the
primitive contracts (`Trust.Contracts.Primitives`), for keys of the shape lean-chat generates. With
`Core.receive_compose`, this gives `Concrete.receive_compose`: the recipient accepts exactly the
envelope that was composed, if it expects that number and its clock is in the window.

### 6.3 `Exec.recv`: receiving on bytes, holding, and `Client.accept`

```mermaid
sequenceDiagram
    participant S as Spy (network and server)
    participant B as Client B (lean-chat open, inbox or chat)
    participant F as Profile (inbox.jsonl, held.jsonl)
    participant D as Terminal
    B->>F: take the profile lock, load the state, check State.Inv
    S->>B: any bytes x
    Note over B: Client.accept skB contacts now st x runs Concrete.receive skB (pinned contacts) now (st.next B) x<br/>st.next B f is read from the inbox: one past the last entry of the stream from f to B
    Note over B: checks 1–5 (parse strictly, decrypt, MDC, decode, contact, signature, tag, names)<br/>7: signed time in window now   6: seq = st.next B fromFpr
    alt early: seq above the number expected (and 1–5, 7 hold)
        B->>F: hold x in held.jsonl, with B (once per stream and number)
        B->>D: message got+1 from NAME held: message expected+1 has not arrived
    else another refusal
        B->>D: rejected, with the reason (in chat, a line starting with !)
    else every check passes
        Note over B: the inbox gets the message, st'.next B fromFpr = seq + 1
        Note over B: local event: delivered B e.fromFpr e.msgId e.seq e.timestamp e.body now
    end
    Note over B: release: each message held for B whose turn has come goes through Client.accept again
    B->>F: atomic write of inbox.jsonl, then held.jsonl
    B->>D: show the message, then each released one, or the reason it was rejected (D27)
```

`Security.accept_exec` proves that a delivery by `Client.accept` is a `net` step (the Spy hands over
the bytes) followed by an `Exec.recv` step, from a state whose counters are the run's
(`localStateIntegrity`), and that the new state's counters are again the run's. Since Stage 53
`recv` takes the bytes from the `wire` event just before it, so the run records what each client
accepted, which `NoForgery` is about. A released held message goes through `Client.accept` again,
so it is one more `net` and `recv`: the Spy could have delivered those bytes at that moment. A held message that has gone
stale by its turn is refused by check 7 and reported (D27, `Client.release_accounted`).

**Several keys** (Stage 47). A profile that rotated runs this step with its current key and with
each former key, on one state: the inbox counts per stream, a sender and one of our keys, as
`nextOf evs B A` does. `Security.receiveOne_exec` proves that the whole step (accept, then
release), with any of the profile's keys, extends the run by its bytes and one `recv` per message shown, in the
order shown, and keeps `localStateIntegrity` for every key of the profile; a message held for one
key is never retried with another (`Client.release_other_key`).

### 6.4 `Exec.skip`: accepting a gap

```mermaid
sequenceDiagram
    participant U as User B (lean-chat skip NAME, or /skip)
    participant B as Client B (State.skipGap, then release)
    participant F as Profile (inbox.jsonl)
    U->>B: skip A
    B->>F: load, for each of B's keys K: m = st.next K fpr(A), j = the lowest number held from A for K
    alt nothing held from A, or the lowest held is m itself
        B->>U: nothing from A is held, so there is no gap to skip
    else m < j
        Note over B: inbox entry: skip A m j (numbers m to j − 1 never arrived)
        Note over B: local event: skipped B A j
        Note over B: release the held messages: j, then j + 1, … as long as they follow
        B->>F: write the inbox and the held messages
        B->>U: skipped messages m+1 to j from A, then the released messages
    end
```

`Security.skip_exec` proves that `State.skipGap` is the `Exec.skip` step under
`localStateIntegrity`, and `Security.skipRelease_exec` the skip with what it releases, for every key
of the profile. A skipped message that arrives later is below the counter: a replay.

### 6.5 `Exec.net` and `Exec.outside`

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

### 6.6 The deployment around these rules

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
    Note over A,B: model: w.contacts Bob contains (fpr(A), pkA)<br/>keyBinding: every pinned key is the genuine key of the user it is pinned under
```

**Relaying messages, and a server that misbehaves** (`send`, `inbox`, `chat`). TLS with a pinned
server key hides metadata from onlookers on the network, and no theorem depends on it.

```mermaid
sequenceDiagram
    participant A as Alice's client
    participant S as Relay server (= Spy)
    participant B as Bob's client
    Note over A: Exec.send three times: numbers q, q+1, q+2
    A->>S: POST three messages to Bob's mailbox
    Note over S: drops the first, serves the other two in reverse order
    B->>S: GET … ?after=cursor
    S-->>B: number q+2, then number q+1
    Note over B: both early: held, reported (message q+1 has not arrived)
    alt the first arrives after all
        S-->>B: number q
        Note over B: delivered q, then released q+1, q+2: in Alice's order
    else it never does
        Note over B: lean-chat skip alice: skipped q, then q+1, q+2 shown
    end
    Note over B: the cursor is saved after each page
```

**Crashes and rollback** (`localStateIntegrity`, `sendStateIntegrity`):

```mermaid
sequenceDiagram
    participant S as Spy
    participant B as Bob's client
    participant F as Bob's profile
    S->>B: x, Alice's message number q
    B->>F: inbox.jsonl saved (the counter for Alice is now q+1), message shown
    Note over B: crash before the cursor is saved
    B->>S: GET … ?after=old cursor
    S-->>B: x again
    Note over B: check 6: q is below the counter, so replay is refused
    Note over F: violation: the profile is restored from an old backup, or the key is used from a second profile
    S->>B: x again
    Note over B: the counter is back at q, so x is shown twice<br/>the counter premise of Exec.recv fails, so this run is not in Exec<br/>localStateIntegrity excludes it, and the user guide tells users so
```

The sender side is symmetric: a rolled-back `sent.json` would reuse a number, and the second
message would be refused as a replay. `sendStateIntegrity` excludes it.

**Archiving** (`lean-chat archive`, and automatically above 2000 entries) moves the oldest inbox
entries to `archive.jsonl` and keeps, per sender, the number they reached. No counter changes
(`archive_next`), so `Security.archive_integrity` keeps `localStateIntegrity`, and no event is
needed.

### 6.7 The bridge: `DolevYaoSound`

> **Stage 53 (red-team round 2, S1).** Until Stage 52 the assumption here was stated of every run
> (`ReadDerivable`, `RotationDerivable`), which is false whenever two honest users talk: a run
> accepting an uncomputable but existing forgery is a run of `Exec`. It is now `NoForgery w evs`, a
> property of the run at hand, which can hold (`assumptions_satisfiable`) and fails exactly for a
> forgery (`noForgery_excludes_forgery`); `dolevYaoSound` takes it as a hypothesis and needs no
> assumption.

```mermaid
flowchart LR
    E["Exec w evs<br/>(the concrete code on bytes)"]
    T["∃ γ sevs, Model.Trace (γ.bad w) sevs<br/>∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs<br/>(sent, delivered, skipped, rotated, adopted)"]
    SY["symbolic theorems<br/>about sevs"]
    C["authenticity, delivered_only_to,<br/>confidentiality on evs"]
    O["delivered_prefix,<br/>delivered_except_skips on evs"]
    E -- "dolevYaoSound (proved, no assumption)<br/>for a run with NoForgery w evs, under<br/>localSecrecy w, signatureDomain evs" --> T
    T --> SY
    SY -- "transport along obs and γ<br/>(and rngFresh for delivered_only_to)" --> C
    C -- "authenticity, with the numbering<br/>of Exec.send and check 6" --> O
    E -- "checks 6 and 7 and the counter premise<br/>(no assumption)" --> NR["no_replay, deliveries_le_one,<br/>delivered_increasing, delivered_fresh"]
```

A `Concretization` `γ` maps symbolic agents to fingerprints, and nonces and texts to byte
strings. It need not be injective: two different messages may both say "hello". The `sent`,
`delivered` and `skipped` events of the run, in order, are exactly the images of the symbolic ones.
`wire`, `outside`, `says` and `gen` events are not compared. Because `γ` need not be injective on
agents, the ordering theorems on bytes are proved on `Exec` directly, with `authenticity` (through
`DolevYaoSound`) as their only use of the symbolic model.

**The simulation** (Stages 37–40, `Security.Reading`, `Security.Abstraction`, `Security.Simulation`,
`Security.ReadCases`). The counterpart of a run `evs` is built from it: `sevs = abstract evs`, and
`γ = concretize evs`. Each step owns the indices of its position `L` (the number of events before
it), and messages are read as terms by decrypting them with the recipient's key (`readWire`).

```mermaid
flowchart TB
    subgraph run["a step of Exec, at position L"]
      S["send: Concrete.compose"]
      R["recv: Concrete.receive accepts x<br/>(the wire event just before)"]
      O["outside, skip, net"]
    end
    subgraph abs["abstract evs (Model.Trace)"]
      SS["says A B (sentTerm A B L q time),<br/>sent A B L q time L"]
      RR["gen nonce/text/sess L,<br/>delivered B A j q time j now"]
      OO["oracle signature, skipped, nothing"]
    end
    S --> SS
    R --> RR
    O --> OO
    R -- "readWire (readingAt w evs) skB x = X" --> X["X: the term x reads as"]
    X -- "receive_read (proved):<br/>Core.receive Symbolic accepts X" --> RR
    X -- "NoForgery w evs (assumed, of this run):<br/>X ∈ synth (analz (spies …))" --> RR
    X -. "proved cases: replay (compose_read),<br/>leaked sender" .-> RR
```

`j` is the position of the honest send with the same envelope, or `L` if there is none. A session
key reads with its send's index only together with its send's envelope (`readingAt`), so a replay
reads as exactly the term its send said, and a re-encryption with a fresh session key. The run's
counters are the abstraction's (`nextIn_abstract`, `sentCount_abstract`), its indices are fresh
(`used_abstract_below`), and its observations are the run's (`obs_abstract`).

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

def Core.receive (me) (contacts : S.Fpr → Option S.PubKey) (clock : S.Time → Timeliness)
    (next : S.Fpr → Nat) (w : S.Wire) : Except Rejection S.Env   -- authenticate, onTime, inOrder

theorem Core.receive_eq_ok :
    receive S me contacts clock next w = .ok e ↔
      ∃ s c, S.unsealWith me w = .ok s ∧ (S.content s >>= S.decode) = .ok e ∧
        contacts e.fromFpr = some c ∧ S.verify c s = .ok () ∧ S.checkTag s = .ok () ∧
        S.fingerprint c = e.fromFpr ∧ e.toFpr = S.fingerprint (S.pubOf me) ∧
        clock e.timestamp = .timely ∧ e.seq = next e.fromFpr
theorem Core.receive_eq_ok_iff_authenticate :
    receive S me contacts clock next w = .ok e ↔
      authenticate S me contacts w = .ok e ∧ clock e.timestamp = .timely ∧ e.seq = next e.fromFpr
theorem Core.receive_eq_early :
    receive S me contacts clock next w = .error (.early n m) ↔
      ∃ e, authenticate S me contacts w = .ok e ∧ clock e.timestamp = .timely ∧ n = next e.fromFpr ∧
        m = e.seq ∧ n < m

theorem Core.receive_in_order (h : receive S me contacts clock next w = .ok e) : e.seq = next e.fromFpr
theorem Core.receive_on_time (h : receive S me contacts clock next w = .ok e) :
    clock e.timestamp = .timely
theorem Core.receive_addressed_to_us (h : receive S me contacts clock next w = .ok e) :
    e.toFpr = S.fingerprint (S.pubOf me)
theorem Core.receive_signed_by_contact (h : receive S me contacts clock next w = .ok e) :
    ∃ s c, S.unsealWith me w = .ok s ∧ contacts e.fromFpr = some c ∧ S.fingerprint c = e.fromFpr ∧
      S.verify c s = .ok () ∧ S.checkTag s = .ok ()

theorem Core.receive_compose (hc : S.Correct a b)
    (hw : compose S a (S.pubOf b) id seq time rnd body = .ok w)
    (hcon : contacts (S.fingerprint (S.pubOf a)) = some (S.pubOf a))
    (hclock : clock time = .timely) (hnext : next (S.fingerprint (S.pubOf a)) = seq) :
    receive S b contacts clock next w = .ok (envelope S a (S.pubOf b) id seq time body)

theorem window_eq_timely : window now t = .timely ↔ now ≤ t + maxAge ∧ t ≤ now + maxSkew
```

### 7.2 The OpenPGP instance and the envelope (`Protocol.Concrete`, `Protocol.Envelope`)

```lean
theorem Concrete.correct (h : Trust.Contracts.Primitives) (ha : SenderOk a) (hb : RecipientOk b k) :
    scheme.Correct a b

theorem Concrete.receive_compose (h : Trust.Contracts.Primitives) (ha : SenderOk a) (hb : RecipientOk b k)
    (hw : compose a b.pub id seq time rnd body = .ok w)
    (hcon : contacts.lookup (fingerprint a.pub) = some a.pub)
    (hnow : now ≤ time + maxAge ∧ time ≤ now + maxSkew) (hnext : next (fingerprint a.pub) = seq) :
    receive b contacts now next w = .ok ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩

theorem decode_encode (e : ByteEnvelope) (hv : e.Valid) : Envelope.decode e.encode = .ok e
theorem encode_of_decode (h : Envelope.decode input = .ok e) : e.encode = input
theorem encode_injective (h₁ : e₁.Valid) (h₂ : e₂.Valid) (he : e₁.encode = e₂.encode) : e₁ = e₂
theorem Counters.get_set (c : Counters) (f g : List UInt8) (n : Nat) :
    (c.set f n).get g = if g = f then n else c.get g
```

The codec facts behind `correct` were proved in Stages 6–14: strict parsing, roundtrips,
injective encodings, and seal/open and sign/verify under the contracts.

### 7.3 The symbolic instance (`Model.Symbolic`)

```lean
theorem Sym.correct (a b : Agent) : Symbolic.Correct a b
theorem Sym.encodeEnv_injective (h : encodeEnv e = encodeEnv e') : e = e'
theorem Sym.compose_eq (a b : Agent) (n q time k t : Nat) :
    Core.compose Symbolic a b n q time k t = .ok (sealed b k (chatSig a (encodeEnv ⟨a, b, n, q, time, t⟩)))
theorem Sym.authenticate_eq_ok :
    Core.authenticate Symbolic b contacts X = .ok e ↔
      (∃ k, X = sealed b k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = b ∧
        contacts e.fromFpr = some e.fromFpr
theorem Sym.receive_eq_ok :
    Core.receive Symbolic b contacts clock next X = .ok e ↔
      (∃ k, X = sealed b k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = b ∧
        contacts e.fromFpr = some e.fromFpr ∧ clock e.timestamp = .timely ∧ e.seq = next e.fromFpr
```

### 7.4 Closure algebra (`Model.Closure`, `Model.ClosureLemmas`): the lemmas the proofs rely on

```lean
theorem analz_subset_parts : analz H ⊆ parts H
@[simp] theorem parts_analz : parts (analz H) = parts H
@[simp] theorem analz_parts : analz (parts H) = parts H
theorem analz_insert_key (h : k ∉ keysFor (analz H)) :
    analz (insert (.key k) H) = insert (.key k) (analz H)
@[simp] theorem analz_insert_sign (a : Agent) :
    analz (insert (.sign a x) H) = insert (.sign a x) (analz (insert x H))
theorem analz_insert_crypt (hk : Msg.key (invKey k) ∉ analz H) :
    analz (insert (.crypt k x) H) = insert (.crypt k x) (analz H)
theorem analz_insert_decrypt (hk : Msg.key (invKey k) ∈ analz H) :
    analz (insert (.crypt k x) H) = insert (.crypt k x) (analz (insert x H))
theorem sign_mem_synth :
    Msg.sign a x ∈ synth H ↔ Msg.sign a x ∈ H ∨ (x ∈ synth H ∧ Msg.key (.priSK a) ∈ H)
theorem parts_synth_analz : parts (synth (analz H)) = parts H ∪ synth (analz H)
theorem fake_parts_insert (hX : X ∈ synth (analz H)) : parts (insert X H) ⊆ synth (analz H) ∪ parts H
theorem fake_analz_key  (hX : X ∈ synth (analz H)) : Msg.key k  ∈ analz (insert X H) ↔ Msg.key k  ∈ analz H
theorem fake_analz_text (hX : X ∈ synth (analz H)) : Msg.text n ∈ analz (insert X H) ↔ Msg.text n ∈ analz H
theorem fake_parts_sign (hX : X ∈ synth (analz H)) (hk : Msg.key (.priSK a) ∉ analz H)
    (h : Msg.sign a x ∈ parts (insert X H)) : Msg.sign a x ∈ parts H
```

### 7.5 Traces (`Model.Trace`)

```lean
theorem parts_spies_subset_used : parts (spies bad evs) ⊆ used evs
theorem not_mem_analz_spies_of_fresh (h : x ∉ used evs) : x ∉ analz (spies bad evs)
theorem nextIn_cons (ev : Event) (b a : Agent) : nextIn (ev :: evs) b a = nextStep b a (nextIn evs b a) ev
theorem honest_run_possible (hA : A ∉ bad) (hB : B ∉ bad) (n time t : Nat) :
    ∃ evs, Trace bad evs ∧ Event.delivered B A n 0 time t time ∈ evs
theorem honestTrace_trace : Trace {.spy} honestTrace
```

### 7.6 Long-term key secrecy and regularity (`Model.KeySecrecy`, Stage 26)

These hold for `Run rcv bad` with any `rcv`, because neither `recv` nor `skip` adds to the traffic.

```lean
theorem longTerm_parts_spies (h : Run rcv bad evs) (hk : k.LongTerm)
    (hs : Msg.key k ∈ parts (spies bad evs)) : Msg.key k ∈ initSpies bad
theorem priEK_analz_spies (h : Run rcv bad evs) : Msg.key (.priEK a) ∈ analz (spies bad evs) ↔ a ∈ bad
theorem priSK_analz_spies (h : Run rcv bad evs) : Msg.key (.priSK a) ∈ analz (spies bad evs) ↔ a ∈ bad
theorem chatSig_parts_spies (h : Run rcv bad evs) (hA : A ∉ bad)
    (hs : chatSig A x ∈ parts (spies bad evs)) :
    ∃ B n q time t, x = encodeEnv ⟨A, B, n, q, time, t⟩ ∧ Event.sent A B n q time t ∈ evs
theorem chatSig_encodeEnv_parts_spies (h : Run rcv bad evs) (hA : A ∉ bad)
    (hs : chatSig A (encodeEnv e) ∈ parts (spies bad evs)) :
    e.fromFpr = A ∧ Event.sent A e.toFpr e.msgId e.seq e.timestamp e.body ∈ evs
theorem sent_honest (h : Run rcv bad evs) (hs : Event.sent A B n q time t ∈ evs) : A ∉ bad
theorem delivered_honest (h : Run rcv bad evs) (hd : Event.delivered B A n q time t now ∈ evs) : B ∉ bad
theorem sent_unique_nonce (h : Run rcv bad evs)
    (h1 : Event.sent A B n q time t ∈ evs) (h2 : Event.sent A' B' n q' time' t' ∈ evs) :
    A = A' ∧ B = B' ∧ q = q' ∧ time = time' ∧ t = t'
theorem sent_unique_text (h : Run rcv bad evs)
    (h1 : Event.sent A B n q time t ∈ evs) (h2 : Event.sent A' B' n' q' time' t ∈ evs) :
    A = A' ∧ B = B' ∧ n = n' ∧ q = q' ∧ time = time'
```

### 7.7 Session-key secrecy (`Model.SessionKeys`, Stage 27)

The proof computes exactly how each rule changes `analz`, using two invariants: no ciphertext in the
traffic is under a key that is not yet `used` (`key_used_of_crypt`), and a fresh key opens nothing
(`not_mem_keysFor_of_unused`). A send is identified by a list-suffix hypothesis (`<:+`).

```lean
theorem analz_send_key (h : Run rcv bad evs) (hk : Msg.key (.sess k) ∉ used evs) :
    Msg.key K ∈ analz (insert (sealed B k (chatSig A (encodeEnv e))) (spies bad evs)) ↔
      Msg.key K ∈ analz (spies bad evs) ∨ (K = .sess k ∧ B ∈ bad)
theorem sessKey_secret (h : Run rcv bad evs) (hB : B ∉ bad)
    (hs : Event.says A B (sealed B k s) :: Event.sent A B n q time t :: evs₀ <:+ evs) :
    Msg.key (.sess k) ∉ analz (spies bad evs)
theorem sessKey_analz_of_bad (h : Run rcv bad evs) (hB : B ∈ bad)
    (hs : Event.says a b (sealed B k s) ∈ evs) : Msg.key (.sess k) ∈ analz (spies bad evs)
```

### 7.8 Confidentiality (`Model.Confidentiality`, Stage 28)

```lean
theorem text_secret (h : Run rcv bad evs) (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs)
theorem text_analz_of_bad (h : Run rcv bad evs) (hs : Event.sent A B n q time t ∈ evs) (hB : B ∈ bad) :
    Msg.text t ∈ analz (spies bad evs)
theorem chatSig_parts_spies_origin (h : Run rcv bad evs) (hs : chatSig a x ∈ parts (spies bad evs)) :
    (∃ B n q time t, x = encodeEnv ⟨a, B, n, q, time, t⟩ ∧ Event.sent a B n q time t ∈ evs) ∨
      x ∈ synth (analz (spies bad evs))
theorem confidentiality (h : Trace bad evs) (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs) ∧
      ∀ C a m r time' now, Event.delivered C a m r time' t now ∈ evs → C = B
```

### 7.9 Authenticity, no replay, freshness (`Model.Authenticity`, Stages 29, 31, 36)

```lean
theorem authenticity (h : Trace bad evs) (hd : Event.delivered B A n q time t now ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n q time t ∈ evs
theorem delivered_seq_lt (h : Trace bad evs) (hd : Event.delivered B A n q time t now ∈ evs) :
    q < nextIn evs B A
theorem deliveries_le_one (h : Trace bad evs) (B A : Agent) (q : Nat) :
    evs.countP (isDeliveryOf B A q) ≤ 1
theorem no_replay (h : Trace bad evs) : (evs.filter (· = Event.delivered B A n q time t now)).length ≤ 1
theorem injective_agreement (h : Trace bad evs) (hd : Event.delivered B A n q time t now ∈ evs)
    (hA : A ∉ bad) : Event.sent A B n q time t ∈ evs ∧ evs.countP (isDeliveryOf B A q) = 1
theorem delivered_fresh (h : Trace bad evs) (hd : Event.delivered B A n q time t now ∈ evs) :
    now ≤ time + maxAge ∧ time ≤ now + maxSkew
theorem delivered_within (h : Trace bad evs) (hd : Event.delivered B A n q time t now ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n q time t ∈ evs ∧ now ≤ time + maxAge
```

`authenticity` is non-injective agreement of the recipient with the sender on
`(A, B, n, q, time, t)`; `injective_agreement` adds injectivity. `deliveries_le_one` needs no
honesty assumption: each delivery's number is below the counter after it (`delivered_seq_lt`).

### 7.9a Rotation (`Model.Rotation`, Stage 43)

```lean
theorem rotSig_parts_spies (h : Run rcv bad evs) (hA : A ∉ bad)
    (hs : Msg.sign A ⦃.tag .rotate, y⦄ ∈ parts (spies bad evs)) :
    ∃ A', y = ⦃.agent A, .agent A'⦄ ∧ Event.says A .spy (rotSig A A') ∈ evs
theorem rotation_authentic (h : Run rcv bad evs) (hA : A ∉ bad)
    (hd : Event.adopted B A A' ∈ evs) : Event.says A .spy (rotSig A A') ∈ evs
theorem rotation_possible (hA : A ∉ bad) (hB : B ∉ bad) :
    Trace bad [.adopted B A A', .says A .spy (rotSig A A')]
theorem adopted_of_bad (hA : A ∈ bad) (hB : B ∉ bad) : Trace bad [.adopted B A A']
-- Stage 51: one successor per honest key
theorem rotSig_unique (h : Run rcv bad evs) (hA : A ∉ bad)
    (h1 : Event.says A .spy (rotSig A A₁) ∈ evs) (h2 : Event.says A .spy (rotSig A A₂) ∈ evs) : A₁ = A₂
theorem two_successors_leaked (h : Run rcv bad evs)
    (h1 : rotSig A A₁ ∈ synth (analz (spies bad evs))) (h2 : rotSig A A₂ ∈ synth (analz (spies bad evs)))
    (hne : A₁ ≠ A₂) : A ∈ bad
theorem two_adoptions_leaked (h : Run rcv bad evs)
    (h1 : Event.adopted B₁ A A₁ ∈ evs) (h2 : Event.adopted B₂ A A₂ ∈ evs) (hne : A₁ ≠ A₂) : A ∈ bad
```

### 7.10 Ordered delivery (`Model.Ordering`, Stage 33)

```lean
theorem sent_numbered (h : Run rcv bad evs) (A B : Agent) :
    (sentSeq evs A B).map (·.2.1) = List.range (sentSeq evs A B).length
theorem delivered_increasing (h : Trace bad evs) (B A : Agent) :
    ((deliveredSeq evs B A).map (·.2.1)).Pairwise (· < ·)
theorem delivered_mem_sent (h : Trace bad evs) (hA : A ∉ bad) (hx : x ∈ deliveredSeq evs B A) :
    x ∈ sentSeq evs A B
theorem delivered_numbered (h : Trace bad evs) (hs : ∀ j, Event.skipped B A j ∉ evs) :
    (deliveredSeq evs B A).map (·.2.1) = List.range (deliveredSeq evs B A).length
theorem prefix_of_numbered {α : Type} {num : α → Nat} {d s : List α}
    (hd : d.map num = List.range d.length) (hs : s.map num = List.range s.length)
    (hsub : ∀ x ∈ d, x ∈ s) : d <+: s

theorem delivered_prefix (h : Trace bad evs) (hA : A ∉ bad) (hs : ∀ j, Event.skipped B A j ∉ evs) :
    deliveredSeq evs B A <+: sentSeq evs A B
theorem delivered_or_skipped (h : Trace bad evs) (hi : i < nextIn evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j
theorem delivered_except_skips (h : Trace bad evs) (hA : A ∉ bad) (hi : i < nextIn evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i ∧ x ∈ sentSeq evs A B) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j
```

`delivered_prefix` is a FIFO guarantee for one direction: no reordering, no gap, no duplication,
and no insertion, though a suffix may be outstanding. `delivered_except_skips` names each skip by its
position in the trace and the counter before it, so a gap is accounted for only by a skip that
covered it.

### 7.11 The client's state (`Client.State`)

```lean
inductive Entry where
  | message (d : Delivered)
  | skip (sender : String) (fromFpr toFpr : List UInt8) (first upto : Nat)
abbrev StreamKey := List UInt8 × List UInt8            -- (sender, our receiving key), Stage 47
def Entry.stream (e : Entry) : StreamKey := (e.fromFpr, e.toFpr)
def Entry.covers (e : Entry) : List Nat := List.range' e.first (e.next - e.first)
def nextAfter (base : Archived) (l : List Entry) (s : StreamKey) : Nat
def State.next (st : State) (t f : List UInt8) : Nat := nextAfter st.archived st.inbox (f, t)
def State.Inv (st : State) : Prop := orderedFrom st.archived [] st.inbox = true  -- decidable

theorem inbox_in_order (hi : st.Inv) (t f : List UInt8) :
    (st.inbox.filter (·.stream == (f, t))).flatMap Entry.covers =
      List.range' (st.archived.get (f, t)) (st.next t f - st.archived.get (f, t))
theorem State.Inv.nodup (hi : st.Inv) : (st.messages.map Delivered.key).Nodup
theorem accept_delivered (h : (accept me contacts now st w).2 = .delivered d) :
    receive me (pinned contacts) now (st.next (fingerprint me.pub)) w = .ok d.env ∧
      (accept me contacts now st w).1.inbox = st.inbox ++ [.message d] ∧ d.receivedAt = now ∧
      d.env.toFpr = fingerprint me.pub
theorem accept_next_other (ht : t ≠ fingerprint me.pub) (f : List UInt8) :
    (accept me contacts now st w).1.next t f = st.next t f
theorem release_other_key (ht : t ≠ fingerprint me.pub) (fuel : Nat) (st : State) :
    (∀ f, (release me contacts now fuel st).1.next t f = st.next t f) ∧
      ∀ h ∈ st.held, h.toFpr = t → h ∈ (release me contacts now fuel st).1.held
theorem release_accounted (fuel : Nat) (st : State) : ∀ h ∈ st.held,
    h ∈ (release me contacts now fuel st).1.held ∨
      (∃ x ∈ (release me contacts now fuel st).2, x.held = h) ∨
      h.seq < (release me contacts now fuel st).1.next h.toFpr h.fromFpr
theorem accept_inv (hi : st.Inv) : (accept me contacts now st w).1.Inv
theorem receiveOne_inv (hi : st.Inv) : (receiveOne me contacts now st w).1.Inv
theorem skipGap_eq_some (h : st.skipGap contacts t f = some (st', a, j)) :
    a = st.next t f ∧ a < j ∧ st'.inbox = st.inbox ++ [.skip (senderName contacts f) f t a j] ∧
      st'.held = st.held ∧ st'.sent = st.sent ∧ st'.outbox = st.outbox ∧ st'.archived = st.archived
theorem skip_inv (hi : st.Inv) (h : skip me contacts now st f = some r) : r.1.Inv
theorem archive_next (st : State) (n : Nat) (t f : List UInt8) : (st.archive n).1.next t f = st.next t f
theorem archive_inv (hi : st.Inv) (n : Nat) : (st.archive n).1.Inv
theorem prepareSend_eq_ok (h : st.prepareSend me c id time rnd body = .ok (st', o, w)) :
    compose me c.key id (st.nextSent c.fingerprint) time rnd body = .ok w ∧
      o.seq = st.nextSent c.fingerprint ∧ st'.sent = (st.recordSent c.fingerprint).sent
theorem acceptAll_nodup (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (ws : List (List UInt8)) :
    ((acceptAll me contacts now {} ws).messages.map Delivered.key).Nodup
```

### 7.12 The assumptions (`Trust.Assumptions`)

Each assumption is a `Prop` definition taken as an explicit hypothesis, never an `axiom`.
`trust-report` lists them all and fails if an `axiom` appears anywhere.

```lean
def Environment.keyBinding (w : World) (evs : List CEvent) : Prop :=   -- Stage 56: of the run
  ∀ b f k, PinnedOutOfBand w evs b f k → ∃ sk, w.secretKey f = some sk ∧ sk.pub = k
  -- PinnedOutOfBand: (f, k) ∈ w.contacts b ∨ CEvent.pinned b f k ∈ evs
def Environment.contactsIntegrity (w : World) (evs : List CEvent) (b : Fpr)
    (cs : List Client.Contact) : Prop :=   -- Stage 56, D46
  Client.ContactsWF cs ∧ ∀ f, (Client.pinned cs).lookup f = (pinsOf w evs b).lookup f
def Environment.localSecrecy (w : World) : Prop := ∀ f, w.honest f → ¬ w.leaked f
def Environment.rngFresh (evs : List CEvent) : Prop := (evs.filterMap CEvent.sentId).Nodup
def Environment.signatureDomain (evs : List CEvent) : Prop :=
  ∀ a sig, CEvent.outside a sig ∈ evs → sig.hasChatTag = false
def Environment.localStateIntegrity (evs : List CEvent) (b : Fpr) (st : Client.State) : Prop :=
  ∀ a, st.next a = nextOf evs b a
def Environment.sendStateIntegrity (evs : List CEvent) (a : Fpr) (st : Client.State) : Prop :=
  ∀ b, st.nextSent b = sentCount evs a b

def Environment.wellFormedKeys (w : World) : Prop :=   -- only for the proved cases, Stage 40
  ∀ f sk, w.honest f → w.secretKey f = some sk →
    Protocol.Concrete.SenderOk sk ∧ ∃ k, Protocol.Concrete.RecipientOk sk k

-- Stage 53: a property of the run (Stages 39–52 stated it of every run, which was false)
def DolevYao.NoForgery (w : World) : List CEvent → Prop
  | [] => True
  | .delivered b _ _ _ _ _ _ :: .wire x :: evs =>
    (∀ skB X, w.secretKey b = some skB → readWire (readingAt w (.wire x :: evs)) skB x = .ok X →
      X ∈ Model.synth (Model.analz (Model.spies (badAgents w)
        (gens (CEvent.wire x :: evs).length ++ abstract (.wire x :: evs))))) ∧
    NoForgery w (.wire x :: evs)
  | .adopted _ a a' :: evs =>
    Model.rotSig (agentOf a) (agentOf a') ∈
      Model.synth (Model.analz (Model.spies (badAgents w) (abstract evs))) ∧ NoForgery w evs
  | _ :: evs => NoForgery w evs

structure Assumptions (w : World) (evs : List CEvent) : Prop where
  noForgery : DolevYao.NoForgery w evs
  keyBinding : Environment.keyBinding w evs
  localSecrecy : Environment.localSecrecy w
  signatureDomain : Environment.signatureDomain evs
  rngFresh : Environment.rngFresh evs
```

`NoForgery` is the computational-soundness step, and it cannot be proved in Lean. It claims that the
run at hand is one in which nothing was forged; for an efficient attacker the run that happens is
such a run with overwhelming probability. That rests on:

* EUF-CMA security of Ed25519;
* IND-CCA security of ECDH-Cv25519 with AES key wrap, and of SEIPDv1 with a strict MDC check,
  treated as authenticated encryption;
* fresh, unpredictable randomness for session keys;
* soundness results for Dolev–Yao models.

Given it, the run has a symbolic counterpart (`dolevYaoSound`, §7.14), and its cases that need no
cryptography are proved. It can hold, together with the other assumptions, in a run with an honest
delivery and an honest rotation; and it fails for the run where a client accepts a message its
sender never sent (`Security.Witness`, Stage 53):

```lean
theorem assumptions_satisfiable (hP : Trust.Contracts.Primitives)
    (haA : SenderOk skA) (hrA : RecipientOk skA kA) (haB : SenderOk skB) (hrB : RecipientOk skB kB)
    (haA' : SenderOk skA') (hrA' : RecipientOk skA' kA')
    (hAB : fingerprint skA.pub ≠ fingerprint skB.pub) (hA'A : …) (hA'B : …)
    (hx : compose skA skB.pub id 0 time rnd body = .ok x) (hm : skA.rotateTo skA'.pub t = .ok m) :
    ∃ (w : World) (evs : List CEvent), Exec w evs ∧ Assumptions w evs ∧
      Environment.keyBinding w evs ∧ Environment.localSecrecy w ∧ Environment.wellFormedKeys w ∧
      Environment.signatureDomain evs ∧ Environment.rngFresh evs ∧ DolevYao.NoForgery w evs ∧
      w.honest (fingerprint skA.pub) ∧ w.honest (fingerprint skB.pub) ∧
      CEvent.sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body ∈ evs ∧
      CEvent.delivered (fingerprint skB.pub) (fingerprint skA.pub) id 0 time body time ∈ evs ∧
      CEvent.rotated (fingerprint skA.pub) (fingerprint skA'.pub) ∈ evs ∧
      CEvent.adopted (fingerprint skB.pub) (fingerprint skA.pub) (fingerprint skA'.pub) ∈ evs
theorem noForgery_excludes_forgery (hP : Trust.Contracts.Primitives) (ls : Environment.localSecrecy w)
    (hA : w.honest A) (hB : w.honest B) (hskA : w.secretKey A = some skA)
    (hskB : w.secretKey B = some skB) (hpin : (w.contacts B).lookup A = some skA.pub)
    (ha : SenderOk skA) (hb : RecipientOk skB k)
    (hx : compose skA skB.pub id 0 time rnd body = .ok x) :
    Exec w [.delivered B A id 0 time body time, .wire x] ∧
      ¬ DolevYao.NoForgery w [.delivered B A id 0 time body time, .wire x]
```

`trust-report` requires a witness like `assumptions_satisfiable` for every assumption a theorem of
`LeanChat.Security` takes, except the primitive contracts (`Audit.Witnesses`).
Clocks are not an assumption of any theorem.

### 7.12a Pins and persons (`LeanChat.Security`, Stages 44–45)

```lean
-- no assumption
theorem Exec.pins_genuine (kb : Environment.keyBinding w evs) (h : Exec w evs)
    (hm : (f, k) ∈ pinsOf w evs b) : ∃ sk, w.secretKey f = some sk ∧ sk.pub = k
theorem Exec.delivered_pinned (h : Exec w evs)
    (hs : CEvent.delivered B A n q time t now :: l <:+ evs) : ((pinsOf w l B).lookup A).isSome
theorem no_delivery_after_unpin (h : Exec w (later ++ ev :: evs))
    (hev : ev = CEvent.unpinned B A ∨ ∃ A', ev = CEvent.adopted B A A' ∧ A' ≠ A)
    (hre : ∀ A₀, CEvent.adopted B A₀ A ∉ later) (hpin : ∀ k, CEvent.pinned B A k ∉ later)
    (hrot : ∀ A₀, CEvent.rotated A₀ B ∉ later) : CEvent.delivered B A n q time t now ∉ later
theorem Exec.rotated_owner (h : Exec w evs) (hr : CEvent.rotated A A' ∈ evs) :
    w.owner A' = w.owner A
theorem Exec.rotated_unique (h : Exec w evs) (h1 : CEvent.rotated A A₁ ∈ evs)
    (h2 : CEvent.rotated A A₂ ∈ evs) : A₁ = A₂   -- Stage 51

-- under the assumptions
theorem rotation_authentic (asm : Assumptions w evs) (h : Exec w evs)
    (hd : CEvent.adopted B A A' ∈ evs) (hA : ¬ w.leaked A) : CEvent.rotated A A' ∈ evs
theorem two_successors_leaked (asm : Assumptions w evs) (h : Exec w evs)
    (h1 : CEvent.adopted B₁ A A₁ ∈ evs) (h2 : CEvent.adopted B₂ A A₂ ∈ evs) (hne : A₁ ≠ A₂) :
    w.leaked A   -- Stage 51
-- Stage 56: the condition is about the pin's own chain, so a key pinned again out of band (after
-- a suspension, D23) has the guarantee again
theorem pins_owned (asm : Assumptions w evs) (h : Exec w evs) (hl : l <:+ evs)
    (hm : (f, k) ∈ pinsOf w l b) (hnl : ∀ a ∈ pinChain l b f, ¬ w.leaked a) :
    PinOwned w l b f   -- ∃ b₀ f₀ k₀, w.owner b₀ = w.owner b ∧ PinnedOutOfBand w l b₀ f₀ k₀ ∧ w.owner f = w.owner f₀
theorem authenticity_person (asm : Assumptions w evs) (h : Exec w evs)
    (hd : CEvent.delivered B A n q time t now :: l <:+ evs) (hA : w.honest A)
    (hnl : ∀ a ∈ pinChain l B A, ¬ w.leaked a) :
    CEvent.sent A B n q time t ∈ evs ∧
      ∃ b₀ f₀ k₀, w.owner b₀ = w.owner B ∧ PinnedOutOfBand w l b₀ f₀ k₀ ∧ w.owner A = w.owner f₀
```

### 7.13 The concrete theorems (`LeanChat.Security`, Stages 30–36)

```lean
-- under the assumptions
theorem authenticity (asm : Assumptions w evs) (h : Exec w evs)
    (hd : CEvent.delivered B A n q time t now ∈ evs) (hA : w.honest A) : CEvent.sent A B n q time t ∈ evs
theorem delivered_only_to (asm : Assumptions w evs) (h : Exec w evs)
    (hs : CEvent.sent A B n q time t ∈ evs) (hd : CEvent.delivered C A n q' time' t' now' ∈ evs) :
    C = B ∧ q' = q ∧ time' = time ∧ t' = t
-- the run's own counterpart (Stage 54): γ = concretize evs, sevs = abstract evs
theorem confidentiality (asm : Assumptions w evs) (h : Exec w evs) :
    Model.Trace (badAgents w) (abstract evs) ∧
      evs.filterMap CEvent.obs = (abstract evs).filterMap (concretize evs).obs ∧
      ∀ A B n q time t, CEvent.sent A B n q time t ∈ evs → w.honest B →
        ∃ a b n' t', Model.Event.sent a b n' q time t' ∈ abstract evs ∧ (concretize evs).agent a = A ∧
          (concretize evs).agent b = B ∧ (concretize evs).nonce n' = n ∧ (concretize evs).text t' = t ∧
          Model.Msg.text t' ∉ Model.analz (Model.spies (badAgents w) (abstract evs)) ∧
          ∀ C a'' m r time' now, Model.Event.delivered C a'' m r time' t' now ∈ abstract evs → C = b
-- what is proved on bytes (Security.Bytes, Stage 54), with keyBinding only
theorem sent_bytes_sealed (kb : Environment.keyBinding w evs) (h : Exec w evs)
    (hj : evs.reverse[j]? = some (.sent A B id q time body)) :
    ∃ x skA skB rnd p sm sub pk ct,
      evs.reverse[j + 1]? = some (.wire x) ∧ w.secretKey A = some skA ∧ w.secretKey B = some skB ∧
      encodeEnvelope (Core.envelope scheme skA skB.pub id q time body) = .ok p ∧
      skA.primary.signMessage time p = .ok sm ∧ skB.pub.encryptionKey = .ok sub ∧
      encryptParts sub rnd sm.serialize = some (pk, ct) ∧
      encryptSessionKey sub rnd.ephemeral sessionCipher (Bytes.toList rnd.sessionKey.val) = some pk ∧
      x = (⟨[pk], ct⟩ : Message).serialize
-- the limit: the counterpart's secrecy ignores what is on the network
theorem secrecy_ignores_wire (w : World) (evs : List CEvent) (x : List UInt8) (y : Model.Msg) :
    (y ∈ Model.analz (Model.spies (badAgents w) (abstract (.wire x :: evs)))) ↔
      y ∈ Model.analz (Model.spies (badAgents w) (abstract evs))
theorem delivered_within (asm : Assumptions w evs) (h : Exec w evs)
    (hd : CEvent.delivered B A n q time t now ∈ evs) (hA : w.honest A) :
    CEvent.sent A B n q time t ∈ evs ∧ now ≤ time + maxAge
theorem delivered_prefix (asm : Assumptions w evs) (h : Exec w evs) (hA : w.honest A)
    (hs : ∀ j, CEvent.skipped B A j ∉ evs) : deliveredSeq evs B A <+: sentSeq evs A B
theorem delivered_except_skips (asm : Assumptions w evs) (h : Exec w evs) (hA : w.honest A)
    (hi : i < nextOf evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i ∧ x ∈ sentSeq evs A B) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ CEvent.skipped B A j :: evs₀ ∧ nextOf evs₀ B A ≤ i ∧ i < j

-- with no assumption
theorem deliveries_le_one (h : Exec w evs) (B A : Fpr) (q : Nat) :
    evs.countP (CEvent.isDeliveryOf B A q) ≤ 1
theorem no_replay (h : Exec w evs) : (evs.filter (· = CEvent.delivered B A n q time t now)).length ≤ 1
theorem Exec.delivered_fresh (h : Exec w evs) (hd : CEvent.delivered B A n q time t now ∈ evs) :
    now ≤ time + maxAge ∧ time ≤ now + maxSkew
theorem Exec.sent_numbered (h : Exec w evs) (A B : Fpr) :
    (sentSeq evs A B).map (·.2.1) = List.range (sentSeq evs A B).length
theorem Exec.delivered_increasing (h : Exec w evs) (B A : Fpr) :
    ((deliveredSeq evs B A).map (·.2.1)).Pairwise (· < ·)
theorem Exec.delivered_or_skipped (h : Exec w evs) (hi : i < nextOf evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ CEvent.skipped B A j :: evs₀ ∧ nextOf evs₀ B A ≤ i ∧ i < j

-- the client is the steps of Exec
theorem accept_exec (h : Exec w evs) (hB : w.honest B) (hsk : w.secretKey B = some skB)
    (hc : Environment.contactsIntegrity w evs B contacts) (hint : Environment.localStateIntegrity evs B st)
    (hacc : (Client.accept skB contacts now st x).2 = .delivered d) :
    -- recvEvents B now x d = [deliveredEvent B now d, .wire x]: the bytes, then the delivery
    Exec w (recvEvents B now x d ++ evs) ∧
      Environment.localStateIntegrity (recvEvents B now x d ++ evs) B (Client.accept skB contacts now st x).1
theorem skip_exec (h : Exec w evs) (hB : w.honest B) (hint : Environment.localStateIntegrity evs B st)
    (hs : st.skipGap contacts B f = some (st', a, j)) :
    Exec w (.skipped B f j :: evs) ∧ Environment.localStateIntegrity (.skipped B f j :: evs) B st'
-- with all of a profile's keys (Stage 47): the step inbox, open and chat run for each message
theorem receiveOne_exec (h : Exec w evs) (hBk : B ∈ keys) (hB : w.honest B)
    (hsk : w.secretKey B = some skB) (hc : Environment.contactsIntegrity w evs B contacts)
    (hint : ∀ B' ∈ keys, Environment.localStateIntegrity evs B' st) :
    Exec w (releasedEvents B now (Client.receiveOne skB contacts now st x).2.2 ++
        ((Client.receiveOne skB contacts now st x).2.1.shown.reverse.flatMap (recvEvents B now x)) ++ evs) ∧
      ∀ B' ∈ keys, Environment.localStateIntegrity (…the same events… ++ evs) B'
        (Client.receiveOne skB contacts now st x).1
theorem send_exec (h : Exec w evs) (hA : w.honest A) (hsk : w.secretKey A = some skA)
    (hci : Environment.contactsIntegrity w evs A contacts)
    (hcl : (Client.pinned contacts).lookup c.fingerprint = some c.key)
    (hint : Environment.sendStateIntegrity evs A st)
    (hp : st.prepareSend skA c id time rnd body = .ok (st', o, x)) :
    Exec w (.wire x :: .sent A c.fingerprint id o.seq time body :: evs) ∧
      Environment.sendStateIntegrity (.wire x :: .sent A c.fingerprint id o.seq time body :: evs) A st'
theorem archive_integrity (hint : Environment.localStateIntegrity evs B st) (n : Nat) :
    Environment.localStateIntegrity evs B (st.archive n).1

-- the contact operations are steps of Exec, for every key of a profile (Security.Contacts, Stage 56)
theorem addContact_exec (hnd : keys.Nodup) (hh : ∀ B ∈ keys, w.honest B) (h : Exec w l)
    (hi : ∀ B ∈ keys, Environment.contactsIntegrity w l B cs) (ha : Client.addContact cs c = .ok cs') :
    Exec w (forKeys (fun B => addEvents B c) keys ++ l) ∧                 -- pin steps
      ∀ B ∈ keys, Environment.contactsIntegrity w (forKeys (fun B => addEvents B c) keys ++ l) B cs'
theorem removeContact_exec …   -- unpin steps, for the removed contact's fingerprint
theorem shrink_exec_keys … (hs : ShrinksAll cs cs') …   -- unpin steps: applyRevocation_shrinks,
                                                          -- applyKeyBlock_shrinks, applyRotation_conflict_shrinks
theorem applyRotation_exec … (ha : Client.applyRotation cs notice text newKey now = .ok (.applied cs' m))
    (hw : ∃ sk, w.secretKey r.newFpr = some sk ∧ sk.pub = newKey) : …   -- adopt steps
theorem rotate_contacts (x : List UInt8) (hi : Environment.contactsIntegrity w l B cs) :
    Environment.contactsIntegrity w (.wire x :: .rotated B B' :: l) B' cs   -- the user's own rotation
theorem contactsIntegrity_initial (B : Fpr) (h : w.contacts B = []) :
    Environment.contactsIntegrity w [] B []   -- the witness
```

Notes on the statements:

* Concrete `delivered_only_to` identifies a message by sender and id, not by body as in §7.8,
  because bodies on bytes can repeat. Uniqueness of `(A, id)` is `rngFresh`.
* Concrete confidentiality is stated of the symbolic counterpart, and nothing is claimed about the
  bytes. `NoForgery` is about what clients accept, not what the attacker learns; that the bytes
  reveal nothing is IND-CCA, a probabilistic claim this model cannot state (red-team round 2, S2;
  `docs/ASSUMPTIONS.md`, last section).
* The ordering theorems on bytes are proved on `Exec` directly: the numbering comes from
  `Exec.send`'s premise and check 6, and only "a delivery is one of the sends" uses `authenticity`.

### 7.14 The simulation (`Security.Reading`, `Abstraction`, `Simulation`, `ReadCases`, Stages 37–40)

```lean
-- one message (Stage 37), under the primitive contracts only
theorem compose_read (h : Trust.Contracts.Primitives) (ha : SenderOk a) (hb : RecipientOk b k)
    (hw : Concrete.compose a b.pub id seq time rnd body = .ok w) (ρ : Reading) :
    readWire ρ b w =
      Core.compose Model.Symbolic (agentOf (fingerprint a.pub)) (agentOf (fingerprint b.pub))
        (ρ.nonce env) seq time (ρ.sess (Bytes.toList rnd.sessionKey.val) env) (ρ.text env)
  -- where env = ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩
theorem receive_read (h : Concrete.receive me cs now next w = .ok e) (ρ : Reading)
    (hc : ∀ f, (cs.lookup f).isSome → contacts (agentOf f) = some (agentOf f))
    (hn : ∀ f, next' (agentOf f) = next f) :
    ∃ X, readWire ρ me w = .ok X ∧
      Core.receive Model.Symbolic (agentOf (fingerprint me.pub)) contacts (window now) next' X =
        .ok (ρ.env e)

-- a run (Stage 38), no assumption
theorem obs_abstract (evs : List CEvent) :
    evs.filterMap CEvent.obs = (abstract evs).filterMap (concretize evs).obs
theorem used_abstract_below : ∀ (evs : List CEvent), ∀ y ∈ Model.used (abstract evs),
    msgBelow evs.length y
theorem nextIn_abstract (b a : Fpr) (evs : List CEvent) :
    Model.nextIn (abstract evs) (agentOf b) (agentOf a) = nextOf evs b a
theorem sentCount_abstract (a b : Fpr) (evs : List CEvent) :
    (Model.sentSeq (abstract evs) (agentOf a) (agentOf b)).length = sentCount evs a b

-- the bridge (Stages 39, 53), no assumption
theorem trace_abstract (ls : Environment.localSecrecy w) (h : Exec w evs)
    (sd : Environment.signatureDomain evs) (nf : DolevYao.NoForgery w evs) :
    Model.Trace (badAgents w) (abstract evs)
theorem dolevYaoSound : DolevYaoSound

-- what the assumption still says (Stage 40)
theorem readDerivable_leaked (ls : Environment.localSecrecy w) (hx : Exec w evs)
    (hrecv : Concrete.receive skB cs now next x = .ok e)
    (hX : readWire (readingAt w evs) skB x = .ok X) (hl : w.leaked e.fromFpr) :
    X ∈ Model.synth (Model.analz (Model.spies (badAgents w) (gens evs.length ++ abstract evs)))
theorem readDerivable_replay (hp : Trust.Contracts.Primitives) (hk : Environment.wellFormedKeys w)
    (kb : Environment.keyBinding w evs) (hx : Exec w evs) (hB : w.honest B)
    (hsk : w.secretKey B = some skB)
    (hj : evs.reverse[j]? = some (.sent A B id q time body))
    (hw : evs.reverse[j + 1]? = some (.wire x))
    (hX : readWire (readingAt w evs) skB x = .ok X) :
    X ∈ Model.synth (Model.analz (Model.spies (badAgents w) (gens evs.length ++ abstract evs)))
theorem noForgery_of_rest (hp : Trust.Contracts.Primitives) (hk : Environment.wellFormedKeys w)
    (ls : Environment.localSecrecy w) (kb : Environment.keyBinding w evs) (h : Exec w evs)
    (hr : NoForgeryRest w evs) : DolevYao.NoForgery w evs
```

`DolevYaoSound` is the statement Stages 30–38 assumed, now with `NoForgery w evs` as a hypothesis
(Stage 53); it is a definition in `Security.Simulation`, and `dolevYaoSound` proves it.
`NoForgeryRest` is `NoForgery` with more hypotheses at each step: at a delivery, the sender is not
leaked and the bytes are not those of an honest send to the receiver; at an adoption, the key is
not leaked and never named that successor.

### 7.15 How the results depend on each other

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
    TS --> CONF["confidentiality"]
    DOT --> CONF
    SR --> AUTH["authenticity"]
    CS --> AUTH
    SR --> DSL["delivered_seq_lt"]
    DSL --> DLO["deliveries_le_one"]
    DLO --> NR["no_replay"]
    AUTH --> IA["injective_agreement"]
    DLO --> IA
    SR --> FR["delivered_fresh"]
    AUTH --> DW["delivered_within"]
    FR --> DW
    DSL --> INC["delivered_increasing"]
    SN["sent_numbered"] --> PRE["delivered_prefix"]
    DN["delivered_numbered"] --> PRE
    AUTH --> PRE
    DOS["delivered_or_skipped"] --> DES["delivered_except_skips"]
    AUTH --> DES
    DYS["dolevYaoSound + NoForgery, in Assumptions"] --> CAUTH["Security.authenticity"]
    AUTH --> CAUTH
    CAUTH --> CDOT["Security.delivered_only_to"]
    RF["sent_unique (rngFresh)"] --> CDOT
    DYS --> CCONF["Security.confidentiality"]
    CONF --> CCONF
    CAUTH --> CPRE["Security.delivered_prefix,<br/>delivered_except_skips"]
    ESN["Exec.sent_numbered,<br/>Exec.delivered_numbered,<br/>Exec.delivered_or_skipped"] --> CPRE
    CRN["Core.receive_in_order + counter premise"] --> CNR["Security.no_replay,<br/>Exec.delivered_increasing"]
    CRT["Core.receive_on_time"] --> CFR["Exec.delivered_fresh"]
    ACC["Client.accept_delivered"] --> AEX["Security.accept_exec"]
    SGE["Client.skipGap_eq_some"] --> SEX["Security.skip_exec"]
    PSE["Client.prepareSend_eq_ok"] --> SNX["Security.send_exec"]
```

## 8. Modelling choices worth knowing

* **Perfect cryptography; fingerprints are agents.** In the symbolic instance, `PubKey`, `SecKey`
  and `Fpr` are all `Agent`, and `fingerprint` is the identity. A mis-pinned key therefore fails
  check 4 symbolically. Concretely, the fingerprint is a hash, and `keyBinding` carries the
  difference.
* **Contacts and clocks are quantified, not modelled.** `recv` holds for every contact map and
  every clock reading, so the theorems hold whoever the recipient has pinned and whatever its clock
  says. The freshness theorems speak of the clock readings the run records; what they mean in real
  time depends on the clocks.
* **One message, no handshake.** There is no session state beyond one counter per direction, and
  nothing is agreed beyond the envelope.
* **Ordering is per direction and FIFO with a suffix outstanding.** `delivered_prefix` says nothing
  about the order of messages from different senders, or about the last messages still in transit.
  Skips are the user's decision; the client offers one only up to a message that proves a gap.
* **The signing oracle is unbounded** in every context except `chat`, which is stronger than any
  real use of gpg. Domain separation rests on check 3 and, concretely, on `signatureDomain`.
* **Signatures do not hide** (`analz.signed`). This matters for confidentiality: the body is
  protected only by the session-key layer, and `text_secret` is proved with that in mind.
* **The recipient is not authenticated to the sender.** There are no acknowledgements. Delivery and
  liveness are not claimed: the Spy can drop messages, and the latest ones unnoticed.
* **No forward secrecy.** Once `B ∈ bad`, every message ever sent to B is readable
  (`text_analz_of_bad`). Compromise is static: `bad` is fixed for the whole run.
* **Replay and ordering protection is stateful.** It needs counters that are never rolled back or
  shared between profiles. The symbolic counters are the trace itself (`nextIn`, and `sentSeq` for
  the sender). Concretely they are `Exec`'s premises, which `accept_exec`, `skip_exec`, `send_exec`
  and the two integrity assumptions connect to the client. Archiving changes no counter.
* **Outside the model:** metadata and traffic analysis, message length, key expiry
  (`OpenPGP.KeyCheck` is enforced by the client, but no theorem relies on it), TLS, the outbox's
  re-posting (it only repeats bytes the Spy has anyway), the server's functional correctness
  (`Server.Api.fetch_store`, `route_log`, which are not security properties), deniability, and
  multiple devices.
