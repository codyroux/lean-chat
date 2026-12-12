# lean-chat

An end-to-end-encrypted chat server and client, written in Lean 4. It uses OpenPGP keys to sign and encrypt
messages over HTTP/HTTPS, and comes with a machine-checked Dolev–Yao proof of confidentiality and authenticity.


## Security

[docs/SECURITY_PROOF.md](docs/SECURITY_PROOF.md) says in plain words what is proved, under which
assumptions, and what is not claimed (metadata, forward secrecy, delivery, among others).
[docs/PROTOCOL_MODEL.md](docs/PROTOCOL_MODEL.md) gives every modelled interaction as a sequence
diagram, with the theorem statements in Lean. [docs/ASSUMPTIONS.md](docs/ASSUMPTIONS.md) is the
register of assumptions. `lake exe trust-report`
audits the library: no `axiom` and no `sorry`, foreign code only in `LeanChat.Trust`, each
security theorem with the assumptions it takes and its axioms, and the reference rules (only
`Client.Out` prints, only the protocol makes lean-chat signatures, no weak randomness).
[docs/RED_TEAM.md](docs/RED_TEAM.md) lists the findings of a red-team audit and how each was
resolved.

## Using it

See [docs/USER-GUIDE.md](docs/USER-GUIDE.md) to use lean-chat; [docs/PLAN.md](docs/PLAN.md) for the
architecture, the formal model and the stages; [docs/BUILD.md](docs/BUILD.md) and
[docs/TESTING.md](docs/TESTING.md) for how to build and test.

Chat offline, by exchanging files (profiles live in `~/.lean-chat`, or `$LEAN_CHAT_HOME`):

```bash
lake exe lean-chat keygen 'Alice <alice@example.org>' -p alice   # or: keygen --import a gpg secret key
lake exe lean-chat keygen 'Bob <bob@example.org>' -p bob
lake exe lean-chat export-key -p alice -o alice.asc               # give this file to Bob
lake exe lean-chat whoami -p alice                                # Alice reads her fingerprint to Bob
lake exe lean-chat contact add alice alice.asc --fingerprint '…' -p bob   # Bob pins it (and vice versa)
lake exe lean-chat seal bob 'hello Bob' -p alice -o m.asc         # Alice writes to Bob
lake exe lean-chat open m.asc -p bob                              # Bob reads it; opening it again: replay
```

Chat through the relay server (two terminals on one machine: plain HTTP is allowed only to a server
on your own machine, so across machines use HTTPS, below; the server is not trusted: keys are
pinned by the fingerprint a contact gives you, and every message is checked by the client):

```bash
lake exe lean-chat-server serve --port 8080 --data ./server-data  # the relay: key directory and mailboxes
lake exe lean-chat register alice --server http://127.0.0.1:8080 -p alice   # publishes Alice's key
lake exe lean-chat register bob --server http://127.0.0.1:8080 -p bob
lake exe lean-chat contact fetch alice --fingerprint '…' -p bob   # the fingerprint Alice gave Bob
lake exe lean-chat contact fetch bob -p alice                     # or: see it, and type its last group to pin it
lake exe lean-chat send bob 'hello Bob' -p alice
lake exe lean-chat inbox -p bob                                   # new messages, checked, each shown once
lake exe lean-chat chat bob -p alice                              # or interactively (and `chat alice -p bob`)
```

Over HTTPS: the server prints the pin of its key, and clients check the server by it (or by CA
certificates, `--server-ca FILE`). `register` remembers it with the server:

```bash
bash scripts/gen-dev-cert.sh ./dev-tls                              # self-signed, for localhost
lake exe lean-chat-server serve --port 8443 --tls-cert ./dev-tls/cert.pem --tls-key ./dev-tls/key.pem
#   lean-chat-server listening on https://127.0.0.1:8443
#   TLS key pin (clients use: --server-pin 'sha256//…')
#   mailbox access accepted for: https://127.0.0.1:8443, https://localhost:8443
lake exe lean-chat register alice --server https://127.0.0.1:8443 --server-pin 'sha256//…' -p alice
```

TLS hides who talks to whom from onlookers on the network. The server itself sees everything it
relays; an honest one lets only a mailbox's owner read it (each read is signed by the owner's key),
and never drops a message to make room. The end-to-end guarantees depend on neither.

`curl` and the client's HTTP tools (`lean-chat dev http-get`) also talk to the server; see
[docs/TESTING.md](docs/TESTING.md).

Developer tools:

```bash
lake exe lean-chat keygen 'Alice <alice@example.org>' alice   # writes alice.pub.asc and alice.sec.asc
lake exe lean-chat dev pgp-dump alice.pub.asc                   # packets, fingerprints, self-signatures
echo hi | lake exe lean-chat dev pgp-sign alice.sec.asc -o hi.asc   # a signed message (no lean-chat tag)
lake exe lean-chat dev pgp-verify alice.pub.asc hi.asc               # also: gpg --verify hi.asc
echo secret | lake exe lean-chat dev pgp-encrypt alice.pub.asc -o s.asc   # also: gpg --encrypt -z 0
lake exe lean-chat dev pgp-decrypt alice.sec.asc s.asc                 # also: gpg --decrypt s.asc
echo hi bob | lake exe lean-chat dev seal alice.sec.asc bob.pub.asc -o m.asc  # sign, then encrypt
lake exe lean-chat dev open bob.sec.asc alice.pub.asc m.asc                   # decrypt, then verify
echo hi bob | lake exe lean-chat dev compose alice.sec.asc bob.pub.asc -o c.asc  # a chat message, as send makes it
bash scripts/interop-gpg.sh                                     # every direction against your gpg
```

The secret key file is not passphrase-protected (passphrases are a stretch goal); keep it private.
Contacts identify each other by the *lean-chat fingerprint*, a SHA-256 value printed by `keygen`
(`docs/PLAN.md`, decision D7).


Status: all 30 stages of [docs/PLAN.md](docs/PLAN.md) are done, and three stretch goals: ordered
delivery (stages 31–34, PLAN §10.1), the bounded cutoff (stages 35–36, §10.2), and the simulation half
of the cryptographic assumption (stages 37–40, §10.3). What is still assumed about the cryptography
is that the attacker cannot make a client accept a message it could not build symbolically, which
comes down to unforgeability and IND-CCA. A fourth is done too: key rotation and revocation
(stages 41–45, §10.4). `lean-chat rotate`, `revoke` and `contact import` work, with the server and with
gpg; it is proved that nothing is delivered from a key a client has given up, and that a key pinned
by rotation belongs to the person first pinned, unless a key it was rotated from was compromised.
A red-team audit of that version found seven problems outside what the proofs covered; their fixes
are stages 46–52 (§10.5). Stage 46 is done: no line the client prints from what the server or a
contact sends can pass for a message (proved, and checked by `trust-report`; a line wider than the
terminal is still wrapped by it, and the wrapped part is not covered). So is stage 47: after you
rotate, your contacts' messages to your old and new keys are numbered and checked apart, so none is
lost or taken for a replay, and a held message that fails in its turn is reported (proved: the
client with all its keys is a run of the model). And stage 48: only the protocol makes lean-chat
signatures (`dev pgp-sign` and `dev seal` no longer tag what they sign, unless asked, and never an
envelope), chat and rotation signatures must be binary, and messages must use AES-256. And stage
49: only a mailbox's owner can read or empty it, and a full mailbox refuses new messages instead of
dropping old ones (proved on the server's code). And stage 50: the server reads and checks each
request before taking its lock (proved to answer exactly as before), and limits what one party can
make it hold (bytes per mailbox, registrations per address). And stage 51: a key names one
successor, so a client that sees a key name two suspends the contact (proved: two successors mean a
stolen key); a rotation whose notice did not reach the server is kept and republished
(`rotate --republish`); old keys are deleted 30 days after a rotation; and a server's operator can
give a name locked by a revocation a new key (`lean-chat-server rebind`). Stage 52 closes the audit:
every reproduction in the report is a regression test (`lake test -- red-team`), and
[docs/RED_TEAM.md](docs/RED_TEAM.md) says how each finding was resolved and what remains of it.

A second round of the audit found that the cryptographic assumption of the theorems about the
deployed code was false whenever two honest users talk, so those theorems said nothing. Stage 53
fixes it: the assumption is now about the run at hand, that nothing in it was forged (`NoForgery`).
It is proved that it can hold, in a run with an honest delivery and rotation, and that it fails
exactly when a forgery is accepted. `trust-report` now fails if a theorem takes an assumption that
no theorem shows can hold. Stage 54 states confidentiality precisely: on bytes it is the security of
the encryption (IND-CCA), which the docs name and Lean does not prove (see below). The second round also found that the signature that opens a mailbox
names no server. So a hostile server you also use, or anyone on a plain `http://` connection, could
use your signatures to read and empty your mailbox on another server. Stage 55 fixes it: each
signature names its server, and a server accepts only its own (proved); your client deletes only
messages it received; and plain HTTP is allowed only to a server on your own machine. It also found
that "the client is a run of the model" assumed, without saying so, that the client's contacts are
the model's pins, and that this stopped holding once a contact rotated. Stage 56 fixes it: the
model can pin a key during a run, the assumption is registered, and every contact operation is
proved to keep it; and a key you pin again after checking its fingerprint has the per-person
guarantee again. Stage 57 escapes invisible characters and Unicode line separators in everything
the client prints, so a name or an error cannot hide characters or break a line.

- **OpenPGP in Lean.** Keys, signatures, encryption and the strict lean-chat message format,
  interoperating with gpg in every direction. C is used only for the primitives (Monocypher, BearSSL),
  which are tested against official vectors and have stated contracts.
- **Chat.** Offline by exchanging files, or through a relay server over HTTPS (or plain HTTP to a
  server on your own machine). Contacts are
  pinned by fingerprint. Messages are numbered: each contact's are shown in the order they were
  written, and one that has not arrived holds back the later ones until it does, or until you skip
  it. Messages are kept in an outbox until the server has them. A message signed more than 30 days
  ago is refused, so a server cannot hold one back for months and deliver it later. Replay
  protection survives crashes. There is an interactive chat.
- **A machine-checked security proof.** The client's own protocol code runs in a Dolev–Yao model
  where the attacker controls the network and the server, and also gets honest keys to sign anything
  outside chat. In that model, five things are proved:
  - *confidentiality*: a message to an honest recipient is read by no one else;
  - *authenticity*: a message accepted as from an honest sender was sent by that sender, exactly
    so, to that recipient;
  - *no replay*: no message is accepted twice;
  - *ordered delivery*: an honest contact's messages are shown in the order they were written, with
    none missing in between, except gaps you chose to skip;
  - *freshness*: no message is shown more than 30 days after it was signed (by your clock).

  These carry over to the deployed code under named, audited assumptions. Confidentiality carries
  over only symbolically: that the bytes reveal nothing about a message is the security of the
  encryption (IND-CCA), a claim named in the docs but not proved in Lean. What is proved on bytes
  is that the client seals each message to its recipient's key alone and never puts the plaintext
  on the network.