# lean-chat

An end-to-end-encrypted chat server and client, written in Lean 4. It uses OpenPGP keys to sign and encrypt
messages over HTTP/HTTPS, and comes with a machine-checked Dolev–Yao proof of confidentiality and authenticity.

Status: stages 1–29 of 30 done (skeleton, CI, trust-boundary audit; byte encodings and ASCII armor;
vendored C crypto built with Lean's bundled clang; all primitives bound, tested against official
vectors and OpenSSL, with stated functional contracts; CFB and AES key wrap written in Lean with
inverse proofs; OpenPGP packet framing, parsing identical to gpg's; v4 keys and fingerprints matching gpg's; signatures parsed, made and verified, interoperating with gpg; key generation, with keys gpg imports
and uses; signed messages carrying the lean-chat tag, verified by gpg; encryption and decryption interoperating with
gpg, with the integrity check made before any plaintext is released; the strict lean-chat message format,
sign-then-encrypt, opened by gpg and opening gpg's: milestone M2, OpenPGP interoperability; a gpg interop
matrix, cross-context replay, mutation and fuzz tests; the protocol core, generic over its cryptography,
with the six receive checks and an attack suite; offline chat by exchanging files, with profiles,
pinned contacts and replay protection that survives crashes; the relay server: key directory and
mailboxes over HTTP; the client's HTTP/1.1 stack; chat through the server, keys pinned by fingerprint:
milestone M3, encrypted chat over HTTP; a server that keeps its state across restarts, and end-to-end
tests with real processes, concurrent clients and an evil server; HTTPS on BearSSL's TLS engine, driven
from Lean, with the client checking the server by a pin of its key or by CA certificates: milestone M4,
chat over HTTPS; the interactive chat, and a user guide; the Dolev–Yao message algebra and its
closure operators, the start of the security proof, and their lemma library; the protocol core run
on symbolic terms, the trace semantics, and the forwarding and cross-context attacks that checks 5
and 3 prevent, as traces; honest private keys never leak, and an honest user's chat signature in the
traffic always comes from a message that user sent; the session key of a message to an honest
recipient is never learned; confidentiality: a message to an honest recipient is read by no one
else; authenticity: a message accepted as from an honest sender was sent by that sender, exactly
so, to that recipient, and is accepted only once). See
[docs/USER-GUIDE.md](docs/USER-GUIDE.md) to use lean-chat; [docs/PLAN.md](docs/PLAN.md) for the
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

Chat through the relay server (two terminals, or two machines; the server is not trusted: keys are
pinned by the fingerprint a contact gives you, and every message is checked by the client):

```bash
lake exe lean-chat-server serve --port 8080 --data ./server-data  # the relay: key directory and mailboxes
lake exe lean-chat register alice --server http://127.0.0.1:8080 -p alice   # publishes Alice's key
lake exe lean-chat register bob --server http://127.0.0.1:8080 -p bob
lake exe lean-chat contact fetch alice --fingerprint '…' -p bob   # the fingerprint Alice gave Bob
lake exe lean-chat contact fetch bob -p alice                     # or: see it, and type yes to pin it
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
lake exe lean-chat register alice --server https://127.0.0.1:8443 --server-pin 'sha256//…' -p alice
```

TLS hides who talks to whom from onlookers on the network; the end-to-end guarantees do not depend
on it.

`curl` and the client's HTTP tools (`lean-chat dev http-get`) also talk to the server; see
[docs/TESTING.md](docs/TESTING.md).

Developer tools:

```bash
lake exe lean-chat keygen 'Alice <alice@example.org>' alice   # writes alice.pub.asc and alice.sec.asc
lake exe lean-chat dev pgp-dump alice.pub.asc                   # packets, fingerprints, self-signatures
echo hi | lake exe lean-chat dev pgp-sign alice.sec.asc -o hi.asc   # a signed message with the chat tag
lake exe lean-chat dev pgp-verify --require-tag alice.pub.asc hi.asc  # also: gpg --verify hi.asc
echo secret | lake exe lean-chat dev pgp-encrypt alice.pub.asc -o s.asc   # also: gpg --encrypt -z 0
lake exe lean-chat dev pgp-decrypt alice.sec.asc s.asc                 # also: gpg --decrypt s.asc
echo hi bob | lake exe lean-chat dev seal alice.sec.asc bob.pub.asc -o m.asc  # sign, then encrypt
lake exe lean-chat dev open --require-tag bob.sec.asc alice.pub.asc m.asc     # decrypt, then verify
bash scripts/interop-gpg.sh                                     # every direction against your gpg
```

The secret key file is not passphrase-protected (passphrases are a stretch goal); keep it private.
Contacts identify each other by the *lean-chat fingerprint*, a SHA-256 value printed by `keygen`
(`docs/PLAN.md`, decision D7).
