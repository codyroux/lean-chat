# lean-chat

An end-to-end-encrypted chat server and client, written in Lean 4. It uses OpenPGP keys to sign and encrypt
messages over HTTP/HTTPS, and comes with a machine-checked Dolev–Yao proof of confidentiality and authenticity.

Status: stages 1–9 of 30 done (skeleton, CI, trust-boundary audit; byte encodings and ASCII armor;
vendored C crypto built with Lean's bundled clang; all primitives bound, tested against official
vectors and OpenSSL, with stated functional contracts; CFB and AES key wrap written in Lean with
inverse proofs; OpenPGP packet framing, parsing identical to gpg's; v4 keys and fingerprints matching gpg's; signatures parsed, made and verified, interoperating with gpg; key generation, with keys gpg imports
and uses). See [docs/PLAN.md](docs/PLAN.md)
for the architecture, the formal model and the stages; [docs/BUILD.md](docs/BUILD.md) and
[docs/TESTING.md](docs/TESTING.md) for how to build and test.

Try it:

```bash
lake exe lean-chat keygen 'Alice <alice@example.org>' alice   # writes alice.pub.asc and alice.sec.asc
lake exe lean-chat dev pgp-dump alice.pub.asc                   # packets, fingerprints, self-signatures
```

The secret key file is not passphrase-protected (passphrases are a stretch goal); keep it private.
Contacts identify each other by the *lean-chat fingerprint*, a SHA-256 value printed by `keygen`
(`docs/PLAN.md`, decision D7).
