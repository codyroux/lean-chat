# lean-chat

An end-to-end-encrypted chat server and client, written in Lean 4. It uses OpenPGP keys to sign and encrypt
messages over HTTP/HTTPS, and comes with a machine-checked Dolev–Yao proof of confidentiality and authenticity.

Status: stages 1–8 of 30 done (skeleton, CI, trust-boundary audit; byte encodings and ASCII armor;
vendored C crypto built with Lean's bundled clang; all primitives bound, tested against official
vectors and OpenSSL, with stated functional contracts; CFB and AES key wrap written in Lean with
inverse proofs; OpenPGP packet framing, parsing identical to gpg's; v4 keys and fingerprints matching gpg's; signatures parsed, made and verified, interoperating with gpg). See [docs/PLAN.md](docs/PLAN.md)
for the architecture, the formal model and the stages; [docs/BUILD.md](docs/BUILD.md) and
[docs/TESTING.md](docs/TESTING.md) for how to build and test.
