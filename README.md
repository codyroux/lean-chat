# lean-chat

An end-to-end-encrypted chat server and client, written in Lean 4. It uses OpenPGP keys to sign and encrypt
messages over HTTP/HTTPS, and comes with a machine-checked Dolev–Yao proof of confidentiality and authenticity.

Status: stages 1–2 of 30 done (skeleton, CI, trust-boundary audit; byte encodings and ASCII armor). See [docs/PLAN.md](docs/PLAN.md)
for the architecture, the formal model and the stages; [docs/BUILD.md](docs/BUILD.md) and
[docs/TESTING.md](docs/TESTING.md) for how to build and test.
