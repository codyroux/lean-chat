import LeanChat

/-!
# `lean-chat` — the client CLI

Thin entry point; all logic lives in the `LeanChat` library.
-/

open LeanChat

/-- Command-line interface of the client. Commands without a handler are planned (see `docs/PLAN.md`). -/
def clientSpec : Cli.Spec where
  prog := "lean-chat"
  summary := "end-to-end encrypted chat client using OpenPGP keys"
  commands := [
    { name := "keygen",   summary := "generate a new OpenPGP identity (Ed25519 + Cv25519)", stage := 9,
      handler := some Client.Keygen.run },
    { name := "whoami",   summary := "show this profile's name and fingerprint",            stage := 15 },
    { name := "contact",  summary := "add, fetch, list, or remove pinned contacts",         stage := 15 },
    { name := "seal",     summary := "sign and encrypt a message to a contact (offline)",   stage := 15 },
    { name := "open",     summary := "decrypt and verify a message (offline)",              stage := 15 },
    { name := "register", summary := "publish this profile's public key to a server",       stage := 18 },
    { name := "send",     summary := "send a message to a contact through the server",      stage := 18 },
    { name := "inbox",    summary := "fetch, decrypt, and verify new messages",             stage := 18 },
    { name := "chat",     summary := "interactive chat session with a contact",             stage := 22 },
    { name := "dev",      summary := "developer tools (armor, hashes, packet dumps, ...)",  stage := 2,
      handler := some Dev.run }
  ]

def main (args : List String) : IO UInt32 :=
  Cli.run clientSpec args
