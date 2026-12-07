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
    { name := "keygen",   summary := "create this profile's key, or import one (--import)",  stage := 9,
      handler := some Client.Commands.keygen },
    { name := "whoami",   summary := "show this profile's key and lean-chat fingerprint",   stage := 15,
      handler := some Client.Commands.whoami },
    { name := "export-key", summary := "print this profile's public key, for contacts",     stage := 15,
      handler := some Client.Commands.exportKey },
    { name := "contact",  summary := "add or fetch (pinning a checked fingerprint), list or remove contacts", stage := 15,
      handler := some Client.Commands.contactWithFetch },
    { name := "seal",     summary := "sign and encrypt a message to a contact (offline)",   stage := 15,
      handler := some Client.Commands.«seal» },
    { name := "open",     summary := "decrypt and check a message, and show it (offline)",  stage := 15,
      handler := some Client.Commands.«open» },
    { name := "register", summary := "publish this profile's public key to a server",       stage := 18,
      handler := some Client.Commands.«register» },
    { name := "send",     summary := "send a message to a contact through the server",      stage := 18,
      handler := some Client.Commands.send },
    { name := "inbox",    summary := "fetch, decrypt, and verify new messages",             stage := 18,
      handler := some Client.Commands.inbox },
    { name := "chat",     summary := "interactive chat session with a contact",             stage := 22,
      handler := some Client.Commands.chat },
    { name := "skip",     summary := "show a contact's held messages, accepting that earlier ones are lost", stage := 32,
      handler := some Client.Commands.«skip» },
    { name := "archive",  summary := "move older inbox entries to archive.jsonl (--keep N, --days D)", stage := 35,
      handler := some Client.Commands.«archive» },
    { name := "revoke",   summary := "revoke this profile's key, and publish the revocation", stage := 42,
      handler := some Client.Commands.«revoke» },
    { name := "rotate",   summary := "a new key for this profile, named by the old one",     stage := 42,
      handler := some Client.Commands.«rotate» },
    { name := "dev",      summary := "developer tools (armor, hashes, packet dumps, ...)",  stage := 2,
      handler := some Dev.run }
  ]

def main (args : List String) : IO UInt32 :=
  Cli.run clientSpec args
