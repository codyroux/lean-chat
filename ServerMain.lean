import LeanChat

/-!
# `lean-chat-server` — the relay server

Thin entry point; all logic lives in the `LeanChat` library. The server is untrusted by design
(see `docs/PLAN.md` §5): it only stores public keys and opaque ciphertexts.
-/

open LeanChat

/-- Command-line interface of the server. Commands without a handler are planned (see `docs/PLAN.md`). -/
def serverSpec : Cli.Spec where
  prog := "lean-chat-server"
  summary := "untrusted key directory and mailbox relay for lean-chat"
  commands := [
    { name := "serve", summary := "run the HTTP server (key directory and mailboxes)", stage := 16,
      handler := some Server.serveCmd },
    { name := "rebind", summary := "bind a name to a new key, after a revocation (operator; server stopped)",
      stage := 51, handler := some Server.rebindCmd }
  ]

def main (args : List String) : IO UInt32 :=
  Cli.run serverSpec args
