import LeanChat.OpenPGP.KeyGen
import LeanChat.OpenPGP.Armor
import LeanChat.OpenPGP.Dump
import LeanChat.Client.Out

/-!
# `lean-chat keygen`

`lean-chat keygen USERID PREFIX` creates a new identity (`OpenPGP.KeyGen`) and writes:
* `PREFIX.pub.asc`, the transferable public key, to give to contacts or import into gpg;
* `PREFIX.sec.asc`, the unprotected transferable secret key, readable only by its owner where the OS
  supports it.

Existing files are never overwritten. It prints the lean-chat fingerprint, which is what contacts
compare out of band (`docs/PLAN.md`, D7), and the key the way gpg lists it.

With one argument, `lean-chat keygen USERID` creates the key of a profile instead (`Client.Commands`).
-/

namespace LeanChat.Client.Keygen

open OpenPGP

def armored (kind : Armor.Kind) (ps : List Packet) : String :=
  Armor.encode { kind, data := Bytes.ofList (serializeAll ps) }

/-- Write a new file; refuse to overwrite. A secret file is restricted to its owner before the
    content is written. -/
def writeNew (path : System.FilePath) (content : String) (secret : Bool) : IO Unit := do
  if ← path.pathExists then throw (IO.userError s!"{path} already exists; not overwriting it")
  IO.FS.writeFile path ""
  if secret then
    IO.setAccessRights path { user := { read := true, write := true } }
  IO.FS.writeFile path content

/-- Print a key the way `gpg --fingerprint --with-subkey-fingerprints` lists it (`Dump.keyBlockLines`),
    with its fingerprints as `Out.sayFingerprint` shows them. -/
def sayKeyListing (b : KeyBlock) : IO Unit := do
  let mut fprs := (b.primary :: b.subkeys.map (·.1)).map (Bytes.toList ·.fingerprint)
  for l in Dump.keyBlockLines b do
    match fprs, l.startsWith " " with
    | f :: rest, true =>
      Out.sayFingerprint f
      fprs := rest
    | _, _ => Out.say l

/-- Write both key files and print the identity. -/
def writeKeys (b : SecretKeyBlock) (pathPrefix : String) : IO Unit := do
  let pubPath : System.FilePath := pathPrefix ++ ".pub.asc"
  let secPath : System.FilePath := pathPrefix ++ ".sec.asc"
  for p in [pubPath, secPath] do
    if ← p.pathExists then throw (IO.userError s!"{p} already exists; not overwriting it")
  writeNew pubPath (armored .publicKey b.pub.packets) false
  writeNew secPath (armored .privateKey b.packets) true
  Out.say s!"wrote {pubPath} (public key) and {secPath} (secret key, unprotected: keep it private)"
  Out.say ""
  Out.say "lean-chat fingerprint (contacts compare this out of band):"
  Out.sayFingerprint (Bytes.toList b.pub.primary.chatFingerprint)
  Out.say ""
  sayKeyListing b.pub

def usage : String := "usage: lean-chat keygen USERID PREFIX   (e.g. keygen 'Alice <alice@example.org>' alice)"

def run (args : List String) : IO UInt32 := do
  match args with
  | [userId, pathPrefix] =>
    try
      let b ← KeyGen.generateIO (Bytes.toList (Bytes.ofString userId))
      writeKeys b pathPrefix
      return 0
    catch e => Out.warn s!"lean-chat keygen: {e}"; return 1
  | _ => Out.usage usage; return 2

end LeanChat.Client.Keygen
