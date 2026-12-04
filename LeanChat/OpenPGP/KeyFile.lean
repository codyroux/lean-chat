import LeanChat.OpenPGP.Dump
import LeanChat.OpenPGP.Armor
import LeanChat.OpenPGP.SecretKey

/-!
# Keys and fingerprints as files and text

Shared by the client and the server: reading a transferable public or secret key from a file's bytes
(binary or armored), armoring keys, lean-chat fingerprints as users type and read them, and the rule
for profile, contact and user names.
-/

namespace LeanChat.OpenPGP

def packetsOf (raw : ByteArray) : Except String (List Packet) := do
  let data ← Dump.binaryOrArmored raw
  match parsePackets (Bytes.toList data) with
  | .ok infos => pure (infos.map (·.packet))
  | .error e => throw s!"malformed packet stream {e}"

/-- The one transferable public key in `raw` (binary or armored). -/
def readKeyBlock (raw : ByteArray) : Except String KeyBlock := do
  let blocks ← keyBlocks (← packetsOf raw)
  let [b] := blocks | throw s!"expected one key, found {blocks.length}"
  return b

/-- The one transferable secret key in `raw` (binary or armored). -/
def readSecretKeyBlock (raw : ByteArray) : Except String SecretKeyBlock := do
  secretKeyBlock (← packetsOf raw)

def armorKey (b : KeyBlock) : String :=
  Armor.encode { kind := .publicKey, data := Bytes.ofList (serializeAll b.packets) }

def armorSecretKey (b : SecretKeyBlock) : String :=
  Armor.encode { kind := .privateKey, data := Bytes.ofList (serializeAll b.packets) }

/-- A lean-chat fingerprint typed by a user: 64 hex digits, spaces allowed, either case. -/
def parseFingerprint (s : String) : Option (List UInt8) := do
  let b ← Hex.decode (String.ofList (s.toList.filter (!·.isWhitespace)))
  if b.size = 32 then some (Bytes.toList b) else none

def showFingerprint (f : List UInt8) : String := formatFingerprint (Bytes.ofList f)

/-- Profile, contact and user names: letters, digits, `.`, `_`, `-`; not starting with `.`; at most
    64 characters. -/
def profileNameOk (n : String) : Bool :=
  !n.isEmpty && n.length ≤ 64 && !n.startsWith "." &&
    n.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

end LeanChat.OpenPGP
