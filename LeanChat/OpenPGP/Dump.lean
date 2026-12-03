import LeanChat.OpenPGP.Packet
import LeanChat.OpenPGP.Armor
import LeanChat.Util.Hex

/-!
# Human-readable packet listings

Used by `lean-chat dev pgp-dump`. `gpgHeaderLine` reproduces the header lines of `gpg --list-packets`
exactly, so our parser can be compared with gpg's line by line (`Test/Unit/Packet.lean` does this for
every gpg fixture).
-/

namespace LeanChat.OpenPGP.Dump

/-- Lowercase two-digit hex of a byte. -/
def hexByte (b : UInt8) : String := Hex.encode (ByteArray.mk #[b])

/-- The header line `gpg --list-packets` prints for a packet:
    `# off=N ctb=XX tag=T hlen=H plen=P[ partial][ new-ctb]`. gpg prints `plen=0` for partial bodies. -/
def gpgHeaderLine (i : PacketInfo) : String :=
  let partialBody := i.lengthDesc == "partial"
  let plen := if partialBody then 0 else i.packet.body.length
  s!"# off={i.offset} ctb={hexByte i.ctb} tag={i.packet.tag} hlen={i.headerLen} plen={plen}" ++
    (if partialBody then " partial" else "") ++ (if i.newFormat then " new-ctb" else "")

/-- Pad a string on the right to `n` characters. -/
def padRight (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

/-- One readable line per packet. -/
def describe (i : PacketInfo) : String :=
  let fmt := if i.newFormat then "openpgp" else "legacy"
  let chunks := if i.chunks > 1 then s!", {i.chunks} chunks" else ""
  s!"off={padRight (toString i.offset) 6} ctb={hexByte i.ctb}  tag={padRight (toString i.packet.tag) 3}" ++
    s!"{padRight (tagName i.packet.tag) 54} body={padRight (toString i.packet.body.length) 7}" ++
    s!"header={i.headerLen} ({fmt}, {i.lengthDesc}{chunks})"

/-- Bytes of a packet stream given as binary or as ASCII armor (detected by its BEGIN line). -/
def binaryOrArmored (input : ByteArray) : Except String ByteArray :=
  let isArmor := match String.fromUTF8? input with
    | some s => (s.splitOn "-----BEGIN PGP ").length != 1
    | none => false
  if isArmor then
    match String.fromUTF8? input with
    | some s => match Armor.decode s with
      | .ok b => .ok b.data
      | .error e => .error (toString e)
    | none => .error "input is not valid UTF-8"
  else .ok input

end LeanChat.OpenPGP.Dump
