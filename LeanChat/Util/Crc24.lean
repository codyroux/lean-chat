/-!
# CRC-24 (RFC 4880 §6.1, RFC 9580 §6.1.1)

The checksum of OpenPGP ASCII armor: initial value `0xB704CE`, generator `0x1864CFB`, processed
most-significant bit first, with no reflection and no final XOR. (In CRC catalogues this is
"CRC-24/OPENPGP", check value `0x21CF02` for `"123456789"`.)

The register stays within 24 bits after every step: shifting left can set bit 24 at most, and XOR with
the generator, which has bit 24 set, clears it again.
-/

namespace LeanChat.Crc24

def init : UInt32 := 0xB704CE
def generator : UInt32 := 0x1864CFB

/-- One bit of the CRC computation. -/
@[inline] def step (c : UInt32) : UInt32 :=
  let c := c <<< 1
  if c &&& 0x1000000 != 0 then c ^^^ generator else c

/-- Feed one byte into the register. -/
def update (crc : UInt32) (b : UInt8) : UInt32 :=
  let c := crc ^^^ (b.toUInt32 <<< 16)
  step (step (step (step (step (step (step (step c)))))))

/-- The CRC-24 of a byte array. -/
def compute (bs : ByteArray) : UInt32 :=
  bs.foldl update init &&& 0xFFFFFF

end LeanChat.Crc24
