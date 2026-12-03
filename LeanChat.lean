import LeanChat.Version
import LeanChat.Cli
import LeanChat.Trust.FFI
import LeanChat.Crypto.Hash
import LeanChat.Util.Bytes
import LeanChat.Util.Hex
import LeanChat.Util.BigEndian
import LeanChat.Util.Base64
import LeanChat.Util.Crc24
import LeanChat.OpenPGP.Armor
import LeanChat.Dev

/-!
# LeanChat

Root of the `LeanChat` library. Import modules here that should be built as part of the library
(and therefore be audited by `trust-report`).

Module map (see `docs/PLAN.md` §3 for the full target layout):
* `LeanChat.Version`, `LeanChat.Cli` — version string, shared command-line front end.
* `LeanChat.Util.*` — bytes, hex, big-endian integers, base64, CRC-24 (with roundtrip proofs).
* `LeanChat.Trust.FFI` — every `@[extern]` (the C trust boundary).
* `LeanChat.Crypto.Hash` — typed hash wrappers.
* `LeanChat.OpenPGP.Armor` — ASCII armor.
* `LeanChat.Dev` — `lean-chat dev` developer tools.
-/
