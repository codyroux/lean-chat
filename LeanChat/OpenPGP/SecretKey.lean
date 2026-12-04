import LeanChat.OpenPGP.Signature
import LeanChat.Crypto.Curve25519

/-!
# Unprotected secret keys (RFC 9580 §5.5.3)

The body of a Secret-Key (tag 5) or Secret-Subkey (tag 7) packet without passphrase protection:

```
public key body          as in a Public-Key packet (LeanChat.OpenPGP.Key)
00                       S2K usage 0: not protected
MPI(secret)              the secret value
CC CC                    checksum: sum of the MPI's bytes (with its length field) mod 65536
```

The secret value, by algorithm:
* EdDSALegacy: the 32-byte Ed25519 seed, as a big-endian MPI of its bytes in their natural order;
* ECDH Curve25519Legacy: the X25519 scalar, which is little-endian, stored **reversed** (big-endian),
  and clamped (RFC 9580 §5.5.5.6).

Leading zero bytes are stripped by the MPI encoding and restored when parsing. A `SecretKey` keeps the
native 32 bytes: the seed, or the little-endian scalar.

Parsing is fail-closed: protected keys (S2K usage ≠ 0) are refused (`docs/PLAN.md`, D6), the checksum
must match, the encoding must be canonical, and the secret must produce the public key it is stored
with (`SecretKey.consistent`).

Proved:
* `secretKeyBody_serialize`: the structural parser reads back every valid secret key encoding.
* `serialize_of_parseSecretKey`: a parsed secret key re-encodes to exactly its input.
-/

namespace LeanChat.OpenPGP

open Parser

/-- A secret key or subkey of our profile: the public key and its native 32-byte secret. -/
structure SecretKey where
  pub : PublicKey
  /-- The Ed25519 seed, or the little-endian X25519 scalar. -/
  secret : List UInt8
  deriving DecidableEq, Inhabited

/-- The secret as stored in the MPI: the seed as is, the X25519 scalar reversed. -/
def SecretKey.stored (k : SecretKey) : List UInt8 :=
  match k.pub.material with
  | .ed25519 _ => k.secret
  | .cv25519 .. => k.secret.reverse

/-- The two-byte checksum of unprotected secret key material. -/
def secretChecksum (l : List UInt8) : List UInt8 :=
  BigEndian.encodeList 2 ((l.foldl (fun acc b => acc + b.toNat) 0) % 65536)

def SecretKey.serialize (k : SecretKey) : List UInt8 :=
  k.pub.serialize ++ [0] ++ encodeMpi k.stored ++ secretChecksum (encodeMpi k.stored)

def SecretKey.Valid (k : SecretKey) : Prop :=
  k.pub.Valid ∧ k.secret.length = 32 ∧ stripZeros k.stored = k.stored

/-- Natural order from the stored (big-endian MPI) form. -/
def secretFromStored (m : KeyMaterial) (v : List UInt8) : List UInt8 :=
  match m with
  | .ed25519 _ => padLeft 32 v
  | .cv25519 .. => (padLeft 32 v).reverse

def secretKeyBody : Parser SecretKey := do
  let pub ← publicKeyBody
  let usage ← byte
  if usage ≠ 0 then
    fail s!"the secret key is passphrase-protected (S2K usage {usage.toNat}); lean-chat needs an unprotected key"
  let v ← mpi
  let ck ← bytes 2
  if v.length > 32 then fail s!"secret value has {v.length} bytes, more than 32"
  if ck ≠ secretChecksum (encodeMpi v) then fail "secret key checksum mismatch"
  return ⟨pub, secretFromStored pub.material v⟩

/-- Whether the secret produces the public key stored with it. -/
def SecretKey.consistent (k : SecretKey) : Bool :=
  match k.pub.material, (BytesN.ofBytes? (Bytes.ofList k.secret) : Option (BytesN 32)) with
  | .ed25519 p, some seed => (Crypto.Ed25519.publicKey seed).any (Bytes.toList ·.val == p)
  | .cv25519 p _ _, some s => (Crypto.X25519.publicKey s).any (Bytes.toList ·.val == p)
  | _, none => false

/-- Parse a secret key packet body (tag 5 or 7). See the module docstring for the checks. -/
def parseSecretKey (body : List UInt8) : Except ParseError SecretKey :=
  match Parser.run secretKeyBody body with
  | .ok k =>
    if k.serialize ≠ body then .error ⟨0, "secret key encoding is not canonical"⟩
    else if !k.consistent then .error ⟨0, "the secret does not match the public key"⟩
    else .ok k
  | .error e => .error e

/-! ## Proofs -/

theorem padLeft_of_length {l : List UInt8} (h : l.length = 32) : padLeft 32 l = l := by
  simp [padLeft, h]

theorem secretKeyBody_serialize (k : SecretKey) (hv : k.Valid) (r : List UInt8) (pos : Nat) :
    ∃ pos', secretKeyBody ⟨k.serialize ++ r, pos⟩ = .ok (k, ⟨r, pos'⟩) := by
  obtain ⟨hpub, hlen, hs⟩ := hv
  have hstl : k.stored.length = 32 := by
    unfold SecretKey.stored; split <;> simp [hlen]
  -- The public part, read as a prefix.
  have hpre : ∃ pos1, publicKeyBody ⟨k.pub.serialize ++ 0 :: (encodeMpi k.stored ++
      (secretChecksum (encodeMpi k.stored) ++ r)), pos⟩ =
      .ok (k.pub, ⟨0 :: (encodeMpi k.stored ++ (secretChecksum (encodeMpi k.stored) ++ r)), pos1⟩) :=
    publicKeyBody_prefix k.pub hpub _ pos
  obtain ⟨pos1, hp1⟩ := hpre
  obtain ⟨pos2, hm⟩ := mpi_encodeMpi_eq k.stored (by rw [hs]; omega)
    (secretChecksum (encodeMpi k.stored) ++ r) (pos1 + 1)
  rw [hs] at hm
  have hck : (secretChecksum (encodeMpi k.stored)).length = 2 := BigEndian.length_encodeList 2 _
  have hsec : secretFromStored k.pub.material k.stored = k.secret := by
    unfold secretFromStored SecretKey.stored
    split <;> simp [padLeft_of_length, hlen]
  refine ⟨pos2 + 2, ?_⟩
  simp only [secretKeyBody, SecretKey.serialize, List.append_assoc, bind_apply, hp1, List.cons_append,
    List.nil_append, byte_cons, ne_eq, not_true_eq_false, ↓reduceIte, hm,
    bytes_append' 2 _ _ _ hck, hstl, show ¬ (32 > 32) by omega, hsec, pure_apply]

/-- A parsed secret key re-encodes to exactly its input. -/
theorem serialize_of_parseSecretKey {body : List UInt8} {k : SecretKey}
    (h : parseSecretKey body = .ok k) : k.serialize = body := by
  unfold parseSecretKey at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i he _; cases h; exact Classical.not_not.mp he
  · cases h

/-! ## Transferable secret keys -/

/-- A transferable secret key: the public key block, and the secrets of its primary key and subkeys. -/
structure SecretKeyBlock where
  pub : KeyBlock
  primarySecret : List UInt8
  /-- One secret per subkey, in the order of `pub.subkeys`. -/
  subkeySecrets : List (List UInt8)
  deriving Inhabited

def SecretKeyBlock.primary (b : SecretKeyBlock) : SecretKey := ⟨b.pub.primary, b.primarySecret⟩

def SecretKeyBlock.subkeys (b : SecretKeyBlock) : List SecretKey :=
  (b.pub.subkeys.zip b.subkeySecrets).map fun ((k, _), s) => ⟨k, s⟩

/-- The packets of a transferable public key. -/
def KeyBlock.packets (b : KeyBlock) : List Packet :=
  [⟨6, b.primary.serialize⟩] ++ b.directSigs ++
    b.userIds.flatMap (fun (u, sigs) => ⟨13, u⟩ :: sigs) ++
    b.subkeys.flatMap (fun (k, sigs) => ⟨14, k.serialize⟩ :: sigs)

/-- The packets of a transferable secret key. -/
def SecretKeyBlock.packets (b : SecretKeyBlock) : List Packet :=
  let subs := (b.subkeys.zip (b.pub.subkeys.map (·.2))).flatMap fun (k, sigs) =>
    (⟨7, k.serialize⟩ : Packet) :: sigs
  [(⟨5, b.primary.serialize⟩ : Packet)] ++ b.pub.directSigs ++
    b.pub.userIds.flatMap (fun (u, sigs) => (⟨13, u⟩ : Packet) :: sigs) ++ subs

/--
Read one transferable secret key: the order of a public key block, with secret key packets (tags 5
and 7) in place of public ones. Every secret is parsed and checked (`parseSecretKey`).
-/
def secretKeyBlock (ps : List Packet) : Except String SecretKeyBlock := do
  let mut secrets : Array (List UInt8) := #[]
  let mut pubPackets : Array Packet := #[]
  for p in ps do
    if p.tag = 5 || p.tag = 7 then
      match parseSecretKey p.body with
      | .ok k =>
        secrets := secrets.push k.secret
        pubPackets := pubPackets.push ⟨if p.tag = 5 then 6 else 14, k.pub.serialize⟩
      | .error e => throw s!"{if p.tag = 5 then "secret key" else "secret subkey"}: {e}"
    else if p.tag = 6 || p.tag = 14 then
      throw "public key packet in a secret key (only fully unprotected secret keys are supported)"
    else pubPackets := pubPackets.push p
  match ← keyBlocks pubPackets.toList with
  | [b] =>
    match secrets.toList with
    | primary :: subs => return ⟨b, primary, subs⟩
    | [] => throw "no secret key found"
  | bs => throw s!"expected one secret key, found {bs.length}"

end LeanChat.OpenPGP
