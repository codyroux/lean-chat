import LeanChat.OpenPGP.Pkesk
import LeanChat.OpenPGP.Seipd
import LeanChat.OpenPGP.SignedMessage
import LeanChat.Crypto.Random

/-!
# Encrypted messages (RFC 9580 §10.3)

An encrypted message is one or more PKESK packets (one per recipient key), then one SEIPDv1 packet:

```
PKESK(recipient 1) … PKESK(recipient n)   the session key, encrypted to each recipient (`Pkesk`)
SEIPD v1                                  the packets of the message, encrypted with the session key (`Seipd`)
```

**What we write** (`encryptPackets`): one PKESK to the recipient's encryption subkey, a fresh AES-256
session key, and the plaintext packets in a SEIPDv1 packet. `encryptLiteral` puts a literal data
packet inside; Stage 12 puts a signed message there.

**What we read** (`decryptPackets`): the PKESKs addressed to one of our encryption subkeys (by key ID,
or the all-zero "hidden recipient" ID) are tried; PKESKs for other keys are skipped unread, so a
message to several recipients still decrypts. The first session key that decrypts opens the SEIPD
packet, which returns its plaintext only after the MDC check passes. Refused, each with its reason:
* data encrypted without integrity protection (the old SED packet, tag 9);
* AEAD-encrypted data (tag 20) and password-encrypted messages (SKESK, tag 3), which our profile
  does not use;
* compressed plaintext (`parseContent`), as for signed messages.

Proved:
* `decryptPackets_encryptPackets`: under the primitive contracts, the holder of the recipient
  subkey's secret decrypts exactly the plaintext that was encrypted;
  `decryptWithKey_encryptParts`: also with the session key it was encrypted under (Stage 37).
-/

namespace LeanChat.OpenPGP

open LeanChat.Crypto

/-- The random choices of one encryption. -/
structure EncryptionRandomness where
  /-- The ephemeral X25519 scalar of the key agreement. -/
  ephemeral : X25519.Scalar
  /-- The AES-256 session key. -/
  sessionKey : BytesN 32
  /-- The random first block of the SEIPD plaintext. -/
  prefixBlock : Aes.Block

/-- Fresh randomness from the OS CSPRNG. -/
def EncryptionRandomness.generate : IO EncryptionRandomness := do
  return { ephemeral := ← Random.bytesN 32, sessionKey := ← Random.bytesN 32,
           prefixBlock := ← Random.bytesN 16 }

/-- The session key cipher we use: AES-256. -/
def sessionCipher : UInt8 := 9

/-! ## Encrypting -/

/-- Encrypt the plaintext packet bytes `plain` to `recipient`, an ECDH encryption subkey: the PKESK
    and the SEIPD packet body. -/
def encryptParts (recipient : PublicKey) (rnd : EncryptionRandomness) (plain : List UInt8) :
    Option (Pkesk × List UInt8) := do
  let pkesk ← encryptSessionKey recipient rnd.ephemeral sessionCipher (Bytes.toList rnd.sessionKey.val)
  -- The wrapped key fits its 1-byte length (48 bytes for AES-256): checked, not assumed.
  if pkesk.wrapped.length ≥ 256 then none
  let k ← Aes.Key.ofBytes? rnd.sessionKey.val
  let body ← Seipd.encrypt k rnd.prefixBlock plain
  return (pkesk, body)

/-- The packets of `encryptParts`. -/
def encryptPackets (recipient : PublicKey) (rnd : EncryptionRandomness) (plain : List UInt8) :
    Option (List Packet) :=
  (encryptParts recipient rnd plain).map fun (p, body) => [⟨1, p.serialize⟩, ⟨18, body⟩]

/-- Encrypt a literal data packet. -/
def encryptLiteral (recipient : PublicKey) (rnd : EncryptionRandomness) (l : Literal) :
    Option (List Packet) :=
  encryptPackets recipient rnd (serialize ⟨11, l.serialize⟩)

/-! ## Decrypting -/

/-- Split an encrypted message into its PKESK bodies and its SEIPD body. -/
def splitEncrypted (ps : List Packet) : Except String (List (List UInt8) × List UInt8) :=
  match ps.reverse with
  | [] => .error "not an encrypted message: no packets"
  | last :: revKeys =>
    let keys := revKeys.reverse
    if last.tag = 9 then
      .error "the data is encrypted without integrity protection (SED, tag 9); lean-chat refuses it"
    else if last.tag = 20 then .error "AEAD-encrypted data (tag 20) is not supported"
    else if last.tag ≠ 18 then
      .error s!"not an encrypted message: it ends with {tagName last.tag}, not encrypted data"
    else if keys.any (·.tag == 3) then
      .error "password-encrypted messages (SKESK) are not supported"
    else if keys.isEmpty || !keys.all (·.tag == 1) then
      .error "not an encrypted message: expected public-key encrypted session keys, then encrypted data"
    else .ok (keys.map (·.body), last.body)

/-- Try our secret subkey `k` on a PKESK body: `none` if the PKESK is addressed to another key. -/
def trySessionKey (k : SecretKey) (body : List UInt8) : Option (Except String (UInt8 × List UInt8)) :=
  match pkeskKeyId? body with
  | some id =>
    if id = Bytes.toList k.pub.keyId ∨ id = wildcardKeyId then
      some (match parsePkesk body with
        | .ok p => decryptSessionKey k p
        | .error e => .error s!"malformed session key packet: {e}")
    else none
  | none => none

/-- The first success in a list of attempts. -/
def firstOk {α : Type} : List (Except String α) → Option α
  | [] => none
  | .ok a :: _ => some a
  | .error _ :: rest => firstOk rest

/-- The session key: from the first PKESK addressed to one of `keys` that decrypts. -/
def findSessionKey (keys : List SecretKey) (pkesks : List (List UInt8)) :
    Except String (UInt8 × List UInt8) :=
  let attempts := pkesks.flatMap fun b => keys.filterMap (trySessionKey · b)
  match firstOk attempts with
  | some r => .ok r
  | none =>
    match attempts with
    | [] =>
      let ids := pkesks.filterMap pkeskKeyId?
      let unsupported := pkesks.length - ids.length
      .error (s!"the message is not encrypted to this key (it is for key IDs {
        ", ".intercalate (ids.map (upperHex ∘ Bytes.ofList))}" ++
        (if unsupported > 0 then
          s!"; {unsupported} session key packet(s) have a version other than 3, which lean-chat does not support"
        else "") ++ ")")
    | _ :: _ =>
      .error ((attempts.findSome? fun | .error e => some e | .ok _ => none).getD sessionKeyError)

/-- A session key for another cipher than AES-256 (Stage 48, red-team F7c): lean-chat encrypts only
    with AES-256, and its keys ask for nothing else. -/
def cipherError (algo : UInt8) : String :=
  s!"the message is encrypted with cipher {algo}; lean-chat accepts only AES-256 ({sessionCipher})"

/-- Decrypt an encrypted message with our secret encryption subkeys: the plaintext packet bytes,
    released only after the integrity check. The session key must be for AES-256. -/
def decryptPackets (keys : List SecretKey) (ps : List Packet) : Except String (List UInt8) := do
  let (pkesks, body) ← splitEncrypted ps
  let (algo, key) ← findSessionKey keys pkesks
  if algo ≠ sessionCipher then throw (cipherError algo)
  match Aes.Key.ofBytes? (Bytes.ofList key) with
  | some k => Seipd.decrypt k body
  | none => .error sessionKeyError

/-- `decryptPackets`, also returning the session key that opened the message (for the security
    proof's reading of messages as terms, `Security.Reading`). -/
def decryptWithKey (keys : List SecretKey) (ps : List Packet) :
    Except String (List UInt8 × List UInt8) := do
  let (pkesks, body) ← splitEncrypted ps
  let (algo, key) ← findSessionKey keys pkesks
  if algo ≠ sessionCipher then throw (cipherError algo)
  match Aes.Key.ofBytes? (Bytes.ofList key) with
  | some k => return (key, ← Seipd.decrypt k body)
  | none => .error sessionKeyError

/-- What an encrypted message may contain: literal data, or a signed message. -/
inductive Content where
  | literal (l : Literal)
  | signed (m : SignedMessage)

/-- Read the plaintext packets of an encrypted message. -/
def parseContent (plain : List UInt8) : Except String Content :=
  match parsePackets plain with
  | .error e => .error s!"malformed plaintext packets {e}"
  | .ok infos =>
    match infos.map (·.packet) with
    | [p] =>
      if p.tag = 11 then
        match parseLiteral p.body with
        | .ok l => .ok (.literal l)
        | .error e => .error s!"literal data: {e}"
      else if p.tag = 8 then
        .error "compressed messages are not supported (lean-chat never compresses; with gpg, use -z 0)"
      else .error s!"unexpected {tagName p.tag} packet inside the encrypted data"
    | ps => (parseSignedMessage ps).map .signed

/-- Our secret keys that can decrypt: the ECDH subkeys. -/
def SecretKeyBlock.decryptionKeys (b : SecretKeyBlock) : List SecretKey :=
  b.subkeys.filter fun k => k.pub.material matches .cv25519 ..

/-- The encryption subkey of a public key: the newest ECDH subkey whose newest good binding
    signature allows encryption. -/
def KeyBlock.encryptionKey (b : KeyBlock) : Except String PublicKey :=
  let usable := b.subkeys.filter fun (k, sigs) =>
    (k.material matches .cv25519 ..) &&
      ((flagsFrom (subkeyReports b k sigs)).map
        (· &&& (Subpacket.flagEncryptComms ||| Subpacket.flagEncryptStorage) != 0)).getD false
  match usable.foldl (fun best (k, _) => match best with
      | some b => if k.created ≥ b.created then some k else some b
      | none => some k) none with
  | some k => .ok k
  | none => .error "the key has no usable encryption subkey (an ECDH subkey with a good binding signature)"

/-! ## Proofs -/

theorem keyId_length (h : Trust.Contracts.Primitives) (k : PublicKey) :
    (Bytes.toList k.keyId).length = 8 := by
  have hs := (h.hashSizes (Bytes.ofList (fingerprintInput k.serialize))).1
  rw [← Bytes.size_eq_length]
  simp [PublicKey.keyId, keyIdOf, PublicKey.fingerprint, fingerprintOfBody, Crypto.Hash.sha1] at hs ⊢
  simp [hs]

theorem pkeskKeyId?_serialize (p : Pkesk) (hk : p.keyId.length = 8) :
    pkeskKeyId? p.serialize = some p.keyId := by
  simp [pkeskKeyId?, Pkesk.serialize, hk]

theorem encryptSessionKey_fields {recipient : PublicKey} {e : X25519.Scalar} {algo : UInt8}
    {key : List UInt8} {p : Pkesk} (hp : encryptSessionKey recipient e algo key = some p) :
    p.keyId = Bytes.toList recipient.keyId ∧ p.ephemeral.length = 32 := by
  unfold encryptSessionKey at hp
  split at hp
  · cases hp
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hp
    obtain ⟨_, _, v, _, _, _, _, _, _, _, rfl⟩ := hp
    refine ⟨rfl, ?_⟩
    show (Bytes.toList v.val).length = 32
    rw [← Bytes.size_eq_length]; exact v.property

/-- `decryptPackets` is the plaintext of `decryptWithKey`. -/
theorem decryptPackets_eq (keys : List SecretKey) (ps : List Packet) :
    decryptPackets keys ps = (decryptWithKey keys ps).map Prod.snd := by
  unfold decryptPackets decryptWithKey
  cases splitEncrypted ps with
  | error => rfl
  | ok r =>
    obtain ⟨pkesks, body⟩ := r
    simp only [bind, Except.bind]
    cases findSessionKey keys pkesks with
    | error => rfl
    | ok r =>
      obtain ⟨algo, key⟩ := r
      simp only
      by_cases ha : algo = sessionCipher
      · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]
        cases Aes.Key.ofBytes? (Bytes.ofList key) with
        | none => rfl
        | some k =>
          simp only
          cases Seipd.decrypt k body <;> rfl
      · simp [ha, throw, throwThe, MonadExceptOf.throw, Except.map]

/-- **Only AES-256** (Stage 48, F7c): whatever `decryptWithKey` opens, it opened with a session key
    that a PKESK addressed to one of our keys gave for AES-256. -/
theorem decryptWithKey_aes256 {keys : List SecretKey} {ps : List Packet} {key plain : List UInt8}
    (h : decryptWithKey keys ps = .ok (key, plain)) :
    ∃ pkesks body, splitEncrypted ps = .ok (pkesks, body) ∧
      findSessionKey keys pkesks = .ok (sessionCipher, key) := by
  unfold decryptWithKey at h
  cases hs : splitEncrypted ps with
  | error => simp [hs, bind, Except.bind] at h
  | ok r =>
    obtain ⟨pkesks, body⟩ := r
    cases hf : findSessionKey keys pkesks with
    | error => simp [hs, hf, bind, Except.bind] at h
    | ok r =>
      obtain ⟨algo, key'⟩ := r
      by_cases ha : algo = sessionCipher
      · subst ha
        refine ⟨pkesks, body, rfl, ?_⟩
        simp only [hs, hf, bind, Except.bind, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hk : Aes.Key.ofBytes? (Bytes.ofList key') with
        | none => simp [hk] at h
        | some k =>
          cases hd : Seipd.decrypt k body with
          | error => simp [hk, hd] at h
          | ok p =>
            simp [hk, hd, pure, Except.pure] at h
            rw [← h.1]; exact hf
      · simp [hs, hf, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- **The recipient decrypts what was encrypted to it, with the session key it was encrypted
    under.** If `k` is a secret ECDH subkey whose point is `R = X25519(s, 9)`, then for any
    randomness, `decryptWithKey [k]` returns the session key of the randomness and exactly the
    plaintext that `encryptParts` encrypted to `k`'s public key. -/
theorem decryptWithKey_encryptParts (h : Trust.Contracts.Primitives)
    (s : X25519.Scalar) (R : X25519.Point) (hR : X25519.publicKey s = some R)
    (k : SecretKey) (hsec : k.secret = Bytes.toList s.val) {kh kc : UInt8}
    (hmat : k.pub.material = .cv25519 (Bytes.toList R.val) kh kc)
    (rnd : EncryptionRandomness) {plain : List UInt8} {p : Pkesk} {body : List UInt8}
    (he : encryptParts k.pub rnd plain = some (p, body)) :
    p.Valid ∧
      decryptWithKey [k] [⟨1, p.serialize⟩, ⟨18, body⟩] = .ok (Bytes.toList rnd.sessionKey.val, plain) := by
  unfold encryptParts at he
  simp only [Option.bind_eq_bind] at he
  cases hp : encryptSessionKey k.pub rnd.ephemeral sessionCipher (Bytes.toList rnd.sessionKey.val) with
  | none => simp [hp] at he
  | some p' =>
    simp only [hp, Option.bind_some] at he
    by_cases hw : p'.wrapped.length ≥ 256
    · simp [hw] at he
    · cases hk : Aes.Key.ofBytes? rnd.sessionKey.val with
      | none => simp [hw, hk] at he
      | some kk =>
        cases hb : Seipd.encrypt kk rnd.prefixBlock plain with
        | none => simp [hw, hk, hb] at he
        | some body' =>
          simp only [hw, hk, hb, ↓reduceIte, Option.bind_some, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hid, heph⟩ := encryptSessionKey_fields hp
          have hkl : p'.keyId.length = 8 := by rw [hid]; exact keyId_length h k.pub
          have hv : p'.Valid := ⟨hkl, heph, by omega⟩
          have hlen : cipherKeyLength sessionCipher = some (Bytes.toList rnd.sessionKey.val).length := by
            rw [← Bytes.size_eq_length, rnd.sessionKey.property]; rfl
          have hsk := decryptSessionKey_encryptSessionKey h s R hR k hsec hmat rnd.ephemeral hlen hp
          have hd := Seipd.decrypt_encrypt h kk rnd.prefixBlock plain body' hb
          refine ⟨hv, ?_⟩
          simp [decryptWithKey, splitEncrypted, findSessionKey, trySessionKey, pkeskKeyId?_serialize p' hkl,
            hid, parsePkesk_serialize p' hv, hsk, firstOk, hk, hd, bind, Except.bind, pure, Except.pure]

/-- **The recipient decrypts what was encrypted to it.** If `k` is a secret ECDH subkey whose point
    is `R = X25519(s, 9)`, then for any randomness, `decryptPackets [k]` returns exactly the plaintext
    that `encryptPackets` encrypted to `k`'s public key. -/
theorem decryptPackets_encryptParts (h : Trust.Contracts.Primitives)
    (s : X25519.Scalar) (R : X25519.Point) (hR : X25519.publicKey s = some R)
    (k : SecretKey) (hsec : k.secret = Bytes.toList s.val) {kh kc : UInt8}
    (hmat : k.pub.material = .cv25519 (Bytes.toList R.val) kh kc)
    (rnd : EncryptionRandomness) {plain : List UInt8} {p : Pkesk} {body : List UInt8}
    (he : encryptParts k.pub rnd plain = some (p, body)) :
    p.Valid ∧ decryptPackets [k] [⟨1, p.serialize⟩, ⟨18, body⟩] = .ok plain := by
  obtain ⟨hv, hd⟩ := decryptWithKey_encryptParts h s R hR k hsec hmat rnd he
  exact ⟨hv, by rw [decryptPackets_eq, hd]; rfl⟩

/-- The same for the packets of `encryptPackets`. -/
theorem decryptPackets_encryptPackets (h : Trust.Contracts.Primitives)
    (s : X25519.Scalar) (R : X25519.Point) (hR : X25519.publicKey s = some R)
    (k : SecretKey) (hsec : k.secret = Bytes.toList s.val) {kh kc : UInt8}
    (hmat : k.pub.material = .cv25519 (Bytes.toList R.val) kh kc)
    (rnd : EncryptionRandomness) {plain : List UInt8} {ps : List Packet}
    (he : encryptPackets k.pub rnd plain = some ps) :
    decryptPackets [k] ps = .ok plain := by
  unfold encryptPackets at he
  cases hp : encryptParts k.pub rnd plain with
  | none => simp [hp] at he
  | some pb =>
    obtain ⟨p, body⟩ := pb
    simp only [hp, Option.map_some, Option.some.injEq] at he
    subst he
    exact (decryptPackets_encryptParts h s R hR k hsec hmat rnd hp).2

end LeanChat.OpenPGP
