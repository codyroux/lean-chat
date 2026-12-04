import LeanChat.Crypto.Cfb
import LeanChat.Crypto.Hash
import LeanChat.Trust.Contracts

/-!
# Symmetrically encrypted, integrity-protected data, version 1 (RFC 9580 §5.13.1)

The body of a SEIPD packet (tag 18), version 1:

```
01                       version 1
CFB(k, IV = 0) of:
  R (16 random bytes) ‖ R[14..16]       the prefix (`Cfb.openpgpPrefix`)
  plaintext                             the packets of the message (literal data, or a signed message)
  D3 14                                 the header of the MDC packet (tag 19, length 20)
  SHA-1(everything above)               the MDC: modification detection code
```

**Decryption releases nothing before the MDC is checked.** `decrypt` CFB-decrypts, recomputes the
SHA-1 over the prefix, the plaintext and the MDC header, compares it with the stored one in constant
time (`Bytes.ctEqList`), and only then returns the plaintext. Every failure after decryption gives the
same error, and the prefix's repeated "quick check" bytes are never examined (`Crypto.Cfb`), so the
decryptor is not an oracle for anything but "intact or not".

SHA-1 here is mandated by SEIPDv1. It protects integrity *inside* the encryption, where collision
attacks do not apply (`docs/PLAN.md`, D7).

Proved:
* `decrypt_encrypt`: under the hash-size contract (SHA-1 gives 20 bytes), decryption returns exactly
  what was encrypted. CFB's inversion itself needs no contract (`Cfb.decryptList_encryptList`).
-/

namespace LeanChat.OpenPGP.Seipd

open LeanChat.Crypto

/-- The header of the MDC packet: new-format tag 19, length 20. -/
def mdcHeader : List UInt8 := [0xD3, 0x14]

/-- The MDC: SHA-1 of the prefix, the plaintext and the MDC header. -/
def mdc (hashed : List UInt8) : List UInt8 := Bytes.toList (Hash.sha1 (Bytes.ofList hashed))

/-- The SEIPDv1 packet body encrypting `plain` under `k`, with the random prefix block `r`. -/
def encrypt (k : Aes.Key) (r : Aes.Block) (plain : List UInt8) : Option (List UInt8) :=
  let hashed := Cfb.openpgpPrefix r ++ plain ++ mdcHeader
  (Cfb.encryptList k Cfb.zeroIv (hashed ++ mdc hashed)).map (1 :: ·)

/-- The one error for a failed integrity check, whatever the cause. -/
def integrityError : String :=
  "integrity check (MDC) failed: the message was modified, or the session key is wrong"

/-- Decrypt a SEIPDv1 packet body. Returns the plaintext only if the MDC matches. -/
def decrypt (k : Aes.Key) (body : List UInt8) : Except String (List UInt8) :=
  match body with
  | [] => .error "empty encrypted data packet"
  | v :: c =>
    if v ≠ 1 then
      .error s!"unsupported encrypted data version {v.toNat} (lean-chat supports version 1, with MDC)"
    else match Cfb.decryptList k Cfb.zeroIv c with
      | none => .error "decryption failed: a primitive returned a result of the wrong size"
      | some p =>
        if p.length < 18 + 22 then .error integrityError
        else
          let hashed := p.take (p.length - 20)
          if Bytes.ctEqList (mdc hashed) (p.drop (p.length - 20)) &&
              hashed.drop (hashed.length - 2) == mdcHeader then
            .ok ((hashed.take (hashed.length - 2)).drop 18)
          else .error integrityError

theorem length_mdc (h : Trust.Contracts.Primitives) (l : List UInt8) : (mdc l).length = 20 := by
  unfold mdc
  rw [← Bytes.size_eq_length]
  exact (h.hashSizes _).1

/-- Decryption returns exactly what was encrypted. -/
theorem decrypt_encrypt (h : Trust.Contracts.Primitives) (k : Aes.Key) (r : Aes.Block)
    (plain c : List UInt8) (he : encrypt k r plain = some c) : decrypt k c = .ok plain := by
  unfold encrypt at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨c', hc', rfl⟩ := he
  have hd := Cfb.decryptList_encryptList k Cfb.zeroIv _ c' hc'
  -- Lengths.
  have hpre := Cfb.length_openpgpPrefix r
  have hm := length_mdc h (Cfb.openpgpPrefix r ++ plain ++ mdcHeader)
  have hhl : (Cfb.openpgpPrefix r ++ plain ++ mdcHeader).length = 18 + plain.length + 2 := by
    simp [hpre, mdcHeader]; omega
  have htot : (Cfb.openpgpPrefix r ++ plain ++ mdcHeader ++ mdc (Cfb.openpgpPrefix r ++ plain ++ mdcHeader)).length
      = 18 + plain.length + 2 + 20 := by
    rw [List.length_append, hhl, hm]
  have hlt : ¬ (18 + plain.length + 2 + 20 < 18 + 22) := by omega
  have hsub : 18 + plain.length + 2 + 20 - 20 = 18 + plain.length + 2 := by omega
  have htake := List.take_left' (l₂ := mdc (Cfb.openpgpPrefix r ++ plain ++ mdcHeader)) hhl
  have hdrop := List.drop_left' (l₂ := mdc (Cfb.openpgpPrefix r ++ plain ++ mdcHeader)) hhl
  have h2 : 18 + plain.length + 2 - 2 = 18 + plain.length := by omega
  have hpl : (Cfb.openpgpPrefix r ++ plain).length = 18 + plain.length := by simp [hpre]
  have hhead : (Cfb.openpgpPrefix r ++ plain ++ mdcHeader).drop (18 + plain.length) = mdcHeader :=
    List.drop_left' hpl
  have hbody : (Cfb.openpgpPrefix r ++ plain ++ mdcHeader).take (18 + plain.length) =
      Cfb.openpgpPrefix r ++ plain := List.take_left' hpl
  have hplain : (Cfb.openpgpPrefix r ++ plain).drop 18 = plain := List.drop_left' hpre
  simp only [decrypt, ne_eq, not_true_eq_false, ↓reduceIte, hd, htot, hlt, hsub, htake, hdrop,
    Bytes.ctEqList_self, hhl, h2, hhead, beq_self_eq_true, Bool.and_self, hbody, hplain]

end LeanChat.OpenPGP.Seipd
