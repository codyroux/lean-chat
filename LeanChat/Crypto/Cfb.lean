import LeanChat.Crypto.Aes

/-!
# CFB mode (NIST SP 800-38A §6.3, CFB-128) and OpenPGP's use of it

CFB with full-block feedback: `Cᵢ = Pᵢ ⊕ E(k, Cᵢ₋₁)`, `C₀ = IV`, and a final partial block XORed with
a truncated key stream. This is what `openssl enc -aes-*-cfb` computes.

OpenPGP's SEIPDv1 packet (RFC 4880 §5.13, RFC 9580 §5.13.1) uses exactly this mode, with an all-zero IV
over `prefix ‖ prefix[14..16] ‖ data`, where `prefix` is one random block. Unlike the older SED packet,
it does no CFB resynchronisation. See `openpgpEncrypt`/`openpgpDecrypt`.
* **Quick check:** the repeated two bytes are *not* checked on decryption. Reporting a quick-check
  failure separately from other errors gives an attacker a decryption oracle (Mister–Zuccherato 2005).
  Integrity comes only from the MDC (Stage 11), checked before any plaintext is released.

Proved:
* `decryptList_encryptList`: decryption inverts encryption. This needs **no contract at all**: CFB
  only ever uses the block cipher's encryption direction, and it only needs that direction to be a
  function.
* `encryptList_isSome`: under the contracts, encryption never fails.
* `openpgpDecrypt_openpgpEncrypt`: the same for the OpenPGP framing.
-/

namespace LeanChat.Crypto.Cfb

open Aes Bytes

theorem length_toList_block (b : Block) : (toList b.val).length = 16 := by
  rw [← size_eq_length, b.property]

/-- The next feedback block: a full ciphertext block. -/
def feedback (c : List UInt8) (h : c.length = 16) : Block :=
  ⟨ofList c, by rw [size_eq_length, toList_ofList, h]⟩

theorem length_take_xor {p : List UInt8} (ks : Block) (h : ¬ p.length ≤ 16) :
    (xorList (p.take 16) (toList ks.val)).length = 16 := by
  simp only [length_xorList, List.length_take, length_toList_block]; omega

/-- CFB encryption, feedback block `fb` (the IV at the start). -/
def encryptList (k : Key) (fb : Block) (p : List UInt8) : Option (List UInt8) :=
  if p = [] then some [] else
  match encryptBlock k fb with
  | none => none
  | some ks =>
    let c := xorList (p.take 16) (toList ks.val)
    if h : p.length ≤ 16 then some c
    else
      match encryptList k (feedback c (length_take_xor ks h)) (p.drop 16) with
      | none => none
      | some rest => some (c ++ rest)
termination_by p.length
decreasing_by simp only [List.length_drop]; omega

/-- CFB decryption, feedback block `fb` (the IV at the start). Uses only the cipher's encryption. -/
def decryptList (k : Key) (fb : Block) (c : List UInt8) : Option (List UInt8) :=
  if c = [] then some [] else
  match encryptBlock k fb with
  | none => none
  | some ks =>
    let p := xorList (c.take 16) (toList ks.val)
    if h : c.length ≤ 16 then some p
    else
      have hc : (c.take 16).length = 16 := by simp only [List.length_take]; omega
      match decryptList k (feedback (c.take 16) hc) (c.drop 16) with
      | none => none
      | some rest => some (p ++ rest)
termination_by c.length
decreasing_by simp only [List.length_drop]; omega

/-- Encryption preserves length. -/
theorem length_encryptList (k : Key) (fb : Block) (p c : List UInt8)
    (he : encryptList k fb p = some c) : c.length = p.length := by
  induction hn : p.length using Nat.strongRecOn generalizing p fb c with
  | _ n ih =>
  subst hn
  rw [encryptList] at he
  by_cases hp : p = []
  · simp only [hp, ↓reduceIte, Option.some.injEq] at he; subst he; simp [hp]
  · simp only [hp, ↓reduceIte] at he
    split at he
    · simp at he
    · rename_i ks _
      split at he
      · rename_i hle
        simp only [Option.some.injEq] at he; subst he
        simp only [length_xorList, List.length_take, length_toList_block]; omega
      · rename_i hgt
        split at he
        · simp at he
        · rename_i rest hrest
          simp only [Option.some.injEq] at he; subst he
          have := ih _ (by simp only [List.length_drop]; omega) _ (p.drop 16) _ hrest rfl
          simp only [List.length_append, length_take_xor ks hgt, this, List.length_drop]; omega

/-- **Decryption inverts encryption**, for any block function: no contract needed. -/
theorem decryptList_encryptList (k : Key) (fb : Block) (p c : List UInt8)
    (he : encryptList k fb p = some c) : decryptList k fb c = some p := by
  induction hn : p.length using Nat.strongRecOn generalizing p fb c with
  | _ n ih =>
  subst hn
  have hlen := length_encryptList k fb p c he
  rw [encryptList] at he
  rw [decryptList]
  by_cases hp : p = []
  · subst hp; simp only [↓reduceIte, Option.some.injEq] at he; subst he; simp
  · have hc : c ≠ [] := by
      intro h; subst h; exact hp (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
    simp only [hp, hc, ↓reduceIte] at he ⊢
    split at he
    · simp at he
    · rename_i ks hks
      have hks16 := length_toList_block ks
      split at he
      · rename_i hle
        have hle' : c.length ≤ 16 := hlen ▸ hle
        simp only [Option.some.injEq] at he
        subst he
        simp only [hle', ↓reduceDIte, Option.some.injEq]
        rw [List.take_of_length_le hle', xorList_xorList _ _ (by simp only [List.length_take, hks16]; omega),
          List.take_of_length_le hle]
      · rename_i hgt
        split at he
        · simp at he
        · rename_i rest hrest
          simp only [Option.some.injEq] at he
          subst he
          have h0 := length_take_xor ks hgt
          have hgt' : ¬ (xorList (p.take 16) (toList ks.val) ++ rest).length ≤ 16 := by
            rw [hlen]; exact hgt
          simp only [hgt', ↓reduceDIte]
          have htake : (xorList (p.take 16) (toList ks.val) ++ rest).take 16 =
              xorList (p.take 16) (toList ks.val) := List.take_left' h0
          have hdrop : (xorList (p.take 16) (toList ks.val) ++ rest).drop 16 = rest :=
            List.drop_left' h0
          have hfb : ∀ h, feedback ((xorList (p.take 16) (toList ks.val) ++ rest).take 16) h =
              feedback (xorList (p.take 16) (toList ks.val)) h0 := fun _ => by
            apply Subtype.ext; simp only [feedback, htake]
          simp only [hfb, hdrop]
          rw [ih _ (by simp only [List.length_drop]; omega) _ (p.drop 16) _ hrest rfl]
          simp only [htake, Option.some.injEq]
          rw [xorList_xorList _ _ (by simp only [List.length_take, hks16]; omega), List.take_append_drop]

/-- Under the contracts, encryption never fails. -/
theorem encryptList_isSome (h : Trust.Contracts.Primitives) (k : Key) (fb : Block) (p : List UInt8) :
    (encryptList k fb p).isSome := by
  induction hn : p.length using Nat.strongRecOn generalizing p fb with
  | _ n ih =>
  subst hn
  rw [encryptList, encryptBlock_eq h]
  by_cases hp : p = []
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    split
    · rfl
    · rename_i hgt
      split
      · rename_i hnone
        exact absurd hnone (Option.isSome_iff_ne_none.mp
          (ih _ (by simp only [List.length_drop]; omega) _ _ rfl))
      · rfl

/-! ## OpenPGP SEIPDv1 framing -/

/-- The SEIPDv1 plaintext prefix: one random block followed by its last two bytes again (18 bytes). -/
def openpgpPrefix (r : Block) : List UInt8 := toList r.val ++ (toList r.val).drop 14

theorem length_openpgpPrefix (r : Block) : (openpgpPrefix r).length = 18 := by
  simp [openpgpPrefix, length_toList_block]

/-- The all-zero IV used by SEIPDv1. -/
def zeroIv : Block := BytesN.zero 16

/-- SEIPDv1 encryption of `data`, with the random prefix block `r`. -/
def openpgpEncrypt (k : Key) (r : Block) (data : List UInt8) : Option (List UInt8) :=
  encryptList k zeroIv (openpgpPrefix r ++ data)

/-- SEIPDv1 decryption: CFB-decrypt and strip the 18-byte prefix. The quick-check bytes are
    deliberately *not* examined (see the module docstring). -/
def openpgpDecrypt (k : Key) (c : List UInt8) : Option (List UInt8) := do
  let p ← decryptList k zeroIv c
  if p.length < 18 then none else some (p.drop 18)

theorem openpgpDecrypt_openpgpEncrypt (k : Key) (r : Block) (data c : List UInt8)
    (he : openpgpEncrypt k r data = some c) : openpgpDecrypt k c = some data := by
  have hd := decryptList_encryptList k zeroIv _ c he
  have hl := length_openpgpPrefix r
  have hge : ¬ (18 + data.length < 18) := by omega
  simp only [openpgpDecrypt, hd, Option.bind_eq_bind, Option.bind_some, List.length_append, hl, hge,
    ↓reduceIte, List.drop_left' hl]

/-! ## Byte-array interface -/

def encrypt (k : Key) (iv : Block) (p : ByteArray) : Option ByteArray :=
  (encryptList k iv (toList p)).map ofList

def decrypt (k : Key) (iv : Block) (c : ByteArray) : Option ByteArray :=
  (decryptList k iv (toList c)).map ofList

theorem decrypt_encrypt (k : Key) (iv : Block) (p c : ByteArray) (he : encrypt k iv p = some c) :
    decrypt k iv c = some p := by
  simp only [encrypt, Option.map_eq_some_iff] at he
  obtain ⟨cl, hcl, rfl⟩ := he
  simp [decrypt, decryptList_encryptList k iv _ cl hcl]

end LeanChat.Crypto.Cfb
