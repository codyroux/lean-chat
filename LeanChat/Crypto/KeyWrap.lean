import LeanChat.Crypto.Aes
import LeanChat.Util.BigEndian

/-!
# AES Key Wrap (RFC 3394) and PKCS#5 padding

OpenPGP's ECDH (RFC 6637 §8, RFC 9580 §11.5) protects the session key by AES Key Wrap under a key
derived from the X25519 shared secret. The session key is first padded to a multiple of 8 bytes with
PKCS#5 padding.

RFC 3394 §2.2.1, "index-based" form: with `A = 0xA6A6A6A6A6A6A6A6` and `R₁..Rₙ` the 64-bit plaintext
blocks (`n ≥ 2`),
```
for j = 0..5, for i = 1..n:
    B  = AES(K, A ‖ Rᵢ)
    A  = MSB64(B) ⊕ t      where t = n·j + i, as a 64-bit big-endian number
    Rᵢ = LSB64(B)
output A ‖ R₁ ‖ … ‖ Rₙ
```
Unwrapping runs the inverse steps in reverse order and accepts only if `A` comes back as the initial
value. That comparison is constant-time (`Bytes.ctEqList`), so its timing doesn't tell an attacker how
many bytes of a forged check value were right.

The structure is reflected in the proof: wrapping is a fold of `wrapStep` over a fixed schedule of
`(t, i)` pairs, and unwrapping is a fold of `unwrapStep` over the reversed schedule. `foldlM_reverse_inverse`
shows that a reversed fold of step inverses undoes a fold, and `unwrapStep_wrapStep` shows each step is
inverted (from the AES contract `AesInverse`).

Proved: `unwrapList_wrapList` (`unwrap ∘ wrap = id` under the contracts) and `pkcs5Unpad_pkcs5Pad`.
-/

namespace LeanChat.Crypto.KeyWrap

open Aes Bytes

/-- A 64-bit half block. -/
abbrev Half := { l : List UInt8 // l.length = 8 }

/-- The RFC 3394 initial value `A6A6A6A6A6A6A6A6`. -/
def initialValue : Half := ⟨[0xA6, 0xA6, 0xA6, 0xA6, 0xA6, 0xA6, 0xA6, 0xA6], rfl⟩

/-- `a ‖ b` as an AES block. -/
def join (a b : Half) : Block :=
  ⟨ofList (a.val ++ b.val), by rw [size_eq_length, toList_ofList, List.length_append, a.2, b.2]⟩

theorem length_toList_block (b : Block) : (toList b.val).length = 16 := by
  rw [← size_eq_length, b.property]

/-- An AES block as its two halves. -/
def split (b : Block) : Half × Half :=
  (⟨(toList b.val).take 8, by simp [length_toList_block]⟩,
   ⟨(toList b.val).drop 8, by simp [length_toList_block]⟩)

theorem split_join (a b : Half) : split (join a b) = (a, b) := by
  simp only [split, join, toList_ofList, Prod.mk.injEq]
  exact ⟨Subtype.ext (List.take_left' a.2), Subtype.ext (List.drop_left' a.2)⟩

theorem join_split (b : Block) : join (split b).1 (split b).2 = b := by
  apply Subtype.ext
  simp only [join, split, List.take_append_drop, ofList_toList]

/-- `a ⊕ t`, with `t` as a 64-bit big-endian number. -/
def xorT (a : Half) (t : Nat) : Half :=
  ⟨xorList a.val (BigEndian.encodeList 8 t), by
    simp [a.2, BigEndian.length_encodeList]⟩

theorem xorT_xorT (a : Half) (t : Nat) : xorT (xorT a t) t = a := by
  apply Subtype.ext
  simp only [xorT]
  exact xorList_xorList _ _ (by simp [a.2, BigEndian.length_encodeList])

/-- The state of the algorithm: the check register `A` and the blocks `R`. -/
abbrev State := Half × List Half

/-- One wrapping step for counter `t` on block index `i` (0-based). -/
def wrapStep (k : Key) (st : State) (s : Nat × Nat) : Option State :=
  let (t, i) := s
  match st.2[i]? with
  | none => none
  | some r =>
    match encryptBlock k (join st.1 r) with
    | none => none
    | some b => some (xorT (split b).1 t, st.2.set i (split b).2)

/-- One unwrapping step: the inverse of `wrapStep`. -/
def unwrapStep (k : Key) (st : State) (s : Nat × Nat) : Option State :=
  let (t, i) := s
  match st.2[i]? with
  | none => none
  | some r =>
    match decryptBlock k (join (xorT st.1 t) r) with
    | none => none
    | some b => some ((split b).1, st.2.set i (split b).2)

theorem length_wrapStep {k : Key} {st st' : State} {s : Nat × Nat} (h : wrapStep k st s = some st') :
    st'.2.length = st.2.length := by
  obtain ⟨t, i⟩ := s
  simp only [wrapStep] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp

/-- Each wrapping step is undone by the matching unwrapping step. -/
theorem unwrapStep_wrapStep (hp : Trust.Contracts.Primitives) {k : Key} {st st' : State}
    {s : Nat × Nat} (h : wrapStep k st s = some st') : unwrapStep k st' s = some st := by
  obtain ⟨t, i⟩ := s
  obtain ⟨a, rs⟩ := st
  simp only [wrapStep] at h
  split at h
  · simp at h
  · rename_i r hr
    split at h
    · simp at h
    · rename_i b hb
      simp only [Option.some.injEq] at h; subst h
      have hi : i < rs.length := by
        rcases List.getElem?_eq_some_iff.mp hr with ⟨hi, _⟩; exact hi
      have hri : rs[i] = r := by
        rcases List.getElem?_eq_some_iff.mp hr with ⟨_, hri⟩; exact hri
      have hdec : decryptBlock k b = some (join a r) := by
        have := decryptBlock_encryptBlock hp k (join a r)
        rwa [hb, Option.bind_some] at this
      simp only [unwrapStep, List.getElem?_set_self hi, xorT_xorT, join_split, hdec, split_join,
        List.set_set, Option.some.injEq, Prod.mk.injEq, true_and]
      rw [← hri, List.set_getElem_self]

/-- A fold of steps is undone by the reversed fold of their inverses. -/
theorem foldlM_reverse_inverse {σ α : Type} (f g : σ → α → Option σ)
    (hinv : ∀ s a s', f s a = some s' → g s' a = some s) :
    ∀ (l : List α) (s s' : σ), l.foldlM f s = some s' → l.reverse.foldlM g s' = some s := by
  intro l
  induction l with
  | nil => intro s s' h; simpa using h.symm
  | cons a rest ih =>
    intro s s' h
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    cases hs : f s a with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      simp only [List.reverse_cons, List.foldlM_append, ih s1 s' h, Option.bind_eq_bind,
        Option.bind_some, List.foldlM_cons, List.foldlM_nil, hinv s a s1 hs]
      rfl

/-- Folds of length-preserving steps preserve length. -/
theorem foldlM_wrapStep_length (k : Key) :
    ∀ (l : List (Nat × Nat)) (st st' : State), l.foldlM (wrapStep k) st = some st' →
      st'.2.length = st.2.length := by
  intro l
  induction l with
  | nil => intro st st' h; simp only [List.foldlM_nil] at h; cases h; rfl
  | cons a rest ih =>
    intro st st' h
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    cases hs : wrapStep k st a with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      rw [ih s1 st' h, length_wrapStep hs]

/-- The step schedule for `n` blocks: `(t, i)` for `j = 0..5`, `i = 0..n-1`, with `t = n·j + i + 1`. -/
def schedule (n : Nat) : List (Nat × Nat) :=
  (List.range 6).flatMap fun j => (List.range n).map fun i => (n * j + i + 1, i)

/-! ## Byte lists ↔ half blocks -/

/-- Split into 8-byte halves; `none` unless the length is a multiple of 8. -/
def toHalves (l : List UInt8) : Option (List Half) :=
  if l = [] then some []
  else if h : 8 ≤ l.length then
    (toHalves (l.drop 8)).map fun rest => ⟨l.take 8, by simp; omega⟩ :: rest
  else none
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

def fromHalves (hs : List Half) : List UInt8 := hs.flatMap (·.val)

theorem toHalves_fromHalves (hs : List Half) : toHalves (fromHalves hs) = some hs := by
  induction hs with
  | nil => simp [fromHalves, toHalves]
  | cons h rest ih =>
    have hl : (fromHalves (h :: rest)).length ≥ 8 := by simp [fromHalves, h.2]
    have hne : fromHalves (h :: rest) ≠ [] := by intro e; rw [e] at hl; simp at hl
    rw [toHalves]
    simp only [hne, hl, ↓reduceIte, ↓reduceDIte]
    have htake : (fromHalves (h :: rest)).take 8 = h.val := by
      simp only [fromHalves, List.flatMap_cons]; exact List.take_left' h.2
    have hdrop : (fromHalves (h :: rest)).drop 8 = fromHalves rest := by
      simp only [fromHalves, List.flatMap_cons]; exact List.drop_left' h.2
    simp only [hdrop, ih, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
    exact Subtype.ext htake

theorem fromHalves_of_toHalves (l : List UInt8) (hs : List Half) (h : toHalves l = some hs) :
    fromHalves hs = l := by
  induction hn : l.length using Nat.strongRecOn generalizing l hs with
  | _ n ih =>
  subst hn
  rw [toHalves] at h
  by_cases he : l = []
  · simp only [he, ↓reduceIte, Option.some.injEq] at h; subst h; simp [fromHalves, he]
  · simp only [he, ↓reduceIte] at h
    split at h
    · rename_i h8
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      have := ih _ (by simp only [List.length_drop]; omega) _ _ hrest rfl
      simp only [fromHalves, List.flatMap_cons] at this ⊢
      rw [this, List.take_append_drop]
    · simp at h

/-! ## Wrap and unwrap -/

/-- Wrap key data (a multiple of 8 bytes, at least 16). -/
def wrapList (k : Key) (p : List UInt8) : Option (List UInt8) := do
  let rs ← toHalves p
  if rs.length < 2 then none
  let (a, rs') ← (schedule rs.length).foldlM (wrapStep k) (initialValue, rs)
  some (fromHalves (a :: rs'))

/-- Unwrap; `none` if the input is malformed or fails the integrity check. -/
def unwrapList (k : Key) (c : List UInt8) : Option (List UInt8) := do
  let hs ← toHalves c
  match hs with
  | [] => none
  | a :: rs =>
    if rs.length < 2 then none
    let (a', rs') ← (schedule rs.length).reverse.foldlM (unwrapStep k) (a, rs)
    if ctEqList a'.val initialValue.val then some (fromHalves rs') else none

/-- **Unwrapping inverts wrapping**, under the contracts. -/
theorem unwrapList_wrapList (hp : Trust.Contracts.Primitives) (k : Key) (p c : List UInt8)
    (h : wrapList k p = some c) : unwrapList k c = some p := by
  simp only [wrapList, Option.bind_eq_bind] at h
  cases hrs : toHalves p with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, Option.bind_some] at h
    by_cases hlen : rs.length < 2
    · simp [hlen] at h
    · simp only [hlen, ↓reduceIte] at h
      cases hf : (schedule rs.length).foldlM (wrapStep k) (initialValue, rs) with
      | none => simp [hf] at h
      | some st =>
        obtain ⟨a, rs'⟩ := st
        simp only [hf, Option.bind_some, Option.some.injEq] at h
        subst h
        have hl : rs'.length = rs.length := foldlM_wrapStep_length k _ _ _ hf
        have hinv := foldlM_reverse_inverse (wrapStep k) (unwrapStep k)
          (fun _ _ _ e => unwrapStep_wrapStep hp e) _ _ _ hf
        simp only [unwrapList, toHalves_fromHalves, Option.bind_eq_bind, Option.bind_some, hl, hlen,
          ↓reduceIte, hinv, ctEqList_self, fromHalves_of_toHalves p rs hrs]

/-! ## PKCS#5 padding (RFC 8018 §6.1.1, as used by RFC 6637 §8) -/

/-- Pad to a multiple of 8 with `n` copies of the byte `n` (`1 ≤ n ≤ 8`). -/
def pkcs5Pad (l : List UInt8) : List UInt8 :=
  let n := 8 - l.length % 8
  l ++ List.replicate n (UInt8.ofNat n)

/-- Remove PKCS#5 padding; `none` if it is malformed. -/
def pkcs5Unpad (l : List UInt8) : Option (List UInt8) :=
  match l.getLast? with
  | none => none
  | some b =>
    let n := b.toNat
    if 1 ≤ n ∧ n ≤ 8 ∧ n ≤ l.length ∧ (l.drop (l.length - n)).all (· == b) then
      some (l.take (l.length - n))
    else none

theorem length_pkcs5Pad (l : List UInt8) : (pkcs5Pad l).length % 8 = 0 := by
  simp only [pkcs5Pad, List.length_append, List.length_replicate]; omega

theorem pkcs5Unpad_pkcs5Pad (l : List UInt8) : pkcs5Unpad (pkcs5Pad l) = some l := by
  have h1 : 1 ≤ 8 - l.length % 8 := by omega
  have h8 : 8 - l.length % 8 ≤ 8 := by omega
  have hb : (UInt8.ofNat (8 - l.length % 8)).toNat = 8 - l.length % 8 :=
    UInt8.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h8 (by decide))
  have hlast : (pkcs5Pad l).getLast? = some (UInt8.ofNat (8 - l.length % 8)) := by
    have hn0 : ¬ (8 - l.length % 8 = 0) := by omega
    simp only [pkcs5Pad, List.getLast?_append, List.getLast?_replicate, hn0, ↓reduceIte]
    rfl
  have hlen : (pkcs5Pad l).length = l.length + (8 - l.length % 8) := by
    simp [pkcs5Pad]
  have hall : ((pkcs5Pad l).drop l.length).all (· == UInt8.ofNat (8 - l.length % 8)) = true := by
    simp [pkcs5Pad]
  have hle : 8 - l.length % 8 ≤ l.length + (8 - l.length % 8) := by omega
  simp only [pkcs5Unpad, hlast, hb, hlen, Nat.add_sub_cancel, h1, h8, hle, hall, and_self,
    ↓reduceIte, Option.some.injEq]
  simp [pkcs5Pad]

/-! ## Byte-array interface -/

def wrap (k : Key) (p : ByteArray) : Option ByteArray := (wrapList k (toList p)).map ofList

def unwrap (k : Key) (c : ByteArray) : Option ByteArray := (unwrapList k (toList c)).map ofList

theorem unwrap_wrap (hp : Trust.Contracts.Primitives) (k : Key) (p c : ByteArray)
    (h : wrap k p = some c) : unwrap k c = some p := by
  simp only [wrap, Option.map_eq_some_iff] at h
  obtain ⟨cl, hcl, rfl⟩ := h
  simp [unwrap, unwrapList_wrapList hp k _ cl hcl]

end LeanChat.Crypto.KeyWrap
