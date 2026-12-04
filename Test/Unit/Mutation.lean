import LeanChat.OpenPGP.Message
import LeanChat.OpenPGP.Armor
import LeanChat.Protocol.Envelope
import Test.Framework
import Test.Util
import Test.Unit.KeyGen
import Test.Unit.SignedMessage
import Test.Unit.Encrypted
import Test.Unit.Message
import Test.Unit.Replay

/-!
Mutation and fuzz tests (Stage 13).

**Mutation.** For each sample message (our sealed message, gpg's sealed message, our encrypted
message, our signed message), every single-bit change, every truncation and every replacement of a byte
by `00` or `FF` is run through the full receiving path. Each must be refused, or else yield exactly
the original outcome (same data, same signer, same signed parts). No mutation may produce a different
accepted message.

**Fuzz.** Every parser gets random input: pure noise, valid encodings with a few random bytes changed,
and valid prefixes with random tails. None may throw; whatever a parser with a canonical-encoding
theorem accepts must re-encode to exactly its input (checking at run time what the proofs state).

The codec roundtrips themselves are theorems (`docs/TESTING.md`), so random roundtrip testing (the
plan's Plausible suite) would only re-check proved facts; these suites test what the proofs do not
cover: behaviour on hostile input.
-/

namespace LeanChat.Test.Unit.Mutation
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Crypto LeanChat.Protocol
open LeanChat.Test.Unit.KeyGen (bob created contains)
open LeanChat.Test.Unit.SignedMessage (hello fixtureBytes)
open LeanChat.Test.Unit.Encrypted (fixedRandomness)
open LeanChat.Test.Unit.Message (dana sealFrom)

/-! ## Mutations -/

/-- What an accepted message amounts to. -/
structure Outcome where
  data : List UInt8
  signer : List UInt8 := []
  hashed : List RawSubpacket := []
  r : List UInt8 := []
  s : List UInt8 := []
  deriving BEq

def signedOutcome (sm : SignedMessage) : Outcome :=
  { data := sm.literal.data, signer := sm.onePass.keyId, hashed := sm.sig.hashed, r := sm.sig.r, s := sm.sig.s }

/-- All single-bit changes, truncations, and replacements by 00 and FF. -/
def mutations (l : List UInt8) : List (List UInt8) :=
  let n := l.length
  let flips := (List.range n).flatMap fun i =>
    (List.range 8).map fun bit => l.set i (l.getD i 0 ^^^ UInt8.ofNat (1 <<< bit))
  let truncations := (List.range n).map l.take
  let replacements := (List.range n).flatMap fun i =>
    ([0x00, 0xFF] : List UInt8).filterMap fun v => if l.getD i 0 == v then none else some (l.set i v)
  flips ++ truncations ++ replacements

structure Tally where
  total : Nat := 0
  refused : Nat := 0
  same : Nat := 0
  different : Nat := 0

def tally (accept : List UInt8 → Option Outcome) (original : List UInt8) : Tally := Id.run do
  let expected := accept original
  let mut t : Tally := {}
  for m in mutations original do
    t := { t with total := t.total + 1 }
    match accept m with
    | none => t := { t with refused := t.refused + 1 }
    | some o => if some o == expected then t := { t with same := t.same + 1 }
                else t := { t with different := t.different + 1 }
  return t

def openWith (keys : List SecretKey) (sender : PublicKey) (chat : Bool) (bytes : List UInt8) : Option Outcome :=
  match parseMessage bytes with
  | .error _ => none
  | .ok m => match openMessage keys m with
    | .error _ => none
    | .ok sm =>
      let r := if chat then verifyChatMessage sender sm else verifyMessage sender sm
      if r matches .ok () then some (signedOutcome sm) else none

def mutationSuite : Suite := .mk "mutation" do
  let b ← bob
  let d ← dana
  let ourSealed := (← sealFrom d b (← fixedRandomness) created (← hello)).serialize
  let gpgSealed := bytesList (← fixtureBytes "lean-chat/hello-sealed-by-gpg.gpg")
  let ourEncrypted := serializeAll (← LeanChat.Test.Unit.Encrypted.ours)
  let ourSigned := (← LeanChat.Test.Unit.SignedMessage.ours).serialize
  let samples : List (String × List UInt8 × (List UInt8 → Option Outcome)) := [
    ("our sealed message (Dana to Bob)", ourSealed, openWith b.decryptionKeys d.pub.primary true),
    ("gpg's sealed message (Bob to Dana)", gpgSealed, openWith d.decryptionKeys b.pub.primary false),
    ("our encrypted message", ourEncrypted, fun bytes =>
      match parsePackets bytes with
      | .error _ => none
      | .ok infos => match (decryptPackets b.decryptionKeys (infos.map (·.packet))).bind parseContent with
        | .ok (.literal l) => some { data := l.data }
        | _ => none),
    ("our signed message", ourSigned, fun bytes =>
      match readSignedMessage bytes with
      | .ok sm => if verifyChatMessage b.pub.primary sm matches .ok () then some (signedOutcome sm) else none
      | .error _ => none)]
  let mut total := 0
  for (name, bytes, accept) in samples do
    check s!"{name}: the original is accepted" (accept bytes).isSome
    let t := tally accept bytes
    total := total + t.total
    IO.println s!"    {name}: {bytes.length} bytes, {t.total} mutations: {t.refused} refused, {
      t.same} accepted unchanged, {t.different} accepted changed"
    checkEq s!"{name}: no mutation yields a different accepted message ({t.total} mutations, {
      t.refused} refused, {t.same} accepted unchanged)" t.different 0
    checkEq s!"{name}: every mutation accounted for" (t.refused + t.same + t.different) t.total
    -- Truncations alone: all refused.
    let truncatedAccepted := ((List.range bytes.length).filter fun i => (accept (bytes.take i)).isSome).length
    checkEq s!"{name}: every truncation refused" truncatedAccepted 0
  check s!"a few thousand mutations ({total})" (total ≥ 5000)

/-! ## Fuzzing -/

/-- A small deterministic pseudo-random generator (64-bit LCG, high bits). -/
structure Rng where
  state : UInt64

def Rng.next (g : Rng) : Nat × Rng :=
  let s := g.state * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)

def Rng.bytes (g : Rng) (n : Nat) : List UInt8 × Rng := Id.run do
  let mut g := g
  let mut out : Array UInt8 := #[]
  for _ in List.range n do
    let (v, g') := g.next
    out := out.push (UInt8.ofNat v)
    g := g'
  return (out.toList, g)

/-- `count` fuzz inputs derived from `seed` and the valid encoding `valid`: a third pure noise, a third
    `valid` with 1–4 random bytes changed, a third a prefix of `valid` with a random tail. -/
def fuzzInputs (valid : List UInt8) (seed : UInt64) (count : Nat) : List (List UInt8) := Id.run do
  let mut g : Rng := ⟨seed⟩
  let mut out : Array (List UInt8) := #[]
  for i in List.range count do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    match i % 3 with
    | 0 =>
      let (bs, g') := g.bytes (a % 300)
      g := g'; out := out.push bs
    | 1 =>
      let mut l := valid
      for _ in List.range (1 + b % 4) do
        let (pos, g') := g.next
        let (v, g'') := g'.next
        g := g''
        if l.length > 0 then l := l.set (pos % l.length) (UInt8.ofNat v)
      out := out.push l
    | _ =>
      let (tail, g') := g.bytes (b % 40)
      g := g'; out := out.push (valid.take (a % (valid.length + 1)) ++ tail)
  return out.toList

/-- Fuzz a parser; `canonical r input` says whether an accepted result re-encodes to its input. Returns
    (accepted, non-canonical acceptances). -/
def fuzz {α ε : Type} (inputs : List (List UInt8)) (parse : List UInt8 → Except ε α)
    (canonical : α → List UInt8 → Bool) : Nat × Nat := Id.run do
  let mut accepted := 0
  let mut bad := 0
  for input in inputs do
    match parse input with
    | .ok r =>
      accepted := accepted + 1
      if !canonical r input then bad := bad + 1
    | .error _ => pure ()
  return (accepted, bad)

def fuzzSuite : Suite := .mk "fuzz" do
  let b ← bob
  let d ← dana
  let sealed ← sealFrom d b (← fixedRandomness) created (← hello)
  let signed ← LeanChat.Test.Unit.SignedMessage.ours
  let env ← LeanChat.Test.Unit.Replay.fixtureEnvelope
  let some (cert : Packet) := b.pub.userIds.head?.bind (·.2.head?) | check "certification" false
  let some (pk : Pkesk) := sealed.pkesks.head? | check "pkesk" false
  let n := 600
  let run {α ε : Type} (name : String) (valid : List UInt8) (seed : UInt64) (parse : List UInt8 → Except ε α)
      (canonical : α → List UInt8 → Bool) : TestM Unit := do
    let (acc, bad) := fuzz (fuzzInputs valid seed n) parse canonical
    checkEq s!"{name}: {n} inputs, {acc} accepted, every accepted one canonical" bad 0
  -- Packet framing accepts other header forms than ours, so this only checks that it never throws.
  run "packets" sealed.serialize 1 parsePackets (fun _ _ => true)
  run "public key" b.pub.primary.serialize 2 parsePublicKey (fun k i => k.serialize == i)
  run "signature" cert.body 3 parseSignature (fun s i => s.serialize == i)
  run "secret key" b.primary.serialize 4 parseSecretKey (fun k i => k.serialize == i)
  run "literal data" signed.literal.serialize 5 parseLiteral (fun l i => l.serialize == i)
  run "one-pass signature" signed.onePass.serialize 6 parseOnePass (fun o i => o.serialize == i)
  run "session key packet" pk.serialize 7 parsePkesk (fun p i => p.serialize == i)
  run "envelope" env.encode 8 Envelope.decode (fun e i => e.encode == i)
  run "subpacket area" (encodeSubpackets signed.sig.hashed) 9 parseSubpackets
    (fun l i => encodeSubpackets l == i)
  run "signed message" signed.serialize 10 readSignedMessage (fun _ _ => true)
  run "message" sealed.serialize 11 parseMessage (fun _ _ => true)
  run "session key block" (sessionKeyBlock 9 (List.replicate 32 5)) 12 decodeSessionKey
    (fun (a, k) i => sessionKeyBlock a k == i)
  -- Opening fuzzed messages: whatever opens is the original signed message.
  let original := openMessage b.decryptionKeys sealed
  let (acc, bad) := fuzz (fuzzInputs sealed.serialize 13 n)
    (fun bytes => (parseMessage bytes).bind (openMessage b.decryptionKeys))
    (fun sm _ => match original with
      | .ok o => o == sm
      | .error _ => false)
  checkEq s!"opening fuzzed messages: {acc} of {n} opened, all to the original" bad 0
  -- Armor: random text, and armored messages with random characters changed.
  let armored := (Armor.encode { kind := .message, data := Bytes.ofList sealed.serialize }).toList
  let mut g : Rng := ⟨14⟩
  let mut armorAccepted := 0
  let mut armorChanged := 0
  for _ in List.range n do
    let (pos, g1) := g.next
    let (v, g2) := g1.next
    g := g2
    let text := String.ofList (armored.set (pos % armored.length) (Char.ofNat (32 + v % 95)))
    match Armor.decode text with
    | .ok blk =>
      armorAccepted := armorAccepted + 1
      if Bytes.toList blk.data != sealed.serialize then armorChanged := armorChanged + 1
    | .error _ => pure ()
  checkEq s!"armor: one changed character; {armorAccepted} of {n} accepted, none with changed data"
    armorChanged 0

end LeanChat.Test.Unit.Mutation
