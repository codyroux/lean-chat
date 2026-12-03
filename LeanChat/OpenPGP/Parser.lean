/-!
# A minimal binary parser

Parsers consume a `List UInt8` and track the position, so error messages can say where parsing failed.
Byte lists rather than `ByteArray` keep the codec proofs straightforward (`docs/PLAN.md` conventions);
OpenPGP chat messages and keys are small.

The `@[simp]` lemmas at the end describe each primitive on concrete input. They are what the
roundtrip proofs of the packet, MPI and OID codecs use.
-/

namespace LeanChat.OpenPGP

/-- Why parsing failed, and at which byte offset. -/
structure ParseError where
  pos : Nat
  msg : String
  deriving Repr, BEq

instance : ToString ParseError := ⟨fun e => s!"at byte {e.pos}: {e.msg}"⟩

/-- Remaining input and the current position. -/
structure Cursor where
  rest : List UInt8
  pos : Nat := 0

/-- A parser: consumes a prefix of the input, or fails with a positioned error. -/
def Parser (α : Type) : Type := Cursor → Except ParseError (α × Cursor)

namespace Parser

variable {α β : Type}

@[inline] protected def pure (a : α) : Parser α := fun c => .ok (a, c)

@[inline] protected def bind (p : Parser α) (f : α → Parser β) : Parser β := fun c =>
  match p c with
  | .ok (a, c') => f a c'
  | .error e => .error e

instance : Monad Parser where
  pure := Parser.pure
  bind := Parser.bind

/-- Fail at the current position. -/
def fail (msg : String) : Parser α := fun c => .error ⟨c.pos, msg⟩

/-- The current byte offset. -/
def position : Parser Nat := fun c => .ok (c.pos, c)

/-- Whether all input has been consumed. -/
def atEnd : Parser Bool := fun c => .ok (c.rest.isEmpty, c)

/-- Number of bytes left. -/
def remainingLength : Parser Nat := fun c => .ok (c.rest.length, c)

/-- One byte. -/
def byte : Parser UInt8 := fun c =>
  match c.rest with
  | [] => .error ⟨c.pos, "unexpected end of input"⟩
  | b :: r => .ok (b, ⟨r, c.pos + 1⟩)

/-- Exactly `n` bytes. -/
def bytes (n : Nat) : Parser (List UInt8) := fun c =>
  if n ≤ c.rest.length then .ok (c.rest.take n, ⟨c.rest.drop n, c.pos + n⟩)
  else .error ⟨c.pos, s!"unexpected end of input: needed {n} bytes, {c.rest.length} left"⟩

/-- All remaining bytes. -/
def rest : Parser (List UInt8) := fun c => .ok (c.rest, ⟨[], c.pos + c.rest.length⟩)

/-- Run a parser on the whole input; fails if input is left over. -/
def run (p : Parser α) (input : List UInt8) : Except ParseError α :=
  match p ⟨input, 0⟩ with
  | .ok (a, c) =>
    if c.rest.isEmpty then .ok a
    else .error ⟨c.pos, s!"{c.rest.length} unexpected trailing bytes"⟩
  | .error e => .error e

/-! ## Lemmas for proofs -/

@[simp] theorem pure_apply (a : α) (c : Cursor) : (pure a : Parser α) c = .ok (a, c) := rfl

@[simp] theorem bind_apply (p : Parser α) (f : α → Parser β) (c : Cursor) :
    (p >>= f) c = match p c with
      | .ok (a, c') => f a c'
      | .error e => .error e := rfl

@[simp] theorem byte_cons (b : UInt8) (r : List UInt8) (pos : Nat) :
    byte ⟨b :: r, pos⟩ = .ok (b, ⟨r, pos + 1⟩) := rfl

theorem bytes_append (l r : List UInt8) (pos : Nat) :
    bytes l.length ⟨l ++ r, pos⟩ = .ok (l, ⟨r, pos + l.length⟩) := by
  simp [bytes]

theorem bytes_append' (n : Nat) (l r : List UInt8) (pos : Nat) (h : l.length = n) :
    bytes n ⟨l ++ r, pos⟩ = .ok (l, ⟨r, pos + n⟩) := by
  subst h; exact bytes_append l r pos

@[simp] theorem position_apply (c : Cursor) : position c = .ok (c.pos, c) := rfl

@[simp] theorem atEnd_apply (c : Cursor) : atEnd c = .ok (c.rest.isEmpty, c) := rfl

@[simp] theorem remainingLength_apply (c : Cursor) : remainingLength c = .ok (c.rest.length, c) := rfl

end Parser

end LeanChat.OpenPGP
