/-!
# Showing message text safely (Stage 22)

A message's text comes from a contact, who may be dishonest. Printed as is, it could:
* contain line breaks, followed by a line that looks like the client's own, for example
  `[14:02 UTC] carol: …` in a chat with bob, to make a line seem to come from another contact;
* contain terminal escape sequences (ESC, other C0 and C1 control characters) that move the cursor,
  erase lines or change colours;
* contain Unicode bidirectional controls that reorder what is shown.

`displayLines` splits the text at its line breaks (LF or CRLF) and shows every other such character as
an escape (`\x1b`, `‮`). The callers indent every line of a message, so a line of the text never
looks like the start of another message.

Proved: `displayLines_safe`, no character of a displayed line is one of these (so neither is a line
break).
-/

namespace LeanChat.Client

/-- Characters that could change how a terminal shows other text: the C0 controls other than tab
    (line breaks included), DEL, the C1 controls, and the Unicode bidirectional marks, embeddings,
    overrides and isolates. -/
def unsafeChar (c : Char) : Bool :=
  let n := c.toNat
  (n < 0x20 && n != 9) || (0x7f ≤ n && n < 0xa0) || n == 0x061c || n == 0x200e || n == 0x200f ||
  (0x202a ≤ n && n ≤ 0x202e) || (0x2066 ≤ n && n ≤ 0x2069)

def hexChars : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

/-- The hex digit of `n % 16`. -/
def hexDigitChar (n : Nat) : Char := hexChars.getD (n % 16) '0'

/-- A character as it is shown: itself, or an escape if it is unsafe. -/
def escapeChar (c : Char) : List Char :=
  let n := c.toNat
  if unsafeChar c then
    if n < 0x100 then ['\\', 'x', hexDigitChar (n / 16), hexDigitChar n]
    else ['\\', 'u', hexDigitChar (n / 4096), hexDigitChar (n / 256), hexDigitChar (n / 16), hexDigitChar n]
  else [c]

/-- A line without the CR of a CRLF line ending. -/
def dropCR (l : List Char) : List Char :=
  match l.reverse with
  | '\r' :: rest => rest.reverse
  | _ => l

/-- The lines of a text, safe to print. -/
def displayLines (text : String) : List String :=
  (text.splitOn "\n").map fun l => String.ofList ((dropCR l.toList).flatMap escapeChar)

theorem hexDigitChar_safe (n : Nat) : unsafeChar (hexDigitChar n) = false := by
  have hall : ∀ c ∈ hexChars, unsafeChar c = false := by decide
  unfold hexDigitChar
  rw [List.getD_eq_getElem?_getD]
  cases h : hexChars[n % 16]? with
  | none => decide
  | some c => exact hall c (List.mem_of_getElem? h)

theorem escapeChar_safe (c d : Char) (h : d ∈ escapeChar c) : unsafeChar d = false := by
  unfold escapeChar at h
  by_cases hu : unsafeChar c
  · simp only [hu, ite_true] at h
    split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact hexDigitChar_safe _
  · simp only [hu] at h
    simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    simpa using hu

/-- No character of a displayed line is unsafe: no control character, no line break, no
    bidirectional control. -/
theorem displayLines_safe (text : String) :
    ∀ l ∈ displayLines text, ∀ c ∈ l.toList, unsafeChar c = false := by
  intro l hl c hc
  simp only [displayLines, List.mem_map] at hl
  obtain ⟨_, _, rfl⟩ := hl
  simp only [String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨d, _, hd⟩ := hc
  exact escapeChar_safe d c hd

end LeanChat.Client
