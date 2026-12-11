/-!
# Showing message text safely (Stage 22)

A message's text comes from a contact, who may be dishonest. Printed as is, it could:
* contain line breaks, followed by a line that looks like the client's own, for example
  `[14:02 UTC] carol: …` in a chat with bob, to make a line seem to come from another contact;
* contain terminal escape sequences (ESC, other C0 and C1 control characters) that move the cursor,
  erase lines or change colours;
* contain Unicode bidirectional controls that reorder what is shown;
* contain Unicode line or paragraph separators, which some terminals and viewers break lines at, or
  invisible format characters (zero-width spaces and joiners, the byte order mark, tag
  characters), which make a text look like another (Stage 57, red-team round 2, S5b).

`displayLines` splits the text at its line breaks (LF or CRLF) and shows every other such character as
an escape (`\x1b`, `\u202e`, `\U0e0041`): `unsafeChar` holds C0 but tab, DEL, C1, and the Unicode
categories Cf, Zl and Zp, as of Unicode 16.0 (`formatRanges`). The callers indent every line of a message, so a line of the text never
looks like the start of another message.

Proved: `displayLines_safe`, no character of a displayed line is one of these (so neither is a line
break).

**Every other line the client prints** (Stage 46, red-team F1) is made safe the same way: `clean`
escapes the unsafe characters of a whole line, and `quote` shows text from outside lean-chat (a
server's error, a user ID, a revocation's reason) in double quotes, with `"` and `\` escaped too, so
the end of the quoted text is unambiguous. `guard` keeps a line that is not a message from starting
like one: lines starting with a `reserved` prefix (`From `, a message heading; `[`, a chat line; a
space, the text of a message) get `! ` in front. `Client.Out` puts every printed line through these.

Proved: `clean_safe`, `quote_safe`, `guard_safe` (no unsafe character, so no line break), and
`guard_not_reserved` (a guarded line never starts with a reserved prefix).
-/

namespace LeanChat.Client

/-- The Unicode characters of general category Cf (format: invisible, among them the
    bidirectional marks, embeddings, overrides and isolates, zero-width spaces and joiners, the byte
    order mark, the tag characters), Zl (U+2028 LINE SEPARATOR) and Zp (U+2029 PARAGRAPH
    SEPARATOR), as of Unicode 16.0, as ranges of code points (Stage 57, D47; red-team round 2, S5b).
    Lean has no Unicode category data, so the table is explicit; the `safe-output` suite checks both
    ends of every range, and the code points next to them. -/
def formatRanges : List (Nat × Nat) :=
  [(0x00AD, 0x00AD), (0x0600, 0x0605), (0x061C, 0x061C), (0x06DD, 0x06DD), (0x070F, 0x070F),
   (0x0890, 0x0891), (0x08E2, 0x08E2), (0x180E, 0x180E), (0x200B, 0x200F), (0x2028, 0x202E),
   (0x2060, 0x2064), (0x2066, 0x206F), (0xFEFF, 0xFEFF), (0xFFF9, 0xFFFB), (0x110BD, 0x110BD),
   (0x110CD, 0x110CD), (0x13430, 0x1343F), (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A),
   (0xE0001, 0xE0001), (0xE0020, 0xE007F)]

/-- Characters that could change how a terminal shows other text, or hide in it: the C0 controls
    other than tab (line breaks included), DEL, the C1 controls, and every Unicode format character
    and line or paragraph separator (`formatRanges`: categories Cf, Zl and Zp). -/
def unsafeChar (c : Char) : Bool :=
  let n := c.toNat
  (n < 0x20 && n != 9) || (0x7f ≤ n && n < 0xa0) || formatRanges.any fun r => r.1 ≤ n && n ≤ r.2

def hexChars : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

/-- The hex digit of `n % 16`. -/
def hexDigitChar (n : Nat) : Char := hexChars.getD (n % 16) '0'

/-- The last `k` hex digits of `n`, most significant first. -/
def hexDigits (k n : Nat) : List Char := (List.range k).reverse.map fun i => hexDigitChar (n / 16 ^ i)

/-- A character as it is shown: itself, or an escape if it is unsafe: `\xHH` below U+0100,
    `\uHHHH` below U+10000, `\UHHHHHH` above (Stage 57: the tag characters are above U+FFFF). -/
def escapeChar (c : Char) : List Char :=
  let n := c.toNat
  if unsafeChar c then
    if n < 0x100 then ['\\', 'x'] ++ hexDigits 2 n
    else if n < 0x10000 then ['\\', 'u'] ++ hexDigits 4 n
    else ['\\', 'U'] ++ hexDigits 6 n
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

theorem hexDigits_safe (k n : Nat) : ∀ d ∈ hexDigits k n, unsafeChar d = false := by
  intro d hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  exact hexDigitChar_safe _

theorem escapeChar_safe (c d : Char) (h : d ∈ escapeChar c) : unsafeChar d = false := by
  unfold escapeChar at h
  by_cases hu : unsafeChar c
  · simp only [hu, ite_true] at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
      · exact hexDigits_safe _ _ d h
    · split at h <;> rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
      · exact hexDigits_safe _ _ d h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
      · exact hexDigits_safe _ _ d h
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

/-! ## Single lines (Stage 46) -/

/-- A line, safe to print: every unsafe character escaped, line breaks included. -/
def clean (s : String) : String := String.ofList (s.toList.flatMap escapeChar)

/-- A character of quoted text: `"` and `\` escaped, then as `escapeChar`. -/
def quoteChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else escapeChar c

/-- Text from outside lean-chat, shown on one line, in double quotes. -/
def quote (s : String) : String := String.ofList ('"' :: s.toList.flatMap quoteChar ++ ['"'])

/-- What only a message may start with: its heading (`From `, in `inbox` and `open`), a chat line
    (`[`), or its text (indented). -/
def reserved : List String := ["From ", "[", " "]

/-- Whether `s` starts with a reserved prefix. -/
def reservedStart (s : String) : Bool := reserved.any fun p => p.toList.isPrefixOf s.toList

/-- A line that is not a message, kept from starting like one. -/
def guard (s : String) : String := if reservedStart s then "! " ++ s else s

theorem clean_safe (s : String) : ∀ c ∈ (clean s).toList, unsafeChar c = false := by
  intro c hc
  simp only [clean, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨d, _, hd⟩ := hc
  exact escapeChar_safe d c hd

theorem quoteChar_safe (c d : Char) (h : d ∈ quoteChar c) : unsafeChar d = false := by
  unfold quoteChar at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
    · exact escapeChar_safe c d h

theorem quote_safe (s : String) : ∀ c ∈ (quote s).toList, unsafeChar c = false := by
  intro c hc
  simp only [quote, String.toList_ofList, List.cons_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.not_mem_nil, or_false] at hc
  by_cases hq : c = '"'
  · subst hq; decide
  · have : ∃ d, d ∈ s.toList ∧ c ∈ quoteChar d := by
      rcases hc with h | h | h
      · exact absurd h hq
      · exact h
      · exact absurd h hq
    obtain ⟨d, _, hd⟩ := this
    exact quoteChar_safe d c hd

/-- Cleaning a line that is already safe changes nothing. -/
theorem clean_of_safe {s : String} (h : ∀ c ∈ s.toList, unsafeChar c = false) : clean s = s := by
  have : s.toList.flatMap escapeChar = s.toList := by
    have : ∀ l : List Char, (∀ c ∈ l, unsafeChar c = false) → l.flatMap escapeChar = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c l ih =>
        have hc := hl c (by simp)
        simp only [List.flatMap_cons, escapeChar, hc, Bool.false_eq_true, ite_false, List.singleton_append]
        rw [ih (fun d hd => hl d (by simp [hd]))]
    exact this _ h
  simp only [clean, this, String.ofList_toList]

theorem clean_clean (s : String) : clean (clean s) = clean s := clean_of_safe (clean_safe s)

theorem guard_safe {s : String} (h : ∀ c ∈ s.toList, unsafeChar c = false) :
    ∀ c ∈ (guard s).toList, unsafeChar c = false := by
  unfold guard
  split
  · intro c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · have : "! ".toList = ['!', ' '] := by decide
      rw [this] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · exact h c hc
  · exact h

/-- **A guarded line never starts like a message.** -/
theorem guard_not_reserved (s : String) : reservedStart (guard s) = false := by
  unfold guard
  split
  · have h1 : "! ".toList = ['!', ' '] := by decide
    have h2 : "From ".toList = ['F', 'r', 'o', 'm', ' '] := by decide
    have h3 : "[".toList = ['['] := by decide
    have h4 : " ".toList = [' '] := by decide
    simp [reservedStart, reserved, String.toList_append, h1, h2, h3, h4, List.isPrefixOf]
  · rename_i h; simpa using h

end LeanChat.Client
