import LeanChat.Client.State
import LeanChat.Client.Display
import LeanChat.Util.Time
import LeanChat.OpenPGP.KeyFile

/-!
# Everything the client prints (Stage 46, red-team F1)

The client prints only through this module: a reference rule of `trust-report`
(`Audit.References`) keeps every other constant of `LeanChat.Client` from mentioning `IO.println`,
`IO.eprintln`, `IO.print`, `IO.eprint`, `IO.getStdout` and `IO.getStderr`. What is printed is a
list of **events** (`Event`), each shown as lines (`Event.lines`):

* `shown`: a message that passed every check, as `inbox` and `open` show it (`From NAME (FPR),
  DATE:`, then its text indented) or as `chat` shows it (`[HH:MM UTC] NAME: text`);
* `note`: any other line (what happened, warnings, errors, and the server's or a key's text inside
  them, quoted with `quote`): cleaned (`clean`) and guarded (`guard`);
* `fingerprint`: a lean-chat fingerprint on a line of its own, indented, for the user to compare;
* `usage`: a command's usage text (a constant of the program);
* `document`: lean-chat's own output for files or pipes (armored keys, messages, notices), each
  line cleaned and guarded (armor is never changed by either).

Proved, for any list of events, so for anything the client prints in any order:
* `Event.lines_safe`: no printed line holds an unsafe character (`unsafeChar`): no control
  character, no line break (the Unicode line and paragraph separators included), no bidirectional
  control or other invisible format character (Stage 57). A string from outside lean-chat can
  neither end a line, control the terminal, nor hide characters in it.
* `Event.provenance`: a printed line that starts like a message (`From `, `[`, or a space) is a line
  of a `shown` message, of a fingerprint, or of a usage text. No other line can: a server's error,
  a user ID, a revocation's reason, a rejection, a note, is shown after `! ` if it would.

So what the user reads as a message, the client delivered as one (checks 1–7). The proofs are about
lines: a line longer than the terminal is wrapped by the terminal, and a wrapped part could start
anywhere, whether the line holds a long quoted string or a long line of a contact's message (red-team
round 2, S5a); the client does not wrap lines itself (D48), and `docs/SECURITY_PROOF.md` says so.
-/

namespace LeanChat.Client.Out

open LeanChat.OpenPGP

/-! ## Messages -/

/-- A message as `inbox` and `open` show it: a heading, then its text, indented (`displayLines`). -/
def deliveredLines (d : Delivered) : List String :=
  s!"From {d.sender} ({showFingerprint d.env.fromFpr}), {Time.utcDateTime d.env.timestamp}:" ::
    (displayLines d.env.text).map ("  " ++ ·)

/-- A message as `chat` shows it: `head text` if the text is one line, else `head` and the text's
    lines, indented. -/
def messageLines (head text : String) : List String :=
  match displayLines text with
  | [l] => [s!"{head} {l}"]
  | ls => head :: ls.map ("    " ++ ·)

/-- A delivered message, in a chat with `peer`, at time `now`. -/
def chatLines (peer : String) (now : Nat) (d : Delivered) : List String :=
  let who := if d.sender == peer then d.sender else s!"{d.sender} (not in this chat)"
  messageLines s!"[{Time.chatStamp now d.env.timestamp}] {who}:" d.env.text

/-- A message shown to the user. -/
inductive Shown where
  /-- Delivered, as `inbox` and `open` show it. -/
  | delivered (d : Delivered)
  /-- Delivered, in a chat with `peer`, at time `now`. -/
  | chatReceived (peer : String) (now : Nat) (d : Delivered)
  /-- In a chat: what the user sent, at time `now`. -/
  | chatSent (now : Nat) (text : String)

def Shown.lines : Shown → List String
  | .delivered d => deliveredLines d
  | .chatReceived peer now d => chatLines peer now d
  | .chatSent now text => messageLines s!"[{Time.chatStamp now now}] you:" text

/-! ## Events -/

/-- Something the client prints. `err`: on standard error. -/
inductive Event where
  | shown (s : Shown)
  | note (err : Bool) (line : String)
  | fingerprint (err : Bool) (fpr : List UInt8)
  | usage (text : String)
  | document (text : String)

/-- The lines of a text, without the empty one after a final line break. -/
def textLines (text : String) : List String :=
  match (text.splitOn "\n").reverse with
  | "" :: rest => rest.reverse
  | _ => text.splitOn "\n"

/-- The lines an event prints, each with whether it goes to standard error. -/
def Event.lines : Event → List (Bool × String)
  | .shown s => s.lines.map fun l => (false, clean l)
  | .note err l => [(err, guard (clean l))]
  | .fingerprint err f => [(err, clean ("      " ++ showFingerprint f))]
  | .usage t => (displayLines t).map fun l => (true, l)
  | .document t => (textLines t).map fun l => (false, guard (clean l))

/-- The events whose lines may start like a message. -/
def Event.mayStartLikeMessage : Event → Bool
  | .shown _ | .fingerprint .. | .usage _ => true
  | .note .. | .document _ => false

/-- **No printed line holds an unsafe character**: no control character, no line break, no
    bidirectional control. -/
theorem Event.lines_safe (e : Event) : ∀ x ∈ e.lines, ∀ c ∈ x.2.toList, unsafeChar c = false := by
  intro x hx
  cases e with
  | shown s =>
    simp only [Event.lines, List.mem_map] at hx
    obtain ⟨l, _, rfl⟩ := hx
    exact clean_safe l
  | note err l =>
    simp only [Event.lines, List.mem_singleton] at hx
    subst hx
    exact guard_safe (clean_safe l)
  | fingerprint err f =>
    simp only [Event.lines, List.mem_singleton] at hx
    subst hx
    exact clean_safe _
  | usage t =>
    simp only [Event.lines, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact displayLines_safe t l hl
  | document t =>
    simp only [Event.lines, List.mem_map] at hx
    obtain ⟨l, _, rfl⟩ := hx
    exact guard_safe (clean_safe l)

/-- A note's or a document's lines never start like a message. -/
theorem Event.not_reserved {e : Event} (he : e.mayStartLikeMessage = false) :
    ∀ x ∈ e.lines, reservedStart x.2 = false := by
  intro x hx
  cases e with
  | shown | fingerprint | usage => simp [Event.mayStartLikeMessage] at he
  | note err l =>
    simp only [Event.lines, List.mem_singleton] at hx
    subst hx
    exact guard_not_reserved _
  | document t =>
    simp only [Event.lines, List.mem_map] at hx
    obtain ⟨l, _, rfl⟩ := hx
    exact guard_not_reserved _

/-- **Only messages look like messages.** Of everything printed for the events `evs`, a line that
    starts like a message (`From `, `[`, or a space) is a line of a message shown, of a fingerprint
    or of a usage text, among `evs`. -/
theorem Event.provenance {evs : List Event} {x : Bool × String}
    (hx : x ∈ evs.flatMap Event.lines) (hr : reservedStart x.2 = true) :
    ∃ e ∈ evs, e.mayStartLikeMessage = true ∧ x ∈ e.lines := by
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  refine ⟨e, he, ?_, hxe⟩
  cases hm : e.mayStartLikeMessage
  · rw [Event.not_reserved hm x hxe] at hr; cases hr
  · rfl

/-- In particular, a line of a message heading in `inbox` or `open` (`From …`) printed while showing
    `evs` comes from a message shown, a fingerprint or a usage text; fingerprints and usage texts
    start with a space or `usage:`, so it is a message. -/
theorem Event.provenance_from {evs : List Event} {x : Bool × String}
    (hx : x ∈ evs.flatMap Event.lines) (hf : "From ".toList.isPrefixOf x.2.toList = true) :
    ∃ e ∈ evs, e.mayStartLikeMessage = true ∧ x ∈ e.lines :=
  Event.provenance hx (by unfold reservedStart; simp only [reserved, List.any_cons, hf, Bool.true_or])

/-! ## Printing -/

/-- Print an event's lines. The only function that writes to the terminal (with `ask`). -/
def emit (e : Event) : IO Unit := do
  for (err, l) in e.lines do
    if err then IO.eprintln l else IO.println l
  (← IO.getStdout).flush
  (← IO.getStderr).flush

/-- A line on standard output. -/
def say (l : String) : IO Unit := emit (.note false l)

/-- A line on standard error. -/
def warn (l : String) : IO Unit := emit (.note true l)

def sayAll (ls : List String) : IO Unit := do for l in ls do say l

def warnAll (ls : List String) : IO Unit := do for l in ls do warn l

/-- A lean-chat fingerprint, on its own line, indented. -/
def sayFingerprint (f : List UInt8) : IO Unit := emit (.fingerprint false f)

def warnFingerprint (f : List UInt8) : IO Unit := emit (.fingerprint true f)

/-- A command's usage, on standard error. -/
def usage (text : String) : IO Unit := emit (.usage text)

/-- lean-chat's own output for a file or a pipe, on standard output. -/
def document (text : String) : IO Unit := emit (.document text)

/-- A message delivered, as `inbox` and `open` show it. -/
def message (d : Delivered) : IO Unit := emit (.shown (.delivered d))

/-- Ask a question on standard error (as a note, without a line break), and read the answer. -/
def ask (question : String) : IO String := do
  IO.eprint (guard (clean question))
  (← IO.getStderr).flush
  return (← (← IO.getStdin).getLine).trimAscii.toString

end LeanChat.Client.Out
