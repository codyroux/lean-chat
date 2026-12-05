/-!
# Calendar dates for Unix timestamps

OpenPGP stores times as seconds since 1970-01-01 UTC. `utcDate` turns one into `YYYY-MM-DD`, as gpg
prints key creation dates. It uses Howard Hinnant's `civil_from_days` algorithm (proleptic Gregorian
calendar), restricted to non-negative day counts.
-/

namespace LeanChat.Time

/-- `(year, month, day)` of a day count since 1970-01-01. -/
def civilFromDays (days : Nat) : Nat × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  (y, m, d)

private def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-- `YYYY-MM-DD` (UTC) of a Unix timestamp. -/
def utcDate (seconds : Nat) : String :=
  let (y, m, d) := civilFromDays (seconds / 86400)
  s!"{y}-{pad2 m}-{pad2 d}"

/-- `YYYY-MM-DD HH:MM UTC` of a Unix timestamp. -/
def utcDateTime (seconds : Nat) : String :=
  let s := seconds % 86400
  s!"{utcDate seconds} {pad2 (s / 3600)}:{pad2 (s % 3600 / 60)} UTC"

/-- `HH:MM UTC` for a time on the same (UTC) day as `now`, else `YYYY-MM-DD HH:MM UTC`. -/
def chatStamp (now seconds : Nat) : String :=
  if seconds / 86400 == now / 86400 then
    let s := seconds % 86400
    s!"{pad2 (s / 3600)}:{pad2 (s % 3600 / 60)} UTC"
  else utcDateTime seconds

end LeanChat.Time
