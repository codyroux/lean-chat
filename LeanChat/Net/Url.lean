import Std.Net

/-!
# URLs of lean-chat servers

The client reaches a server by an `http://` or `https://` URL: a host (a DNS name or an IPv4 address),
an optional port, and an optional path that is prefixed to every API path. The parser is strict and
small, because these URLs come from the command line and the profile, not from the web:
* no user names or passwords (`user@host`), no fragments (`#…`), no IPv6 literals;
* only visible ASCII in the path and query, so no percent-decoding is ever needed;
* the scheme and host are case-insensitive and stored in lower case.

`https://` URLs are served over TLS (Stage 21), checked by a pin or CA certificates (`Net.Tls.Trust`).
-/

namespace LeanChat.Net

/-- A parsed URL. -/
structure Url where
  https : Bool
  /-- A DNS name or an IPv4 address, in lower case. -/
  host : String
  port : UInt16
  /-- The request target: a path starting with `/`, and possibly `?query`. -/
  target : String
  deriving Repr, DecidableEq, Inhabited

def Url.defaultPort (https : Bool) : UInt16 := if https then 443 else 80

/-- `host` or `host:port`, the port omitted when it is the scheme's default. -/
def Url.authority (u : Url) : String :=
  if u.port == Url.defaultPort u.https then u.host else s!"{u.host}:{u.port}"

def Url.render (u : Url) : String :=
  s!"{if u.https then "https" else "http"}://{u.authority}{u.target}"

instance : ToString Url := ⟨Url.render⟩

def hostCharOk (c : Char) : Bool := c.isAlphanum || c == '.' || c == '-'

/-- Visible ASCII except `#`. -/
def targetCharOk (c : Char) : Bool := c.toNat > 32 && c.toNat < 127 && c != '#'

def Url.parse (s : String) : Except String Url := do
  let cs := s.toList
  let (https, rest) ←
    if (String.ofList (cs.take 8)).toLower == "https://" then pure (true, cs.drop 8)
    else if (String.ofList (cs.take 7)).toLower == "http://" then pure (false, cs.drop 7)
    else throw s!"not an http:// or https:// URL: {s}"
  let authority := rest.takeWhile fun c => c != '/' && c != '?' && c != '#'
  let target := rest.drop authority.length
  if authority.contains '@' then throw "user names and passwords in URLs are not supported"
  if authority.head? == some '[' then
    throw "IPv6 addresses are not supported in URLs; use a host name or an IPv4 address"
  let (hostPart, port) ← match (String.ofList authority).splitOn ":" with
    | [h] => pure (h, Url.defaultPort https)
    | [h, p] => match p.toNat? with
      | some n => if 0 < n ∧ n < 65536 then pure (h, n.toUInt16) else throw s!"port out of range: {p}"
      | none => throw s!"not a port number: {p}"
    | _ => throw s!"malformed host and port: {String.ofList authority}"
  if hostPart.isEmpty then throw "the URL has no host"
  unless hostPart.all hostCharOk do throw s!"invalid host name: {hostPart}"
  let target := match target with
    | [] => "/"
    | '?' :: _ => "/" ++ String.ofList target
    | _ => String.ofList target
  unless target.all targetCharOk do
    throw "the URL's path may contain only visible ASCII characters (no spaces, no '#')"
  return { https, host := hostPart.toLower, port, target }

/-- `path` (starting with `/`) under the base URL's path: `http://h/chat` and `/v1/health` give
    `http://h/chat/v1/health`. The base's query, if any, is dropped. -/
def Url.resolve (base : Url) (path : String) : Url :=
  let basePath := (base.target.splitOn "?").headD ""
  let trimmed := String.ofList (basePath.toList.reverse.dropWhile (· == '/')).reverse
  { base with target := trimmed ++ path }

/-- `a.b.c.d`. -/
def parseIPv4 (s : String) : Option Std.Net.IPv4Addr :=
  match (s.splitOn ".").mapM String.toNat? with
  | some [a, b, c, d] =>
    if a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 then
      some (.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8)
    else none
  | _ => none

/-- The base path of a URL, without its query or trailing `/`: `""` for `http://h/`. -/
def Url.basePath (u : Url) : String :=
  let path := (u.target.splitOn "?").headD ""
  String.ofList (path.toList.reverse.dropWhile (· == '/')).reverse

/-- **The canonical form of a server's URL** (Stage 55, D39): scheme, lower-case host, the port
    always written, and the base path without query or trailing `/`. What an access statement names
    (`Protocol.audienceOf`), so two spellings of one URL name the same server:
    `HTTP://Example.org/chat/` and `http://example.org:80/chat` are both
    `http://example.org:80/chat`. -/
def Url.canonical (u : Url) : String :=
  s!"{if u.https then "https" else "http"}://{u.host}:{u.port}{u.basePath}"

/-- A loopback host: `localhost`, or an IPv4 address in 127.0.0.0/8 written plainly. -/
def isLoopbackHost (host : String) : Bool :=
  host == "localhost" || ((parseIPv4 host).isSome && (host.splitOn ".").head? == some "127")

/-- **Plain HTTP only on loopback** (Stage 55, D41): an `https://` URL, or an `http://` one whose
    host is loopback. Over plain HTTP, anyone on the path could relay a user's mailbox access
    signatures; on loopback, that is someone on the user's own machine. -/
def Url.plainAllowed (u : Url) : Bool := u.https || isLoopbackHost u.host

def Url.plainRefusal (u : Url) : String :=
  s!"plain http:// is allowed only to this machine (localhost, 127.x.x.x), not to {u.host}: use https:// (with --server-pin or --server-ca)"

/-- `Url.parse`, refusing plain HTTP to a host that is not loopback (`Url.plainAllowed`). -/
def Url.parseServer (s : String) : Except String Url := do
  let u ← Url.parse s
  unless u.plainAllowed do throw u.plainRefusal
  return u

theorem Url.parseServer_allowed {s : String} {u : Url} (h : Url.parseServer s = .ok u) :
    u.plainAllowed = true := by
  unfold Url.parseServer at h
  cases hp : Url.parse s with
  | error e => simp [hp] at h; cases h
  | ok v =>
    simp only [hp, bind, Except.bind] at h
    by_cases ha : v.plainAllowed = true
    · simp [ha, pure, Except.pure] at h; subst h; exact ha
    · simp [ha] at h

end LeanChat.Net
