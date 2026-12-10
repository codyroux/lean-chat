import LeanChat.Cli
import LeanChat.Util.Hex
import LeanChat.Util.Base64
import LeanChat.Util.BigEndian
import LeanChat.Util.Crc24
import LeanChat.OpenPGP.Armor
import LeanChat.Crypto.Hash
import LeanChat.Crypto.Curve25519
import LeanChat.Crypto.Random
import LeanChat.Crypto.Cfb
import LeanChat.Crypto.KeyWrap
import LeanChat.OpenPGP.Dump
import LeanChat.OpenPGP.Message
import LeanChat.Protocol.DevSign
import LeanChat.Protocol.Envelope
import LeanChat.Client.Keygen
import LeanChat.Net.HttpClient

/-!
# `lean-chat dev` — developer tools

Small commands for inspecting data while building the system. Each reads a file, or stdin when no file
is given (or the file is `-`). Binary output goes to stdout or to `-o FILE`.

Later stages add more (`pgp-dump`, ...).
-/

namespace LeanChat.Dev

open OpenPGP

/-- Read all of standard input as bytes. -/
partial def readStdin : IO ByteArray := do
  let stdin ← IO.getStdin
  let rec loop (acc : ByteArray) : IO ByteArray := do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then return acc else loop (acc ++ chunk)
  loop .empty

/-- Input/output options shared by the dev commands. -/
structure IoArgs where
  positional : List String := []
  output : Option String := none

/-- Parse `[-o FILE | --output FILE]` and positional arguments. -/
def parseIoArgs : List String → Except String IoArgs
  | [] => .ok {}
  | flag :: rest =>
    if flag == "-o" || flag == "--output" then
      match rest with
      | file :: rest' => do
        let a ← parseIoArgs rest'
        return { a with output := some file }
      | [] => .error s!"{flag} needs a file name"
    else do
      let a ← parseIoArgs rest
      return { a with positional := flag :: a.positional }

def readInput (file : Option String) : IO ByteArray :=
  match file with
  | none | some "-" => readStdin
  | some f => IO.FS.readBinFile f

def writeOutput (file : Option String) (data : ByteArray) : IO Unit :=
  match file with
  | none => do
    let out ← IO.getStdout
    out.write data
    out.flush
  | some f => IO.FS.writeBinFile f data

/-- Run `body` with parsed arguments, which must have at most `maxPositional` positional arguments.
    Usage errors exit with code 2, failures of `body` with code 1. -/
def withArgs (cmd : String) (maxPositional : Nat) (args : List String)
    (body : IoArgs → IO Unit) : IO UInt32 := do
  match parseIoArgs args with
  | .error e => IO.eprintln s!"lean-chat dev {cmd}: {e}"; return 2
  | .ok a =>
    if a.positional.length > maxPositional then
      IO.eprintln s!"lean-chat dev {cmd}: too many arguments (try 'lean-chat dev --help')"
      return 2
    try body a; return 0
    catch e => IO.eprintln s!"lean-chat dev {cmd}: {e}"; return 1

def dearmor (args : List String) : IO UInt32 :=
  withArgs "dearmor" 1 args fun a => do
    let text ← readInput a.positional.head?
    let some s := String.fromUTF8? text | throw (IO.userError "input is not valid UTF-8 text")
    match Armor.decode s with
    | .ok block => writeOutput a.output block.data
    | .error e => throw (IO.userError (toString e))

/-- Armor types by their command-line names. -/
def kindNames : List (String × Armor.Kind) :=
  [("message", .message), ("public-key", .publicKey), ("private-key", .privateKey),
   ("signature", .signature)]

def armor (args : List String) : IO UInt32 :=
  withArgs "armor" 2 args fun a => do
    let (kindName, file) ← match a.positional with
      | k :: rest => pure (k, rest.head?)
      | [] => throw (IO.userError s!"missing type: one of {kindNames.map (·.1)}")
    let some kind := kindNames.lookup kindName
      | throw (IO.userError s!"unknown type '{kindName}': one of {kindNames.map (·.1)}")
    let data ← readInput file
    writeOutput a.output (Armor.encode { kind, data }).toUTF8

def hex (args : List String) : IO UInt32 :=
  withArgs "hex" 1 args fun a => do
    let data ← readInput a.positional.head?
    writeOutput a.output (Hex.encode data ++ "\n").toUTF8

def base64 (args : List String) : IO UInt32 :=
  withArgs "base64" 1 args fun a => do
    let data ← readInput a.positional.head?
    writeOutput a.output (Base64.encode data ++ "\n").toUTF8

def crc24 (args : List String) : IO UInt32 :=
  withArgs "crc24" 1 args fun a => do
    let data ← readInput a.positional.head?
    let crc := Crc24.compute data
    writeOutput a.output (Hex.encode (BigEndian.encode 3 crc.toNat) ++ "\n").toUTF8

/-- A hash command: print the hex digest of FILE (or stdin). -/
def hashCmd (name : String) (h : ByteArray → ByteArray) (args : List String) : IO UInt32 :=
  withArgs name 1 args fun a => do
    let data ← readInput a.positional.head?
    writeOutput a.output (Hex.encode (h data) ++ "
").toUTF8

/-- Parse a hex argument of exactly `n` bytes. -/
def hexArg (what : String) (n : Nat) (s : String) : IO (BytesN n) :=
  match (Hex.decode s).bind BytesN.ofBytes? with
  | some b => pure b
  | none => throw (IO.userError s!"{what} must be {n} bytes of hex ({2 * n} hex digits)")

def printHex (b : ByteArray) : IO Unit := IO.println (Hex.encode b)

/-- Unwrap a primitive's result; `none` means the C side broke its size contract. -/
def orFail {α : Type} (what : String) : Option α → IO α
  | some x => pure x
  | none => throw (IO.userError s!"{what}: primitive returned a result of the wrong size")

def random (args : List String) : IO UInt32 :=
  withArgs "random" 1 args fun a => do
    let n := (a.positional.headD "32").toNat?.getD 0
    printHex (← Crypto.Random.bytes n)

def ed25519Keygen (args : List String) : IO UInt32 :=
  withArgs "ed25519-keygen" 0 args fun _ => do
    let seed ← Crypto.Random.bytesN 32
    let pk ← orFail "ed25519" (Crypto.Ed25519.publicKey seed)
    IO.println s!"seed   {Hex.encode seed.val}"
    IO.println s!"public {Hex.encode pk.val}"

def ed25519Sign (args : List String) : IO UInt32 :=
  withArgs "ed25519-sign" 2 args fun a => do
    let some seedHex := a.positional.head? | throw (IO.userError "usage: ed25519-sign SEED_HEX [FILE]")
    let seed ← hexArg "SEED" 32 seedHex
    let msg ← readInput a.positional[1]?
    printHex (← orFail "ed25519" (Crypto.Ed25519.sign seed msg)).val

def ed25519Verify (args : List String) : IO UInt32 := do
  match parseIoArgs args with
  | .ok { positional := pkHex :: sigHex :: rest, .. } =>
    try
      let pk ← hexArg "PUBLIC" 32 pkHex
      let sig ← hexArg "SIGNATURE" 64 sigHex
      let msg ← readInput rest.head?
      if Crypto.Ed25519.verify pk msg sig then IO.println "good signature"; return 0
      else IO.println "BAD signature"; return 1
    catch e => IO.eprintln s!"lean-chat dev ed25519-verify: {e}"; return 2
  | _ => IO.eprintln "usage: lean-chat dev ed25519-verify PUBLIC_HEX SIGNATURE_HEX [FILE]"; return 2

def x25519 (args : List String) : IO UInt32 :=
  withArgs "x25519" 2 args fun a => do
    let some scalarHex := a.positional.head? | throw (IO.userError "usage: x25519 SCALAR_HEX [POINT_HEX]")
    let s ← hexArg "SCALAR" 32 scalarHex
    let p ← match a.positional[1]? with
      | some h => hexArg "POINT" 32 h
      | none => pure Crypto.X25519.basePoint
    printHex (← orFail "x25519" (Crypto.X25519.scalarMult s p)).val

def aesKeyArg (s : String) : IO Crypto.Aes.Key :=
  match (Hex.decode s).bind Crypto.Aes.Key.ofBytes? with
  | some k => pure k
  | none => throw (IO.userError "KEY must be 16, 24 or 32 bytes of hex")

def aesCfb (args : List String) : IO UInt32 :=
  withArgs "aes-cfb" 4 args fun a => do
    let (mode, keyHex, ivHex, file) ← match a.positional with
      | m :: k :: iv :: rest => pure (m, k, iv, rest.head?)
      | _ => throw (IO.userError "usage: aes-cfb encrypt|decrypt KEY_HEX IV_HEX [FILE] [-o OUT]")
    let k ← aesKeyArg keyHex
    let iv ← hexArg "IV" 16 ivHex
    let data ← readInput file
    let out ← match mode with
      | "encrypt" => orFail "aes-cfb" (Crypto.Cfb.encrypt k iv data)
      | "decrypt" => orFail "aes-cfb" (Crypto.Cfb.decrypt k iv data)
      | m => throw (IO.userError s!"unknown mode '{m}' (encrypt or decrypt)")
    writeOutput a.output out

def aesKw (args : List String) : IO UInt32 :=
  withArgs "aes-kw" 3 args fun a => do
    let (mode, kekHex, dataHex) ← match a.positional with
      | [m, k, d] => pure (m, k, d)
      | _ => throw (IO.userError "usage: aes-kw wrap|unwrap KEK_HEX DATA_HEX")
    let k ← aesKeyArg kekHex
    let some data := Hex.decode dataHex | throw (IO.userError "DATA must be hex")
    let out := match mode with
      | "wrap" => Crypto.KeyWrap.wrap k data
      | "unwrap" => Crypto.KeyWrap.unwrap k data
      | _ => none
    match out with
    | some r => printHex r
    | none => throw (IO.userError s!"{mode} failed (malformed input, bad length, or integrity check failed)")

def pgpDump (args : List String) : IO UInt32 := do
  let gpgStyle := args.contains "--gpg"
  let args := args.filter (· != "--gpg")
  withArgs "pgp-dump" 1 args fun a => do
    let raw ← readInput a.positional.head?
    let data ← match Dump.binaryOrArmored raw with
      | .ok d => pure d
      | .error e => throw (IO.userError e)
    match parsePackets (Bytes.toList data) with
    | .error e => throw (IO.userError s!"malformed packet stream {e}")
    | .ok infos =>
      if gpgStyle then
        for i in infos do
          for l in Dump.gpgLines i do IO.println l
      else
        IO.println s!"{infos.length} packets, {data.size} bytes"
        for i in infos do
          IO.println (Dump.describe i)
          for l in Dump.details i.packet do IO.println l
        -- A key: also show it the way `gpg --fingerprint --with-subkey-fingerprints` does.
        if infos.any (·.packet.tag == 6) then
          IO.println ""
          match keyBlocks (infos.map (·.packet)) with
          | .ok blocks =>
            for b in blocks do
              for l in Dump.keyIdentityLines b do IO.println l
              IO.println "self-signatures:"
              for l in Dump.selfSignatureLines b do IO.println l
              IO.println ""
          | .error e => IO.println s!"not a lean-chat public key: {e}"
        else if infos.any (·.packet.tag == 5) then
          IO.println ""
          match secretKeyBlock (infos.map (·.packet)) with
          | .ok b =>
            for l in Dump.keyIdentityLines b.pub (secret := true) do IO.println l
            IO.println "self-signatures:"
            for l in Dump.selfSignatureLines b.pub do IO.println l
          | .error e => IO.println s!"not a lean-chat secret key: {e}"

/-- The packets of a file given as binary or armored OpenPGP data. -/
def readPackets (file : String) : IO (List Packet) := do
  let data ← match Dump.binaryOrArmored (← IO.FS.readBinFile file) with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"{file}: {e}")
  match parsePackets (Bytes.toList data) with
  | .ok infos => pure (infos.map (·.packet))
  | .error e => throw (IO.userError s!"{file}: malformed packet stream {e}")

/-- The one key in a public key file; at least one user ID self-signature must verify. -/
def readPublicKey (keyFile : String) : IO KeyBlock := do
  let blocks ← match keyBlocks (← readPackets keyFile) with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"{keyFile}: not a lean-chat public key: {e}")
  let [b] := blocks | throw (IO.userError s!"{keyFile}: expected one key, found {blocks.length}")
  if !(userIdReports b).any (·.result matches .ok ()) then
    throw (IO.userError s!"{keyFile}: no user ID self-signature verifies")
  return b

/-- The secret key in a secret key file. -/
def readSecretKey (file : String) : IO SecretKeyBlock := do
  match secretKeyBlock (← readPackets file) with
  | .ok b => pure b
  | .error e => throw (IO.userError s!"{file}: not a lean-chat secret key: {e}")

/-- Take `NAME VALUE` out of an argument list. -/
def takeOption (name : String) : List String → Except String (Option String × List String)
  | [] => .ok (none, [])
  | a :: rest =>
    if a == name then
      match rest with
      | v :: rest' => do
        let (_, others) ← takeOption name rest'
        return (some v, others)
      | [] => .error s!"{name} needs a value"
    else do
      let (v, others) ← takeOption name rest
      return (v, a :: others)

/-- A time option, or now. -/
def timeOrNow (time : Option String) : IO Nat :=
  match time with
  | some t => match t.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"not a time: {t}")
  | none => KeyGen.now

/-- Sign `data` with `k`: without a lean-chat tag, or with the chat tag if `chatTag`, refused for
    data that looks like lean-chat's own (`Protocol.devSignTagged`, Stage 48, red-team F3). -/
def devSign (k : SecretKey) (chatTag : Bool) (created : Nat) (data : List UInt8) : IO SignedMessage :=
  match (if chatTag then Protocol.devSignTagged k created data else k.signPlain created data) with
  | .ok sm => pure sm
  | .error e => throw (IO.userError e)

/-- `pgp-sign SECRETKEY [FILE] [--chat-tag] [--time T] [-o OUT]`: an armored signed message, without
    a lean-chat tag (as `gpg --sign` makes); with `--chat-tag`, carrying the chat tag (`devSign`). -/
def pgpSign (args : List String) : IO UInt32 := do
  let chatTag := args.contains "--chat-tag"
  let args := args.filter (· != "--chat-tag")
  match takeOption "--time" args with
  | .error e => IO.eprintln s!"lean-chat dev pgp-sign: {e}"; return 2
  | .ok (time, args) =>
    withArgs "pgp-sign" 2 args fun a => do
      let some keyFile := a.positional.head?
        | throw (IO.userError "usage: pgp-sign SECRETKEY [FILE] [--chat-tag] [--time T] [-o OUT]")
      let b ← readSecretKey keyFile
      let created ← timeOrNow time
      let data ← readInput a.positional[1]?
      let m ← devSign b.primary chatTag created (Bytes.toList data)
      writeOutput a.output (Armor.encode { kind := .message, data := Bytes.ofList m.serialize }).toUTF8

/-- Print the verdict on a signature by `b`'s primary key, and the chat tag status. Whether the
    signature is accepted: good, and tagged if `requireTag`. -/
def reportSignature (b : KeyBlock) (sig : Signature) (result : Except String Unit) (requireTag : Bool) :
    IO Bool := do
  let uid := (b.userIds.head?.map (Dump.userIdText ·.1)).getD ""
  match result with
  | .ok () =>
    IO.println s!"Good signature from \"{uid}\""
    IO.println s!"  key {formatFingerprint b.primary.fingerprint}"
    IO.println s!"  {sigTypeName sig.sigType} signature, {hashAlgoName sig.hashAlgo}, made {
      (sig.creationTime?.map Time.utcDate).getD "?"}"
    match checkChatTag sig with
    | .ok () => IO.println "  lean-chat tag: yes, in the hashed area"; return true
    | .error e =>
      IO.println s!"  lean-chat tag: no ({e})"
      if requireTag then
        IO.println "BAD: --require-tag was given and the signature is not a lean-chat signature"
        return false
      return true
  | .error e =>
    IO.println s!"BAD signature: {e}"
    return false

def pgpVerifyUsage : String :=
  "usage: lean-chat dev pgp-verify [--require-tag] KEY SIGNED [-o OUT]   (signed message)\n" ++
  "       lean-chat dev pgp-verify [--require-tag] KEY SIGNATURE [FILE]   (detached signature)"

/--
`pgp-verify KEY SIGNED` checks a signed message (one-pass signature, literal data, signature) made by
KEY's primary key, and with `-o OUT` writes its data; `pgp-verify KEY SIGNATURE [FILE]` checks a
detached signature. Both report whether the signature carries the lean-chat tag; with `--require-tag`
a signature without it counts as bad. Exit codes: 0 good, 1 bad, 2 error.
-/
def pgpVerify (args : List String) : IO UInt32 := do
  let requireTag := args.contains "--require-tag"
  match parseIoArgs (args.filter (· != "--require-tag")) with
  | .ok { positional := keyFile :: sigFile :: rest, output } =>
    if rest.length > 1 then IO.eprintln pgpVerifyUsage; return 2
    try
      let b ← readPublicKey keyFile
      let ps ← readPackets sigFile
      let (result, sig, data?) ← if ps.any (fun p => p.tag == 4 || p.tag == 8 || p.tag == 11) then
          if !rest.isEmpty then
            throw (IO.userError s!"{sigFile} is a signed message, which contains its data: give no FILE")
          match parseSignedMessage ps with
          | .ok m => pure (verifyMessage b.primary m, m.sig, some m.literal.data)
          | .error e => throw (IO.userError s!"{sigFile}: {e}")
        else
          if output.isSome then throw (IO.userError "-o applies to signed messages only")
          let sigPacket ← match ps.filter (·.tag == 2) with
            | [p] => pure p
            | ps => throw (IO.userError s!"{sigFile}: expected one signature packet, found {ps.length}")
          let sig ← match parseSignature sigPacket.body with
            | .ok sig => pure sig
            | .error e => throw (IO.userError s!"{sigFile}: {e}")
          let doc ← readInput rest.head?
          pure (verifyDocument b.primary sig (Bytes.toList doc), sig, none)
      if ← reportSignature b sig result requireTag then
        if let (some out, some d) := (output, data?) then writeOutput (some out) (Bytes.ofList d)
        return 0
      else return 1
    catch e => IO.eprintln s!"lean-chat dev pgp-verify: {e}"; return 2
  | _ => IO.eprintln pgpVerifyUsage; return 2

/-- Encryption randomness from 80 bytes of hex (ephemeral scalar, session key, prefix block). -/
def fixedRandomness (hexStr : String) : IO EncryptionRandomness := do
  let some b := Hex.decode hexStr
    | throw (IO.userError "--insecure-fixed-random needs 160 hex digits")
  if b.size ≠ 80 then throw (IO.userError "--insecure-fixed-random needs 160 hex digits")
  let ephemeral ← orFail "randomness" (BytesN.ofBytes? (b.extract 0 32))
  let sessionKey ← orFail "randomness" (BytesN.ofBytes? (b.extract 32 64))
  let prefixBlock ← orFail "randomness" (BytesN.ofBytes? (b.extract 64 80))
  return { ephemeral, sessionKey, prefixBlock }

/--
`pgp-encrypt KEY [FILE] [--time T] [-o OUT]`: an armored message encrypting FILE (as literal data) to
KEY's encryption subkey. `--insecure-fixed-random HEX` replaces the OS randomness, so test fixtures can
be reproduced; never use it otherwise.
-/
def pgpEncrypt (args : List String) : IO UInt32 := do
  match takeOption "--time" args with
  | .error e => IO.eprintln s!"lean-chat dev pgp-encrypt: {e}"; return 2
  | .ok (time, args) =>
  match takeOption "--insecure-fixed-random" args with
  | .error e => IO.eprintln s!"lean-chat dev pgp-encrypt: {e}"; return 2
  | .ok (fixed, args) =>
    withArgs "pgp-encrypt" 2 args fun a => do
      let some keyFile := a.positional.head?
        | throw (IO.userError "usage: pgp-encrypt KEY [FILE] [--time T] [-o OUT]")
      let b ← readPublicKey keyFile
      let sub ← match b.encryptionKey with
        | .ok k => pure k
        | .error e => throw (IO.userError s!"{keyFile}: {e}")
      let created ← timeOrNow time
      let data ← readInput a.positional[1]?
      let rnd ← match fixed with
        | some h => fixedRandomness h
        | none => EncryptionRandomness.generate
      let ps ← orFail "encryption" (encryptLiteral sub rnd ⟨0x62, [], created, Bytes.toList data⟩)
      writeOutput a.output (Armor.encode { kind := .message, data := Bytes.ofList (serializeAll ps) }).toUTF8

/--
`pgp-decrypt SECRETKEY [FILE] [-o OUT]`: decrypt a message encrypted to one of SECRETKEY's encryption
subkeys and write its data. Nothing is written unless the integrity check passes. A signed message
inside is reported, not verified (Stage 12 adds `seal`/`open`). Exit codes: 0 decrypted, 1 refused,
2 usage or I/O error.
-/
def pgpDecrypt (args : List String) : IO UInt32 := do
  match parseIoArgs args with
  | .ok { positional := keyFile :: rest, output } =>
    if rest.length > 1 then IO.eprintln "usage: lean-chat dev pgp-decrypt SECRETKEY [FILE] [-o OUT]"; return 2
    try
      let b ← readSecretKey keyFile
      let raw ← readInput rest.head?
      let data ← match Dump.binaryOrArmored raw with
        | .ok d => pure d
        | .error e => throw (IO.userError e)
      let ps ← match parsePackets (Bytes.toList data) with
        | .ok infos => pure (infos.map (·.packet))
        | .error e => throw (IO.userError s!"malformed packet stream {e}")
      match (decryptPackets b.decryptionKeys ps).bind parseContent with
      | .error e => IO.eprintln s!"lean-chat dev pgp-decrypt: refused: {e}"; return 1
      | .ok (.literal l) =>
        IO.eprintln s!"decrypted: literal data, {l.data.length} bytes, integrity check passed"
        writeOutput output (Bytes.ofList l.data)
        return 0
      | .ok (.signed m) =>
        IO.eprintln s!"decrypted: a signed message by key ID {upperHex (Bytes.ofList m.onePass.keyId)}, {
          m.literal.data.length} bytes, integrity check passed; the signature is not checked here"
        writeOutput output (Bytes.ofList m.literal.data)
        return 0
    catch e => IO.eprintln s!"lean-chat dev pgp-decrypt: {e}"; return 2
  | _ => IO.eprintln "usage: lean-chat dev pgp-decrypt SECRETKEY [FILE] [-o OUT]"; return 2

/-- Read a message given as binary or armored OpenPGP data. -/
def readMessage (raw : ByteArray) : IO Message := do
  let data ← match Dump.binaryOrArmored raw with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  match parseMessage (Bytes.toList data) with
  | .ok m => pure m
  | .error e => throw (IO.userError s!"not a lean-chat message: {e}")

/--
`seal SECRETKEY RECIPIENTKEY [FILE] [--chat-tag] [--time T] [-o OUT]`: sign FILE with SECRETKEY's
primary key (without a lean-chat tag; with `--chat-tag`, as `devSign`) and encrypt the signed message
to RECIPIENTKEY's encryption subkey; an armored message. A chat message is made with `compose`.
`--insecure-fixed-random HEX` replaces the OS randomness, for reproducible test fixtures only.
-/
def sealCmd (args : List String) : IO UInt32 := do
  let chatTag := args.contains "--chat-tag"
  let args := args.filter (· != "--chat-tag")
  match takeOption "--time" args with
  | .error e => IO.eprintln s!"lean-chat dev seal: {e}"; return 2
  | .ok (time, args) =>
  match takeOption "--insecure-fixed-random" args with
  | .error e => IO.eprintln s!"lean-chat dev seal: {e}"; return 2
  | .ok (fixed, args) =>
    withArgs "seal" 3 args fun a => do
      let (secFile, recFile) ← match a.positional with
        | s :: r :: _ => pure (s, r)
        | _ => throw (IO.userError "usage: seal SECRETKEY RECIPIENTKEY [FILE] [--chat-tag] [--time T] [-o OUT]")
      let me ← readSecretKey secFile
      let recipient ← readPublicKey recFile
      let sub ← match recipient.encryptionKey with
        | .ok k => pure k
        | .error e => throw (IO.userError s!"{recFile}: {e}")
      let created ← timeOrNow time
      let data ← readInput a.positional[2]?
      let rnd ← match fixed with
        | some h => fixedRandomness h
        | none => EncryptionRandomness.generate
      let sm ← devSign me.primary chatTag created (Bytes.toList data)
      let some m := encryptSigned sm sub rnd
        | throw (IO.userError "sealing failed (a primitive broke its contract)")
      writeOutput a.output (Armor.encode { kind := .message, data := Bytes.ofList m.serialize }).toUTF8

/--
`compose SECRETKEY RECIPIENTKEY [FILE] [--seq N] [--time T] [--id HEX] [-o OUT]`: a lean-chat message
from SECRETKEY to RECIPIENTKEY with the text in FILE, numbered N (0 by default), built exactly as
`lean-chat send` builds it (`Protocol.Concrete.compose`, Stage 48): the way to make a tagged chat
message by hand. `--insecure-fixed-random HEX` is for reproducible test fixtures only.
-/
def composeCmd (args : List String) : IO UInt32 := do
  match takeOption "--seq" args with
  | .error e => IO.eprintln s!"lean-chat dev compose: {e}"; return 2
  | .ok (seqArg, args) =>
  let some seq := (seqArg.getD "0").toNat?
    | IO.eprintln s!"lean-chat dev compose: --seq: not a number"; return 2
  match takeOption "--time" args with
  | .error e => IO.eprintln s!"lean-chat dev compose: {e}"; return 2
  | .ok (time, args) =>
  match takeOption "--id" args with
  | .error e => IO.eprintln s!"lean-chat dev compose: {e}"; return 2
  | .ok (id, args) =>
  match takeOption "--insecure-fixed-random" args with
  | .error e => IO.eprintln s!"lean-chat dev compose: {e}"; return 2
  | .ok (fixed, args) =>
    withArgs "compose" 3 args fun a => do
      let (secFile, recFile) ← match a.positional with
        | s :: r :: _ => pure (s, r)
        | _ => throw (IO.userError "usage: compose SECRETKEY RECIPIENTKEY [FILE] [--seq N] [--time T] [--id HEX] [-o OUT]")
      let me ← readSecretKey secFile
      let recipient ← readPublicKey recFile
      let msgId ← match id with
        | some h => pure (Bytes.toList (← hexArg "--id" 16 h).val)
        | none => Protocol.Concrete.freshId
      let rnd ← match fixed with
        | some h => fixedRandomness h
        | none => EncryptionRandomness.generate
      let body := Bytes.toList (← readInput a.positional[2]?)
      match Protocol.Concrete.compose me recipient msgId seq (← timeOrNow time) rnd body with
      | .ok w => writeOutput a.output (Armor.encode { kind := .message, data := Bytes.ofList w }).toUTF8
      | .error e => throw (IO.userError e)

def openUsage : String := "usage: lean-chat dev open [--require-tag] SECRETKEY SENDERKEY [FILE] [-o OUT]"

/--
`open SECRETKEY SENDERKEY [FILE] [-o OUT]`: decrypt a lean-chat message with SECRETKEY, read the signed
message inside, and check its signature by SENDERKEY's primary key. The data is written only if the
message decrypts and the signature is good (and, with `--require-tag`, carries the chat tag).
Exit codes: 0 good, 1 refused or bad, 2 usage or I/O error.
-/
def openCmd (args : List String) : IO UInt32 := do
  let requireTag := args.contains "--require-tag"
  match parseIoArgs (args.filter (· != "--require-tag")) with
  | .ok { positional := secFile :: senderFile :: rest, output } =>
    if rest.length > 1 then IO.eprintln openUsage; return 2
    try
      let me ← readSecretKey secFile
      let sender ← readPublicKey senderFile
      let m ← readMessage (← readInput rest.head?)
      match openMessage me.decryptionKeys m with
      | .error e => IO.println s!"REFUSED: {e}"; return 1
      | .ok sm =>
        if ← reportSignature sender sm.sig (verifyMessage sender.primary sm) requireTag then
          writeOutput output (Bytes.ofList sm.literal.data)
          return 0
        else return 1
    catch e => IO.eprintln s!"lean-chat dev open: {e}"; return 2
  | _ => IO.eprintln openUsage; return 2

/--
`envelope FROMKEY TOKEY [FILE] [--id HEX] [--seq N] [--time T] [-o OUT]`: the binary chat envelope of
the UTF-8 text in FILE from FROMKEY to TOKEY (by their lean-chat fingerprints). `--id` fixes the
16-byte message id (random by default), `--seq` the sequence number (0 by default). Stage 14 builds the
full chat protocol on it; this is for tests and fixtures.
-/
def envelopeCmd (args : List String) : IO UInt32 := do
  match takeOption "--seq" args with
  | .error e => IO.eprintln s!"lean-chat dev envelope: {e}"; return 2
  | .ok (seqArg, args) =>
  let some seq := (seqArg.getD "0").toNat?
    | IO.eprintln s!"lean-chat dev envelope: --seq: not a number"; return 2
  match takeOption "--time" args with
  | .error e => IO.eprintln s!"lean-chat dev envelope: {e}"; return 2
  | .ok (time, args) =>
  match takeOption "--id" args with
  | .error e => IO.eprintln s!"lean-chat dev envelope: {e}"; return 2
  | .ok (id, args) =>
    withArgs "envelope" 3 args fun a => do
      let (fromFile, toFile) ← match a.positional with
        | f :: t :: _ => pure (f, t)
        | _ => throw (IO.userError "usage: envelope FROMKEY TOKEY [FILE] [--id HEX] [--seq N] [--time T] [-o OUT]")
      let sender ← readPublicKey fromFile
      let recipient ← readPublicKey toFile
      let msgId ← match id with
        | some h => hexArg "--id" 16 h
        | none => Crypto.Random.bytesN 16
      let e : Protocol.ByteEnvelope := {
        fromFpr := Bytes.toList sender.primary.chatFingerprint
        toFpr := Bytes.toList recipient.primary.chatFingerprint
        msgId := Bytes.toList msgId.val
        seq
        timestamp := ← timeOrNow time
        body := Bytes.toList (← readInput a.positional[2]?) }
      if !decide e.Valid then throw (IO.userError "the body must be valid UTF-8, shorter than 4 GiB")
      writeOutput a.output (Bytes.ofList e.encode)

/-- `keygen-from SEED_HEX SCALAR_HEX TIME USERID PREFIX`: a key from given secrets, for reproducible
    test fixtures. Never use it for a real identity: its secrets are on the command line. -/
def keygenFrom (args : List String) : IO UInt32 := do
  match args with
  | [seedHex, scalarHex, time, userId, pathPrefix] =>
    try
      let seed ← hexArg "SEED_HEX" 32 seedHex
      let scalar ← hexArg "SCALAR_HEX" 32 scalarHex
      let some created := time.toNat? | throw (IO.userError s!"not a time: {time}")
      let b ← orFail "keygen" (KeyGen.generate
        { userId := Bytes.toList (Bytes.ofString userId), created, signSeed := seed, encScalar := scalar })
      Client.Keygen.writeKeys b pathPrefix
      return 0
    catch e => IO.eprintln s!"lean-chat dev keygen-from: {e}"; return 1
  | _ => IO.eprintln "usage: lean-chat dev keygen-from SEED_HEX SCALAR_HEX TIME USERID PREFIX"; return 2

/-- `http-get`/`http-post` options: `-i` (show status and headers), `--timeout MS`, `--type TYPE`. -/
structure HttpArgs where
  showHead : Bool := false
  timeoutMs : Option Nat := none
  contentType : String := "application/json"
  serverPin : Option String := none
  serverCa : Option String := none
  rest : List String := []

def parseHttpArgs : List String → Except String HttpArgs
  | [] => .ok {}
  | "-i" :: rest => return { ← parseHttpArgs rest with showHead := true }
  | "--server-pin" :: v :: rest => return { ← parseHttpArgs rest with serverPin := some v }
  | "--server-ca" :: v :: rest => return { ← parseHttpArgs rest with serverCa := some v }
  | "--timeout" :: v :: rest => match v.toNat? with
    | some n => if n > 0 then return { ← parseHttpArgs rest with timeoutMs := some n }
                else .error "--timeout: must be positive"
    | none => .error s!"--timeout: not a number of milliseconds: {v}"
  | "--type" :: v :: rest => return { ← parseHttpArgs rest with contentType := v }
  | a :: rest => do let r ← parseHttpArgs rest; return { r with rest := a :: r.rest }

/-- Send one request; write the body (after the status line and headers with `-i`). Exit 0 on a 2xx
    status, 1 otherwise. -/
def httpCmd (cmd method : String) (args : List String) : IO UInt32 := do
  let usage := if method == "GET" then "http-get [-i] [--timeout MS] [--server-pin PIN | --server-ca FILE] URL [-o OUT]"
    else "http-post [-i] [--timeout MS] [--type TYPE] [--server-pin PIN | --server-ca FILE] URL [FILE] [-o OUT]"
  match parseHttpArgs args with
  | .error e => IO.eprintln s!"lean-chat dev {cmd}: {e}"; IO.eprintln s!"usage: lean-chat dev {usage}"; return 2
  | .ok h =>
  match parseIoArgs h.rest with
  | .error e => IO.eprintln s!"lean-chat dev {cmd}: {e}"; return 2
  | .ok a =>
  let maxPositional := if method == "GET" then 1 else 2
  let some urlText := a.positional.head?
    | IO.eprintln s!"usage: lean-chat dev {usage}"; return 2
  if a.positional.length > maxPositional then
    IO.eprintln s!"usage: lean-chat dev {usage}"; return 2
  try
    let url ← match Net.Url.parse urlText with
      | .ok u => pure u
      | .error e => throw (IO.userError e)
    let cfg : Net.Config := match h.timeoutMs with
      | some ms => { timeoutMs := ms, connectTimeoutMs := ms }
      | none => {}
    let cfg := { cfg with tls := ← Net.Tls.trustOf h.serverPin h.serverCa }
    let req : Net.Request ← if method == "GET" then pure { url }
      else pure { method, url, headers := [("Content-Type", h.contentType)], body := ← readInput a.positional[1]? }
    let r ← Net.request cfg req
    let headText := if h.showHead then
        s!"HTTP {r.status}\n" ++ String.join (r.headers.map fun (k, v) => s!"{k}: {v}\n") ++ "\n"
      else ""
    writeOutput a.output (headText.toUTF8 ++ r.body)
    if 200 ≤ r.status ∧ r.status < 300 then return 0
    IO.eprintln s!"lean-chat dev {cmd}: HTTP {r.status}"
    return 1
  catch e => IO.eprintln s!"lean-chat dev {cmd}: {e}"; return 1

/-- `tls-pin [FILE]`: the pin (`sha256//BASE64`) of the key in the first certificate of a PEM file,
    as `--server-pin` takes it. -/
def tlsPin (args : List String) : IO UInt32 := do
  match parseIoArgs args with
  | .ok { positional := ps, .. } =>
    if ps.length > 1 then
      IO.eprintln "usage: lean-chat dev tls-pin [CERT.pem]"
      return 2
    try
      let text := String.fromUTF8! (← readInput ps.head?)
      match Net.Tls.parseCertificates text >>= fun certs => Net.Tls.certPin certs[0]! with
      | .ok h => IO.println (Net.Tls.showPin h); return 0
      | .error e => IO.eprintln s!"lean-chat dev tls-pin: {e}"; return 1
    catch e => IO.eprintln s!"lean-chat dev tls-pin: {e}"; return 1
  | .error e => IO.eprintln s!"lean-chat dev tls-pin: {e}"; return 2

def spec : Cli.Spec where
  prog := "lean-chat dev"
  summary := "developer tools; FILE defaults to stdin, -o FILE redirects output"
  commands := [
    { name := "dearmor", summary := "decode ASCII armor:  dearmor [FILE] [-o OUT]", stage := 2,
      handler := some dearmor },
    { name := "armor", summary := "encode as ASCII armor:  armor message|public-key|private-key|signature [FILE] [-o OUT]",
      stage := 2, handler := some armor },
    { name := "hex", summary := "print bytes as lowercase hex:  hex [FILE]", stage := 2, handler := some hex },
    { name := "base64", summary := "print bytes as base64:  base64 [FILE]", stage := 2, handler := some base64 },
    { name := "crc24", summary := "print the OpenPGP CRC-24:  crc24 [FILE]", stage := 2, handler := some crc24 },
    { name := "sha1", summary := "print the SHA-1:  sha1 [FILE]", stage := 4,
      handler := some (hashCmd "sha1" Crypto.Hash.sha1) },
    { name := "sha256", summary := "print the SHA-256:  sha256 [FILE]", stage := 3,
      handler := some (hashCmd "sha256" Crypto.Hash.sha256) },
    { name := "sha512", summary := "print the SHA-512:  sha512 [FILE]", stage := 4,
      handler := some (hashCmd "sha512" Crypto.Hash.sha512) },
    { name := "random", summary := "print N random bytes from the OS CSPRNG:  random [N=32]", stage := 4,
      handler := some random },
    { name := "ed25519-keygen", summary := "new Ed25519 key pair (prints seed and public key)", stage := 4,
      handler := some ed25519Keygen },
    { name := "ed25519-sign", summary := "sign FILE:  ed25519-sign SEED_HEX [FILE]", stage := 4,
      handler := some ed25519Sign },
    { name := "ed25519-verify", summary := "verify:  ed25519-verify PUBLIC_HEX SIGNATURE_HEX [FILE]",
      stage := 4, handler := some ed25519Verify },
    { name := "pgp-dump", summary := "list OpenPGP packets:  pgp-dump [--gpg] [FILE] (binary or armored; --gpg: gpg --list-packets format)",
      stage := 6, handler := some pgpDump },
    { name := "pgp-sign", summary := "make a signed message (no lean-chat tag; --chat-tag: the chat tag, refused on envelopes):  pgp-sign SECRETKEY [FILE] [--chat-tag] [--time T] [-o OUT]",
      stage := 10, handler := some pgpSign },
    { name := "seal", summary := "sign and encrypt (no lean-chat tag; --chat-tag as pgp-sign):  seal SECRETKEY RECIPIENTKEY [FILE] [--chat-tag] [--time T] [-o OUT]",
      stage := 12, handler := some sealCmd },
    { name := "compose", summary := "a lean-chat message, as send makes it:  compose SECRETKEY RECIPIENTKEY [FILE] [--seq N] [--time T] [--id HEX] [-o OUT]",
      stage := 48, handler := some composeCmd },
    { name := "open", summary := "decrypt and verify:  open [--require-tag] SECRETKEY SENDERKEY [FILE] [-o OUT] (exit 0 good, 1 bad)",
      stage := 12, handler := some openCmd },
    { name := "envelope", summary := "a chat envelope:  envelope FROMKEY TOKEY [FILE] [--id HEX] [--seq N] [--time T] [-o OUT]",
      stage := 13, handler := some envelopeCmd },
    { name := "pgp-encrypt", summary := "encrypt to a key:  pgp-encrypt KEY [FILE] [--time T] [-o OUT]",
      stage := 11, handler := some pgpEncrypt },
    { name := "pgp-decrypt", summary := "decrypt with a secret key:  pgp-decrypt SECRETKEY [FILE] [-o OUT] (exit 0 ok, 1 refused)",
      stage := 11, handler := some pgpDecrypt },
    { name := "pgp-verify", summary := "check a signed message or detached signature:  pgp-verify [--require-tag] KEY SIGNED [-o OUT] | KEY SIGNATURE [FILE] (exit 0 good, 1 bad)",
      stage := 8, handler := some pgpVerify },
    { name := "keygen-from", summary := "key from given secrets (test fixtures only):  keygen-from SEED_HEX SCALAR_HEX TIME USERID PREFIX",
      stage := 9, handler := some keygenFrom },
    { name := "aes-cfb", summary := "CFB-128:  aes-cfb encrypt|decrypt KEY_HEX IV_HEX [FILE] [-o OUT]",
      stage := 5, handler := some aesCfb },
    { name := "aes-kw", summary := "RFC 3394 key wrap:  aes-kw wrap|unwrap KEK_HEX DATA_HEX", stage := 5,
      handler := some aesKw },
    { name := "x25519", summary := "X25519:  x25519 SCALAR_HEX [POINT_HEX, default: base point]", stage := 4,
      handler := some x25519 },
    { name := "http-get", summary := "HTTP GET, print the body:  http-get [-i] [--timeout MS] [--server-pin PIN | --server-ca FILE] URL [-o OUT] (exit 0 on 2xx)",
      stage := 17, handler := some (httpCmd "http-get" "GET") },
    { name := "http-post", summary := "HTTP POST of FILE:  http-post [-i] [--timeout MS] [--type TYPE] [--server-pin PIN | --server-ca FILE] URL [FILE] [-o OUT] (exit 0 on 2xx)",
      stage := 17, handler := some (httpCmd "http-post" "POST") },
    { name := "tls-pin", summary := "the pin of a certificate's key, for --server-pin:  tls-pin [CERT.pem]",
      stage := 21, handler := some tlsPin }
  ]

def run (args : List String) : IO UInt32 := Cli.run spec args

end LeanChat.Dev
