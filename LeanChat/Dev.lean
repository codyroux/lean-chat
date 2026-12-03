import LeanChat.Cli
import LeanChat.Util.Hex
import LeanChat.Util.Base64
import LeanChat.Util.BigEndian
import LeanChat.Util.Crc24
import LeanChat.OpenPGP.Armor
import LeanChat.Crypto.Hash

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

def sha256 (args : List String) : IO UInt32 :=
  withArgs "sha256" 1 args fun a => do
    let data ← readInput a.positional.head?
    writeOutput a.output (Hex.encode (Crypto.Hash.sha256 data) ++ "
").toUTF8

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
    { name := "sha256", summary := "print the SHA-256 (via BearSSL):  sha256 [FILE]", stage := 3,
      handler := some sha256 }
  ]

def run (args : List String) : IO UInt32 := Cli.run spec args

end LeanChat.Dev
