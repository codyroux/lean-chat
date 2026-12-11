import Test.Framework
import Test.Unit.Cli
import Test.Unit.TrustBoundary
import Test.Unit.Encoding
import Test.Unit.Armor
import Test.Vectors.Hash
import Test.Vectors.Primitives
import Test.Unit.Contracts
import Test.Vectors.Modes
import Test.Unit.Packet
import Test.Unit.Key
import Test.Unit.Signature
import Test.Unit.KeyGen
import Test.Unit.SignedMessage
import Test.Unit.Encrypted
import Test.Unit.Message
import Test.Unit.Replay
import Test.Unit.Mutation
import Test.Protocol.Attacks
import Test.Client.Offline
import Test.Server.Api
import Test.Server.Store
import Test.Net.HttpClient
import Test.Net.Tls
import Test.Client.Online
import Test.Client.Chat
import Test.Client.SafeOutput
import Test.E2E.Scenarios
import Test.Model.Symbolic
import Test.Model.Reading
import Test.Model.Abstraction
import Test.Model.Contacts
import Test.Model.Rotation
import Test.Unit.Revocation
import Test.Client.Rotation
import Test.Client.RotationHygiene
import Test.Client.Streams
import Test.Protocol.Signing
import Test.Server.Access
import Test.Server.Resources
import Test.RedTeam

/-!
# `lake test` driver

Usage: `lake test` runs every suite; `lake test -- <substring>...` runs only suites whose name
contains one of the substrings.

To add a suite: create a module under `Test/`, import it here, and add it to `allSuites`.
-/

open LeanChat.Test

/-- Every registered suite, in execution order. -/
def allSuites : List Suite := [
  LeanChat.Test.Unit.Cli.suite,
  LeanChat.Test.Unit.TrustBoundary.suite,
  LeanChat.Test.Unit.TrustBoundary.referencesSuite,
  LeanChat.Test.Unit.TrustBoundary.witnessSuite,
  LeanChat.Test.Unit.Encoding.hexSuite,
  LeanChat.Test.Unit.Encoding.base64Suite,
  LeanChat.Test.Unit.Encoding.bigEndianSuite,
  LeanChat.Test.Unit.Encoding.crc24Suite,
  LeanChat.Test.Unit.Encoding.ctEqSuite,
  LeanChat.Test.Unit.Armor.gpgSuite,
  LeanChat.Test.Unit.Armor.robustnessSuite,
  LeanChat.Test.Unit.Armor.rejectionSuite,
  LeanChat.Test.Vectors.Hash.sha256Suite,
  LeanChat.Test.Vectors.Primitives.hashSuite,
  LeanChat.Test.Vectors.Primitives.aesSuite,
  LeanChat.Test.Vectors.Primitives.x25519Suite,
  LeanChat.Test.Vectors.Primitives.ed25519Suite,
  LeanChat.Test.Unit.Contracts.contractsSuite,
  LeanChat.Test.Unit.Contracts.cGuardsSuite,
  LeanChat.Test.Unit.Contracts.borrowingSuite,
  LeanChat.Test.Unit.Contracts.randomSuite,
  LeanChat.Test.Vectors.Modes.cfbSuite,
  LeanChat.Test.Vectors.Modes.openpgpCfbSuite,
  LeanChat.Test.Vectors.Modes.kwSuite,
  LeanChat.Test.Vectors.Modes.pkcs5Suite,
  LeanChat.Test.Unit.Packet.gpgSuite,
  LeanChat.Test.Unit.Packet.headerSuite,
  LeanChat.Test.Unit.Packet.serializeSuite,
  LeanChat.Test.Unit.Key.gpgSuite,
  LeanChat.Test.Unit.Key.rfcSuite,
  LeanChat.Test.Unit.Key.rejectSuite,
  LeanChat.Test.Unit.Key.roundtripSuite,
  LeanChat.Test.Unit.Signature.gpgSuite,
  LeanChat.Test.Unit.Signature.verifySuite,
  LeanChat.Test.Unit.Signature.bitFlipSuite,
  LeanChat.Test.Unit.Signature.rfcSuite,
  LeanChat.Test.Unit.Signature.signSuite,
  LeanChat.Test.Unit.KeyGen.reproducibleSuite,
  LeanChat.Test.Unit.KeyGen.gpgSuite,
  LeanChat.Test.Unit.KeyGen.structureSuite,
  LeanChat.Test.Unit.KeyGen.rejectSuite,
  LeanChat.Test.Unit.KeyGen.randomSuite,
  LeanChat.Test.Unit.SignedMessage.gpgSuite,
  LeanChat.Test.Unit.SignedMessage.verifySuite,
  LeanChat.Test.Unit.SignedMessage.rejectSuite,
  LeanChat.Test.Unit.SignedMessage.roundtripSuite,
  LeanChat.Test.Unit.Encrypted.gpgSuite,
  LeanChat.Test.Unit.Encrypted.decryptSuite,
  LeanChat.Test.Unit.Encrypted.rejectSuite,
  LeanChat.Test.Unit.Encrypted.roundtripSuite,
  LeanChat.Test.Unit.Message.gpgSuite,
  LeanChat.Test.Unit.Message.grammarSuite,
  LeanChat.Test.Unit.Message.roundtripSuite,
  LeanChat.Test.Unit.Replay.envelopeSuite,
  LeanChat.Test.Unit.Replay.replaySuite,
  LeanChat.Test.Unit.Mutation.mutationSuite,
  LeanChat.Test.Unit.Mutation.fuzzSuite,
  LeanChat.Test.Protocol.Attacks.honestSuite,
  LeanChat.Test.Protocol.Attacks.attackSuite,
  LeanChat.Test.Client.Offline.keycheckSuite,
  LeanChat.Test.Client.Offline.stateSuite,
  LeanChat.Test.Client.Offline.offlineSuite,
  LeanChat.Test.Client.Offline.faultSuite,
  LeanChat.Test.Client.Offline.archiveSuite,
  LeanChat.Test.Client.Offline.lockSuite,
  LeanChat.Test.Server.Api.apiSuite,
  LeanChat.Test.Server.Api.httpSuite,
  LeanChat.Test.Server.Store.storeSuite,
  LeanChat.Test.Server.Api.processSuite,
  LeanChat.Test.Net.HttpClient.urlSuite,
  LeanChat.Test.Net.HttpClient.exchangeSuite,
  LeanChat.Test.Net.HttpClient.tcpSuite,
  LeanChat.Test.Net.HttpClient.processSuite,
  LeanChat.Test.Net.Tls.credentialsSuite,
  LeanChat.Test.Net.Tls.pinsSuite,
  LeanChat.Test.Net.Tls.engineSuite,
  LeanChat.Test.Net.Tls.serverSuite,
  LeanChat.Test.Net.Tls.processSuite,
  LeanChat.Test.Client.Online.onlineSuite,
  LeanChat.Test.Client.Online.processSuite,
  LeanChat.Test.Client.Chat.displaySuite,
  LeanChat.Test.Client.Chat.chatSuite,
  LeanChat.Test.Client.SafeOutput.unitSuite,
  LeanChat.Test.Client.SafeOutput.serverSuite,
  LeanChat.Test.E2E.honestSuite,
  LeanChat.Test.E2E.evilSuite,
  LeanChat.Test.E2E.httpsSuite,
  LeanChat.Test.E2E.chatSuite,
  LeanChat.Test.Model.Symbolic.suite,
  LeanChat.Test.Model.Reading.suite,
  LeanChat.Test.Model.Abstraction.suite,
  LeanChat.Test.Model.Abstraction.pinsSuite,
  LeanChat.Test.Model.Contacts.suite,
  LeanChat.Test.Model.Rotation.suite,
  LeanChat.Test.Unit.Revocation.revocationSuite,
  LeanChat.Test.Unit.Revocation.rotationSuite,
  LeanChat.Test.Client.Rotation.contactsSuite,
  LeanChat.Test.Client.Rotation.serverSuite,
  LeanChat.Test.Client.Rotation.cliSuite,
  LeanChat.Test.Client.Rotation.onlineSuite,
  LeanChat.Test.Client.RotationHygiene.conflictSuite,
  LeanChat.Test.Client.RotationHygiene.rebindSuite,
  LeanChat.Test.Client.RotationHygiene.republishSuite,
  LeanChat.Test.Client.Streams.streamsSuite,
  LeanChat.Test.Client.Streams.onlineSuite,
  LeanChat.Test.Protocol.Signing.suite,
  LeanChat.Test.Server.Access.suite,
  LeanChat.Test.Server.Resources.suite,
  LeanChat.Test.RedTeam.suite,
  LeanChat.Test.RedTeam.liveSuite,
  LeanChat.Test.Unit.Packet.mpiSuite
]

def main (args : List String) : IO UInt32 :=
  runAll allSuites args
