import LeanChat.Security.Contacts
import Test.Model.Abstraction
import Test.Client.Rotation

/-!
Contacts in the run (Stage 56, `Security.Contacts`; red-team round 2, S4), on real keys.

`contacts-exec`: Bob's profile goes through every contact operation, with the client's own
functions, and the run is extended by the steps `Security.Contacts` says each one is. After each,
the contacts and the run's pins agree by lookup (`contactsIntegrity`), on every key of the
deployment:
* `contact add` (`Client.addContact`): one `pinned` event; a key already pinned is refused;
* Alice's rotation (`Client.applyRotation`): one `adopted` event, whose premise holds (the notice
  verifies under Bob's pin of Alice's key); the contacts and the pins then differ as lists but
  agree by lookup (the red team's S4: the old hypothesis, an equality of lists, fails here);
* a revocation of Alice's first key for compromise (`Client.applyRevocation`, D23): only
  `unpinned` events; her current key is no longer pinned;
* `contact remove`, then `contact add` of Alice's current key, checked out of band: `unpinned`, then
  `pinned`; the chain of Bob's pin of her key (`pinChain`) was her first key, and is now empty;
* Bob's own rotation: his new key has his pins (`rotate_contacts`); a contact removed afterwards is
  unpinned for both of his keys (`forKeys`).
-/

namespace LeanChat.Test.Model.Contacts
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Security
open LeanChat.Client (Contact addContact removeContact applyRotation applyRevocation pinned)
open LeanChat.Test.Protocol.Attacks (alice carol mallory orThrow)
open LeanChat.Test.Unit.KeyGen (bob)
open LeanChat.Test.Client.Rotation (contactOf later freshKey)
open LeanChat.Test.Model.Abstraction (worldOf)

/-- The contacts and `B`'s pins after `evs` agree by lookup on every fingerprint of `fs`. -/
def agree (w : World) (evs : List CEvent) (B : Fpr) (cs : List Contact) (fs : List Fpr) : Bool :=
  fs.all fun f => Contacts.lookup (pinned cs) f == Contacts.lookup (pinsOf w evs B) f

def onlyUnpins (B : Fpr) (E : List CEvent) : Bool :=
  E.all fun | .unpinned b _ => b == B | _ => false

/-- What the S4 checks need: the contacts and pins after Alice's rotation (lists differ, lookups
    agree), and the chain of Bob's pin of Alice's key before and after a re-pin. -/
structure S4Result where
  listsDiffer : Bool
  lookupsAgree : Bool
  chainBefore : List Fpr
  chainAfter : List Fpr

def run (report : String → Bool → TestM Unit) : TestM S4Result := do
  let a ← alice
  let c ← carol
  let m ← mallory
  let b ← bob
  let a2 ← freshKey "Alice <alice@example.org>"
  let b2 ← freshKey "Bob <bob@example.org>"
  let fa := fingerprint a.pub
  let fa2 := fingerprint a2.pub
  let fb := fingerprint b.pub
  let fb2 := fingerprint b2.pub
  let fs := [fa, fa2, fingerprint c.pub, fingerprint m.pub, fb, fb2]
  -- Nobody pinned anything before the run: Bob's contacts start empty.
  let w := worldOf [a, c, m, b, a2, b2] (fingerprint m.pub) fun _ => []
  report "a new profile: no contacts, no pins" (agree w [] fb [] fs)
  -- contact add.
  let ca := contactOf "alice" a
  let cs1 ← orThrow "add alice" (addContact [] ca)
  let evs1 := Security.addEvents fb ca ++ []
  report "contact add alice: one pin step, and the contacts are the pins"
    (evs1 == [.pinned fb fa a.pub] && agree w evs1 fb cs1 fs)
  let cc := contactOf "carol" c
  let cs2 ← orThrow "add carol" (addContact cs1 cc)
  let evs2 := Security.addEvents fb cc ++ evs1
  report "contact add carol: the same" (agree w evs2 fb cs2 fs)
  report "a key already pinned, under another name: refused"
    (addContact cs2 { ca with name := "alice2" } matches .error _)
  -- Alice rotates.
  let n ← orThrow "rotate" (a.rotateTo a2.pub later)
  let cs3 ← match applyRotation cs2 n (renderNoticeFile n a2.pub) a2.pub later with
    | .ok (.applied cs _) => pure cs
    | _ => throw (IO.userError "rotation not applied")
  let r ← orThrow "decode" (Rotation.decode n.literal.data)
  report "the adoption's premise: the notice verifies under Bob's pin of Alice's key"
    (((Contacts.lookup (pinsOf w evs2 fb) fa).map fun k => (verifyRotation k a2.pub n).toBool) == some true)
  let evs3 := Security.rotationEvents fb r a2.pub ++ evs2
  report "Alice's rotation applied: one adopt step"
    (Security.rotationEvents fb r a2.pub == [.adopted fb fa fa2])
  let listsDiffer := (pinned cs3).map (·.1) != (pinsOf w evs3 fb).map (·.1)
  let lookupsAgree := agree w evs3 fb cs3 fs
  report "and the contacts are the pins, by lookup (as lists, they differ: S4)" (lookupsAgree && listsDiffer)
  let chainBefore := pinChain evs3 fb fa2
  -- Alice's first key, revoked as compromised: D23 suspends her contact.
  let rev ← orThrow "revoke" (a.revoke later RevocationReason.compromised [])
  let (cs4, _) ← orThrow "revocation" (applyRevocation cs3 rev)
  let un4 := Security.unpinEvents fb ((cs4.filter (!·.live)).map (·.fingerprint))
  let evs4 := un4 ++ evs3
  report "a revocation for compromise: only unpin steps, and Alice's current key is no longer pinned"
    (onlyUnpins fb un4 && agree w evs4 fb cs4 fs && (Contacts.lookup (pinsOf w evs4 fb) fa2).isNone)
  -- Bob checks Alice's fingerprint out of band and pins her key again.
  let cs5 ← orThrow "remove" (removeContact cs4 "alice")
  let un5 := Security.unpinEvents fb ((cs4.filter (·.name == "alice")).map (·.fingerprint))
  let evs5 := un5 ++ evs4
  report "contact remove: unpin steps" (onlyUnpins fb un5 && agree w evs5 fb cs5 fs)
  let ca2 := contactOf "alice" a2
  let cs6 ← orThrow "add alice again" (addContact cs5 ca2)
  let evs6 := Security.addEvents fb ca2 ++ evs5
  report "contact add of her current key: a pin step" (agree w evs6 fb cs6 fs)
  let chainAfter := pinChain evs6 fb fa2
  report "the chain of Bob's pin of her key: her first key, then, after the re-pin, nothing"
    (chainBefore == [fa] && chainAfter == [])
  -- Bob rotates his own key.
  let evs7 : List CEvent := .wire [] :: .rotated fb fb2 :: evs6
  report "Bob's own rotation: his new key has his pins, and his old key keeps them"
    (agree w evs7 fb2 cs6 fs && agree w evs7 fb cs6 fs)
  let cs8 ← orThrow "remove carol" (removeContact cs6 "carol")
  let evs8 := Security.forKeys (fun B => Security.unpinEvents B ((cs6.filter (·.name == "carol")).map (·.fingerprint)))
    [fb2, fb] ++ evs7
  report "a contact removed afterwards: unpinned for both of Bob's keys"
    (agree w evs8 fb2 cs8 fs && agree w evs8 fb cs8 fs)
  return { listsDiffer, lookupsAgree, chainBefore, chainAfter }

def suite : Suite := .mk "contacts-exec" do
  discard <| run fun name ok => check name ok

end LeanChat.Test.Model.Contacts
