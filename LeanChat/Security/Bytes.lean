import LeanChat.Security.ReadCases

/-!
# What is and is not claimed about the bytes (`docs/PLAN.md` §10.6, Stage 54)

Red-team round 2 (S2) showed that the concrete confidentiality theorem is about the run's symbolic
counterpart, not about the bytes the attacker sees: adding any bytes to the network, the plaintext
included, does not change whether it holds. That the bytes reveal nothing about a text beyond its
length is the IND-CCA security of the encryption: probabilistic, which this possibilistic model
cannot state (`docs/ASSUMPTIONS.md`, "Claims the model cannot state"). This module proves what can
be proved on bytes, and states the limit as a theorem.

Proved, with no cryptographic assumption:
* `sent_bytes_sealed` (and `sent_bytes_sealed_of_mem`): under `keyBinding`, the bytes of each honest
  send in a run are one PKESK made for the recipient's **genuine** encryption subkey, then the SEIPD
  encryption of the signed envelope under the session key it wraps (`Concrete.compose_bytes`,
  `Concrete.encryptParts_some`). Honest code never puts a message's plaintext on the network, and
  wraps its session key for the recipient only. The other bytes honest steps put on the network are
  rotation notices (`Exec.rotate`), which carry no message text.
* `secrecy_ignores_wire`: the attacker's symbolic knowledge in a run's counterpart does not change
  when bytes are added to the network (`abstract` ignores `wire` events), and `Exec.net` makes any
  such run a run. So the secrecy in `Security.confidentiality` holds just the same in a run where the
  plaintext is broadcast: the documented limit, checked. (After the red team's
  `confidentiality_blind_to_wire`.)
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

variable {w : World}


/-- **The bytes of an honest send** (Stage 54, D38): under `keyBinding`, the `wire` event after
    the `sent` event at position `j` is one PKESK for the recipient's genuine encryption subkey,
    then the SEIPD encryption of the signed envelope under the session key that PKESK wraps. -/
theorem sent_bytes_sealed {evs : List CEvent} (kb : Environment.keyBinding w evs) (h : Exec w evs)
    {j : Nat} {A B : Fpr} {id : List UInt8} {q time : Nat} {body : List UInt8}
    (hj : evs.reverse[j]? = some (.sent A B id q time body)) :
    ∃ (x : List UInt8) (skA skB : SecretKeyBlock) (rnd : EncryptionRandomness) (p : List UInt8)
      (sm : SignedMessage) (sub : PublicKey) (pk : Pkesk) (ct : List UInt8),
      evs.reverse[j + 1]? = some (.wire x) ∧ w.secretKey A = some skA ∧ w.secretKey B = some skB ∧
      encodeEnvelope (Core.envelope scheme skA skB.pub id q time body) = .ok p ∧
      skA.primary.signMessage time p = .ok sm ∧ skB.pub.encryptionKey = .ok sub ∧
      encryptParts sub rnd sm.serialize = some (pk, ct) ∧
      encryptSessionKey sub rnd.ephemeral sessionCipher (Bytes.toList rnd.sessionKey.val) = some pk ∧
      x = (⟨[pk], ct⟩ : Message).serialize := by
  obtain ⟨skA, pkB, rnd, x, -, hskA, ⟨skB, hskB, hpub⟩, hw, hc⟩ := Exec.send_at kb h hj
  subst hpub
  obtain ⟨p, sm, sub, pk, ct, hp, hs, hsub, hep, rfl⟩ := compose_bytes hc
  exact ⟨_, skA, skB, rnd, p, sm, sub, pk, ct, hw, hskA, hskB, hp, hs, hsub, hep,
    (encryptParts_some hep).1, rfl⟩

/-- `sent_bytes_sealed` for a `sent` event anywhere in the run. -/
theorem sent_bytes_sealed_of_mem {evs : List CEvent} (kb : Environment.keyBinding w evs) (h : Exec w evs)
    {A B : Fpr} {id : List UInt8} {q time : Nat} {body : List UInt8}
    (hs : CEvent.sent A B id q time body ∈ evs) :
    ∃ (j : Nat) (x : List UInt8) (skB : SecretKeyBlock) (rnd : EncryptionRandomness)
      (sm : SignedMessage) (sub : PublicKey) (pk : Pkesk) (ct : List UInt8),
      evs.reverse[j]? = some (.sent A B id q time body) ∧ evs.reverse[j + 1]? = some (.wire x) ∧
      w.secretKey B = some skB ∧ skB.pub.encryptionKey = .ok sub ∧
      encryptParts sub rnd sm.serialize = some (pk, ct) ∧ x = (⟨[pk], ct⟩ : Message).serialize := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hs)
  obtain ⟨x, -, skB, rnd, -, sm, sub, pk, ct, hw, -, hskB, -, -, hsub, hep, -, hx⟩ :=
    sent_bytes_sealed kb h hj
  exact ⟨j, x, skB, rnd, sm, sub, pk, ct, hj, hw, hskB, hsub, hep, hx⟩

/-- **The limit, checked** (red-team round 2, S2): the attacker's symbolic knowledge in a run's
    counterpart is the same with any bytes added to the network, so the secrecy that
    `Security.confidentiality` states is the same in a run where the plaintext is broadcast. Byte-level
    secrecy is IND-CCA, which this model cannot state. -/
theorem secrecy_ignores_wire (w : World) (evs : List CEvent) (x : List UInt8) (y : Model.Msg) :
    (y ∈ Model.analz (Model.spies (badAgents w) (abstract (.wire x :: evs)))) ↔
      y ∈ Model.analz (Model.spies (badAgents w) (abstract evs)) :=
  Iff.rfl

/-- Such a run is a run: the attacker may put any bytes on the network, the plaintext included. -/
theorem broadcast_is_run {evs : List CEvent} (h : Exec w evs) (body : List UInt8) :
    Exec w (.wire body :: evs) :=
  Exec.net h

end LeanChat.Security
