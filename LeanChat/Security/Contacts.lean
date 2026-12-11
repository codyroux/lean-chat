import LeanChat.Security

/-!
# Contacts in the run (`docs/PLAN.md` §10.6, Stage 56; red-team round 2, S4)

The theorems that make the client a run of `Exec` (`accept_exec`, `receiveOne_exec`, `send_exec`,
…) take `contactsIntegrity`: the profile's contacts are the run's pins of each of its keys, by
lookup (D42), with names and fingerprints unique. This module proves that every operation on the
contacts keeps it, as steps of `Exec` of the kind the operation is (D45):

* `addContact_exec`: `contact add` and `contact fetch` (`Client.addContact`) are a `pin` step
  for each key of the profile (none if the key carries a revocation);
* `removeContact_exec`: `contact remove` (`Client.removeContact`) is `unpin` steps;
* `shrink_exec`, with `applyRevocation_shrinks`, `applyKeyBlock_shrinks` and
  `suspendNamed_shrinks`: a revocation recorded, and the suspensions of D23 and D31, only stop
  keys being used, so they are `unpin` steps: they never pin a key;
* `applyRotation_exec`: a rotation applied (`Client.applyRotation`) is an `adopt` step, its
  premises those `applyRotation` checks (the contact's key is live, and the notice verifies under
  it), the new key being a key of the deployment;
* `rotate_contacts`: a user's own rotation gives the new key the old key's pins (D44), so the
  contacts serve it as they are;
* `forKeys_exec`: an operation's steps, taken for every key of a profile, keep `contactsIntegrity`
  for all of them.

`contactsIntegrity_initial`: a new profile has no contacts, and the empty run no pins. Deleting a
profile's own former keys after 30 days (`Profile.expireFormer`) does not touch the contacts.
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

variable {w : World}

/-! ## Lookups -/

theorem Contacts.lookup_cons (p : Fpr × KeyBlock) (l : Contacts) (f : Fpr) :
    Contacts.lookup (p :: l) f = if p.1 = f then some p.2 else Contacts.lookup l f := by
  by_cases h : p.1 = f <;> simp [Contacts.lookup, h]

@[simp] theorem Contacts.lookup_nil (f : Fpr) : Contacts.lookup [] f = none := rfl

theorem Contacts.lookup_append (l l' : Contacts) (f : Fpr) :
    Contacts.lookup (l ++ l') f = (Contacts.lookup l f).or (Contacts.lookup l' f) := by
  induction l with
  | nil => simp [Contacts.lookup]
  | cons p l ih =>
    rw [List.cons_append, Contacts.lookup_cons, Contacts.lookup_cons, ih]
    split <;> simp

/-- Filtering out the pins of the fingerprints `s` names. -/
theorem Contacts.lookup_filter (l : Contacts) (s : Fpr → Bool) (f : Fpr) :
    Contacts.lookup (l.filter fun p => !s p.1) f = if s f then none else Contacts.lookup l f := by
  induction l with
  | nil => simp [Contacts.lookup]
  | cons p l ih =>
    rw [List.filter_cons, Contacts.lookup_cons]
    by_cases hs : s p.1 = true
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hf : p.1 = f
      · subst hf; simp [hs]
      · simp [hf]
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.not_false, ↓reduceIte, Contacts.lookup_cons, ih]
      by_cases hf : p.1 = f
      · subst hf; simp [hs]
      · simp [hf]

theorem Contacts.lookup_filter_ne (l : Contacts) (a f : Fpr) :
    Contacts.lookup (l.filter (·.1 != a)) f = if f = a then none else Contacts.lookup l f := by
  have := Contacts.lookup_filter l (· == a) f
  simp only [bne] at this ⊢
  rw [this]
  simp

/-! ## The client's contacts, by lookup -/

/-- The live key the contacts hold for `f`: that of the first live contact with fingerprint `f`. -/
theorem pinned_lookup (cs : List Client.Contact) (f : Fpr) :
    Contacts.lookup (Client.pinned cs) f = (cs.find? fun c => c.live && c.fingerprint == f).map (·.key) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold Client.pinned at ih ⊢
    rw [List.filter_cons, List.find?_cons]
    by_cases hl : c.live = true
    · simp only [hl, ↓reduceIte, List.map_cons, Contacts.lookup_cons, Bool.true_and]
      by_cases hf : c.fingerprint = f
      · simp [hf]
      · simp only [hf, ↓reduceIte, ih]
        have : (c.fingerprint == f) = false := by simp [hf]
        simp [this]
    · simp only [Bool.not_eq_true] at hl
      simp [hl, ih]

/-- No contact with fingerprint `f`: no key for it. -/
theorem pinned_lookup_none {cs : List Client.Contact} {f : Fpr} (h : ∀ c ∈ cs, c.fingerprint ≠ f) :
    Contacts.lookup (Client.pinned cs) f = none := by
  rw [pinned_lookup]
  simp only [Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, not_and]
  exact fun c hc _ hf => h c hc hf

/-- With fingerprints unique, the key for a contact's fingerprint is its key if it is live. -/
theorem pinned_lookup_mem {cs : List Client.Contact} (hn : (cs.map (·.fingerprint)).Nodup)
    {c : Client.Contact} (hc : c ∈ cs) :
    Contacts.lookup (Client.pinned cs) c.fingerprint = if c.live then some c.key else none := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [pinned_lookup, List.find?_cons]
      by_cases hl : c.live = true
      · simp [hl]
      · simp only [Bool.not_eq_true] at hl
        simp only [hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [← pinned_lookup, pinned_lookup_none fun x hx e => hn.1 x hx e]
    · have hne : d.fingerprint ≠ c.fingerprint := fun e => hn.1 c hc e.symm
      rw [pinned_lookup, List.find?_cons]
      have : (d.live && d.fingerprint == c.fingerprint) = false := by simp [hne]
      simp only [this]
      rw [← pinned_lookup]
      exact ih hn.2 hc

/-! ## Steps on pins -/

/-- Honest `B`'s client unpinning each of `fs`. -/
def unpinEvents (B : Fpr) (fs : List Fpr) : List CEvent := fs.map (CEvent.unpinned B)

theorem exec_unpinEvents {l : List CEvent} {B : Fpr} (h : Exec w l) (hB : w.honest B) :
    ∀ fs, Exec w (unpinEvents B fs ++ l)
  | [] => h
  | _ :: fs => Exec.unpin (exec_unpinEvents h hB fs) hB

theorem pinsOf_unpinEvents (l : List CEvent) (B f : Fpr) :
    ∀ fs, Contacts.lookup (pinsOf w (unpinEvents B fs ++ l) B) f =
      if f ∈ fs then none else Contacts.lookup (pinsOf w l B) f
  | [] => by simp [unpinEvents]
  | a :: fs => by
    have ih := pinsOf_unpinEvents l B f fs
    simp only [unpinEvents, List.map_cons, List.cons_append] at ih ⊢
    simp only [pinsOf, CEvent.pinStep, ↓reduceIte]
    rw [Contacts.lookup_filter_ne, ih]
    by_cases ha : f = a
    · simp [ha]
    · by_cases hf : f ∈ fs <;> simp [ha, hf]

/-- The steps of an operation for key `B` change only `B`'s pins. -/
def AboutKey (B : Fpr) : CEvent → Prop
  | .unpinned b _ | .pinned b _ _ | .adopted b _ _ => b = B
  | _ => False

theorem pinsOf_about_other {B B' : Fpr} (hne : B ≠ B') (l : List CEvent) :
    ∀ E : List CEvent, (∀ ev ∈ E, AboutKey B' ev) → pinsOf w (E ++ l) B = pinsOf w l B
  | [], _ => rfl
  | ev :: E, h => by
    have ih := pinsOf_about_other hne l E fun e he => h e (List.mem_cons_of_mem _ he)
    have hev := h ev (List.mem_cons_self ..)
    rw [List.cons_append]
    show ev.pinStep w (pinsOf w (E ++ l)) B = pinsOf w l B
    cases ev with
    | unpinned b a =>
      simp only [AboutKey] at hev
      subst hev
      simp only [CEvent.pinStep, Ne.symm hne, ↓reduceIte, ih]
    | pinned b f k =>
      simp only [AboutKey] at hev
      subst hev
      simp only [CEvent.pinStep, Ne.symm hne, ↓reduceIte, ih]
    | adopted b a a' =>
      simp only [AboutKey] at hev
      subst hev
      simp only [CEvent.pinStep, Ne.symm hne, ↓reduceIte, ih]
    | _ => exact absurd hev id

theorem unpinEvents_about (B : Fpr) (fs : List Fpr) : ∀ ev ∈ unpinEvents B fs, AboutKey B ev := by
  intro ev hev
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hev
  rfl

/-- **Contacts that only lost keys are unpin steps.** If the new contacts hold no key for any of
    `fs`, and the same key as before for every other fingerprint, unpinning `fs` keeps
    `contactsIntegrity`. -/
theorem integrity_unpins {l : List CEvent} {B : Fpr} {cs cs' : List Client.Contact} (fs : List Fpr)
    (hi : Environment.contactsIntegrity w l B cs) (hwf : Client.ContactsWF cs')
    (hin : ∀ f ∈ fs, Contacts.lookup (Client.pinned cs') f = none)
    (hout : ∀ f, f ∉ fs → Contacts.lookup (Client.pinned cs') f = Contacts.lookup (Client.pinned cs) f) :
    Environment.contactsIntegrity w (unpinEvents B fs ++ l) B cs' := by
  refine ⟨hwf, fun f => ?_⟩
  rw [pinsOf_unpinEvents]
  by_cases hf : f ∈ fs
  · simp only [hf, ↓reduceIte]; exact hin f hf
  · simp only [hf, ↓reduceIte]; rw [hout f hf]; exact hi.2 f

/-! ## For every key of a profile -/

/-- An operation's steps `E B` for each key `B` of `keys`, the first key's last (newest). -/
def forKeys (E : Fpr → List CEvent) : List Fpr → List CEvent
  | [] => []
  | B :: keys => E B ++ forKeys E keys

theorem forKeys_about {E : Fpr → List CEvent} (hE : ∀ B, ∀ ev ∈ E B, AboutKey B ev) {B : Fpr} {l : List CEvent} :
    ∀ keys : List Fpr, B ∉ keys → pinsOf w (forKeys E keys ++ l) B = pinsOf w l B
  | [], _ => rfl
  | B' :: keys, hB => by
    have hne : B ≠ B' := fun e => hB (e ▸ List.mem_cons_self ..)
    rw [forKeys, List.append_assoc, pinsOf_about_other hne _ _ (hE B'),
      forKeys_about hE keys fun h => hB (List.mem_cons_of_mem _ h)]

theorem integrity_pinsOf_eq {l l' : List CEvent} {B : Fpr} {cs : List Client.Contact}
    (he : pinsOf w l' B = pinsOf w l B) (hi : Environment.contactsIntegrity w l B cs) :
    Environment.contactsIntegrity w l' B cs :=
  ⟨hi.1, fun f => by rw [he]; exact hi.2 f⟩

/-- **An operation for every key of a profile** (D45): if the operation's steps for one key keep
    `contactsIntegrity` for that key, and touch only its pins, then its steps for all the profile's
    keys keep it for each of them. -/
theorem forKeys_exec {cs cs' : List Client.Contact} {E : Fpr → List CEvent}
    (hE : ∀ B, ∀ ev ∈ E B, AboutKey B ev)
    (step : ∀ (B : Fpr) (l : List CEvent), w.honest B → Exec w l →
      Environment.contactsIntegrity w l B cs →
      Exec w (E B ++ l) ∧ Environment.contactsIntegrity w (E B ++ l) B cs') :
    ∀ (keys : List Fpr) (l : List CEvent), keys.Nodup → (∀ B ∈ keys, w.honest B) → Exec w l →
      (∀ B ∈ keys, Environment.contactsIntegrity w l B cs) →
      Exec w (forKeys E keys ++ l) ∧ ∀ B ∈ keys, Environment.contactsIntegrity w (forKeys E keys ++ l) B cs'
  | [], _, _, _, h, _ => ⟨h, fun _ hB => absurd hB (List.not_mem_nil)⟩
  | B :: keys, l, hnd, hh, h, hi => by
    have hnB : B ∉ keys := (List.nodup_cons.mp hnd).1
    obtain ⟨hx, hik⟩ := forKeys_exec hE step keys l (List.nodup_cons.mp hnd).2
      (fun B' hB' => hh B' (List.mem_cons_of_mem _ hB')) h (fun B' hB' => hi B' (List.mem_cons_of_mem _ hB'))
    have hiB : Environment.contactsIntegrity w (forKeys E keys ++ l) B cs :=
      integrity_pinsOf_eq (forKeys_about hE keys hnB) (hi B (List.mem_cons_self ..))
    obtain ⟨hx', hiB'⟩ := step B _ (hh B (List.mem_cons_self ..)) hx hiB
    rw [forKeys, List.append_assoc]
    refine ⟨hx', fun B' hB' => ?_⟩
    rcases List.mem_cons.mp hB' with rfl | hB'
    · exact hiB'
    · have hne : B' ≠ B := fun e => hnB (e ▸ hB')
      exact integrity_pinsOf_eq (pinsOf_about_other hne _ _ (hE B)) (hik B' hB')

/-- **A new profile**: no contacts, and the empty run pins nothing (for a deployment whose users
    pinned nothing before it). The witness of `contactsIntegrity`. -/
theorem contactsIntegrity_initial (B : Fpr) (h : w.contacts B = []) :
    Environment.contactsIntegrity w [] B [] :=
  ⟨⟨List.nodup_nil, List.nodup_nil⟩, fun f => by simp [pinsOf, h, Client.pinned, Contacts.lookup]⟩

/-! ## Operations that only stop keys being used -/

/-- `c'` is `c`, perhaps no longer live: same name and fingerprint, and if `c'` is live, so was
    `c`, with the same key. -/
def Shrinks (c c' : Client.Contact) : Prop :=
  c'.name = c.name ∧ c'.fingerprint = c.fingerprint ∧ (c'.live = true → c.live = true ∧ c'.key = c.key)

theorem Shrinks.refl (c : Client.Contact) : Shrinks c c := ⟨rfl, rfl, fun h => ⟨h, rfl⟩⟩

/-- `Shrinks`, contact by contact. -/
inductive ShrinksAll : List Client.Contact → List Client.Contact → Prop
  | nil : ShrinksAll [] []
  | cons {c c' : Client.Contact} {cs cs' : List Client.Contact} :
      Shrinks c c' → ShrinksAll cs cs' → ShrinksAll (c :: cs) (c' :: cs')

theorem Shrinks.trans {a b c : Client.Contact} (h1 : Shrinks a b) (h2 : Shrinks b c) : Shrinks a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun hl =>
    let ⟨hb, hk⟩ := h2.2.2 hl
    let ⟨ha, hk'⟩ := h1.2.2 hb
    ⟨ha, hk.trans hk'⟩⟩

theorem forall₂_shrinks_map {g : Client.Contact → Client.Contact} (hg : ∀ c, Shrinks c (g c)) :
    ∀ cs : List Client.Contact, ShrinksAll cs (cs.map g)
  | [] => .nil
  | c :: cs => .cons (hg c) (forall₂_shrinks_map hg cs)

theorem forall₂_shrinks_refl : ∀ cs : List Client.Contact, ShrinksAll cs cs
  | [] => .nil
  | c :: cs => .cons (Shrinks.refl c) (forall₂_shrinks_refl cs)

theorem forall₂_shrinks_trans : ∀ {a b c : List Client.Contact},
    ShrinksAll a b → ShrinksAll b c → ShrinksAll a c
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => .cons (h1.trans h2) (forall₂_shrinks_trans t1 t2)

theorem forall₂_shrinks_map_eq {cs cs' : List Client.Contact} (h : ShrinksAll cs cs') :
    cs'.map (·.name) = cs.map (·.name) ∧ cs'.map (·.fingerprint) = cs.map (·.fingerprint) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hc _ ih => exact ⟨by simp [hc.1, ih.1], by simp [hc.2.1, ih.2]⟩

/-- A revocation recorded with a contact only stops its key being used. -/
theorem revokeContact_shrinks (sig : Signature) (c : Client.Contact) :
    Shrinks c (Client.revokeContact sig c) := by
  refine ⟨rfl, rfl, fun hl => ?_⟩
  have hkey : (Client.revokeContact sig c).key =
      if (Client.revokesKey sig c.key && !Client.hasRevocation sig c.key &&
        (Client.revocationOf (c.key.addRevocation sig)).isSome) = true then c.key.addRevocation sig
      else c.key := rfl
  have hsus : (Client.revokeContact sig c).suspended = c.suspended := rfl
  by_cases hk : (Client.revokesKey sig c.key && !Client.hasRevocation sig c.key &&
      (Client.revocationOf (c.key.addRevocation sig)).isSome) = true
  · simp only [hk, ↓reduceIte] at hkey
    simp only [Bool.and_eq_true] at hk
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hk.2
    simp [Client.Contact.live, Client.Contact.refusal, hkey, hr] at hl
  · simp only [hk] at hkey
    have hname : (Client.revokeContact sig c).name = c.name := rfl
    refine ⟨?_, hkey⟩
    simpa [Client.Contact.live, Client.Contact.refusal, hkey, hsus, hname] using hl

/-- So does the D23 suspension. -/
theorem suspendForChain_shrinks (revoked : List (List UInt8)) (c : Client.Contact) :
    Shrinks c (Client.suspendForChain revoked c) := by
  unfold Client.suspendForChain
  split
  · refine ⟨rfl, rfl, fun hl => ?_⟩
    simp only [Client.Contact.live, Client.Contact.refusal] at hl
    split at hl <;> simp at hl
  · exact Shrinks.refl c

/-- And the D31 suspension. -/
theorem suspendNamed_shrinks (cs : List Client.Contact) (name why : String) :
    ShrinksAll cs (Client.suspendNamed cs name why) := by
  unfold Client.suspendNamed
  apply forall₂_shrinks_map
  intro c
  split
  · refine ⟨rfl, rfl, fun hl => ?_⟩
    simp only [Client.Contact.live, Client.Contact.refusal] at hl
    split at hl
    · simp at hl
    · cases hs : c.suspended <;> simp [hs] at hl
  · exact Shrinks.refl c

/-- **A revocation only stops keys being used** (`applyRevocation`). -/
theorem applyRevocation_shrinks {cs cs' : List Client.Contact} {sig : Signature} {said : List String}
    (h : Client.applyRevocation cs sig = .ok (cs', said)) : ShrinksAll cs cs' := by
  unfold Client.applyRevocation at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
      exact forall₂_shrinks_trans (forall₂_shrinks_map (revokeContact_shrinks sig) cs)
        (forall₂_shrinks_map (suspendForChain_shrinks _) _)
    · cases h
      exact forall₂_shrinks_map (revokeContact_shrinks sig) cs

/-- An invariant kept by each step of a fold in `Except` holds at its end. -/
theorem foldlM_except_inv {α β : Type} {F : α → β → Except String α} {P : α → Prop}
    (hF : ∀ a b a', P a → F a b = .ok a' → P a') :
    ∀ (l : List β) (a r : α), P a → l.foldlM F a = .ok r → P r
  | [], a, r, hP, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hP
  | b :: l, a, r, hP, h => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i a' ha'
      exact foldlM_except_inv hF l a' r (hF a b a' hP ha') h

/-- So do the revocations a key block carries (`applyKeyBlock`). -/
theorem applyKeyBlock_shrinks {cs cs' : List Client.Contact} {k : KeyBlock} {said : List String}
    (h : Client.applyKeyBlock cs k = .ok (cs', said)) : ShrinksAll cs cs' := by
  unfold Client.applyKeyBlock at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · refine foldlM_except_inv (P := fun acc : List Client.Contact × List String => ShrinksAll cs acc.1)
      ?_ _ (cs, []) (cs', said) (forall₂_shrinks_refl cs) h
    intro a b a' hP hFa
    cases hrev : Client.applyRevocation a.1 b with
    | error e => simp [hrev] at hFa
    | ok p =>
      simp only [hrev, pure, Except.pure, Except.ok.injEq] at hFa
      subst hFa
      exact forall₂_shrinks_trans hP (applyRevocation_shrinks hrev)

/-- **Shrinking is unpinning** (D45): contacts that only stopped keys being used are the run's
    pins after `unpin` steps for the fingerprints of the contacts no longer live. -/
theorem shrink_exec {l : List CEvent} {B : Fpr} {cs cs' : List Client.Contact}
    (h : Exec w l) (hB : w.honest B) (hi : Environment.contactsIntegrity w l B cs)
    (hs : ShrinksAll cs cs') :
    Exec w (unpinEvents B ((cs'.filter (!·.live)).map (·.fingerprint)) ++ l) ∧
      Environment.contactsIntegrity w (unpinEvents B ((cs'.filter (!·.live)).map (·.fingerprint)) ++ l) B cs' := by
  obtain ⟨hnm, hfp⟩ := forall₂_shrinks_map_eq hs
  have hwf : Client.ContactsWF cs' := ⟨hnm ▸ hi.1.1, hfp ▸ hi.1.2⟩
  refine ⟨exec_unpinEvents h hB _, integrity_unpins _ hi hwf ?_ ?_⟩
  · intro f hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hc, hl⟩ := List.mem_filter.mp hc
    rw [pinned_lookup_mem hwf.2 hc]
    simp only [Bool.not_eq_true'] at hl
    simp [hl]
  · intro f hf
    rw [pinned_lookup, pinned_lookup]
    clear hi hwf hnm hfp
    induction hs with
    | nil => rfl
    | @cons c c' cs cs' hc _ ih =>
      have ih' := ih fun hm => hf (by
        obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨x, by simp only [List.filter_cons]; split <;> simp_all, e⟩)
      rw [List.find?_cons, List.find?_cons]
      by_cases hl' : c'.live = true
      · obtain ⟨hl, hk⟩ := hc.2.2 hl'
        by_cases hfc : c'.fingerprint = f
        · have hfc' : c.fingerprint = f := hc.2.1 ▸ hfc
          simp [hl', hfc, hl, hfc', hk]
        · have hfc' : ¬ c.fingerprint = f := fun e => hfc (hc.2.1.trans e)
          have h1 : (c'.live && c'.fingerprint == f) = false := by simp [hfc]
          have h2 : (c.live && c.fingerprint == f) = false := by simp [hfc']
          simp only [h1, h2]
          exact ih'
      · by_cases hfc : c'.fingerprint = f
        · exact absurd (List.mem_map.mpr ⟨c', by simp [hl'], hfc⟩) hf
        · have hfc' : ¬ c.fingerprint = f := fun e => hfc (hc.2.1.trans e)
          have h1 : (c'.live && c'.fingerprint == f) = false := by simp [hfc]
          have h2 : (c.live && c.fingerprint == f) = false := by simp [hfc']
          simp only [h1, h2]
          exact ih'

/-! ## Adding and removing a contact -/

/-- What `addContact` adds. -/
theorem addContact_ok {cs cs' : List Client.Contact} {c : Client.Contact}
    (h : Client.addContact cs c = .ok cs') :
    cs' = cs ++ [c] ∧ c.name ∉ cs.map (·.name) ∧ c.fingerprint ∉ cs.map (·.fingerprint) := by
  unfold Client.addContact at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i hf
      cases h
      refine ⟨rfl, fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
        exact hn (List.any_eq_true.mpr ⟨x, hx, by simp [e]⟩)
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
        have := List.find?_eq_none.mp (by
          cases hfd : cs.find? (·.fingerprint == c.fingerprint) with
          | none => rfl
          | some y => exact absurd hfd (hf y)) x hx
        simp [e] at this

/-- The steps of `contact add` for key `B`: a `pin`, if the key is live. -/
def addEvents (B : Fpr) (c : Client.Contact) : List CEvent :=
  if c.live then [.pinned B c.fingerprint c.key] else []

theorem addEvents_about (B : Fpr) (c : Client.Contact) : ∀ ev ∈ addEvents B c, AboutKey B ev := by
  intro ev hev
  unfold addEvents at hev
  split at hev
  · simp only [List.mem_singleton] at hev; subst hev; rfl
  · cases hev

/-- **`contact add` is a `pin` step** (D45), for key `B`. -/
theorem addContact_exec_key {l : List CEvent} {B : Fpr} {cs cs' : List Client.Contact} {c : Client.Contact}
    (h : Exec w l) (hB : w.honest B) (hi : Environment.contactsIntegrity w l B cs)
    (ha : Client.addContact cs c = .ok cs') :
    Exec w (addEvents B c ++ l) ∧ Environment.contactsIntegrity w (addEvents B c ++ l) B cs' := by
  obtain ⟨rfl, hn, hf⟩ := addContact_ok ha
  have hwf : Client.ContactsWF (cs ++ [c]) :=
    ⟨by simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hi.1.1, by simp, by simpa using hn⟩,
     by simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hi.1.2, by simp, by simpa using hf⟩⟩
  have hcl : ∀ f, Contacts.lookup (Client.pinned (cs ++ [c])) f =
      if c.live ∧ c.fingerprint = f then some c.key else Contacts.lookup (Client.pinned cs) f := by
    intro f
    by_cases hcf : c.fingerprint = f
    · subst hcf
      rw [pinned_lookup_mem hwf.2 (by simp), pinned_lookup_none (cs := cs) fun x hx e => hf (List.mem_map.mpr ⟨x, hx, e⟩)]
      by_cases hl : c.live = true <;> simp [hl]
    · rw [pinned_lookup, pinned_lookup, List.find?_append]
      simp only [hcf, and_false, ↓reduceIte]
      cases hfd : cs.find? (fun c => c.live && c.fingerprint == f) with
      | some y => simp
      | none =>
        have : (c.live && c.fingerprint == f) = false := by simp [hcf]
        simp [this]
  unfold addEvents
  by_cases hl : c.live = true
  · simp only [hl, ↓reduceIte, List.cons_append, List.nil_append]
    refine ⟨Exec.pin h hB, hwf, fun f => ?_⟩
    rw [hcl]
    show _ = Contacts.lookup (CEvent.pinStep w (pinsOf w l) B (.pinned B c.fingerprint c.key)) f
    simp only [CEvent.pinStep, ↓reduceIte, Contacts.lookup_append, Contacts.lookup_filter_ne,
      Contacts.lookup_cons, Contacts.lookup_nil]
    by_cases hcf : c.fingerprint = f
    · subst hcf; simp [hl]
    · have : ¬ f = c.fingerprint := fun e => hcf e.symm
      simp [hcf, this, hi.2 f]
  · simp only [Bool.not_eq_true] at hl
    simp only [hl, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    refine ⟨h, hwf, fun f => ?_⟩
    rw [hcl]
    simp [hl, hi.2 f]

/-- What `removeContact` removes. -/
theorem removeContact_ok {cs cs' : List Client.Contact} {name : String}
    (h : Client.removeContact cs name = .ok cs') : cs' = cs.filter (·.name != name) := by
  unfold Client.removeContact at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h <;> rfl

theorem inj_of_nodup_map {α β : Type} {g : α → β} :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → g x = g y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxa | hxl <;> rcases List.mem_cons.mp hy with hya | hyl
    · exact hxa.trans hya.symm
    · subst hxa; exact absurd (e ▸ List.mem_map_of_mem hyl) h.1
    · subst hya; exact absurd (e.symm ▸ List.mem_map_of_mem hxl) h.1
    · exact inj_of_nodup_map h.2 hxl hyl e

theorem nodup_filter_map {α β : Type} {g : α → β} {p : α → Bool} :
    ∀ {l : List α}, (l.map g).Nodup → ((l.filter p).map g).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => h.1 (by
        obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, e⟩), nodup_filter_map h.2⟩
    · exact nodup_filter_map h.2

/-- **`contact remove` is `unpin` steps** (D45), for key `B`: one for the removed contact's
    fingerprint. -/
theorem removeContact_exec_key {l : List CEvent} {B : Fpr} {cs cs' : List Client.Contact} {name : String}
    (h : Exec w l) (hB : w.honest B) (hi : Environment.contactsIntegrity w l B cs)
    (hr : Client.removeContact cs name = .ok cs') :
    Exec w (unpinEvents B ((cs.filter (·.name == name)).map (·.fingerprint)) ++ l) ∧
      Environment.contactsIntegrity w (unpinEvents B ((cs.filter (·.name == name)).map (·.fingerprint)) ++ l) B cs' := by
  rw [removeContact_ok hr]
  have hwf : Client.ContactsWF (cs.filter (·.name != name)) := ⟨nodup_filter_map hi.1.1, nodup_filter_map hi.1.2⟩
  refine ⟨exec_unpinEvents h hB _, integrity_unpins _ hi hwf ?_ ?_⟩
  · intro f hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hc, hn⟩ := List.mem_filter.mp hc
    refine pinned_lookup_none fun x hx e => ?_
    obtain ⟨hx, hxn⟩ := List.mem_filter.mp hx
    have := inj_of_nodup_map hi.1.2 hx hc e
    subst this
    simp_all
  · intro f hf
    rw [pinned_lookup, pinned_lookup]
    congr 1
    clear hi hwf hr
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have ih' := ih fun hm => hf (by
        obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hx).1,
          (List.mem_filter.mp hx).2⟩, e⟩)
      by_cases hn : c.name = name
      · have hcf : c.fingerprint ≠ f := fun e => hf (List.mem_map.mpr ⟨c, by simp [hn], e⟩)
        have : (c.live && c.fingerprint == f) = false := by simp [hcf]
        simp [hn, this, ih']
      · simp [hn, List.find?_cons, ih']

/-! ## Rotations of contacts -/

/-- A notice from a key a contact moved away from only suspends, if anything (D31). -/
theorem formerNotice_shrinks {cs cs' : List Client.Contact} {c : Client.Contact} {f : Client.FormerKey}
    {notice : SignedMessage} {newKey : KeyBlock} {r : Rotation} {m : String}
    (h : Client.formerNotice cs c f notice newKey r = .conflict cs' m) : ShrinksAll cs cs' := by
  unfold Client.formerNotice at h
  split at h
  · split at h
    · split at h
      · cases h; exact suspendNamed_shrinks _ _ _
      · cases h; exact forall₂_shrinks_refl cs
    · cases h
  · cases h

/-- **A conflicting notice only stops keys being used** (`applyRotation`, D31). -/
theorem applyRotation_conflict_shrinks {cs cs' : List Client.Contact} {notice : SignedMessage}
    {text : String} {newKey : KeyBlock} {now : Nat} {m : String}
    (h : Client.applyRotation cs notice text newKey now = .ok (.conflict cs' m)) : ShrinksAll cs cs' := by
  unfold Client.applyRotation at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · simp only [Except.ok.injEq] at h
          exact formerNotice_shrinks h
        · cases h
      · cases h
    · repeat (first | (split at h <;> try cases h) | cases h | (simp only at h))

/-- What an applied rotation did (`applyRotation`): the contact `c` whose key it was, live, under
    which the notice verifies, moves to the new key, which no contact had. -/
theorem applyRotation_applied {cs cs' : List Client.Contact} {notice : SignedMessage} {text : String}
    {newKey : KeyBlock} {now : Nat} {m : String} {r : Rotation}
    (hr : Rotation.decode notice.literal.data = .ok r)
    (h : Client.applyRotation cs notice text newKey now = .ok (.applied cs' m)) :
    ∃ c c', c ∈ cs ∧ c.fingerprint = r.oldFpr ∧ c.live = true ∧
      (∃ r', verifyRotation c.key newKey notice = .ok r') ∧ (∀ x ∈ cs, x.fingerprint ≠ r.newFpr) ∧
      c'.name = c.name ∧ c'.fingerprint = r.newFpr ∧ c'.key = newKey ∧ c'.suspended = c.suspended ∧
      cs' = cs.map fun x => if x.name == c.name then c' else x := by
  unfold Client.applyRotation at h
  simp only [hr, bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        unfold Client.formerNotice at h
        repeat (first | (split at h <;> try cases h) | cases h)
      · cases h
    · cases h
  · rename_i c hc
    split at h
    · cases h
    · rename_i hrf
      cases hv : verifyRotation c.key newKey notice with
      | error e =>
        rw [show discard (verifyRotation c.key newKey notice) = (Except.error e : Except String Unit) by
          rw [hv]; rfl] at h
        cases h
      | ok r' =>
        rw [show discard (verifyRotation c.key newKey notice) = (Except.ok () : Except String Unit) by
          rw [hv]; rfl] at h
        simp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i hnew
            simp only [Except.ok.injEq, Client.RotationResult.applied.injEq] at h
            obtain ⟨rfl, -⟩ := h
            refine ⟨c, Client.Contact.mk c.name r.newFpr newKey (some r.oldFpr) (c.former ++ [⟨c.fingerprint, c.key, some text, c.rotatedFrom⟩]) c.suspended c.serverName,
              List.mem_of_find?_eq_some hc, ?_, ?_, ⟨r', hv⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
            · simpa using List.find?_some hc
            · cases hrc : c.refusal with
              | none => simp [Client.Contact.live, hrc]
              | some why => exact absurd hrc (hrf why)
            · intro x hx e
              cases hfd : cs.find? (·.fingerprint == r.newFpr) with
              | none => exact absurd (e ▸ List.find?_eq_none.mp hfd x hx) (by simp)
              | some y => exact hnew y hfd

/-- What `adopt` does to the pins of the key that adopts. -/
theorem pinsOf_adopted_lookup (l : List CEvent) (B A A' f : Fpr) :
    Contacts.lookup (pinsOf w (.adopted B A A' :: l) B) f =
      if f = A ∨ f = A' then Contacts.lookup (w.pin A') f else Contacts.lookup (pinsOf w l B) f := by
  show Contacts.lookup (CEvent.pinStep w (pinsOf w l) B (.adopted B A A')) f = _
  simp only [CEvent.pinStep, ↓reduceIte, Contacts.lookup_append]
  have hp : (fun p : Fpr × KeyBlock => p.1 != A && p.1 != A') = fun p => !(p.1 == A || p.1 == A') := by
    funext p; simp [bne, Bool.not_or]
  have key := Contacts.lookup_filter (pinsOf w l B) (fun g => g == A || g == A') f
  rw [hp, key]
  by_cases hf : f = A ∨ f = A'
  · have : (f == A || f == A') = true := by rcases hf with rfl | rfl <;> simp
    simp [this, hf]
  · have : (f == A || f == A') = false := by simp only [not_or] at hf; simp [hf.1, hf.2]
    simp only [this, Bool.false_eq_true, ↓reduceIte, hf]
    cases hl : Contacts.lookup (pinsOf w l B) f with
    | some k => rfl
    | none =>
      unfold World.pin
      split
      · simp only [not_or] at hf
        simp [Contacts.lookup_cons, Ne.symm hf.2]
      · rfl

/-- The steps of an applied rotation for key `B`: `adopt` the new key, then `unpin` it if it
    carries a revocation. -/
def rotationEvents (B : Fpr) (r : Rotation) (newKey : KeyBlock) : List CEvent :=
  (if (Client.revocationOf newKey).isNone then [] else [.unpinned B r.newFpr]) ++ [.adopted B r.oldFpr r.newFpr]

theorem rotationEvents_about (B : Fpr) (r : Rotation) (newKey : KeyBlock) :
    ∀ ev ∈ rotationEvents B r newKey, AboutKey B ev := by
  intro ev hev
  unfold rotationEvents at hev
  split at hev <;> simp only [List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at hev
  · subst hev; rfl
  · rcases hev with rfl | rfl <;> rfl

theorem map_replace_id {cs : List Client.Contact} {name : String} {c' : Client.Contact}
    (h : ∀ x ∈ cs, x.name ≠ name) : (cs.map fun x => if x.name == name then c' else x) = cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    have ha : (a.name == name) = false := by simp [h a (List.mem_cons_self ..)]
    simp only [List.map_cons, ha, Bool.false_eq_true, ↓reduceIte,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem nodup_map_replace {c c' : Client.Contact} :
    ∀ {cs : List Client.Contact}, (cs.map (·.name)).Nodup → (cs.map (·.fingerprint)).Nodup →
      (∀ x ∈ cs, x.fingerprint ≠ c'.fingerprint) →
      ((cs.map fun x => if x.name == c.name then c' else x).map (·.fingerprint)).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: cs, hn, hf, hnew => by
    rw [List.map_cons, List.nodup_cons] at hn hf
    have ih := nodup_map_replace (c := c) hn.2 hf.2 fun x hx => hnew x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    by_cases ha : a.name = c.name
    · have hid : (cs.map fun x => if x.name == c.name then c' else x) = cs :=
        map_replace_id fun x hx e => hn.1 (List.mem_map.mpr ⟨x, hx, e.trans ha.symm⟩)
      simp only [ha, beq_self_eq_true, ↓reduceIte, hid]
      intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      exact hnew x (List.mem_cons_of_mem _ hx) e
    · have : (a.name == c.name) = false := by simp [ha]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      intro hm
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      split at e
      · exact hnew a (List.mem_cons_self ..) e.symm
      · exact hf.1 (List.mem_map.mpr ⟨x, hx, e⟩)

/-- **An applied rotation is an `adopt` step** (D45), for key `B`: its premises are what
    `applyRotation` checks (the contact's key is live and pinned, and the notice verifies under it),
    and that the new key is a key of the deployment. If the new key carries a revocation, it is
    unpinned at once, as the client does not use it. -/
theorem applyRotation_exec_key {l : List CEvent} {B : Fpr} {cs cs' : List Client.Contact}
    {notice : SignedMessage} {text : String} {newKey : KeyBlock} {now : Nat} {m : String} {r : Rotation}
    (h : Exec w l) (hB : w.honest B) (hi : Environment.contactsIntegrity w l B cs)
    (hr : Rotation.decode notice.literal.data = .ok r)
    (ha : Client.applyRotation cs notice text newKey now = .ok (.applied cs' m))
    (hw : ∃ sk, w.secretKey r.newFpr = some sk ∧ sk.pub = newKey) :
    Exec w (rotationEvents B r newKey ++ l) ∧
      Environment.contactsIntegrity w (rotationEvents B r newKey ++ l) B cs' := by
  obtain ⟨c, c', hc, hcf, hcl, ⟨r', hv⟩, hnew, hn', hf', hk', hs', rfl⟩ := applyRotation_applied hr ha
  obtain ⟨sk, hsk, hpub⟩ := hw
  have hold : Contacts.lookup (pinsOf w l B) r.oldFpr = some c.key := by
    rw [← hi.2, ← hcf, pinned_lookup_mem hi.1.2 hc, hcl]; rfl
  have hne : r.newFpr ≠ r.oldFpr := fun e => hnew c hc (hcf.trans e.symm)
  have hadopt : Exec w (.adopted B r.oldFpr r.newFpr :: l) :=
    Exec.adopt h hB hold hsk hne (by rw [hpub]; exact hv)
  -- The new contacts.
  have hsus : c.suspended = none := by
    simp only [Client.Contact.live, Client.Contact.refusal, Option.isNone_iff_eq_none] at hcl
    split at hcl
    · cases hcl
    · exact hcl
  have hlive' : c'.live = (Client.revocationOf newKey).isNone := by
    simp only [Client.Contact.live, Client.Contact.refusal, hk', hs', hsus]
    split <;> simp_all
  have hwf : Client.ContactsWF (cs.map fun x => if x.name == c.name then c' else x) := by
    refine ⟨?_, nodup_map_replace hi.1.1 hi.1.2 fun x hx e => hnew x hx (e.trans hf')⟩
    have : ((cs.map fun x => if x.name == c.name then c' else x).map (·.name)) = cs.map (·.name) := by
      simp only [List.map_map]
      congr 1
      funext x
      simp only [Function.comp]
      split
      · rename_i hx; simpa [hn'] using (beq_iff_eq.mp hx).symm
      · rfl
    rw [this]; exact hi.1.1
  have hc'mem : c' ∈ cs.map fun x => if x.name == c.name then c' else x :=
    List.mem_map.mpr ⟨c, hc, by simp⟩
  have hclient : ∀ f, Contacts.lookup (Client.pinned (cs.map fun x => if x.name == c.name then c' else x)) f =
      if f = r.oldFpr then none
      else if f = r.newFpr then (if (Client.revocationOf newKey).isNone then some newKey else none)
      else Contacts.lookup (Client.pinned cs) f := by
    intro f
    by_cases ho : f = r.oldFpr
    · subst ho
      simp only [↓reduceIte]
      refine pinned_lookup_none fun x hx e => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split at e
      · exact hne (hf' ▸ e)
      · rename_i hyn
        have := inj_of_nodup_map hi.1.2 hy hc (e.trans hcf.symm)
        subst this
        simp at hyn
    · simp only [ho, ↓reduceIte]
      by_cases hnf : f = r.newFpr
      · subst hnf
        simp only [↓reduceIte]
        rw [← hf', pinned_lookup_mem hwf.2 hc'mem, hlive', hk']
      · simp only [hnf, ↓reduceIte]
        by_cases hx : ∃ x ∈ cs, x.fingerprint = f
        · obtain ⟨x, hx, rfl⟩ := hx
          have hxc : x.name ≠ c.name := fun e => ho (by
            have := inj_of_nodup_map hi.1.1 hx hc e
            subst this; exact hcf)
          have hxm : x ∈ cs.map fun y => if y.name == c.name then c' else y :=
            List.mem_map.mpr ⟨x, hx, by simp [hxc]⟩
          rw [pinned_lookup_mem hwf.2 hxm, pinned_lookup_mem hi.1.2 hx]
        · simp only [not_exists, not_and] at hx
          rw [pinned_lookup_none (cs := cs) hx]
          refine pinned_lookup_none fun y hy e => ?_
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          split at e
          · exact hnf (hf' ▸ e.symm)
          · exact hx z hz e
  unfold rotationEvents
  by_cases hrv : (Client.revocationOf newKey).isNone = true
  · simp only [hrv, ↓reduceIte, List.nil_append, List.singleton_append]
    refine ⟨hadopt, hwf, fun f => ?_⟩
    rw [hclient, pinsOf_adopted_lookup]
    by_cases ho : f = r.oldFpr
    · subst ho
      simp only [↓reduceIte, true_or]
      unfold World.pin; rw [hsk]; simp [Contacts.lookup_cons, hne]
    · by_cases hnf : f = r.newFpr
      · subst hnf
        simp only [ho, ↓reduceIte, or_true, hrv]
        unfold World.pin; rw [hsk]; simp [Contacts.lookup_cons, hpub]
      · simp only [ho, hnf, ↓reduceIte, or_self]
        exact hi.2 f
  · simp only [Bool.not_eq_true] at hrv
    simp only [hrv, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
    refine ⟨Exec.unpin hadopt hB, hwf, fun f => ?_⟩
    show _ = Contacts.lookup (CEvent.pinStep w (pinsOf w (.adopted B r.oldFpr r.newFpr :: l)) B
      (.unpinned B r.newFpr)) f
    simp only [CEvent.pinStep, ↓reduceIte, Contacts.lookup_filter_ne]
    rw [hclient, pinsOf_adopted_lookup]
    by_cases ho : f = r.oldFpr
    · subst ho
      simp only [↓reduceIte, Ne.symm hne, true_or]
      unfold World.pin; rw [hsk]; simp [Contacts.lookup_cons, hne]
    · by_cases hnf : f = r.newFpr
      · subst hnf; simp [ho, hrv]
      · simp only [ho, hnf, ↓reduceIte, or_self]
        exact hi.2 f

/-! ## A user's own rotation (D44) -/

/-- **A user's own rotation carries its contacts**: after `rotated B B'`, the new key's pins are
    the old key's, so the profile's contacts serve it as they are. -/
theorem rotate_contacts {l : List CEvent} {B B' : Fpr} {cs : List Client.Contact} (x : List UInt8)
    (hi : Environment.contactsIntegrity w l B cs) :
    Environment.contactsIntegrity w (.wire x :: .rotated B B' :: l) B' cs :=
  ⟨hi.1, fun f => by
    show _ = Contacts.lookup (CEvent.pinStep w (pinsOf w (.rotated B B' :: l)) B' (.wire x)) f
    simp only [CEvent.pinStep]
    show _ = Contacts.lookup (CEvent.pinStep w (pinsOf w l) B' (.rotated B B')) f
    simp only [CEvent.pinStep, ↓reduceIte]
    exact hi.2 f⟩

/-- The other keys keep their pins. -/
theorem rotate_contacts_other {l : List CEvent} {B B' B'' : Fpr} {cs : List Client.Contact}
    (x : List UInt8) (hne : B'' ≠ B') (hi : Environment.contactsIntegrity w l B'' cs) :
    Environment.contactsIntegrity w (.wire x :: .rotated B B' :: l) B'' cs :=
  ⟨hi.1, fun f => by
    show _ = Contacts.lookup (CEvent.pinStep w (pinsOf w (.rotated B B' :: l)) B'' (.wire x)) f
    simp only [CEvent.pinStep]
    show _ = Contacts.lookup (CEvent.pinStep w (pinsOf w l) B'' (.rotated B B')) f
    simp only [CEvent.pinStep, Ne.symm hne, ↓reduceIte]
    exact hi.2 f⟩

/-! ## Every key of a profile -/

/-- **`contact add` and `contact fetch`, for a profile** (D45): a `pin` step for each of its keys. -/
theorem addContact_exec {keys : List Fpr} {l : List CEvent} {cs cs' : List Client.Contact}
    {c : Client.Contact} (hnd : keys.Nodup) (hh : ∀ B ∈ keys, w.honest B) (h : Exec w l)
    (hi : ∀ B ∈ keys, Environment.contactsIntegrity w l B cs) (ha : Client.addContact cs c = .ok cs') :
    Exec w (forKeys (fun B => addEvents B c) keys ++ l) ∧
      ∀ B ∈ keys, Environment.contactsIntegrity w (forKeys (fun B => addEvents B c) keys ++ l) B cs' :=
  forKeys_exec (fun B => addEvents_about B c)
    (fun _ _ hB hx hiB => addContact_exec_key hx hB hiB ha) keys l hnd hh h hi

/-- **`contact remove`, for a profile** (D45): `unpin` steps for each of its keys. -/
theorem removeContact_exec {keys : List Fpr} {l : List CEvent} {cs cs' : List Client.Contact}
    {name : String} (hnd : keys.Nodup) (hh : ∀ B ∈ keys, w.honest B) (h : Exec w l)
    (hi : ∀ B ∈ keys, Environment.contactsIntegrity w l B cs) (hr : Client.removeContact cs name = .ok cs') :
    Exec w (forKeys (fun B => unpinEvents B ((cs.filter (·.name == name)).map (·.fingerprint))) keys ++ l) ∧
      ∀ B ∈ keys, Environment.contactsIntegrity
        (w := w) (forKeys (fun B => unpinEvents B ((cs.filter (·.name == name)).map (·.fingerprint))) keys ++ l) B cs' :=
  forKeys_exec (fun B => unpinEvents_about B _)
    (fun _ _ hB hx hiB => removeContact_exec_key hx hB hiB hr) keys l hnd hh h hi

/-- **A revocation, a key block's revocations, or a suspension, for a profile** (D45): `unpin`
    steps for each of its keys (`applyRevocation_shrinks`, `applyKeyBlock_shrinks`,
    `applyRotation_conflict_shrinks`). -/
theorem shrink_exec_keys {keys : List Fpr} {l : List CEvent} {cs cs' : List Client.Contact}
    (hnd : keys.Nodup) (hh : ∀ B ∈ keys, w.honest B) (h : Exec w l)
    (hi : ∀ B ∈ keys, Environment.contactsIntegrity w l B cs) (hs : ShrinksAll cs cs') :
    Exec w (forKeys (fun B => unpinEvents B ((cs'.filter (!·.live)).map (·.fingerprint))) keys ++ l) ∧
      ∀ B ∈ keys, Environment.contactsIntegrity
        (w := w) (forKeys (fun B => unpinEvents B ((cs'.filter (!·.live)).map (·.fingerprint))) keys ++ l) B cs' :=
  forKeys_exec (fun B => unpinEvents_about B _)
    (fun _ _ hB hx hiB => shrink_exec hx hB hiB hs) keys l hnd hh h hi

/-- **An applied rotation, for a profile** (D45): an `adopt` step for each of its keys. -/
theorem applyRotation_exec {keys : List Fpr} {l : List CEvent} {cs cs' : List Client.Contact}
    {notice : SignedMessage} {text : String} {newKey : KeyBlock} {now : Nat} {m : String} {r : Rotation}
    (hnd : keys.Nodup) (hh : ∀ B ∈ keys, w.honest B) (h : Exec w l)
    (hi : ∀ B ∈ keys, Environment.contactsIntegrity w l B cs)
    (hr : Rotation.decode notice.literal.data = .ok r)
    (ha : Client.applyRotation cs notice text newKey now = .ok (.applied cs' m))
    (hw : ∃ sk, w.secretKey r.newFpr = some sk ∧ sk.pub = newKey) :
    Exec w (forKeys (fun B => rotationEvents B r newKey) keys ++ l) ∧
      ∀ B ∈ keys, Environment.contactsIntegrity w (forKeys (fun B => rotationEvents B r newKey) keys ++ l) B cs' :=
  forKeys_exec (fun B => rotationEvents_about B r newKey)
    (fun _ _ hB hx hiB => applyRotation_exec_key hx hB hiB hr ha hw) keys l hnd hh h hi

end LeanChat.Security
