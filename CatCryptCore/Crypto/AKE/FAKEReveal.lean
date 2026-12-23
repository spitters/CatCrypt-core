/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCFAKENotice
public import CatCryptCore.Crypto.UCLoopbackTrace

/-!
# The ideal key exchange with a reveal port

`F_AKER` is `F_AKE` with a third port beside the adversary port, the reveal port, which has three
events. `revealState sid pid` applies `impStep`: a fresh session without a key becomes
`compromised`, so that later key deliveries to it use the adversary key; the answer is an
acknowledgement, and the secret state of the session is supplied by the simulator. `revealKey sid
pid` answers the key delivered to the session, if any, and keeps the state. `revealNewKey sid pid
k` is `revealState` followed by `newKey` with the adversary key `k`, in one activation. The state
is `St K`; the functionality records no reveals.

`F_AKE`, `F_AKEN` and the events `AEv` are not changed. On the ports of `F_AKE` the steps of
the variant are the steps of `F_AKE`, so a simulator over `F_AKE` runs over the variant at
distance `0` (`MultiHybrid.liftRev_withSub_realizes`).

## Main definitions

* `REv K`, `ROut`, `revSys`: the reveal port.
* `F_AKERImpK`, `F_AKER`: the functionality with the reveal port.
* `F_AKENRImpK`: the variant with the notice log of `F_AKEN`.
* `MultiHybrid.liftSub`, `MultiHybrid.liftRev`: a simulator over `F_AKE` as a simulator over the
  variant.

## Main results

* `F_AKERImpK_step_hon`, `F_AKERImpK_step_adv`, `F_AKERImpK_step_revealState`,
  `F_AKERImpK_step_revealKey`, `F_AKERImpK_step_revealNewKey`: the steps on the three ports.
* `revealNewKey_key`: `revealNewKey` gives a session without a key that has not completed the
  adversary key and the status `compromised`.
* `F_AKENRImpK_step_hon`, `F_AKENRImpK_step_inr`, `F_AKENRImpK_step_log`: the steps of the
  variant with the log.
* `opaque_keViewR`, `F_AKERImpK_opaque`, `F_AKER_opaque`, `F_AKENRImpK_opaque`: opacity.
* `revSys_pureNF`, `F_AKERImpK_isPure`, `F_AKENRImpK_isPure`: the steps with uniform keys do
  not touch the heap.
* `advRevSys_outcome`: a step of the adversary and reveal ports keeps the notices and the
  sessions that have a record.
* `MultiHybrid.liftRev_withSub_realizes`: a simulator over `F_AKE` and its lift are at distance
  `0`.
* `MultiHybrid.Opaque.liftRev`, `RealizesSim.toReveal`: the lift of an opaque simulator is opaque,
  and a realization behind a simulator over `F_AKE` is a realization behind its lift, with the
  same bound.
* `F_AKERImpK_step_toKE`: with the predicate that holds nowhere, the steps of the variant on the
  events other than `revealKey` and `revealNewKey` are the steps of `F_AKEImpK` with the predicate
  that holds
  everywhere, on the relabelled event.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Relational
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure pureNF_sample PureNF.map)
open PubView (eqView)
open FAKE
open scoped ENNReal

namespace FAKE

/-- Events of the reveal port, over the key type `K`. -/
inductive REv (K : Type) where
  /-- Reveal the secret state of the session of `pid` in `sid`: a fresh session without a
  key is marked compromised. -/
  | revealState (sid : SessionId) (pid : PartyId)
  /-- Reveal the key delivered to the session of `pid` in `sid`, if any. -/
  | revealKey (sid : SessionId) (pid : PartyId)
  /-- Reveal the secret state of the session of `pid` in `sid` and deliver it the key `k`:
  `revealState` followed by `newKey` with the adversary key `k`. -/
  | revealNewKey (sid : SessionId) (pid : PartyId) (k : K)

/-- Answers of the reveal port. -/
inductive ROut (K : Type) where
  /-- Acknowledgement. -/
  | ack
  /-- The key delivered to a session, if any. -/
  | key (o : Option K)

variable {K : Type}

/-- **The reveal port** on the state of `F_AKE`: `revealState` applies `impStep`, and
`revealKey` reads the key of the session, and `revealNewKey` applies `impStep` and then `newKeyStep`
with the key `k` as adversary key and as fresh sample. -/
noncomputable def revSys : Sys (St K) (REv K) (ROut K) where
  init := initSt
  step t
    | .revealState sid pid => SPComp.pure (impStep t (sid, pid), .ack)
    | .revealKey sid pid => SPComp.pure (t, .key (keyOf t (sid, pid)))
    | .revealNewKey sid pid k =>
      SPComp.pure (newKeyStep (impStep t (sid, pid)) (sid, pid) k k, .ack)

/-- The events of `F_AKE` as events of the variant. -/
def revEv : HEv ⊕ AEv K → HEv ⊕ (AEv K ⊕ REv K) := Sum.map id Sum.inl

/-- The answers of `F_AKE` as answers of the variant. -/
def revOut : HOut K ⊕ AOut → HOut K ⊕ (AOut ⊕ ROut K) := Sum.map id Sum.inl

/-- The answers of the variant read as answers of `F_AKE`: an answer of the reveal port reads
as an acknowledgement. -/
def revProj : HOut K ⊕ (AOut ⊕ ROut K) → HOut K ⊕ AOut :=
  Sum.map id (Sum.elim id fun _ => AOut.ack)

@[simp] theorem revProj_revOut (o : HOut K ⊕ AOut) : revProj (revOut o) = o := by
  cases o with
  | inl => rfl
  | inr => rfl

end FAKE

/-- **The ideal key exchange with a reveal port**, an impersonation predicate and a fresh-key
kernel: the ports of `F_AKEImpK` and the reveal port beside the adversary port, over one state. -/
noncomputable def F_AKERImpK {K : Type} (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool := false) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ REv K)) (HOut K ⊕ (AOut ⊕ ROut K)) :=
  Sys.ofPorts honSys (Sys.ofPorts (advSysImp imp unlinked fresh) revSys)

/-- **The ideal authenticated key exchange with a reveal port**: `F_AKERImpK` with the
predicate that holds nowhere and the kernel that ignores the proposal. -/
noncomputable def F_AKER {K : Type} (keySample : SPComp K) (unlinked : Bool := false) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ REv K)) (HOut K ⊕ (AOut ⊕ ROut K)) :=
  F_AKERImpK (fun _ => keySample) (fun _ => false) unlinked

/-- **The ideal key exchange with a reveal port and a notice log** beside the adversary and
reveal ports. -/
noncomputable def F_AKENRImpK {K : Type} (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool := false) :
    Sys (St K) (HEv ⊕ ((AEv K ⊕ REv K) ⊕ Unit)) (HOut K ⊕ ((AOut ⊕ ROut K) ⊕ List Notice)) :=
  Sys.withLog honSys (Sys.ofPorts (advSysImp imp unlinked fresh) revSys) St.notices

section Steps

variable {K : Type}

/-- A step of `F_AKERImpK` on the honest port is the step of `F_AKEImpK`. -/
theorem F_AKERImpK_step_hon (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (h : HEv) :
    (F_AKERImpK fresh imp unlinked).step t (.inl h) =
      SPComp.map (fun q => (q.1, revOut q.2)) ((F_AKEImpK fresh imp unlinked).step t (.inl h)) := by
  simp [F_AKERImpK, F_AKEImpK, revOut, Sys.ofPorts, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

/-- A step of `F_AKERImpK` on the adversary port is the step of `F_AKEImpK`. -/
theorem F_AKERImpK_step_adv (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (a : AEv K) :
    (F_AKERImpK fresh imp unlinked).step t (.inr (.inl a)) =
      SPComp.map (fun q => (q.1, revOut q.2)) ((F_AKEImpK fresh imp unlinked).step t (.inr a)) := by
  simp [F_AKERImpK, F_AKEImpK, revOut, Sys.ofPorts, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

/-- On the events of `F_AKE` the step of `F_AKERImpK` is the step of `F_AKEImpK`, with the
answer embedded. -/
theorem F_AKERImpK_step_revEv (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (e : HEv ⊕ AEv K) :
    (F_AKERImpK fresh imp unlinked).step t (revEv e) =
      SPComp.map (fun q => (q.1, revOut q.2)) ((F_AKEImpK fresh imp unlinked).step t e) := by
  cases e with
  | inl h => exact F_AKERImpK_step_hon fresh imp unlinked t h
  | inr a => exact F_AKERImpK_step_adv fresh imp unlinked t a

/-- `revealState` applies `impStep` and answers an acknowledgement. -/
theorem F_AKERImpK_step_revealState (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool) (t : St K) (sid : SessionId) (pid : PartyId) :
    (F_AKERImpK fresh imp unlinked).step t (.inr (.inr (.revealState sid pid))) =
      SPComp.pure (impStep t (sid, pid), .inr (.inr .ack)) := by
  simp [F_AKERImpK, revSys, Sys.ofPorts, SPComp.map, SPComp.pure_bind]

/-- `revealKey` answers the delivered key and keeps the state. -/
theorem F_AKERImpK_step_revealKey (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool) (t : St K) (sid : SessionId) (pid : PartyId) :
    (F_AKERImpK fresh imp unlinked).step t (.inr (.inr (.revealKey sid pid))) =
      SPComp.pure (t, .inr (.inr (.key (keyOf t (sid, pid))))) := by
  simp [F_AKERImpK, revSys, Sys.ofPorts, SPComp.map, SPComp.pure_bind]

/-- `revealNewKey` applies `impStep`, then `newKeyStep` with the key `k` as adversary key and as
fresh sample, and answers an acknowledgement. -/
theorem F_AKERImpK_step_revealNewKey (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool) (t : St K) (sid : SessionId) (pid : PartyId) (k : K) :
    (F_AKERImpK fresh imp unlinked).step t (.inr (.inr (.revealNewKey sid pid k))) =
      SPComp.pure (newKeyStep (impStep t (sid, pid)) (sid, pid) k k, .inr (.inr .ack)) := by
  simp [F_AKERImpK, revSys, Sys.ofPorts, SPComp.map, SPComp.pure_bind]

/-- A step of `F_AKER` on the honest port is the step of `F_AKE`. -/
theorem F_AKER_step_hon (keySample : SPComp K) (unlinked : Bool) (t : St K) (h : HEv) :
    (F_AKER keySample unlinked).step t (.inl h) =
      SPComp.map (fun q => (q.1, revOut q.2)) ((F_AKE keySample unlinked).step t (.inl h)) :=
  F_AKERImpK_step_hon _ _ _ t h

/-- A step of `F_AKER` on the adversary port is the step of `F_AKE`. -/
theorem F_AKER_step_adv (keySample : SPComp K) (unlinked : Bool) (t : St K) (a : AEv K) :
    (F_AKER keySample unlinked).step t (.inr (.inl a)) =
      SPComp.map (fun q => (q.1, revOut q.2)) ((F_AKE keySample unlinked).step t (.inr a)) :=
  F_AKERImpK_step_adv _ _ _ t a

/-- On the events of `F_AKE` the step of `F_AKER` is the step of `F_AKE`. -/
theorem F_AKER_step_revEv (keySample : SPComp K) (unlinked : Bool) (t : St K)
    (e : HEv ⊕ AEv K) :
    (F_AKER keySample unlinked).step t (revEv e) =
      SPComp.map (fun q => (q.1, revOut q.2)) ((F_AKE keySample unlinked).step t e) :=
  F_AKERImpK_step_revEv _ _ _ t e

/-- `revealState` in `F_AKER`. -/
theorem F_AKER_step_revealState (keySample : SPComp K) (unlinked : Bool) (t : St K)
    (sid : SessionId) (pid : PartyId) :
    (F_AKER keySample unlinked).step t (.inr (.inr (.revealState sid pid))) =
      SPComp.pure (impStep t (sid, pid), .inr (.inr .ack)) :=
  F_AKERImpK_step_revealState _ _ _ t sid pid

/-- `revealKey` in `F_AKER`. -/
theorem F_AKER_step_revealKey (keySample : SPComp K) (unlinked : Bool) (t : St K)
    (sid : SessionId) (pid : PartyId) :
    (F_AKER keySample unlinked).step t (.inr (.inr (.revealKey sid pid))) =
      SPComp.pure (t, .inr (.inr (.key (keyOf t (sid, pid))))) :=
  F_AKERImpK_step_revealKey _ _ _ t sid pid

/-- `revealNewKey` in `F_AKER`. -/
theorem F_AKER_step_revealNewKey (keySample : SPComp K) (unlinked : Bool) (t : St K)
    (sid : SessionId) (pid : PartyId) (k : K) :
    (F_AKER keySample unlinked).step t (.inr (.inr (.revealNewKey sid pid k))) =
      SPComp.pure (newKeyStep (impStep t (sid, pid)) (sid, pid) k k, .inr (.inr .ack)) :=
  F_AKERImpK_step_revealNewKey _ _ _ t sid pid k

/-- A step of `F_AKENRImpK` on the honest port is the step of `F_AKERImpK`. -/
theorem F_AKENRImpK_step_hon (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (h : HEv) :
    (F_AKENRImpK fresh imp unlinked).step t (.inl h) =
      SPComp.map (fun q => (q.1, Sum.map id Sum.inl q.2))
        ((F_AKERImpK fresh imp unlinked).step t (.inl h)) := by
  simp [F_AKENRImpK, F_AKERImpK, Sys.withLog, Sys.ofPorts, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

/-- A step of `F_AKENRImpK` on the adversary and reveal ports is the step of `F_AKERImpK`. -/
theorem F_AKENRImpK_step_inr (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (e : AEv K ⊕ REv K) :
    (F_AKENRImpK fresh imp unlinked).step t (.inr (.inl e)) =
      SPComp.map (fun q => (q.1, Sum.map id Sum.inl q.2))
        ((F_AKERImpK fresh imp unlinked).step t (.inr e)) := by
  simp [F_AKENRImpK, F_AKERImpK, Sys.withLog, Sys.ofPorts, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

/-- The log port of `F_AKENRImpK` returns the notices and keeps the state. -/
theorem F_AKENRImpK_step_log (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) :
    (F_AKENRImpK fresh imp unlinked).step t (.inr (.inr ())) =
      SPComp.pure (t, .inr (.inr t.notices)) :=
  Sys.withLog_step_log _ _ _ t

end Steps

/-! ## Opacity -/

/-- A system on the interface of the variant is opaque for `keHonView.sum eqView`: the view is
the equality on events and relates more outputs than the equality. -/
theorem opaque_keViewR {K τ E' O' : Type} (X : Sys τ (HEv ⊕ E') (HOut K ⊕ O')) :
    X.Opaque (keHonView.sum eqView) :=
  (Sys.opaque_eqView X).mono
    (fun e e' h => by
      cases h with
      | inl h => exact congrArg Sum.inl h
      | inr h => exact congrArg Sum.inr h)
    (fun o o' h => by
      subst h
      cases o
      · exact Sum.LiftRel.inl trivial
      · exact Sum.LiftRel.inr rfl)

/-- **Opacity of `F_AKERImpK`**. -/
theorem F_AKERImpK_opaque {K : Type} (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool) : (F_AKERImpK fresh imp unlinked).Opaque (keHonView.sum eqView) :=
  opaque_keViewR _

/-- **Opacity of `F_AKER`**. -/
theorem F_AKER_opaque {K : Type} (keySample : SPComp K) (unlinked : Bool) :
    (F_AKER keySample unlinked).Opaque (keHonView.sum eqView) :=
  opaque_keViewR _

/-- **Opacity of `F_AKENRImpK`**. -/
theorem F_AKENRImpK_opaque {K : Type} (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool) : (F_AKENRImpK fresh imp unlinked).Opaque (keHonView.sum eqView) :=
  opaque_keViewR _

/-! ## Heap independence -/

section Pure

variable {K : Type}

/-- The steps of the reveal port neither touch the heap nor fail. -/
theorem revSys_pureNF (t : St K) (e : REv K) : PureNF (revSys.step t e) := by
  cases e <;> exact pureNF_pure _

/-- The steps of the adversary and reveal ports with uniform keys neither touch the heap nor
fail. -/
theorem advRevSys_pureNF [Fintype K] [Nonempty K] (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (e : AEv K ⊕ REv K) :
    PureNF ((Sys.ofPorts (advSysImp imp unlinked fun _ => SPComp.sample K) revSys).step t e) := by
  rcases e with a | r
  · rw [Sys.ofPorts_step_inl]
    exact (advSysImp_pureNF imp unlinked t a).map _
  · rw [Sys.ofPorts_step_inr]
    exact (revSys_pureNF t r).map _

/-- The steps of `F_AKERImpK` with uniform keys do not touch the heap. -/
theorem F_AKERImpK_isPure [Fintype K] [Nonempty K] (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (e : HEv ⊕ (AEv K ⊕ REv K)) :
    SPComp.IsPure ((F_AKERImpK (fun _ => SPComp.sample K) imp unlinked).step t e) :=
  Sys.ofPorts_isPure (fun _ _ => SPComp.pure_isPure _)
    (fun t e => (advRevSys_pureNF imp unlinked t e).1) t e

/-- The steps of `F_AKENRImpK` with uniform keys do not touch the heap. -/
theorem F_AKENRImpK_isPure [Fintype K] [Nonempty K] (imp : Rec K → Bool) (unlinked : Bool)
    (t : St K) (e : HEv ⊕ ((AEv K ⊕ REv K) ⊕ Unit)) :
    SPComp.IsPure ((F_AKENRImpK (fun _ => SPComp.sample K) imp unlinked).step t e) :=
  Sys.withLog_isPure _ (fun _ _ => SPComp.pure_isPure _)
    (fun t e => (advRevSys_pureNF imp unlinked t e).1) t e

end Pure

/-! ## Outcomes -/

section Outcome

variable {K : Type}

/-- `impStep` keeps the notices and the sessions that have a record. -/
theorem impStep_outcome (t : St K) (x : Inst) :
    (impStep t x).notices = t.notices ∧ ∀ y, ((impStep t x).recs y).isSome = (t.recs y).isSome := by
  unfold impStep
  split
  · next r hr =>
    split
    · refine ⟨rfl, fun y => ?_⟩
      by_cases hy : y = x
      · subst hy; simp [setRec, hr]
      · simp [setRec, Function.update_of_ne hy]
    · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩

/-- `newKeyStep` keeps the notices and the sessions that have a record. -/
theorem newKeyStep_outcome (t : St K) (x : Inst) (k kf : K) :
    (newKeyStep t x k kf).notices = t.notices ∧
      ∀ y, ((newKeyStep t x k kf).recs y).isSome = (t.recs y).isSome := by
  unfold newKeyStep
  split
  · next r hr =>
    split
    · refine ⟨rfl, fun y => ?_⟩
      by_cases hy : y = x
      · subst hy; simp [setRec, hr]
      · simp [setRec, Function.update_of_ne hy]
    · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩

/-- A step of the reveal port keeps the notices and the sessions that have a record. -/
theorem revSys_outcome (t : St K) (e : REv K) (q : St K × ROut K)
    (hq : IsOutcome (revSys.step t e) q) :
    q.1.notices = t.notices ∧ ∀ x, (q.1.recs x).isSome = (t.recs x).isSome := by
  cases e with
  | revealState sid pid =>
    obtain rfl := isOutcome_pure hq
    exact impStep_outcome t (sid, pid)
  | revealKey sid pid =>
    obtain rfl := isOutcome_pure hq
    exact ⟨rfl, fun _ => rfl⟩
  | revealNewKey sid pid k =>
    obtain rfl := isOutcome_pure hq
    obtain ⟨h1, h2⟩ := impStep_outcome t (sid, pid)
    obtain ⟨h3, h4⟩ := newKeyStep_outcome (impStep t (sid, pid)) (sid, pid) k k
    exact ⟨h3.trans h1, fun x => (h4 x).trans (h2 x)⟩

/-- **The outcome lemma of the adversary and reveal ports**: a step keeps the notices and the
sessions that have a record. -/
theorem advRevSys_outcome (imp : Rec K → Bool) (unlinked : Bool) (fresh : K → SPComp K)
    (t : St K) (e : AEv K ⊕ REv K) (q : St K × (AOut ⊕ ROut K))
    (hq : IsOutcome ((Sys.ofPorts (advSysImp imp unlinked fresh) revSys).step t e) q) :
    q.1.notices = t.notices ∧ ∀ x, (q.1.recs x).isSome = (t.recs x).isSome := by
  rcases e with a | r
  · rw [Sys.ofPorts_step_inl] at hq
    obtain ⟨p, hp, rfl⟩ := isOutcome_map_iff.mp hq
    exact advSysImp_outcome imp unlinked fresh t a p hp
  · rw [Sys.ofPorts_step_inr] at hq
    obtain ⟨p, hp, rfl⟩ := isOutcome_map_iff.mp hq
    exact revSys_outcome t r p hp

end Outcome

/-! ## Keys of `revealNewKey` -/

section Keys

variable {K : Type}

/-- `impStep` marks a session without a key that has not completed as compromised. -/
theorem impStep_recs {t : St K} {x : Inst} {r : Rec K} (hr : t.recs x = some r)
    (hk : r.key = none) (hs : r.status ≠ .completed) :
    (impStep t x).recs x = some { r with status := .compromised } := by
  unfold impStep
  rw [hr]
  cases r with
  | mk peer role status key =>
    cases status <;> simp_all [setRec]

/-- **The key of `revealNewKey`**: a session without a key that has not completed receives the
adversary key and the status `compromised`. -/
theorem revealNewKey_key {t : St K} {x : Inst} {r : Rec K} (k : K) (hr : t.recs x = some r)
    (hk : r.key = none) (hs : r.status ≠ .completed) :
    (newKeyStep (impStep t x) x k k).recs x =
      some { r with key := some k, status := .compromised } := by
  have h := impStep_recs hr hk hs
  have he : Exposed (impStep t x) x { r with status := .compromised } :=
    Or.inr (Or.inr rfl)
  simp [newKeyStep, h, hk, setRec, newKeyVal]
  exact ⟨he, fun h' => absurd he h'⟩

end Keys

/-! ## Simulators over `F_AKE` as simulators over the variant -/

/-- A coupling of `c₁` and `c₂` gives a coupling of their images under `f₁` and `f₂`. -/
private theorem rHoare_map_pair {α β γ δ : Type} {Φ : RPre} {c₁ : SPComp α} {c₂ : SPComp β}
    {f₁ : α → γ} {f₂ : β → δ} {Ψ : RPost α β} {Θ : RPost γ δ} (h : rHoare Φ c₁ c₂ Ψ)
    (hf : ∀ a h₁ b h₂, Ψ a h₁ b h₂ → Θ (f₁ a) h₁ (f₂ b) h₂) :
    rHoare Φ (SPComp.map f₁ c₁) (SPComp.map f₂ c₂) Θ :=
  rHoare_bind h fun a b => rHoare_ret fun h₁ h₂ hΨ => hf a h₁ b h₂ hΨ

namespace MultiHybrid

variable {σ τ E O EG OG EG' OG' : Type}

/-- The simulator `π` calling a subroutine with more events: its calls are embedded by `ι` and
the answers are read by `κ`. -/
noncomputable def liftSub (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG) :
    MultiHybrid σ E O EG' OG' where
  init := π.init
  fuel := π.fuel
  start s e := SPComp.map (fun p => (p.1, Sum.map ι id p.2)) (π.start s e)
  resume s o := SPComp.map (fun p => (p.1, Sum.map ι id p.2)) (π.resume s (κ o))
  finish s o := π.finish s (κ o)
  start_noFail s e :=
    Assumptions.SPComp.bind_noFail (π.start_noFail s e) fun _ => SPComp.pure_noFail _
  resume_noFail s o :=
    Assumptions.SPComp.bind_noFail (π.resume_noFail s (κ o)) fun _ => SPComp.pure_noFail _
  finish_noFail s o := π.finish_noFail s (κ o)

theorem liftSub_start (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG) (s : σ)
    (e : E) : (π.liftSub ι κ).start s e =
      SPComp.map (fun p => (p.1, Sum.map ι id p.2)) (π.start s e) := rfl

theorem liftSub_resume (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG) (s : σ)
    (o : OG') : (π.liftSub ι κ).resume s o =
      SPComp.map (fun p => (p.1, Sum.map ι id p.2)) (π.resume s (κ o)) := rfl

theorem liftSub_finish (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG) (s : σ)
    (o : OG') : (π.liftSub ι κ).finish s o = π.finish s (κ o) := rfl

theorem liftSub_fuel (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG) :
    (π.liftSub ι κ).fuel = π.fuel := rfl

/-- The rest of an activation of the lifted simulator over `X'` is that of `π` over `X`, when
the steps of `X'` on the embedded events are those of `X` with the answer embedded by `emb`,
which `κ` inverts. -/
theorem drive_liftSub (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG)
    {X : Sys τ EG OG} {X' : Sys τ EG' OG'} (emb : OG → OG') (hκ : ∀ o, κ (emb o) = o)
    (hX : ∀ t g, X'.step t (ι g) = SPComp.map (fun q => (q.1, emb q.2)) (X.step t g)) :
    ∀ (n : ℕ) (s : σ) (d : EG ⊕ O) (t : τ),
      (π.liftSub ι κ).drive X' n s (Sum.map ι id d) t = π.drive X n s d t := by
  intro n
  induction n with
  | zero =>
    rintro s (g | o) t
    · simp only [Sum.map_inl, drive, hX, liftSub_finish, hκ, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind]
    · simp only [Sum.map_inr, drive, id]
  | succ n ih =>
    rintro s (g | o) t
    · simp only [Sum.map_inl, drive, hX, liftSub_resume, hκ, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind, ih]
    · simp only [Sum.map_inr, drive, id]

/-- A step of the lifted simulator over `X'` is the step of `π` over `X`. -/
theorem liftSub_withSub_step (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG)
    {X : Sys τ EG OG} {X' : Sys τ EG' OG'} (emb : OG → OG') (hκ : ∀ o, κ (emb o) = o)
    (hX : ∀ t g, X'.step t (ι g) = SPComp.map (fun q => (q.1, emb q.2)) (X.step t g))
    (t : σ × τ) (e : E) :
    ((π.liftSub ι κ).withSub X').step t e = (π.withSub X).step t e := by
  simp only [withSub, liftSub_start, liftSub_fuel, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind, drive_liftSub π ι κ emb hκ hX]

/-- **A simulator and its lift are at distance `0`**, in both directions. -/
theorem liftSub_withSub_realizes (π : MultiHybrid σ E O EG OG) (ι : EG → EG') (κ : OG' → OG)
    {X : Sys τ EG OG} {X' : Sys τ EG' OG'} (emb : OG → OG') (hκ : ∀ o, κ (emb o) = o)
    (hX : ∀ t g, X'.step t (ι g) = SPComp.map (fun q => (q.1, emb q.2)) (X.step t g))
    (hinit : X'.init = X.init) :
    Realizes (π.withSub X) ((π.liftSub ι κ).withSub X') (fun _ _ => 0) ∧
      Realizes ((π.liftSub ι κ).withSub X') (π.withSub X) (fun _ _ => 0) := by
  have h : Sys.StepMapOn (π.withSub X) ((π.liftSub ι κ).withSub X') (fun _ => True) id :=
    { init_inv := trivial
      init_map := by simp [withSub, liftSub, hinit]
      pres := fun _ _ _ _ _ => trivial
      step := fun t e _ => by
        rw [liftSub_withSub_step π ι κ emb hκ hX]
        simp [SPComp.map] }
  have h' : Sys.StepMapOn ((π.liftSub ι κ).withSub X') (π.withSub X) (fun _ => True) id :=
    { init_inv := trivial
      init_map := by simp [withSub, liftSub, hinit]
      pres := fun _ _ _ _ _ => trivial
      step := fun t e _ => by
        rw [liftSub_withSub_step π ι κ emb hκ hX]
        simp [SPComp.map] }
  exact ⟨h.realizes, h'.realizes⟩

/-- A simulator that is opaque from the subroutine view `W` is opaque from a view `W'` of the
wider subroutine interface that relates the embedded events and whose answers, read by `κ`,
are related by `W`. -/
theorem Opaque.liftSub {π : MultiHybrid σ E O EG OG} {V : PubView E O} {W : PubView EG OG}
    {W' : PubView EG' OG'} (h : π.Opaque V W) (ι : EG → EG') (κ : OG' → OG)
    (hev : ∀ g g', W.ev g g' → W'.ev (ι g) (ι g'))
    (hout : ∀ o o', W'.out o o' → W.out (κ o) (κ o')) : (π.liftSub ι κ).Opaque V W' := by
  obtain ⟨R, hR⟩ := h
  have hstep : ∀ d d' : EG ⊕ O, V.StepRel W d d' →
      V.StepRel W' (Sum.map ι id d) (Sum.map ι id d') := by
    intro d d' hd
    rcases d with g | o <;> rcases d' with g' | o'
    · exact hev _ _ hd
    · exact hd.elim
    · exact hd.elim
    · exact hd
  refine ⟨R, hR.init, ?_, ?_, ?_⟩
  · intro s s' e e' hs he
    rw [liftSub_start, liftSub_start]
    exact rHoare_map_pair (hR.start s s' e e' hs he) fun r _ r' _ hr =>
      ⟨hr.1, hr.2.1, hstep _ _ hr.2.2⟩
  · intro s s' o o' hs ho
    rw [liftSub_resume, liftSub_resume]
    exact rHoare_map_pair (hR.resume s s' _ _ hs (hout o o' ho)) fun r _ r' _ hr =>
      ⟨hr.1, hr.2.1, hstep _ _ hr.2.2⟩
  · intro s s' o o' hs ho
    rw [liftSub_finish, liftSub_finish]
    exact hR.finish s s' _ _ hs (hout o o' ho)

/-- A simulator over `F_AKE` as a simulator over the variant: it calls the ports of `F_AKE`
and never the reveal port. -/
noncomputable def liftRev {K : Type} (π : MultiHybrid σ E O (HEv ⊕ AEv K) (HOut K ⊕ AOut)) :
    MultiHybrid σ E O (HEv ⊕ (AEv K ⊕ REv K)) (HOut K ⊕ (AOut ⊕ ROut K)) :=
  π.liftSub revEv revProj

/-- **A simulator over `F_AKE` and its lift over the variant are at distance `0`**: the
relation of the two functionalities is a step equality on the ports of `F_AKE`. -/
theorem liftRev_withSub_realizes {K : Type} (π : MultiHybrid σ E O (HEv ⊕ AEv K) (HOut K ⊕ AOut))
    (fresh : K → SPComp K) (imp : Rec K → Bool) (unlinked : Bool) :
    Realizes (π.withSub (F_AKEImpK fresh imp unlinked))
        (π.liftRev.withSub (F_AKERImpK fresh imp unlinked)) (fun _ _ => 0) ∧
      Realizes (π.liftRev.withSub (F_AKERImpK fresh imp unlinked))
        (π.withSub (F_AKEImpK fresh imp unlinked)) (fun _ _ => 0) :=
  liftSub_withSub_realizes π revEv revProj revOut revProj_revOut
    (F_AKERImpK_step_revEv fresh imp unlinked) rfl

/-- **An opaque simulator over `F_AKE` lifts to an opaque simulator over the variant.** -/
theorem Opaque.liftRev {K : Type} {π : MultiHybrid σ E O (HEv ⊕ AEv K) (HOut K ⊕ AOut)}
    {V : PubView E O} (h : π.Opaque V (keHonView.sum eqView)) :
    π.liftRev.Opaque V (keHonView.sum eqView) :=
  h.liftSub revEv revProj
    (fun g g' hg => by
      cases hg with
      | inl h => exact Sum.LiftRel.inl h
      | inr h => exact Sum.LiftRel.inr (congrArg Sum.inl h))
    (fun o o' ho => by
      cases ho with
      | inl h => exact Sum.LiftRel.inl h
      | inr h => exact Sum.LiftRel.inr (congrArg _ h))

end MultiHybrid

/-- **A realization behind a simulator over `F_AKE` is a realization behind its lift over the
variant**, with the same bound. -/
theorem RealizesSim.toReveal {K σ τ E O : Type}
    {V : PubView E O} {R : Sys τ E O} {π : MultiHybrid σ E O (HEv ⊕ AEv K) (HOut K ⊕ AOut)}
    (hπ : π.Opaque V (keHonView.sum eqView)) (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool) {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    (h : RealizesSim R (F_AKEImpK fresh imp unlinked) (Simulator.ofMultiHybrid π hπ) b) :
    RealizesSim R (F_AKERImpK fresh imp unlinked)
      (Simulator.ofMultiHybrid π.liftRev hπ.liftRev) b := by
  have h' := Realizes.trans h (MultiHybrid.liftRev_withSub_realizes π fresh imp unlinked).1
  change Realizes R (π.liftRev.withSub (F_AKERImpK fresh imp unlinked)) b
  simpa using h'



/-! ## Relation to the unauthenticated functionality -/

section ToKE

variable {K : Type}

/-- The events of the variant as events of `F_KE`, where they have one: `revealState` is
`impersonate`, `impersonate` of the variant is `idle`, and `revealKey` and `revealNewKey` have no
event. -/
def revToKE : HEv ⊕ (AEv K ⊕ REv K) → Option (HEv ⊕ AEv K)
  | .inl h => some (.inl h)
  | .inr (.inl (.impersonate _ _)) => some (.inr .idle)
  | .inr (.inl a) => some (.inr a)
  | .inr (.inr (.revealState sid pid)) => some (.inr (.impersonate sid pid))
  | .inr (.inr (.revealKey _ _)) => none
  | .inr (.inr (.revealNewKey _ _ _)) => none

/-- **The variant at the predicate that holds nowhere, against `F_KE`**: on the events that
`revToKE` relabels, the step of `F_AKERImpK` is the step of `F_AKEImpK` with the predicate that
holds everywhere. A simulator over the variant that never calls `revealKey` is thus a simulator
over the unauthenticated functionality. -/
theorem F_AKERImpK_step_toKE (fresh : K → SPComp K) (unlinked : Bool) (t : St K)
    (e : HEv ⊕ (AEv K ⊕ REv K)) (e' : HEv ⊕ AEv K) (he : revToKE e = some e') :
    SPComp.map (fun q => (q.1, revProj q.2))
        ((F_AKERImpK fresh (fun _ => false) unlinked).step t e) =
      (F_AKEImpK fresh (fun _ => true) unlinked).step t e' := by
  rcases e with h | a | r
  · obtain rfl : e' = .inl h := by simpa [revToKE] using he.symm
    rw [F_AKERImpK_step_hon]
    simp [F_AKEImpK, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, revProj_revOut]
  · cases a with
    | impersonate sid pid =>
      obtain rfl : e' = .inr .idle := by simpa [revToKE] using he.symm
      simp [F_AKERImpK, F_AKEImpK, advSysImp, Sys.ofPorts, SPComp.map, SPComp.pure_bind, revProj]
    | _ =>
      obtain rfl := Option.some.inj he
      rw [F_AKERImpK_step_adv]
      simp [F_AKEImpK, advSysImp, impStepOf, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
        revProj_revOut]
  · cases r with
    | revealState sid pid =>
      obtain rfl : e' = .inr (.impersonate sid pid) := by simpa [revToKE] using he.symm
      rw [F_AKERImpK_step_revealState]
      simp [F_AKEImpK, advSysImp, Sys.ofPorts, SPComp.map, SPComp.pure_bind, revProj]
    | revealKey sid pid => simp [revToKE] at he
    | revealNewKey sid pid k => simp [revToKE] at he

end ToKE

end CatCrypt.Crypto.UCTransparent
