/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCLogPort
public import CatCryptCore.Crypto.AKE.FAKESys
public import CatCryptCore.Crypto.PAKE.CPaceSquare
public import CatCryptCore.Crypto.UCFeedbackLaws

/-!
# The ideal key exchange with a notice log on the adversary port

`F_AKEN` is `F_AKE` with a log port: the adversary reads the notices of all sessions started so
far. The event `poll` of `F_AKE` returns one notice per call; the log port returns all notices
in one call. The log carries what `poll` shows: no key and no status.

## Main results

* `F_AKENImpK`, `F_AKEN`: the functionality with a notice log.
* `F_AKEN_step_inl`, `F_AKEN_step_adv`, `F_AKEN_step_notices`: on the ports of `F_AKE` the
  steps are those of `F_AKE`, and the log port returns the notices.
* `F_AKEN_isPure`: with uniform keys the steps are heap-independent.
* `advSysImp_outcome`: an adversary step keeps the notices and the sessions that have a record.
* `addSession_recs_isSome`: the sessions that have a record after the start of a session.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure pureNF_sample PureNF.map)
open FAKE

/-- **The ideal key exchange with a notice log**: `F_AKEImpK` with a log port beside the
adversary port, which returns the notices of all sessions started so far (Canetti and Krawczyk,
Eurocrypt 2002, `F_KE`: the functionality sends the notice of each new session to the
adversary; here the notices are read in one batch at the next activation of the adversary). -/
noncomputable def F_AKENImpK {K : Type} (fresh : K → SPComp K) (imp : Rec K → Bool)
    (unlinked : Bool := false) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut K ⊕ (AOut ⊕ List Notice)) :=
  Sys.withLog honSys (advSysImp imp unlinked fresh) St.notices

/-- **The ideal authenticated key exchange with a notice log.** -/
noncomputable def F_AKEN {K : Type} (keySample : SPComp K) (unlinked : Bool := false) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut K ⊕ (AOut ⊕ List Notice)) :=
  F_AKENImpK (fun _ => keySample) (fun _ => false) unlinked

/-- Unfolding lemma of `F_AKEN`: the log port returns the notices and keeps the state. -/
theorem F_AKEN_step_notices {K : Type} (keySample : SPComp K) (unlinked : Bool) (t : St K) :
    (F_AKEN keySample unlinked).step t (.inr (.inr ())) =
      SPComp.pure (t, .inr (.inr t.notices)) :=
  Sys.withLog_step_log _ _ _ t

/-- A step of `F_AKEN` on the honest port is the step of `F_AKE`. -/
theorem F_AKEN_step_inl {K : Type} (keySample : SPComp K) (unlinked : Bool) (t : St K)
    (h : HEv) :
    (F_AKEN keySample unlinked).step t (.inl h) =
      SPComp.map (fun q => (q.1, Sum.map id Sum.inl q.2))
        ((F_AKE keySample unlinked).step t (.inl h)) := by
  simp [F_AKEN, F_AKENImpK, Sys.withLog, F_AKE, F_AKEImp, F_AKEImpK, Sys.ofPorts, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]

/-- A step of `F_AKEN` on an adversary event of `F_AKE` is the step of `F_AKE`. -/
theorem F_AKEN_step_adv {K : Type} (keySample : SPComp K) (unlinked : Bool) (t : St K)
    (a : AEv K) :
    (F_AKEN keySample unlinked).step t (.inr (.inl a)) =
      SPComp.map (fun q => (q.1, Sum.map id Sum.inl q.2))
        ((F_AKE keySample unlinked).step t (.inr a)) := by
  simp [F_AKEN, F_AKENImpK, Sys.withLog, F_AKE, F_AKEImp, F_AKEImpK, Sys.ofPorts, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]

/-- The steps of the adversary port with uniform keys neither touch the heap nor fail. -/
theorem advSysImp_pureNF {K : Type} [Fintype K] [Nonempty K] (imp : Rec K → Bool)
    (unlinked : Bool) (t : St K) (a : AEv K) :
    PureNF ((advSysImp imp unlinked fun _ => SPComp.sample K).step t a) := by
  simp only [advSysImp]
  cases a <;> first
    | exact pureNF_pure _
    | exact (pureNF_sample K).map _

/-- The steps of `F_AKEN` with uniform keys do not touch the heap. -/
theorem F_AKEN_isPure {K : Type} [Fintype K] [Nonempty K] (unlinked : Bool) (t : St K)
    (e : HEv ⊕ (AEv K ⊕ Unit)) :
    SPComp.IsPure ((F_AKEN (SPComp.sample K) unlinked).step t e) :=
  Sys.withLog_isPure _ (fun _ _ => SPComp.pure_isPure _) (fun t a => (advSysImp_pureNF _ _ t a).1)
    t e

/-- The sessions with a record after the start of a session. -/
theorem addSession_recs_isSome {K : Type} (t : St K) (x y : Inst) (peer : PartyId)
    (role : Role) :
    ((addSession t x peer role).recs y).isSome = ((t.recs y).isSome || decide (y = x)) := by
  unfold addSession
  by_cases hy : y = x
  · subst hy; cases h : (t.recs y).isSome <;> simp [h]
  · split <;> simp [hy]

/-- A step of the adversary port keeps the notices and the sessions that have a record. -/
theorem advSysImp_outcome {K : Type} (imp : Rec K → Bool) (unlinked : Bool)
    (fresh : K → SPComp K) (t : St K) (a : AEv K) (q : St K × AOut)
    (hq : IsOutcome ((advSysImp imp unlinked fresh).step t a) q) :
    q.1.notices = t.notices ∧ ∀ x, (q.1.recs x).isSome = (t.recs x).isSome := by
  have hset : ∀ (x : Inst) (r r' : Rec K), t.recs x = some r →
      (setRec t x r').notices = t.notices ∧
        ∀ y, ((setRec t x r').recs y).isSome = (t.recs y).isSome := by
    intro x r r' hr
    refine ⟨rfl, fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; simp [setRec, hr]
    · simp [setRec, Function.update_of_ne hy]
  have hnk : ∀ (x : Inst) (k kf : K), (newKeyStep t x k kf).notices = t.notices ∧
      ∀ y, ((newKeyStep t x k kf).recs y).isSome = (t.recs y).isSome := by
    intro x k kf
    unfold newKeyStep
    split
    · split
      · exact hset _ _ _ ‹_›
      · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
  have hnf : ∀ (x : Inst) (k kf : K), (newKeyFreshStep t x k kf).notices = t.notices ∧
      ∀ y, ((newKeyFreshStep t x k kf).recs y).isSome = (t.recs y).isSome := by
    intro x k kf
    unfold newKeyFreshStep
    split
    · split
      · exact hset _ _ _ ‹_›
      · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
  simp only [advSysImp] at hq
  cases a with
  | idle => obtain rfl := isOutcome_pure hq; exact ⟨rfl, fun _ => rfl⟩
  | poll =>
    obtain rfl := isOutcome_pure hq
    unfold pollStep
    split <;> exact ⟨rfl, fun _ => rfl⟩
  | corrupt pid => obtain rfl := isOutcome_pure hq; exact ⟨rfl, fun _ => rfl⟩
  | impersonate sid pid =>
    obtain rfl := isOutcome_pure hq
    change (impStepOf imp t (sid, pid)).notices = t.notices ∧
      ∀ x, ((impStepOf imp t (sid, pid)).recs x).isSome = (t.recs x).isSome
    unfold impStepOf impStep
    repeat' split
    all_goals first
      | exact ⟨rfl, fun _ => rfl⟩
      | exact hset _ _ _ ‹_›
  | newKey sid pid k =>
    obtain ⟨kf, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact hnk _ _ _
  | newKeyUnlinked sid pid k =>
    obtain ⟨kf, -, rfl⟩ := isOutcome_map_iff.mp hq
    cases unlinked
    · exact hnk _ _ _
    · exact hnf _ _ _

end CatCrypt.Crypto.UCTransparent
