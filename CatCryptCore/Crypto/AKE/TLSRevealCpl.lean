/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSRevealSigned

/-!
# The TLS 1.3 handshake with an early state reveal, the coupling hop

The filtered game with a reveal `filtGameRK lazyKDF A` and the simulated game with a reveal
`simGameR A` of `TLSReveal` agree up to the bad event of `TLSSquareGDH`, read on the components
of `TLSSquare`: `KeyHit`, a query of the key-derivation table of the simulator's copy at an
external stage input of a session whose key the functionality chose.

**The simulated world as distributions.** `simOR_core`: a step of the simulated world with a
reveal is the start `simCoreR` of the simulator followed by at most one call of the functionality
with the reveal port, given by `fStepDR`. On an event of `TLSSquare` other than a completion the
step is the step `simO` of `TLSSquareGDH`, lifted (`simOR_embE`).

**The coupling.** `CplR` is the coupling invariant `Cpl` of `TLSSquareGDH` on the components of
`TLSSquare`, and the equality of the state of rule E in both worlds. A reveal is answered by rule E
in both worlds on states with the same shared components and the same record shapes
(`revealOf_congr`). A tainted completion has the result of an exposed completion: by
`revealNewKey_key` the functionality gives the session the key of the copy with the status
`compromised`, so `cpl_exp` applies.

## Main definitions

* `fStepDR`, `simOR`, `simInitR`: the simulated world with a reveal as distributions.
* `KeyHitR`, `TBadR`, `badProbR`: the bad event with a reveal.
* `CplR`: the coupling invariant with a reveal.

## Main results

* `simOR_core`, `simOR_embE`, `simOR_reveal`: the steps of the simulated world with a reveal.
* `revealOf_congr`: rule E reads the shared components and the record shapes.
* `step_coupledR`: a step of the two worlds from coupled states reaches `KeyHitR` or gives equal
  answers and coupled states.
* `filtR_advantage_le_badGameR`: the advantage between the filtered and the simulated game with a
  reveal is at most `badProbR`.
* `badProbR_le`, `collProbR_le`: the bad event splits into `keyProbR` and the collision, and the
  collision is paid by `tlsCollBound S n` (a reveal draws no share).
* `tlsRev_realizesSim_keyColl`: the square with a reveal up to the term `keyProbR`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSRevealCpl

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut subView)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareGDH
open CatCrypt.Crypto.AKE.TLSSquareSigned (filtO)
open CatCrypt.Crypto.AKE.TLSReveal
open CatCrypt.Crypto.AKE.TLSRevealSigned
open CatCrypt.Crypto.OracleGameUpToBad
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open scoped ENNReal

/-! ## The functionality with the reveal port as distributions -/

section FStep

variable {K : Type}

/-- A step of `F_AKERImpK … srvImp true` with the fresh key `kf`: the step `fStepD` of
`F_AKEImp` on its ports, and the reveal port. -/
def fStepDR (t : St K) (g : RFEv K) (kf : K) : St K × RFOut K :=
  match g with
  | .inl h => ((fStepD t (.inl h) kf).1, revOut (fStepD t (.inl h) kf).2)
  | .inr (.inl a) => ((fStepD t (.inr a) kf).1, revOut (fStepD t (.inr a) kf).2)
  | .inr (.inr (.revealState sid pid)) => (impStep t (sid, pid), .inr (.inr .ack))
  | .inr (.inr (.revealKey sid pid)) => (t, .inr (.inr (.key (keyOf t (sid, pid)))))
  | .inr (.inr (.revealNewKey sid pid k)) =>
    (newKeyStep (impStep t (sid, pid)) (sid, pid) k k, .inr (.inr .ack))

/-- The call of `F_AKE` as a call of the functionality with the reveal port. -/
def revEvF : FEv K → RFEv K := revEv

/-- On a call of `F_AKE` the step `fStepDR` is `fStepD`, with the answer embedded. -/
theorem fStepDR_revEv (t : St K) (g : FEv K) (kf : K) :
    fStepDR t (revEv g) kf = ((fStepD t g kf).1, revOut (fStepD t g kf).2) := by
  rcases g with h | a <;> rfl

/-- A step of `F_AKERImpK … srvImp true` with uniform keys is the lift of the image of a uniform
key under `fStepDR`. -/
theorem fImpR_step_eq [Fintype K] [Nonempty K] (t : St K) (g : RFEv K) :
    (F_AKERImpK (fun _ => SPComp.sample K) srvImp true).step t g =
      liftPMF ((PMF.uniformFintype K).map (fStepDR t g)) := by
  rcases g with h | a | r
  · rw [F_AKERImpK_step_hon]
    change SPComp.map _ ((F_AKEImp (SPComp.sample K) srvImp true).step t (.inl h)) = _
    rw [fImp_step_eq, map_liftPMF, PMF.map_comp]
    rfl
  · rw [F_AKERImpK_step_adv]
    change SPComp.map _ ((F_AKEImp (SPComp.sample K) srvImp true).step t (.inr a)) = _
    rw [fImp_step_eq, map_liftPMF, PMF.map_comp]
    rfl
  · cases r with
    | revealState sid pid =>
      rw [F_AKERImpK_step_revealState, liftPMF_pure]
      exact congrArg liftPMF (PMF.map_const _ _).symm
    | revealKey sid pid =>
      rw [F_AKERImpK_step_revealKey, liftPMF_pure]
      exact congrArg liftPMF (PMF.map_const _ _).symm
    | revealNewKey sid pid k =>
      rw [F_AKERImpK_step_revealNewKey, liftPMF_pure]
      exact congrArg liftPMF (PMF.map_const _ _).symm

end FStep

/-! ## The simulated world with a reveal as distributions -/

section SimP

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The oracle of the simulated game with a reveal, at its state type. -/
noncomputable def simOR (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec))
    (e : TROEv W Tr Sig Sec) :
    PMF (TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) :=
  (simGameR A).oracle () t e

/-- The initial state of the simulated game with a reveal. -/
noncomputable def simInitR : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec) :=
  (simGameR A).init

/-- The start of the simulator with a reveal as a distribution. -/
noncomputable def simStartPR (s : TRSimSt S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec) :
    PMF (TRSimSt S W Tr VK SK Sig Sec × TRDec S W VK SK Sig Sec) :=
  (simCoreR A s e).map fun q => (q.1, liftDecR q.2)

/-- **The oracle of the simulated game with a reveal** as a step of the simulator over the
functionality, given by distributions. -/
theorem simOR_eq (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec) :
    simOR A t e = (withSubP (simStartPR A)
      (fun t g => (PMF.uniformFintype (TKey Sec)).map (fStepDR t g))
      (fun s o => PMF.pure (simResetR s, .inr (fwdOutR s.1.2.2 o)))
      (fun s o => PMF.pure (simResetR s, fwdOutR s.1.2.2 o)) 0 t e).map Prod.swap := by
  have hstep := withSub_step_eq_liftPMF (tlsRevSimProt A)
    (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true) (simStartPR A)
    (fun t g => (PMF.uniformFintype (TKey Sec)).map (fStepDR t g))
    (fun s o => PMF.pure (simResetR s, .inr (fwdOutR s.1.2.2 o)))
    (fun s o => PMF.pure (simResetR s, fwdOutR s.1.2.2 o))
    (fun s e => by simp only [tlsRevSimProt, simStartR, simStartPR]; rw [map_liftPMF])
    fImpR_step_eq (fun _ _ => liftPMF_pure _) (fun _ _ => liftPMF_pure _) t e
  change (simWorldR_pureNF A t e).pmf.map Prod.swap = _
  rw [X3DHSquareHops.pmf_eq_of_eq_liftPMF (simWorldR_pureNF A t e) hstep]
  rfl

/-- **The oracle of the simulated game with a reveal** as the start of the simulator followed by
at most one call of the functionality. -/
theorem simOR_core (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec) :
    simOR A t e = (simCoreR A t.1 e).bind fun q => match q.2 with
      | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
          (fwdOutR q.1.1.2.2 (fStepDR t.2 g kf).2, (simResetR q.1, (fStepDR t.2 g kf).1))
      | .inr o => PMF.pure (.inr o, (q.1, t.2)) := by
  rw [simOR_eq]
  simp only [withSubP, simStartPR, PMF.map_bind, PMF.bind_map]
  congr 1
  funext q
  rcases q with ⟨s', g | o⟩
  · simp only [Function.comp_apply, liftDecR, driveP, PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    rfl
  · simp only [Function.comp_apply, liftDecR, driveP, PMF.pure_map]
    rfl

/-- The completions of `TLSSquare`: `cliRecv` and `srvFin`. -/
def isCompl : TOEv W Tr Sig Sec → Bool
  | .inl _ => false
  | .inr .idle => false
  | .inr .poll => false
  | .inr (.pub _) => false
  | .inr (.corrupt _) => false
  | .inr (.hello _ _) => false
  | .inr (.srvRecv _ _ _) => false
  | .inr (.cliRecv _ _ _ _ _) => true
  | .inr (.srvFin _ _ _) => true
  | .inr (.kdf _) => false

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- Off the completions, the start of the simulator with a reveal is `simCore`, with the record
of the received share. -/
theorem simCoreR_embE [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec]
    [Fintype Sec] [Nonempty Sec] [Inhabited Sec] (s : TRSimSt S W Tr VK SK Sig Sec)
    (e : TOEv W Tr Sig Sec) (he : isCompl e = false) :
    simCoreR A s (embE e) =
      (simCore A s.1 e).map fun q => ((q.1, updE s.1.1 q.1.1 s.2 e), liftF q.2) := by
  rcases e with h | a
  · rfl
  · cases a <;> first | rfl | simp [isCompl] at he

/-- The answer and next state of the simulated world of `TLSSquareGDH` lifted to the world with a
reveal. -/
def liftS (ts : TSimSt S W Tr VK SK Sig Sec) (xs : XSt W) (e : TOEv W Tr Sig Sec)
    (y : TOOut W VK SK Sig Sec × (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) :
    TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) :=
  (embO y.1, ((y.2.1, updE ts.1 y.2.1.1 xs e), y.2.2))

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The answer of the simulator to an answer of `F_AKE` embedded in the variant. -/
theorem fwdOutR_revOut (ph : Option (TOut W VK SK Sig Sec)) (o : FOut (TKey Sec)) :
    fwdOutR (S := S) ph (revOut o) = embO (fwdOut .ack ph o) := by
  simp only [fwdOutR, revProj_revOut, embO]

/-- **Off the completions, the simulated world with a reveal is the simulated world of
`TLSSquareGDH`**, lifted by `liftS`. -/
theorem simOR_embE (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (he : isCompl e = false) :
    simOR A t (embE e) = (simO A (t.1.1, t.2) e).map (liftS t.1.1 t.1.2 e) := by
  rw [simOR_core, simCoreR_embE A t.1 e he, simO_core, PMF.bind_map, PMF.map_bind]
  congr 1
  funext q
  rcases q with ⟨q1, g | o⟩
  · simp only [Function.comp_apply, PMF.map_comp]
    have hg : liftF (S := S) (.inl g : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) = .inl (revEv g) := by
      rcases g with h | a <;> rfl
    rw [hg]
    dsimp only
    congr 1
    funext kf
    simp only [Function.comp_apply, fStepDR_revEv, fwdOutR_revOut, liftS, simResetR, simReset]
  · simp only [Function.comp_apply, PMF.pure_map]
    rfl

/-- **A reveal in the simulated world** is answered by rule E on the copy, without a call. -/
theorem simOR_reveal (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (sid : SessionId)
    (pid : PartyId) :
    simOR A t (.inr (.inr (.reveal sid pid))) =
      PMF.pure (.inr (.inr (revealStep A t.1.1.1 t.1.2 (sid, pid)).1),
        (((t.1.1.1, t.1.1.2.1, none), (revealStep A t.1.1.1 t.1.2 (sid, pid)).2), t.2)) := by
  rw [simOR_core]
  simp only [simCoreR, PMF.pure_bind]

end SimP

/-! ## The bad event and the coupling invariant with a reveal -/

section Rel

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- **A query at the key of a fresh session**, with a reveal: `KeyHit` on the components of
`TLSSquare`. -/
def KeyHitR (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) : Prop :=
  KeyHit A (t.1.1, t.2)

/-- **The bad event of the simulated world with a reveal**: `TBad` on the components of
`TLSSquare`, at the event read in `TLSSquare`. -/
def TBadR (s : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) : Prop :=
  TBad A (s.1.1, s.2) (projE e) (projO x.1, (x.2.1.1, x.2.2))

open Classical in
/-- **The probability of the bad event with a reveal.** -/
noncomputable def badProbR
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (TBadR A) (simOR A)) B (simInitR A, false)).toOuterMeasure
    {y | y.2.2 = true}

/-- **The coupling invariant with a reveal**: `Cpl` on the components of `TLSSquare`, and the
same state of rule E in both worlds. -/
structure CplR (s : TRXSt S W Tr VK SK Sec) (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) :
    Prop where
  /-- The coupling of `TLSSquareGDH` on the components of `TLSSquare`. -/
  cpl : Cpl A s.1 (t.1.1, t.2)
  /-- The states of rule E agree. -/
  xeq : s.2 = t.1.2

/-- The initial states are coupled. -/
theorem cplR_init : CplR A (tInitK lazyKDF, xInit) (simInitR A) :=
  ⟨cpl_init A, rfl⟩

omit [Fintype S] [Nonempty S] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- **Rule E reads the shared components and the shapes of the records.** -/
theorem revealOf_congr {T : Type} {s s' : TRStT S W Tr VK SK Sec T} (heph : s.eph = s'.eph)
    (hsrv : s.srv = s'.srv) (hnot : s.st.notices = s'.st.notices)
    (hrs : ∀ x, (s.st.recs x).map shp = (s'.st.recs x).map shp) (xs : XSt W) (w : Inst) :
    revealOf A s xs w = revealOf A s' xs w := by
  have hcs : ∀ {K : Type} (z : Inst) (r : Rec K), cshare A s z r = cshare A s' z r := by
    intro K z r
    simp only [cshare, shareOf, heph]
  have hK : KeyedShare A s = KeyedShare A s' := by
    funext X
    simp only [KeyedShare, hnot]
    congr 1
    funext n
    have h := hrs (n.sid, n.pid)
    cases h1 : s.st.recs (n.sid, n.pid) <;> cases h2 : s'.st.recs (n.sid, n.pid) <;>
      simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, shp,
        Prod.mk.injEq] at h ⊢
    obtain ⟨hp, hr, hk⟩ := h
    simp only [cshare, clientOf, shareOf, hp, hr, hk, heph]
  have h := hrs w
  unfold revealOf
  cases h1 : s.st.recs w <;> cases h2 : s'.st.recs w <;>
    simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, shp,
      Prod.mk.injEq] at h ⊢
  · rename_i r r'
    obtain ⟨hp, hr, hk⟩ := h
    simp only [cshare, clientOf, shareOf, hp, hr, hk, heph, hsrv, hK]

/-- **A reveal from coupled states**: the same answer and coupled states. -/
theorem coupled_reveal (s : TRXSt S W Tr VK SK Sec)
    (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (h : CplR A s t) (sid : SessionId)
    (pid : PartyId) :
    Coupled (filtOR A s (.inr (.inr (.reveal sid pid))))
      (simOR A t (.inr (.inr (.reveal sid pid))))
      fun z₁ z₂ => KeyHitR A z₂.2 ∨ (z₁.1 = z₂.1 ∧ CplR A z₁.2 z₂.2) := by
  obtain ⟨hlt, heph, hsrv, hlog, hcor, hnot, hcur⟩ := comm_eq h.cpl.com
  have hR : revealOf A s.1 s.2 (sid, pid) = revealOf A t.1.1.1 t.1.2 (sid, pid) := by
    rw [h.xeq]
    exact revealOf_congr A heph hsrv hnot h.cpl.rsc _ _
  have hS : revealStep A s.1 s.2 (sid, pid) = revealStep A t.1.1.1 t.1.2 (sid, pid) := by
    unfold revealStep
    rw [hR, h.xeq]
  rw [filtOR_reveal, simOR_reveal, hS]
  exact coupled_pure (Or.inr ⟨rfl, cpl_reset A h.cpl, rfl⟩)

/-- **An event of `TLSSquare` other than a completion, from coupled states**: the coupling of
`TLSSquareGDH`, lifted. -/
theorem coupled_embE (s : TRXSt S W Tr VK SK Sec)
    (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (h : CplR A s t) (e : TOEv W Tr Sig Sec)
    (he : isCompl e = false)
    (hc : Coupled (filtO A s.1 e) (simO A (t.1.1, t.2) e)
      fun z₁ z₂ => KeyHit A z₂.2 ∨ (z₁.1 = z₂.1 ∧ Cpl A z₁.2 z₂.2)) :
    Coupled (filtOR A s (embE e)) (simOR A t (embE e))
      fun z₁ z₂ => KeyHitR A z₂.2 ∨ (z₁.1 = z₂.1 ∧ CplR A z₁.2 z₂.2) := by
  rw [filtOR_embE, simOR_embE A t e he]
  refine coupled_map _ _ (hc.mono ?_)
  rintro a b (hk | ⟨he1, hc1⟩)
  · exact Or.inl hk
  · refine Or.inr ⟨by simp only [liftX, liftS, he1], hc1, ?_⟩
    obtain ⟨-, -, hsrv, -⟩ := comm_eq h.cpl.com
    obtain ⟨-, -, hsrv', -⟩ := comm_eq hc1.com
    simp only [liftX, liftS, h.xeq]
    exact updE_congr hsrv hsrv' _ _

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **`revealNewKey` at a session without a key that has not completed** sets the key and the
status `compromised`, and changes nothing else. -/
theorem revealNewKey_step {K : Type} {t : St K} {x : Inst} {r : Rec K} (hr : t.recs x = some r)
    (hk : r.key = none) (hs : r.status ≠ .completed) (k : K) :
    newKeyStep (impStep t x) x k k = setRec t x { r with key := some k, status := .compromised } := by
  have himp : impStep t x = setRec t x { r with status := .compromised } := by
    unfold impStep
    rw [hr]
    cases r with
    | mk peer role status key =>
      cases status with
      | fresh => simp_all [setRec]
      | completed => exact absurd rfl hs
      | compromised =>
        simp only [reduceCtorEq, false_and, ↓reduceIte]
        unfold setRec
        rw [← hr, Function.update_eq_self]
  have hr' : (setRec t x { r with status := .compromised }).recs x =
      some { r with status := .compromised } := by simp [setRec]
  rw [himp, X3DHSquareHops.newKeyStep_of hr' hk]
  have hE : Exposed (setRec t x { r with status := .compromised }) x
      { r with status := .compromised } := Or.inr (Or.inr rfl)
  simp only [newKeyVal, hE, ↓reduceIte]
  simp only [setRec, Function.update_idem]

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- **The completion of a session from coupled states, with a reveal.** A session that is not
exposed on the copy and has a tainted client share is delivered as an exposed session is, through
`revealNewKey`; every other session as in `coupled_complete`. -/
theorem coupled_completeR (hT : TrInj A.toTrOps) (s : TRXSt S W Tr VK SK Sec)
    (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (h : CplR A s t) (x : Inst)
    (rs : Rec (TKey Sec)) (hs : s.1.st.recs x = some rs) (hk : rs.key = none) (tSF : Tr) (Z : W)
    (cf : Sec) (htr : TrOf A x rs.role rs.peer tSF)
    (hcf : s.1.ro.lookup ⟨.cfin, tSF, Z⟩ = some cf) (o : TOut W VK SK Sig Sec) :
    Coupled ((keysK lazyKDF A s.1.ro x tSF Z cf).map fun k =>
        ((Sum.inr (Sum.inl o) : TROOut S W VK SK Sig Sec), (setKey s.1 x k.1 k.2, s.2)))
      ((deliverT A t.1.1.1 t.1.1.2.1 t.1.2 x tSF Z cf o).bind fun q => match q.2 with
        | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
            (fwdOutR q.1.1.2.2 (fStepDR t.2 g kf).2, (simResetR q.1, (fStepDR t.2 g kf).1))
        | .inr o => PMF.pure (.inr o, (q.1, t.2)))
      fun z₁ z₂ => KeyHitR A z₂.2 ∨ (z₁.1 = z₂.1 ∧ CplR A z₁.2 z₂.2) := by
  obtain ⟨rc, rf, hc, hf, hp, hr, hkc, hp', hr', hkf, hst, hnc⟩ := cpl_recs_of A h.cpl hs hk
  unfold deliverT
  rw [hc]
  dsimp only
  split_ifs with hTn
  · -- the tainted completion: as an exposed completion, through `revealNewKey`
    have hsim : ∀ k : TKey Sec, newKeyStep (impStep t.2 (x.1, x.2)) (x.1, x.2) k k =
        setRec t.2 x { rf with key := some k, status := .compromised } := fun k => by
      rw [Prod.mk.eta]
      exact revealNewKey_step hf hkf hnc k
    simp only [PMF.bind_map, Function.comp_def, fStepDR, fwdOutR, fwdOut, simResetR, simReset,
      hsim, setKey_of hc, setKey_of hs]
    have hc' : ∀ {β : Type} (c : β), (PMF.uniformFintype (TKey Sec)).map (fun _ => c) =
        PMF.pure c := fun c => PMF.map_const _ c
    have hbp : ∀ {α β : Type} (p : PMF α) (f : α → β),
        p.bind (fun a => PMF.pure (f a)) = p.map f := fun p f => PMF.bind_pure_comp f p
    simp only [hc', hbp]
    simp only [keysK, lazyKDF, roAt_eq_roDet, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    refine coupled_bind (coupled_same _) ?_
    rintro k₁ _ rfl
    refine coupled_bind (coupled_same _) ?_
    rintro k₂ _ rfl
    refine coupled_bind (coupled_same _) ?_
    rintro k₃ _ rfl
    refine coupled_map _ _ ((coupled_same _).mono ?_)
    rintro k₄ _ rfl
    set i₁ : TInp Tr W := ⟨.cap, tSF, Z⟩
    set i₂ : TInp Tr W := ⟨.sap, tSF, Z⟩
    set i₃ : TInp Tr W := ⟨.exp, tSF, Z⟩
    set i₄ : TInp Tr W := ⟨.res, A.trCF tSF cf, Z⟩
    have hX := fun (c' : TRSt S W Tr VK SK Sec) (K : TKey Sec) (i : TInp Tr W)
        (hi : XIn A (t.1.1, t.2) i) =>
      xIn_complete A hf hnc c' i₁ { rf with key := some K, status := .compromised } hi
    by_cases X1 : XIn A (t.1.1, t.2) i₁
    · exact Or.inl (keyHit_of A (hX _ _ _ X1) (roDet_ne_of_ne _ _ _ _ (roDet_ne_of_ne _ _ _ _
        (roDet_ne_of_ne _ _ _ _ (roDet_self_ne _ _ _)))))
    obtain ⟨e1, h1⟩ := cpl_roDet A h.cpl X1 k₁
    by_cases X2 : XIn A (t.1.1, t.2) i₂
    · exact Or.inl (keyHit_of A (hX _ _ _ X2) (roDet_ne_of_ne _ _ _ _ (roDet_ne_of_ne _ _ _ _
        (roDet_self_ne _ _ _))))
    obtain ⟨e2, h2⟩ := cpl_roDet A h1 X2 k₂
    by_cases X3 : XIn A (t.1.1, t.2) i₃
    · exact Or.inl (keyHit_of A (hX _ _ _ X3) (roDet_ne_of_ne _ _ _ _ (roDet_self_ne _ _ _)))
    obtain ⟨e3, h3⟩ := cpl_roDet A h2 X3 k₃
    by_cases X4 : XIn A (t.1.1, t.2) i₄
    · exact Or.inl (keyHit_of A (hX _ _ _ X4) (roDet_self_ne _ _ _))
    obtain ⟨e4, h4⟩ := cpl_roDet A h3 X4 k₄
    dsimp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    exact Or.inr ⟨rfl, cpl_exp A h4 hs hc hf hp hr hp' hr' hnc _ _, h.xeq⟩
  · -- every other completion: `coupled_complete`, lifted
    have hM : ∀ q : TSimSt S W Tr VK SK Sig Sec × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec),
        (match liftF (S := S) q.2 with
          | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
              (fwdOutR (q.1, t.1.2).1.2.2 (fStepDR t.2 g kf).2,
                (simResetR (q.1, t.1.2), (fStepDR t.2 g kf).1))
          | .inr o => PMF.pure (.inr o, ((q.1, t.1.2), t.2))) =
        (match q.2 with
          | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
              (fwdOut TOut.ack q.1.2.2 (fStepD t.2 g kf).2, (simReset q.1, (fStepD t.2 g kf).1))
          | .inr o => PMF.pure (.inr o, (q.1, t.2))).map
          fun (y : TOOut W VK SK Sig Sec × (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) =>
            (embO (S := S) y.1, ((y.2.1, t.1.2), y.2.2)) := by
      rintro ⟨q1, g | o'⟩
      · have hg : liftF (S := S) (.inl g : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) =
            .inl (revEv g) := by
          rcases g with h | a <;> rfl
        simp only [hg, PMF.map_comp]
        congr 1
        funext kf
        simp only [Function.comp_apply, fStepDR_revEv, fwdOutR_revOut, simResetR, simReset]
      · simp only [liftF, PMF.pure_map]
        rfl
    rw [PMF.bind_map]
    simp only [Function.comp_def, hM]
    rw [← PMF.map_bind]
    have hreal : ((keysK lazyKDF A s.1.ro x tSF Z cf).map fun k =>
        ((Sum.inr (Sum.inl o) : TROOut S W VK SK Sig Sec), (setKey s.1 x k.1 k.2, s.2))) =
        ((keysK lazyKDF A s.1.ro x tSF Z cf).map fun k =>
          ((Sum.inr o : TOOut W VK SK Sig Sec), setKey s.1 x k.1 k.2)).map
          fun y => (embO (S := S) y.1, (y.2, s.2)) := by
      rw [PMF.map_comp]
      rfl
    rw [hreal]
    refine coupled_map _ _ ((coupled_complete A hT s.1 (t.1.1, t.2) h.cpl x rs hs hk tSF Z cf
      htr hcf o).mono ?_)
    rintro a b (hb | ⟨hab, hcpl⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨by rw [hab], hcpl, h.xeq⟩

omit [Inhabited Sec] in
/-- A step of the filtered world with a reveal at an event of the adversary port of `TLSSquare`
with no received share: the step `realAdvK`, lifted. -/
theorem filtOR_adv (s : TRXSt S W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (he : recvdOf e = none) :
    filtOR A s (.inr (.inl e)) = (realAdvK lazyKDF A true s.1 e).map fun p =>
      ((Sum.inr (Sum.inl p.1) : TROOut S W VK SK Sig Sec), (p.2, s.2)) := by
  change filtOR A s (embE (.inr e)) = _
  rw [filtOR_embE]
  simp only [filtO, filtGameK, gameK, PMF.map_comp]
  congr 1
  funext p
  simp only [Function.comp_apply, liftX, embO, updE, rcvUpd, he]
  rfl

/-- **The step of `cliRecv` from coupled states, with a reveal.** -/
theorem coupled_cliRecvR (hT : TrInj A.toTrOps) (s : TRXSt S W Tr VK SK Sec)
    (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (h : CplR A s t) (sid : SessionId)
    (pid : PartyId) (Y : W) (σ : Sig) (sf : Sec) :
    Coupled (filtOR A s (.inr (.inl (.cliRecv sid pid Y σ sf))))
      (simOR A t (.inr (.inl (.cliRecv sid pid Y σ sf))))
      fun z₁ z₂ => KeyHitR A z₂.2 ∨ (z₁.1 = z₂.1 ∧ CplR A z₁.2 z₂.2) := by
  rw [simOR_core, filtOR_adv A s _ rfl]
  simp only [realAdvK, simCoreR, PMF.bind_bind, PMF.map_bind]
  refine coupled_bind (coupled_cliCheck A s.1 (t.1.1, t.2) h.cpl (sid, pid) Y σ sf) ?_
  rintro a b ⟨hab, hcpl, hpre⟩
  cases ha : a.1 with
  | none =>
    rw [ha] at hab
    simp only [← hab, PMF.pure_map, PMF.pure_bind]
    exact coupled_pure (Or.inr ⟨rfl, hcpl, h.xeq⟩)
  | some p =>
    rw [ha] at hab
    obtain ⟨rs, hs, hk, htr, hcf⟩ := hpre p ha
    simp only [← hab, PMF.map_comp]
    exact coupled_completeR A hT (a.2, s.2) (((b.2, t.1.1.2.1, none), t.1.2), t.2)
      ⟨hcpl, h.xeq⟩ (sid, pid) rs hs hk p.1 p.2.1 p.2.2 htr hcf (.cliFin (some p.2.2))

/-- **The step of `srvFin` from coupled states, with a reveal.** -/
theorem coupled_srvFinR (hT : TrInj A.toTrOps) (s : TRXSt S W Tr VK SK Sec)
    (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (h : CplR A s t) (sid : SessionId)
    (pid : PartyId) (cfin : Sec) :
    Coupled (filtOR A s (.inr (.inl (.srvFin sid pid cfin))))
      (simOR A t (.inr (.inl (.srvFin sid pid cfin))))
      fun z₁ z₂ => KeyHitR A z₂.2 ∨ (z₁.1 = z₂.1 ∧ CplR A z₁.2 z₂.2) := by
  rw [simOR_core, filtOR_adv A s _ rfl]
  simp only [realAdvK, simCoreR, ← srvFinCheck_eq A h.cpl]
  cases hsf : srvFinCheck s.1 (sid, pid) cfin with
  | none =>
    simp only [PMF.pure_map, PMF.pure_bind]
    exact coupled_pure (Or.inr ⟨rfl, cpl_reset A h.cpl, h.xeq⟩)
  | some p =>
    obtain ⟨r, hs, hk, hsrv⟩ := srvFinCheck_some hsf
    obtain ⟨hcf, r', hs', -, htr⟩ := h.cpl.srvI (sid, pid) p.1 p.2.1 p.2.2 hsrv
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    simp only [PMF.map_comp]
    exact coupled_completeR A hT s t h (sid, pid) r hs hk p.1 p.2.1 p.2.2 htr hcf .ack

/-- **A step of the two worlds with a reveal from coupled states** is coupled so that the step of
the simulated world reaches a query at the key of a fresh session, or the answers agree and the
states stay coupled. -/
theorem step_coupledR (hT : TrInj A.toTrOps) (s : TRXSt S W Tr VK SK Sec)
    (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec) (h : CplR A s t) :
    Coupled (filtOR A s e) (simOR A t e)
      fun z₁ z₂ => KeyHitR A z₂.2 ∨ (z₁.1 = z₂.1 ∧ CplR A z₁.2 z₂.2) := by
  rcases e with e | (a | ⟨sid, pid⟩)
  · exact coupled_embE A s t h (.inl e) rfl (coupled_hon A s.1 (t.1.1, t.2) h.cpl e)
  · rcases a with _ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X⟩ | ⟨sid, pid, Y, σ, sf⟩ |
      ⟨sid, pid, cfin⟩ | z
    · exact coupled_embE A s t h (.inr .idle) rfl
        (coupled_simple A s.1 (t.1.1, t.2) h.cpl _ (Or.inl rfl))
    · exact coupled_embE A s t h (.inr .poll) rfl
        (coupled_simple A s.1 (t.1.1, t.2) h.cpl _ (Or.inr (Or.inl rfl)))
    · exact coupled_embE A s t h (.inr (.pub pid)) rfl
        (coupled_simple A s.1 (t.1.1, t.2) h.cpl _ (Or.inr (Or.inr (Or.inl ⟨pid, rfl⟩))))
    · exact coupled_embE A s t h (.inr (.corrupt pid)) rfl
        (coupled_corrupt A s.1 (t.1.1, t.2) h.cpl pid)
    · exact coupled_embE A s t h (.inr (.hello sid pid)) rfl
        (coupled_simple A s.1 (t.1.1, t.2) h.cpl _ (Or.inr (Or.inr (Or.inr ⟨sid, pid, rfl⟩))))
    · exact coupled_embE A s t h (.inr (.srvRecv sid pid X)) rfl
        (coupled_srvRecv A s.1 (t.1.1, t.2) h.cpl sid pid X)
    · exact coupled_cliRecvR A hT s t h sid pid Y σ sf
    · exact coupled_srvFinR A hT s t h sid pid cfin
    · exact coupled_embE A s t h (.inr (.kdf z)) rfl (coupled_kdf A s.1 (t.1.1, t.2) h.cpl z)
  · exact coupled_reveal A s t h sid pid

/-- **The filtered and the simulated TLS game with a reveal agree up to the bad event.** For
transcript operations that are injective, the advantage of every oracle adversary `B` between the
filtered game with a reveal and the simulated game with a reveal is at most the probability of
`TBadR` in the simulated world with a reveal. -/
theorem filtR_advantage_le_badGameR (hT : TrInj A.toTrOps)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    KeyedGame.advantage (filtGameRK lazyKDF A) (simGameR A) B ≤ badProbR A B := by
  classical
  have h := absDiff_le_of_coupled (filtOR A) (simOR A) (fun _ _ x => KeyHitR A x.2) (CplR A)
    (fun s t e hst => step_coupledR A hT s t e hst) B _ _ (cplR_init A)
  have hm := OracleAdv.run_flagWhen_mono (simOR A) (fun _ _ x => KeyHitR A x.2) (TBadR A)
    (fun _ _ _ hk => Or.inl hk) B (simInitR A)
  have h₁ : (filtGameRK lazyKDF A).accept B =
      ((OracleAdv.run (filtOR A) B (tInitK lazyKDF, xInit)).map Prod.fst) true := by
    unfold KeyedGame.accept
    erw [PMF.pure_bind]
    rfl
  have h₂ : (simGameR A).accept B =
      ((OracleAdv.run (simOR A) B (simInitR A)).map Prod.fst) true := by
    unfold KeyedGame.accept
    erw [PMF.pure_bind]
    rfl
  unfold KeyedGame.advantage badProbR
  rw [h₁, h₂]
  refine h.trans ?_
  convert hm using 4

end Rel

/-! ## The collision of a client share with a reveal -/

section CollR

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- **A collision of a client share with a reveal**: `CollAt` on the components of `TLSSquare`,
at the event read in `TLSSquare`. -/
def CollAtR (s : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) : Prop :=
  CollAt A (s.1.1, s.2) (projE e) (projO x.1, (x.2.1.1, x.2.2))

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The bad event with a reveal is a query at a fresh key or a collision. -/
theorem tBadR_iff (s : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) :
    TBadR A s e x ↔ KeyHitR A x.2 ∨ CollAtR A s e x :=
  Iff.rfl

open Classical in
/-- The simulated world with a reveal and the collision flag. -/
noncomputable def collOR :
    (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) × Bool → TROEv W Tr Sig Sec →
      PMF (TROOut S W VK SK Sig Sec × ((TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) × Bool)) :=
  OracleAdv.flagWhen (CollAtR A) (simOR A)

open Classical in
/-- **The probability of a query at the key of a fresh session before a collision**, with a
reveal. -/
noncomputable def keyProbR
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (fun _ _ x => KeyHitR A x.2.1 ∧ x.2.2 = false) (collOR A)) B
    ((simInitR A, false), false)).toOuterMeasure {y | y.2.2 = true}

open Classical in
/-- **The probability of a collision of a client share** in the simulated world with a reveal. -/
noncomputable def collProbR
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (CollAtR A) (simOR A)) B (simInitR A, false)).toOuterMeasure
    {y | y.2.2 = true}

open Classical in
/-- **The union bound of the two bad events with a reveal.** -/
theorem badProbR_le (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    badProbR A B ≤ keyProbR A B + collProbR A B := by
  let O₂ := OracleAdv.flagWhen
    (fun (_ : (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) × Bool) (_ : TROEv W Tr Sig Sec)
      (x : TROOut S W VK SK Sig Sec × ((TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) × Bool)) =>
      KeyHitR A x.2.1 ∧ x.2.2 = false) (collOR A)
  have h₁ : (OracleAdv.run O₂ B ((simInitR A, false), false)).map (Prod.map id Prod.fst) =
      OracleAdv.run (collOR A) B (simInitR A, false) :=
    OracleAdv.run_flagWhen_map _ _ B _ false
  have h₃ : (OracleAdv.run O₂ B ((simInitR A, false), false)).map
      (Prod.map id fun st => (st.1.1, st.1.2 || st.2)) =
        OracleAdv.run (OracleAdv.flagWhen (TBadR A) (simOR A)) B (simInitR A, false) :=
    OracleAdv.run_map_state _ _ _ (fun st d => by
      simp only [O₂, collOR, OracleAdv.flagWhen, PMF.map_comp]
      congr 1
      funext x
      simp only [Function.comp_apply, Prod.map_apply, id_eq, tBadR_iff]
      by_cases hk : KeyHitR A x.2 <;> by_cases hc : CollAtR A st.1.1 d x <;>
        cases st.1.2 <;> cases st.2 <;> simp [hk, hc]) B _
  unfold badProbR keyProbR collProbR
  rw [← h₃, PMF.toOuterMeasure_map_apply]
  have h₄ : (OracleAdv.run (OracleAdv.flagWhen (CollAtR A) (simOR A)) B
      (simInitR A, false)).toOuterMeasure {y | y.2.2 = true} =
      (OracleAdv.run O₂ B ((simInitR A, false), false)).toOuterMeasure
        {y | y.2.1.2 = true} := by
    change (OracleAdv.run (collOR A) B (simInitR A, false)).toOuterMeasure _ = _
    rw [← h₁, PMF.toOuterMeasure_map_apply]
    rfl
  rw [h₄, add_comm]
  refine (MeasureTheory.measure_mono ?_).trans (MeasureTheory.measure_union_le _ _)
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
  grind

/-- After a step of the simulated world with a reveal the functionality is unchanged or made a
step. -/
theorem simOR_f (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hx : x ∈ (simOR A t e).support) :
    x.2.2 = t.2 ∨ ∃ g kf, x.2.2 = (fStepDR t.2 g kf).1 := by
  rw [simOR_eq] at hx
  simp only [withSubP, PMF.support_map, PMF.support_bind, Set.mem_image, Set.mem_iUnion] at hx
  obtain ⟨_, ⟨⟨s, g | o⟩, -, y, hy, rfl⟩, rfl⟩ := hx
  · simp only [driveP, PMF.support_bind, PMF.support_map, PMF.support_pure, Set.mem_iUnion,
      Set.mem_image, Set.mem_singleton_iff, PMF.support_uniformFintype] at hy
    grind
  · simp only [driveP, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl rfl

end CollR

section FrameR

variable {K : Type}

/-- `impStep` keeps the notices and adds no record. -/
theorem impStep_frame (f : St K) (x : Inst) :
    (impStep f x).notices = f.notices ∧
      ∀ y, ((impStep f x).recs y).isSome → (f.recs y).isSome := by
  unfold impStep
  split
  · rename_i r hr
    split_ifs
    · refine ⟨rfl, fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp [hr]
      · simpa [setRec, Function.update_of_ne hyx] using hy
    · exact ⟨rfl, fun _ h => h⟩
  · exact ⟨rfl, fun _ h => h⟩

/-- `newKeyStep` keeps the notices and adds no record. -/
theorem newKeyStep_frame (f : St K) (x : Inst) (k kf : K) :
    (newKeyStep f x k kf).notices = f.notices ∧
      ∀ y, ((newKeyStep f x k kf).recs y).isSome → (f.recs y).isSome := by
  unfold newKeyStep
  split
  · rename_i r hr
    split
    · refine ⟨rfl, fun y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp [hr]
      · simpa [setRec, Function.update_of_ne hyx] using hy
    · exact ⟨rfl, fun _ h => h⟩
  · exact ⟨rfl, fun _ h => h⟩

/-- A step of the functionality with the reveal port adds at most one notice and keeps every
record noticed. -/
theorem fStepDR_frame (f : St K) (g : RFEv K) (kf : K) (hf : RecNoticed f) :
    (fStepDR f g kf).1.notices.length ≤ f.notices.length + 1 ∧ RecNoticed (fStepDR f g kf).1 := by
  have hsame : ∀ f' : St K, f'.notices = f.notices →
      (∀ y, (f'.recs y).isSome → (f.recs y).isSome) →
      f'.notices.length ≤ f.notices.length + 1 ∧ RecNoticed f' := fun f' hn hr =>
    ⟨by rw [hn]; omega, fun y hy => by rw [hn]; exact hf y (hr y hy)⟩
  rcases g with h | a | r
  · exact fStepD_frame f (.inl h) kf hf
  · exact fStepD_frame f (.inr a) kf hf
  · cases r with
    | revealState sid pid =>
      exact hsame _ (impStep_frame f _).1 (impStep_frame f _).2
    | revealKey sid pid => exact hsame _ rfl fun _ h => h
    | revealNewKey sid pid k =>
      refine hsame _ ((newKeyStep_frame _ _ k k).1.trans (impStep_frame f _).1) fun y hy => ?_
      exact (impStep_frame f _).2 y ((newKeyStep_frame _ _ k k).2 y hy)

end FrameR

/-! ## The indices of the client shares with a reveal -/

section IndexR

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The state of the simulated world with a reveal, the collision flag, the number of client
shares drawn and the index of the draw of each client session. -/
abbrev HStR (S W Tr VK SK Sig Sec : Type) :=
  ((TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) × Bool) × ℕ × (Inst → Option ℕ)

/-- The state of `hO` of `TLSSquareGDH` read off a state with a reveal. -/
def projH (a : HStR S W Tr VK SK Sig Sec) : HSt S W Tr VK SK Sig Sec :=
  (((a.1.1.1.1, a.1.1.2), a.1.2), a.2)

/-- The indices after a step with a reveal: `idxStep` at the event read in `TLSSquare`. -/
def idxStepR (t t' : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (c : ℕ × (Inst → Option ℕ)) : ℕ × (Inst → Option ℕ) :=
  idxStep (t.1.1, t.2) (t'.1.1, t'.2) (projE e) c

/-- **The simulated world with a reveal, the collision flag and the indices of the client
shares.** -/
noncomputable def hOR (a : HStR S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec) :
    PMF (TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec) :=
  (collOR A a.1 e).map fun y => (y.1, (y.2, idxStepR a.1.1 y.2.1 e a.2))

/-- The initial state of `hOR`. -/
noncomputable def hInitR : HStR S W Tr VK SK Sig Sec := ((simInitR A, false), 0, fun _ => none)

/-- **A query at the key of a fresh session of the `j`-th client share** before a collision, with
a reveal: `KeyHitJ` on the components of `TLSSquare`. -/
def KeyHitJR (j : ℕ) (a : HStR S W Tr VK SK Sig Sec) : Prop :=
  KeyHitJ A j (projH a)

open Classical in
/-- `keyProbR` as the flag of `hOR`. -/
theorem keyProbR_eq_hOR (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    keyProbR A B = (OracleAdv.run (OracleAdv.flagWhen
      (fun _ _ y => KeyHitR A y.2.1.1 ∧ y.2.1.2 = false) (hOR A)) B
        (hInitR A, false)).toOuterMeasure {y | y.2.2 = true} := by
  have h := OracleAdv.run_map_state
    (OracleAdv.flagWhen (fun _ _ y => KeyHitR A y.2.1.1 ∧ y.2.1.2 = false) (hOR A))
    (OracleAdv.flagWhen (fun _ _ x => KeyHitR A x.2.1 ∧ x.2.2 = false) (collOR A))
    (fun u => (u.1.1, u.2)) (fun u d => by
      simp only [hOR, OracleAdv.flagWhen, PMF.map_comp]
      rfl) B (hInitR A, false)
  have h0 : ((hInitR A, false).1.1, (hInitR A, false).2) = ((simInitR A, false), false) := rfl
  rw [h0] at h
  unfold keyProbR
  rw [← h, PMF.toOuterMeasure_map_apply]
  rfl

open Classical in
/-- **The union over the indices of the client shares** with a reveal. -/
theorem keyProbR_le_sum (n : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (hB : B.IsQueryBound n) :
    keyProbR A B ≤ ∑ j ∈ Finset.range n, (OracleAdv.run (OracleAdv.flagWhen
      (fun _ _ y => KeyHitJR A j y.2) (hOR A)) B (hInitR A, false)).toOuterMeasure
        {y | y.2.2 = true} := by
  have hb := run_flag_le_of_budget (hOR A) (fun a => KeyHitR A a.1.1 ∧ a.1.2 = false)
    (fun a => ∃ j ∈ Finset.range n, KeyHitJR A j a)
    (fun a => ∀ z m, a.2.2 z = some m → m < a.2.1) (fun a => a.2.1) n ?_ ?_ B n hB (hInitR A)
    (fun _ _ h => by simp [hInitR] at h) (by simp [hInitR])
  · have hu := X3DHSquareGDH.run_flag_union_le (hOR A) (KeyHitJR A) (Finset.range n) B
      (hInitR A)
    rw [keyProbR_eq_hOR]
    refine le_trans ?_ hu
    convert hb using 6
  · intro a d ha y hy
    simp only [hOR, PMF.support_map, Set.mem_image] at hy
    obtain ⟨w, -, rfl⟩ := hy
    simp only [idxStepR, idxStep]
    split
    · refine ⟨fun z m hz => ?_, by omega⟩
      grind
    · exact ⟨ha, by omega⟩
  · rintro a ha hn h1 ⟨hk, hc⟩
    obtain ⟨z, r, ip, i, k, h₁, h₂, h₃, h₄, h₅⟩ := hk
    rcases hz : a.2.2 (clientOf z r) with _ | m
    · exact ⟨0, Finset.mem_range.mpr h1, hc, z, r, ip, i, k, h₁, h₂, h₃, h₄, h₅,
        Or.inr ⟨hz, rfl⟩⟩
    · exact ⟨m, Finset.mem_range.mpr (by have := ha _ _ hz; omega), hc, z, r, ip, i, k, h₁, h₂,
        h₃, h₄, h₅, Or.inl hz⟩

/-- The `hello` of the client session `(sid, pid)` draws the `j`-th share, with a reveal. -/
def HUseR (j : ℕ) (a : HStR S W Tr VK SK Sig Sec) (sid : SessionId) (pid : PartyId) : Prop :=
  HUse j (projH a) sid pid

/-- The session of a `hello`. -/
def helloAt : TOEv W Tr Sig Sec → Option (SessionId × PartyId)
  | .inl _ => none
  | .inr .idle => none
  | .inr .poll => none
  | .inr (.pub _) => none
  | .inr (.corrupt _) => none
  | .inr (.hello sid pid) => some (sid, pid)
  | .inr (.srvRecv _ _ _) => none
  | .inr (.cliRecv _ _ _ _ _) => none
  | .inr (.srvFin _ _ _) => none
  | .inr (.kdf _) => none

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- An event with a reveal whose reading is a `hello` is that `hello`. -/
theorem helloAt_projE {d : TROEv W Tr Sig Sec} {z : SessionId × PartyId}
    (h : helloAt (projE d) = some z) : d = embE (.inr (.hello z.1 z.2)) := by
  rcases d with e | e | r
  · simp [projE, helloAt] at h
  · cases e <;> simp [projE, helloAt] at h
    subst h
    rfl
  · simp [projE, helloAt] at h

open Classical in
/-- The answer and the state of `hOR` after the `hello` of `(sid, pid)` that draws the secret
`xs`. -/
noncomputable def helloResR (a : HStR S W Tr VK SK Sig Sec) (sid : SessionId) (pid : PartyId)
    (xs : S) : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec :=
  let y : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) :=
    liftS a.1.1.1.1 a.1.1.1.2 (.inr (.hello sid pid))
      (.inr (.share (some (A.pub xs))),
        (({ a.1.1.1.1.1 with eph := Function.update a.1.1.1.1.1.eph (sid, pid) (some xs) },
          a.1.1.1.1.2.1, none), a.1.1.2))
  (y.1, ((y.2, a.1.2 || decide (CollAtR A a.1.1 (embE (.inr (.hello sid pid))) y)),
    idxStepR a.1.1 y.2 (embE (.inr (.hello sid pid))) a.2))

open Classical in
/-- **The simulated world with a reveal with the `j`-th client share fixed** to the share of
`x`. -/
noncomputable def hOxR (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec)
    (e : TROEv W Tr Sig Sec) : PMF (TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec) :=
  match helloAt (projE e) with
  | some z => if HUseR j a z.1 z.2 then PMF.pure (helloResR A a z.1 z.2 x) else hOR A a e
  | none => hOR A a e

/-- The `hello` that draws the `j`-th share in `hOR` is the image of a uniform secret. -/
theorem hOR_hello_use {j : ℕ} {a : HStR S W Tr VK SK Sig Sec} {sid : SessionId}
    {pid : PartyId} (h : HUseR j a sid pid) :
    hOR A a (embE (.inr (.hello sid pid))) = (PMF.uniformFintype S).map (helloResR A a sid pid) := by
  obtain ⟨-, r, hr, hi, he⟩ := h
  simp only [hOR, collOR, OracleAdv.flagWhen,
    simOR_embE A a.1.1 (.inr (.hello sid pid)) rfl, simO_hello, PMF.map_comp]
  unfold helloStep
  simp only [projH] at hr hi he
  simp only [hr, hi, ↓reduceIte, he, PMF.map_comp]
  rfl

open Classical in
/-- **Eager sampling of the `j`-th client share** with a reveal. -/
theorem keyHitJR_eager (j : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (fun _ _ y => KeyHitJR A j y.2) (hOR A)) B
        (hInitR A, false)).toOuterMeasure {y | y.2.2 = true} =
      ∑' x, PMF.uniformFintype S x * (OracleAdv.run (OracleAdv.flagWhen
        (fun _ _ y => KeyHitJR A j y.2) (hOxR A j x)) B (hInitR A, false)).toOuterMeasure
          {y | y.2.2 = true} := by
  have hcnt : ∀ (a : HStR S W Tr VK SK Sig Sec) d y, a.2.1 ≤ (idxStepR a.1.1 y d a.2).1 := by
    intro a d y
    unfold idxStepR idxStep
    split <;> simp
  let use : HStR S W Tr VK SK Sig Sec → TROEv W Tr Sig Sec → Prop :=
    fun a d => ∃ sid pid, d = embE (.inr (.hello sid pid)) ∧ HUseR j a sid pid
  have hno : ∀ x a d, ¬ use a d → hOxR A j x a d = hOR A a d := by
    intro x a d hd
    unfold hOxR
    split
    · rename_i z hz
      split_ifs with h
      · exact absurd ⟨_, _, helloAt_projE hz, h⟩ hd
      · rfl
    · rfl
  have huse : ∀ a d, use a d →
      hOR A a d = (PMF.uniformFintype S).bind fun x => hOxR A j x a d := by
    rintro a d ⟨sid, pid, rfl, hu⟩
    have hz : helloAt (projE (embE (.inr (.hello sid pid) : TOEv W Tr Sig Sec))) =
        some (sid, pid) := rfl
    simp only [hOxR, hz, hu, ↓reduceIte, hOR_hello_use A hu]
    exact (PMF.bind_pure_comp _ _).symm
  have hnext : ∀ x a d, use a d → ∀ y ∈ (hOxR A j x a d).support, j < y.2.2.1 := by
    rintro x a d ⟨sid, pid, rfl, hu⟩ y hy
    have hz : helloAt (projE (embE (.inr (.hello sid pid) : TOEv W Tr Sig Sec))) =
        some (sid, pid) := rfl
    simp only [hOxR, hz, hu, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨hj, r, -, -, he⟩ := hu
    simp only [projH] at hj he
    simp only [helloResR, idxStepR, idxStep, liftS, projE_embE, drawAt, he, Option.isNone_none,
      Function.update_self, Option.isSome_some, Bool.and_self, ↓reduceIte]
    omega
  have hmono : ∀ a d, ∀ y ∈ (hOR A a d).support, a.2.1 ≤ y.2.2.1 := by
    intro a d y hy
    simp only [hOR, PMF.support_map, Set.mem_image] at hy
    obtain ⟨w, -, rfl⟩ := hy
    exact hcnt a d w.2.1
  have hnu : ∀ a d, j < a.2.1 → ¬ use a d := by
    rintro a d ha ⟨sid, pid, rfl, hu⟩
    have : a.2.1 = j := hu.1
    omega
  rw [OracleAdv.run_eq_bind_run_of_trigger (PMF.uniformFintype S)
    (OracleAdv.flagWhen (fun _ _ y => KeyHitJR A j y.2) (hOR A))
    (fun x => OracleAdv.flagWhen (fun _ _ y => KeyHitJR A j y.2) (hOxR A j x))
    (fun t => t.1.2.1 ≤ j) (fun t d => use t.1 d) (fun _ t => j < t.1.2.1) ?_ ?_ ?_ ?_ ?_ ?_ B
    (hInitR A, false) (by simp [hInitR]), PMF.toOuterMeasure_bind_apply]
  · intro t d _ hu
    simp only [OracleAdv.flagWhen, huse t.1 d hu, PMF.map_bind]
  · intro x t d _ hu
    simp only [OracleAdv.flagWhen, hno x t.1 d hu]
  · intro t d _ _ y _
    exact (le_or_gt y.2.1.2.1 j).imp id fun h _ => h
  · intro x t d _ hu y hy
    simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hnext x t.1 d hu z hz
  · intro x t d ht y hy
    simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact lt_of_lt_of_le ht (hmono t.1 d z hz)
  · intro x t d ht
    simp only [OracleAdv.flagWhen, hno x t.1 d (hnu t.1 d ht)]

end IndexR

section BoundsR

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **A step of the simulated world with a reveal is a collision with probability at most the
number of notices over `|S|`.** Off the completions the step is the step of `TLSSquareGDH`; a
completion and a reveal are no `hello` and no collision. -/
theorem collAtR_step_le (hT : TrInj trs) (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec))
    (d : TROEv W Tr Sig Sec) (ht : RecNoticed t.2) :
    (simOR (tlsDHAlg G Sg trs) t d).toOuterMeasure {x | CollAtR (tlsDHAlg G Sg trs) t d x} ≤
      t.2.notices.length * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  by_cases hd : ∃ e, d = embE e ∧ isCompl e = false
  · obtain ⟨e, rfl, he⟩ := hd
    rw [simOR_embE _ t e he, PMF.toOuterMeasure_map_apply]
    refine le_of_eq_of_le ?_ (collAt_step_le G Sg trs hT (t.1.1, t.2) e ht)
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, CollAtR, liftS, projE_embE, projO_embO]
  · refine le_of_eq_of_le ?_ zero_le
    refine MeasureTheory.measure_mono_null (fun x hx => ?_) MeasureTheory.measure_empty
    obtain ⟨sid, c, xs, sv, r, Y, vk, σ, sf, Z, cf, hde, -⟩ := hx
    apply hd
    rcases d with h | e' | ⟨sid', pid'⟩
    · simp [projE] at hde
    · simp only [projE, Sum.inr.injEq] at hde
      subst hde
      exact ⟨.inr (.hello sid c), rfl, rfl⟩
    · simp [projE] at hde

/-- **The collision of a client share with a reveal.** For injective transcript operations and an
oracle adversary `B` with at most `n` queries, the probability of `CollAtR` in the simulated world
with a reveal is at most `n * n / |S|`. -/
theorem collProbR_le (hT : TrInj trs) (n : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (hB : B.IsQueryBound n) :
    collProbR (tlsDHAlg G Sg trs) B ≤ tlsCollBound S n := by
  classical
  have hinit : (simInitR (tlsDHAlg G Sg trs)).2 = initSt := rfl
  have h := run_flagWhen_le_count (simOR (tlsDHAlg G Sg trs)) (CollAtR (tlsDHAlg G Sg trs))
    (fun t => RecNoticed t.2) (fun t => t.2.notices.length) (Fintype.card S : ℝ≥0∞)⁻¹
    (fun s d hs x hx => by
      rcases simOR_f _ s d x hx with h | ⟨g, kf, h⟩
      · exact ⟨by rw [h]; exact hs, by rw [h]; omega⟩
      · rw [h]
        exact ⟨(fStepDR_frame s.2 g kf hs).2, (fStepDR_frame s.2 g kf hs).1⟩)
    (fun s d hs => collAtR_step_le G Sg trs hT s d hs) B n n hB (simInitR (tlsDHAlg G Sg trs))
    (fun y hy => by simp [hinit, initSt] at hy) (by simp [hinit, initSt])
  unfold collProbR tlsCollBound
  rw [OracleAdv.run_flagWhen_inst _ (CollAtR _) _ (fun _ _ _ => Classical.propDecidable _)] at h
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, mul_assoc]

/-- **The TLS square with a reveal up to the key term.** Ideal functionality:
`F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true`. Real world: the real protocol with
a reveal `tlsRevRealOf (tlsDHAlg G Sg trs)`. Simulator: `tlsRevSim`. For injective transcript
operations, every finite set of servers `P` and every environment `Z`, the distance is at most the
EUF-CMA bound `tlsSigBoundR` plus the probability `keyProbR` of a query at the key of a fresh
session before a collision, both at the oracle reduction of `Z`, plus the collision bound. -/
theorem tlsRev_realizesSim_keyColl (hT : TrInj trs) (P : Finset PartyId) :
    RealizesSim (tlsRevRealOf (tlsDHAlg G Sg trs))
      (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true) (tlsRevSim (tlsDHAlg G Sg trs))
      (fun _ Z =>
        tlsSigBoundR (tlsDHAlg G Sg trs) P
          ((OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).reduction Z) +
        keyProbR (tlsDHAlg G Sg trs)
          ((OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).reduction Z) +
        tlsCollBound S Z.input.rounds) :=
  fun ζ Z => (tlsRev_realizesSim_oracleGame (tlsDHAlg G Sg trs) P ζ Z).trans
    (by
      dsimp only
      rw [add_assoc]
      gcongr
      exact (filtR_advantage_le_badGameR _ hT _).trans ((badProbR_le _ _).trans
        (add_le_add le_rfl
          (collProbR_le G Sg trs hT _ _ (OProt.isQueryBound_oracle_reduction Z)))))

end BoundsR

end CatCrypt.Crypto.AKE.TLSRevealCpl
