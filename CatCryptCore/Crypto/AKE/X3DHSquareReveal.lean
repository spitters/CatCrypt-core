/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.X3DHSquareHops
public import CatCryptCore.Crypto.AKE.X3DHSquareGDH

/-!
# X3DH with a reveal of the session secret

`X3DHSquare` states that X3DH realizes `F_AKE` behind a simulator, and `X3DHSquareHops` and
`X3DHSquareGDH` bound the distance by gap Diffie–Hellman advantages. This module adds to the
adversary interface of the real protocol one event, the reveal of the session secret of an
instance (the ephemeral secret of an initiator session, the one-time prekey secret of a responder
session). The statement is against `F_AKE` itself.

**Interface.** The events of the real protocol with a reveal are `OEv W ⊕ Inst` (`OEvR`) and its
outputs `OOut S W K ⊕ Option S` (`OOutR`). The real protocol `x3dhRealR` answers an event of
`OEv W` as `realGame` does, and a reveal of `x` with the session secret of `x` in its state,
which it keeps. The simulator `x3dhSimR` answers an event of `OEv W` as `x3dhSim` does. It
answers a reveal from its copy of the real state and makes no call to `F_AKE`: the key of a session
between uncorrupt parties is the key derivation at an input whose `DH1` is `g^{ik_a · spk_b}`, which
the session secret does not determine, and corruption is static.

**Hops.** The state types, the draw type, the invariant `Inv` and the relation `RelC` are those of
`X3DHSquareHops` and `X3DHSquareGDH`. A reveal reads `eph`, on which `Inv.eph` and `RelC.eph` are
equalities, and writes no component of the state:
* `stepR_inv` is `step_inv` on the events of `OEv W`, and on a reveal the outputs are equal by
  `Inv.eph` and the invariant is kept; `DH1Hit` is not touched.
* The coupling of `pairBadR_le_red` is `step_rel` on the events of `OEv W`, and on a reveal the
  outputs are equal by `RelC.eph`. The reduction `gdhRedR` holds the session secrets as values.
* The remaining steps are the hops of `X3DHSquareHops` and `X3DHSquareGDH` over the extended oracle.

**Bound.** `gdhBoundR G P` has the form of `gdhBound`: the sum over the pairs of `P` of the gap
Diffie–Hellman advantages of the reductions, and `⊤` for an adversary that names parties outside
`P`. The reductions are `gdhRedR`, which take adversaries over the interface with a reveal, so
`gdhBound` itself does not apply to them. No term is added.

## Main definitions

* `OEvR`, `OOutR`: the interface with a reveal.
* `realGameR`, `x3dhRealR`: the real game and the real protocol with a reveal.
* `simProtR`, `x3dhSimR`, `simGameR`: the simulator and the simulated game with a reveal.
* `jointRealR`, `jointSimR`: the joint world with a reveal.
* `gdhRedR`, `gdhBoundR`: the reduction and the bound.

## Main results

* `simProtR_opaque`: opacity of the simulator with a reveal.
* `x3dhR_realizesSim_oracleGame`: realization in oracle-game form.
* `stepR_inv`: the invariant under a step of the joint world, with a reveal.
* `x3dhR_advantage_le_badGameR`: the advantage is at most the probability of `DH1Hit`.
* `pairBadR_le_red`, `badGameR_le_gapDH`: the bad event under the gap Diffie–Hellman
  assumption.
* `x3dhR_realizesSim_gapDH`: X3DH with a reveal realizes `F_AKE` behind `x3dhSimR` with the
  bound `gdhBoundR`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.X3DHSquareReveal

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt PureNF pureNF_pure pureNF_sample withSub_pureNF
  pureGame pureGame_realizes)
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareHops
open CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.OracleGameUpToBad
open CatCrypt.Crypto.OracleAdv (AllQ)
open PubView (eqView)
open scoped ENNReal


/-! ## The interface with a reveal -/

/-- The events of the real protocol with a reveal: the events of `OEv W`, and the reveal of the
session secret of an instance. -/
abbrev OEvR (W : Type) := OEv W ⊕ Inst

/-- The outputs of the real protocol with a reveal: the outputs of `OOut S W K`, and the session
secret of the instance, if it has one. -/
abbrev OOutR (S W K : Type) := OOut S W K ⊕ Option S

section Game

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
  (G : DHGroup S W)

/-- **The real game with a reveal**: the oracle of `realGame` on the events of `OEv W`, and on
the reveal of an instance the session secret of its record in the state, which the state keeps. -/
noncomputable def realGameR : KeyedGame (OEvR W) (OOutR S W K) where
  Key := Unit
  State := RSt S W K
  keyDist := PMF.pure ()
  oracle _ s
    | .inl e => ((realGame (K := K) (x3dhAlg G)).oracle () s e).map (Prod.map Sum.inl id)
    | .inr x => PMF.pure (.inr (s.eph x), s)
  init := rInit

/-- **The real X3DH protocol with a reveal of the session secret**, as a system. -/
noncomputable def x3dhRealR :=
  (OProt.oracle (Q := OEvR W) (A := OOutR S W K)).sys (realGameR (K := K) G)

end Game

section Sim

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The start of an activation of the simulator with a reveal: `simStart` on the events of
`OEv W`, and on the reveal of an instance the session secret of the simulator's copy. -/
noncomputable def simStartR (s : SimSt S W K) :
    OEvR W → SPComp (SimSt S W K × (FEv K ⊕ OOutR S W K))
  | .inl e => SPComp.map (fun p => (p.1, Sum.map id Sum.inl p.2)) (simStart G s e)
  | .inr x => SPComp.pure (s, .inr (.inr (s.1.eph x)))

/-- The start of the simulator with a reveal neither touches the heap nor fails. -/
theorem simStartR_pureNF (s : SimSt S W K) (e : OEvR W) : PureNF (simStartR G s e) := by
  cases e with
  | inl e => exact (simStart_pureNF G s e).map _
  | inr x => exact pureNF_pure _

/-- **The X3DH simulator with a reveal** as a multi-call simulator over `F_AKE`: the simulator
`simProt` on the events of `OEv W`, and the session secret of its copy on a reveal. -/
noncomputable def simProtR :
    MultiHybrid (SimSt S W K) (OEvR W) (OOutR S W K) (FEv K) (FOut K) where
  init := (rInit, fun _ => none, .fwd)
  fuel := 0
  start := simStartR G
  resume s o := SPComp.pure ((s.1, s.2.1, .fwd), .inr (.inl (simOut s.2.2 o)))
  finish s o := SPComp.pure ((s.1, s.2.1, .fwd), .inl (simOut s.2.2 o))
  start_noFail s e := (simStartR_pureNF G s e).2
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

/-- The step of the simulator with a reveal running with `F_AKE`, on an event of `OEv W`, is the
step of `simProt` with the output embedded. -/
theorem simWorldR_step_inl (t : SimSt S W K × St K) (e : OEv W) :
    ((simProtR G).withSub (F_AKE (SPComp.sample K) true)).step t (.inl e) =
      SPComp.map (fun p => (p.1, (Sum.inl p.2 : OOutR S W K)))
        (((simProt G).withSub (F_AKE (SPComp.sample K) true)).step t e) := by
  simp only [MultiHybrid.withSub, simProtR, simStartR, simProt, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨s', g | o⟩ <;> simp [MultiHybrid.drive, SPComp.bind_assoc, SPComp.pure_bind]

/-- The step of the simulator with a reveal running with `F_AKE`, on a reveal, keeps the state
and outputs the session secret of the simulator's copy. -/
theorem simWorldR_step_inr (t : SimSt S W K × St K) (x : Inst) :
    ((simProtR G).withSub (F_AKE (SPComp.sample K) true)).step t (.inr x) =
      SPComp.pure (t, (Sum.inr (t.1.1.eph x) : OOutR S W K)) := by
  simp [MultiHybrid.withSub, simProtR, simStartR, MultiHybrid.drive, SPComp.pure_bind]

end Sim

section Views

variable {S W K : Type}

/-- The view of the real interface with a reveal: the view of `OEv W`, and equal reveals and
session secrets. -/
abbrev outerViewR : PubView (OEvR W) (OOutR S W K) :=
  (outerView (S := S) (W := W) (K := K)).sum eqView

/-- Events related by the view of the real interface are equal. -/
theorem outerView_ev_eq {e e' : OEv W} (he : (outerView (S := S) (K := K)).ev e e') : e = e' := by
  cases he with
  | inl h => exact congrArg Sum.inl h
  | inr h => exact congrArg Sum.inr h

/-- Events related by the view of the real interface with a reveal are equal. -/
theorem outerViewR_ev_eq {e e' : OEvR W} (he : (outerViewR (S := S) (K := K)).ev e e') :
    e = e' := by
  cases he with
  | inl h => exact congrArg Sum.inl (outerView_ev_eq h)
  | inr h => exact congrArg Sum.inr h

/-- Every decision is related to itself. -/
theorem stepRel_reflR (d : FEv K ⊕ OOutR S W K) :
    PubView.StepRel (outerViewR (S := S) (W := W)) subView d d := by
  rcases d with (h | a) | ((o | o) | z)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl (Sum.LiftRel.inl trivial)
  · exact Sum.LiftRel.inl (Sum.LiftRel.inr rfl)
  · exact Sum.LiftRel.inr rfl

end Views

section SimOpaque

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- **The unwinding condition of the simulator with a reveal** for the equality of states. -/
theorem simProtR_unwinding :
    (simProtR (K := K) G).Unwinding outerViewR subView Eq := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro s _ e e' rfl he
    obtain rfl := outerViewR_ev_eq he
    exact rHoare_conseq (fun _ _ h => h)
      (fun _ _ _ _ hp => by obtain ⟨rfl, rfl⟩ := hp; exact ⟨rfl, rfl, stepRel_reflR _⟩)
      (rHoare_refl _)
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, Sum.LiftRel.inl (simOut_rel _ ho)⟩
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, Sum.LiftRel.inl (simOut_rel _ ho)⟩

/-- **Opacity of the simulator with a reveal**: it reads no key of `F_AKE`. -/
theorem simProtR_opaque : (simProtR (K := K) G).Opaque outerViewR subView :=
  ⟨Eq, simProtR_unwinding G⟩

/-- **The X3DH simulator with a reveal** as a bundled opaque simulator. -/
noncomputable def x3dhSimR :
    Simulator (OEvR W) (OOutR S W K) (FEv K) (FOut K) outerViewR subView :=
  Simulator.ofMultiHybrid (simProtR G) (simProtR_opaque G)

end SimOpaque

section SimWorld

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The steps of the simulated world with a reveal do not touch the heap. -/
theorem simWorldR_pureNF :
    ∀ t e, PureNF (((simProtR (K := K) G).withSub (F_AKE (SPComp.sample K) true)).step t e) :=
  withSub_pureNF _ _ F_AKE_pureNF (simStartR_pureNF G)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)

/-- **The simulated game with a reveal**: the oracle game of the simulator running with
`F_AKE`. -/
noncomputable def simGameR : KeyedGame (OEvR W) (OOutR S W K) :=
  pureGame ((simProtR (K := K) G).withSub (F_AKE (SPComp.sample K) true)) (simWorldR_pureNF G)

/-- **The simulated world with a reveal as an oracle game.** -/
theorem simWorldR_realizes :
    Realizes ((OProt.oracle (Q := OEvR W) (A := OOutR S W K)).sys (simGameR G))
      ((simProtR (K := K) G).withSub (F_AKE (SPComp.sample K) true)) (fun _ _ => 0) :=
  pureGame_realizes _ _

/-- On the events of `OEv W`, the oracle of the simulated game with a reveal is the oracle of
`simGame` with the output embedded. -/
theorem simGameR_oracle_inl (t : SimSt S W K × St K) (e : OEv W) :
    (simGameR G).oracle () t (.inl e) =
      ((simGame G).oracle () t e).map (Prod.map Sum.inl id) := by
  have h : ((simProtR (K := K) G).withSub (F_AKE (SPComp.sample K) true)).step t (.inl e) =
      liftPMF (((simWorld_pureNF G t e).pmf).map fun p => (p.1, (Sum.inl p.2 : OOutR S W K))) := by
    rw [simWorldR_step_inl]
    conv_lhs => rw [(simWorld_pureNF G t e).eq_liftPMF]
    exact map_liftPMF _ _
  change ((simWorldR_pureNF G t (.inl e)).pmf).map Prod.swap =
    ((simWorld_pureNF G t e).pmf.map Prod.swap).map (Prod.map Sum.inl id)
  rw [pmf_eq_of_eq_liftPMF (simWorldR_pureNF G t (.inl e)) h, PMF.map_comp, PMF.map_comp]
  rfl

/-- On a reveal, the oracle of the simulated game keeps the state and answers the session secret
of the simulator's copy. -/
theorem simGameR_oracle_inr (t : SimSt S W K × St K) (x : Inst) :
    (simGameR G).oracle () t (.inr x) = PMF.pure (Sum.inr (t.1.1.eph x), t) := by
  have h : ((simProtR (K := K) G).withSub (F_AKE (SPComp.sample K) true)).step t (.inr x) =
      liftPMF (PMF.pure (t, (Sum.inr (t.1.1.eph x) : OOutR S W K))) := by
    rw [simWorldR_step_inr, liftPMF_pure]
  change ((simWorldR_pureNF G t (.inr x)).pmf).map Prod.swap = _
  rw [pmf_eq_of_eq_liftPMF (simWorldR_pureNF G t (.inr x)) h, PMF.pure_map]
  rfl

end SimWorld

section Joint

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

open Classical in
/-- **The joint world with a reveal, answering with the real output.** On the events of
`OEv W` it is `jointReal`. A reveal reads the session secret of the real state and of the
simulator's copy, keeps the state, and sets the flag when the two differ. -/
noncomputable def jointRealR (s : JSt S W K) : OEvR W → PMF (OOutR S W K × JSt S W K)
  | .inl e => (jointReal G s e).map (Prod.map Sum.inl id)
  | .inr x => PMF.pure (.inr (s.1.2.eph x),
      (s.1, decide (s.1.2.eph x ≠ s.1.1.1.1.eph x)))

open Classical in
/-- **The joint world with a reveal, answering with the simulated output.** -/
noncomputable def jointSimR (s : JSt S W K) : OEvR W → PMF (OOutR S W K × JSt S W K)
  | .inl e => (jointSim G s e).map (Prod.map Sum.inl id)
  | .inr x => PMF.pure (.inr (s.1.1.1.1.eph x),
      (s.1, decide (s.1.2.eph x ≠ s.1.1.1.1.eph x)))

/-- The bad transitions of the joint world with a reveal: the outputs of the two worlds
differed. -/
def JointBadR (_ : JSt S W K) (_ : OEvR W) (x : OOutR S W K × JSt S W K) : Prop :=
  x.2.2 = true

instance (s : JSt S W K) (e : OEvR W) (x : OOutR S W K × JSt S W K) :
    Decidable (JointBadR s e x) :=
  inferInstanceAs (Decidable (x.2.2 = true))

open Classical in
/-- The two answers of the joint world with a reveal agree on every outcome whose outputs did not
differ. -/
theorem jointRealR_apply_eq (s : JSt S W K) (e : OEvR W) (x : OOutR S W K × JSt S W K)
    (hx : x.2.2 = false) : jointRealR G s e x = jointSimR G s e x := by
  cases e with
  | inl e =>
    simp only [jointRealR, jointSimR, PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases h : x = Prod.map Sum.inl id a
    · have ha : a.2.2 = false := by rw [h] at hx; exact hx
      simp only [h, ite_true]
      exact jointReal_apply_eq G s e a ha
    · simp only [h, ite_false]
  | inr y =>
    by_cases h : s.1.2.eph y = s.1.1.1.1.eph y
    · simp only [jointRealR, jointSimR, h]
    · have hne : x ≠ (Sum.inr (s.1.2.eph y), (s.1, decide (s.1.2.eph y ≠ s.1.1.1.1.eph y))) := by
        rintro rfl
        simp [h] at hx
      have hne' : x ≠ (Sum.inr (s.1.1.1.1.eph y),
          (s.1, decide (s.1.2.eph y ≠ s.1.1.1.1.eph y))) := by
        rintro rfl
        simp [h] at hx
      simp only [jointRealR, jointSimR, PMF.pure_apply, hne, hne', ite_false]

/-- The real part of `jointRealR` is the real game with a reveal. -/
theorem jointRealR_map (s : JSt S W K) (e : OEvR W) :
    (jointRealR G s e).map (Prod.map id fun s' => s'.1.2) =
      (realGameR (K := K) G).oracle () s.1.2 e := by
  cases e with
  | inl e =>
    simp only [jointRealR, realGameR, PMF.map_comp]
    rw [← jointReal_map G s e, PMF.map_comp]
    rfl
  | inr x => simp [jointRealR, realGameR, PMF.pure_map]

/-- The simulated part of `jointSimR` is the simulated game with a reveal. -/
theorem jointSimR_map (s : JSt S W K) (e : OEvR W) :
    (jointSimR G s e).map (Prod.map id fun s' => s'.1.1) = (simGameR G).oracle () s.1.1 e := by
  cases e with
  | inl e =>
    rw [simGameR_oracle_inl, ← jointSim_map G s e]
    simp only [jointSimR, PMF.map_comp]
    exact (PMF.map_comp (Prod.map id (fun s' : JSt S W K => s'.1.1)) (jointSim G s e)
      (Prod.map Sum.inl id)).symm
  | inr x => simp [jointSimR, simGameR_oracle_inr, PMF.pure_map]

/-- **The experiment of differing outputs, with a reveal.** -/
noncomputable def diffGameR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) : PMF Bool :=
  (OracleAdv.run (OracleAdv.flagWhen JointBadR (jointSimR G)) B (jointInit, false)).map
    fun y => y.2.2

/-- **Real versus simulated X3DH with a reveal, up to differing outputs.** -/
theorem x3dhR_advantage_le_diffGameR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    KeyedGame.advantage (realGameR (K := K) G) (simGameR G) B ≤ diffGameR G B true := by
  have hagree : ∀ (s : JSt S W K) (e : OEvR W) (x : OOutR S W K × JSt S W K),
      ¬ JointBadR s e x → jointRealR G s e x = jointSimR G s e x :=
    fun s e x hx => jointRealR_apply_eq G s e x (by simpa [JointBadR] using hx)
  have h := absDiff_run_le_flag_of_joint ((realGameR (K := K) G).oracle ())
    ((simGameR (K := K) G).oracle ()) (jointRealR G) (jointSimR G) JointBadR
    (fun s' => s'.1.2) (fun s' => s'.1.1) (fun s e => jointRealR_map G s e)
    (fun s e => jointSimR_map G s e) hagree B jointInit
  have hF : ((OracleAdv.run (OracleAdv.flagWhen JointBadR (jointSimR G)) B
      (jointInit, false)).map fun y => y.2.2) true =
      (OracleAdv.run (OracleAdv.flagWhen JointBadR (jointSimR G)) B
        (jointInit, false)).toOuterMeasure {y | y.2.2 = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hacc₁ : (realGameR (K := K) G).accept B =
      ((OracleAdv.run ((realGameR (K := K) G).oracle ()) B jointInit.1.2).map Prod.fst) true := by
    unfold KeyedGame.accept
    erw [PMF.pure_bind]
    rfl
  have hacc₂ : (simGameR (K := K) G).accept B =
      ((OracleAdv.run ((simGameR (K := K) G).oracle ()) B jointInit.1.1).map Prod.fst) true := by
    unfold KeyedGame.accept
    erw [PMF.pure_bind]
    rfl
  rw [KeyedGame.advantage, hacc₁, hacc₂, diffGameR, hF]
  exact h

open Classical in
/-- **The bad-event experiment with a reveal**: the experiment outputs whether `DH1Hit` held in
the simulated world after some step. -/
noncomputable def badGameR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) : PMF Bool :=
  (OracleAdv.run (OracleAdv.flagWhen (fun _ _ x => DH1Hit G x.2.1.1.1) (jointSimR G)) B
    (jointInit, false)).map fun y => y.2.2

open Classical in
/-- **A step of the joint world with a reveal under the invariant**: either the bad event holds
after the step, or the outputs of the two worlds are equal and the invariant holds after the
step. On a reveal the outputs are the session secrets of the real state and of the simulator's
copy, equal by `Inv.eph`; the state is kept. -/
theorem stepR_inv (s : JSt S W K) (hs : InvJ G s.1) (e : OEvR W) :
    ∀ x ∈ (jointSimR G s e).support,
      DH1Hit G x.2.1.1.1 ∨ (¬ JointBadR s e x ∧ InvJ G x.2.1) := by
  intro x hx
  cases e with
  | inl e =>
    simp only [jointSimR, jointSim, PMF.support_map, Set.mem_image] at hx
    obtain ⟨y, ⟨r, -, rfl⟩, rfl⟩ := hx
    rcases step_inv G s.1 hs e r with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, h2⟩
      simp [JointBadR, h1]
  | inr y =>
    simp only [jointSimR, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    refine Or.inr ⟨?_, hs⟩
    simp [JointBadR, hs.eph]

open Classical in
/-- **Differing outputs imply the bad event, with a reveal.** -/
theorem diffGameR_le_badGameR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    diffGameR G B true ≤ badGameR G B true := by
  unfold diffGameR badGameR
  simp only [map_flag_apply]
  exact OracleAdv.run_flagWhen_le_of_inv (jointSimR G) JointBadR
    (fun _ _ x => DH1Hit G x.2.1.1.1) (fun s => InvJ G s.1)
    (fun s e hs x hx => stepR_inv G s hs e x hx) B jointInit (inv_init G)

/-- **Real versus simulated X3DH with a reveal, up to the bad event.** -/
theorem x3dhR_advantage_le_badGameR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    KeyedGame.advantage (realGameR (K := K) G) (simGameR G) B ≤ badGameR G B true :=
  (x3dhR_advantage_le_diffGameR G B).trans (diffGameR_le_badGameR G B)

end Joint

section Square

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- **X3DH with a reveal of the session secret realizes `F_AKE` behind `x3dhSimR`, in
oracle-game form.** The real protocol `x3dhRealR G` has the events of the real X3DH protocol and
a reveal of the session secret of an instance. The statement is against `F_AKE` itself: the
simulator answers a reveal from its copy of the real state and makes no call. -/
theorem x3dhR_realizesSim_oracleGame :
    RealizesSim (x3dhRealR (K := K) G) (F_AKE (SPComp.sample K) true) (x3dhSimR G)
      (fun _ Z => KeyedGame.advantage (realGameR (K := K) G) (simGameR G)
        (OProt.oracle.reduction Z)) :=
  fun ζ Z => le_of_le_of_eq
    ((Realizes.trans
      (Realizes.ofOracleGame OProt.oracle (realGameR (K := K) G) (simGameR G))
      (simWorldR_realizes G)) ζ Z) (add_zero _)

end Square

/-! ## The reduction with a reveal -/

section Red

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W) (a b : PartyId) (O : W → W → W → Bool) (X Y : W)

/-- **A step of the world of the reduction with a reveal**: `stepR` on the events of `OEv W`;
a reveal keeps the state and answers the session secret of the copy, which the world of the
reduction holds as a value. -/
def stepRR (t : RSim S W K × St K) :
    OEvR W → Draw S K × K → (RSim S W K × St K) × OOutR S W K
  | .inl e, r => ((stepR G a b O X Y t e r).1, .inl (stepR G a b O X Y t e r).2)
  | .inr x, _ => (t, .inr (t.1.1.eph x))

/-- The oracle of the world of the reduction with a reveal. -/
noncomputable def oracleRR (t : RSim S W K × St K) (e : OEvR W) :
    PMF (OOutR S W K × (RSim S W K × St K)) :=
  (PMF.uniformFintype (Draw S K × K)).map fun r => (stepRR G a b O X Y t e r).swap

/-- The answer of the world of the reduction with a reveal to the query `e` as a program. -/
noncomputable def implRR (t : RSim S W K × St K) (e : OEvR W) :
    OracleAdv Empty Empty (OOutR S W K × (RSim S W K × St K)) :=
  .rand (PMF.uniformFintype (Draw S K × K)) fun r =>
    .ret ((stepRR G a b O X Y t e r).2, (stepRR G a b O X Y t e r).1)

/-- **The output distribution of the reduction with a reveal**: the extraction from the final
state of a run of the oracle adversary `B` against the world of the reduction with a reveal. -/
noncomputable def gdhOutR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) : PMF W :=
  (OracleAdv.run (fun (_ : Unit) (q : Empty) => q.elim)
    (stepRedD (fun _ _ => PMF.uniformFintype (Draw S K × K)) (stepRR G a b O X Y)
      (fun t => extractR G a b O X Y t.1.1) B rInitR) ()).map Prod.fst

/-- **The output distribution of the reduction with a reveal** is the extraction from the final
state of a run of `B` against the world of the reduction with a reveal. -/
theorem gdhOutR_eq (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    gdhOutR G a b O X Y B =
      (OracleAdv.run (oracleRR G a b O X Y) B rInitR).map
        fun z => extractR G a b O X Y z.2.1.1 := by
  have hO : ∀ (t : RSim S W K × St K) (e : OEvR W),
      (oracleRR G a b O X Y t e).map (Prod.map id fun t => (t, ())) =
        OracleAdv.simOracle (implRR G a b O X Y) (fun (_ : Unit) (q : Empty) => q.elim)
          (t, ()) e := by
    intro t e
    simp only [OracleAdv.simOracle, implRR, oracleRR, OracleAdv.run_rand, OracleAdv.run_ret,
      PMF.map_comp, PMF.map_bind, PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm
  unfold gdhOutR stepRedD
  change (OracleAdv.run _ ((OracleAdv.simulate (implRR G a b O X Y) B rInitR).bind
    fun p => .ret (extractR G a b O X Y p.2.1.1)) ()).map Prod.fst = _
  rw [OracleAdv.run_bind, OracleAdv.run_simulate,
    ← OracleAdv.run_map_state _ _ (fun t => (t, ())) hO]
  simp only [PMF.map_comp, PMF.bind_map, OracleAdv.run_ret, PMF.map_bind, Function.comp_def,
    PMF.pure_map]
  exact PMF.bind_pure_comp _ _

end Red

/-- **The gap Diffie–Hellman reduction with a reveal** for the pair `(a, b)`: it runs the oracle
adversary `B` against the world of the reduction with a reveal and outputs `extractR`. -/
noncomputable def gdhRedR {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
    [Nonempty K] [Inhabited K] (G : DHGroup S W) (a b : PartyId)
    (B : OracleAdv (OEvR W) (OOutR S W K) Bool) : GapDH_Adversary W :=
  fun O X Y => liftPMF (gdhOutR G a b O X Y B)

section Output

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W) (a b : PartyId)

/-- **The advantage of the reduction with a reveal** as a probability over the challenge
exponents. -/
theorem gapDH_advantage_gdhRedR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    GapDH_Advantage (gapDHDef G) (gdhRedR G a b B) =
      ((PMF.uniformFintype S).bind fun x => (PMF.uniformFintype S).bind fun y =>
        (gdhOutR G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
          fun c => decide (c = G.pub (x * y))) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  have hk : (gapDHDef G).keygen =
      liftPMF ((PMF.uniformFintype S).map fun s => (G.pub s, G.pub s)) := rfl
  simp only [SPComp.monad_bind_eq, gdhRedR, hk]
  rw [liftPMF_bind_apply, PMF.bind_map]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.map_comp, cdh_pub]
  exact PMF.bind_pure_comp _ _

end Output

/-! ## The bad event of a pair with a reveal -/

section Pair

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W) (a b : PartyId) (x y : S)

/-- The oracle of the simulated game with a reveal on the states of the simulated world. -/
noncomputable def simOR (t : SimSt S W K × St K) (e : OEvR W) :
    PMF (OOutR S W K × (SimSt S W K × St K)) :=
  (simGameR G).oracle () t e

/-- A step of the simulated world with a reveal, with the shifted draw: `simWorldD` at the
shifted draw on the events of `OEv W`; a reveal keeps the state. -/
def simStepRR (t : SimSt S W K × St K) :
    OEvR W → Draw S K × K → OOutR S W K × (SimSt S W K × St K)
  | .inl e, r => (.inl (simWorldD G t e (transW a b x y t e r)).2,
      (simWorldD G t e (transW a b x y t e r)).1)
  | .inr z, _ => (.inr (t.1.1.eph z), t)

/-- **The simulated world with a reveal and shifted draws is the simulated world.** -/
theorem simOR_eq_trans (t : SimSt S W K × St K) (e : OEvR W) :
    simOR G t e = (PMF.uniformFintype (Draw S K × K)).map (simStepRR G a b x y t e) := by
  cases e with
  | inl e =>
    unfold simOR
    rw [simGameR_oracle_inl, simGame_oracle_eq_trans G a b x y t e]
    exact PMF.map_comp (fun r => (simWorldD G t e (transW a b x y t e r)).swap)
      (PMF.uniformFintype (Draw S K × K)) (Prod.map Sum.inl id)
  | inr z =>
    unfold simOR
    rw [simGameR_oracle_inr]
    exact (PMF.map_const _ _).symm

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- A step of the world of the reduction with a reveal never reduces the table or the secrets
`Mono` compares. -/
theorem mono_stepRR (O : W → W → W → Bool) (X Y : W) (t : RSim S W K × St K) (e : OEvR W)
    (r : Draw S K × K) : Mono t.1.1 (stepRR G a b O X Y t e r).1.1.1 := by
  cases e with
  | inl e => exact mono_stepR G a b O X Y t e r
  | inr z => exact mono_refl _

open Classical in
/-- **The bad event of the pair `(a, b)` in the simulated world with a reveal.** -/
noncomputable def pairBadR (B : OracleAdv (OEvR W) (OOutR S W K) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (fun _ _ z => DH1HitAB G a b z.2.1) (simOR G)) B
    (simInit, false)).toOuterMeasure {y | y.2.2 = true}

open Classical in
/-- **The bad event of a pair at fixed challenge exponents, with a reveal**, is at most the
probability that the reduction outputs the Diffie–Hellman value. The coupling of a reveal is
`RelC.eph`: the session secrets of the two worlds are equal. -/
theorem pairBadR_le_red (B : OracleAdv (OEvR W) (OOutR S W K) Bool) (x y : S) :
    pairBadR G a b B ≤ ((gdhOutR G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
      fun c => decide (c = G.pub (x * y))) true := by
  have hO : simOR G = fun t e => (PMF.uniformFintype (Draw S K × K)).map
      (simStepRR G a b x y t e) :=
    funext fun t => funext fun e => simOR_eq_trans G a b x y t e
  have h₁ := flag_le_of_coupling
    (simStepRR G a b x y)
    (fun t e r => (stepRR G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) t e r).swap)
    (RelW G a b x y) (fun t => Stop a b t.1) (fun t => DH1HitAB G a b t.1) (Bad2 G a b x y)
    (fun t e r h => by
      cases e with
      | inl e => exact stop_simWorldD G a b t e _ h
      | inr z => exact h)
    (fun t h hb => by
      obtain ⟨_, _, _, _, _, _, _, _, _, ha, hb', _⟩ := hb
      rcases h with h | h <;> simp_all)
    (fun t₁ t₂ h hb => bad2_of_rel G a b x y h hb)
    (fun t₁ t₂ e r h => by
      cases e with
      | inl e =>
        rcases step_rel G a b x y h e r with hs | ⟨h1, h2⟩
        · exact Or.inl hs
        · exact Or.inr ⟨congrArg Sum.inl h1, h2⟩
      | inr z =>
        have he : t₁.1.1.eph = t₂.1.1.eph :=
          (h.1 : RelC G a b x y t₁.1.1 t₁.1.2.1 t₁.1.2.2 t₂.1.1 t₂.1.2.1 t₂.1.2.2).eph
        refine Or.inr ⟨?_, h⟩
        change (Sum.inr (t₁.1.1.eph z) : OOutR S W K) = Sum.inr (t₂.1.1.eph z)
        rw [he])
    B simInit rInitR (relW_init G a b x y)
  have h₂ := run_flag_le_final (oracleRR G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y))
    (Bad2 G a b x y) (fun t e hb z hz => by
      simp only [oracleRR, PMF.support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact hb.mono G a b x y (mono_stepRR G a b _ _ _ t e r)) B rInitR
  unfold pairBadR
  rw [hO]
  refine h₁.trans (h₂.trans ?_)
  rw [gdhOutR_eq, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z hz => ?_
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, decide_eq_true_eq]
  exact extractR_of_bad2 G a b x y hz.1

/-- **The bad event of a pair is a gap Diffie–Hellman problem, with a reveal**: its probability
is at most the advantage of the reduction `gdhRedR G a b B`. -/
theorem pairBadR_le_gapDH (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    pairBadR G a b B ≤ GapDH_Advantage (gapDHDef G) (gdhRedR G a b B) := by
  rw [gapDH_advantage_gdhRedR, PMF.bind_apply]
  calc pairBadR G a b B = ∑' x : S, PMF.uniformFintype S x *
        ∑' y : S, PMF.uniformFintype S y * pairBadR G a b B := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      gcongr
      rw [PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun y => ?_
      gcongr
      exact pairBadR_le_red G a b B x y

end Pair

/-! ## Finitely many parties, and the square -/

section Names

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- An event with a reveal names parties of `P` where the event of `OEv W` does; a reveal is
unconstrained. -/
def EvInR (P : Finset PartyId) : OEvR W → Prop
  | .inl e => EvIn P e
  | .inr _ => True

/-- **The finite-party predicate with a reveal.** -/
def NamesInR {α : Type} (P : Finset PartyId) (B : OracleAdv (OEvR W) (OOutR S W K) α) : Prop :=
  AllQ (EvInR P) B

open Classical in
/-- The bad-event experiment with a reveal is the flag of `DH1Hit` in the simulated world. -/
theorem badGameR_eq_sim (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    badGameR G B true =
      (OracleAdv.run (OracleAdv.flagWhen (fun _ _ z => DH1Hit G z.2.1) (simOR G))
        B (simInit, false)).toOuterMeasure {y | y.2.2 = true} := by
  have hJ : ∀ (s : JSt S W K) (e : OEvR W),
      (jointSimR G s e).map (Prod.map id fun s' => s'.1.1) = simOR G s.1.1 e :=
    jointSimR_map G
  have hO : ∀ (st : JSt S W K × Bool) (d : OEvR W),
      (OracleAdv.flagWhen (fun _ _ x => DH1Hit G x.2.1.1.1) (jointSimR G) st d).map
          (Prod.map id fun st => (st.1.1.1, st.2)) =
        OracleAdv.flagWhen (fun _ _ z => DH1Hit G z.2.1) (simOR G) (st.1.1.1, st.2) d := by
    intro st d
    simp only [OracleAdv.flagWhen]
    rw [← hJ st.1 d, PMF.map_comp, PMF.map_comp]
    rfl
  unfold badGameR
  rw [map_flag_apply]
  have h := congrArg (fun p => PMF.toOuterMeasure p {y | y.2.2 = true})
    (OracleAdv.run_map_state _ _ _ hO B (jointInit, false))
  simp only [PMF.toOuterMeasure_map_apply] at h
  exact h

open Classical in
/-- **The bad event of the X3DH square with a reveal under the gap Diffie–Hellman assumption.**
For an oracle adversary `B` that names only parties of the finite set `P`, the probability of
`DH1Hit` is at most the sum over the pairs `(a, b)` of `P` of the gap Diffie–Hellman
advantages of the reductions `gdhRedR G a b B`. -/
theorem badGameR_le_gapDH (P : Finset PartyId) (B : OracleAdv (OEvR W) (OOutR S W K) Bool)
    (hB : NamesInR P B) :
    badGameR G B true ≤ ∑ a ∈ P, ∑ b ∈ P, GapDH_Advantage (gapDHDef G) (gdhRedR G a b B) := by
  rw [badGameR_eq_sim]
  have hI : ∀ (t : SimSt S W K × St K) (e : OEvR W), InvP P t.1.1 → EvInR P e →
      ∀ x ∈ (simOR G t e).support, InvP P x.2.1.1 := by
    intro t e ht he x hx
    cases e with
    | inl e =>
      rw [simOR, simGameR_oracle_inl] at hx
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      rw [simGame_oracle_eq] at hy
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      change InvP P (simWorldD G t e r).1.1.1
      simp only [simWorldD]
      rw [stop_drive0D _ _ (fun _ _ => rfl)]
      exact invP_simStartD G t.1 e r.1 ht he
    | inr z =>
      rw [simOR, simGameR_oracle_inr, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ht
  have h₁ := run_flag_le_of_inv_on (simOR G) (EvInR P) (fun t => InvP P t.1.1)
    (fun t => DH1Hit G t.1) (fun t => ∃ ab ∈ P ×ˢ P, DH1HitAB G ab.1 ab.2 t.1) hI
    (fun t ht hd => dh1Hit_pair G ht hd) B hB simInit (invP_init P)
  have h₂ := run_flag_union_le (simOR G) (fun ab t => DH1HitAB G ab.1 ab.2 t.1) (P ×ˢ P) B
    simInit
  have h₃ : ∑ ab ∈ P ×ˢ P, pairBadR G ab.1 ab.2 B ≤
      ∑ ab ∈ P ×ˢ P, GapDH_Advantage (gapDHDef G) (gdhRedR G ab.1 ab.2 B) :=
    Finset.sum_le_sum fun ab _ => pairBadR_le_gapDH G ab.1 ab.2 B
  exact (h₁.trans (h₂.trans h₃)).trans_eq (Finset.sum_product _ _ _)

open Classical in
/-- **The bound of the X3DH square with a reveal** at the oracle adversary `B` and the finite
set of parties `P`: the sum over the pairs of `P` of the gap Diffie–Hellman advantages of
`gdhRedR`, when `B` names only parties of `P`, and `⊤` otherwise. It has the form of
`gdhBound`; the reductions are those of the interface with a reveal. -/
noncomputable def gdhBoundR (P : Finset PartyId) (B : OracleAdv (OEvR W) (OOutR S W K) Bool) :
    ℝ≥0∞ :=
  if NamesInR P B then ∑ a ∈ P, ∑ b ∈ P, GapDH_Advantage (gapDHDef G) (gdhRedR G a b B)
  else ⊤

/-- **X3DH with a reveal of the session secret realizes `F_AKE` behind `x3dhSimR` under the
gap Diffie–Hellman assumption.** For every finite set of parties `P` and every environment
`Z` whose oracle reduction names only parties of `P`, the distance between the real protocol
`x3dhRealR G` and the simulator running with `F_AKE` is at most the sum over the pairs of `P`
of the gap Diffie–Hellman advantages of the reductions `gdhRedR`; the bound is `⊤` for the
other environments. -/
theorem x3dhR_realizesSim_gapDH (P : Finset PartyId) :
    RealizesSim (x3dhRealR (K := K) G) (F_AKE (SPComp.sample K) true) (x3dhSimR G)
      (fun _ Z => gdhBoundR G P
        ((OProt.oracle (Q := OEvR W) (A := OOutR S W K)).reduction Z)) :=
  fun ζ Z => (x3dhR_realizesSim_oracleGame G ζ Z).trans (by
    by_cases hN : NamesInR P ((OProt.oracle (Q := OEvR W) (A := OOutR S W K)).reduction Z)
    · simp only [gdhBoundR, hN, ↓reduceIte]
      exact (x3dhR_advantage_le_badGameR G _).trans (badGameR_le_gapDH G P _ hN)
    · simp only [gdhBoundR, hN, ↓reduceIte]
      exact le_top)

end Names

end CatCrypt.Crypto.AKE.X3DHSquareReveal
