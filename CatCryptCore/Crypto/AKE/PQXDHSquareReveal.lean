/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.PQXDHSquareGDH

/-!
# PQXDH with a reveal of the session secret

`PQXDHSquare` states that PQXDH realizes `F_AKE` behind a simulator, and `PQXDHSquareHops` and
`PQXDHSquareGDH` bound the distance by gap Diffie–Hellman advantages. This module adds to the
adversary interface of the real protocol one event, the reveal of the session secret of an
instance: the ephemeral secret of an initiator session, the one-time prekey secret of a responder
session, as in `X3DHSquareReveal`. The KEM secret key of a responder session is not revealed. The
statement is against `F_AKE` itself.

**Interface.** The events of the real protocol with a reveal are `OEv W SS C ⊕ Inst` (`OEvR`) and
its outputs `OOut S W K PK C ⊕ Option S` (`OOutR`). The real protocol `pqxdhRealR` answers an
event of `OEv W SS C` as `realGame` does, and a reveal of `x` with the session secret of `x` in its
state,
which it keeps. The simulator `pqxdhSimR` answers an event of `OEv W SS C` as `pqxdhSim` does. It
answers a reveal from its copy of the real state and makes no call to `F_AKE`.

**Hops.** The state types, the draw type, the invariant `PInv` and the relation `RelCP` are those of
`PQXDHSquareHops` and `PQXDHSquareGDH`. A reveal reads `x.eph`, on which `PInv.eph` and
`RelCP.eph` are equalities, and writes no component of the state:
* `stepR_inv` is `step_inv` on the events of `OEv W SS C`; on a reveal the outputs are equal by
  `PInv.eph` and the invariant is kept.
* The coupling of `pairBadR_le_red` is `step_relP` on the events of `OEv W SS C`; on a reveal the
  outputs are equal by `RelCP.eph`. The reduction `pqGdhRedR` holds the session secrets as values.
* The bad event `PQHit` reads the record of delivered encapsulations, which the projection to the
  simulated world drops; the flag of `PQHit` in the joint world is bounded by the flag of
  `PQDH1Hit` in the simulated world through `pqHit_dh1`.

**Bound.** `gdhBoundPR N B` has the form of `gdhBoundP`: the sum over the pairs of `N` of the gap
Diffie–Hellman advantages of the reductions, and `⊤` for an adversary that names parties outside
`N`. The reductions are `pqGdhRedR`, which take adversaries over the interface with a reveal, so
`gdhBoundP` itself does not apply to them. No term is added.

## Main definitions

* `OEvR`, `OOutR`: the interface with a reveal.
* `realGameR`, `pqxdhRealR`: the real game and the real protocol with a reveal.
* `simProtR`, `pqxdhSimR`, `simGameR`: the simulator and the simulated game with a reveal.
* `jointRealR`, `jointSimR`: the joint world with a reveal.
* `pqGdhRedR`, `gdhBoundPR`: the reduction and the bound.

## Main results

* `simProtR_opaque`: opacity of the simulator with a reveal.
* `pqxdhR_realizesSim_oracleGame`: realization in oracle-game form.
* `stepR_inv`: the invariant under a step of the joint world, with a reveal.
* `pqxdhR_advantage_le_badGameR`: the advantage is at most the probability of `PQHit`.
* `pairBadR_le_red`, `badGameR_le_gapDH`: the bad event under the gap Diffie–Hellman assumption.
* `pqxdhR_realizesSim_gapDH`: PQXDH with a reveal realizes `F_AKE` behind `pqxdhSimR` with the
  bound `gdhBoundPR`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.PQXDHSquareReveal

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure withSub_pureNF pureGame
  pureGame_realizes)
open CatCrypt.Crypto.AKE.X3DHSquare (Inp aliceInp bobInp RSt ROut Named keyed ephPubOf opkOf
  rInit FEv FOut subView F_AKE_pureNF)
open CatCrypt.Crypto.AKE.X3DHSquareHops (pmf_eq_of_eq_liftPMF drive0D Draw ltD fStepD skRec
  InpShape DhOk Exp
  ltD_lt_mono ltD_lt_self ltD_st ltD_eph ltD_ro pollStep_fst lookup_cons)
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef ddhOracle_pub cdh_pub
  toOuterMeasure_le_one run_flag_true_one run_flag_le_final run_flag_union_le
  run_flag_le_of_inv_on stop_drive0D stepRedD)
open CatCrypt.Crypto.AKE.PQXDHSquare
open CatCrypt.Crypto.AKE.PQXDHSquareHops
open CatCrypt.Crypto.AKE.PQXDHSquareGDH
open CatCrypt.Crypto.KEM.Games (Scheme)
open CatCrypt.Crypto.OracleGameUpToBad
open PubView (eqView)
open scoped ENNReal

/-! ## The interface with a reveal -/

/-- The events of the real protocol with a reveal: the events of `OEv W SS C`, and the reveal of
the session secret of an instance. -/
abbrev OEvR (W SS C : Type) := OEv W SS C ⊕ Inst

/-- The outputs of the real protocol with a reveal: the outputs of `OOut S W K PK C`, and the
session secret of the instance, if it has one. -/
abbrev OOutR (S W K PK C : Type) := OOut S W K PK C ⊕ Option S

section Game

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- **The real PQXDH game with a reveal**: the oracle of `realGame` on the events of
`OEv W SS C`, and on the reveal of an instance the session secret of its record in the state,
which the state keeps. -/
noncomputable def realGameR : KeyedGame (OEvR W SS C) (OOutR S W K PK C) where
  Key := Unit
  State := PSt S W K PK SK SS C
  keyDist := PMF.pure ()
  oracle _ s
    | .inl e => ((realGame (K := K) P G).oracle () s e).map (Prod.map Sum.inl id)
    | .inr x => PMF.pure (.inr (s.x.eph x), s)
  init := pInit

/-- **The real PQXDH protocol with a reveal of the session secret**, as a system. -/
noncomputable def pqxdhRealR :=
  (OProt.oracle (Q := OEvR W SS C) (A := OOutR S W K PK C)).sys (realGameR (K := K) P G)

end Game

section Sim

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- The start of an activation of the simulator with a reveal: `simStart` on the events of
`OEv W SS C`, and on the reveal of an instance the session secret of the simulator's copy. -/
noncomputable def simStartR (s : SimSt S W K PK SK SS C) :
    OEvR W SS C → SPComp (SimSt S W K PK SK SS C × (FEv K ⊕ OOutR S W K PK C))
  | .inl e => SPComp.map (fun p => (p.1, Sum.map id Sum.inl p.2)) (simStart (kemOps P) G s e)
  | .inr x => SPComp.pure (s, .inr (.inr (s.1.x.eph x)))

/-- The start of the simulator with a reveal neither touches the heap nor fails. -/
theorem simStartR_pureNF (s : SimSt S W K PK SK SS C) (e : OEvR W SS C) :
    PureNF (simStartR P G s e) := by
  cases e with
  | inl e => exact (simStart_pureNF (kemOps P) G s e).map _
  | inr x => exact pureNF_pure _

/-- **The PQXDH simulator with a reveal** as a multi-call simulator over `F_AKE`: the simulator
`simProt` on the events of `OEv W SS C`, and the session secret of its copy on a reveal. -/
noncomputable def simProtR :
    MultiHybrid (SimSt S W K PK SK SS C) (OEvR W SS C) (OOutR S W K PK C) (FEv K) (FOut K) where
  init := (pInit, fun _ => none, .fwd)
  fuel := 0
  start := simStartR P G
  resume s o := SPComp.pure ((s.1, s.2.1, .fwd), .inr (.inl (simOut s.2.2 o)))
  finish s o := SPComp.pure ((s.1, s.2.1, .fwd), .inl (simOut s.2.2 o))
  start_noFail s e := (simStartR_pureNF P G s e).2
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

/-- The step of the simulator with a reveal running with `F_AKE`, on an event of
`OEv W SS C`, is the step of `simProt` with the output embedded. -/
theorem simWorldR_step_inl (t : SimSt S W K PK SK SS C × St K) (e : OEv W SS C) :
    ((simProtR P G).withSub (F_AKE (SPComp.sample K) true)).step t (.inl e) =
      SPComp.map (fun p => (p.1, (Sum.inl p.2 : OOutR S W K PK C)))
        (((simProt P G).withSub (F_AKE (SPComp.sample K) true)).step t e) := by
  simp only [MultiHybrid.withSub, simProtR, simStartR, simProt, simProtK, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨s', g | o⟩ <;> simp [MultiHybrid.drive, SPComp.bind_assoc, SPComp.pure_bind]

/-- The step of the simulator with a reveal running with `F_AKE`, on a reveal, keeps the state
and outputs the session secret of the simulator's copy. -/
theorem simWorldR_step_inr (t : SimSt S W K PK SK SS C × St K) (x : Inst) :
    ((simProtR P G).withSub (F_AKE (SPComp.sample K) true)).step t (.inr x) =
      SPComp.pure (t, (Sum.inr (t.1.1.x.eph x) : OOutR S W K PK C)) := by
  simp [MultiHybrid.withSub, simProtR, simStartR, MultiHybrid.drive, SPComp.pure_bind]

end Sim

section Views

variable {S W K PK SS C : Type}

/-- The view of the real interface with a reveal: the view of `OEv W SS C`, and equal reveals and
session secrets. -/
abbrev outerViewR : PubView (OEvR W SS C) (OOutR S W K PK C) :=
  (outerView (S := S) (W := W) (K := K) (PK := PK) (SS := SS) (C := C)).sum eqView

/-- Events related by the view of the real interface are equal. -/
theorem outerView_ev_eq {e e' : OEv W SS C}
    (he : (outerView (S := S) (K := K) (PK := PK)).ev e e') : e = e' := by
  cases he with
  | inl h => exact congrArg Sum.inl h
  | inr h => exact congrArg Sum.inr h

/-- Events related by the view of the real interface with a reveal are equal. -/
theorem outerViewR_ev_eq {e e' : OEvR W SS C}
    (he : (outerViewR (S := S) (K := K) (PK := PK)).ev e e') : e = e' := by
  cases he with
  | inl h => exact congrArg Sum.inl (outerView_ev_eq h)
  | inr h => exact congrArg Sum.inr h

/-- Every decision is related to itself. -/
theorem stepRel_reflR (d : FEv K ⊕ OOutR S W K PK C) :
    PubView.StepRel (outerViewR (S := S) (W := W) (SS := SS)) subView d d := by
  rcases d with (h | a) | ((o | o) | z)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl (Sum.LiftRel.inl trivial)
  · exact Sum.LiftRel.inl (Sum.LiftRel.inr rfl)
  · exact Sum.LiftRel.inr rfl

end Views

section SimOpaque

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- **The unwinding condition of the simulator with a reveal** for the equality of states. -/
theorem simProtR_unwinding :
    (simProtR (K := K) P G).Unwinding (outerViewR (SS := SS)) subView Eq := by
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
theorem simProtR_opaque : (simProtR (K := K) P G).Opaque (outerViewR (SS := SS)) subView :=
  ⟨Eq, simProtR_unwinding P G⟩

/-- **The PQXDH simulator with a reveal** as a bundled opaque simulator. -/
noncomputable def pqxdhSimR :
    Simulator (OEvR W SS C) (OOutR S W K PK C) (FEv K) (FOut K) (outerViewR (SS := SS))
      subView :=
  Simulator.ofMultiHybrid (simProtR P G) (simProtR_opaque P G)

end SimOpaque

section SimWorld

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- The steps of the simulated world with a reveal do not touch the heap. -/
theorem simWorldR_pureNF :
    ∀ t e, PureNF (((simProtR (K := K) P G).withSub (F_AKE (SPComp.sample K) true)).step t e) :=
  withSub_pureNF _ _ F_AKE_pureNF (simStartR_pureNF P G)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)

/-- **The simulated game with a reveal**: the oracle game of the simulator running with
`F_AKE`. -/
noncomputable def simGameR : KeyedGame (OEvR W SS C) (OOutR S W K PK C) :=
  pureGame ((simProtR (K := K) P G).withSub (F_AKE (SPComp.sample K) true))
    (simWorldR_pureNF P G)

/-- **The simulated world with a reveal as an oracle game.** -/
theorem simWorldR_realizes :
    Realizes ((OProt.oracle (Q := OEvR W SS C) (A := OOutR S W K PK C)).sys (simGameR P G))
      ((simProtR (K := K) P G).withSub (F_AKE (SPComp.sample K) true)) (fun _ _ => 0) :=
  pureGame_realizes _ _

/-- On the events of `OEv W SS C`, the oracle of the simulated game with a reveal is the oracle of
`simGame` with the output embedded. -/
theorem simGameR_oracle_inl (t : SimSt S W K PK SK SS C × St K) (e : OEv W SS C) :
    (simGameR P G).oracle () t (.inl e) =
      ((simGame P G).oracle () t e).map (Prod.map Sum.inl id) := by
  have h : ((simProtR (K := K) P G).withSub (F_AKE (SPComp.sample K) true)).step t (.inl e) =
      liftPMF (((simWorld_pureNF P G t e).pmf).map
        fun p => (p.1, (Sum.inl p.2 : OOutR S W K PK C))) := by
    rw [simWorldR_step_inl]
    conv_lhs => rw [(simWorld_pureNF P G t e).eq_liftPMF]
    exact map_liftPMF _ _
  change ((simWorldR_pureNF P G t (.inl e)).pmf).map Prod.swap =
    ((simWorld_pureNF P G t e).pmf.map Prod.swap).map (Prod.map Sum.inl id)
  rw [pmf_eq_of_eq_liftPMF (simWorldR_pureNF P G t (.inl e)) h, PMF.map_comp, PMF.map_comp]
  rfl

/-- On a reveal, the oracle of the simulated game keeps the state and answers the session secret
of the simulator's copy. -/
theorem simGameR_oracle_inr (t : SimSt S W K PK SK SS C × St K) (x : Inst) :
    (simGameR P G).oracle () t (.inr x) = PMF.pure (Sum.inr (t.1.1.x.eph x), t) := by
  have h : ((simProtR (K := K) P G).withSub (F_AKE (SPComp.sample K) true)).step t (.inr x) =
      liftPMF (PMF.pure (t, (Sum.inr (t.1.1.x.eph x) : OOutR S W K PK C))) := by
    rw [simWorldR_step_inr, liftPMF_pure]
  change ((simWorldR_pureNF P G t (.inr x)).pmf).map Prod.swap = _
  rw [pmf_eq_of_eq_liftPMF (simWorldR_pureNF P G t (.inr x)) h, PMF.pure_map]
  rfl

end SimWorld

section Joint

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

open Classical in
/-- **The joint world with a reveal, answering with the real output.** On the events of
`OEv W SS C` it is `jointReal`. A reveal reads the session secret of the real state and of the
simulator's copy, keeps the state, and sets the flag when the two differ. -/
noncomputable def jointRealR (s : JSt S W K PK SK SS C) :
    OEvR W SS C → PMF (OOutR S W K PK C × JSt S W K PK SK SS C)
  | .inl e => (jointReal P G s e).map (Prod.map Sum.inl id)
  | .inr x => PMF.pure (.inr (s.1.2.1.x.eph x),
      (s.1, decide (s.1.2.1.x.eph x ≠ s.1.1.1.1.x.eph x)))

open Classical in
/-- **The joint world with a reveal, answering with the simulated output.** -/
noncomputable def jointSimR (s : JSt S W K PK SK SS C) :
    OEvR W SS C → PMF (OOutR S W K PK C × JSt S W K PK SK SS C)
  | .inl e => (jointSim P G s e).map (Prod.map Sum.inl id)
  | .inr x => PMF.pure (.inr (s.1.1.1.1.x.eph x),
      (s.1, decide (s.1.2.1.x.eph x ≠ s.1.1.1.1.x.eph x)))

/-- The bad transitions of the joint world with a reveal: the outputs of the two worlds
differed. -/
def JointBadR (_ : JSt S W K PK SK SS C) (_ : OEvR W SS C)
    (x : OOutR S W K PK C × JSt S W K PK SK SS C) : Prop :=
  x.2.2 = true

instance (s : JSt S W K PK SK SS C) (e : OEvR W SS C)
    (x : OOutR S W K PK C × JSt S W K PK SK SS C) : Decidable (JointBadR s e x) :=
  inferInstanceAs (Decidable (x.2.2 = true))

open Classical in
/-- The two answers of the joint world with a reveal agree on every outcome whose outputs did not
differ. -/
theorem jointRealR_apply_eq (s : JSt S W K PK SK SS C) (e : OEvR W SS C)
    (x : OOutR S W K PK C × JSt S W K PK SK SS C) (hx : x.2.2 = false) :
    jointRealR P G s e x = jointSimR P G s e x := by
  cases e with
  | inl e =>
    simp only [jointRealR, jointSimR, PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases h : x = Prod.map Sum.inl id a
    · have ha : a.2.2 = false := by rw [h] at hx; exact hx
      simp only [h, ite_true]
      exact jointReal_apply_eq P G s e a ha
    · simp only [h, ite_false]
  | inr y =>
    by_cases h : s.1.2.1.x.eph y = s.1.1.1.1.x.eph y
    · simp only [jointRealR, jointSimR, h]
    · have hne : x ≠ (Sum.inr (s.1.2.1.x.eph y),
          (s.1, decide (s.1.2.1.x.eph y ≠ s.1.1.1.1.x.eph y))) := by
        rintro rfl
        simp [h] at hx
      have hne' : x ≠ (Sum.inr (s.1.1.1.1.x.eph y),
          (s.1, decide (s.1.2.1.x.eph y ≠ s.1.1.1.1.x.eph y))) := by
        rintro rfl
        simp [h] at hx
      simp only [jointRealR, jointSimR, PMF.pure_apply, hne, hne', ite_false]

/-- The real part of `jointRealR` is the real game with a reveal. -/
theorem jointRealR_map (s : JSt S W K PK SK SS C) (e : OEvR W SS C) :
    (jointRealR P G s e).map (Prod.map id fun s' => s'.1.2.1) =
      (realGameR (K := K) P G).oracle () s.1.2.1 e := by
  cases e with
  | inl e =>
    simp only [jointRealR, realGameR, PMF.map_comp]
    rw [← jointReal_map P G s e, PMF.map_comp]
    rfl
  | inr x => simp [jointRealR, realGameR, PMF.pure_map]

/-- The simulated part of `jointSimR` is the simulated game with a reveal. -/
theorem jointSimR_map (s : JSt S W K PK SK SS C) (e : OEvR W SS C) :
    (jointSimR P G s e).map (Prod.map id fun s' => s'.1.1) = (simGameR P G).oracle () s.1.1 e := by
  cases e with
  | inl e =>
    rw [simGameR_oracle_inl, ← jointSim_map P G s e]
    simp only [jointSimR, PMF.map_comp]
    exact (PMF.map_comp (Prod.map id (fun s' : JSt S W K PK SK SS C => s'.1.1)) (jointSim P G s e)
      (Prod.map Sum.inl id)).symm
  | inr x => simp [jointSimR, simGameR_oracle_inr, PMF.pure_map]

/-- **The experiment of differing outputs, with a reveal.** -/
noncomputable def diffGameR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) : PMF Bool :=
  (OracleAdv.run (OracleAdv.flagWhen JointBadR (jointSimR P G)) B (jointInit, false)).map
    fun y => y.2.2

/-- **Real versus simulated PQXDH with a reveal, up to differing outputs.** -/
theorem pqxdhR_advantage_le_diffGameR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    KeyedGame.advantage (realGameR (K := K) P G) (simGameR P G) B ≤ diffGameR P G B true := by
  have hagree : ∀ (s : JSt S W K PK SK SS C) (e : OEvR W SS C)
      (x : OOutR S W K PK C × JSt S W K PK SK SS C),
      ¬ JointBadR s e x → jointRealR P G s e x = jointSimR P G s e x :=
    fun s e x hx => jointRealR_apply_eq P G s e x (by simpa [JointBadR] using hx)
  have h := absDiff_run_le_flag_of_joint ((realGameR (K := K) P G).oracle ())
    ((simGameR (K := K) P G).oracle ()) (jointRealR P G) (jointSimR P G) JointBadR
    (fun s' => s'.1.2.1) (fun s' => s'.1.1) (fun s e => jointRealR_map P G s e)
    (fun s e => jointSimR_map P G s e) hagree B jointInit
  have hF : ((OracleAdv.run (OracleAdv.flagWhen JointBadR (jointSimR P G)) B
      (jointInit, false)).map fun y => y.2.2) true =
      (OracleAdv.run (OracleAdv.flagWhen JointBadR (jointSimR P G)) B
        (jointInit, false)).toOuterMeasure {y | y.2.2 = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hacc₁ : (realGameR (K := K) P G).accept B =
      ((OracleAdv.run ((realGameR (K := K) P G).oracle ()) B jointInit.1.2.1).map Prod.fst)
        true := by
    unfold KeyedGame.accept
    erw [PMF.pure_bind]
    rfl
  have hacc₂ : (simGameR (K := K) P G).accept B =
      ((OracleAdv.run ((simGameR (K := K) P G).oracle ()) B jointInit.1.1).map Prod.fst) true := by
    unfold KeyedGame.accept
    erw [PMF.pure_bind]
    rfl
  rw [KeyedGame.advantage, hacc₁, hacc₂, diffGameR, hF]
  exact h

open Classical in
/-- **The bad-event experiment with a reveal**: the experiment outputs whether `PQHit` held
after some step of the joint world. -/
noncomputable def badGameR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) : PMF Bool :=
  (OracleAdv.run (OracleAdv.flagWhen (fun _ _ x => PQHit P G x.2.1.1.1 x.2.1.2.2)
    (jointSimR P G)) B (jointInit, false)).map fun y => y.2.2

open Classical in
/-- **A step of the joint world with a reveal under the invariant**: either the bad event holds
after the step, or the outputs of the two worlds are equal and the invariant holds after the
step. On a reveal the outputs are the session secrets of the real state and of the simulator's
copy, equal by `PInv.eph`; the state is kept. -/
theorem stepR_inv (s : JSt S W K PK SK SS C) (hs : InvJ P G s.1) (e : OEvR W SS C) :
    ∀ x ∈ (jointSimR P G s e).support,
      PQHit P G x.2.1.1.1 x.2.1.2.2 ∨ (¬ JointBadR s e x ∧ InvJ P G x.2.1) := by
  intro x hx
  cases e with
  | inl e =>
    simp only [jointSimR, jointSim, PMF.support_map, Set.mem_image] at hx
    obtain ⟨y, ⟨j, hj, rfl⟩, rfl⟩ := hx
    rcases step_inv P G s.1 hs e j hj with h | ⟨h1, h2⟩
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
theorem diffGameR_le_badGameR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    diffGameR P G B true ≤ badGameR P G B true := by
  unfold diffGameR badGameR
  simp only [map_flag_apply]
  exact OracleAdv.run_flagWhen_le_of_inv (jointSimR P G) JointBadR
    (fun _ _ x => PQHit P G x.2.1.1.1 x.2.1.2.2) (fun s => InvJ P G s.1)
    (fun s e hs x hx => stepR_inv P G s hs e x hx) B jointInit (inv_init P G)

/-- **Real versus simulated PQXDH with a reveal, up to the bad event.** -/
theorem pqxdhR_advantage_le_badGameR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    KeyedGame.advantage (realGameR (K := K) P G) (simGameR P G) B ≤ badGameR P G B true :=
  (pqxdhR_advantage_le_diffGameR P G B).trans (diffGameR_le_badGameR P G B)

end Joint

section Square

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- **PQXDH with a reveal of the session secret realizes `F_AKE` behind `pqxdhSimR`, in
oracle-game form.** The statement is against `F_AKE` itself: the simulator answers a reveal from
its copy of the real state and makes no call. -/
theorem pqxdhR_realizesSim_oracleGame :
    RealizesSim (pqxdhRealR (K := K) P G) (F_AKE (SPComp.sample K) true) (pqxdhSimR P G)
      (fun _ Z => KeyedGame.advantage (realGameR (K := K) P G) (simGameR P G)
        (OProt.oracle.reduction Z)) :=
  fun ζ Z => le_of_le_of_eq
    ((Realizes.trans
      (Realizes.ofOracleGame OProt.oracle (realGameR (K := K) P G) (simGameR P G))
      (simWorldR_realizes P G)) ζ Z) (add_zero _)

end Square

/-! ## The reduction with a reveal -/

section Red

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)
  (a b : PartyId) (O : W → W → W → Bool) (X Y : W)

/-- The public key to which the event `e` encapsulates from the state `s`, as `encPk`; a reveal
encapsulates to none. -/
def encPkV (s : PSt S W K PK SK SS C) : OEvR W SS C → Option PK
  | .inl e => encPk s e
  | .inr _ => none

omit [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K]
  [DecidableEq SS] in
/-- The public key to which the event `e` encapsulates from the state `s` of the world of the
reduction, as `encPkR`; a reveal encapsulates to none. -/
def encPkRV (s : PSt S (W ⊕ W) K PK SK SS C) : OEvR W SS C → Option PK
  | .inl e => encPkR s e
  | .inr _ => none

/-- **A step of the world of the reduction with a reveal**: `stepRP` on the events of
`OEv W SS C`; a reveal keeps the state and answers the session secret of the copy, which the
world of the reduction holds as a value. -/
def stepRR (t : RSimP S W K PK SK SS C × St K) :
    OEvR W SS C → PDraw S K PK SK SS C × K →
      (RSimP S W K PK SK SS C × St K) × OOutR S W K PK C
  | .inl e, r => ((stepRP P G a b O X Y t e r).1, .inl (stepRP P G a b O X Y t e r).2)
  | .inr x, _ => (t, .inr (t.1.1.x.eph x))

/-- The oracle of the world of the reduction with a reveal. -/
noncomputable def oracleRR (t : RSimP S W K PK SK SS C × St K) (e : OEvR W SS C) :
    PMF (OOutR S W K PK C × (RSimP S W K PK SK SS C × St K)) :=
  (simDist P (encPkRV t.1.1 e)).map fun r => (stepRR P G a b O X Y t e r).swap

/-- The answer of the world of the reduction with a reveal to the query `e` as a program. -/
noncomputable def implRR (t : RSimP S W K PK SK SS C × St K) (e : OEvR W SS C) :
    OracleAdv Empty Empty (OOutR S W K PK C × (RSimP S W K PK SK SS C × St K)) :=
  .rand (simDist P (encPkRV t.1.1 e)) fun r =>
    .ret ((stepRR P G a b O X Y t e r).2, (stepRR P G a b O X Y t e r).1)

/-- **The output distribution of the reduction with a reveal**: the extraction from the final
state of a run of the oracle adversary `B` against the world of the reduction with a reveal. -/
noncomputable def pqGdhOutR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) : PMF W :=
  (OracleAdv.run (fun (_ : Unit) (q : Empty) => q.elim)
    (stepRedD (fun t e => simDist P (encPkRV t.1.1 e)) (stepRR P G a b O X Y)
      (fun t => extractRP G a b O X Y t.1.1) B rInitRP) ()).map Prod.fst

/-- **The output distribution of the reduction with a reveal** is the extraction from the final
state of a run of `B` against the world of the reduction with a reveal. -/
theorem pqGdhOutR_eq (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    pqGdhOutR P G a b O X Y B =
      (OracleAdv.run (oracleRR P G a b O X Y) B rInitRP).map
        fun z => extractRP G a b O X Y z.2.1.1 := by
  have hO : ∀ (t : RSimP S W K PK SK SS C × St K) (e : OEvR W SS C),
      (oracleRR P G a b O X Y t e).map (Prod.map id fun t => (t, ())) =
        OracleAdv.simOracle (implRR P G a b O X Y) (fun (_ : Unit) (q : Empty) => q.elim)
          (t, ()) e := by
    intro t e
    simp only [OracleAdv.simOracle, implRR, oracleRR, OracleAdv.run_rand, OracleAdv.run_ret,
      PMF.map_comp, PMF.map_bind, PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm
  unfold pqGdhOutR stepRedD
  change (OracleAdv.run _ ((OracleAdv.simulate (implRR P G a b O X Y) B rInitRP).bind
    fun p => .ret (extractRP G a b O X Y p.2.1.1)) ()).map Prod.fst = _
  rw [OracleAdv.run_bind, OracleAdv.run_simulate,
    ← OracleAdv.run_map_state _ _ (fun t => (t, ())) hO]
  simp only [PMF.map_comp, PMF.bind_map, OracleAdv.run_ret, PMF.map_bind, Function.comp_def,
    PMF.pure_map]
  exact PMF.bind_pure_comp _ _

end Red

/-- **The gap Diffie–Hellman reduction of PQXDH with a reveal** for the pair `(a, b)`: it runs
the oracle adversary `B` against the world of the reduction with a reveal and outputs
`extractRP`. -/
noncomputable def pqGdhRedR {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W]
    [Fintype K] [Nonempty K] [Inhabited K] [DecidableEq SS] (G : DHGroup S W)
    (P : Scheme PK SK SS C) (a b : PartyId)
    (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) : GapDH_Adversary W :=
  fun O X Y => liftPMF (pqGdhOutR P G a b O X Y B)

section Output

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)
  (a b : PartyId)

/-- **The advantage of the reduction with a reveal** as a probability over the challenge
exponents. -/
theorem gapDH_advantage_pqGdhRedR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    GapDH_Advantage (gapDHDef G) (pqGdhRedR G P a b B) =
      ((PMF.uniformFintype S).bind fun x => (PMF.uniformFintype S).bind fun y =>
        (pqGdhOutR P G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
          fun c => decide (c = G.pub (x * y))) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  have hk : (gapDHDef G).keygen =
      liftPMF ((PMF.uniformFintype S).map fun s => (G.pub s, G.pub s)) :=
    rfl
  simp only [SPComp.monad_bind_eq, SPComp.monad_pure_eq, pqGdhRedR, hk, liftPMF_bind_pure,
    liftPMF_bind_liftPMF, PMF.bind_map, Function.comp_def, cdh_pub]

end Output

/-! ## The bad event of a pair with a reveal -/

section Pair

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)
  (a b : PartyId) (x y : S)

/-- The oracle of the simulated game with a reveal on the states of the simulated world. -/
noncomputable def simOR (t : SimSt S W K PK SK SS C × St K) (e : OEvR W SS C) :
    PMF (OOutR S W K PK C × (SimSt S W K PK SK SS C × St K)) :=
  (simGameR (K := K) P G).oracle () t e

/-- A step of the simulated world with a reveal, with the shifted draw: `simWorldD` at the
shifted draw on the events of `OEv W SS C`; a reveal keeps the state. -/
def simStepRR (t : SimSt S W K PK SK SS C × St K) :
    OEvR W SS C → PDraw S K PK SK SS C × K →
      OOutR S W K PK C × (SimSt S W K PK SK SS C × St K)
  | .inl e, r => (.inl (simWorldD P G t e (transWP a b x y t e r)).2,
      (simWorldD P G t e (transWP a b x y t e r)).1)
  | .inr z, _ => (.inr (t.1.1.x.eph z), t)

/-- **The simulated world with a reveal and shifted draws is the simulated world.** -/
theorem simOR_eq_trans (t : SimSt S W K PK SK SS C × St K) (e : OEvR W SS C) :
    simOR P G t e = (simDist P (encPkV t.1.1 e)).map (simStepRR P G a b x y t e) := by
  cases e with
  | inl e =>
    unfold simOR
    rw [simGameR_oracle_inl, simGame_oracle_eq_transP P G a b x y t e]
    exact PMF.map_comp (fun r => (simWorldD P G t e (transWP a b x y t e r)).swap)
      (simDist P (encPk t.1.1 e)) (Prod.map Sum.inl id)
  | inr z =>
    unfold simOR
    rw [simGameR_oracle_inr]
    exact (PMF.map_const _ _).symm

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- A step of the world of the reduction with a reveal never reduces the table or the secrets
`MonoP` compares. -/
theorem monoP_stepRR (O : W → W → W → Bool) (X Y : W) (t : RSimP S W K PK SK SS C × St K)
    (e : OEvR W SS C) (r : PDraw S K PK SK SS C × K) :
    MonoP t.1.1 (stepRR P G a b O X Y t e r).1.1.1 := by
  cases e with
  | inl e => exact monoP_stepRP P G a b O X Y t e r
  | inr z => exact monoP_refl _

open Classical in
/-- **The bad event of the pair `(a, b)` in the simulated world with a reveal.** -/
noncomputable def pairBadR (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (fun _ _ z => PQDH1HitAB G a b z.2.1) (simOR P G)) B
    (simInitP, false)).toOuterMeasure {y | y.2.2 = true}

open Classical in
/-- **The bad event of a pair at fixed challenge exponents, with a reveal**, is at most the
probability that the reduction outputs the Diffie–Hellman value. The coupling of a reveal is
`RelCP.eph`: the session secrets of the two worlds are equal. -/
theorem pairBadR_le_red (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) (x y : S) :
    pairBadR P G a b B ≤
      ((pqGdhOutR P G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
        fun c => decide (c = G.pub (x * y))) true := by
  have hO : simOR (K := K) P G = fun t e => (simDist P (encPkV t.1.1 e)).map
      (simStepRR P G a b x y t e) :=
    by
      funext t e
      exact simOR_eq_trans P G a b x y t e
  have h₁ := flag_le_of_couplingD (fun t e => simDist P (encPkV t.1.1 e))
    (fun t e => simDist P (encPkRV t.1.1 e))
    (simStepRR P G a b x y)
    (fun t e r => (stepRR P G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) t e r).swap)
    (RelWP G a b x y) (fun t => StopP a b t.1) (fun t => PQDH1HitAB G a b t.1) (Bad2P G a b x y)
    (fun t₁ t₂ e h => by
      cases e with
      | inl e => simp only [encPkV, encPkRV, encPk_rel G a b h.1 e]
      | inr z => rfl)
    (fun t e r h => by
      cases e with
      | inl e => exact stop_simWorldDP P G a b t e _ h
      | inr z => exact h)
    (fun t h hb => by
      obtain ⟨_, _, _, _, _, _, _, _, _, ha, hb', _⟩ := hb
      rcases h with h | h <;> simp_all)
    (fun t₁ t₂ h hb => bad2P_of_rel G a b x y h hb)
    (fun t₁ t₂ e r h => by
      cases e with
      | inl e =>
        rcases step_relP P G a b x y h e r with hs | ⟨h1, h2⟩
        · exact Or.inl hs
        · exact Or.inr ⟨congrArg Sum.inl h1, h2⟩
      | inr z =>
        have he : t₁.1.1.x.eph = t₂.1.1.x.eph := h.1.eph
        refine Or.inr ⟨?_, h⟩
        change (Sum.inr (t₁.1.1.x.eph z) : OOutR S W K PK C) = Sum.inr (t₂.1.1.x.eph z)
        rw [he])
    B simInitP rInitRP (relWP_init G a b x y)
  have h₂ := run_flag_le_final
    (oracleRR P G a b (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y))
    (Bad2P G a b x y) (fun t e hb z hz => by
      simp only [oracleRR, PMF.support_map, Set.mem_image] at hz
      obtain ⟨r, -, rfl⟩ := hz
      exact hb.mono G a b x y (monoP_stepRR P G a b _ _ _ t e r)) B rInitRP
  unfold pairBadR
  rw [hO]
  refine h₁.trans (h₂.trans ?_)
  rw [pqGdhOutR_eq, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z hz => ?_
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, decide_eq_true_eq]
  exact extractRP_of_bad2 G a b x y hz.1

/-- **The bad event of a pair is a gap Diffie–Hellman problem, with a reveal**: its probability
is at most the advantage of the reduction `pqGdhRedR G P a b B`. -/
theorem pairBadR_le_gapDH (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    pairBadR P G a b B ≤ GapDH_Advantage (gapDHDef G) (pqGdhRedR G P a b B) := by
  rw [gapDH_advantage_pqGdhRedR, PMF.bind_apply]
  calc pairBadR P G a b B = ∑' x : S, PMF.uniformFintype S x *
        ∑' y : S, PMF.uniformFintype S y * pairBadR P G a b B := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := by
      gcongr with x
      rw [PMF.bind_apply]
      gcongr with y
      exact pairBadR_le_red P G a b B x y

end Pair

/-! ## Finitely many parties, and the square -/

section Names

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

omit [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K]
  [DecidableEq SS] in
/-- An event with a reveal names parties of `N` where the event of `OEv W SS C` does; a reveal
is unconstrained. -/
def EvInR (N : Finset PartyId) : OEvR W SS C → Prop
  | .inl e => EvInP N e
  | .inr _ => True

omit [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K]
  [DecidableEq SS] in
/-- **The finite-party predicate with a reveal.** -/
def NamesInR {α : Type} (N : Finset PartyId)
    (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) α) : Prop :=
  AllQ (EvInR N) B

open Classical in
/-- The flag of an event `E` of the joint world with a reveal that implies `PQDH1Hit` is at
most the flag of `PQDH1Hit` in the simulated world with a reveal. -/
theorem jointFlag_le_simR (E : SimSt S W K PK SK SS C → (Inst → Option C) → Prop)
    (hE : ∀ t dlv, E t dlv → PQDH1Hit G t)
    (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (fun _ _ x => E x.2.1.1.1 x.2.1.2.2) (jointSimR P G)) B
        (jointInit, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (OracleAdv.flagWhen (fun _ _ z => PQDH1Hit G z.2.1) (simOR (K := K) P G))
        B (simInitP, false)).toOuterMeasure {y | y.2.2 = true} := by
  have hJ : ∀ (s : JSt S W K PK SK SS C) (e : OEvR W SS C),
      (jointSimR P G s e).map (Prod.map id fun s' => s'.1.1) = simOR P G s.1.1 e :=
    jointSimR_map P G
  have hO : ∀ (st : JSt S W K PK SK SS C × Bool) (d : OEvR W SS C),
      (OracleAdv.flagWhen (fun _ _ x => PQDH1Hit G x.2.1.1.1) (jointSimR P G) st d).map
          (Prod.map id fun st => (st.1.1.1, st.2)) =
        OracleAdv.flagWhen (fun _ _ z => PQDH1Hit G z.2.1) (simOR P G) (st.1.1.1, st.2) d := by
    intro st d
    simp only [OracleAdv.flagWhen]
    rw [← hJ st.1 d, PMF.map_comp, PMF.map_comp]
    rfl
  refine (OracleAdv.run_flagWhen_mono (jointSimR P G) _ (fun _ _ x => PQDH1Hit G x.2.1.1.1)
    (fun _ _ x hx => hE _ _ hx) B _).trans (le_of_eq ?_)
  have h := congrArg (fun p => PMF.toOuterMeasure p {y | y.2.2 = true})
    (OracleAdv.run_map_state _ _ _ hO B (jointInit, false))
  simp only [PMF.toOuterMeasure_map_apply] at h
  exact h

open Classical in
/-- **The flag of an event implying `PQDH1Hit` under the gap Diffie–Hellman assumption, with a
reveal.** For an oracle adversary `B` that names only parties of the finite set `N` and an event
`E` of the joint world that implies `PQDH1Hit`, the probability that `E` holds after some step
is at most the sum over the pairs of `N` of the gap Diffie–Hellman advantages of the reductions
`pqGdhRedR G P a b B`. -/
theorem jointFlag_le_gapDHR (E : SimSt S W K PK SK SS C → (Inst → Option C) → Prop)
    (hE : ∀ t dlv, E t dlv → PQDH1Hit G t) (N : Finset PartyId)
    (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) (hB : NamesInR N B) :
    (OracleAdv.run (OracleAdv.flagWhen (fun _ _ x => E x.2.1.1.1 x.2.1.2.2) (jointSimR P G)) B
        (jointInit, false)).toOuterMeasure {y | y.2.2 = true} ≤
      ∑ a ∈ N, ∑ b ∈ N, GapDH_Advantage (gapDHDef G) (pqGdhRedR G P a b B) := by
  have hI : ∀ (t : SimSt S W K PK SK SS C × St K) (e : OEvR W SS C), InvPP N t.1.1 →
      EvInR N e → ∀ x ∈ (simOR (K := K) P G t e).support, InvPP N x.2.1.1 := by
    intro t e ht he x hx
    cases e with
    | inl e =>
      rw [simOR, simGameR_oracle_inl] at hx
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      rw [simGame_oracle_eq] at hy
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      change InvPP N (simWorldD P G t e r).1.1.1
      simp only [simWorldD]
      rw [stop_drive0D _ _ (fun _ _ => rfl)]
      exact invPP_simStartD P G t.1 e r.1 ht he
    | inr z =>
      rw [simOR, simGameR_oracle_inr, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ht
  have h₁ := run_flag_le_of_inv_on (simOR (K := K) P G) (EvInR N) (fun t => InvPP N t.1.1)
    (fun t => PQDH1Hit G t.1) (fun t => ∃ ab ∈ N ×ˢ N, PQDH1HitAB G ab.1 ab.2 t.1) hI
    (fun t ht hd => pqdh1Hit_pair G ht hd) B hB simInitP (invPP_init N)
  have h₂ := run_flag_union_le (simOR (K := K) P G)
    (fun ab t => PQDH1HitAB G ab.1 ab.2 t.1) (N ×ˢ N) B simInitP
  have h₃ : ∑ ab ∈ N ×ˢ N, pairBadR P G ab.1 ab.2 B ≤
      ∑ ab ∈ N ×ˢ N, GapDH_Advantage (gapDHDef G) (pqGdhRedR G P ab.1 ab.2 B) :=
    Finset.sum_le_sum fun ab _ => pairBadR_le_gapDH P G ab.1 ab.2 B
  exact (jointFlag_le_simR P G E hE B).trans
    ((h₁.trans (h₂.trans h₃)).trans_eq (Finset.sum_product _ _ _))

open Classical in
/-- **The bad event of the PQXDH square with a reveal under the gap Diffie–Hellman assumption.**
For an oracle adversary `B` that names only parties of the finite set `N`, the probability of
`PQHit` is at most the sum over the pairs `(a, b)` of `N` of the gap Diffie–Hellman advantages of
the reductions `pqGdhRedR G P a b B`. -/
theorem badGameR_le_gapDH (N : Finset PartyId)
    (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) (hB : NamesInR N B) :
    badGameR P G B true ≤
      ∑ a ∈ N, ∑ b ∈ N, GapDH_Advantage (gapDHDef G) (pqGdhRedR G P a b B) := by
  unfold badGameR
  rw [map_flag_apply]
  exact jointFlag_le_gapDHR P G (PQHit P G) (fun _ _ h => pqHit_dh1 P G h) N B hB

open Classical in
/-- **The bound of the PQXDH square with a reveal** at the oracle adversary `B` and the finite
set of parties `N`: the sum over the pairs of `N` of the gap Diffie–Hellman advantages of
`pqGdhRedR`, when `B` names only parties of `N`, and `⊤` otherwise. It has the form of
`gdhBoundP`; the reductions are those of the interface with a reveal. -/
noncomputable def gdhBoundPR (N : Finset PartyId)
    (B : OracleAdv (OEvR W SS C) (OOutR S W K PK C) Bool) : ℝ≥0∞ :=
  if NamesInR N B then ∑ a ∈ N, ∑ b ∈ N, GapDH_Advantage (gapDHDef G) (pqGdhRedR G P a b B)
  else ⊤

/-- **PQXDH with a reveal of the session secret realizes `F_AKE` behind `pqxdhSimR` under the
gap Diffie–Hellman assumption.** For every finite set of parties `N` and every environment `Z`
whose oracle reduction names only parties of `N`, the distance between the real protocol
`pqxdhRealR P G` and the simulator running with `F_AKE` is at most the sum over the pairs of
`N` of the gap Diffie–Hellman advantages of the reductions `pqGdhRedR`; the bound is `⊤` for the
other environments. -/
theorem pqxdhR_realizesSim_gapDH (N : Finset PartyId) :
    RealizesSim (pqxdhRealR (K := K) P G) (F_AKE (SPComp.sample K) true) (pqxdhSimR P G)
      (fun _ Z => gdhBoundPR P G N
        ((OProt.oracle (Q := OEvR W SS C) (A := OOutR S W K PK C)).reduction Z)) :=
  fun ζ Z => (pqxdhR_realizesSim_oracleGame P G ζ Z).trans (by
    by_cases hN : NamesInR N
        ((OProt.oracle (Q := OEvR W SS C) (A := OOutR S W K PK C)).reduction Z)
    · simp only [gdhBoundPR, hN, ↓reduceIte]
      exact (pqxdhR_advantage_le_badGameR P G _).trans (badGameR_le_gapDH P G N _ hN)
    · simp only [gdhBoundPR, hN, ↓reduceIte]
      exact le_top)

end Names

end CatCrypt.Crypto.AKE.PQXDHSquareReveal
