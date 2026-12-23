/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRHLReactive
public import CatCryptCore.Quantum.QOTPReactive

/-!
# The reactive quantum one-time pad through the step judgement

The realization `qotp_realizesSim` of the ideal secure quantum channel by the quantum one-time
pad over an authenticated quantum channel, proved by three step judgements and
`QRealizesSimQ.of_zigzag`, without an induction over runs.

The middle system `qotpMid` runs the ideal steps on the real interface and twirls the interface
register at `steal`. It is simulated by the real world along `keyIntertwiner`, which draws the
key and encrypts the buffer in the phase `sent` (`qotp_step_key`); its squares are
`key_enc_swap` and `frameLeft_unitaryOp_bind_inv`. It is simulated by `qotpMidReset`, which
resets the buffer once the phase is `done`, along `resetIntertwiner` (`qotp_step_reset`). The
ideal system behind the simulator is simulated by `qotpMidReset` along `padIntertwiner`
(`qotp_step_pad`); its square at `steal` is `swap_discard_twirl`. Every square holds with
equality, so the potentials are `0`.

## Main definitions

* `QOTPReactive.qotpMid`, `QOTPReactive.qotpMidReset`
* `QOTPReactive.keyIntertwiner`, `QOTPReactive.resetIntertwiner`, `QOTPReactive.padIntertwiner`

## Main results

* `QOTPReactive.qotp_step_key`, `QOTPReactive.qotp_step_reset`, `QOTPReactive.qotp_step_pad`
* `QOTPReactive.qotp_realizesSim_of_stepSim`

## References

* [G. Alagic, T. Gagliardoni, C. Majenz, Unforgeable quantum encryption, EUROCRYPT 2018]
* [D. Unruh, Universally composable quantum multi-party computation, EUROCRYPT 2010]
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QOTPReactive

open _root_.Quantum
open Matrix
open CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_branch frameLeft_bind frameLeft_pure)
open CatCrypt.Quantum.PauliTwirl (pauliFin conjTranspose_mul_pauliFin)
open scoped ENNReal

variable {n : ℕ}

/-! ## The middle systems -/

/-- The middle system with the garbage of the real world: the ideal steps on the real
interface, with the twirl of the interface register at `steal`. -/
def midStep (n : ℕ) :
    IPhase → Event → SubInstrument (Reg n × Reg n) (Reg n × Reg n) (IPhase × Out)
  | .idle, .send => (swapOp (Reg n)).bind fun _ => SubInstrument.pure (.sent, .sent)
  | .sent, .deliver => (swapOp (Reg n)).bind fun _ => SubInstrument.pure (.done, .received)
  | .sent, .steal => (swapOp (Reg n)).bind fun _ => ((twirlOp n).frame (Reg n)).bind fun _ =>
      SubInstrument.pure (.done, .aborted)
  | s, _ => SubInstrument.pure (s, .ignored)

/-- Discarding the buffer and preparing it in the initial basis state. -/
def resetOp (n : ℕ) : SubInstrument (Reg n × Reg n) (Reg n × Reg n) Unit :=
  (discardOp : SubInstrument (Reg n × Reg n) (Reg n) Unit).bind fun _ =>
    appendBasis (qotpReal n).initReg

/-- The step of the middle system followed by a reset of the buffer when the phase becomes
`done`. -/
def midResetStep (n : ℕ) (t : IPhase) (e : Event) :
    SubInstrument (Reg n × Reg n) (Reg n × Reg n) (IPhase × Out) :=
  (midStep n t e).bind fun p =>
    match p.1 with
    | .done => (resetOp n).bind fun _ => SubInstrument.pure p
    | _ => SubInstrument.pure p

/-- The middle system, with the buffer as private register. -/
def qotpMid (n : ℕ) : QSys (Reg n) IPhase Event Out (2 ^ n) where
  init := .idle
  initReg := (qotpReal n).initReg
  step := midStep n

/-- The middle system with reset. -/
def qotpMidReset (n : ℕ) : QSys (Reg n) IPhase Event Out (2 ^ n) where
  init := .idle
  initReg := (qotpReal n).initReg
  step := midResetStep n

/-! ## Operations on the buffer -/

/-- The Kraus operator `|0⟩⟨h|` of the reset of the buffer. -/
def resetKraus (n : ℕ) (h : Reg n) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun i j => if i = (qotpReal n).initReg ∧ j = h then 1 else 0

/-- The reset of the buffer: discard it and prepare the initial basis state. -/
def resetH (n : ℕ) : SubInstrument (Reg n) (Reg n) Unit :=
  (SubInstrument.ofKraus (resetKraus n) (by
    ext j j'
    simp only [resetKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = j' <;> simp [hj, apply_ite (starRingEnd ℂ), ite_and])).bind
    fun _ => SubInstrument.pure ()

/-- The reset of the buffer, placed on the world register, is `resetOp`. -/
theorem frameLeft_resetH : frameLeft (resetH n) (Reg n) = resetOp n := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  ext x y
  rw [frameLeft_branch, MatrixMap.amplifyLeft_apply, resetOp, discardOp_bind_branch,
    appendBasis_branch_apply, resetH, bind_branch_apply, tsum_fintype]
  simp only [SubInstrument.branch_pure_self, LinearMap.id_apply,
    DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, resetKraus, Matrix.of_apply, Matrix.submatrix_apply,
    MatrixMap.traceRight_apply]
  split_ifs with h
  · simp [h, apply_ite (starRingEnd ℂ), ite_mul, mul_ite, Finset.sum_ite_eq']
  · rcases not_and_or.mp h with hx | hy
    · simp [hx]
    · simp [hy]

/-- Discarding the buffer, with the outcome forgotten. -/
theorem discardRight_bind_pure_eq :
    ((discardRight : SubInstrument (Reg n × Reg n) (Reg n) (Reg n)).bind fun _ =>
      SubInstrument.pure ()) = (discardOp : SubInstrument (Reg n × Reg n) (Reg n) Unit).bind
        fun _ => SubInstrument.pure () := by
  simp only [discardOp, SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- Sampling the key and encrypting the buffer, on the buffer, with the new phase as outcome. -/
def keyQ (n : ℕ) : IPhase → SubInstrument (Reg n) (Reg n) (Phase n)
  | .idle => SubInstrument.pure .idle
  | .sent => keyH.bind fun k =>
      (unitaryOp (pauliFin k) (conjTranspose_mul_pauliFin k)).bind fun _ =>
        SubInstrument.pure (.sent k)
  | .done => SubInstrument.pure .done

/-- The reset of the buffer in the phase `done`, with the phase as outcome. -/
def resetQ (n : ℕ) : IPhase → SubInstrument (Reg n) (Reg n) IPhase
  | .done => (resetH n).bind fun _ => SubInstrument.pure .done
  | s => SubInstrument.pure s

/-! ## The intertwiners -/

/-- The intertwiner from the middle system to the real world: in the phase `sent` it draws the
key and encrypts the buffer. -/
def keyIntertwiner (n : ℕ) : QIntertwiner (Reg n) (Reg n) IPhase (Phase n) (2 ^ n) :=
  QIntertwiner.ofLocal (keyQ n) fun t => by
    cases t
    · simp only [keyQ, frameLeft_pure, SubInstrument.pure_bind]
    · simp only [keyQ, frameLeft_bind, frameLeft_pure, SubInstrument.bind_assoc,
        SubInstrument.pure_bind, discardRight_bind_pure_eq, frameLeft_unitaryOp_bind_discardOp]
      exact keyOp_bind_const _
    · simp only [keyQ, frameLeft_pure, SubInstrument.pure_bind]

/-- The intertwiner that resets the buffer in the phase `done`. -/
def resetIntertwiner (n : ℕ) : QIntertwiner (Reg n) (Reg n) IPhase IPhase (2 ^ n) :=
  QIntertwiner.ofLocal (resetQ n) fun t => by
    cases t <;> simp only [resetQ, frameLeft_pure, frameLeft_bind, frameLeft_resetH, resetOp,
      discardOp, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      appendBasis_bind_discardRight_eq]

/-- The intertwiner from the ideal system behind the simulator: it drops the one-point
simulator register and resets the buffer in the phase `done`. -/
def padIntertwiner (n : ℕ) :
    QIntertwiner (Reg n × Unit) (Reg n) (IPhase × Unit) IPhase (2 ^ n) :=
  (QIntertwiner.ofEquiv (Equiv.prodPUnit (Reg n)) (IPhase × Unit) (2 ^ n)).comp
    ((QIntertwiner.ofFun (Reg n) (2 ^ n) Prod.fst).comp (resetIntertwiner n))

/-- Unfolding lemma: the key intertwiner in the phase `sent`. -/
theorem keyIntertwiner_map_sent : (keyIntertwiner n).map .sent =
    (keyOp n).bind fun k => (encOp k).bind fun _ => SubInstrument.pure (Phase.sent k) := by
  simp only [keyIntertwiner, QIntertwiner.ofLocal, keyQ, keyOp, encOp, frameLeft_bind,
    frameLeft_pure]

/-- Unfolding lemma: the reset intertwiner in the phase `done`. -/
theorem resetIntertwiner_map_done : (resetIntertwiner n).map .done =
    (resetOp n).bind fun _ => SubInstrument.pure IPhase.done := by
  simp only [resetIntertwiner, QIntertwiner.ofLocal, resetQ, frameLeft_bind, frameLeft_pure,
    frameLeft_resetH]

/-- Unfolding lemma: the key intertwiner outside the phase `sent`. -/
theorem keyIntertwiner_map_idle :
    (keyIntertwiner n).map .idle = SubInstrument.pure (Phase.idle : Phase n) := by
  simp only [keyIntertwiner, QIntertwiner.ofLocal, keyQ, frameLeft_pure]

/-- Unfolding lemma: the key intertwiner outside the phase `sent`. -/
theorem keyIntertwiner_map_done :
    (keyIntertwiner n).map .done = SubInstrument.pure (Phase.done : Phase n) := by
  simp only [keyIntertwiner, QIntertwiner.ofLocal, keyQ, frameLeft_pure]

/-- Unfolding lemma: the reset intertwiner outside the phase `done`. -/
theorem resetIntertwiner_map_idle : (resetIntertwiner n).map .idle = SubInstrument.pure .idle := by
  simp only [resetIntertwiner, QIntertwiner.ofLocal, resetQ, frameLeft_pure]

/-- Unfolding lemma: the reset intertwiner outside the phase `done`. -/
theorem resetIntertwiner_map_sent : (resetIntertwiner n).map .sent = SubInstrument.pure .sent := by
  simp only [resetIntertwiner, QIntertwiner.ofLocal, resetQ, frameLeft_pure]

/-- Resetting the buffer twice is resetting it once. -/
theorem resetOp_bind_resetOp {β : Type}
    (f : Unit → SubInstrument (Reg n × Reg n) (Reg n × Reg n) β) :
    (resetOp n).bind (fun _ => (resetOp n).bind f) = (resetOp n).bind f := by
  simp only [resetOp, discardOp, SubInstrument.bind_assoc, SubInstrument.pure_bind,
    appendBasis_bind_discardRight_eq]

/-- Unfolding lemma: the pad intertwiner relabels away the simulator register and resets. -/
theorem padIntertwiner_map (c : IPhase × Unit) : (padIntertwiner n).map c =
    (isoOp ((Equiv.refl (Fin (2 ^ n))).prodCongr (Equiv.prodPUnit (Reg n)))).bind fun _ =>
      (resetIntertwiner n).map c.1 := by
  simp only [padIntertwiner, QIntertwiner.comp, QIntertwiner.ofEquiv, QIntertwiner.ofFun,
    SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- Twirling the interface before the reset of the buffer does not see a swap before it. -/
theorem swap_twirl_resetOp {β : Type} (g : Unit → SubInstrument (Reg n × Reg n) (Reg n × Reg n) β) :
    ((swapOp (Reg n)).bind fun _ => ((twirlOp n).frame (Reg n)).bind fun _ => (resetOp n).bind g) =
      ((twirlOp n).frame (Reg n)).bind fun _ => (resetOp n).bind g := by
  simp only [resetOp, SubInstrument.bind_assoc, frame_bind_discardOp, swap_discard_twirl]

/-! ## The three judgements -/

/-- Premise 1: the middle system is simulated by the real world along the key intertwiner. -/
theorem qotp_step_key (n : ℕ) :
    QStepSim (qotpMid n) (qotpReal n) (keyIntertwiner n) (fun _ => Set.univ) fun _ => 0 := by
  refine QStepSim.of_eq ?_ fun t e => ?_
  · simp only [qotpMid, keyIntertwiner_map_idle, qotpReal]
  · cases t <;> cases e <;>
      simp only [qotpMid, qotpReal_step, midStep, realStep, keyIntertwiner_map_sent,
        keyIntertwiner_map_idle, keyIntertwiner_map_done, SubInstrument.bind_assoc,
        SubInstrument.pure_bind, frameLeft_unitaryOp_bind_inv, keyOp_bind_const, key_enc_swap]

/-- Premise 2: the middle system is simulated by the middle system with reset. -/
theorem qotp_step_reset (n : ℕ) :
    QStepSim (qotpMid n) (qotpMidReset n) (resetIntertwiner n) (fun _ => Set.univ)
      fun _ => 0 := by
  refine QStepSim.of_eq ?_ fun t e => ?_
  · simp only [qotpMid, resetIntertwiner_map_idle, qotpMidReset]
  · cases t <;> cases e <;>
      simp only [qotpMid, qotpMidReset, midResetStep, midStep, resetIntertwiner_map_sent,
        resetIntertwiner_map_idle, resetIntertwiner_map_done, SubInstrument.bind_assoc,
        SubInstrument.pure_bind, resetOp_bind_resetOp]

/-- Premise 3: the ideal system behind the simulator is simulated by the middle system with
reset. At `steal` the square is `swap_discard_twirl`. -/
theorem qotp_step_pad (n : ℕ) :
    QStepSim ((qotpSim n).toQ.attachQ (qotpIdeal n)) (qotpMidReset n) (padIntertwiner n)
      (fun _ => Set.univ) fun _ => 0 := by
  refine QStepSim.of_eq ?_ fun t e => ?_
  · simp only [padIntertwiner_map, QSimQ.attachQ, QSim.toQ, qotpIdeal, qotpSim,
      resetIntertwiner_map_idle, QIntertwiner.appendBasis_unit_isoOp, qotpMidReset, qotpReal]
  · simp only [padIntertwiner_map, SubInstrument.bind_assoc]
    rw [← isoOp_bind_relabel]
    congr 1
    funext _
    obtain ⟨t, ⟨⟩⟩ := t
    cases t <;> cases e <;>
      simp only [QSimQ.attachQ_step, QSim.toQ, qotpSim_pre, qotpSim_post, qotpIdeal_step,
        idealStep, simEvent, simPost, placeLeft, placeRight, SubInstrument.frame_pure,
        SubInstrument.frame_bind, relabel_bind, relabel_pure,
        QIntertwiner.relabel_prodPUnit_placeLeft, QIntertwiner.relabel_prodPUnit_placeRight,
        SubInstrument.bind_assoc, SubInstrument.pure_bind,
        qotpMidReset, midResetStep, midStep, resetIntertwiner_map_sent,
        resetIntertwiner_map_idle, resetIntertwiner_map_done, resetOp_bind_resetOp,
        swap_twirl_resetOp]

/-- **The reactive quantum one-time pad through the judgement**: the statement of
`qotp_realizesSim`, from the three step judgements. -/
theorem qotp_realizesSim_of_stepSim (n : ℕ) :
    QRealizesSim (qotpReal n) (qotpIdeal n) (qotpSim n) 0 := by
  have h := QRealizesSimQ.of_zigzag (qotp_step_key n) (qotp_step_reset n) (qotp_step_pad n)
  have h' : QRealizesSimQ (qotpReal n) (qotpIdeal n) (qotpSim n).toQ 0 := by
    simpa using h
  exact h'.toQSim

end CatCrypt.Quantum.QOTPReactive
