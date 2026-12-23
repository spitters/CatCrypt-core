/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QPL
public import CatCryptCore.Quantum.QHLTotal

/-!
# Weakest preconditions of QPL programs

A weakest-precondition transformer for `QPL` defined by recursion on the
program, and its agreement with the instrument-level transformer `wpQComp`
applied to the denotation `XQPL.denote`. Through the agreement, the total- and
partial-correctness triples of `QHLTotal` and their rules apply to QPL
programs.

## Main definitions

* `wpQPL p Q` — the syntax-directed weakest precondition: `Q a` at `ret a`,
  `U_g† (wpQPL k Q) U_g` at `gate g k`,
  `P₀ (wpQPL kf Q) P₀ + P₁ (wpQPL kt Q) P₁` at `meas i kt kf`, where `P_b` is
  the projector of qubit `i` onto `|b⟩`, and `0` at `fail`.

## Main results

* `wpQPL_eq_wpQComp_denote` — soundness: `wpQPL p Q = wpQComp p.denote Q`.
* `wpQPL_gate_val`, `wpQPL_meas_val` — the matrix forms of the gate and
  measurement cases.
* `qTotal_denote_iff_le_wpQPL` — `{P} p {Q}` holds exactly when `P ≤ wpQPL p Q`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.Measurement
open CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QHLTotal
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.QHL (Effect)
open CatCrypt.Quantum.QPL.QPL (qubitProj measQubitPM measQubit)

noncomputable section

namespace CatCrypt.Quantum.QPLWP

variable {n : ℕ} {α : Type}

/-- The weakest precondition of a QPL program at an outcome-indexed
    postcondition, by recursion on the program: each gate and each measurement
    contributes the instrument-level transformer `wpQComp` of its instrument. -/
def wpQPL : QPL n α → (α → Effect (2 ^ n)) → Effect (2 ^ n)
  | .ret a, Q => Q a
  | .gate g k, Q => wpQComp (GateUnitarity.denoteGateU g) fun _ => wpQPL k Q
  | .meas i kt kf, Q =>
    wpQComp (QPL.measQubit i) fun b => if b then wpQPL kt Q else wpQPL kf Q
  | .fail, _ => Effect.zero

@[simp] theorem wpQPL_ret (a : α) (Q : α → Effect (2 ^ n)) :
    wpQPL (.ret a) Q = Q a := rfl

@[simp] theorem wpQPL_fail (Q : α → Effect (2 ^ n)) :
    wpQPL (.fail : QPL n α) Q = Effect.zero := rfl

/-- The gate case of `wpQPL` is conjugation by the gate's embedding:
    `U_g† (wpQPL k Q) U_g`. -/
theorem wpQPL_gate_val (g : Gate n) (k : QPL n α) (Q : α → Effect (2 ^ n)) :
    (wpQPL (.gate g k) Q).val
      = (gateEmbedding g)ᴴ * (wpQPL k Q).val * gateEmbedding g :=
  wpQComp_unitaryChannel (GateUnitarity.gateEmbedding_unitaryGroup g) _

/-- The measurement case of `wpQPL` is the projective sum
    `P₀ (wpQPL kf Q) P₀ + P₁ (wpQPL kt Q) P₁` over the projectors of qubit `i`. -/
theorem wpQPL_meas_val (i : Fin n) (kt kf : QPL n α) (Q : α → Effect (2 ^ n)) :
    (wpQPL (.meas i kt kf) Q).val
      = embedGate1 n i (qubitProj false) * (wpQPL kf Q).val
          * embedGate1 n i (qubitProj false)
        + embedGate1 n i (qubitProj true) * (wpQPL kt Q).val
          * embedGate1 n i (qubitProj true) := by
  rw [wpQPL, measQubit, projectiveMeasure, wpQComp_measureOps, Fintype.sum_bool]
  simp only [(measQubitPM i).self_adjoint]
  exact add_comm _ _

/-- Soundness of the syntax-directed transformer: `wpQPL` agrees with the
    instrument-level transformer of the denotation. -/
theorem wpQPL_eq_wpQComp_denote [Fintype α] (p : QPL n α) (Q : α → Effect (2 ^ n)) :
    wpQPL p Q = wpQComp p.denote Q := by
  induction p with
  | custom e => exact e.elim
  | ret a => exact (wpQComp_qpure a Q).symm
  | gate g k ih =>
    rw [XQPL.denote_gate, wpQComp_qbind]
    simp only [wpQPL, ih]
  | meas i kt kf iht ihf =>
    rw [XQPL.denote_meas, wpQComp_qbind]
    simp only [wpQPL]
    congr 1
    funext b
    cases b <;> simp [iht, ihf]
  | fail => exact (wpQComp_qfail Q).symm

/-- The total-correctness triple of a QPL program is the Löwner inequality
    against `wpQPL`. -/
theorem qTotal_denote_iff_le_wpQPL [Fintype α] {P : Effect (2 ^ n)} {p : QPL n α}
    {Q : α → Effect (2 ^ n)} :
    qTotal P p.denote Q ↔ P ≤ wpQPL p Q := by
  rw [qTotal_iff_le_wpQComp, wpQPL_eq_wpQComp_denote]

/-- `wpQPL p Q` is a total-correctness precondition of `p` at `Q`. -/
theorem qTotal_wpQPL [Fintype α] (p : QPL n α) (Q : α → Effect (2 ^ n)) :
    qTotal (wpQPL p Q) p.denote Q :=
  qTotal_denote_iff_le_wpQPL.mpr le_rfl

end CatCrypt.Quantum.QPLWP
