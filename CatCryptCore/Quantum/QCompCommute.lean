/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.InstrumentTensor
public import CatCryptCore.Quantum.QPLWP
import Mathlib.Tactic.Linter.Style

/-!
# Program equations for operations on disjoint registers

Instruments acting on different tensor factors commute: running `C` on the first register and
then `D` on the second gives, outcome by outcome, the same instrument as running `D` first and
then `C`, on every joint state, entangled or not. On qubit registers the same holds for a unitary
and a projective measurement whose operators commute (gates and measurements on disjoint
qubits), and for two commuting gates of a QPL program.

## Main results

* `localOp₂_branch_localOp₁_branch_comm` — the branches of local operations on different
  registers commute.
* `qbind_localOp_comm` — the two orders of local instruments on different registers are equal
  as instruments with outcome pairs.
* `qbind_unitaryChannel_measureOps_comm` — a unitary and a measurement with commuting
  operators commute.
* `wpQPL_gate_gate_comm` — commuting gates of a QPL program can be exchanged.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix

noncomputable section

namespace CatCrypt.Quantum.QCompCommute

open CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.EffectWP
open CatCrypt.Quantum.QHL (Effect)

variable {d₁ d₂ d : ℕ} {α β : Type}

/-- **Local operations on different registers commute**, branch by branch. -/
theorem localOp₂_branch_localOp₁_branch_comm (C : QComp d₁ α) (hC : ∀ a, IsCPMap (C.branch a))
    (D : QComp d₂ β) (hD : ∀ b, IsCPMap (D.branch b)) (a : α) (b : β)
    (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    (localOp₂ D hD).branch b ((localOp₁ C hC).branch a X)
      = (localOp₁ C hC).branch a ((localOp₂ D hD).branch b X) := by
  have hlin : ∀ {m : ℕ} (f : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
      (Y : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m),
      f Y i j = ∑ k, ∑ l, Y k l * f (Matrix.single k l 1) i j := by
    intro m f Y i j
    have h : ∀ k l, Matrix.single k l (Y k l) = Y k l • Matrix.single k l (1 : ℂ) := by
      intro k l; rw [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [Y.matrix_eq_sum_single]
    simp only [map_sum, Matrix.sum_apply, h, map_smul, Matrix.smul_apply, smul_eq_mul]
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdEquiv d₁ d₂).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdEquiv d₁ d₂).surjective j
  show localOp₂_fun D b (localOp₁_fun C a X) _ _ = localOp₁_fun C a (localOp₂_fun D b X) _ _
  simp only [localOp₁_fun, localOp₂_fun, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [hlin (D.branch b), hlin (C.branch a)]
  simp only [hlin (C.branch a) (extractBlock X _ _), hlin (D.branch b) (Matrix.of _),
    Matrix.of_apply, extractBlock_apply, Finset.sum_mul, Equiv.symm_apply_apply]
  set F : Fin d₁ → Fin d₁ → Fin d₂ → Fin d₂ → ℂ := fun k₁ l₁ k₂ l₂ =>
    X (finProdEquiv d₁ d₂ (k₁, k₂)) (finProdEquiv d₁ d₂ (l₁, l₂))
      * C.branch a (Matrix.single k₁ l₁ 1) i₁ j₁ * D.branch b (Matrix.single k₂ l₂ 1) i₂ j₂
    with hF
  calc ∑ k₂, ∑ l₂, ∑ k₁, ∑ l₁, F k₁ l₁ k₂ l₂ = ∑ k₂, ∑ k₁, ∑ l₁, ∑ l₂, F k₁ l₁ k₂ l₂ :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁, ∑ k₂, ∑ l₁, ∑ l₂, F k₁ l₁ k₂ l₂ := Finset.sum_comm
    _ = ∑ k₁, ∑ l₁, ∑ k₂, ∑ l₂, F k₁ l₁ k₂ l₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hF]; ring

/-- **Program equation for disjoint registers.** -/
@[deprecated "qbind_localOp_comm_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qbind_localOp_comm (C : QComp d₁ α) (hC : ∀ a, IsCPMap (C.branch a))
    (D : QComp d₂ β) (hD : ∀ b, IsCPMap (D.branch b)) :
    (QComp.qbind (localOp₁ C hC) fun a =>
        QComp.qbind (localOp₂ D hD) fun b => QComp.qpure (a, b))
      = QComp.qbind (localOp₂ D hD) fun b =>
          QComp.qbind (localOp₁ C hC) fun a => QComp.qpure (a, b) := by
  classical
  apply QComp.ext_fun
  rintro ⟨a, b⟩ ρ
  rw [← QComp.tensor_def C D hC hD, QComp.tensor_branch, localOp₂_branch_localOp₁_branch_comm]
  show _ = ∑' b', (QComp.qbind (localOp₁ C hC) fun a' => QComp.qpure (a', b')).branch (a, b)
      ((localOp₂ D hD).branch b' ρ)
  have hinner : ∀ (b' : β) (Y : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ),
      (QComp.qbind (localOp₁ C hC) fun a' => QComp.qpure (a', b')).branch (a, b) Y
        = if b' = b then (localOp₁ C hC).branch a Y else 0 := by
    intro b' Y
    show ∑' a', (QComp.qpure (a', b') : QComp (d₁ * d₂) (α × β)).branch (a, b)
      ((localOp₁ C hC).branch a' Y) = _
    by_cases hb : b' = b
    · subst hb
      rw [tsum_eq_single a (fun a' ha' => by simp [QComp.qpure, Prod.ext_iff, Ne.symm ha'])]
      simp [QComp.qpure]
    · have hzero : ∀ a', ((QComp.qpure (a', b') : QComp (d₁ * d₂) (α × β)).branch (a, b))
          ((localOp₁ C hC).branch a' Y) = 0 := by
        intro a'
        simp [QComp.qpure, Prod.ext_iff, Ne.symm hb]
      simp only [hzero, tsum_zero]
      simp [hb]
  simp_rw [hinner]
  exact (tsum_ite_eq b fun b' => (localOp₁ C hC).branch a ((localOp₂ D hD).branch b' ρ)).symm

/-- **A unitary and a measurement with commuting operators commute.** -/
theorem qbind_unitaryChannel_measureOps_comm [Fintype α]
    (U : Matrix.unitaryGroup (Fin d) ℂ) (M : Measurement.MeasurementOps d α)
    (hUM : ∀ a, (U : Matrix (Fin d) (Fin d) ℂ) * M.op a = M.op a * U) :
    (QComp.qbind (UnitaryChannel.unitaryChannel U) fun _ => Measurement.measureOps M)
      = QComp.qbind (Measurement.measureOps M) fun a =>
          QComp.qbind (UnitaryChannel.unitaryChannel U) fun _ => QComp.qpure a := by
  have hUM' : ∀ a, (M.op a)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ
      = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (M.op a)ᴴ := by
    intro a
    rw [← conjTranspose_mul, ← conjTranspose_mul, hUM]
  apply QComp.ext_fun
  intro a ρ
  show ∑' u : Unit, (Measurement.measureOps M).branch a
      ((UnitaryChannel.unitaryChannel U).branch u ρ)
    = ∑' a', (QComp.qbind (UnitaryChannel.unitaryChannel U) fun _ => QComp.qpure a').branch a
      ((Measurement.measureOps M).branch a' ρ)
  rw [tsum_eq_single a (fun a' ha' => ?_)]
  · show ∑' u : Unit, _ = ∑' u : Unit, (QComp.qpure a : QComp d α).branch a
      ((UnitaryChannel.unitaryChannel U).branch u ((Measurement.measureOps M).branch a ρ))
    simp only [tsum_fintype, Fintype.sum_unique]
    show M.op a * ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        * (M.op a)ᴴ
      = (QComp.qpure a : QComp d α).branch a ((U : Matrix (Fin d) (Fin d) ℂ)
          * (M.op a * ρ * (M.op a)ᴴ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
    simp only [QComp.qpure, ite_true, LinearMap.id_apply]
    rw [show M.op a * ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        * (M.op a)ᴴ = (M.op a * U) * ρ * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (M.op a)ᴴ) by
          simp only [Matrix.mul_assoc], ← hUM a, ← hUM' a]
    simp only [Matrix.mul_assoc]
  · show ∑' u : Unit, (QComp.qpure a' : QComp d α).branch a
      ((UnitaryChannel.unitaryChannel U).branch u ((Measurement.measureOps M).branch a' ρ)) = 0
    simp [QComp.qpure, Ne.symm ha']

open CatCrypt.Quantum.QPL CatCrypt.Quantum.QPLWP CatCrypt.Quantum.QCircuit in
/-- **Commuting gates of a QPL program can be exchanged.** -/
theorem wpQPL_gate_gate_comm {n : ℕ} (g h : Gate n) (k : QPL n α) (Q : α → Effect (2 ^ n))
    (hgh : gateEmbedding g * gateEmbedding h = gateEmbedding h * gateEmbedding g) :
    wpQPL (.gate g (.gate h k)) Q = wpQPL (.gate h (.gate g k)) Q := by
  apply Effect.ext'
  rw [wpQPL_gate_val, wpQPL_gate_val, wpQPL_gate_val, wpQPL_gate_val]
  calc (gateEmbedding g)ᴴ * ((gateEmbedding h)ᴴ * (wpQPL k Q).val * gateEmbedding h)
        * gateEmbedding g
      = (gateEmbedding h * gateEmbedding g)ᴴ * (wpQPL k Q).val
          * (gateEmbedding h * gateEmbedding g) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (gateEmbedding g * gateEmbedding h)ᴴ * (wpQPL k Q).val
          * (gateEmbedding g * gateEmbedding h) := by rw [hgh]
    _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]

end CatCrypt.Quantum.QCompCommute
