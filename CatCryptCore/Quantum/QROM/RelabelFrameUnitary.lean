/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesMem
public import CatCryptCore.Quantum.QROM.SemiClassicalOracle

/-!
# Unitary channels on a framed register

A unitary channel framed by a register `R` and relabelled along an equivalence is the unitary
channel of the Kronecker product with the identity on `R`, relabelled along the same
equivalence.

## Main results

* `relabel_frame_unitary` — the framed and relabelled unitary channel of `U` is the unitary
  channel of `U ⊗ 1` relabelled

The theorem is declared in the namespace `CatCrypt.Crypto.Signatures.FSigQROM`, not in
`CatCrypt.Quantum.QROM`; its full name is
`CatCrypt.Crypto.Signatures.FSigQROM.relabel_frame_unitary`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.Signatures.FSigQROM

open _root_.Quantum CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.QROM CatCrypt.Quantum.UnitaryChannel
open scoped Matrix ComplexOrder

/-- The unitary channel of `U`, framed by the register `R` and relabelled along `e`, is the
unitary channel of `U ⊗ 1` relabelled along `e`. -/
theorem relabel_frame_unitary {d d' : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (U : Matrix.unitaryGroup (Fin d) ℂ) (e : Fin d × R ≃ Fin d')
    (V : Matrix.unitaryGroup (Fin d') ℂ)
    (hV : (V : Matrix (Fin d') (Fin d') ℂ) =
      (Matrix.kroneckerMap (· * ·) (U : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix R R ℂ)).submatrix
        e.symm e.symm) :
    relabel e ((CPComp.unitary U).frame R) = CPComp.unitary V := by
  refine DSubInstrument.ext (funext fun u => LinearMap.ext fun ρ => ?_)
  have hb : ∀ {k : ℕ} (W : Matrix.unitaryGroup (Fin k) ℂ),
      (CatCrypt.Quantum.UnitaryChannel.unitaryChannel W).branch u =
        MatrixMap.conj (W : Matrix (Fin k) (Fin k) ℂ) :=
    fun W => LinearMap.ext fun σ => by grind [unitaryChannel_branch_apply, MatrixMap.conj_apply]
  change ((MatrixMap.amplify ((CatCrypt.Quantum.UnitaryChannel.unitaryChannel U).branch u) R)
    (ρ.submatrix e e)).submatrix e.symm e.symm =
      (CatCrypt.Quantum.UnitaryChannel.unitaryChannel V).branch u ρ
  rw [hb, hb, MatrixMap.amplify_conj]
  simp only [MatrixMap.conj_apply]
  rw [← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
  simp [hV]


end CatCrypt.Crypto.Signatures.FSigQROM
