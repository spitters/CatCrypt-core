/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStratNF
public import CatCryptCore.Quantum.ClassicalLiftMem
public import CatCryptCore.Quantum.QRealizesUpToBad
public import CatCryptCore.Quantum.QRealizesInvariant
public import CatCryptCore.Quantum.QROM.RelabelFrameUnitary

/-!
# A tested challenge as an environment with an acceptance measurement

An environment `Z` with a memory register `Kz` on the QROM interface, run against the fixed
challenger beside a reference register `Fin r` on an input `ρ` and followed by tests `ψ` on
the interface and the reference register, is an environment with an acceptance measurement
(`QStratAcc`) on a wider work register. The work register holds the register of `Z`, its
memory and the reference register. The initial state is the normalised input beside the initial
basis state of the memory, and the acceptance measurement is the two-outcome measurement of the
effect of the test. Each test is the trace against an effect (`QTest.exists_effect`).

## Main definitions

* `ReactiveUC.QTest.effect` — the effect of a test
* `effMeas` — the two-outcome measurement of an effect
* `chalLayout`, `chalEnvLayout` — the placement of the registers in the work register
* `chalAcc` — the environment with an acceptance measurement of a tested challenge

## Main results

* `ReactiveUC.QTest.exists_effect` — a test is the trace against an effect
* `chalAcc_rounds` — `chalAcc` keeps the number of activations
* `accept_fixedSys_eq_chalAcc` — the acceptance of the tests after the view of `Z` against the
  fixed challenger is the trace of the input times the acceptance probability of `chalAcc`

## References

* D. Unruh, *Universally Composable Quantum Multi-Party Computation*, EUROCRYPT 2010,
  arXiv 0910.2912, Theorem 18 (classical control of the environment).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexOrder ENNReal NNReal MatrixOrder
open Matrix CatCrypt.Quantum CatCrypt.Core
open _root_.Quantum (SubInstrument DSubInstrument MatrixMap)

namespace CatCrypt.Quantum.ReactiveUC

/-! ## Tests as effects -/

section Effect

variable {B : Type} [Fintype B]

/-- The real value of a test on a matrix. -/
def QTest.realVal (ψ : QTest B) (M : Matrix B B ℂ) : ℝ :=
  (ψ.toFun M).toReal

/-- A test is finite on a positive semidefinite matrix. -/
theorem QTest.toFun_ne_top (ψ : QTest B) {M : Matrix B B ℂ} (hM : M.PosSemidef) :
    ψ.toFun M ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ψ.le_trace M hM)

/-- The real value of a test is additive on positive semidefinite matrices. -/
theorem QTest.realVal_add (ψ : QTest B) {M N : Matrix B B ℂ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) : ψ.realVal (M + N) = ψ.realVal M + ψ.realVal N := by
  simp only [QTest.realVal, ψ.toFun_add hM hN,
    ENNReal.toReal_add (ψ.toFun_ne_top hM) (ψ.toFun_ne_top hN)]

/-- The real value of a test is homogeneous under nonnegative scalars. -/
theorem QTest.realVal_smul (ψ : QTest B) {t : ℝ} (ht : 0 ≤ t) {M : Matrix B B ℂ}
    (hM : M.PosSemidef) : ψ.realVal ((t : ℂ) • M) = t * ψ.realVal M := by
  have h := ψ.map_smul ⟨t, ht⟩ M hM
  rw [QTest.realVal, QTest.realVal]
  exact (congrArg ENNReal.toReal h).trans (by rw [ENNReal.toReal_mul]; rfl)

/-- The values of a test on two decompositions of a matrix as a difference of positive
semidefinite matrices have the same difference. -/
theorem QTest.realVal_sub_eq (ψ : QTest B) {P N P' N' : Matrix B B ℂ} (hP : P.PosSemidef)
    (hN : N.PosSemidef) (hP' : P'.PosSemidef) (hN' : N'.PosSemidef) (h : P - N = P' - N') :
    ψ.realVal P - ψ.realVal N = ψ.realVal P' - ψ.realVal N' := by
  have h1 : P + N' = P' + N := sub_eq_sub_iff_add_eq_add.1 h
  have h2 := congrArg ψ.realVal h1
  rw [ψ.realVal_add hP hN', ψ.realVal_add hP' hN] at h2
  linarith

variable [DecidableEq B]

/-- The positive semidefinite matrix `(X + 1)ᴴ * (X + 1)`. -/
def plusSq (X : Matrix B B ℂ) : Matrix B B ℂ :=
  (X + 1)ᴴ * (X + 1)

/-- The positive semidefinite matrix `(X - 1)ᴴ * (X - 1)`. -/
def minusSq (X : Matrix B B ℂ) : Matrix B B ℂ :=
  (X - 1)ᴴ * (X - 1)

/-- The difference of `plusSq X` and `minusSq X` is `2 (X + Xᴴ)`. -/
theorem plusSq_sub_minusSq (X : Matrix B B ℂ) :
    plusSq X - minusSq X = (2 : ℂ) • (X + Xᴴ) := by
  simp only [plusSq, minusSq, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
    add_mul, mul_add, sub_mul, mul_sub, mul_one, one_mul, two_smul]
  abel

/-- The value of a test, extended to all matrices through the Hermitian part. -/
def QTest.linVal (ψ : QTest B) (X : Matrix B B ℂ) : ℝ :=
  (ψ.realVal (plusSq X) - ψ.realVal (minusSq X)) / 4

/-- Four times `linVal X` is the difference of the values on any decomposition of
`2 (X + Xᴴ)` as a difference of positive semidefinite matrices. -/
theorem QTest.linVal_eq (ψ : QTest B) {X P N : Matrix B B ℂ} (hP : P.PosSemidef)
    (hN : N.PosSemidef) (h : P - N = (2 : ℂ) • (X + Xᴴ)) :
    ψ.linVal X = (ψ.realVal P - ψ.realVal N) / 4 := by
  rw [QTest.linVal, ψ.realVal_sub_eq (P := plusSq X) (N := minusSq X)
    (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _) hP hN ((plusSq_sub_minusSq X).trans h.symm)]

/-- The extended value of a test is additive. -/
theorem QTest.linVal_add (ψ : QTest B) (X Y : Matrix B B ℂ) :
    ψ.linVal (X + Y) = ψ.linVal X + ψ.linVal Y := by
  have hA := (posSemidef_conjTranspose_mul_self (X + 1)).add
    (posSemidef_conjTranspose_mul_self (Y + 1))
  have hC := (posSemidef_conjTranspose_mul_self (X - 1)).add
    (posSemidef_conjTranspose_mul_self (Y - 1))
  have h : (plusSq X + plusSq Y) - (minusSq X + minusSq Y) = (2 : ℂ) • (X + Y + (X + Y)ᴴ) := by
    rw [add_sub_add_comm, plusSq_sub_minusSq, plusSq_sub_minusSq, conjTranspose_add, ← smul_add]
    congr 1
    abel
  rw [ψ.linVal_eq hA hC h, ψ.realVal_add (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _), ψ.realVal_add (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _), QTest.linVal, QTest.linVal]
  simp only [plusSq, minusSq]
  ring

/-- The extended value of a test is homogeneous under real scalars. -/
theorem QTest.linVal_smul (ψ : QTest B) (t : ℝ) (X : Matrix B B ℂ) :
    ψ.linVal (t • X) = t * ψ.linVal X := by
  have hP : (plusSq X).PosSemidef := posSemidef_conjTranspose_mul_self _
  have hN : (minusSq X).PosSemidef := posSemidef_conjTranspose_mul_self _
  have hs : t • X = (t : ℂ) • X := RCLike.real_smul_eq_coe_smul (K := ℂ) t X
  have hc : ((t : ℂ) • X)ᴴ = (t : ℂ) • Xᴴ := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rcases le_total 0 t with ht | ht
  · have h0 : (0 : ℂ) ≤ (t : ℂ) := Complex.zero_le_real.2 ht
    rw [ψ.linVal_eq (hP.smul h0) (hN.smul h0), ψ.realVal_smul ht hP, ψ.realVal_smul ht hN,
      QTest.linVal]
    · ring
    · rw [← smul_sub, plusSq_sub_minusSq, hs, hc, smul_comm, smul_add]
  · have h0 : (0 : ℂ) ≤ ((-t : ℝ) : ℂ) := Complex.zero_le_real.2 (by linarith)
    rw [ψ.linVal_eq (hN.smul h0) (hP.smul h0), ψ.realVal_smul (by linarith) hP,
      ψ.realVal_smul (by linarith) hN, QTest.linVal]
    · ring
    · rw [← smul_sub, ← neg_sub, smul_neg, ← neg_smul, plusSq_sub_minusSq, hs, hc, smul_comm,
        smul_add]
      push_cast
      simp

/-- The extended value of a test on a positive semidefinite matrix is its value. -/
theorem QTest.linVal_of_posSemidef (ψ : QTest B) {M : Matrix B B ℂ} (hM : M.PosSemidef) :
    ψ.linVal M = ψ.realVal M := by
  have h4 : (0 : ℂ) ≤ ((4 : ℝ) : ℂ) := Complex.zero_le_real.2 (by norm_num)
  rw [ψ.linVal_eq (hM.smul h4) PosSemidef.zero, ψ.realVal_smul (by norm_num) hM]
  · simp [QTest.realVal, ψ.map_zero]
  · rw [hM.isHermitian.eq, sub_zero, ← two_smul ℂ M, smul_smul]
    norm_num

/-- The extended value of a test vanishes on the imaginary unit times a Hermitian matrix. -/
theorem QTest.linVal_I_smul (ψ : QTest B) {M : Matrix B B ℂ} (hM : M.IsHermitian) :
    ψ.linVal (Complex.I • M) = 0 := by
  rw [ψ.linVal_eq PosSemidef.zero PosSemidef.zero]
  · simp
  · rw [conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_I]
    simp

/-- The extended value of a test, a real-linear functional. -/
def QTest.lin (ψ : QTest B) : Module.Dual ℝ (Matrix B B ℂ) where
  toFun := ψ.linVal
  map_add' := ψ.linVal_add
  map_smul' := ψ.linVal_smul

/-- The complex-linear functional of a test. -/
def QTest.linC (ψ : QTest B) : Module.Dual ℂ (Matrix B B ℂ) :=
  ψ.lin.extendRCLike

/-- On a positive semidefinite matrix the complex-linear functional of a test is the real value
of the test. -/
theorem QTest.linC_of_posSemidef (ψ : QTest B) {M : Matrix B B ℂ} (hM : M.PosSemidef) :
    ψ.linC M = (ψ.realVal M : ℂ) := by
  rw [QTest.linC, Module.Dual.extendRCLike_apply]
  simp only [QTest.lin, LinearMap.coe_mk, AddHom.coe_mk, RCLike.I_to_complex,
    ψ.linVal_I_smul hM.isHermitian, ψ.linVal_of_posSemidef hM]
  simp

/-- A test is the trace against an effect: a positive semidefinite matrix `F` with `1 - F`
positive semidefinite and `ψ M = tr (F * M)` on positive semidefinite `M`. -/
theorem QTest.exists_effect (ψ : QTest B) :
    ∃ F : Matrix B B ℂ, F.PosSemidef ∧ (1 - F).PosSemidef ∧
      ∀ M : Matrix B B ℂ, M.PosSemidef → ψ.toFun M = ENNReal.ofReal (F * M).trace.re := by
  set F : Matrix B B ℂ := Matrix.of fun j i => ψ.linC (single i j 1) with hF
  have htr : ∀ M : Matrix B B ℂ, (F * M).trace = ψ.linC M := by
    intro M
    conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, hF, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (M i j) = M i j • single i j (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], _root_.map_smul, smul_eq_mul, mul_comm]
  have hvec : ∀ x : B → ℂ, star x ⬝ᵥ F *ᵥ x = ψ.linC (vecMulVec x (star x)) := by
    intro x
    rw [← htr]
    simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
    grind
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [posSemidef_iff_dotProduct_mulVec_of_complex]
    intro x
    rw [hvec, ψ.linC_of_posSemidef (posSemidef_vecMulVec_self_star x)]
    exact Complex.zero_le_real.2 ENNReal.toReal_nonneg
  · rw [posSemidef_iff_dotProduct_mulVec_of_complex]
    intro x
    have hM := posSemidef_vecMulVec_self_star x
    rw [sub_mulVec, dotProduct_sub, one_mulVec, hvec, ψ.linC_of_posSemidef hM]
    have htx : star x ⬝ᵥ x = (vecMulVec x (star x)).trace := by
      rw [trace_vecMulVec, dotProduct_comm]
    have hle : ψ.realVal (vecMulVec x (star x)) ≤ (vecMulVec x (star x)).trace.re :=
      ENNReal.toReal_le_of_le_ofReal (Complex.le_def.1 hM.trace_nonneg).1 (ψ.le_trace _ hM)
    have him := (Complex.le_def.1 hM.trace_nonneg).2
    rw [htx, sub_nonneg, Complex.le_def]
    exact ⟨by simpa using hle, by simpa using him⟩
  · intro M hM
    rw [htr, ψ.linC_of_posSemidef hM, Complex.ofReal_re, QTest.realVal,
      ENNReal.ofReal_toReal (ψ.toFun_ne_top hM)]

/-- The effect of a test. -/
def QTest.effect (ψ : QTest B) : Matrix B B ℂ :=
  (QTest.exists_effect ψ).choose

/-- The effect of a test is positive semidefinite. -/
theorem QTest.effect_posSemidef (ψ : QTest B) : ψ.effect.PosSemidef :=
  (QTest.exists_effect ψ).choose_spec.1

/-- The identity bounds the effect of a test from above. -/
theorem QTest.one_sub_effect_posSemidef (ψ : QTest B) : (1 - ψ.effect).PosSemidef :=
  (QTest.exists_effect ψ).choose_spec.2.1

/-- A test is the trace against its effect. -/
theorem QTest.toFun_eq_effect (ψ : QTest B) {M : Matrix B B ℂ} (hM : M.PosSemidef) :
    ψ.toFun M = ENNReal.ofReal (ψ.effect * M).trace.re :=
  (QTest.exists_effect ψ).choose_spec.2.2 M hM

end Effect

end CatCrypt.Quantum.ReactiveUC

namespace CatCrypt.Quantum.QROM

open CatCrypt.Quantum.ReactiveUC CatCrypt.Quantum.ClassicalLiftSys

/-! ## The two-outcome measurement of an effect -/

section EffMeas

variable {D : ℕ}

/-- The conjugate transpose of the square root of a positive semidefinite matrix times the
square root is the matrix. -/
theorem conjTranspose_sqrt_mul_sqrt {E : Matrix (Fin D) (Fin D) ℂ} (hE : E.PosSemidef) :
    (CFC.sqrt E)ᴴ * CFC.sqrt E = E := by
  rw [← star_eq_conjTranspose, (CFC.sqrt_nonneg E).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self E (nonneg_iff_posSemidef.2 hE)]

/-- The two-outcome measurement of the effect `E`: outcome `true` with the Kraus operator `√E`,
outcome `false` with `√(1 - E)`. -/
def effMeas (E : Matrix (Fin D) (Fin D) ℂ) (hE : E.PosSemidef) (h1 : (1 - E).PosSemidef) :
    CPComp D Bool :=
  CPComp.ofKraus (fun b => if b then CFC.sqrt E else CFC.sqrt (1 - E))
    (by simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      conjTranspose_sqrt_mul_sqrt hE, conjTranspose_sqrt_mul_sqrt h1, add_sub_cancel])

/-- The outcome `true` of `effMeas E` has the trace of `E` against the input. -/
theorem trace_effMeas_true (E : Matrix (Fin D) (Fin D) ℂ) (hE : E.PosSemidef)
    (h1 : (1 - E).PosSemidef) (X : Matrix (Fin D) (Fin D) ℂ) :
    ((effMeas E hE h1).branch true X).trace = (E * X).trace := by
  have h : (effMeas E hE h1).branch true X = CFC.sqrt E * X * (CFC.sqrt E)ᴴ := by
    simp [effMeas, CPComp.ofKraus]
  rw [h, Matrix.trace_mul_cycle, conjTranspose_sqrt_mul_sqrt hE]

end EffMeas

/-! ## Step C: a tested challenge as an environment with an acceptance measurement -/

section ChalAcc

variable {m n w c a : ℕ} {ζ : Type} {Kz : Type} [Fintype Kz] [DecidableEq Kz]

/-- The placement of the register of an environment, the one-point private register of the
challenger, the memory `Kz` and the reference register `Fin r` in the work register
`w * (card Kz * r)`. -/
def chalLayout (m n w r : ℕ) (Kz : Type) [Fintype Kz] :
    ((Fin (m * n * w) × Unit) × Kz) × Fin r ≃ Fin (m * n * (w * (Fintype.card Kz * r))) :=
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodPUnit _).prodCongr
    (((Fintype.equivFin Kz).prodCongr (Equiv.refl _)).trans finProdFinEquiv))).trans
    (finProdFinEquiv.trans (ancE m n w _))

/-- The placement of the register of an environment, its memory `Kz` and the reference register
`Fin r` in the work register `w * (card Kz * r)`. -/
def chalEnvLayout (m n w r : ℕ) (Kz : Type) [Fintype Kz] :
    (Fin (m * n * w) × Kz) × Fin r ≃ Fin (m * n * (w * (Fintype.card Kz * r))) :=
  (((Equiv.prodPUnit _).symm.prodCongr (Equiv.refl Kz)).prodCongr (Equiv.refl _)).trans
    (chalLayout m n w r Kz)

/-- The exchange of the reference register and the memory with the private register. -/
def chalSplit (d r : ℕ) (Kz : Type) :
    ((Fin d × Unit) × Kz) × Fin r ≃ (Fin d × Fin r) × (Unit × Kz) where
  toFun x := ((x.1.1.1, x.2), (x.1.1.2, x.1.2))
  invFun y := (((y.1.1, y.2.1), y.2.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The effect `F ⊗ 1` on the work register of `chalAcc`, with the identity on the private
register and on the memory. -/
def chalEffect (r : ℕ) (Kz : Type) [Fintype Kz] [DecidableEq Kz]
    (F : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ) :
    Matrix (Fin (m * n * (w * (Fintype.card Kz * r))))
      (Fin (m * n * (w * (Fintype.card Kz * r)))) ℂ :=
  (Matrix.kroneckerMap (· * ·) F (1 : Matrix (Unit × Kz) (Unit × Kz) ℂ)).submatrix
    ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz))
    ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz))

/-- `chalEffect` of an effect is positive semidefinite. -/
theorem chalEffect_posSemidef (r : ℕ)
    {F : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ} (hF : F.PosSemidef) :
    (chalEffect r Kz F).PosSemidef :=
  (hF.kronecker PosSemidef.one).submatrix _

/-- The identity bounds `chalEffect` of an effect from above. -/
theorem one_sub_chalEffect_posSemidef (r : ℕ)
    {F : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ}
    (hF : (1 - F).PosSemidef) : (1 - chalEffect r Kz F).PosSemidef := by
  have h : 1 - chalEffect r Kz F = chalEffect r Kz (1 - F) := by
    unfold chalEffect
    rw [← Matrix.submatrix_one_equiv ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz))]
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    generalize ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz)) i = x
    generalize ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz)) j = y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h]
  exact chalEffect_posSemidef r hF

open Classical in
/-- The initial state of `chalAcc`: the input `ρ` with the private register and the memory
prepared, normalised by the trace of `ρ`; the basis state at the initial memory state when the
normalised matrix is not a density matrix. -/
def chalInit (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ)
    [NeZero (m * n * w)] [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ) :
    DensityMatrix (m * n * (w * (Fintype.card Kz * r))) :=
  let σ := ((((ρ.trace.re)⁻¹ : ℝ) : ℂ) • prepState Z (Fin r) ρ).submatrix
    (chalLayout m n w r Kz).symm (chalLayout m n w r Kz).symm
  if h : σ.PosSemidef ∧ σ.trace = 1 then ⟨σ, h.1, h.2⟩ else
    let i := chalLayout m n w r Kz (((0, ()), Z.initReg), 0)
    DensityMatrix.mk (single i i 1) (single_self_posSemidef i) (by simp)

/-- The environment with an acceptance measurement of an environment `Z` with memory, a
reference register `Fin r`, an input `ρ` and tests `ψ`: the memory and the reference
register are factors of the work register, the initial state is the normalised input beside
the initial basis state of the memory, and the acceptance measurement is the two-outcome
measurement of the effect of the test. -/
def chalAcc (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ)
    [NeZero (m * n * w)] [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (ψ : ζ → QTest (Fin (m * n * w) × Fin r)) :
    QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * (w * (Fintype.card Kz * r))) where
  strat :=
    { rounds := Z.rounds
      init := Z.init
      next := fun z => relabel (chalEnvLayout m n w r Kz) ((Z.next z).frame (Fin r))
      obs := fun z o => relabel (chalEnvLayout m n w r Kz) ((Z.obs z o).frame (Fin r)) }
  init := chalInit Z r ρ
  post z := effMeas (chalEffect r Kz (ψ z).effect)
    (chalEffect_posSemidef r (ψ z).effect_posSemidef)
    (one_sub_chalEffect_posSemidef r (ψ z).one_sub_effect_posSemidef)

/-- `chalAcc` keeps the number of activations. -/
theorem chalAcc_rounds (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ)
    [NeZero (m * n * w)] [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (ψ : ζ → QTest (Fin (m * n * w) × Fin r)) :
    (chalAcc Z r ρ ψ).strat.rounds = Z.rounds :=
  rfl

omit [DecidableEq Kz] in
/-- An operation of an environment with memory, placed by `chalEnvLayout` and framed by the
one-point register, is the operation placed on the joint register, framed by the reference
register and placed by `chalLayout`. -/
theorem chalEnvLayout_place {α : Type} (r : ℕ)
    (q : SubInstrument (Fin (m * n * w) × Kz) (Fin (m * n * w) × Kz) α) :
    (relabel (chalEnvLayout m n w r Kz) (q.frame (Fin r))).frame Unit =
      relabel ((chalLayout m n w r Kz).trans (Equiv.prodPUnit _).symm)
        ((envPlace Unit q).frame (Fin r)) := by
  rw [frame_unit, relabel_relabel, envPlace, frame_relabel, frame_frame, relabel_relabel,
    relabel_relabel]
  exact relabel_frame_eq q _ _ (Equiv.punitProd (Fin r)).symm fun _ _ => rfl

omit [DecidableEq Kz] in
/-- The fixed challenger on the wider work register is the fixed challenger framed by the
memory and the reference register and placed by `chalLayout`. -/
theorem fixedSys_step_chalLayout [NeZero n] (r : ℕ) (H : Fin m → Fin n) (f : Fin c → Fin a)
    (t : Unit) (e : QROMEvent c) :
    (fixedSys (w := w * (Fintype.card Kz * r)) H f).step t e =
      relabel ((chalLayout m n w r Kz).trans (Equiv.prodPUnit _).symm)
        ((((fixedSys (w := w) H f).step t e).frame Kz).frame (Fin r)) := by
  cases e with
  | query =>
    classical
    obtain ⟨E', hE'⟩ : ∃ E' : Fin (m * n * w) × (Kz × Fin r) ≃
        Fin (m * n * (w * (Fintype.card Kz * r))), E' = ((Equiv.prodAssoc _ _ _).symm.trans
          (((Equiv.prodPUnit _).symm.prodCongr (Equiv.refl Kz)).prodCongr
            (Equiv.refl (Fin r)))).trans (chalLayout m n w r Kz) := ⟨_, rfl⟩
    have hV : (oracleU m n (w * (Fintype.card Kz * r)) H : Matrix _ _ ℂ) =
        (Matrix.kroneckerMap (· * ·) (oracleU m n w H : Matrix _ _ ℂ)
          (1 : Matrix (Kz × Fin r) (Kz × Fin r) ℂ)).submatrix E'.symm E'.symm := by
      rw [oracleU_lift]
      unfold kr
      ext i j
      obtain ⟨x, rfl⟩ := E'.surjective i
      obtain ⟨y, rfl⟩ := E'.surjective j
      subst hE'
      generalize (oracleU m n w H : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) = U
      rcases x with ⟨x1, k, i⟩
      rcases y with ⟨y1, k', i'⟩
      simp [chalLayout, ancE, CatCrypt.Quantum.TensorProduct.kronecker_apply,
        CatCrypt.Quantum.TensorProduct.finProdEquiv, Matrix.one_apply, ite_and]
    have hU := CatCrypt.Crypto.Signatures.FSigQROM.relabel_frame_unitary _ E' _ hV
    subst hE'
    simp only [fixedSys, chal, chalStep, CPComp.qbind, CPComp.qpure, relabel_bind,
      SubInstrument.frame_bind, relabel_pure, SubInstrument.frame_pure, ← hU, frame_relabel,
      frame_frame, relabel_relabel, Equiv.trans_assoc]
  | round y =>
    simp only [fixedSys, chal, chalStep, CPComp.qpure, relabel_pure, SubInstrument.frame_pure]

/-- The joint run of `chalAcc` against the fixed challenger on the wider work register is the
joint run of `Z` against the fixed challenger, framed by the reference register and placed by
`chalLayout`. -/
theorem qloop_chalAcc [NeZero n]
    (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ)
    [NeZero (m * n * w)] [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (ψ : ζ → QTest (Fin (m * n * w) × Fin r)) (H : Fin m → Fin n) (f : Fin c → Fin a)
    (N : ℕ) (x : ζ × Unit) :
    qloop (fixedSys (w := w * (Fintype.card Kz * r)) H f) (chalAcc Z r ρ ψ).strat N x =
      relabel ((chalLayout m n w r Kz).trans (Equiv.prodPUnit _).symm)
        ((qloopQ (fixedSys (w := w) H f) Z N x).frame (Fin r)) := by
  induction N generalizing x with
  | zero => simp only [qloop, qloopQ, SubInstrument.frame_pure, relabel_pure]
  | succ N ih =>
    have hn : ∀ z, (chalAcc Z r ρ ψ).strat.next z =
        relabel (chalEnvLayout m n w r Kz) ((Z.next z).frame (Fin r)) := fun _ => rfl
    have ho : ∀ z o, (chalAcc Z r ρ ψ).strat.obs z o =
        relabel (chalEnvLayout m n w r Kz) ((Z.obs z o).frame (Fin r)) := fun _ _ => rfl
    simp only [qloop, qloopQ, SubInstrument.frame_bind, relabel_bind, ih, hn, ho,
      chalEnvLayout_place, fixedSys_step_chalLayout]

/-- The branch at `k` of discarding the right factor, framed by `R`, takes the block `(k, k)`
of the discarded factor. -/
theorem discardRight_frame_branch {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
    (k : Kz) (X : Matrix ((A × Kz) × R) ((A × Kz) × R) ℂ) :
    ((discardRight (A := A) (H := Kz)).frame R).branch k X =
      X.submatrix (fun p => ((p.1, k), p.2)) (fun p => ((p.1, k), p.2)) := by
  ext p q
  simp [DSubInstrument.branch_frame_apply, discardRight, discardKraus, Matrix.mul_apply]

/-- The trace of `chalEffect F` against a matrix placed by `chalLayout` is the trace of `F`
against its partial trace over the private register and the memory. -/
theorem trace_chalEffect_mul (r : ℕ)
    (F : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (Y : Matrix (((Fin (m * n * w) × Unit) × Kz) × Fin r)
      (((Fin (m * n * w) × Unit) × Kz) × Fin r) ℂ) :
    (chalEffect r Kz F *
        Y.submatrix (chalLayout m n w r Kz).symm (chalLayout m n w r Kz).symm).trace =
      (F * ∑ k : Kz, Y.submatrix (fun p : Fin (m * n * w) × Fin r => (((p.1, ()), k), p.2))
        (fun p : Fin (m * n * w) × Fin r => (((p.1, ()), k), p.2))).trace := by
  have hY : Y.submatrix (chalLayout m n w r Kz).symm (chalLayout m n w r Kz).symm =
      (Y.submatrix (chalSplit _ r Kz).symm (chalSplit _ r Kz).symm).submatrix
        ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz))
        ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz)) := by
    simp only [Matrix.submatrix_submatrix]
    rfl
  have htr := trace_submatrix_equiv ((chalLayout m n w r Kz).symm.trans (chalSplit _ r Kz)).symm
    (Matrix.kroneckerMap (· * ·) F (1 : Matrix (Unit × Kz) (Unit × Kz) ℂ) *
      Y.submatrix (chalSplit _ r Kz).symm (chalSplit _ r Kz).symm)
  rw [Equiv.symm_symm] at htr
  rw [hY, chalEffect, Matrix.submatrix_mul_equiv, htr]
  simp only [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diag_apply,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.one_apply]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).symm)
  simp [chalSplit, Prod.ext_iff, Finset.sum_ite_eq]

/-- **Step C.** The acceptance of the tests after the view of `Z` against the fixed challenger
is the trace of the input times the acceptance probability of `chalAcc` against the fixed
challenger on the wider work register. -/
theorem accept_fixedSys_eq_chalAcc [NeZero n]
    (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ)
    [NeZero (m * n * w)] [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (ψ : ζ → QTest (Fin (m * n * w) × Fin r)) (hρ : ρ.PosSemidef)
    (H : Fin m → Fin n) (f : Fin c → Fin a) :
    accept ((qviewQ (fixedSys (w := w) H f) Z).frame (Fin r)) ψ ρ =
      ENNReal.ofReal ρ.trace.re *
        viewAcc (fixedSys (w := w * (Fintype.card Kz * r)) H f) (chalAcc Z r ρ ψ) := by
  classical
  set E : ((Fin (m * n * w) × Unit) × Kz) × Fin r ≃
      Fin (m * n * (w * (Fintype.card Kz * r))) × Unit := (chalLayout m n w r Kz).trans
    (Equiv.prodPUnit (Fin (m * n * (w * (Fintype.card Kz * r))))).symm with hE
  set P := (qloopQ (fixedSys (w := w) H f) Z Z.rounds (Z.init, ())).frame (Fin r) with hP
  set ρ' := prepState Z (Fin r) ρ with hρ'
  have h1 := ((appendBasis (A := Fin (m * n * w)) ()).frame (Fin r)).posSemidef_branch_apply () hρ
  have h2 : ρ'.PosSemidef :=
    ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply () h1
  have hL : accept ((qviewQ (fixedSys (w := w) H f) Z).frame (Fin r)) ψ ρ =
      accept P (fun x => QTest.comp ((discardBoth Kz x.1).frame (Fin r)) ψ) ρ' := by
    have e : (qviewQ (fixedSys (w := w) H f) Z).frame (Fin r) =
        ((appendBasis (A := Fin (m * n * w)) ()).frame (Fin r)).bind fun _ =>
          ((appendBasis Z.initReg).frame (Fin r)).bind fun _ =>
            P.bind fun x => (discardBoth Kz x.1).frame (Fin r) := by
      simp only [qviewQ, discardBoth, SubInstrument.frame_bind]
      rfl
    rw [e, accept_bind_unit _ _ _ hρ, accept_bind_unit _ _ _ h1]
    exact accept_bind _ _ _ h2
  let tt : Bool → QTest (Fin (m * n * (w * (Fintype.card Kz * r)))) := fun b =>
    if b then QTest.trace _ else QTest.zero _
  let T : ζ × Unit → QTest (Fin (m * n * (w * (Fintype.card Kz * r))) × Unit) := fun x =>
    QTest.comp ((discardRight (A := Fin _) (H := Unit)).bind fun _ =>
      (chalAcc Z r ρ ψ).post x.1) tt
  have hR : viewAcc (fixedSys (w := w * (Fintype.card Kz * r)) H f) (chalAcc Z r ρ ψ) =
      accept P (fun x => (T x).reindex E)
        (((appendBasis (A := Fin _) ()).branch () (chalInit Z r ρ).val).submatrix E E) := by
    have hpr : ∀ (X : CPComp (m * n * (w * (Fintype.card Kz * r))) Bool)
        (σ : DensityMatrix (m * n * (w * (Fintype.card Kz * r)))),
        X.prTrue σ = accept X tt σ.val := fun X σ => by
      simp [CPComp.prTrue_def, prTrue_Q, accept, tt, QTest.trace, QTest.zero]
    have hσ := (appendBasis (A := Fin (m * n * (w * (Fintype.card Kz * r))))
      ()).posSemidef_branch_apply () (chalAcc Z r ρ ψ).init.psd
    rw [viewAcc, hpr]
    simp only [qview, CPComp.qbind, SubInstrument.bind_assoc, SubInstrument.pure_bind]
    rw [accept_bind_unit _ _ _ (chalAcc Z r ρ ψ).init.psd, accept_bind _ _ _ hσ, qloop_chalAcc]
    rfl
  have htest : ∀ (x : ζ × Unit) (Y : Matrix (((Fin (m * n * w) × Unit) × Kz) × Fin r)
      (((Fin (m * n * w) × Unit) × Kz) × Fin r) ℂ), Y.PosSemidef →
      ((T x).reindex E).toFun Y = (QTest.comp ((discardBoth Kz x.1).frame (Fin r)) ψ).toFun Y := by
    intro x Y hY
    set Q : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ :=
      ∑ k : Kz, Y.submatrix (fun p => (((p.1, ()), k), p.2)) (fun p => (((p.1, ()), k), p.2))
      with hQ
    have hQpsd : Q.PosSemidef := Matrix.posSemidef_sum _ fun k _ => hY.submatrix _
    have hl : ((T x).reindex E).toFun Y = ENNReal.ofReal (chalEffect r Kz (ψ x.1).effect *
        Y.submatrix (chalLayout m n w r Kz).symm (chalLayout m n w r Kz).symm).trace.re := by
      change accept ((discardRight (A := Fin _) (H := Unit)).bind fun _ =>
        (chalAcc Z r ρ ψ).post x.1) tt (Y.submatrix E.symm E.symm) = _
      rw [accept_bind_unit _ _ _ (hY.submatrix _), discardRight_branch_apply]
      simp only [accept, tsum_fintype, Fintype.sum_bool, tt, chalAcc, ite_true,
        Bool.false_eq_true, ite_false, QTest.trace, QTest.zero, add_zero, trace_effMeas_true,
        Matrix.submatrix_submatrix]
      rfl
    have hr : (QTest.comp ((discardBoth Kz x.1).frame (Fin r)) ψ).toFun Y =
        (ψ x.1).toFun Q := by
      change accept ((discardBoth Kz x.1).frame (Fin r)) ψ Y = _
      simp only [discardBoth, SubInstrument.frame_bind, SubInstrument.frame_pure]
      have hs := (ψ x.1).map_tsum (fun k : Kz => Y.submatrix (fun p => (((p.1, ()), k), p.2))
        (fun p => (((p.1, ()), k), p.2))) (fun k => hY.submatrix _) Summable.of_finite
      rw [tsum_fintype, tsum_fintype] at hs
      rw [CatCrypt.Quantum.BornStrat.accept_bind_tsum _ _ _ hY, tsum_fintype, hQ, hs]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [accept_bind_unit _ _ _ (((discardRight (A := Fin (m * n * w) × Unit) (H := Kz)).frame
        (Fin r)).posSemidef_branch_apply k hY), CatCrypt.Quantum.BornStrat.accept_pure,
        discardRight_frame_branch, discardRight_frame_branch, Matrix.submatrix_submatrix]
      rfl
    rw [hl, hr, (ψ x.1).toFun_eq_effect hQpsd, trace_chalEffect_mul]
  rw [hL, hR]
  by_cases ht : ρ.trace.re = 0
  · have hnn := Complex.nonneg_iff.1 hρ.trace_nonneg
    have htr : ρ.trace = 0 := Complex.ext ht (by simpa using hnn.2.symm)
    have h0 : ρ = 0 := (hρ.trace_eq_zero_iff).1 htr
    have hz : ρ' = 0 := by
      rw [hρ', prepState, h0]
      simp
    rw [ht, hz, ENNReal.ofReal_zero, zero_mul]
    simp [accept, QTest.map_zero]
  · have hp : 0 < ρ.trace.re :=
      lt_of_le_of_ne (Complex.nonneg_iff.1 hρ.trace_nonneg).1 (Ne.symm ht)
    have hinit : ((appendBasis (A := Fin _) ()).branch () (chalInit Z r ρ).val).submatrix E E =
        (((ρ.trace.re)⁻¹ : ℝ) : ℂ) • ρ' := by
      have hσ : ((((ρ.trace.re)⁻¹ : ℝ) : ℂ) • ρ').PosSemidef := by
        have : (0 : ℝ) ≤ (ρ.trace.re)⁻¹ := inv_nonneg.2 hp.le
        exact h2.smul (by exact_mod_cast this)
      have hpt : ρ'.trace = ρ.trace := by
        simp [hρ', prepState, Matrix.trace, Matrix.diag, DSubInstrument.branch_frame_apply,
          MatrixMap.amplify_apply, appendBasis_branch_apply, Fintype.sum_prod_type]
      have h1 : ((((ρ.trace.re)⁻¹ : ℝ) : ℂ) • ρ').trace = 1 := by
        have hreal : ρ.trace = ((ρ.trace.re : ℝ) : ℂ) := Complex.ext (by simp)
          (by simpa using (Complex.nonneg_iff.1 hρ.trace_nonneg).2.symm)
        have hne : ((ρ.trace.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        simp only [Matrix.trace_smul, hpt, smul_eq_mul, Complex.ofReal_inv]
        exact (congrArg (((ρ.trace.re : ℝ) : ℂ)⁻¹ * ·) hreal).trans (inv_mul_cancel₀ hne)
      rw [chalInit, dite_eq_left_of_eq_true]
      · ext p q
        simp [hE, appendBasis_branch_apply, hρ']
      · exact eq_true ⟨hσ.submatrix _, (trace_submatrix_equiv _ _).trans h1⟩
    rw [hinit]
    simp only [accept]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have hb := P.posSemidef_branch_apply x h2
    have hc : (((ρ.trace.re)⁻¹ : ℝ) : ℂ) = (((ρ.trace.re)⁻¹.toNNReal : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hp.le)]
    rw [LinearMap.map_smul, hc, QTest.map_smul _ _ _ hb, htest x _ hb, ← mul_assoc]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hp.le]
    have h1 : ρ.trace.re * ((ρ.trace.re)⁻¹.toNNReal : ℝ) = 1 := by
      rw [Real.coe_toNNReal _ (inv_nonneg.2 hp.le)]
      exact mul_inv_cancel₀ hp.ne'
    rw [h1, ENNReal.ofReal_one, one_mul]

end ChalAcc

end CatCrypt.Quantum.QROM
