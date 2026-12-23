/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QROM.PredicateBound

/-!
# The potential of a monotone database property along a compressed run

The progress calculus for a monotone database property `P` of the compressed oracle. The
potential of a subnormalised state `M` on the joint register of an environment and the
compressed database is `√ tr (Π_P M)`, with `Π_P` the projector onto the databases
satisfying `P`. A subinstrument makes progress `ε` from weight `N` when, on a positive
state supported on the databases with at most `N` entries, it raises the potential by at
most `ε √ tr M`. Progress is closed under sequencing, and an operation on the register of
the environment makes progress `0`.

A write `write x v` sets a database entry to a chosen value, so it preserves the potential
calculus only when it is safe for `P`: a database whose restriction off `x` fails `P`
fails `P` with `v` at `x`. Without this hypothesis no progress bound holds, as the
property `P D := D x₀ = v₀` and a program writing `v₀` at `x₀` show.

## Main definitions

* `WriteSafe P x v`, `RWProg.WritesSafe P` — a write, and all writes of a program, are safe
  for `P`
* `predProjL w P`, `predMass w P M` — the projector onto `P` on the joint register and the
  mass of `M` on it
* `Progress w P ε N s` — the subinstrument `s` makes progress `ε` from weight `N`
* `prDbStrat P s₀ sig Z T q ρ` — the probability that the database satisfies `P` after `T`
  activations of the environment `Z` against the compressed challenger

## Main results

* `RWProg.writesSafe_ret`, `writeSafe_of_insensitive` — safety of writes
* `predMass_nonneg`, `predMass_le_trace_re`, `predMass_tsum` — the mass of a positive state
* `sqrt_predMass_le_of_nrm_bound` — progress from a bound on the flat register, for a test
  after the Kraus family against a test before it
* `progress_pure`, `Progress.bind` — closure of progress
* `progress_cmpQuery`, `progress_readOp`, `progress_writeOp` — the progress of one operation
* `progress_exec`, `progress_cmpSys_step`, `progress_qloop` — the progress of a signer
  program, of one activation and of a run
* `prDbStrat_le` — the predicate bound along a run against the compressed challenger

## References

* [Zhandry — How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability, CRYPTO 2019]
* [Chung, Fehr, Huang, Liao — On the Compressed-Oracle Technique, and Post-Quantum Security
  of Proofs of Sequential Work, EUROCRYPT 2021]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel
open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft)

namespace CatCrypt.Quantum.QROM

variable {m n w : ℕ} [NeZero n] {α β : Type}

/-! ## Safe writes -/

/-- The write of `v` at `x` is safe for `P`: a database whose restriction off `x` fails `P`
fails `P` with `v` at `x`. -/
def WriteSafe (P : Db m n → Bool) (x : Fin m) (v : Fin n) : Prop :=
  ∀ D : Db m n, P (Function.update D x (Fin.last n)) = false →
    P (Function.update D x v.castSucc) = false

/-- Every write of the program is safe for `P`. -/
def RWProg.WritesSafe (P : Db m n → Bool) : RWProg m n α → Prop
  | .ret _ => True
  | .read _ k => ∀ v, (k v).WritesSafe P
  | .write x v k => WriteSafe P x v ∧ k.WritesSafe P

omit [NeZero n] in
/-- A program without operations has safe writes. -/
theorem RWProg.writesSafe_ret (P : Db m n → Bool) (r : α) :
    (RWProg.ret r : RWProg m n α).WritesSafe P := by
  simp [RWProg.WritesSafe]

omit [NeZero n] in
/-- A write at an entry on which `P` does not depend is safe. -/
theorem writeSafe_of_insensitive (P : Db m n → Bool) (x : Fin m) (v : Fin n)
    (h : ∀ (D : Db m n) (u : Fin (n + 1)), P (Function.update D x u) = P D) :
    WriteSafe P x v := by
  intro D hD
  grind

/-! ## The potential -/

variable (w) in
/-- The projector onto the databases satisfying `P`, on the joint register. -/
def predProjL (P : Db m n → Bool) :
    Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ :=
  liftL (Fin (m * n * w)) (predDbProj P)

variable (w) in
/-- The mass of `M` on the databases satisfying `P`. -/
def predMass (P : Db m n → Bool)
    (M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ) :
    ℝ :=
  (predProjL w P * M).trace.re

variable (w) in
/-- The subinstrument `s` **makes progress `ε` from weight `N`**: on a positive state `M`
supported on the databases with at most `N` entries, the square root of the mass on `P`,
summed over the outcomes, grows by at most `ε √ tr M`. -/
def Progress (P : Db m n → Bool) (ε : ℝ) (N : ℕ)
    (s : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α) : Prop :=
  ∀ M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ,
    M.PosSemidef → SuppOn (Prod.snd ⁻¹' dbLe m n N) M →
      Real.sqrt (predMass w P ((s.bind fun _ => SubInstrument.pure ()).branch () M)) ≤
        Real.sqrt (predMass w P M) + ε * Real.sqrt M.trace.re

/-- The trace of the product of a projector with a positive state is nonnegative. -/
private theorem trace_re_proj_mul_nonneg {X : Type} [Fintype X] (Q : Matrix X X ℂ)
    (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q) {M : Matrix X X ℂ} (hM : M.PosSemidef) :
    0 ≤ (Q * M).trace.re := by
  have hcyc : (Q * M * Qᴴ).trace = (Q * M).trace := by
    rw [Matrix.trace_mul_cycle, hQ, hQ2]
  rw [← hcyc]
  exact (hM.mul_mul_conjTranspose_same Q).trace_re_nonneg

/-- A square-root bound for a summable family: when each term is at most `(√ p i + ε √ t i) ^ 2`,
the square root of the total is at most `√ (∑ p) + ε √ (∑ t)`. -/
theorem sqrt_tsum_le_of_le_sq {ι : Type} {ε : ℝ} (hε : 0 ≤ ε) (p t y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i)
    (hsp : Summable p) (hst : Summable t) (hsy : Summable y)
    (h : ∀ i, y i ≤ (Real.sqrt (p i) + ε * Real.sqrt (t i)) ^ 2) :
    Real.sqrt (∑' i, y i) ≤ Real.sqrt (∑' i, p i) + ε * Real.sqrt (∑' i, t i) := by
  set A := Real.sqrt (∑' i, p i) with hA
  set B := Real.sqrt (∑' i, t i) with hB
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑' i, p i := Real.sq_sqrt (tsum_nonneg hp)
  have hBsq : B ^ 2 = ∑' i, t i := Real.sq_sqrt (tsum_nonneg ht)
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, y i ≤ (A + ε * B) ^ 2 := fun F => by
    have hcs : ∑ i ∈ F, Real.sqrt (p i) * Real.sqrt (t i) ≤
        Real.sqrt (∑ i ∈ F, p i) * Real.sqrt (∑ i ∈ F, t i) :=
      Real.sum_sqrt_mul_sqrt_le F hp ht
    have hpF : ∑ i ∈ F, p i ≤ A ^ 2 := by
      rw [hAsq]
      exact hsp.sum_le_tsum F fun i _ => hp i
    have htF : ∑ i ∈ F, t i ≤ B ^ 2 := by
      rw [hBsq]
      exact hst.sum_le_tsum F fun i _ => ht i
    have hpF' : Real.sqrt (∑ i ∈ F, p i) ≤ A := by
      rw [hA]
      exact Real.sqrt_le_sqrt (hsp.sum_le_tsum F fun i _ => hp i)
    have htF' : Real.sqrt (∑ i ∈ F, t i) ≤ B :=
      Real.sqrt_le_sqrt (hst.sum_le_tsum F fun i _ => ht i)
    have hexp : ∑ i ∈ F, y i ≤
        ∑ i ∈ F, p i + 2 * ε * (∑ i ∈ F, Real.sqrt (p i) * Real.sqrt (t i)) +
          ε ^ 2 * ∑ i ∈ F, t i := by
      have hterm : ∀ i ∈ F, y i ≤ p i + 2 * ε * (Real.sqrt (p i) * Real.sqrt (t i)) +
          ε ^ 2 * t i := fun i _ => by
        have h1 := h i
        have h2 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i)
        have h3 : Real.sqrt (t i) ^ 2 = t i := Real.sq_sqrt (ht i)
        nlinarith [h1, h2, h3]
      calc ∑ i ∈ F, y i ≤ ∑ i ∈ F, (p i + 2 * ε * (Real.sqrt (p i) * Real.sqrt (t i)) +
              ε ^ 2 * t i) := Finset.sum_le_sum hterm
        _ = ∑ i ∈ F, p i + 2 * ε * (∑ i ∈ F, Real.sqrt (p i) * Real.sqrt (t i)) +
              ε ^ 2 * ∑ i ∈ F, t i := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hS : ∑ i ∈ F, Real.sqrt (p i) * Real.sqrt (t i) ≤ A * B :=
      hcs.trans (mul_le_mul hpF' htF' (Real.sqrt_nonneg _) hA0)
    have h1 : ε * (∑ i ∈ F, Real.sqrt (p i) * Real.sqrt (t i)) ≤ ε * (A * B) :=
      mul_le_mul_of_nonneg_left hS hε
    have h2 : ε ^ 2 * (∑ i ∈ F, t i) ≤ ε ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_left htF (by positivity)
    nlinarith [hexp, hpF, h1, h2]
  have hle : ∑' i, y i ≤ (A + ε * B) ^ 2 := hsy.tsum_le_of_sum_le hfin
  calc Real.sqrt (∑' i, y i) ≤ Real.sqrt ((A + ε * B) ^ 2) := Real.sqrt_le_sqrt hle
    _ = A + ε * B := Real.sqrt_sq (by positivity)

omit [NeZero n] in
/-- The lifted projector of a database property is self-adjoint. -/
theorem predProjL_conjTranspose (P : Db m n → Bool) : (predProjL w P)ᴴ = predProjL w P := by
  simp [predProjL, liftL_conjTranspose, predDbProj_conjTranspose]

omit [NeZero n] in
/-- The lifted projector of a database property is idempotent. -/
theorem predProjL_mul_self (P : Db m n → Bool) :
    predProjL w P * predProjL w P = predProjL w P := by
  simp [predProjL, liftL_mul, predDbProj_mul_self]

omit [NeZero n] in
/-- The mass of a positive state on `P` is nonnegative. -/
theorem predMass_nonneg (P : Db m n → Bool)
    {M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ}
    (hM : M.PosSemidef) :
    0 ≤ predMass w P M :=
  trace_re_proj_mul_nonneg _ (predProjL_conjTranspose P) (predProjL_mul_self P) hM

omit [NeZero n] in
/-- The mass of a positive state on `P` is at most its trace. -/
theorem predMass_le_trace_re (P : Db m n → Bool)
    {M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ}
    (hM : M.PosSemidef) :
    predMass w P M ≤ M.trace.re := by
  have hQ : ((1 : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ) - predProjL w P)ᴴ = 1 - predProjL w P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, predProjL_conjTranspose]
  have hQ2 : ((1 : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ) - predProjL w P) * (1 - predProjL w P) =
      1 - predProjL w P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, predProjL_mul_self]
    abel
  have h := trace_re_proj_mul_nonneg _ hQ hQ2 hM
  rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re] at h
  have : predMass w P M = (predProjL w P * M).trace.re := rfl
  linarith

omit [NeZero n] in
/-- The mass of the sum of a summable family is the sum of the masses. -/
theorem predMass_tsum (P : Db m n → Bool) {ι : Type}
    {f : ι → Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ}
    (hf : Summable f) :
    predMass w P (∑' i, f i) = ∑' i, predMass w P (f i) := by
  have hmul : Summable fun i => predProjL w P * f i :=
    MatrixMap.summable_comp (LinearMap.mulLeft ℂ (predProjL w P)) hf
  have key : predProjL w P * (∑' i, f i) = ∑' i, predProjL w P * f i := by
    simpa using MatrixMap.map_tsum (LinearMap.mulLeft ℂ (predProjL w P)) hf
  change (predProjL w P * ∑' i, f i).trace.re = _
  rw [key, Matrix.trace_tsum hmul, Complex.re_tsum (Matrix.summable_trace hmul)]
  rfl

omit [NeZero n] in
/-- Discarding the outcome of `s` applies its total map: the branch at the unit outcome of `s`
followed by a return is the sum of the branches of `s`. -/
theorem branch_bind_pure_unit
    (s : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α)
    (M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ) :
    (s.bind fun _ => SubInstrument.pure ()).branch () M = s.total M := by
  simp [SubInstrument.bind, DSubInstrument.branch_bind_apply, DSubInstrument.total_apply]

omit [NeZero n] in
/-- Returning a value makes progress `0`. -/
theorem progress_pure (P : Db m n → Bool) (N : ℕ) (r : α) :
    Progress w P 0 N (SubInstrument.pure r) := by
  intro M _ _
  rw [branch_bind_pure_unit, DSubInstrument.total_pure, LinearMap.id_apply]
  simp

omit [NeZero n] in
/-- **Progress composes.** -/
theorem Progress.bind (P : Db m n → Bool) {ε₁ ε₂ : ℝ} {N N' : ℕ}
    {s : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α}
    {k : α → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) β}
    (hε₂ : 0 ≤ ε₂) (hs : Progress w P ε₁ N s)
    (hw : MapsSupp s (Prod.snd ⁻¹' dbLe m n N) (fun _ => Prod.snd ⁻¹' dbLe m n N'))
    (hk : ∀ b, Progress w P ε₂ N' (k b)) :
    Progress w P (ε₁ + ε₂) N (s.bind k) := by
  classical
  intro M hM hsupp
  set u : α → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) Unit :=
    fun a => (k a).bind fun _ => SubInstrument.pure () with hu
  set J : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α :=
    s.bind fun a => (u a).bind fun _ => SubInstrument.pure a with hJ
  have hMa : ∀ a, (s.branch a M).PosSemidef := fun a => s.posSemidef_branch_apply a hM
  have hJbranch : ∀ a, J.branch a M = (u a).branch () (s.branch a M) := fun a => by
    rw [hJ, DSubInstrument.branch_bind_bind_unit_ret, LinearMap.comp_apply]
  have hJpos : ∀ a, (J.branch a M).PosSemidef := fun a => J.posSemidef_branch_apply a hM
  have hcollapse : ((s.bind k).bind fun _ => SubInstrument.pure ()).branch () M
      = ∑' a, J.branch a M := by
    rw [SubInstrument.bind_assoc, DSubInstrument.branch_bind_apply]
    exact tsum_congr fun a => (hJbranch a).symm
  set p : α → ℝ := fun a => predMass w P (s.branch a M) with hp
  set t : α → ℝ := fun a => (s.branch a M).trace.re with ht
  set y : α → ℝ := fun a => predMass w P (J.branch a M) with hy
  have ht0 : ∀ a, 0 ≤ t a := fun a => (hMa a).trace_re_nonneg
  have hp0 : ∀ a, 0 ≤ p a := fun a => predMass_nonneg P (hMa a)
  have hy0 : ∀ a, 0 ≤ y a := fun a => predMass_nonneg P (hJpos a)
  have hst : Summable t := s.isCPTNIFamily.summable_trace_re_apply hM
  have hsp : Summable p :=
    Summable.of_nonneg_of_le hp0 (fun a => predMass_le_trace_re P (hMa a)) hst
  have htrle : ∀ a, (J.branch a M).trace.re ≤ t a := fun a => by
    rw [hJbranch a]
    exact (u a).trace_re_branch_apply_le () (hMa a)
  have hsy : Summable y :=
    Summable.of_nonneg_of_le hy0
      (fun a => (predMass_le_trace_re P (hJpos a)).trans (htrle a)) hst
  have hkey : ∀ a, y a ≤ (Real.sqrt (p a) + ε₂ * Real.sqrt (t a)) ^ 2 := fun a => by
    have h := hk a (s.branch a M) (hMa a) (hw a M hsupp)
    rw [← hJbranch a] at h
    have hc : 0 ≤ Real.sqrt (p a) + ε₂ * Real.sqrt (t a) :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε₂ (Real.sqrt_nonneg _))
    nlinarith [Real.sq_sqrt (hy0 a), Real.sqrt_nonneg (y a)]
  have hps : ∑' a, p a =
      predMass w P ((s.bind fun _ => SubInstrument.pure ()).branch () M) := by
    rw [branch_bind_pure_unit, DSubInstrument.total_apply,
      predMass_tsum P (s.summable_branch_apply M)]
  rw [hcollapse, predMass_tsum P (J.summable_branch_apply M)]
  refine (sqrt_tsum_le_of_le_sq hε₂ p t y hp0 ht0 hsp hst hsy hkey).trans ?_
  have h1 : Real.sqrt (∑' a, p a) ≤ Real.sqrt (predMass w P M) + ε₁ * Real.sqrt M.trace.re := by
    rw [hps]
    exact hs M hM hsupp
  have h2 : Real.sqrt (∑' a, t a) ≤ Real.sqrt M.trace.re :=
    Real.sqrt_le_sqrt (s.tsum_trace_re_le hM)
  nlinarith [Real.sqrt_nonneg M.trace.re, Real.sqrt_nonneg (∑' a, t a)]

omit [NeZero n] in
/-- An operation on the register of the environment makes progress `0`: its Kraus operators
commute with the projector onto `P`. -/
theorem progress_frame (P : Db m n → Bool) (N : ℕ) (W : CPComp (m * n * w) α) :
    Progress w P 0 N (W.frame (Fin ((n + 1) ^ m))) := by
  classical
  intro M hM _
  have hdiag : predProjL w P = Matrix.diagonal
      fun x : Fin (m * n * w) × Fin ((n + 1) ^ m) =>
        if P ((dbIndex m n).symm x.2) then (1 : ℂ) else 0 := by
    simp [predProjL, liftL, predDbProj, Matrix.diagonal, Prod.ext_iff, ite_and]
  have hmass : ∀ X : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ, predMass w P X = ∑ b : Fin ((n + 1) ^ m),
      if P ((dbIndex m n).symm b) then (X.submatrix (·, b) (·, b)).trace.re else 0 := by
    intro X
    rw [predMass, hdiag]
    simp [Matrix.trace, Matrix.diagonal_mul, Complex.re_sum, Fintype.sum_prod_type_right,
      ite_mul, apply_ite Complex.re]
  have hle : predMass w P (W.total.amplify (Fin ((n + 1) ^ m)) M) ≤ predMass w P M := by
    rw [hmass, hmass]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · rw [MatrixMap.amplify_apply_submatrix]
      exact DSubInstrument.isTNI_total W _ (hM.submatrix _)
    · exact le_rfl
  rw [branch_bind_pure_unit, DSubInstrument.total_frame, zero_mul, add_zero]
  exact Real.sqrt_le_sqrt hle

/-! ## The potential on the flat register -/

omit [NeZero n] in
/-- The projector onto `P` on the joint register is the projector on the flat register,
relabelled along `finProdEquiv`. -/
private theorem predProjL_eq_submatrix (P : Db m n → Bool) :
    predProjL w P = (predProj P (m * n * w)).submatrix
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)) := by
  ext x y
  simp only [predProjL, liftL_apply, predProj, submatrix_apply, TensorProduct.kronecker_apply,
    Equiv.symm_apply_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [NeZero n] in
/-- The mass on `P` of a state of the joint register is the mass of its relabelling on the
flat register. -/
theorem predMass_eq_trace_submatrix (P : Db m n → Bool)
    (M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ) :
    predMass w P M = (predProj P (m * n * w) *
      M.submatrix (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
        (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm).trace.re := by
  have hM : M = (M.submatrix (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm).submatrix
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)) := by
    simp [Matrix.submatrix_submatrix]
  rw [predMass, predProjL_eq_submatrix]
  conv_lhs => rw [hM]
  rw [Matrix.submatrix_mul_equiv,
    ← Equiv.symm_symm (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)),
    trace_submatrix_equiv]

omit [NeZero n] in
/-- The trace of a projector against a conjugated state is the trace against the state
conjugated by the composite. -/
theorem trace_proj_conj {X : Type} [Fintype X] (Q : Matrix X X ℂ)
    (hQH : Qᴴ = Q) (hQ2 : Q * Q = Q) (C M : Matrix X X ℂ) :
    (Q * (C * M * Cᴴ)).trace = (Q * C * M * (Q * C)ᴴ).trace := by
  rw [Matrix.conjTranspose_mul, hQH]
  calc (Q * (C * M * Cᴴ)).trace = (Q * Q * (C * M * Cᴴ)).trace := by rw [hQ2]
    _ = (Q * (C * M * Cᴴ) * Q).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (Q * C * M * (Cᴴ * Q)).trace := by simp only [Matrix.mul_assoc]

omit [NeZero n] in
/-- **Progress from a bound on the flat register, for two tests.** A Kraus family whose
operators move amplitude at most `ε ‖z‖` into `P'`, beyond the amplitude already on `P`, from
vectors supported on databases with at most `N` entries, raises the potential of `P'` over the
potential of `P` by at most `ε √ tr M`. -/
theorem sqrt_predMass_le_of_nrm_bound {ι : Type} [Fintype ι] (P' P : Db m n → Bool) {ε : ℝ}
    (hε : 0 ≤ ε) (N : ℕ)
    (K : ι → Matrix (Fin (m * n * w * (n + 1) ^ m)) (Fin (m * n * w * (n + 1) ^ m)) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hstep : ∀ z : Fin (m * n * w * (n + 1) ^ m) → ℂ, SuppLe (m := m) (n := n) N z →
      ∑ i, nrm (predProj P' (m * n * w) *ᵥ (K i *ᵥ z)) ^ 2 ≤
        (nrm (predProj P (m * n * w) *ᵥ z) + ε * nrm z) ^ 2)
    (M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ)
    (hM : M.PosSemidef) (hsupp : SuppOn (Prod.snd ⁻¹' dbLe m n N) M) :
    Real.sqrt (predMass w P'
        ((relabel (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
          (SubInstrument.ofKraus K hK)).total M)) ≤
      Real.sqrt (predMass w P M) + ε * Real.sqrt M.trace.re := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_eq_sum_vecMulVec_of_posSemidef
    (hM.submatrix (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm)
  have hMM : M = (M.submatrix (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm).submatrix
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
      (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)) := by
    simp [Matrix.submatrix_submatrix]
  have hsupψ : ∀ k, SuppLe (m := m) (n := n) N (ψ k) := by
    intro k L hL
    have hM0 : M ((TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm L)
        ((TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm L) = 0 := by
      by_contra h0
      have hmem := (hsupp _ _ h0).1
      simp only [Set.mem_preimage, dbLe, Set.mem_ofPred_eq] at hmem
      rw [totWeight] at hL
      omega
    have hentry : ∑ k', ψ k' L * star (ψ k' L) = 0 := by
      have h := congrFun (congrFun hψ L) L
      rw [Matrix.submatrix_apply, hM0] at h
      simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] at h
      exact h.symm
    have hnorm : ∑ k', ‖ψ k' L‖ ^ 2 = 0 := by
      have hcast : ((∑ k', ‖ψ k' L‖ ^ 2 : ℝ) : ℂ) = ∑ k', ψ k' L * star (ψ k' L) := by
        push_cast
        exact Finset.sum_congr rfl fun k' _ => by
          rw [Complex.star_def, Complex.mul_conj']
      rw [hentry] at hcast
      exact_mod_cast hcast
    have hz : ‖ψ k L‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => by positivity).mp hnorm k
        (Finset.mem_univ k)
    simpa using hz
  have hmass : predMass w P M = ∑ k, nrm (predProj P (m * n * w) *ᵥ ψ k) ^ 2 := by
    rw [predMass_eq_trace_submatrix, hψ]
    have hc : (predProj P (m * n * w) * ∑ k, vecMulVec (ψ k) (star (ψ k))).trace =
        (predProj P (m * n * w) * (∑ k, vecMulVec (ψ k) (star (ψ k))) *
          (predProj P (m * n * w))ᴴ).trace := by
      rw [predProj_conjTranspose]
      conv_lhs => rw [← predProj_mul_self P]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hc, trace_mul_sum_vecMulVec_mul_conjTranspose, Complex.ofReal_re]
  have htr : M.trace.re = ∑ k, nrm (ψ k) ^ 2 := by
    rw [← trace_submatrix_equiv (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)) M, hψ]
    have h := trace_mul_sum_vecMulVec_mul_conjTranspose
      (1 : Matrix (Fin (m * n * w * (n + 1) ^ m)) (Fin (m * n * w * (n + 1) ^ m)) ℂ) ψ
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h
    rw [h, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.one_mulVec]
  have hbr : predMass w P' ((relabel
        (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
        (SubInstrument.ofKraus K hK)).total M) =
      ∑ k, ∑ i, nrm (predProj P' (m * n * w) *ᵥ (K i *ᵥ ψ k)) ^ 2 := by
    rw [relabel_ofKraus, DSubInstrument.total_ofKraus]
    simp only [Equiv.symm_symm]
    have hterm : ∀ i, predMass w P' (MatrixMap.conj ((K i).submatrix
        (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
        (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))) M) =
        ∑ k, nrm (predProj P' (m * n * w) *ᵥ (K i *ᵥ ψ k)) ^ 2 := by
      intro i
      rw [MatrixMap.conj_apply, predMass_eq_trace_submatrix]
      have hsub : ((K i).submatrix
            (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
            (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)) * M *
          ((K i).submatrix
            (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
            (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)))ᴴ).submatrix
          (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
          (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm =
          K i * M.submatrix (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
            (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm * (K i)ᴴ := by
        rw [Matrix.conjTranspose_submatrix]
        conv_lhs => rw [hMM]
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
        simp
      rw [hsub, hψ, trace_proj_conj _ (predProj_conjTranspose P') (predProj_mul_self P'),
        trace_mul_sum_vecMulVec_mul_conjTranspose, Complex.ofReal_re]
      exact Finset.sum_congr rfl fun k _ => by rw [← mulVec_mulVec]
    have hsum : predMass w P' ((∑ a, MatrixMap.conj ((K a).submatrix
          (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
          (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)))) M) =
        ∑ i, predMass w P' (MatrixMap.conj ((K i).submatrix
          (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))
          (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m))) M) := by
      rw [LinearMap.sum_apply]
      simp only [predMass, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hsum, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i, Finset.sum_comm]
  have hkey : ∀ k, ∑ i, nrm (predProj P' (m * n * w) *ᵥ (K i *ᵥ ψ k)) ^ 2 ≤
      (Real.sqrt (nrm (predProj P (m * n * w) *ᵥ ψ k) ^ 2) +
        ε * Real.sqrt (nrm (ψ k) ^ 2)) ^ 2 := by
    intro k
    rw [Real.sqrt_sq (nrm_nonneg _), Real.sqrt_sq (nrm_nonneg _)]
    exact hstep (ψ k) (hsupψ k)
  rw [hbr, hmass, htr]
  have h := sqrt_tsum_le_of_le_sq (ι := Fin (m * n * w * (n + 1) ^ m)) hε
    (fun k => nrm (predProj P (m * n * w) *ᵥ ψ k) ^ 2) (fun k => nrm (ψ k) ^ 2)
    (fun k => ∑ i, nrm (predProj P' (m * n * w) *ᵥ (K i *ᵥ ψ k)) ^ 2)
    (fun _ => by positivity) (fun _ => by positivity) Summable.of_finite Summable.of_finite
    Summable.of_finite hkey
  simpa only [tsum_fintype] using h

omit [NeZero n] in
/-- **Progress from a bound on the flat register.** A Kraus family whose operators move
amplitude at most `ε ‖z‖` into `P`, beyond the amplitude already on `P`, from vectors
supported on databases with at most `N` entries, makes progress `ε` from weight `N`. -/
private theorem progress_of_nrm_bound {ι : Type} [Fintype ι] (P : Db m n → Bool) {ε : ℝ}
    (hε : 0 ≤ ε) (N : ℕ)
    (K : ι → Matrix (Fin (m * n * w * (n + 1) ^ m)) (Fin (m * n * w * (n + 1) ^ m)) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hstep : ∀ z : Fin (m * n * w * (n + 1) ^ m) → ℂ, SuppLe (m := m) (n := n) N z →
      ∑ i, nrm (predProj P (m * n * w) *ᵥ (K i *ᵥ z)) ^ 2 ≤
        (nrm (predProj P (m * n * w) *ᵥ z) + ε * nrm z) ^ 2) :
    Progress w P ε N
      (relabel (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
        (SubInstrument.ofKraus K hK)) := by
  intro M hM hsupp
  rw [branch_bind_pure_unit]
  exact sqrt_predMass_le_of_nrm_bound P P hε N K hK hstep M hM hsupp

/-! ## Kraus operators on the flat register -/

omit [NeZero n] in
/-- The operator `1_L ⊗ K` on the joint register is `1 ⊗ₖ K` on the flat register,
relabelled along `finProdEquiv`. -/
private theorem liftL_eq_submatrix {d : ℕ}
    (K : Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ) :
    liftL (Fin d) K = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K).submatrix
      (TensorProduct.finProdEquiv d ((n + 1) ^ m))
      (TensorProduct.finProdEquiv d ((n + 1) ^ m)) := by
  ext x y
  simp only [liftL_apply, submatrix_apply, TensorProduct.kronecker_apply,
    Equiv.symm_apply_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [NeZero n] in
/-- The operators `1 ⊗ₖ K i` are complete when the `K i` are. -/
theorem one_kronecker_complete {d : ℕ} {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K i)ᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K i)
      = 1 := by
  have h1 : ∀ i, ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K i)ᴴ *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K i) =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ ((K i)ᴴ * K i) := fun i => by
    rw [TensorProduct.conjTranspose_kronecker, Matrix.conjTranspose_one,
      TensorProduct.kronecker_mul_kronecker, Matrix.one_mul]
  simp only [h1]
  rw [TensorProduct.kronecker_finset_sum_right, hK, TensorProduct.kronecker_one_one]

omit [NeZero n] in
/-- A Kraus measurement on the database register, framed by the register of the environment,
is the Kraus measurement of the operators `1 ⊗ₖ K i` on the flat register. -/
theorem frameLeft_ofKraus_eq_relabel {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    frameLeft (SubInstrument.ofKraus K hK) (Fin (m * n * w)) =
      relabel (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
        (SubInstrument.ofKraus
          (fun i => (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ K i)
          (one_kronecker_complete K hK)) := by
  rw [frameLeft_ofKraus, relabel_ofKraus]
  refine ofKraus_congr (funext fun i => ?_) _ _
  rw [Equiv.symm_symm]
  exact liftL_eq_submatrix (K i)

omit [NeZero n] in
/-- A complete family of Kraus operators preserves the squared norm. -/
private theorem sum_nrm_sq_mulVec_of_complete {D : ℕ} {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (v : Fin D → ℂ) :
    ∑ i, nrm (K i *ᵥ v) ^ 2 = nrm v ^ 2 := by
  have hv : ∀ u : Fin D → ℂ, nrm u ^ 2 = (star u ⬝ᵥ u).re := by
    intro u
    rw [nrm_sq_eq_sum_norm_sq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']
    simp [← Complex.ofReal_pow]
  have key : ∀ i, nrm (K i *ᵥ v) ^ 2 = (star v ⬝ᵥ (((K i)ᴴ * K i) *ᵥ v)).re := fun i => by
    rw [hv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    simp only [Matrix.dotProduct_mulVec]
  have hsum : ∑ i, (star v ⬝ᵥ (((K i)ᴴ * K i) *ᵥ v)) =
      star v ⬝ᵥ ((∑ i, (K i)ᴴ * K i) *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => key i, ← Complex.re_sum, hsum, hK,
    Matrix.one_mulVec, hv]

omit [NeZero n] in
/-- The triangle inequality in `ℓ²` over the outcomes. -/
private theorem sum_nrm_sq_add_le {D : ℕ} {ι : Type} [Fintype ι] (a b : ι → Fin D → ℂ)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∑ i, nrm (a i) ^ 2 ≤ A ^ 2)
    (hB : ∑ i, nrm (b i) ^ 2 ≤ B ^ 2) :
    ∑ i, nrm (a i + b i) ^ 2 ≤ (A + B) ^ 2 := by
  have h := sqrt_tsum_le_of_le_sq (ι := ι) zero_le_one (fun i => nrm (a i) ^ 2)
    (fun i => nrm (b i) ^ 2) (fun i => nrm (a i + b i) ^ 2) (fun _ => by positivity)
    (fun _ => by positivity) Summable.of_finite Summable.of_finite Summable.of_finite
    (fun i => by
      rw [Real.sqrt_sq (nrm_nonneg _), Real.sqrt_sq (nrm_nonneg _), one_mul]
      exact pow_le_pow_left₀ (nrm_nonneg _) (nrm_add_le _ _) 2)
  rw [tsum_fintype, tsum_fintype, tsum_fintype, one_mul] at h
  have hsa : Real.sqrt (∑ i, nrm (a i) ^ 2) ≤ A := by
    rw [show A = Real.sqrt (A ^ 2) from (Real.sqrt_sq hA0).symm]
    exact Real.sqrt_le_sqrt hA
  have hsb : Real.sqrt (∑ i, nrm (b i) ^ 2) ≤ B := by
    rw [show B = Real.sqrt (B ^ 2) from (Real.sqrt_sq hB0).symm]
    exact Real.sqrt_le_sqrt hB
  have hy0 : (0 : ℝ) ≤ ∑ i, nrm (a i + b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  nlinarith [Real.sq_sqrt hy0, Real.sqrt_nonneg (∑ i, nrm (a i + b i) ^ 2)]

omit [NeZero n] in
/-- A product of two operators on the entry `x` is an operator on the entry `x`. -/
private theorem dbOp_update_mul_update (x : Fin m)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    dbOp m n (Function.update 1 x A) * dbOp m n (Function.update 1 x B) =
      dbOp m n (Function.update 1 x (A * B)) := by
  rw [dbOp_mul]
  congr 1
  funext x'
  by_cases h : x' = x
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- Decompression of one entry is unitary. -/
private theorem decompAt_conjTranspose_mul_self (x : Fin m) :
    (decompAt m n x)ᴴ * decompAt m n x = 1 := by
  have hH : (decompAt m n x)ᴴ = decompAt m n x := by
    rw [decompAt, dbOp_conjTranspose]
    congr 1
    funext y
    by_cases h : y = x
    · subst h
      rw [Function.update_self, decompEntry_conjTranspose]
    · rw [Function.update_of_ne h, Pi.one_apply, conjTranspose_one]
  rw [hH, decompAt_mul_self]

omit [NeZero n] in
/-- The arithmetic step of the query bound: two decompression steps at the truncated step
bound are within the stated bound. -/
private theorem two_sqrt_two_mul_max_le (r : ℝ) :
    2 * Real.sqrt (2 * max r 0) ≤ Real.sqrt (10 * r) := by
  rcases le_total 0 r with h0 | h0
  · rw [max_eq_left h0]
    have h8 : 2 * Real.sqrt (2 * r) = Real.sqrt (8 * r) := by
      rw [show (8 : ℝ) * r = 2 ^ 2 * (2 * r) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (2 * r),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h8]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [max_eq_right h0, mul_zero, Real.sqrt_zero, mul_zero]
    exact Real.sqrt_nonneg _

/-- **The step bound for a family of local operators.** After a family of complete operators
on the entry `x`, the projector onto `P` composed with `offPredDb` and `rDb` moves at most
`2 c ‖y‖²` of the squared norm, summed over the family, from a vector supported on databases
with at most `N` entries. -/
private theorem sum_nrm_sq_predProj_local_le (P : Db m n → Bool) (x : Fin m) (N : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c)
    (hc : ∀ D : Db m n, D.weight ≤ N + 1 → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    {ι : Type} [Fintype ι] (A : ι → Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ)
    (hloc : ∀ i, ∃ Z, A i = dbOp m n (Function.update 1 x Z))
    (hcomp : ∑ i, (A i)ᴴ * A i = 1)
    (y : Fin (m * n * w * (n + 1) ^ m) → ℂ) (hy : SuppLe (m := m) (n := n) N y) :
    ∑ i, nrm (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
        (predDbProj P * offPredDb m n P x * rDb m n x)) *ᵥ
      (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y)) ^ 2 ≤
      2 * c * nrm y ^ 2 := by
  have key : ∀ i, nrm (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
      (predDbProj P * offPredDb m n P x * rDb m n x)) *ᵥ
      (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y)) ^ 2 ≤
      2 * c * nrm (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y) ^ 2 := by
    intro i
    obtain ⟨Z, hZ⟩ := hloc i
    have hw : WeightBound (m := m) (n := n)
        ((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) 1 :=
      weightBound_kronecker _ _ 1 fun a b hab =>
        dbWeight_le_of_dbOp_update x Z a b (by rwa [hZ] at hab)
    have hs : SuppLe (m := m) (n := n) (N + 1)
        (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y) :=
      suppLe_mulVec_of_weightBound hw hy
    have hb := nrm_predProj_offPred_rDb_le (d := m * n * w) P x (N + 1) c hc0 hc _ hs
    calc nrm (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
          (predDbProj P * offPredDb m n P x * rDb m n x)) *ᵥ
          (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y)) ^ 2
        ≤ (Real.sqrt (2 * c) *
          nrm (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y)) ^ 2 :=
          pow_le_pow_left₀ (nrm_nonneg _) hb 2
      _ = 2 * c * nrm (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i) *ᵥ y) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * c)]
  refine (Finset.sum_le_sum fun i _ => key i).trans ?_
  rw [← Finset.mul_sum, sum_nrm_sq_mulVec_of_complete
    (fun i => (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A i)
    (one_kronecker_complete A hcomp) y]

omit [NeZero n] in
/-- Discarding the outcome of a subinstrument preserves its progress. -/
private theorem progress_bind_pure_unit (P : Db m n → Bool) {ε : ℝ} {N : ℕ}
    (s : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α) (h : Progress w P ε N s) :
    Progress w P ε N (s.bind fun _ => SubInstrument.pure ()) := by
  intro M hM hsupp
  have hb : ((s.bind fun _ => SubInstrument.pure ()).bind
      fun _ => SubInstrument.pure ()) = s.bind fun _ => SubInstrument.pure () := by
    rw [SubInstrument.bind_assoc]
    simp only [SubInstrument.pure_bind]
  rw [hb]
  exact h M hM hsupp

/-! ## The operations of the compressed challenger -/

/-- **Progress of a query.** One call of the per-query compressed oracle raises the
potential by at most `√(10 p (N + 1))` from weight `N`. -/
theorem progress_cmpQuery (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (N : ℕ) : Progress w P (Real.sqrt (10 * p (N + 1))) N (cmpQuery m n w) := by
  rw [cmpQuery, unitary_eq_ofKraus]
  refine progress_of_nrm_bound P (Real.sqrt_nonneg _) N _ _ ?_
  intro z hz
  have hsplit : predProj P (m * n * w) *ᵥ ((cmpLocalU m n w : Matrix _ _ ℂ) *ᵥ z) =
      predProj P (m * n * w) *ᵥ ((cmpLocalU m n w : Matrix _ _ ℂ) *ᵥ
        (predProj P (m * n * w) *ᵥ z)) +
      predProj P (m * n * w) *ᵥ ((cmpLocalU m n w : Matrix _ _ ℂ) *ᵥ
        ((1 - predProj P (m * n * w)) *ᵥ z)) := by
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.add_mulVec]
    simp
  have h1 : nrm (predProj P (m * n * w) *ᵥ ((cmpLocalU m n w : Matrix _ _ ℂ) *ᵥ
      (predProj P (m * n * w) *ᵥ z))) ≤ nrm (predProj P (m * n * w) *ᵥ z) := by
    refine (nrm_proj_mulVec_le (predProj_mul_self P) (predProj_conjTranspose P) _).trans ?_
    rw [nrm_mulVec_of_mem_unitaryGroup (cmpLocalU m n w).prop]
  have h2 : nrm (predProj P (m * n * w) *ᵥ ((cmpLocalU m n w : Matrix _ _ ℂ) *ᵥ
      ((1 - predProj P (m * n * w)) *ᵥ z))) ≤ Real.sqrt (10 * p (N + 1)) * nrm z :=
    nrm_predProj_cmpLocal_le P p hm hp N z hz
  have h3 : nrm (predProj P (m * n * w) *ᵥ ((cmpLocalU m n w : Matrix _ _ ℂ) *ᵥ z)) ≤
      nrm (predProj P (m * n * w) *ᵥ z) + Real.sqrt (10 * p (N + 1)) * nrm z := by
    rw [hsplit]
    exact (nrm_add_le _ _).trans (add_le_add h1 h2)
  simpa using pow_le_pow_left₀ (nrm_nonneg _) h3 2

/-- A matrix supported on its diagonal commutes with every diagonal matrix. -/
private theorem diagonal_mul_comm_of_diag {d : ℕ} (f : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i j, M i j ≠ 0 → i = j) : Matrix.diagonal f * M = M * Matrix.diagonal f := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, not_not.mp (mt (h i j) hij)]

/-- The Kraus operator of a read with outcome `c` is the read on the entry `x` conjugated by
the decompression of the entry `x`. -/
private theorem readK_eq_decompAt (x : Fin m) (c : Fin (n + 1)) :
    readK x c = decompAt m n x * readP x c * decompAt m n x := by
  rw [readK, decompDB_eq_dbOp, readP, decompAt, dbOp_mul, dbOp_mul, dbOp_mul, dbOp_mul]
  congr 1
  funext y
  by_cases h : y = x
  · subst h
    simp
  · simp [Function.update_of_ne h, decompEntry_mul_self]

/-- **The step bound of a read.** The Kraus operators `1 ⊗ₖ readK x c` move at most
`2 √(2 c) ‖z‖` of the amplitude into `P`, beyond the amplitude already on `P`. -/
private theorem sum_nrm_sq_predProj_read_le (P : Db m n → Bool) (hm : Mono P) (x : Fin m)
    (N : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ D : Db m n, D.weight ≤ N + 1 → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (z : Fin (m * n * w * (n + 1) ^ m) → ℂ) (hz : SuppLe (m := m) (n := n) N z) :
    ∑ k, nrm (predProj P (m * n * w) *ᵥ
        (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ readK x k) *ᵥ z)) ^ 2 ≤
      (nrm (predProj P (m * n * w) *ᵥ z) + 2 * Real.sqrt (2 * c) * nrm z) ^ 2 := by
  set Q := predProj P (m * n * w) with hQ
  set D := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ decompAt m n x with hD
  set R := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ rDb m n x with hR
  set E := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ offPredDb m n P x with hE
  set T := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
    (predDbProj P * offPredDb m n P x * rDb m n x) with hT
  set Pc : Fin (n + 1) → Matrix (Fin (m * n * w * (n + 1) ^ m))
    (Fin (m * n * w * (n + 1) ^ m)) ℂ := fun k =>
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ readP x k with hPc
  set K : Fin (n + 1) → Matrix (Fin (m * n * w * (n + 1) ^ m))
    (Fin (m * n * w * (n + 1) ^ m)) ℂ := fun k =>
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ readK x k with hK
  have hsub : ∀ A B : Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ,
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ (A - B) =
        (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A - 1 ⊗ₖ B := fun A B => by
    ext a b
    simp only [TensorProduct.kronecker_apply, Matrix.sub_apply, mul_sub]
  have hDR : D = 1 - R := by
    rw [hD, decompAt_eq_one_sub, hsub, TensorProduct.kronecker_one_one]
  have hKe : ∀ k, K k = D * Pc k * D := by
    intro k
    simp only [hK, hD, hPc, readK_eq_decompAt, TensorProduct.kronecker_mul_kronecker,
      Matrix.one_mul]
  have hER : Commute E R := by
    change E * R = R * E
    rw [hE, hR, TensorProduct.kronecker_mul_kronecker,
      TensorProduct.kronecker_mul_kronecker, offPredDb, rDb,
      diagonal_mul_dbOp_update_comm]
    intro i j hij
    have he : Function.update ((dbIndex m n).symm i) x (Fin.last n) =
        Function.update ((dbIndex m n).symm j) x (Fin.last n) := by
      funext y
      by_cases hy : y = x
      · rw [hy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy, hij y hy]
    simp only [he]
  have hED : Commute E D := by
    rw [hDR]
    exact (Commute.one_right E).sub_right hER
  have hEP : ∀ k, Commute E (Pc k) := by
    intro k
    change E * Pc k = Pc k * E
    simp only [hE, hPc, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul]
    rw [offPredDb, diagonal_mul_comm_of_diag _ _ (readP_ne_zero x k)]
  have hQP : ∀ k, Q * Pc k = Pc k * Q := by
    intro k
    simp only [hQ, hPc, predProj, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul]
    rw [predDbProj, diagonal_mul_comm_of_diag _ _ (readP_ne_zero x k)]
  have hTe : T = Q * E * R := by
    rw [hT, hQ, hE, hR, predProj, TensorProduct.kronecker_mul_kronecker,
      TensorProduct.kronecker_mul_kronecker,
      Matrix.one_mul, Matrix.one_mul]
  have hEX : E * (1 - Q) = 1 - Q := by
    have hoc : ∀ k, P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true →
        P ((dbIndex m n).symm k) = true := by
      intro k hk
      refine hm _ _ (fun y hy => ?_) hk
      have hyx : y ≠ x := by
        rintro rfl
        exact hy (Function.update_self _ _ _)
      rw [Function.update_of_ne hyx]
    have hdb : offPredDb m n P x * (1 - predDbProj P) = 1 - predDbProj P := by
      rw [offPredDb, predDbProj, ← Matrix.diagonal_one, Matrix.diagonal_sub,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      by_cases h : P ((dbIndex m n).symm k) = true
      · simp [h]
      · have hk : ¬ P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true :=
          fun hk => h (hoc k hk)
        simp [h, hk]
    have hXk : 1 - Q =
        (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ (1 - predDbProj P) := by
      rw [hsub, TensorProduct.kronecker_one_one, hQ, predProj]
    rw [hXk, hE, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul, hdb]
  have hQX : Q * (1 - Q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQ, predProj_mul_self, sub_self]
  have hQR : Q * R * (1 - Q) = T * (1 - Q) := by
    calc Q * R * (1 - Q) = Q * R * (E * (1 - Q)) := by rw [hEX]
      _ = Q * (R * E) * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = Q * (E * R) * (1 - Q) := by rw [hER.eq]
      _ = T * (1 - Q) := by
        rw [hTe]
        simp only [Matrix.mul_assoc]
  have hQD : Q * D * (1 - Q) = -(T * (1 - Q)) := by
    calc Q * D * (1 - Q) = Q * (1 - R) * (1 - Q) := by rw [← hDR]
      _ = Q * (1 - Q) - Q * R * (1 - Q) := by
        grind
      _ = -(T * (1 - Q)) := by rw [hQX, hQR, zero_sub]
  have hexp : ∀ k, D * Pc k * D = Pc k * D - R * Pc k * D := by
    intro k
    calc D * Pc k * D = (1 - R) * Pc k * D := by rw [← hDR]
      _ = Pc k * D - R * Pc k * D := by simp only [Matrix.sub_mul, Matrix.one_mul]
  have h0 : ∀ k, Q * (Pc k * D) * (1 - Q) = -(Pc k * T * (1 - Q)) := by
    intro k
    calc Q * (Pc k * D) * (1 - Q) = Pc k * (Q * D * (1 - Q)) := by
          rw [← Matrix.mul_assoc Q, hQP k]
          simp only [Matrix.mul_assoc]
      _ = -(Pc k * T * (1 - Q)) := by
          rw [hQD, Matrix.mul_neg, Matrix.mul_assoc]
  have h1 : ∀ k, Q * (R * Pc k * D) * (1 - Q) = T * (Pc k * D) * (1 - Q) := by
    intro k
    have hC : Commute E (R * Pc k * D) := (hER.mul_right (hEP k)).mul_right hED
    calc Q * (R * Pc k * D) * (1 - Q) = Q * (R * Pc k * D) * (E * (1 - Q)) := by rw [hEX]
      _ = Q * ((R * Pc k * D) * E) * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = Q * (E * (R * Pc k * D)) * (1 - Q) := by rw [hC.eq]
      _ = T * (Pc k * D) * (1 - Q) := by
        rw [hTe]
        simp only [Matrix.mul_assoc]
  have hid : ∀ k, Q * K k * (1 - Q) = -(Pc k * T * (1 - Q)) - T * (Pc k * D) * (1 - Q) := by
    intro k
    rw [hKe k, hexp k, Matrix.mul_sub Q (Pc k * D) (R * Pc k * D), Matrix.sub_mul, h0 k, h1 k]
  have hneg : ∀ v : Fin (m * n * w * (n + 1) ^ m) → ℂ, nrm (-v) = nrm v := fun v => by
    unfold nrm
    rw [WithLp.toLp_neg, norm_neg]
  have hXI : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, hQX, sub_zero]
  have hXH : (1 - Q)ᴴ = 1 - Q := by
    rw [conjTranspose_sub, conjTranspose_one, hQ, predProj_conjTranspose]
  have hz' : SuppLe (m := m) (n := n) N ((1 - Q) *ᵥ z) := by
    simpa using suppLe_mulVec_of_weightBound (weightBound_one_sub_predProj P) hz
  have hnz : nrm ((1 - Q) *ᵥ z) ≤ nrm z := nrm_proj_mulVec_le hXI hXH z
  have hA : ∑ k, nrm (Q *ᵥ (K k *ᵥ (Q *ᵥ z))) ^ 2 ≤ nrm (Q *ᵥ z) ^ 2 := by
    calc ∑ k, nrm (Q *ᵥ (K k *ᵥ (Q *ᵥ z))) ^ 2 ≤ ∑ k, nrm (K k *ᵥ (Q *ᵥ z)) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (nrm_nonneg _)
            (nrm_proj_mulVec_le (predProj_mul_self P) (predProj_conjTranspose P) _) 2
      _ = nrm (Q *ᵥ z) ^ 2 :=
          sum_nrm_sq_mulVec_of_complete K (one_kronecker_complete _ (readK_complete x)) _
  have hB1 : ∑ k, nrm (Pc k *ᵥ (T *ᵥ ((1 - Q) *ᵥ z))) ^ 2 ≤
      (Real.sqrt (2 * c) * nrm z) ^ 2 := by
    have hb := nrm_predProj_offPred_rDb_le (d := m * n * w) P x N c hc0
      (fun D hD hPD => hc D (hD.trans (Nat.le_succ N)) hPD) _ hz'
    calc ∑ k, nrm (Pc k *ᵥ (T *ᵥ ((1 - Q) *ᵥ z))) ^ 2 = nrm (T *ᵥ ((1 - Q) *ᵥ z)) ^ 2 :=
          sum_nrm_sq_mulVec_of_complete Pc (one_kronecker_complete _ (readP_complete x)) _
      _ ≤ (Real.sqrt (2 * c) * nrm ((1 - Q) *ᵥ z)) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) hb 2
      _ ≤ (Real.sqrt (2 * c) * nrm z) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _))
            (mul_le_mul_of_nonneg_left hnz (Real.sqrt_nonneg _)) 2
  have hB2 : ∑ k, nrm (T *ᵥ ((Pc k * D) *ᵥ ((1 - Q) *ᵥ z))) ^ 2 ≤
      (Real.sqrt (2 * c) * nrm z) ^ 2 := by
    have hcomp : ∑ k, (readP x k * decompAt m n x)ᴴ * (readP x k * decompAt m n x) = 1 := by
      simpa using conj_complete (decompAt m n x) (decompAt_conjTranspose_mul_self x) (readP x)
        (readP_complete x) 1 (by simp)
    have hloc := sum_nrm_sq_predProj_local_le (w := w) P x N c hc0 hc
      (fun k : Fin (n + 1) => readP x k * decompAt m n x)
      (fun k => ⟨Matrix.single k k 1 * decompEntry n, by
        rw [readP, decompAt, dbOp_update_mul_update]⟩) hcomp ((1 - Q) *ᵥ z) hz'
    have e : ∀ k, T *ᵥ ((Pc k * D) *ᵥ ((1 - Q) *ᵥ z)) =
        ((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
          (predDbProj P * offPredDb m n P x * rDb m n x)) *ᵥ
          (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
            (readP x k * decompAt m n x)) *ᵥ ((1 - Q) *ᵥ z)) := by
      intro k
      simp only [hT, hPc, hD, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul]
    calc ∑ k, nrm (T *ᵥ ((Pc k * D) *ᵥ ((1 - Q) *ᵥ z))) ^ 2
        ≤ 2 * c * nrm ((1 - Q) *ᵥ z) ^ 2 := by simpa only [e] using hloc
      _ ≤ 2 * c * nrm z ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _) hnz 2) (by positivity)
      _ = (Real.sqrt (2 * c) * nrm z) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsplit : ∀ k, Q *ᵥ (K k *ᵥ z) = (Q *ᵥ (K k *ᵥ (Q *ᵥ z)) +
      -(Pc k *ᵥ (T *ᵥ ((1 - Q) *ᵥ z)))) + -(T *ᵥ ((Pc k * D) *ᵥ ((1 - Q) *ᵥ z))) := by
    intro k
    have h : Q *ᵥ z + (1 - Q) *ᵥ z = z := by
      rw [← Matrix.add_mulVec]
      simp
    have hb : Q *ᵥ (K k *ᵥ ((1 - Q) *ᵥ z)) =
        -(Pc k *ᵥ (T *ᵥ ((1 - Q) *ᵥ z))) + -(T *ᵥ ((Pc k * D) *ᵥ ((1 - Q) *ᵥ z))) := by
      have e1 : Q *ᵥ (K k *ᵥ ((1 - Q) *ᵥ z)) = (Q * K k * (1 - Q)) *ᵥ z := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [e1, hid k, Matrix.sub_mulVec, neg_mulVec, sub_eq_add_neg]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    calc Q *ᵥ (K k *ᵥ z) = Q *ᵥ (K k *ᵥ (Q *ᵥ z + (1 - Q) *ᵥ z)) := by rw [h]
      _ = Q *ᵥ (K k *ᵥ (Q *ᵥ z)) + Q *ᵥ (K k *ᵥ ((1 - Q) *ᵥ z)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add]
      _ = _ := by rw [hb, add_assoc]
  have hmain : ∑ k, nrm (Q *ᵥ (K k *ᵥ z)) ^ 2 ≤
      ((nrm (Q *ᵥ z) + Real.sqrt (2 * c) * nrm z) + Real.sqrt (2 * c) * nrm z) ^ 2 := by
    simp only [hsplit]
    refine sum_nrm_sq_add_le _ _ (add_nonneg (nrm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _)) ?_ ?_
    · refine sum_nrm_sq_add_le _ _ (nrm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _)) hA ?_
      simpa only [hneg] using hB1
    · simpa only [hneg] using hB2
  change ∑ k, nrm (Q *ᵥ (K k *ᵥ z)) ^ 2 ≤ _
  calc ∑ k, nrm (Q *ᵥ (K k *ᵥ z)) ^ 2 ≤ _ := hmain
    _ = _ := by ring

/-- **Progress of a read**: decompress the entry, measure it, compress it. -/
theorem progress_readOp (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (N : ℕ) (x : Fin m) :
    Progress w P (Real.sqrt (10 * p (N + 1))) N (frameLeft (readOp x) (Fin (m * n * w))) := by
  rw [readOp, frameLeft_ofKraus_eq_relabel (readK x) (readK_complete x)]
  refine progress_of_nrm_bound P (Real.sqrt_nonneg _) N _ _ ?_
  intro z hz
  have h := sum_nrm_sq_predProj_read_le (w := w) P hm x N (max (p (N + 1)) 0)
    (le_max_right _ _) (fun D hD hPD => (hp (N + 1) x D hD hPD).trans (le_max_left _ _)) z hz
  refine h.trans (pow_le_pow_left₀
    (add_nonneg (nrm_nonneg _) (mul_nonneg (by positivity) (nrm_nonneg _))) ?_ 2)
  have := two_sqrt_two_mul_max_le (p (N + 1))
  nlinarith [nrm_nonneg z]

/-- The Kraus operator of a write on the old value `u` is the write on the entry `x`
conjugated by the decompression of the entry `x`. -/
private theorem writeK_eq_decompAt (x : Fin m) (v : Fin n) (u : Fin (n + 1)) :
    writeK x v u = decompAt m n x * writeP x v u * decompAt m n x := by
  rw [writeK, decompDB_eq_dbOp, writeP, decompAt, dbOp_mul, dbOp_mul, dbOp_mul, dbOp_mul]
  congr 1
  funext y
  by_cases h : y = x
  · subst h
    simp
  · simp [Function.update_of_ne h, decompEntry_mul_self]

omit [NeZero n] in
/-- A safe write leads from a database satisfying `P` to no database whose restriction off
`x` fails `P`. -/
private theorem predDbProj_mul_writeP_mul_offPredDb (P : Db m n → Bool) (x : Fin m) (v : Fin n)
    (hs : WriteSafe P x v) (u : Fin (n + 1)) :
    predDbProj P * writeP x v u * offPredDb m n P x = 0 := by
  ext i j
  simp only [predDbProj, offPredDb, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hW : writeP x v u i j = 0
  · simp [hW]
  · obtain ⟨_, hi⟩ := writeP_ne_zero x v u i j hW
    have hi' : (dbIndex m n).symm i = Function.update ((dbIndex m n).symm j) x v.castSucc := by
      simp [hi, dbSet]
    by_cases hb : P (Function.update ((dbIndex m n).symm j) x (Fin.last n)) = true
    · simp [hb]
    · have hf := hs _ (by simpa using hb)
      simp [hi', hf]

/-- **The step bound of a safe write.** The Kraus operators `1 ⊗ₖ writeK x v u` move at most
`√(2 c) ‖z‖` of the amplitude into `P`, beyond the amplitude already on `P`. -/
private theorem sum_nrm_sq_predProj_write_le (P : Db m n → Bool) (hm : Mono P) (x : Fin m)
    (v : Fin n) (hs : WriteSafe P x v) (N : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ D : Db m n, D.weight ≤ N + 1 → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (z : Fin (m * n * w * (n + 1) ^ m) → ℂ) (hz : SuppLe (m := m) (n := n) N z) :
    ∑ u, nrm (predProj P (m * n * w) *ᵥ
        (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ writeK x v u) *ᵥ z)) ^ 2 ≤
      (nrm (predProj P (m * n * w) *ᵥ z) + Real.sqrt (2 * c) * nrm z) ^ 2 := by
  set Q := predProj P (m * n * w) with hQ
  set D := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ decompAt m n x with hD
  set R := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ rDb m n x with hR
  set E := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ offPredDb m n P x with hE
  set T := (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
    (predDbProj P * offPredDb m n P x * rDb m n x) with hT
  set W : Fin (n + 1) → Matrix (Fin (m * n * w * (n + 1) ^ m))
    (Fin (m * n * w * (n + 1) ^ m)) ℂ := fun u =>
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ writeP x v u with hW
  set K : Fin (n + 1) → Matrix (Fin (m * n * w * (n + 1) ^ m))
    (Fin (m * n * w * (n + 1) ^ m)) ℂ := fun u =>
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ writeK x v u with hK
  have hsub : ∀ A B : Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ,
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ (A - B) =
        (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ A - 1 ⊗ₖ B := fun A B => by
    ext a b
    simp only [TensorProduct.kronecker_apply, Matrix.sub_apply, mul_sub]
  have hDR : D = 1 - R := by
    rw [hD, decompAt_eq_one_sub, hsub, TensorProduct.kronecker_one_one]
  have hKe : ∀ u, K u = D * W u * D := by
    intro u
    simp only [hK, hD, hW, writeK_eq_decompAt, TensorProduct.kronecker_mul_kronecker,
      Matrix.one_mul]
  have hER : Commute E R := by
    change E * R = R * E
    rw [hE, hR, TensorProduct.kronecker_mul_kronecker,
      TensorProduct.kronecker_mul_kronecker, offPredDb, rDb,
      diagonal_mul_dbOp_update_comm]
    intro i j hij
    have he : Function.update ((dbIndex m n).symm i) x (Fin.last n) =
        Function.update ((dbIndex m n).symm j) x (Fin.last n) := by
      funext y
      by_cases hy : y = x
      · rw [hy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy, hij y hy]
    simp only [he]
  have hED : Commute E D := by
    rw [hDR]
    exact (Commute.one_right E).sub_right hER
  have hEW : ∀ u, Commute E (W u) := by
    intro u
    change E * W u = W u * E
    simp only [hE, hW, TensorProduct.kronecker_mul_kronecker, Matrix.mul_one]
    rw [offPredDb, writeP, diagonal_mul_dbOp_update_comm]
    intro i j hij
    have he : Function.update ((dbIndex m n).symm i) x (Fin.last n) =
        Function.update ((dbIndex m n).symm j) x (Fin.last n) := by
      funext y
      by_cases hy : y = x
      · rw [hy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy, hij y hy]
    simp only [he]
  have hTe : T = Q * E * R := by
    rw [hT, hQ, hE, hR, predProj, TensorProduct.kronecker_mul_kronecker,
      TensorProduct.kronecker_mul_kronecker,
      Matrix.one_mul, Matrix.one_mul]
  have hEX : E * (1 - Q) = 1 - Q := by
    have hoc : ∀ k, P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true →
        P ((dbIndex m n).symm k) = true := by
      intro k hk
      refine hm _ _ (fun y hy => ?_) hk
      have hyx : y ≠ x := by
        rintro rfl
        exact hy (Function.update_self _ _ _)
      rw [Function.update_of_ne hyx]
    have hdb : offPredDb m n P x * (1 - predDbProj P) = 1 - predDbProj P := by
      rw [offPredDb, predDbProj, ← Matrix.diagonal_one, Matrix.diagonal_sub,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      by_cases h : P ((dbIndex m n).symm k) = true
      · simp [h]
      · have hk : ¬ P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true :=
          fun hk => h (hoc k hk)
        simp [h, hk]
    have hXk : 1 - Q =
        (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ (1 - predDbProj P) := by
      rw [hsub, TensorProduct.kronecker_one_one, hQ, predProj]
    rw [hXk, hE, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul, hdb]
  have hQX : Q * (1 - Q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQ, predProj_mul_self, sub_self]
  have hQWE : ∀ u, Q * W u * E = 0 := by
    intro u
    simp only [hQ, hW, hE, predProj, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul]
    rw [predDbProj_mul_writeP_mul_offPredDb P x v hs u]
    grind only [kronecker_zero_right]
  have hexp : ∀ u, D * W u * D = W u * D - R * W u * D := by
    intro u
    calc D * W u * D = (1 - R) * W u * D := by rw [← hDR]
      _ = W u * D - R * W u * D := by simp only [Matrix.sub_mul, Matrix.one_mul]
  have h0 : ∀ u, Q * (W u * D) * (1 - Q) = 0 := by
    intro u
    have hDE : D * E = E * D := (hED.eq).symm
    calc Q * (W u * D) * (1 - Q) = Q * (W u * D) * (E * (1 - Q)) := by rw [hEX]
      _ = Q * W u * (D * E) * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = Q * W u * (E * D) * (1 - Q) := by rw [hDE]
      _ = (Q * W u * E) * (D * (1 - Q)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQWE u, Matrix.zero_mul]
  have h1 : ∀ u, Q * (R * W u * D) * (1 - Q) = T * W u * D * (1 - Q) := by
    intro u
    have hC : Commute E (R * W u * D) := (hER.mul_right (hEW u)).mul_right hED
    calc Q * (R * W u * D) * (1 - Q) = Q * (R * W u * D) * (E * (1 - Q)) := by rw [hEX]
      _ = Q * ((R * W u * D) * E) * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = Q * (E * (R * W u * D)) * (1 - Q) := by rw [hC.eq]
      _ = T * W u * D * (1 - Q) := by
        rw [hTe]
        simp only [Matrix.mul_assoc]
  have hid : ∀ u, Q * K u * (1 - Q) = -(T * W u * D * (1 - Q)) := by
    intro u
    rw [hKe u, hexp u, Matrix.mul_sub Q (W u * D) (R * W u * D), Matrix.sub_mul, h0 u, h1 u,
      zero_sub]
  have hneg : ∀ v : Fin (m * n * w * (n + 1) ^ m) → ℂ, nrm (-v) = nrm v := fun v => by
    unfold nrm
    rw [WithLp.toLp_neg, norm_neg]
  have hXI : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, hQX, sub_zero]
  have hXH : (1 - Q)ᴴ = 1 - Q := by
    rw [conjTranspose_sub, conjTranspose_one, hQ, predProj_conjTranspose]
  have hz' : SuppLe (m := m) (n := n) N ((1 - Q) *ᵥ z) := by
    simpa using suppLe_mulVec_of_weightBound (weightBound_one_sub_predProj P) hz
  have hnz : nrm ((1 - Q) *ᵥ z) ≤ nrm z := nrm_proj_mulVec_le hXI hXH z
  have hA : ∑ u, nrm (Q *ᵥ (K u *ᵥ (Q *ᵥ z))) ^ 2 ≤ nrm (Q *ᵥ z) ^ 2 := by
    calc ∑ u, nrm (Q *ᵥ (K u *ᵥ (Q *ᵥ z))) ^ 2 ≤ ∑ u, nrm (K u *ᵥ (Q *ᵥ z)) ^ 2 :=
          Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (nrm_nonneg _)
            (nrm_proj_mulVec_le (predProj_mul_self P) (predProj_conjTranspose P) _) 2
      _ = nrm (Q *ᵥ z) ^ 2 :=
          sum_nrm_sq_mulVec_of_complete K (one_kronecker_complete _ (writeK_complete x v)) _
  have hB : ∑ u, nrm (T *ᵥ ((W u * D) *ᵥ ((1 - Q) *ᵥ z))) ^ 2 ≤
      (Real.sqrt (2 * c) * nrm z) ^ 2 := by
    have hcomp : ∑ u, (writeP x v u * decompAt m n x)ᴴ * (writeP x v u * decompAt m n x) = 1 := by
      simpa using conj_complete (decompAt m n x) (decompAt_conjTranspose_mul_self x) (writeP x v)
        (writeP_complete x v) 1 (by simp)
    have hloc := sum_nrm_sq_predProj_local_le (w := w) P x N c hc0 hc
      (fun u : Fin (n + 1) => writeP x v u * decompAt m n x)
      (fun u => ⟨Matrix.single v.castSucc u 1 * decompEntry n, by
        rw [writeP, decompAt, dbOp_update_mul_update]⟩) hcomp ((1 - Q) *ᵥ z) hz'
    have e : ∀ u, T *ᵥ ((W u * D) *ᵥ ((1 - Q) *ᵥ z)) =
        ((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
          (predDbProj P * offPredDb m n P x * rDb m n x)) *ᵥ
          (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ
            (writeP x v u * decompAt m n x)) *ᵥ ((1 - Q) *ᵥ z)) := by
      intro u
      simp only [hT, hW, hD, TensorProduct.kronecker_mul_kronecker, Matrix.one_mul]
    calc ∑ u, nrm (T *ᵥ ((W u * D) *ᵥ ((1 - Q) *ᵥ z))) ^ 2
        ≤ 2 * c * nrm ((1 - Q) *ᵥ z) ^ 2 := by simpa only [e] using hloc
      _ ≤ 2 * c * nrm z ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _) hnz 2) (by positivity)
      _ = (Real.sqrt (2 * c) * nrm z) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsplit : ∀ u, Q *ᵥ (K u *ᵥ z) = Q *ᵥ (K u *ᵥ (Q *ᵥ z)) +
      -(T *ᵥ ((W u * D) *ᵥ ((1 - Q) *ᵥ z))) := by
    intro u
    have h : Q *ᵥ z + (1 - Q) *ᵥ z = z := by
      rw [← Matrix.add_mulVec]
      simp
    have hb : Q *ᵥ (K u *ᵥ ((1 - Q) *ᵥ z)) = -(T *ᵥ ((W u * D) *ᵥ ((1 - Q) *ᵥ z))) := by
      have := congrArg (fun M => M *ᵥ z) (hid u)
      simpa only [neg_mulVec, mulVec_mulVec, Matrix.mul_assoc] using this
    calc Q *ᵥ (K u *ᵥ z) = Q *ᵥ (K u *ᵥ (Q *ᵥ z + (1 - Q) *ᵥ z)) := by rw [h]
      _ = Q *ᵥ (K u *ᵥ (Q *ᵥ z)) + Q *ᵥ (K u *ᵥ ((1 - Q) *ᵥ z)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add]
      _ = _ := by rw [hb]
  change ∑ u, nrm (Q *ᵥ (K u *ᵥ z)) ^ 2 ≤ _
  simp only [hsplit]
  refine sum_nrm_sq_add_le _ _ (nrm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _)) hA ?_
  simpa only [hneg] using hB

/-- **Progress of a safe write**: decompress the entry, set it, compress it. -/
theorem progress_writeOp (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (N : ℕ) (x : Fin m) (v : Fin n) (hs : WriteSafe P x v) :
    Progress w P (Real.sqrt (10 * p (N + 1))) N
      (frameLeft (writeOp x v) (Fin (m * n * w))) := by
  rw [writeOp, OpenSystem.frameLeft_bind, OpenSystem.frameLeft_pure]
  refine progress_bind_pure_unit P _ ?_
  rw [frameLeft_ofKraus_eq_relabel]
  refine progress_of_nrm_bound P (Real.sqrt_nonneg _) N _
    (one_kronecker_complete _ (writeK_complete x v)) ?_
  intro z hz
  have h := sum_nrm_sq_predProj_write_le (w := w) P hm x v hs N (max (p (N + 1)) 0)
    (le_max_right _ _) (fun D hD hPD => (hp (N + 1) x D hD hPD).trans (le_max_left _ _)) z hz
  refine h.trans (pow_le_pow_left₀
    (add_nonneg (nrm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _))) ?_ 2)
  have := two_sqrt_two_mul_max_le (p (N + 1))
  have h0 := Real.sqrt_nonneg (2 * max (p (N + 1)) 0)
  nlinarith [nrm_nonneg z]

/-! ## Programs, steps and runs -/

variable {c a : ℕ} {σ ζ : Type}

omit [NeZero n] in
/-- Progress is monotone in the error. -/
theorem Progress.mono_eps (P : Db m n → Bool) {ε ε' : ℝ} {N : ℕ}
    {s : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α}
    (h : Progress w P ε N s) (hle : ε ≤ ε') : Progress w P ε' N s := by
  intro M hM hsupp
  refine (h M hM hsupp).trans ?_
  gcongr

/-- **Progress of a signer program** with at most `b` operations and safe writes: one step
per operation, at the weights `N, …, N + b - 1`. -/
theorem progress_exec (P : Db m n → Bool) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hr : ∀ N x, Progress w P (ε N) N (frameLeft (readOp x) (Fin (m * n * w))))
    (hwr : ∀ N x v, WriteSafe P x v →
      Progress w P (ε N) N (frameLeft (writeOp x v) (Fin (m * n * w))))
    (pr : RWProg m n α) (hs : pr.WritesSafe P) (b : ℕ) (hb : pr.ops ≤ b) (N : ℕ) :
    Progress w P (∑ i ∈ Finset.range b, ε (N + i)) N
      (pr.exec (fun x => frameLeft (readOp x) (Fin (m * n * w)))
        (fun x v => frameLeft (writeOp x v) (Fin (m * n * w)))) := by
  induction pr generalizing b N with
  | ret r =>
    rw [RWProg.exec]
    exact Progress.mono_eps P (progress_pure (w := w) P N r) (Finset.sum_nonneg fun i _ => hε _)
  | read x k ih =>
    simp only [RWProg.WritesSafe] at hs
    simp only [RWProg.ops] at hb
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hkb : ∀ v : Fin n, (k v).ops ≤ b := fun v => by
      have := Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ v)
      omega
    have hsum : ε N + ∑ i ∈ Finset.range b, ε (N + 1 + i)
        = ∑ i ∈ Finset.range (b + 1), ε (N + i) := by
      rw [Finset.sum_range_succ' (fun i => ε (N + i)) b,
        Finset.sum_congr rfl (fun i _ => congrArg ε (by omega : N + 1 + i = N + (i + 1)))]
      simp [add_comm]
    rw [RWProg.exec]
    exact Progress.mono_eps P (Progress.bind P (Finset.sum_nonneg fun i _ => hε _) (hr N x)
      (readOp_mapsSupp x N) fun cv => ih (truncEntry n cv) (hs _) b (hkb _) (N + 1))
      (le_of_eq hsum)
  | write x v k ih =>
    simp only [RWProg.WritesSafe] at hs
    simp only [RWProg.ops] at hb
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hsum : ε N + ∑ i ∈ Finset.range b, ε (N + 1 + i)
        = ∑ i ∈ Finset.range (b + 1), ε (N + i) := by
      rw [Finset.sum_range_succ' (fun i => ε (N + i)) b,
        Finset.sum_congr rfl (fun i _ => congrArg ε (by omega : N + 1 + i = N + (i + 1)))]
      simp [add_comm]
    rw [RWProg.exec]
    exact Progress.mono_eps P (Progress.bind P (Finset.sum_nonneg fun i _ => hε _)
      (hwr N x v hs.1) (writeOp_mapsSupp x v N) fun _ => ih hs.2 b (by omega) (N + 1))
      (le_of_eq hsum)

/-- **Progress of a step of the compressed challenger.** -/
theorem progress_cmpSys_step (P : Db m n → Bool) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hq : ∀ N, Progress w P (ε N) N (cmpQuery m n w))
    (hr : ∀ N x, Progress w P (ε N) N (frameLeft (readOp x) (Fin (m * n * w))))
    (hwr : ∀ N x v, WriteSafe P x v →
      Progress w P (ε N) N (frameLeft (writeOp x v) (Fin (m * n * w))))
    (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (b : ℕ)
    (hb : ∀ s y, (sig s y).ops ≤ b) (hs : ∀ s y, (sig s y).WritesSafe P)
    (s : σ) (e : QROMEvent c) (N : ℕ) :
    Progress w P (∑ i ∈ Finset.range (max 1 b), ε (N + i)) N
      ((cmpSys (w := w) s₀ sig).step s e) := by
  have hmono : ε N ≤ ∑ i ∈ Finset.range (max 1 b), ε (N + i) := by
    have h0 : (0 : ℕ) ∈ Finset.range (max 1 b) := Finset.mem_range.mpr (by omega)
    simpa using Finset.single_le_sum (f := fun i => ε (N + i)) (fun i _ => hε _) h0
  cases e with
  | query =>
    refine Progress.mono_eps P (Progress.bind P le_rfl (hq N) (cmpQuery_mapsSupp N)
      fun _ => progress_pure P (N + 1) _) ?_
    simpa using hmono
  | round y =>
    exact Progress.mono_eps P (Progress.bind P le_rfl
      (progress_exec P ε hε hr hwr (sig s y) (hs s y) (max 1 b)
        ((hb s y).trans (le_max_right 1 b)) N)
      (exec_mapsSupp (w := w) (sig s y) N) fun _ => progress_pure P _ _)
      (le_of_eq (add_zero _))

/-- **Progress of a run**: `k` activations from weight `N`. -/
theorem progress_qloop (P : Db m n → Bool) (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hq : ∀ N, Progress w P (ε N) N (cmpQuery m n w))
    (hr : ∀ N x, Progress w P (ε N) N (frameLeft (readOp x) (Fin (m * n * w))))
    (hwr : ∀ N x v, WriteSafe P x v →
      Progress w P (ε N) N (frameLeft (writeOp x v) (Fin (m * n * w))))
    (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (b : ℕ)
    (hb : ∀ s y, (sig s y).ops ≤ b) (hs : ∀ s y, (sig s y).WritesSafe P)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k N : ℕ) (q : ζ × σ),
      Progress w P (∑ i ∈ Finset.range (k * max 1 b), ε (N + i)) N
        (qloop (cmpSys (w := w) s₀ sig) Z k q) := by
  intro k
  induction k with
  | zero =>
    intro N q
    rw [qloop]
    exact Progress.mono_eps P (progress_pure (w := w) P N q) (by simp)
  | succ k ih =>
    intro N q
    rw [qloop]
    have h1 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (k * max 1 b), ε (N + max 1 b + i) :=
      Finset.sum_nonneg fun i _ => hε _
    have h2 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (max 1 b), ε (N + i) :=
      Finset.sum_nonneg fun i _ => hε _
    have hB : (k + 1) * max 1 b = max 1 b + k * max 1 b := by ring
    refine Progress.mono_eps P (Progress.bind P (by simpa using add_nonneg h2 h1)
      (progress_frame P N (Z.next q.1)) (mapsSupp_frame_snd _ _) fun aa =>
      Progress.bind P (by simpa using h1)
        (progress_cmpSys_step P ε hε hq hr hwr s₀ sig b hb hs q.2 aa.2 N)
        (cmpSys_step_mapsSupp s₀ sig b hb q.2 aa.2 N) fun p =>
        Progress.bind P h1 (progress_frame P (N + max 1 b) (Z.obs aa.1 p.2))
          (mapsSupp_frame_snd _ _) fun z => ih (N + max 1 b) (z, p.1)) (le_of_eq ?_)
    simp only [zero_add]
    rw [hB, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg ε (by omega)

/-! ## The bound -/

/-- The probability that the database satisfies `P` after `T` activations of the environment
`Z` against the compressed challenger, from the configuration `q`, the state `ρ` of the
register of the environment and the empty database. -/
noncomputable def prDbStrat (P : Db m n → Bool) (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ) (q : ζ × σ)
    (ρ : DensityMatrix (m * n * w)) : ℝ :=
  predMass w P ((((appendBasis (dbEmptyIdx m n)).bind fun _ =>
    qloop (cmpSys (w := w) s₀ sig) Z T q).bind fun _ => SubInstrument.pure ()).branch () ρ.val)

/-- **The predicate bound along a run, for a per-step bound `ε`.** -/
theorem prDbStrat_le_of_step (P : Db m n → Bool) (h0 : P (fun _ => Fin.last n) = false)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hq : ∀ N, Progress w P (ε N) N (cmpQuery m n w))
    (hr : ∀ N x, Progress w P (ε N) N (frameLeft (readOp x) (Fin (m * n * w))))
    (hwr : ∀ N x v, WriteSafe P x v →
      Progress w P (ε N) N (frameLeft (writeOp x v) (Fin (m * n * w))))
    (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (b : ℕ)
    (hb : ∀ s y, (sig s y).ops ≤ b) (hs : ∀ s y, (sig s y).WritesSafe P)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ) (q : ζ × σ)
    (ρ : DensityMatrix (m * n * w)) :
    prDbStrat P s₀ sig Z T q ρ ≤ (∑ i ∈ Finset.range (T * max 1 b), ε i) ^ 2 := by
  classical
  set M₀ := (appendBasis (dbEmptyIdx m n)).branch () ρ.val with hM₀
  have hpos : M₀.PosSemidef :=
    (appendBasis (dbEmptyIdx m n)).posSemidef_branch_apply () ρ.psd
  have hsupp0 : SuppOn {x : Fin (m * n * w) × Fin ((n + 1) ^ m) |
      x.1 ∈ (Set.univ : Set (Fin (m * n * w))) ∧ x.2 = dbEmptyIdx m n} M₀ :=
    mapsSupp_appendBasis (dbEmptyIdx m n) Set.univ () ρ.val fun _ _ _ => ⟨trivial, trivial⟩
  have hsupp : SuppOn (Prod.snd ⁻¹' dbLe m n 0) M₀ := by
    refine hsupp0.mono ?_
    rintro x ⟨-, hx2⟩
    change dbWeight (m := m) (n := n) x.2 ≤ 0
    rw [hx2, dbWeight_dbEmptyIdx]
  have hdiag : predProjL w P = Matrix.diagonal
      fun x : Fin (m * n * w) × Fin ((n + 1) ^ m) =>
        if P ((dbIndex m n).symm x.2) then (1 : ℂ) else 0 := by
    simp [predProjL, liftL, predDbProj, Matrix.diagonal, Prod.ext_iff, ite_and]
  have hmass : predMass w P M₀ = 0 := by
    have hz : ∀ x : Fin (m * n * w) × Fin ((n + 1) ^ m),
        (Matrix.diagonal (fun x : Fin (m * n * w) × Fin ((n + 1) ^ m) =>
          if P ((dbIndex m n).symm x.2) then (1 : ℂ) else 0) * M₀) x x = 0 := by
      intro x
      rw [Matrix.diagonal_mul]
      by_cases hx : x.2 = dbEmptyIdx m n
      · simp [hx, dbEmptyIdx, h0]
      · have hM : M₀ x x = 0 := by
          by_contra hne
          exact hx (hsupp0 x x hne).1.2
        simp [hM]
    rw [predMass, hdiag, Matrix.trace]
    simp [hz]
  have htr : M₀.trace.re ≤ 1 := by
    have h := (appendBasis (dbEmptyIdx m n)).trace_re_branch_apply_le () ρ.psd
    rw [ρ.tr_one] at h
    simpa using h
  have hcollapse : (((appendBasis (dbEmptyIdx m n)).bind fun _ =>
      qloop (cmpSys (w := w) s₀ sig) Z T q).bind fun _ => SubInstrument.pure ()).branch () ρ.val
      = ((qloop (cmpSys (w := w) s₀ sig) Z T q).bind fun _ =>
        SubInstrument.pure ()).branch () M₀ := by
    rw [SubInstrument.bind_assoc, DSubInstrument.branch_bind_apply]
    exact tsum_eq_single () fun u hu => absurd (Subsingleton.elim u ()) hu
  have hkey := progress_qloop P ε hε hq hr hwr s₀ sig b hb hs Z T 0 q M₀ hpos hsupp
  simp only [hmass, Real.sqrt_zero, zero_add] at hkey
  have hE0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (T * max 1 b), ε i :=
    Finset.sum_nonneg fun i _ => hε _
  have hsq : Real.sqrt M₀.trace.re ≤ 1 := by
    simpa using Real.sqrt_le_sqrt htr
  have hfin : Real.sqrt (predMass w P (((qloop (cmpSys (w := w) s₀ sig) Z T q).bind
      fun _ => SubInstrument.pure ()).branch () M₀))
      ≤ ∑ i ∈ Finset.range (T * max 1 b), ε i :=
    hkey.trans (mul_le_of_le_one_right hE0 hsq)
  have hX0 : 0 ≤ predMass w P (((qloop (cmpSys (w := w) s₀ sig) Z T q).bind
      fun _ => SubInstrument.pure ()).branch () M₀) :=
    predMass_nonneg P (((qloop (cmpSys (w := w) s₀ sig) Z T q).bind
      fun _ => SubInstrument.pure ()).posSemidef_branch_apply () hpos)
  rw [prDbStrat, hcollapse]
  nlinarith [Real.sq_sqrt hX0, Real.sqrt_nonneg (predMass w P
    (((qloop (cmpSys (w := w) s₀ sig) Z T q).bind fun _ => SubInstrument.pure ()).branch () M₀))]

/-- **The predicate bound along a run against the compressed challenger.** For a monotone
property `P` with step bound `p`, a signer whose programs have at most `b` operations and
safe writes, and an environment with `T` activations, the final database satisfies `P` with
probability at most `(∑_{i < T * max 1 b} √(10 p (i + 1)))²`. -/
theorem prDbStrat_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (h0 : P (fun _ => Fin.last n) = false)
    (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (b : ℕ)
    (hb : ∀ s y, (sig s y).ops ≤ b) (hs : ∀ s y, (sig s y).WritesSafe P)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ) (q : ζ × σ)
    (ρ : DensityMatrix (m * n * w)) :
    prDbStrat P s₀ sig Z T q ρ ≤
      (∑ i ∈ Finset.range (T * max 1 b), Real.sqrt (10 * p (i + 1))) ^ 2 :=
  prDbStrat_le_of_step P h0 _ (fun _ => Real.sqrt_nonneg _)
    (fun N => progress_cmpQuery P p hm hp N) (fun N x => progress_readOp P p hm hp N x)
    (fun N x v hv => progress_writeOp P p hm hp N x v hv) s₀ sig b hb hs Z T q ρ

end CatCrypt.Quantum.QROM
