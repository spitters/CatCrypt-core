/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProgSearch
public import CatCryptCore.Quantum.QROM.ListUnpred
public import CatCryptCore.Quantum.QRealizesUpToBad

/-!
# The cut of a signing run at the deferred attempt of one call

A compressed challenger whose rounds run signer programs with one deferred attempt
(`SearchProg.attemptD`) is cut, in its joint run with an environment, at the obtain step of the
deferred attempt with index `i`. The hybrid challenger `hybObtSys i` obtains with `progAt` in
the deferred attempts below `i` and with `readAt` from `i` on. The run up to the obtain step is
a subinstrument whose classical outcome is the configuration at that step, and the run after it
is a test, so that two neighbouring hybrids are bounded by the two sides of the quantum-list
unpredictability game: the hybrid `i` is the side without the membership test, and the side
with the test is at most the hybrid `i + 1`, because a test for the empty entry followed by
programming is bounded by programming (`progAt_branch_pinch`).

## Main definitions

* `SearchProg.Plain`, `SearchProg.OneDef` — programs of reads and writes, and programs of reads
  and writes with at most one deferred attempt on each path
* `SearchProg.execTo`, `DefPause` — the run to the obtain step of the first deferred attempt
* `hybObtSys` — the hybrid challenger
* `cutLoop`, `Pause`, `cutAdv`, `cutHit` — the challenger, the configuration, the list
  adversary and the hit probability of the cut

## Main results

* `kraus_pinch`, `progAt_branch_pinch` — programming an entry is the sum of programming after
  the two outcomes of the test for the empty entry
* `accept_readAt_bind_compress_le` — test, then read, is bounded by programming
* `qUnpredPrT_false_le` — the abort step for a challenge type that need not be finite
* `viewAcc_hybObtSys_le_succ` — the abort step at the deferred attempt `i`
* `searchSign_le_prog_cut` — the reading challenger against the programming challenger

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*, EUROCRYPT 2022]
* [FAEST v3.0 specification, Definition 10.47, Lemma 10.52 and Theorem 10.53]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel
open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_bind frameLeft_pure)
open CatCrypt.Crypto.UCMonad.DiamondNorm
open UCMonad.QuantumUC

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The list game for a challenge type that need not be finite -/

section GameT

variable {R C : Type} [Fintype R] [DecidableEq R]

/-- The acceptance probability of the quantum-list unpredictability game for a challenge type
that need not be finite. -/
def qUnpredPrT (b : Bool) (B : SubInstrument R R C) (A : QListAdv R C) : ℝ≥0∞ :=
  ∑' e, (A.fin e).toFun (if b then projOff (A.found e) * B.branch e A.init * projOff (A.found e)
    else B.branch e A.init)

/-- The probability that the membership measurement finds the challenge, for a challenge type
that need not be finite. -/
def qHitPrT (B : SubInstrument R R C) (A : QListAdv R C) : ℝ≥0∞ :=
  ∑' e, ENNReal.ofReal ((1 - projOff (A.found e)) * B.branch e A.init).trace.re

/-- **The abort step** for a challenge type that need not be finite. -/
theorem qUnpredPrT_false_le (B : SubInstrument R R C) (A : QListAdv R C) :
    qUnpredPrT false B A ≤ qUnpredPrT true B A + 2 * qHitPrT B A ^ (1 / 2 : ℝ) := by
  set σ : C → Matrix R R ℂ := fun e => B.branch e A.init with hσdef
  set t : C → ℝ := fun e => (σ e).trace.re with htdef
  set x : C → ℝ := fun e => ((1 - projOff (A.found e)) * σ e).trace.re with hxdef
  have hσ : ∀ e, (σ e).PosSemidef := fun e => B.posSemidef_branch_apply e A.init_psd
  have hx0 : ∀ e, 0 ≤ x e := fun e => trace_re_one_sub_projOff_mul_nonneg _ (hσ e)
  have ht0 : ∀ e, 0 ≤ t e := fun e => (hσ e).trace_re_nonneg
  have hstep : ∀ e, (A.fin e).toFun (σ e) ≤
      (A.fin e).toFun (projOff (A.found e) * σ e * projOff (A.found e)) +
        ENNReal.ofReal (2 * √(t e * x e)) := fun e =>
    (absDiff_le_iff.mp (absDiff_test_compress_le (A.fin e) _ (projOff_conjTranspose _)
      (projOff_mul_self _) (hσ e))).1
  have hT : ∑' e, ENNReal.ofReal (t e) ≤ 1 :=
    (tsum_ofReal_trace_le B A.init_psd).trans (ENNReal.ofReal_le_one.mpr A.init_tr)
  have hfin : ∀ s : Finset C, ∑ e ∈ s, ENNReal.ofReal (2 * √(t e * x e)) ≤
      2 * qHitPrT B A ^ (1 / 2 : ℝ) := by
    intro s
    have hts : ∑ e ∈ s, t e ≤ 1 := by
      have h1 : ENNReal.ofReal (∑ e ∈ s, t e) ≤ 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg fun e _ => ht0 e]
        exact (sum_le_tsum s).trans hT
      exact ENNReal.ofReal_le_one.mp h1
    have hcs : ∑ e ∈ s, √(t e * x e) ≤ √(∑ e ∈ s, x e) := by
      calc ∑ e ∈ s, √(t e * x e) = ∑ e ∈ s, √(t e) * √(x e) :=
            Finset.sum_congr rfl fun e _ => Real.sqrt_mul (ht0 e) _
        _ ≤ √(∑ e ∈ s, √(t e) ^ 2) * √(∑ e ∈ s, √(x e) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = √(∑ e ∈ s, t e) * √(∑ e ∈ s, x e) := by
            simp only [Real.sq_sqrt (ht0 _), Real.sq_sqrt (hx0 _)]
        _ ≤ 1 * √(∑ e ∈ s, x e) := by
            gcongr
            exact Real.sqrt_le_one.mpr hts
        _ = √(∑ e ∈ s, x e) := one_mul _
    have hxs : ENNReal.ofReal (∑ e ∈ s, x e) ≤ qHitPrT B A := by
      rw [ENNReal.ofReal_sum_of_nonneg fun e _ => hx0 e]
      exact sum_le_tsum s
    calc ∑ e ∈ s, ENNReal.ofReal (2 * √(t e * x e))
        = ENNReal.ofReal (2 * ∑ e ∈ s, √(t e * x e)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun e _ => by positivity]
      _ ≤ ENNReal.ofReal (2 * √(∑ e ∈ s, x e)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * ENNReal.ofReal (∑ e ∈ s, x e) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun e _ => hx0 e) (by norm_num),
            ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ 2 * qHitPrT B A ^ (1 / 2 : ℝ) := by gcongr
  calc qUnpredPrT false B A = ∑' e, (A.fin e).toFun (σ e) := by simp [qUnpredPrT, σ]
    _ ≤ ∑' e, ((A.fin e).toFun (projOff (A.found e) * σ e * projOff (A.found e)) +
        ENNReal.ofReal (2 * √(t e * x e))) := tsum_le_tsum hstep
    _ = qUnpredPrT true B A + ∑' e, ENNReal.ofReal (2 * √(t e * x e)) := by
        rw [tsum_add]
        simp [qUnpredPrT, σ]
    _ ≤ qUnpredPrT true B A + 2 * qHitPrT B A ^ (1 / 2 : ℝ) := by
        gcongr
        rw [tsum_eq_iSup_sum]
        exact iSup_le hfin

end GameT

/-! ## A test for the empty entry followed by programming -/

section Pinch

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]

/-- The off-diagonal block of an input does not pass a family of Kraus operators that all
restrict, on the range of the projector `P`, to multiples `e u • F` of one operator whose
adjoint side is the sum of the family with the conjugate coefficients. -/
theorem kraus_cross_eq_zero (K : ι → Matrix X X ℂ) (e : ι → ℂ) (P F M : Matrix X X ℂ)
    (hP : Pᴴ = P) (hK : ∀ u, K u * P = e u • F) (hF : ∑ u, star (e u) • K u = F)
    (hFP : F * P = F) : ∑ u, K u * (P * M * (1 - P)) * (K u)ᴴ = 0 := by
  have h1 : ∀ u, K u * (P * M * (1 - P)) * (K u)ᴴ = e u • (F * M * (1 - P) * (K u)ᴴ) := by
    intro u
    simp only [← Matrix.smul_mul, ← hK u, Matrix.mul_assoc]
  have h2 : ∑ u, e u • (F * M * (1 - P) * (K u)ᴴ) =
      F * M * (1 - P) * (∑ u, star (e u) • K u)ᴴ := by
    simp only [conjTranspose_sum, conjTranspose_smul, star_star, Matrix.mul_sum, Matrix.mul_smul]
  have h3 : (1 - P) * Fᴴ = 0 := by
    have h : F * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hFP, sub_self]
    simpa [conjTranspose_mul, conjTranspose_sub, hP] using congrArg conjTranspose h
  rw [Finset.sum_congr rfl fun u _ => h1 u, h2, hF, Matrix.mul_assoc, h3, Matrix.mul_zero]

/-- The adjoint form of `kraus_cross_eq_zero`. -/
theorem kraus_cross_eq_zero' (K : ι → Matrix X X ℂ) (e : ι → ℂ) (P F M : Matrix X X ℂ)
    (hP : Pᴴ = P) (hK : ∀ u, K u * P = e u • F) (hF : ∑ u, star (e u) • K u = F)
    (hFP : F * P = F) : ∑ u, K u * ((1 - P) * M * P) * (K u)ᴴ = 0 := by
  have h := congrArg conjTranspose (kraus_cross_eq_zero K e P F Mᴴ hP hK hF hFP)
  simpa [conjTranspose_sum, conjTranspose_mul, conjTranspose_sub, hP, Matrix.mul_assoc] using h

/-- **Pinching under a family of Kraus operators.** Under the hypotheses of
`kraus_cross_eq_zero` the channel of the family is the sum of its values on the two diagonal
blocks of the input with respect to `P`. -/
theorem kraus_pinch (K : ι → Matrix X X ℂ) (e : ι → ℂ) (P F M : Matrix X X ℂ)
    (hP : Pᴴ = P) (hK : ∀ u, K u * P = e u • F) (hF : ∑ u, star (e u) • K u = F)
    (hFP : F * P = F) :
    ∑ u, K u * M * (K u)ᴴ = ∑ u, K u * (P * M * P) * (K u)ᴴ +
      ∑ u, K u * ((1 - P) * M * (1 - P)) * (K u)ᴴ := by
  have hM : M = P * M * P + P * M * (1 - P) + (1 - P) * M * P + (1 - P) * M * (1 - P) := by
    noncomm_ring
  have hc := kraus_cross_eq_zero K e P F M hP hK hF hFP
  have hc' := kraus_cross_eq_zero' K e P F M hP hK hF hFP
  calc ∑ u, K u * M * (K u)ᴴ
      = ∑ u, K u * (P * M * P + P * M * (1 - P) + (1 - P) * M * P + (1 - P) * M * (1 - P)) *
          (K u)ᴴ := by rw [← hM]
    _ = _ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, hc, hc', add_zero]

variable {m n : ℕ} [NeZero n]

omit [NeZero n] in
/-- An operator on the entry `x` is additive in the operator on that entry. -/
theorem dbOp_update_sum {ι : Type} (s : Finset ι) (x : Fin m)
    (Z : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    dbOp m n (Function.update 1 x (∑ u ∈ s, Z u)) =
      ∑ u ∈ s, dbOp m n (Function.update 1 x (Z u)) := by
  ext i j
  have key : ∀ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      dbOp m n (Function.update 1 x W) i j =
        W ((dbIndex m n).symm i x) ((dbIndex m n).symm j x) *
          ∏ y ∈ Finset.univ.erase x, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
            ((dbIndex m n).symm i y) ((dbIndex m n).symm j y) := by
    intro W
    rw [dbOp_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun y hy => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy), Pi.one_apply]
  simp only [key, Matrix.sum_apply, Finset.sum_mul]

omit [NeZero n] in
/-- The row `a` with the conjugate amplitudes of the uniform superposition is the row `a`
at the empty entry followed by decompression. -/
theorem sum_star_entryUniform_smul_single (a : Fin (n + 1)) :
    ∑ u, star (entryUniform n u) • Matrix.single a u (1 : ℂ) =
      Matrix.single a (Fin.last n) 1 * decompEntry n := by
  have h : ∀ j, decompEntry n (Fin.last n) j = star (entryUniform n j) := fun j => by
    rw [← decompEntry_apply_last, ← conjTranspose_apply, decompEntry_conjTranspose]
  ext i j
  by_cases hi : a = i <;> simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, hi, h]

/-- The sum of the write Kraus operators with the conjugate amplitudes of the uniform
superposition is the operator that maps the empty entry to the written value. -/
theorem sum_star_entryUniform_smul_writeK (x : Fin m) (v : Fin n) :
    ∑ u, star (entryUniform n u) • writeK x v u = freshOp x v.castSucc := by
  have hE : ∑ u, star (entryUniform n u) •
      (decompEntry n * Matrix.single v.castSucc u 1 * decompEntry n) =
      decompEntry n * Matrix.single v.castSucc (Fin.last n) 1 := by
    calc _ = decompEntry n * (∑ u, star (entryUniform n u) •
          Matrix.single v.castSucc u (1 : ℂ)) * decompEntry n := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
          rw [sum_star_entryUniform_smul_single]
          simp only [Matrix.mul_assoc, decompEntry_mul_self, Matrix.mul_one]
  simp only [writeK, writeP, decompDB_mul_dbOp_update_mul, ← dbOp_update_smul,
    ← dbOp_update_sum, hE, freshOp]

/-- The operator that maps the empty entry `x` to a value vanishes off the empty entry. -/
theorem freshOp_mul_readP_last (x : Fin m) (v : Fin n) :
    freshOp x v.castSucc * readP x (Fin.last n) = freshOp (n := n) x v.castSucc := by
  calc freshOp x v.castSucc * readP x (Fin.last n)
      = (∑ u, star (entryUniform n u) • writeK x v u) * readP x (Fin.last n) := by
        rw [sum_star_entryUniform_smul_writeK]
    _ = ∑ u, (star (entryUniform n u) * entryUniform n u) • freshOp (n := n) x v.castSucc := by
        simp only [Finset.sum_mul, Matrix.smul_mul, writeK_mul_readP_last, smul_smul]
    _ = freshOp x v.castSucc := by
        rw [← Finset.sum_smul]
        simp only [mul_comm (star (entryUniform n _)), entryUniform_sum_mul_star, one_smul]

variable {Ω : Type}

/-- **Programming is the sum of programming after the two outcomes of the test for the empty
entry.** -/
theorem progAt_branch_pinch (d : ℕ) (x : Fin m) (ω : Ω) (b : Ω × Fin n)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (progAt d x ω).branch b M =
      (progAt d x ω).branch b (projOff (entrySet d x) * M * projOff (entrySet d x)) +
        (progAt d x ω).branch b
          ((1 - projOff (entrySet d x)) * M * (1 - projOff (entrySet d x))) := by
  classical
  have hP : (projOff (entrySet (n := n) d x))ᴴ = projOff (entrySet d x) := projOff_conjTranspose _
  have hpinch : ∀ (v : Fin n)
      (N : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ),
      ∑ u, liftL (Fin d) (writeK x v u) * N * (liftL (Fin d) (writeK x v u))ᴴ =
        ∑ u, liftL (Fin d) (writeK x v u) * (projOff (entrySet d x) * N * projOff (entrySet d x)) *
            (liftL (Fin d) (writeK x v u))ᴴ +
          ∑ u, liftL (Fin d) (writeK x v u) *
            ((1 - projOff (entrySet d x)) * N * (1 - projOff (entrySet d x))) *
            (liftL (Fin d) (writeK x v u))ᴴ := fun v N =>
    kraus_pinch _ (entryUniform n) _ (liftL (Fin d) (freshOp x v.castSucc)) N hP
      (fun u => by rw [projOff_entrySet, liftL_mul, writeK_mul_readP_last, liftL_smul])
      (by simp only [← liftL_smul, liftL_sum, sum_star_entryUniform_smul_writeK])
      (by rw [projOff_entrySet, liftL_mul, freshOp_mul_readP_last])
  rw [progAt, sampleLaw_bind_branch, sampleLaw_bind_branch, sampleLaw_bind_branch]
  simp only [writeOp, frameLeft_bind, frameLeft_pure, frameLeft_ofKraus,
    SubInstrument.bind_assoc, SubInstrument.pure_bind, ofKraus_bind_pure_branch]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← smul_add]
  congr 1
  by_cases hb : (ω, v) = b
  · simp only [hb, ite_true]
    exact hpinch v M
  · simp [hb]

/-- A test after programming the compressed input is at most the test after programming the
input. -/
theorem progAt_branch_compress_le (d : ℕ) (x : Fin m) (ω : Ω) (b : Ω × Fin n)
    (φ : QTest (Fin d × Fin ((n + 1) ^ m)))
    {M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ} (hM : M.PosSemidef) :
    φ.toFun ((progAt d x ω).branch b (projOff (entrySet d x) * M * projOff (entrySet d x))) ≤
      φ.toFun ((progAt d x ω).branch b M) := by
  have hP : (projOff (entrySet (n := n) d x) * M * projOff (entrySet d x)).PosSemidef := by
    have h := hM.mul_mul_conjTranspose_same (projOff (entrySet (n := n) d x))
    rwa [projOff_conjTranspose] at h
  have hQ : ((1 - projOff (entrySet (n := n) d x)) * M *
      (1 - projOff (entrySet d x))).PosSemidef := by
    have h := hM.mul_mul_conjTranspose_same (1 - projOff (entrySet (n := n) d x))
    rwa [conjTranspose_sub, conjTranspose_one, projOff_conjTranspose] at h
  rw [progAt_branch_pinch d x ω b M, φ.map_add ((progAt d x ω).posSemidef_branch_apply b hP)
    ((progAt d x ω).posSemidef_branch_apply b hQ)]
  exact le_self_add

/-- **Test, then program, is bounded by program**, for the acceptance of a continuation. -/
theorem accept_progAt_bind_compress_le {β : Type} (d : ℕ) (x : Fin m) (ω : Ω)
    (k : Ω × Fin n → SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) β)
    (ψ : β → QTest (Fin d × Fin ((n + 1) ^ m)))
    {M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ} (hM : M.PosSemidef) :
    accept ((progAt d x ω).bind k) ψ (projOff (entrySet d x) * M * projOff (entrySet d x)) ≤
      accept ((progAt d x ω).bind k) ψ M := by
  have hP : (projOff (entrySet (n := n) d x) * M * projOff (entrySet d x)).PosSemidef := by
    have h := hM.mul_mul_conjTranspose_same (projOff (entrySet (n := n) d x))
    rwa [projOff_conjTranspose] at h
  rw [accept_bind _ _ _ hP, accept_bind _ _ _ hM]
  exact tsum_le_tsum fun b => progAt_branch_compress_le d x ω b _ hM

/-- **Test, then read, is bounded by program**, for the acceptance of a continuation. -/
theorem accept_readAt_bind_compress_le {β : Type} (d : ℕ) (x : Fin m) (ω : Ω)
    (k : Ω × Fin n → SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) β)
    (ψ : β → QTest (Fin d × Fin ((n + 1) ^ m)))
    {M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ} (hM : M.PosSemidef) :
    accept ((readAt d x ω).bind k) ψ (projOff (entrySet d x) * M * projOff (entrySet d x)) ≤
      accept ((progAt d x ω).bind k) ψ M := by
  have h : accept ((readAt d x ω).bind k) ψ
      (projOff (entrySet d x) * M * projOff (entrySet d x)) =
      accept ((progAt d x ω).bind k) ψ
        (projOff (entrySet d x) * M * projOff (entrySet d x)) := by
    simp only [accept, SubInstrument.bind, DSubInstrument.branch_bind_apply, readAt_agree]
  rw [h]
  exact accept_progAt_bind_compress_le d x ω k ψ hM

end Pinch

/-! ## Programs with one deferred attempt -/

/-- The configuration at the obtain step of a deferred attempt: the point, the sample and the
continuation at the obtained value. -/
structure DefPause (m n : ℕ) (Ω α : Type) [Fintype Ω] where
  /-- The point of the obtain step. -/
  pt : Fin m
  /-- The sample of the attempt. -/
  ω : Ω
  /-- The continuation at the obtained value. -/
  k : Fin n → SearchProg m n Ω α

namespace SearchProg

variable {m n : ℕ} {Ω : Type} [Fintype Ω] {α : Type}

/-- A program of reads and writes. -/
def Plain : SearchProg m n Ω α → Prop
  | ret _ => True
  | read _ k => ∀ v, (k v).Plain
  | write _ _ k => k.Plain
  | attempt _ _ _ _ => False
  | search _ _ _ _ _ _ => False
  | attemptD _ _ _ _ _ => False
  | attemptL _ _ _ _ _ _ => False

/-- A program of reads and writes with at most one deferred attempt on each path, followed by
reads and writes. -/
def OneDef : SearchProg m n Ω α → Prop
  | ret _ => True
  | read _ k => ∀ v, (k v).OneDef
  | write _ _ k => k.OneDef
  | attempt _ _ _ _ => False
  | search _ _ _ _ _ _ => False
  | attemptD _ _ _ _ k => ∀ ω b v, (k ω b v).Plain
  | attemptL _ _ _ _ _ _ => False

/-- A program of reads and writes has at most one deferred attempt. -/
theorem Plain.oneDef {p : SearchProg m n Ω α} (hp : p.Plain) : p.OneDef := by
  induction p with
  | ret a => trivial
  | read x k ih => exact fun v => ih v (hp v)
  | write x v k ih => exact ih hp
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | attemptD μ hμ pre pt k ih => exact hp.elim
  | attemptL μ hμ pre L pts k ih => exact hp.elim

variable [NeZero n]

/-- The run of a program of reads and writes does not depend on the interpreters of the
attempts, the searches and the obtain steps. -/
theorem exec_congr_plain {d : ℕ}
    (att att' : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch srch' : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt obt' : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (p : SearchProg m n Ω α) (hp : p.Plain) :
    p.exec att srch obt = p.exec att' srch' obt' := by
  induction p with
  | ret a => rfl
  | read x k ih => simp only [exec, fun v => ih v (hp v)]
  | write x v k ih => simp only [exec, ih hp]
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | attemptD μ hμ pre pt k ih => exact hp.elim
  | attemptL μ hμ pre L pts k ih => exact hp.elim

/-- The run of a program with one deferred attempt does not depend on the interpreters of the
attempts and the searches. -/
theorem exec_congr_oneDef {d : ℕ}
    (att att' : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch srch' : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (p : SearchProg m n Ω α) (hp : p.OneDef) :
    p.exec att srch obt = p.exec att' srch' obt := by
  induction p with
  | ret a => rfl
  | read x k ih => simp only [exec, fun v => ih v (hp v)]
  | write x v k ih => simp only [exec, ih hp]
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | attemptD μ hμ pre pt k ih =>
    simp only [exec, fun ω b v => exec_congr_plain att att' srch srch' obt obt (k ω b v) (hp ω b v)]
  | attemptL μ hμ pre L pts k ih => exact hp.elim

omit [NeZero n] in
/-- A program with one deferred attempt and no deferred attempt counted is a program of reads
and writes. -/
theorem OneDef.plain_of_defCount {p : SearchProg m n Ω α} (hp : p.OneDef)
    (h : p.defCount = 0) : p.Plain := by
  induction p with
  | ret a => trivial
  | read x k ih =>
    intro v
    have hv := Finset.le_sup (f := fun v => (k v).defCount) (Finset.mem_univ v)
    simp only [defCount] at h
    exact ih v (hp v) (by omega)
  | write x v k ih => exact ih hp h
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | attemptD μ hμ pre pt k ih => simp [defCount] at h
  | attemptL μ hμ pre L pts k ih => exact hp.elim

/-- The run of a program to the obtain step of its first deferred attempt: the outcome is the
result of a run without a deferred attempt, or the configuration at the obtain step. The other
attempts and the searches run with the reading interpreters. -/
def execTo (d : ℕ) : SearchProg m n Ω α →
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (α ⊕ DefPause m n Ω α)
  | ret a => SubInstrument.pure (.inl a)
  | read x k => (frameLeft (readOp x) (Fin d)).bind fun c => (k (truncEntry n c)).execTo d
  | write x v k => (frameLeft (writeOp x v) (Fin d)).bind fun _ => k.execTo d
  | attempt μ hμ pt k => (signAtt d μ hμ pt).bind fun r => (k r.1 r.2).execTo d
  | search μ hμ pts acc L k =>
      (grindSign d μ hμ pts acc).bind fun r => (k r.1 (r.2.map (clampIdx L))).execTo d
  | attemptD μ hμ pre pt k =>
      (sampleLaw μ hμ).bind fun ω =>
        ((pre ω).exec (fun x => frameLeft (readOp x) (Fin d))
          (fun x v => frameLeft (writeOp x v) (Fin d))).bind fun b =>
            SubInstrument.pure (.inr ⟨pt ω b, ω, k ω b⟩)
  | attemptL μ hμ pre _ pts k =>
      (defAttL (readAt d) μ hμ pre pts).bind fun t => (k t.1 t.2.1 t.2.2).execTo d

/-- The run from the outcome of `execTo`: the obtain step with `obt`, then the continuation. -/
def resume {d : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n)) :
    α ⊕ DefPause m n Ω α → SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) α
  | .inl a => SubInstrument.pure a
  | .inr N => (obt N.pt N.ω).bind fun v =>
      (N.k v.2).exec (signAtt d) (grindSign d) (readAt d)

/-- **A run is the run to the obtain step, the obtain step and the continuation.** -/
theorem exec_eq_execTo {d : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (p : SearchProg m n Ω α) (hp : p.OneDef) :
    p.exec (signAtt d) (grindSign d) obt = (p.execTo d).bind (resume obt) := by
  induction p with
  | ret a => simp only [exec, execTo, SubInstrument.pure_bind, resume]
  | read x k ih => simp only [exec, execTo, SubInstrument.bind_assoc, fun v => ih v (hp v)]
  | write x v k ih => simp only [exec, execTo, SubInstrument.bind_assoc, ih hp]
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | attemptD μ hμ pre pt k ih =>
    simp only [exec, execTo, defAtt, SubInstrument.bind_assoc, SubInstrument.pure_bind, resume,
      fun ω b v => exec_congr_plain (signAtt d) (signAtt d) (grindSign d) (grindSign d) obt
        (readAt d) (k ω b v) (hp ω b v)]
  | attemptL μ hμ pre L pts k ih => exact hp.elim

/-- The run to the obtain step of a program of reads and writes is its run. -/
theorem execTo_of_plain {d : ℕ}
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (p : SearchProg m n Ω α) (hp : p.Plain) :
    p.execTo d = (p.exec att srch obt).bind fun a => SubInstrument.pure (.inl a) := by
  induction p with
  | ret a => simp only [execTo, exec, SubInstrument.pure_bind]
  | read x k ih => simp only [execTo, exec, SubInstrument.bind_assoc, fun v => ih v (hp v)]
  | write x v k ih => simp only [execTo, exec, SubInstrument.bind_assoc, ih hp]
  | _ => exact hp.elim

/-- A nonzero branch of the run to the obtain step at a result is at a value the program
yields. -/
theorem yields_of_execTo_branch_ne_zero {d : ℕ} (p : SearchProg m n Ω α) (a : α)
    (h : (p.execTo d).branch (.inl a) ≠ 0) : p.Yields a := by
  induction p with
  | ret b =>
    have he := eq_of_pure_branch_ne_zero h
    simp only [Sum.inl.injEq] at he
    exact he
  | read x k ih =>
    rw [execTo] at h
    obtain ⟨c, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨_, ih _ hc⟩
  | write x v k ih =>
    rw [execTo] at h
    obtain ⟨_, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ih hc
  | attempt μ hμ pt k ih =>
    rw [execTo] at h
    obtain ⟨r, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨r.1, r.2, ih _ _ hc⟩
  | search μ hμ pts acc L k ih =>
    rw [execTo] at h
    obtain ⟨r, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨r.1, _, ih _ _ hc⟩
  | attemptD μ hμ pre pt k ih =>
    rw [execTo] at h
    obtain ⟨ω, -, h1⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    obtain ⟨b, -, h2⟩ := exists_of_bind_branch_ne_zero _ _ _ h1
    exact absurd (eq_of_pure_branch_ne_zero h2) (by simp)
  | attemptL μ hμ pre L pts k ih =>
    rw [execTo] at h
    obtain ⟨t, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨t.1, t.2.1, t.2.2, ih _ _ _ hc⟩

/-- The run to the obtain step of a program with one deferred attempt adds at most its number
of operations to the weight of the database. -/
theorem execTo_mapsSupp {d : ℕ} (p : SearchProg m n Ω α) (hp : p.OneDef) (N : ℕ) :
    MapsSupp (p.execTo d) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + p.ops)) := by
  induction p generalizing N with
  | ret a => exact mapsSupp_pure _ _
  | read x k ih =>
    rw [execTo]
    refine MapsSupp.bind' (readOp_mapsSupp x N) fun c =>
      MapsSupp.mono_right (ih (truncEntry n c) (hp _) (N + 1)) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ (truncEntry n c))
    simp only [ops]
    omega
  | write x v k ih =>
    rw [execTo]
    refine MapsSupp.bind' (writeOp_mapsSupp x v N) fun _ =>
      MapsSupp.mono_right (ih hp (N + 1)) fun _ => Set.preimage_mono (dbLe_mono ?_)
    simp only [ops]
    omega
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | attemptD μ hμ pre pt k ih =>
    rw [execTo]
    refine MapsSupp.bind' (sampleLaw_mapsSupp _ _ _) fun ω => ?_
    refine MapsSupp.bind' ((pre ω).exec_frameLeft_mapsSupp N) fun b => ?_
    refine MapsSupp.mono_right (mapsSupp_pure _ _) fun _ => Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun ω => (pre ω).ops) (Finset.mem_univ ω)
    simp only [ops]
    omega
  | attemptL μ hμ pre L pts k ih => exact hp.elim

/-- The run of a program with one deferred attempt, whose obtain step adds at most one
non-`⊥` entry, adds at most its number of operations to the weight of the database. -/
theorem exec_mapsSupp_of_oneDef {d : ℕ}
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hobt : ∀ x ω N, MapsSupp (obt x ω) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + 1)))
    (p : SearchProg m n Ω α) (hp : p.OneDef) (N : ℕ) :
    MapsSupp (p.exec att srch obt) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + p.ops)) := by
  induction p generalizing N with
  | ret a => exact mapsSupp_pure _ _
  | read x k ih =>
    rw [exec]
    refine MapsSupp.bind' (readOp_mapsSupp x N) fun c =>
      MapsSupp.mono_right (ih (truncEntry n c) (hp _) (N + 1)) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ (truncEntry n c))
    simp only [ops]
    omega
  | write x v k ih =>
    rw [exec]
    refine MapsSupp.bind' (writeOp_mapsSupp x v N) fun _ =>
      MapsSupp.mono_right (ih hp (N + 1)) fun _ => Set.preimage_mono (dbLe_mono ?_)
    simp only [ops]
    omega
  | attempt μ hμ pt k ih => exact hp.elim
  | search μ hμ pts acc L k ih => exact hp.elim
  | @attemptD r μ hμ pre pt k ih =>
    rw [exec]
    refine MapsSupp.bind' (defAtt_mapsSupp obt hobt μ hμ pre pt N) fun t =>
      MapsSupp.mono_right (ih t.1 t.2.1 t.2.2 (hp _ _ _).oneDef _) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).ops)
      (Finset.mem_univ t)
    simp only [ops]
    omega
  | attemptL μ hμ pre L pts k ih => exact hp.elim

end SearchProg

/-! ## Joint runs under a state map on an invariant -/

section StateMap

variable {H : Type} [Fintype H] {τ υ ζ E O : Type} {d : ℕ}

/-- A state map that commutes with the steps of two systems at the states of an invariant, which
the steps of the first system keep, commutes with their joint runs from those states. -/
theorem qloop_map_of_inv (S₁ : QSys H τ E O d) (S₂ : QSys H υ E O d) (f : τ → υ)
    (Inv : τ → Prop) (hkeep : ∀ t e p, Inv t → (S₁.step t e).branch p ≠ 0 → Inv p.1)
    (hstep : ∀ t e, Inv t →
      (S₁.step t e).bind (fun p => SubInstrument.pure (f p.1, p.2)) = S₂.step (f t) e)
    (Z : QStrat ζ E O d) :
    ∀ (N : ℕ) (z : ζ) (t : τ), Inv t →
      (qloop S₁ Z N (z, t)).bind (fun c => SubInstrument.pure (c.1, f c.2)) =
        qloop S₂ Z N (z, f t) := by
  intro N
  induction N with
  | zero => intro z t _; simp only [qloop, SubInstrument.pure_bind]
  | succ N ih =>
    intro z t ht
    simp only [qloop, SubInstrument.bind_assoc]
    refine congrArg _ (funext fun e => ?_)
    rw [← hstep t e.2 ht, SubInstrument.bind_assoc]
    simp only [SubInstrument.pure_bind]
    refine bind_congr_of_branch fun p hp => ?_
    grind

/-- Two systems whose steps commute with a state map at the states of an invariant, which holds
initially and which the steps of the first system keep, give the same acceptance probability. -/
theorem viewAcc_eq_of_map_inv [DecidableEq H] (S₁ : QSys H τ E O d) (S₂ : QSys H υ E O d)
    (f : τ → υ) (Inv : τ → Prop)
    (hkeep : ∀ t e p, Inv t → (S₁.step t e).branch p ≠ 0 → Inv p.1)
    (hstep : ∀ t e, Inv t →
      (S₁.step t e).bind (fun p => SubInstrument.pure (f p.1, p.2)) = S₂.step (f t) e)
    (hi : f S₁.init = S₂.init) (hr : S₁.initReg = S₂.initReg) (h0 : Inv S₁.init)
    (G : QStratAcc ζ E O d) : viewAcc S₁ G = viewAcc S₂ G := by
  unfold viewAcc qview
  rw [hr, ← hi, ← qloop_map_of_inv S₁ S₂ f Inv hkeep hstep G.strat _ _ _ h0]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]

end StateMap

/-! ## The hybrid challenger -/

section Hybrid

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω : Type} [Fintype Ω]

/-- The obtain step of the hybrid with index `i` at the counter value `t`: programming below
`i`, reading from `i` on. -/
def hybObt (i d t : ℕ) : Fin m → Ω →
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n) :=
  if t < i then progAt d else readAt d

/-- One activation of the hybrid challenger with index `i`. The second component of the state
counts the deferred attempts of the signing calls made so far. -/
def hybObtStep (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (t : σ × ℕ) :
    QROMEvent c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × ℕ) × QROMOut a)
  | .query => (cmpQuery m n w).bind fun _ => SubInstrument.pure (t, .done)
  | .round y =>
    ((sig t.1 y).exec (signAtt (m * n * w)) (grindSign (m * n * w))
        (hybObt i (m * n * w) t.2)).bind
      fun r => SubInstrument.pure ((r.1, t.2 + (sig t.1 y).defCount), .answer r.2)

/-- **The hybrid challenger** with index `i`: its signer obtains the value of a deferred
attempt by programming in the attempts below `i` and by reading from `i` on. -/
def hybObtSys (i : ℕ) (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) :
    QSys (Fin ((n + 1) ^ m)) (σ × ℕ) (QROMEvent c) (QROMOut a) (m * n * w) where
  init := (s₀, 0)
  initReg := dbEmptyIdx m n
  step := hybObtStep i sig

/-- The unfolding lemma of the step of the hybrid challenger. -/
@[simp] theorem hybObtSys_step (i : ℕ) (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) :
    (hybObtSys (w := w) i s₀ sig).step = hybObtStep i sig := rfl

/-- The hybrid with index `0` is the reading challenger. -/
theorem viewAcc_hybObtSys_zero (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (hybObtSys (w := w) 0 s₀ sig) G = viewAcc (searchSignSys (w := w) s₀ sig) G := by
  refine viewAcc_eq_of_map_inv _ _ Prod.fst (fun _ => True) (fun _ _ _ _ _ => trivial) ?_ rfl rfl
    trivial G
  rintro t (_ | y) -
  · simp only [hybObtSys_step, searchSignSys, hybObtStep, searchSignerStep,
      SubInstrument.bind_assoc, SubInstrument.pure_bind]
  · simp only [hybObtSys_step, searchSignSys, hybObtStep, searchSignerStep, hybObt,
      Nat.not_lt_zero, ↓reduceIte, SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- The hybrid with an index at least the number of deferred attempts of the run, measured by a
potential `Ψd` of the signer state, is the programming challenger. -/
theorem viewAcc_hybObtSys_of_le (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (hsig : ∀ s y, (sig s y).OneDef) (Ψd : σ → ℕ)
    (hΨd : ∀ s y r, (sig s y).Yields r → (sig s y).defCount + Ψd r.1 ≤ Ψd s)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (Q : ℕ) (hQ : Ψd s₀ ≤ Q) :
    viewAcc (hybObtSys (w := w) Q s₀ sig) G = viewAcc (searchProgSys (w := w) s₀ sig) G := by
  refine viewAcc_eq_of_map_inv _ _ Prod.fst (fun t => t.2 + Ψd t.1 ≤ Q) ?_ ?_ rfl rfl
    (by change 0 + Ψd s₀ ≤ Q; omega) G
  · intro t e p ht hp
    cases e with
    | query =>
      obtain ⟨_, -, hp'⟩ := exists_of_bind_branch_ne_zero _ _ _ hp
      have hpe := eq_of_pure_branch_ne_zero hp'
      subst hpe
      exact ht
    | round y =>
      obtain ⟨r, hr, hp'⟩ := exists_of_bind_branch_ne_zero _ _ _ hp
      have hpe := eq_of_pure_branch_ne_zero hp'
      subst hpe
      have hyr := SearchProg.yields_of_branch_ne_zero _ _ _ _ _ hr
      have := hΨd t.1 y r hyr
      change (t.2 + (sig t.1 y).defCount) + Ψd r.1 ≤ Q
      omega
  · intro t e ht
    cases e with
    | query =>
      simp only [hybObtSys_step, searchProgSys, hybObtStep, searchSignerStep,
        SubInstrument.bind_assoc, SubInstrument.pure_bind]
    | round y =>
      simp only [hybObtSys_step, searchProgSys, hybObtStep, searchSignerStep,
        SubInstrument.bind_assoc, SubInstrument.pure_bind]
      by_cases h0 : (sig t.1 y).defCount = 0
      · have hp := (hsig t.1 y).plain_of_defCount h0
        have he := SearchProg.exec_congr_plain (signAtt (m * n * w)) (progAtt (m * n * w))
          (grindSign (m * n * w)) (grindProg (m * n * w)) (hybObt Q (m * n * w) t.2)
          (progAt (m * n * w)) (sig t.1 y) hp
        rw [he]
      · obtain ⟨r, hr⟩ := (sig t.1 y).exists_yields
        have h1 := hΨd t.1 y r hr
        have hlt : t.2 < Q := by
          change t.2 + Ψd t.1 ≤ Q at ht
          omega
        have he := SearchProg.exec_congr_oneDef (signAtt (m * n * w)) (progAtt (m * n * w))
          (grindSign (m * n * w)) (grindProg (m * n * w)) (progAt (m * n * w)) (sig t.1 y)
          (hsig t.1 y)
        have hb : hybObt (m := m) (n := n) (Ω := Ω) Q (m * n * w) t.2 = progAt (m * n * w) := by
          simp only [hybObt, hlt, ↓reduceIte]
        rw [hb, he]

end Hybrid

/-! ## The cut of the joint run -/

section Cut

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω : Type} [Fintype Ω]

/-- The configuration at the obtain step of the cut: the activations left after this one, the
environment state after its choice of the event, the counter after the call, and the
configuration of the signer program. -/
structure Pause (m n a : ℕ) (σ ζ Ω : Type) [Fintype Ω] where
  /-- The activations left after the cut call. -/
  left : ℕ
  /-- The environment state after its choice of the event. -/
  z : ζ
  /-- The counter of deferred attempts after the cut call. -/
  cnt : ℕ
  /-- The configuration of the signer program at the obtain step. -/
  node : DefPause m n Ω (σ × Fin a)

/-- One activation of the hybrid challenger, stopped at the obtain step of the deferred attempt
with index `i`. -/
def cutStep (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (t : σ × ℕ) :
    QROMEvent c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (((σ × ℕ) × QROMOut a) ⊕ (ℕ × DefPause m n Ω (σ × Fin a)))
  | .query => (hybObtStep i sig t .query).bind fun p => SubInstrument.pure (.inl p)
  | .round y =>
    if t.2 = i then
      ((sig t.1 y).execTo (m * n * w)).bind fun
        | .inl r => SubInstrument.pure (.inl ((r.1, t.2 + (sig t.1 y).defCount), .answer r.2))
        | .inr N => SubInstrument.pure (.inr (t.2 + (sig t.1 y).defCount, N))
    else (hybObtStep i sig t (.round y)).bind fun p => SubInstrument.pure (.inl p)

/-- **The challenger of the cut**: the joint run of the hybrid challenger and the environment
`Z`, stopped at the obtain step of the deferred attempt with index `i`. A run that ends before
that step returns its final configuration. -/
def cutLoop (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ℕ → ζ × (σ × ℕ) → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((ζ × (σ × ℕ)) ⊕ Pause m n a σ ζ Ω)
  | 0, cf => SubInstrument.pure (.inl cf)
  | N + 1, cf =>
    ((Z.next cf.1).frame (Fin ((n + 1) ^ m))).bind fun e =>
      (cutStep i sig cf.2 e.2).bind fun
        | .inl p => ((Z.obs e.1 p.2).frame (Fin ((n + 1) ^ m))).bind fun z =>
            cutLoop i sig Z N (z, p.1)
        | .inr nd => SubInstrument.pure (.inr ⟨N, e.1, nd.1, nd.2⟩)

/-- The run after the obtain step of the cut with the obtained value `v`: the rest of the
signer program, the observation of the environment and the remaining activations. -/
def Pause.rest (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (P : Pause m n a σ ζ Ω)
    (v : Ω × Fin n) : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) (ζ × (σ × ℕ)) :=
  ((P.node.k v.2).exec (signAtt (m * n * w)) (grindSign (m * n * w))
      (readAt (m * n * w))).bind fun r =>
    ((Z.obs P.z (.answer r.2)).frame (Fin ((n + 1) ^ m))).bind fun z =>
      qloop (hybObtSys (w := w) (i + 1) r.1 sig) Z P.left (z, (r.1, P.cnt))

/-- The run from the outcome of `cutLoop` with the obtain step `obt`. -/
def cutResume (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (obt : Fin m → Ω → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Ω × Fin n)) :
    (ζ × (σ × ℕ)) ⊕ Pause m n a σ ζ Ω → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) (ζ × (σ × ℕ))
  | .inl cf => SubInstrument.pure cf
  | .inr P => (obt P.node.pt P.node.ω).bind (P.rest i sig Z)

/-- The step of the hybrid does not depend on the index away from the counter. -/
theorem hybObtStep_congr (i i' : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (t : σ × ℕ) (e : QROMEvent c) (h : t.2 < i ↔ t.2 < i') :
    hybObtStep (w := w) i sig t e = hybObtStep i' sig t e := by
  cases e with
  | query => rfl
  | round y => simp only [hybObtStep, hybObt, h]

/-- The joint runs of two hybrids agree from a configuration whose counter is at least both
indices. -/
theorem qloop_hybObtSys_congr (i i' : ℕ) (s s' : σ)
    (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (N : ℕ) (cf : ζ × (σ × ℕ)), i ≤ cf.2.2 → i' ≤ cf.2.2 →
      qloop (hybObtSys (w := w) i s sig) Z N cf = qloop (hybObtSys (w := w) i' s' sig) Z N cf := by
  intro N
  induction N with
  | zero => intro cf _ _; rfl
  | succ N ih =>
    rintro ⟨z, t⟩ h h'
    simp only [qloop, hybObtSys_step]
    dsimp only at h h'
    refine congrArg _ (funext fun e => ?_)
    rcases e with ⟨z₁, _ | y⟩
    · simp only [hybObtStep, SubInstrument.bind_assoc, SubInstrument.pure_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun z' => ih (z', t) h h'))
    · simp only [hybObtStep, hybObt, not_lt.mpr h, not_lt.mpr h', ↓reduceIte,
        SubInstrument.bind_assoc, SubInstrument.pure_bind]
      refine congrArg _ (funext fun r => congrArg _ (funext fun z' => ?_))
      exact ih _ (by dsimp only; omega) (by dsimp only; omega)

/-- **The cut of the joint run.** The joint run of the hybrid with index `i` (`b = false`) or
`i + 1` (`b = true`) is the run to the obtain step of the deferred attempt `i`, followed by
reading or programming and the rest of the run. -/
theorem qloop_hybObtSys_cut (i : ℕ) (b : Bool) (s₀ : σ)
    (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (hsig : ∀ s y, (sig s y).OneDef)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (N : ℕ) (cf : ζ × (σ × ℕ)),
      qloop (hybObtSys (w := w) (if b then i + 1 else i) s₀ sig) Z N cf =
        (cutLoop i sig Z N cf).bind
          (cutResume i sig Z (if b then progAt (m * n * w) else readAt (m * n * w))) := by
  intro N
  induction N with
  | zero => intro cf; simp only [qloop, cutLoop, SubInstrument.pure_bind, cutResume]
  | succ N ih =>
    rintro ⟨z, s, t⟩
    simp only [qloop, cutLoop, hybObtSys_step, SubInstrument.bind_assoc]
    refine congrArg _ (funext fun e => ?_)
    rcases e with ⟨z₁, _ | y⟩
    · simp only [cutStep, hybObtStep, SubInstrument.bind_assoc, SubInstrument.pure_bind, ih]
    · by_cases ht : t = i
      · subst ht
        have hob : hybObt (m := m) (n := n) (Ω := Ω) (if b then t + 1 else t) (m * n * w) t =
            if b then progAt (m * n * w) else readAt (m * n * w) := by
          cases b <;> simp [hybObt]
        by_cases h0 : (sig s y).defCount = 0
        · have hp := (hsig s y).plain_of_defCount h0
          have he := SearchProg.execTo_of_plain (d := m * n * w) (signAtt (m * n * w))
            (grindSign (m * n * w)) (if b then progAt (m * n * w) else readAt (m * n * w))
            (sig s y) hp
          simp only [cutStep, hybObtStep, hob, he, ↓reduceIte, SubInstrument.bind_assoc,
            SubInstrument.pure_bind, ih]
        · have he := SearchProg.exec_eq_execTo
            (if b then progAt (m * n * w) else readAt (m * n * w)) (sig s y) (hsig s y)
          simp only [cutStep, hybObtStep, hob, he, ↓reduceIte, SubInstrument.bind_assoc]
          refine congrArg _ (funext fun x => ?_)
          rcases x with r | P
          · simp only [SearchProg.resume, SubInstrument.pure_bind, ih, SubInstrument.bind_assoc]
          · simp only [SearchProg.resume, SubInstrument.pure_bind, cutResume,
              SubInstrument.bind_assoc]
            refine congrArg _ (funext fun v => congrArg _ (funext fun r =>
              congrArg _ (funext fun z' => ?_)))
            exact qloop_hybObtSys_congr _ _ _ _ sig Z N _ (by dsimp only; split <;> omega)
              (by dsimp only; omega)
      · have hc : hybObtStep (w := w) (if b then i + 1 else i) sig (s, t) (.round y) =
            hybObtStep i sig (s, t) (.round y) :=
          hybObtStep_congr _ _ _ _ _ (by split <;> omega)
        rw [hc]
        simp only [cutStep, ht, ↓reduceIte, SubInstrument.bind_assoc, SubInstrument.pure_bind, ih]

/-- The list adversary of the cut at the deferred attempt `i`: its list at a challenge is the
set of databases that hold the point of the obtain step, and its second stage reads the oracle
at the point and runs the rest of the game. -/
def cutAdv (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ψ : ζ → QTest (Fin (m * n * w) × Fin ((n + 1) ^ m)))
    (ρ₀ : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ)
    (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace.re ≤ 1) :
    QListAdv (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((ζ × (σ × ℕ)) ⊕ Pause m n a σ ζ Ω) where
  init := ρ₀
  init_psd := hρ
  init_tr := htr
  found
    | .inl _ => ∅
    | .inr P => entrySet (m * n * w) P.node.pt
  fin
    | .inl cf => ψ cf.1
    | .inr P => QTest.comp
        ((readAt (m * n * w) P.node.pt P.node.ω).bind (P.rest i sig Z)) (fun cf => ψ cf.1)

/-- The acceptance after the run of the hybrid with index `i` is the side of the list game
without the membership test. -/
theorem accept_hybObtSys_eq_qUnpredPrT (i : ℕ) (s₀ : σ)
    (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (hsig : ∀ s y, (sig s y).OneDef)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ψ : ζ → QTest (Fin (m * n * w) × Fin ((n + 1) ^ m)))
    (ρ₀ : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ)
    (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace.re ≤ 1) (N : ℕ) (cf : ζ × (σ × ℕ)) :
    accept (qloop (hybObtSys (w := w) i s₀ sig) Z N cf) (fun cf => ψ cf.1) ρ₀ =
      qUnpredPrT false (cutLoop i sig Z N cf) (cutAdv i sig Z ψ ρ₀ hρ htr) := by
  have h := qloop_hybObtSys_cut (w := w) i false s₀ sig hsig Z N cf
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h, accept_bind _ _ _ hρ, accept, qUnpredPrT]
  refine tsum_congr fun x => ?_
  rcases x with cf' | P
  · simp only [cutResume, cutAdv, Bool.false_eq_true, ↓reduceIte]
    exact accept_pure _ _ _
  · rfl

/-- The side of the list game with the membership test is at most the acceptance after the run
of the hybrid with index `i + 1`. -/
theorem qUnpredPrT_true_le_accept_hybObtSys (i : ℕ) (s₀ : σ)
    (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (hsig : ∀ s y, (sig s y).OneDef)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ψ : ζ → QTest (Fin (m * n * w) × Fin ((n + 1) ^ m)))
    (ρ₀ : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ)
    (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace.re ≤ 1) (N : ℕ) (cf : ζ × (σ × ℕ)) :
    qUnpredPrT true (cutLoop i sig Z N cf) (cutAdv i sig Z ψ ρ₀ hρ htr) ≤
      accept (qloop (hybObtSys (w := w) (i + 1) s₀ sig) Z N cf) (fun cf => ψ cf.1) ρ₀ := by
  have h := qloop_hybObtSys_cut (w := w) i true s₀ sig hsig Z N cf
  simp only [↓reduceIte] at h
  rw [h, accept_bind _ _ _ hρ, accept, qUnpredPrT]
  refine tsum_le_tsum fun x => ?_
  rcases x with cf' | P
  · simp only [cutResume, cutAdv, ↓reduceIte, projOff_empty, Matrix.one_mul, Matrix.mul_one]
    exact (accept_pure cf' (fun cf => ψ cf.1) _).ge
  · exact accept_readAt_bind_compress_le _ _ _ _ _
      ((cutLoop i sig Z N cf).posSemidef_branch_apply _ hρ)

end Cut

/-! ## The acceptance of an environment as a test after the joint run -/

section Accept

variable {H : Type} [Fintype H] [DecidableEq H] {ζ E O : Type} {d : ℕ}

/-- The test of the environment `G` after the joint run: discard the register of the system,
run the final measurement of `G` on the final state, and accept on the outcome `true`. -/
def accTest (G : QStratAcc ζ E O d) (_h₀ : H) : ζ → QTest (Fin d × H) :=
  fun z => QTest.comp ((discardRight (A := Fin d) (H := H)).bind fun _ => G.post z)
    (fun b => if b then QTest.trace (Fin d) else QTest.zero (Fin d))

/-- The initial state of the joint run of the environment `G`: the initial state of `G` beside
the basis state `h₀` of the register of the system. -/
def accInit (G : QStratAcc ζ E O d) (h₀ : H) : Matrix (Fin d × H) (Fin d × H) ℂ :=
  (appendBasis (A := Fin d) h₀).branch () G.init.val

/-- The initial state is positive semidefinite. -/
theorem accInit_psd (G : QStratAcc ζ E O d) (h₀ : H) : (accInit G h₀).PosSemidef :=
  (appendBasis (A := Fin d) h₀).posSemidef_branch_apply () G.init.psd

/-- The initial state has trace at most `1`. -/
theorem accInit_tr (G : QStratAcc ζ E O d) (h₀ : H) : (accInit G h₀).trace.re ≤ 1 := by
  have h1 := tsum_ofReal_trace_le (appendBasis (A := Fin d) h₀) G.init.psd
  rw [tsum_fintype, Fintype.sum_unique] at h1
  have h2 : ENNReal.ofReal (accInit G h₀).trace.re ≤ 1 :=
    h1.trans (ENNReal.ofReal_le_one.mpr (by simp [G.init.tr_one]))
  exact ENNReal.ofReal_le_one.mp h2

/-- The register of the system in the initial state is the basis state `h₀`: the initial state
is supported on the basis states with right factor `h₀`. -/
theorem accInit_suppOn (G : QStratAcc ζ E O d) (h₀ : H) :
    SuppOn (Prod.snd ⁻¹' {h₀}) (accInit G h₀) := by
  intro x y hxy
  rw [accInit, appendBasis_branch_apply] at hxy
  grind

/-- The acceptance probability of `G` against `S` as the acceptance of `accTest`. -/
theorem viewAcc_eq_accept (G : QStratAcc ζ E O d) {τ : Type} (S : QSys H τ E O d) :
    viewAcc S G = accept (qloop S G.strat G.strat.rounds (G.strat.init, S.init))
      (fun cf => accTest G S.initReg cf.1) (accInit G S.initReg) := by
  have hp : ∀ (P : CPComp d Bool) (ρ : DensityMatrix d), P.prTrue ρ =
      accept P (fun b => if b then QTest.trace (Fin d) else QTest.zero (Fin d)) ρ.val := by
    intro P ρ
    simp [CPComp.prTrue_def, prTrue_Q, accept, QTest.trace, QTest.zero]
  rw [viewAcc, hp]
  simp only [qview, CPComp.qbind, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  rw [accept_bind_unit _ _ _ G.init.psd]
  exact accept_bind _ _ _ (accInit_psd G S.initReg)

/-- The acceptance probability of an environment is the acceptance of a test, which depends
on the final environment state, after the joint run on an initial state; the test and the state
depend on the system only through its initial register. -/
theorem exists_accTest (G : QStratAcc ζ E O d) (h₀ : H) :
    ∃ (ψ : ζ → QTest (Fin d × H)) (ρ₀ : Matrix (Fin d × H) (Fin d × H) ℂ),
      ρ₀.PosSemidef ∧ ρ₀.trace.re ≤ 1 ∧
        ∀ (τ : Type) (S : QSys H τ E O d), S.initReg = h₀ →
          viewAcc S G = accept (qloop S G.strat G.strat.rounds (G.strat.init, S.init))
            (fun cf => ψ cf.1) ρ₀ :=
  ⟨accTest G h₀, accInit G h₀, accInit_psd G h₀, accInit_tr G h₀, fun _ S hS => by
    subst hS
    exact viewAcc_eq_accept G S⟩

end Accept

/-! ## The abort step and its sum -/

section Step

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω : Type} [Fintype Ω]

/-- The list adversary of the cut for the environment `G`. -/
def cutAdvOf (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    QListAdv (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((ζ × (σ × ℕ)) ⊕ Pause m n a σ ζ Ω) :=
  cutAdv i sig G.strat (accTest G (dbEmptyIdx m n)) (accInit G (dbEmptyIdx m n))
    (accInit_psd G _) (accInit_tr G _)

/-- The probability that the entry of the obtain step of the deferred attempt `i` is in the
database. -/
def cutHit (i : ℕ) (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) : ℝ≥0∞ :=
  qHitPrT (cutLoop i sig G.strat G.strat.rounds (G.strat.init, (s₀, 0))) (cutAdvOf i sig G)

/-- **The abort step at the deferred attempt `i`.** The view of the hybrid with index `i` is at
most the view of the hybrid with index `i + 1` plus `2 √p`, with `p` the hit probability of the
cut. -/
theorem viewAcc_hybObtSys_le_succ (i : ℕ) (s₀ : σ)
    (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (hsig : ∀ s y, (sig s y).OneDef)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (hybObtSys (w := w) i s₀ sig) G ≤
      viewAcc (hybObtSys (w := w) (i + 1) s₀ sig) G + 2 * cutHit i s₀ sig G ^ (1 / 2 : ℝ) := by
  have h0 := accept_hybObtSys_eq_qUnpredPrT (w := w) i s₀ sig hsig G.strat
    (accTest G (dbEmptyIdx m n)) (accInit G (dbEmptyIdx m n)) (accInit_psd G _) (accInit_tr G _)
    G.strat.rounds (G.strat.init, (s₀, 0))
  have h1 := qUnpredPrT_true_le_accept_hybObtSys (w := w) i s₀ sig hsig G.strat
    (accTest G (dbEmptyIdx m n)) (accInit G (dbEmptyIdx m n)) (accInit_psd G _) (accInit_tr G _)
    G.strat.rounds (G.strat.init, (s₀, 0))
  have h2 := qUnpredPrT_false_le
    (cutLoop i sig G.strat G.strat.rounds (G.strat.init, (s₀, 0))) (cutAdvOf i sig G)
  rw [viewAcc_eq_accept, viewAcc_eq_accept]
  exact h0.le.trans (h2.trans (add_le_add_left h1 _))

/-- **The reading challenger against the programming challenger by the abort hybrid.** For a
signer whose calls have one deferred attempt each, counted by the potential `Ψd`, the view of
the reading challenger is at most the view of the programming challenger plus the abort steps
of the deferred attempts. -/
theorem searchSign_le_prog_cut (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (hsig : ∀ s y, (sig s y).OneDef) (Ψd : σ → ℕ)
    (hΨd : ∀ s y r, (sig s y).Yields r → (sig s y).defCount + Ψd r.1 ≤ Ψd s)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (Q : ℕ) (hQ : Ψd s₀ ≤ Q) :
    viewAcc (searchSignSys (w := w) s₀ sig) G ≤ viewAcc (searchProgSys (w := w) s₀ sig) G +
      ∑ i ∈ Finset.range Q, 2 * cutHit i s₀ sig G ^ (1 / 2 : ℝ) := by
  have hstep : ∀ i < Q, viewAcc (hybObtSys (w := w) i s₀ sig) G ≤
      1 * viewAcc (hybObtSys (w := w) (i + 1) s₀ sig) G +
        2 * cutHit i s₀ sig G ^ (1 / 2 : ℝ) := by
    intro i _
    simpa using viewAcc_hybObtSys_le_succ i s₀ sig hsig G
  have h := abort_hybrid_le_of_one_le (fun i => viewAcc (hybObtSys (w := w) i s₀ sig) G)
    (fun i => 2 * cutHit i s₀ sig G ^ (1 / 2 : ℝ)) (le_refl 1) Q hstep
  simpa [viewAcc_hybObtSys_zero, viewAcc_hybObtSys_of_le s₀ sig hsig Ψd hΨd G Q hQ] using h

/-- Sequencing maps the supports when the continuation maps them at each outcome of the first
subinstrument with a nonzero branch. -/
theorem MapsSupp.bind_of_branch {A B C α β : Type} [Fintype A] [Fintype B] [Fintype C]
    {s : SubInstrument A B α} {k : α → SubInstrument B C β} {S : Set A} {S' : α → Set B}
    {S'' : β → Set C} (hs : MapsSupp s S S')
    (hk : ∀ a, s.branch a ≠ 0 → MapsSupp (k a) (S' a) S'') :
    MapsSupp (s.bind k) S S'' := by
  intro c M hM x y hxy
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply] at hxy
  by_cases hsum : Summable fun a => (k a).branch c (s.branch a M)
  · rw [Matrix.tsum_apply_apply hsum] at hxy
    by_contra hc
    refine hxy ?_
    have h0 : ∀ a, (k a).branch c (s.branch a M) x y = 0 := fun a => by
      by_cases ha : s.branch a = 0
      · simp [ha]
      by_contra hne
      exact hc (hk a ha c _ (hs a M hM) x y hne)
    simp [h0]
  · rw [tsum_eq_zero_of_not_summable hsum] at hxy
    exact absurd rfl hxy

omit [Fintype Ω] in
/-- The obtain step of the hybrid adds at most one non-`⊥` entry. -/
theorem hybObt_mapsSupp (i d t : ℕ) (x : Fin m) (ω : Ω) (N : ℕ) :
    MapsSupp (hybObt (n := n) i d t x ω) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + 1)) := by
  unfold hybObt
  split
  · exact progAt_mapsSupp d x ω N
  · exact readAt_mapsSupp d x ω N

/-- The step of the cut raises the weight of the database to `searchStepLevel`. -/
theorem cutStep_mapsSupp (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (hsig : ∀ s y, (sig s y).OneDef) (s : σ) (t : ℕ) (e : QROMEvent c) (L : ℕ) :
    MapsSupp (cutStep (w := w) i sig (s, t) e) (Prod.snd ⁻¹' dbLe m n L)
      (fun _ => Prod.snd ⁻¹' dbLe m n (searchStepLevel sig L s e)) := by
  cases e with
  | query =>
    exact MapsSupp.bind' (MapsSupp.bind' (cmpQuery_mapsSupp L) fun _ => mapsSupp_pure _ _)
      fun _ => mapsSupp_pure _ _
  | round y =>
    simp only [cutStep]
    split
    · refine MapsSupp.bind' ((sig s y).execTo_mapsSupp (hsig s y) L) fun x => ?_
      rcases x with r | P
      · exact mapsSupp_pure _ _
      · exact mapsSupp_pure _ _
    · exact MapsSupp.bind' (MapsSupp.bind' ((sig s y).exec_mapsSupp_of_oneDef _ _ _
        (hybObt_mapsSupp _ _ _) (hsig s y) L) fun _ => mapsSupp_pure _ _)
        fun _ => mapsSupp_pure _ _

/-- At a result of the step of the cut with a nonzero branch, the level of the step and the
potential of the new signer state are at most the potential of the old one plus one. -/
theorem cutStep_inl_reach (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (Φ : σ → ℕ) (hΦ : ∀ s y r, (sig s y).Yields r → (sig s y).ops + Φ r.1 ≤ Φ s)
    (s : σ) (t : ℕ) (e : QROMEvent c) (p : (σ × ℕ) × QROMOut a) (L : ℕ)
    (h : (cutStep (w := w) i sig (s, t) e).branch (.inl p) ≠ 0) :
    searchStepLevel sig L s e + Φ p.1.1 ≤ L + 1 + Φ s := by
  cases e with
  | query =>
    simp only [cutStep, hybObtStep, SubInstrument.bind_assoc, SubInstrument.pure_bind] at h
    obtain ⟨_, -, h'⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    have he := eq_of_pure_branch_ne_zero h'
    simp only [Sum.inl.injEq] at he
    subst he
    simp only [searchStepLevel]
    omega
  | round y =>
    by_cases ht : t = i
    · simp only [cutStep, ht, ↓reduceIte] at h
      obtain ⟨x, hx, h'⟩ := exists_of_bind_branch_ne_zero _ _ _ h
      rcases x with r | P
      · have he := eq_of_pure_branch_ne_zero h'
        simp only [Sum.inl.injEq] at he
        subst he
        have := hΦ s y r (SearchProg.yields_of_execTo_branch_ne_zero _ _ hx)
        simp only [searchStepLevel]
        omega
      · exact absurd (eq_of_pure_branch_ne_zero h') (by simp)
    · simp only [cutStep, ht, ↓reduceIte, hybObtStep, SubInstrument.bind_assoc,
        SubInstrument.pure_bind] at h
      obtain ⟨r, hr, h'⟩ := exists_of_bind_branch_ne_zero _ _ _ h
      have he := eq_of_pure_branch_ne_zero h'
      simp only [Sum.inl.injEq] at he
      subst he
      have := hΦ s y r (SearchProg.yields_of_branch_ne_zero _ _ _ _ _ hr)
      simp only [searchStepLevel]
      omega

/-- The run to the obtain step of the cut adds at most the operations of the signer programs
and one entry for each query to the database. -/
theorem cutLoop_mapsSupp (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (hsig : ∀ s y, (sig s y).OneDef) (Φ : σ → ℕ)
    (hΦ : ∀ s y r, (sig s y).Yields r → (sig s y).ops + Φ r.1 ≤ Φ s)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (N L : ℕ) (cf : ζ × (σ × ℕ)),
      MapsSupp (cutLoop (w := w) i sig Z N cf) (Prod.snd ⁻¹' dbLe m n L)
        (fun _ => Prod.snd ⁻¹' dbLe m n (L + N + Φ cf.2.1)) := by
  intro N
  induction N with
  | zero =>
    intro L cf
    exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ =>
      Set.preimage_mono (dbLe_mono (by omega))
  | succ N ih =>
    rintro L ⟨z, s, t⟩
    simp only [cutLoop]
    refine MapsSupp.bind' (mapsSupp_frame_snd _ _) fun e => ?_
    refine MapsSupp.bind_of_branch (cutStep_mapsSupp i sig hsig s t e.2 L) fun x hx => ?_
    rcases x with p | P
    · have hr := cutStep_inl_reach i sig Φ hΦ s t e.2 p L hx
      refine MapsSupp.bind' (mapsSupp_frame_snd _ _) fun z' =>
        MapsSupp.mono_right (ih _ (z', p.1)) fun _ => Set.preimage_mono (dbLe_mono ?_)
      dsimp only
      omega
    · have hl : searchStepLevel sig L s e.2 ≤ L + 1 + Φ s := by
        rcases e with ⟨_, _ | y⟩
        · simp only [searchStepLevel]
          omega
        · obtain ⟨r, hr⟩ := (sig s y).exists_yields
          have := hΦ s y r hr
          simp only [searchStepLevel]
          omega
      exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ =>
        Set.preimage_mono (dbLe_mono (by omega))

end Step

end CatCrypt.Quantum.QROM
