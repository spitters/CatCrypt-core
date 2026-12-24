/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHPoly

/-!
# The relaxed regular syndrome decoding relation of SDitH v2

SDitH v2 (Feneuil, Rivain et al.) proves knowledge of a solution of a regular syndrome
decoding (RSD) instance: a vector of `W` blocks with `H · x = y`, each block an elementary
vector. In the tensor form the block of length `b^D` is the tensor product of `D` factors of
length `b`, so the syndrome equations have degree `D` in the factors. The relaxed relation
asks only that every factor has coordinate sum one, a linear condition; over `F₂` this says
that every factor has odd weight. This module states the relaxed relation `sdithRel` as a
`PolyRel` of degree `D` (SDitH v2 takes `D = 4`), batched by a uniform vector of `K`
over all constraints, and proves its completeness, arithmetic soundness and batching error
`1/|K|`.

Simplifications against the SDitH v2 specification: the base field `F` is a parameter (the
specification takes `F₂`), all factors have the same length `b`, the parity-check matrix is
a full matrix rather than one in systematic form with the redundant part of the witness
eliminated, the factor sums are part of the image (the key generation fixes them to one),
and the constraints are batched by one uniform vector over all of them. The layer parameters
and the signature bound are separate developments.

## Main definitions

* `RSDMat`, `RSDWit`, `rsdTensor`, `rsdSyn`, `rsdPar` — parity-check matrices,
  witnesses in tensor form, their blocks, syndromes and factor sums
* `sdithRel` — the relaxed regular syndrome decoding relation as a `PolyRel`

## Main statements

* `sdith_complete`, `sdith_arithSound`, `sdith_batchErr` — the three properties of the
  relation

## References

* T. Feneuil, A. Joux, M. Rivain, *Syndrome decoding in the head: shorter signatures from
  zero-knowledge proofs*, CRYPTO 2022.
* T. Feneuil, M. Rivain, *Threshold computation in the head: improved framework for
  post-quantum signatures and zero-knowledge arguments*, ePrint 2023/1573.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open scoped ENNReal

section SDitH

variable (F K : Type) [Field F] [Field K] [Algebra F K] (m W D b : ℕ)

/-- A parity-check matrix of `m` rows over `W` blocks of length `b^D`, a block position
given by its `D` factor coordinates. -/
abbrev RSDMat := Fin m → Fin W → (Fin D → Fin b) → F

/-- A witness in tensor form: `D` factors of length `b` in each of `W` blocks. -/
abbrev RSDWit := Fin W → Fin D → Fin b → F

variable {F m W D b}

/-- The block `blk` of a witness in tensor form, the tensor product of its factors. -/
def rsdTensor (u : RSDWit F W D b) (blk : Fin W) (j : Fin D → Fin b) : F :=
  ∏ k, u blk k (j k)

/-- The syndrome of a witness in tensor form. -/
def rsdSyn (H : RSDMat F m W D b) (u : RSDWit F W D b) : Fin m → F :=
  fun l => ∑ blk, ∑ j, H l blk j * rsdTensor u blk j

/-- The coordinate sums of the factors of a witness. -/
def rsdPar (u : RSDWit F W D b) : Fin W → Fin D → F :=
  fun blk k => ∑ a, u blk k a

/-- The witness coordinate of factor coordinate `a` of factor `k` of block `blk`. -/
def rsdIdx (blk : Fin W) (k : Fin D) (a : Fin b) : Fin (W * (D * b)) :=
  finProdFinEquiv (blk, finProdFinEquiv (k, a))

/-- The flat witness of a witness in tensor form. -/
def rsdFlat (u : RSDWit F W D b) : Fin (W * (D * b)) → F := fun i =>
  u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2

/-- The witness in tensor form of a flat witness. -/
def rsdUnflat (w : Fin (W * (D * b)) → F) : RSDWit F W D b :=
  fun blk k a => w (rsdIdx blk k a)

omit [Field F] in
/-- Flattening a witness and reading it back is the identity. -/
@[simp, grind =]
theorem rsdFlat_idx (u : RSDWit F W D b) (blk : Fin W) (k : Fin D) (a : Fin b) :
    rsdFlat u (rsdIdx blk k a) = u blk k a := by
  simp [rsdFlat, rsdIdx]

omit [Field F] in
/-- Reading a flat witness back in tensor form inverts flattening. -/
@[simp, grind =]
theorem rsdUnflat_flat (u : RSDWit F W D b) : rsdUnflat (rsdFlat u) = u := by
  funext blk k a
  simp [rsdUnflat]

variable (m W D) in
/-- The constraint indices: the syndrome rows, then the factors of the blocks. -/
def sdithIdx : Fin m ⊕ (Fin W × Fin D) ≃ Fin (m + W * D) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

variable (F m W D b)

/-- The constraints of the relaxed relation: the syndrome equations, of degree `D`, and the
factor sums, of degree one, homogenised to degree `D`. -/
noncomputable def sdithCons (y : RSDMat F m W D b × (Fin m → F) × (Fin W → Fin D → F)) :
    Fin m ⊕ (Fin W × Fin D) → MvPolynomial (Option (Fin (W * (D * b)))) K :=
  Sum.elim
    (fun l => ∑ blk, ∑ j : Fin D → Fin b,
        MvPolynomial.C (algebraMap F K (y.1 l blk j)) *
          ∏ k, MvPolynomial.X (some (rsdIdx blk k (j k))) -
      MvPolynomial.C (algebraMap F K (y.2.1 l)) * MvPolynomial.X none ^ D)
    (fun p => (∑ a, MvPolynomial.X (some (rsdIdx p.1 p.2 a)) -
      MvPolynomial.C (algebraMap F K (y.2.2 p.1 p.2)) * MvPolynomial.X none) *
        MvPolynomial.X none ^ (D - 1))

/-- The constraints of the relaxed relation are homogeneous of degree `D`. -/
theorem sdithCons_hom [NeZero D] (y : RSDMat F m W D b × (Fin m → F) × (Fin W → Fin D → F))
    (l : Fin m ⊕ (Fin W × Fin D)) : (sdithCons F K m W D b y l).IsHomogeneous D := by
  cases l with
  | inl l =>
    refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.IsHomogeneous.sum _ _ _ fun blk _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_) ?_
    · have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin D))
        (fun k => (MvPolynomial.X (some (rsdIdx blk k (j k))) :
          MvPolynomial (Option (Fin (W * (D * b)))) K)) (fun _ => 1)
        (fun k _ => MvPolynomial.isHomogeneous_X K _)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
      exact h.C_mul _
    · simpa using MvPolynomial.isHomogeneous_C_mul_X_pow (R := K)
        (σ := Option (Fin (W * (D * b)))) (algebraMap F K (y.2.1 l)) none D
  | inr p =>
    have hD : 1 + (D - 1) = D := by have := NeZero.ne D; omega
    have h1 : (∑ a, MvPolynomial.X (some (rsdIdx p.1 p.2 a)) -
        MvPolynomial.C (algebraMap F K (y.2.2 p.1 p.2)) * MvPolynomial.X none :
          MvPolynomial (Option (Fin (W * (D * b)))) K).IsHomogeneous 1 :=
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => MvPolynomial.isHomogeneous_X K _).sub
        (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have h2 := h1.mul (MvPolynomial.isHomogeneous_X_pow (R := K)
      (none : Option (Fin (W * (D * b)))) (D - 1))
    rw [hD] at h2
    exact h2

/-- The relaxed regular syndrome decoding relation `(H, u) ↦ (H, H · u, factor sums of u)`
over `W` blocks of `D` factors of length `b`, as a polynomial relation of degree `D`,
batched by a uniform vector of `K` over all `m + W·D` constraints. -/
noncomputable def sdithRel [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]
    (gen : PMF (RSDMat F m W D b × RSDWit F W D b)) :
    PolyRel F K where
  X := RSDMat F m W D b × RSDWit F W D b
  Y := RSDMat F m W D b × (Fin m → F) × (Fin W → Fin D → F)
  neX := ⟨(fun _ _ _ => 0, fun _ _ _ => 0)⟩
  decY := Classical.decEq _
  gen := gen
  stmt x := (x.1, rsdSyn x.1 x.2, rsdPar x.2)
  n := W * (D * b)
  m := m + W * D
  d := D
  enc x := rsdFlat x.2
  dec y w := (y.1, rsdUnflat w)
  cons y l := sdithCons F K m W D b y ((sdithIdx m W D).symm l)
  cons_hom y _ := sdithCons_hom F K m W D b y _
  Chal := Fin (m + W * D) → K
  coef ch := ch

/-- The value of a constraint at a witness over `F`: the syndrome defect of a row, or the
defect of a factor sum. -/
theorem sdithCons_eval (y : RSDMat F m W D b × (Fin m → F) × (Fin W → Fin D → F))
    (w : Fin (W * (D * b)) → F) (l : Fin m ⊕ (Fin W × Fin D)) :
    MvPolynomial.eval
        (fun o : Option (Fin (W * (D * b))) => o.elim 1 fun i => algebraMap F K (w i))
        (sdithCons F K m W D b y l) =
      algebraMap F K (Sum.elim (fun l => rsdSyn y.1 (rsdUnflat w) l - y.2.1 l)
        (fun p => rsdPar (rsdUnflat w) p.1 p.2 - y.2.2 p.1 p.2) l) := by
  cases l with
  | inl l => simp [sdithCons, rsdSyn, rsdTensor, rsdUnflat, map_sum, map_prod]
  | inr p => simp [sdithCons, rsdPar, rsdUnflat, map_sum]

variable [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]

/-- The constraint values of the relaxed relation at a witness over `F`. -/
theorem sdith_resid (gen : PMF (RSDMat F m W D b × RSDWit F W D b))
    (y : (sdithRel F K m W D b gen).Y) (w : Fin (W * (D * b)) → F) (l : Fin (m + W * D)) :
    (sdithRel F K m W D b gen).resid y (fun i => algebraMap F K (w i)) l =
      algebraMap F K (Sum.elim (fun l => rsdSyn y.1 (rsdUnflat w) l - y.2.1 l)
        (fun p => rsdPar (rsdUnflat w) p.1 p.2 - y.2.2 p.1 p.2) ((sdithIdx m W D).symm l)) :=
  sdithCons_eval F K m W D b y w _

/-- The relaxed relation is complete. -/
theorem sdith_complete (gen : PMF (RSDMat F m W D b × RSDWit F W D b)) :
    (sdithRel F K m W D b gen).Complete := by
  intro x
  funext l
  refine (sdith_resid F K m W D b gen ((sdithRel F K m W D b gen).stmt x) (rsdFlat x.2)
    l).trans ?_
  cases (sdithIdx m W D).symm l <;> simp [sdithRel]

/-- The relaxed relation is arithmetically sound. -/
theorem sdith_arithSound (gen : PMF (RSDMat F m W D b × RSDWit F W D b)) :
    (sdithRel F K m W D b gen).ArithSound := by
  intro y w h
  have hz : ∀ s : Fin m ⊕ (Fin W × Fin D), Sum.elim (fun l => rsdSyn y.1 (rsdUnflat w) l - y.2.1 l)
      (fun p => rsdPar (rsdUnflat w) p.1 p.2 - y.2.2 p.1 p.2) s = 0 := by
    intro s
    have h1 := (sdith_resid F K m W D b gen y w (sdithIdx m W D s)).symm.trans
      (congrFun h (sdithIdx m W D s))
    rw [Equiv.symm_apply_apply] at h1
    exact (FaithfulSMul.algebraMap_injective F K) (h1.trans (map_zero _).symm)
  refine Prod.ext rfl (Prod.ext (funext fun l => ?_) (funext fun blk => funext fun k => ?_))
  · exact sub_eq_zero.mp (hz (Sum.inl l))
  · exact sub_eq_zero.mp (hz (Sum.inr (blk, k)))

omit [Field F] [Fintype F] [DecidableEq F] [Algebra F K] [DecidableEq K] [NeZero D] in
/-- A uniform `κ ∈ 𝔽ᵗ` lies on a hyperplane `Σ_j κ_j a_j = 0`, `a_{j₀} ≠ 0`, with
probability at most `1/|𝔽|`. -/
private theorem hyperplane_zero_le {t : ℕ} (a : Fin t → K) (j₀ : Fin t) (ha : a j₀ ≠ 0) :
    (PMF.uniformFintype (Fin t → K)).toOuterMeasure {κ | ∑ j, κ j * a j = 0} ≤
      (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  let S : Finset (Fin t → K) := Finset.univ.filter fun κ => ∑ j, κ j * a j = 0
  have hf : ∀ (κ : Fin t → K) (z : K),
      ∑ j, (κ + Pi.single j₀ z : Fin t → K) j * a j = ∑ j, κ j * a j + z * a j₀ := by
    intro κ z
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]
  have hinj : Function.Injective fun p : S × K => (p.1 : Fin t → K) + Pi.single j₀ p.2 := by
    rintro ⟨⟨κ₁, h₁⟩, z₁⟩ ⟨⟨κ₂, h₂⟩, z₂⟩ he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hs := congrArg (fun κ => ∑ j, κ j * a j) he
    simp only [hf, h₁, h₂, add_right_inj] at hs
    have hz : z₁ = z₂ := mul_right_cancel₀ ha hs
    subst hz
    simp only [add_left_inj] at he
    subst he
    rfl
  have hcard : S.card * Fintype.card K ≤ Fintype.card (Fin t → K) := by
    simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hS : {κ | ∑ j, κ j * a j = 0} = (S : Set (Fin t → K)) := by
    ext κ
    simp [S]
  rw [hS, PMF.toOuterMeasure_uniformFintype_apply]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast hcard

/-- A uniform vector of `K^{m + W·D}` batches the constraints with error `1/|K|`. -/
theorem sdith_batchErr (gen : PMF (RSDMat F m W D b × RSDWit F W D b)) :
    (sdithRel F K m W D b gen).BatchErr (Fintype.card K : ℝ≥0∞)⁻¹ := by
  intro v hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact hyperplane_zero_le K v j hj

end SDitH

end CatCrypt.Crypto.FiatShamirROM.MPCitH
