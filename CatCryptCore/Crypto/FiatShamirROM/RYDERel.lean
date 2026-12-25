/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHPoly

/-!
# The rank syndrome decoding relation of RYDE in dual-support form

RYDE proves knowledge of a solution of a rank syndrome decoding (RSD) instance: a vector
`x ∈ 𝔽_{q^m}^n` of rank weight at most `r` with `H · x = y`. Written in an `𝔽_q`-basis of
`𝔽_{q^m}`, `x` is an `m × n` matrix over `𝔽_q` of rank at most `r`. The dual support
decomposition of Bidoux, Feneuil, Gaborit, Neveu and Rivain writes it as a product
`x = S · C` of a support basis `S ∈ 𝔽_q^{m×r}` (the coordinates of `r` elements of
`𝔽_{q^m}`) and a coefficient matrix `C ∈ 𝔽_q^{r×n}`; the syndrome equations are then of
degree 2 in `(S, C)`. This module states the relation `(H, S, C) ↦ (H, H · (S · C))` as a
`PolyRel` of degree 2, batched by a uniform vector of `K` over the syndrome coordinates,
and proves its completeness, arithmetic soundness and batching error `1/|K|`.

The relation is the image of the map, and every point of the image has a preimage `x = S · C`
of rank weight at most `r` (`rydeVec_mem_span`): a witness that satisfies the constraints is a
solution of the rank syndrome decoding instance, and no degenerate witness satisfies them for
an image it does not solve.

Simplifications against the RYDE specification: the base field `F` is a parameter (the
specification takes `𝔽_2`); `𝔽_{q^m}` is represented by its coordinates `Fin m → F`, and
the parity-check map is an arbitrary `F`-linear map into `F^p`, of which the
`𝔽_{q^m}`-linear parity-check matrices of the specification are a case; the parity-check
matrix is not in systematic form and the redundant part of the witness is not eliminated;
the support basis is not normalised; the constraints are batched by one uniform vector of
`K`, while the specification derives the batching coefficients from a hash. The protocol
layer (TCitH with GGM trees, grinding) and the parameter sets are separate developments.

## Main definitions

* `RYDEMat`, `RYDEWit`, `rydeVec`, `rydeSyn` — parity-check maps, witnesses in
  dual-support form, the vector `S · C` and its syndrome
* `rydeRel` — the rank syndrome decoding relation as a `PolyRel`

## Main statements

* `rydeVec_mem_span` — the vector of a witness has rank weight at most `r`
* `ryde_complete`, `ryde_arithSound`, `ryde_batchErr` — the three properties of the
  relation

## References

* N. Aragon, M. Bardet, L. Bidoux, J.-J. Chi-Domínguez, V. Dyseryn, T. Feneuil, P. Gaborit,
  A. Joux, R. Neveu, M. Rivain, J.-P. Tillich, A. Vinçotte, *RYDE specifications*, NIST
  additional signatures, round 2.
* L. Bidoux, T. Feneuil, P. Gaborit, R. Neveu, M. Rivain, *Dual support decomposition in the
  head: shorter signatures from rank SD and MinRank*, ASIACRYPT 2024 (ePrint 2024/541).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open scoped ENNReal

section RYDE

variable (F K : Type) [Field F] [Field K] [Algebra F K] (m n r p : ℕ)

/-- An `F`-linear parity-check map from `(𝔽_{q^m})^n`, in coordinates `Fin n → Fin m → F`,
to `F^p`, given by its matrix. -/
abbrev RYDEMat := Fin p → Fin n → Fin m → F

/-- A witness in dual-support form: a support basis `S` of `r` elements of `𝔽_{q^m}` in
coordinates, and a coefficient matrix `C` of size `r × n`. -/
abbrev RYDEWit := (Fin m → Fin r → F) × (Fin r → Fin n → F)

variable {F m n r p}

/-- The vector `S · C` of a witness, coordinate `t` of entry `j`. -/
def rydeVec (u : RYDEWit F m n r) : Fin n → Fin m → F :=
  fun j t => ∑ k, u.1 t k * u.2 k j

/-- The syndrome of a vector under a parity-check map. -/
def rydeSyn (H : RYDEMat F m n p) (x : Fin n → Fin m → F) : Fin p → F :=
  fun l => ∑ j, ∑ t, H l j t * x j t

/-- Every entry of the vector of a witness lies in the `F`-span of the `r` support elements:
the vector has rank weight at most `r`. -/
theorem rydeVec_mem_span (u : RYDEWit F m n r) (j : Fin n) :
    rydeVec u j ∈ Submodule.span F (Set.range fun k t => u.1 t k) := by
  have h : rydeVec u j = ∑ k, u.2 k j • fun t => u.1 t k := by
    funext t
    simp [rydeVec, Finset.sum_apply, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The witness coordinate of support coordinate `(t, k)`. -/
def rydeIdxS (t : Fin m) (k : Fin r) : Fin (m * r + r * n) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (t, k)))

/-- The witness coordinate of coefficient `(k, j)`. -/
def rydeIdxC (k : Fin r) (j : Fin n) : Fin (m * r + r * n) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (k, j)))

/-- The flat witness of a witness in dual-support form. -/
def rydeFlat (u : RYDEWit F m n r) : Fin (m * r + r * n) → F := fun i =>
  Sum.elim (fun a => u.1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    (fun a => u.2 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) (finSumFinEquiv.symm i)

/-- The witness in dual-support form of a flat witness. -/
def rydeUnflat (w : Fin (m * r + r * n) → F) : RYDEWit F m n r :=
  (fun t k => w (rydeIdxS t k), fun k j => w (rydeIdxC k j))

omit [Field F] in
/-- Flattening a witness and reading it back is the identity. -/
@[simp, grind =]
theorem rydeUnflat_flat (u : RYDEWit F m n r) : rydeUnflat (rydeFlat u) = u := by
  refine Prod.ext (funext fun t => funext fun k => ?_) (funext fun k => funext fun j => ?_)
  · simp only [rydeUnflat, rydeFlat, rydeIdxS, Equiv.symm_apply_apply, Sum.elim_inl]
  · simp only [rydeUnflat, rydeFlat, rydeIdxC, Equiv.symm_apply_apply, Sum.elim_inr]

variable (F m n r p)

/-- The constraints: the syndrome equations, of degree 2 in the support and the
coefficients, with the image homogenised to degree 2. -/
noncomputable def rydeCons (y : RYDEMat F m n p × (Fin p → F)) (l : Fin p) :
    MvPolynomial (Option (Fin (m * r + r * n))) K :=
  (∑ j, ∑ t, ∑ k, MvPolynomial.C (algebraMap F K (y.1 l j t)) *
      (MvPolynomial.X (some (rydeIdxS t k)) * MvPolynomial.X (some (rydeIdxC k j)))) -
    MvPolynomial.C (algebraMap F K (y.2 l)) * MvPolynomial.X none ^ 2

/-- The constraints are homogeneous of degree 2. -/
theorem rydeCons_hom (y : RYDEMat F m n p × (Fin p → F)) (l : Fin p) :
    (rydeCons F K m n r p y l).IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_) ?_
  · exact ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).C_mul _
  · exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _

/-- The rank syndrome decoding relation `(H, S, C) ↦ (H, H · (S · C))` in dual-support form,
as a polynomial relation of degree 2, batched by a uniform vector of `K^p`. -/
noncomputable def rydeRel [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    (gen : PMF (RYDEMat F m n p × RYDEWit F m n r)) :
    PolyRel F K where
  X := RYDEMat F m n p × RYDEWit F m n r
  Y := RYDEMat F m n p × (Fin p → F)
  neX := ⟨(fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0)⟩
  decY := Classical.decEq _
  gen := gen
  stmt x := (x.1, rydeSyn x.1 (rydeVec x.2))
  n := m * r + r * n
  m := p
  d := 2
  enc x := rydeFlat x.2
  dec y w := (y.1, rydeUnflat w)
  cons y l := rydeCons F K m n r p y l
  cons_hom y l := rydeCons_hom F K m n r p y l
  Chal := Fin p → K
  coef ch := ch

/-- The value of a constraint at a witness over `F`: the syndrome defect of a row. -/
theorem rydeCons_eval (y : RYDEMat F m n p × (Fin p → F)) (w : Fin (m * r + r * n) → F)
    (l : Fin p) :
    MvPolynomial.eval
        (fun o : Option (Fin (m * r + r * n)) => o.elim 1 fun i => algebraMap F K (w i))
        (rydeCons F K m n r p y l) =
      algebraMap F K (rydeSyn y.1 (rydeVec (rydeUnflat w)) l - y.2 l) := by
  simp [rydeCons, rydeSyn, rydeVec, rydeUnflat, map_sum, Finset.mul_sum]

variable [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

/-- The constraint values of the relation at a witness over `F`. -/
theorem ryde_resid (gen : PMF (RYDEMat F m n p × RYDEWit F m n r))
    (y : (rydeRel F K m n r p gen).Y) (w : Fin (m * r + r * n) → F) (l : Fin p) :
    (rydeRel F K m n r p gen).resid y (fun i => algebraMap F K (w i)) l =
      algebraMap F K (rydeSyn y.1 (rydeVec (rydeUnflat w)) l - y.2 l) :=
  rydeCons_eval F K m n r p y w l

/-- The rank syndrome decoding relation is complete. -/
theorem ryde_complete (gen : PMF (RYDEMat F m n p × RYDEWit F m n r)) :
    (rydeRel F K m n r p gen).Complete := by
  intro x
  funext l
  refine (ryde_resid F K m n r p gen ((rydeRel F K m n r p gen).stmt x) (rydeFlat x.2)
    l).trans ?_
  simp [rydeRel]

/-- The rank syndrome decoding relation is arithmetically sound. -/
theorem ryde_arithSound (gen : PMF (RYDEMat F m n p × RYDEWit F m n r)) :
    (rydeRel F K m n r p gen).ArithSound := by
  intro y w h
  refine Prod.ext rfl (funext fun l => ?_)
  have h1 := (ryde_resid F K m n r p gen y w l).symm.trans (congrFun h l)
  exact sub_eq_zero.mp ((FaithfulSMul.algebraMap_injective F K) (h1.trans (map_zero _).symm))

/-- A uniform vector of `K^p` batches the constraints with error `1/|K|`. -/
theorem ryde_batchErr (gen : PMF (RYDEMat F m n p × RYDEWit F m n r)) :
    (rydeRel F K m n r p gen).BatchErr (Fintype.card K : ℝ≥0∞)⁻¹ := by
  intro v hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have := hyperplane_le' (𝔽 := K) v 0 j hj
  rw [one_div] at this
  exact this

end RYDE

end CatCrypt.Crypto.FiatShamirROM.MPCitH
