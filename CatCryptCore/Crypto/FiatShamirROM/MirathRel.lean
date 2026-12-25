/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHPoly

/-!
# The MinRank relation of Mirath as a polynomial relation

Mirath proves knowledge of a solution of a MinRank instance: matrices `M_0, M_1, …, M_k` of
size `m × n` over `F` and coefficients `α ∈ F^k` such that `E = M_0 + Σ_i α_i M_i` has rank at
most `r`. As in the Mirath specification the rank condition is expressed by a factorisation
`E = S · [I_r | C]` with `S ∈ F^{m×r}` and `C ∈ F^{r×(n-r)}`; the columns of an `m × n`
matrix are indexed by `Fin r ⊕ Fin c` with `n = r + c`. The witness is `(α, S, C)` and the
constraints are, for every row `a`,

* `E_{a,j} - S_{a,j} = 0` for the first `r` columns `j` (degree 1),
* `E_{a,b} - Σ_j S_{a,j} C_{j,b} = 0` for the last `c` columns `b` (degree 2),

homogenised to degree 2 and batched by a uniform vector of `K^{m(r+c)}`. A preimage is a
tuple `(M_1, …, M_k, α, S, C)` and its image is `(M_1, …, M_k, S·[I_r | C] - Σ_i α_i M_i)`,
the instance with `M_0` determined as in the key generation of the specification. A witness
satisfying the constraints of `(M_1, …, M_k, M_0)` decodes to a preimage of exactly that
image, so `M_0 + Σ_i α_i M_i` has the factorisation and rank at most `r`; for an instance
whose affine span contains no matrix of rank at most `r` no witness satisfies the constraints.

Simplifications against the Mirath specification: the base field `F` is a parameter (the
specification takes `F_2` or `F_16`); the witness contains `S` explicitly, where the
specification reads `S` off the first `r` columns of `E` and keeps only `(α, C)`; the
columns that carry `[I_r | C]` are the first `r`; the matrices `M_i` are full matrices, not
reduced to a systematic form; the constraints are batched by one uniform vector of `K` over
all `m · n` constraints, while the specification derives its batching challenge from a hash.

## Main definitions

* `MirMats`, `MirInst`, `MirWit`, `mirProd`, `mirComb`, `mirMap` — instances, witnesses,
  the product `S · [I_r | C]`, the combination `Σ_i α_i M_i` and the map from preimages to
  instances
* `mirathRel` — the relation as a `PolyRel`

## Main statements

* `mirath_complete`, `mirath_arithSound`, `mirath_batchErr` — completeness, arithmetic
  soundness and batching error `1/|K|`

## References

* G. Adj, N. Aragon, S. Barbero, M. Bardet, E. Bellini, L. Bidoux, J. Chi-Domínguez,
  V. Dyseryn, A. Esser, T. Feneuil, P. Gaborit, R. Neveu, M. Rivain, L. Rivera-Zamarripa,
  C. Sanna, J.-P. Tillich, J. Verbel, F. Zweydinger, *Mirath: specification document*,
  NIST additional signatures, round 2.
* G. Adj, L. Rivera-Zamarripa, J. Verbel, E. Bellini, S. Barbero, A. Esser, C. Sanna,
  F. Zweydinger, *MiRitH: efficient post-quantum signatures from MinRank in the head*,
  IACR TCHES 2024(2).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open scoped ENNReal

section Mirath

variable (F K : Type) [Field F] [Field K] [Algebra F K] (k m r c : ℕ)

/-- The matrices `M_1, …, M_k` of size `m × (r + c)`. -/
abbrev MirMats := Fin k → Fin m → (Fin r ⊕ Fin c) → F

/-- An instance: the matrices `M_1, …, M_k` and `M_0`. -/
abbrev MirInst := MirMats F k m r c × (Fin m → (Fin r ⊕ Fin c) → F)

/-- A witness: the coefficients `α`, the matrix `S ∈ F^{m×r}` and `C ∈ F^{r×c}`. -/
abbrev MirWit := (Fin k → F) × (Fin m → Fin r → F) × (Fin r → Fin c → F)

variable {F k m r c}

/-- The product `S · [I_r | C]`. -/
def mirProd (S : Fin m → Fin r → F) (C : Fin r → Fin c → F) : Fin m → (Fin r ⊕ Fin c) → F :=
  fun a => Sum.elim (fun j => S a j) (fun b => ∑ j, S a j * C j b)

/-- The combination `Σ_i α_i M_i`. -/
def mirComb (Ms : MirMats F k m r c) (α : Fin k → F) : Fin m → (Fin r ⊕ Fin c) → F :=
  fun a col => ∑ i, Ms i a col * α i

/-- The map `(M_1, …, M_k, α, S, C) ↦ (M_1, …, M_k, S·[I_r | C] - Σ_i α_i M_i)`. -/
def mirMap (x : MirMats F k m r c × MirWit F k m r c) : MirInst F k m r c :=
  (x.1, fun a col => mirProd x.2.2.1 x.2.2.2 a col - mirComb x.1 x.2.1 a col)

variable (k m r c) in
/-- The witness positions: the coefficients, the entries of `S`, the entries of `C`. -/
def mirIdx : Fin k ⊕ (Fin m × Fin r) ⊕ (Fin r × Fin c) ≃ Fin (k + (m * r + r * c)) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

variable (m r c) in
/-- The constraint labels: a row and a column. -/
def mirLab : Fin m × (Fin r ⊕ Fin c) ≃ Fin (m * (r + c)) :=
  (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv

/-- The flat witness of a witness. -/
def mirFlat (u : MirWit F k m r c) : Fin (k + (m * r + r * c)) → F := fun i =>
  Sum.elim u.1 (Sum.elim (fun p => u.2.1 p.1 p.2) (fun p => u.2.2 p.1 p.2))
    ((mirIdx k m r c).symm i)

/-- The witness of a flat witness. -/
def mirUnflat (w : Fin (k + (m * r + r * c)) → F) : MirWit F k m r c :=
  (fun i => w (mirIdx k m r c (Sum.inl i)),
    fun a j => w (mirIdx k m r c (Sum.inr (Sum.inl (a, j)))),
    fun j b => w (mirIdx k m r c (Sum.inr (Sum.inr (j, b)))))

omit [Field F] in
/-- Reading a flat witness back inverts flattening. -/
@[simp, grind =]
theorem mirUnflat_flat (u : MirWit F k m r c) : mirUnflat (mirFlat u) = u := by
  simp [mirUnflat, mirFlat]

variable (F k m r c)

/-- The constraints at an instance `(M_1, …, M_k, M_0)`: the entries of
`M_0 + Σ_i α_i M_i - S·[I_r | C]`, homogenised to degree 2. -/
noncomputable def mirCons (y : MirInst F k m r c) (l : Fin m × (Fin r ⊕ Fin c)) :
    MvPolynomial (Option (Fin (k + (m * r + r * c)))) K :=
  MvPolynomial.C (algebraMap F K (y.2 l.1 l.2)) * MvPolynomial.X none ^ 2 +
    (∑ i, MvPolynomial.C (algebraMap F K (y.1 i l.1 l.2)) *
      (MvPolynomial.X (some (mirIdx k m r c (Sum.inl i))) * MvPolynomial.X none)) -
    Sum.elim
      (fun j => MvPolynomial.X (some (mirIdx k m r c (Sum.inr (Sum.inl (l.1, j))))) *
        MvPolynomial.X none)
      (fun b => ∑ j, MvPolynomial.X (some (mirIdx k m r c (Sum.inr (Sum.inl (l.1, j))))) *
        MvPolynomial.X (some (mirIdx k m r c (Sum.inr (Sum.inr (j, b)))))) l.2

/-- The constraints are homogeneous of degree 2. -/
theorem mirCons_hom (y : MirInst F k m r c) (l : Fin m × (Fin r ⊕ Fin c)) :
    (mirCons F K k m r c y l).IsHomogeneous 2 := by
  have hXX : ∀ o o' : Option (Fin (k + (m * r + r * c))),
      (MvPolynomial.X o * MvPolynomial.X o' :
        MvPolynomial (Option (Fin (k + (m * r + r * c)))) K).IsHomogeneous 2 := fun o o' =>
    (MvPolynomial.isHomogeneous_X K o).mul (MvPolynomial.isHomogeneous_X K o')
  refine ((MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (hXX _ _).C_mul _)).sub ?_
  rcases l with ⟨a, j | b⟩
  · exact hXX _ _
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => hXX _ _

/-- The MinRank relation `(M_1, …, M_k, α, S, C) ↦ (M_1, …, M_k, S·[I_r | C] - Σ_i α_i M_i)`
as a polynomial relation of degree 2, batched by a uniform vector of `K^{m(r+c)}`. -/
noncomputable def mirathRel [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    (gen : PMF (MirMats F k m r c × MirWit F k m r c)) : PolyRel F K where
  X := MirMats F k m r c × MirWit F k m r c
  Y := MirInst F k m r c
  neX := ⟨(fun _ _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0)⟩
  decY := Classical.decEq _
  gen := gen
  stmt := mirMap
  n := k + (m * r + r * c)
  m := m * (r + c)
  d := 2
  enc x := mirFlat x.2
  dec y w := (y.1, mirUnflat w)
  cons y l := mirCons F K k m r c y ((mirLab m r c).symm l)
  cons_hom y _ := mirCons_hom F K k m r c y _
  Chal := Fin (m * (r + c)) → K
  coef ch := ch

/-- The value of a constraint at a witness over `F`: the entry of
`M_0 + Σ_i α_i M_i - S·[I_r | C]`. -/
theorem mirCons_eval (y : MirInst F k m r c) (w : Fin (k + (m * r + r * c)) → F)
    (l : Fin m × (Fin r ⊕ Fin c)) :
    MvPolynomial.eval
        (fun o : Option (Fin (k + (m * r + r * c))) => o.elim 1 fun i => algebraMap F K (w i))
        (mirCons F K k m r c y l) =
      algebraMap F K (y.2 l.1 l.2 + mirComb y.1 (mirUnflat w).1 l.1 l.2 -
        mirProd (mirUnflat w).2.1 (mirUnflat w).2.2 l.1 l.2) := by
  rcases l with ⟨a, j | b⟩ <;> simp [mirCons, mirComb, mirProd, mirUnflat, map_sum]

variable [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

/-- The constraint values of the relation at a witness over `F`. -/
theorem mirath_resid (gen : PMF (MirMats F k m r c × MirWit F k m r c))
    (y : (mirathRel F K k m r c gen).Y) (w : Fin (k + (m * r + r * c)) → F)
    (l : Fin (m * (r + c))) :
    (mirathRel F K k m r c gen).resid y (fun i => algebraMap F K (w i)) l =
      algebraMap F K (y.2 ((mirLab m r c).symm l).1 ((mirLab m r c).symm l).2 +
        mirComb y.1 (mirUnflat w).1 ((mirLab m r c).symm l).1 ((mirLab m r c).symm l).2 -
        mirProd (mirUnflat w).2.1 (mirUnflat w).2.2 ((mirLab m r c).symm l).1
          ((mirLab m r c).symm l).2) :=
  mirCons_eval F K k m r c y w _

/-- The relation is complete. -/
theorem mirath_complete (gen : PMF (MirMats F k m r c × MirWit F k m r c)) :
    (mirathRel F K k m r c gen).Complete := by
  intro x
  funext l
  refine (mirath_resid F K k m r c gen ((mirathRel F K k m r c gen).stmt x) (mirFlat x.2)
    l).trans ?_
  simp [mirathRel, mirMap]

/-- The relation is arithmetically sound. -/
theorem mirath_arithSound (gen : PMF (MirMats F k m r c × MirWit F k m r c)) :
    (mirathRel F K k m r c gen).ArithSound := by
  intro y w h
  have hz : ∀ (a : Fin m) (col : Fin r ⊕ Fin c), y.2 a col + mirComb y.1 (mirUnflat w).1 a col -
      mirProd (mirUnflat w).2.1 (mirUnflat w).2.2 a col = 0 := by
    intro a col
    have h1 := (mirath_resid F K k m r c gen y w (mirLab m r c (a, col))).symm.trans
      (congrFun h (mirLab m r c (a, col)))
    rw [Equiv.symm_apply_apply] at h1
    exact (FaithfulSMul.algebraMap_injective F K) (h1.trans (map_zero _).symm)
  refine Prod.ext rfl (funext fun a => funext fun col => ?_)
  have := hz a col
  change mirProd (mirUnflat w).2.1 (mirUnflat w).2.2 a col - mirComb y.1 (mirUnflat w).1 a col =
    y.2 a col
  linear_combination -this

/-- A uniform vector of `K^{m(r+c)}` batches the constraints with error `1/|K|`. -/
theorem mirath_batchErr (gen : PMF (MirMats F k m r c × MirWit F k m r c)) :
    (mirathRel F K k m r c gen).BatchErr (Fintype.card K : ℝ≥0∞)⁻¹ := by
  intro v hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have := hyperplane_le' (𝔽 := K) v 0 j hj
  rw [one_div] at this
  exact this

end Mirath

end CatCrypt.Crypto.FiatShamirROM.MPCitH
