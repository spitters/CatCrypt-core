/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHPoly

/-!
# The permuted kernel relation of PERK as a polynomial relation

The inverse permuted kernel relation of PERK v2 as a polynomial relation `PolyRel` for the
VOLE-in-the-head and TCitH lines. Coordinates are digit strings `ι = Fin D → Fin b`, so the
vectors have length `b ^ D`. The public data are a matrix `H : 𝔽^ι → 𝔽^r` and vectors
`x_1, …, x_t ∈ 𝔽^ι`; a preimage is a permutation `π` of `ι` and its image is
`(H π[x_s])_s` with `π[x]_i = x_{π⁻¹ i}`.

The witness encodes `σ = π⁻¹` by elementary vectors: for each coordinate `i` and digit
position `u` the vector `e_{i,u} ∈ 𝔽^b` is the indicator of the digit `σ(i)_u`. The entry
`(i, k)` of the permutation matrix is then the product `∏_u e_{i,u}[k_u]`, of degree `D`.
The constraints are

* `e_{i,u}[c] · e_{i,u}[c'] = δ_{c c'} e_{i,u}[c]` (degree 2),
* `Σ_c e_{i,u}[c] = 1` (degree 1),
* `Σ_i ∏_u e_{i,u}[k_u] = 1` for every `k`, so that `σ` is onto (degree `D`),
* `Σ_i H_{l i} Σ_k x_s[k] ∏_u e_{i,u}[k_u] = y_{s l}` (degree `D`),

homogenised to the common degree `max 2 D`, and a uniform vector of `K^m` batches them.

Simplifications against the specification of PERK v2: the length of the vectors is a power
`b ^ D` of the size `b` of the elementary vectors (the parameter sets of the specification
use `b ∈ {2, 4}` with a vector length that is not a power of `b`); the constraints are the
plain modelling above, and the specification's arrangement of the elementary vectors and its
degree-3 and degree-4 constraint system are not reproduced; the batching challenge is a
uniform vector of `K^m`, while the specification derives it from a hash.

## Main definitions

* `perkMap` — the map `(H, x, π) ↦ (H, x, (H π[x_s])_s)`
* `perkRel` — the relation as a `PolyRel`

## Main statements

* `perk_complete`, `perk_arithSound`, `perk_batchErr` — completeness, arithmetic soundness
  and batching error `1/|K|`

## References

* N. Aaraj, S. Bettaieb, L. Bidoux, A. Budroni, V. Dyseryn, A. Esser, T. Feneuil, P. Gaborit,
  M. Kulkarni, V. Mateu, M. Palumbi, L. Perin, M. Rivain, J.-P. Tillich, K. Xagawa,
  *PERK specifications*, NIST additional signatures, round 2.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open scoped ENNReal

section PERK

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] {D b r t : ℕ}

/-- Coordinates: digit strings of length `D` over `Fin b`. -/
abbrev PerkIdx (D b : ℕ) := Fin D → Fin b

/-- Witness positions: a coordinate, a digit position and a digit. -/
abbrev PerkPos (D b : ℕ) := PerkIdx D b × Fin D × Fin b

/-- Constraint labels: products of two entries of an elementary vector, sums of an
elementary vector, column sums of the permutation matrix and the kernel equations. -/
abbrev PerkLab (D b r t : ℕ) :=
  (PerkIdx D b × Fin D × Fin b × Fin b) ⊕ (PerkIdx D b × Fin D) ⊕ PerkIdx D b ⊕ (Fin t × Fin r)

/-- Public data: the matrix `H` and the vectors `x_s`. -/
abbrev PerkPub (F : Type) (D b r t : ℕ) := (Fin r → PerkIdx D b → F) × (Fin t → PerkIdx D b → F)

/-- The map `(H, x, π) ↦ (H, x, (H π[x_s])_s)` with `π[x]_i = x_{π⁻¹ i}`. -/
def perkMap (z : PerkPub F D b r t × Equiv.Perm (PerkIdx D b)) :
    PerkPub F D b r t × (Fin t → Fin r → F) :=
  (z.1, fun s l => ∑ i, z.1.1 l i * z.1.2 s (z.2.symm i))

/-- The values of the constraints at a witness `w` over `F`. -/
def perkVal (y : PerkPub F D b r t × (Fin t → Fin r → F)) (w : PerkPos D b → F) :
    PerkLab D b r t → F
  | .inl (i, u, c, c') => w (i, u, c) * w (i, u, c') - if c = c' then w (i, u, c) else 0
  | .inr (.inl (i, u)) => ∑ c, w (i, u, c) - 1
  | .inr (.inr (.inl k)) => ∑ i, ∏ u, w (i, u, k u) - 1
  | .inr (.inr (.inr (s, l))) =>
      ∑ i, y.1.1 l i * ∑ k, y.1.2 s k * ∏ u, w (i, u, k u) - y.2 s l

/-- The variable of a witness position. -/
noncomputable def perkV (v : PerkPos D b) :
    MvPolynomial (Option (Fin (Fintype.card (PerkPos D b)))) K :=
  MvPolynomial.X (some (Fintype.equivFin _ v))

/-- The homogenising variable. -/
noncomputable def perkZ : MvPolynomial (Option (Fin (Fintype.card (PerkPos D b)))) K :=
  MvPolynomial.X none

/-- The common degree of the homogenised constraints. -/
def perkDeg (D : ℕ) : ℕ := max 2 D

/-- The homogenised constraints. -/
noncomputable def perkPoly (y : PerkPub F D b r t × (Fin t → Fin r → F)) :
    PerkLab D b r t → MvPolynomial (Option (Fin (Fintype.card (PerkPos D b)))) K
  | .inl (i, u, c, c') =>
      (perkV K (i, u, c) * perkV K (i, u, c') -
        if c = c' then perkV K (i, u, c) * perkZ K else 0) * perkZ K ^ (perkDeg D - 2)
  | .inr (.inl (i, u)) =>
      (∑ c, perkV K (i, u, c) - perkZ K) * perkZ K ^ (perkDeg D - 1)
  | .inr (.inr (.inl k)) =>
      (∑ i, ∏ u, perkV K (i, u, k u) - perkZ K ^ D) * perkZ K ^ (perkDeg D - D)
  | .inr (.inr (.inr (s, l))) =>
      (∑ i, MvPolynomial.C (algebraMap F K (y.1.1 l i)) *
          ∑ k, MvPolynomial.C (algebraMap F K (y.1.2 s k)) * ∏ u, perkV K (i, u, k u) -
        MvPolynomial.C (algebraMap F K (y.2 s l)) * perkZ K ^ D) * perkZ K ^ (perkDeg D - D)

/-- Padding a homogeneous polynomial of degree `k ≤ d` by the homogenising variable. -/
theorem perk_pad {p : MvPolynomial (Option (Fin (Fintype.card (PerkPos D b)))) K} {k d : ℕ}
    (hp : p.IsHomogeneous k) (hk : k ≤ d) : (p * perkZ K ^ (d - k)).IsHomogeneous d := by
  have h := hp.mul (MvPolynomial.isHomogeneous_X_pow (R := K) none (d - k))
  rwa [Nat.add_sub_cancel' hk] at h

/-- A product of `D` witness variables is homogeneous of degree `D`. -/
theorem perk_prod_hom (f : Fin D → PerkPos D b) :
    (∏ u, perkV K (f u)).IsHomogeneous D := by
  simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin D))
    (fun u => perkV K (f u)) (fun _ => 1) (fun u _ => MvPolynomial.isHomogeneous_X K _)

/-- The homogenised constraints are homogeneous of degree `max 2 D`. -/
theorem perkPoly_hom (y : PerkPub F D b r t × (Fin t → Fin r → F)) (c : PerkLab D b r t) :
    (perkPoly K y c).IsHomogeneous (perkDeg D) := by
  have hX : ∀ v : PerkPos D b, (perkV K v).IsHomogeneous 1 :=
    fun v => MvPolynomial.isHomogeneous_X K _
  have hZ : (perkZ (D := D) (b := b) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K _
  have h2 : 2 ≤ perkDeg D := le_max_left _ _
  have hD : D ≤ perkDeg D := le_max_right _ _
  rcases c with ⟨i, u, c, c'⟩ | ⟨i, u⟩ | k | ⟨s, l⟩
  · refine perk_pad K (MvPolynomial.IsHomogeneous.sub ((hX _).mul (hX _)) ?_) h2
    split_ifs
    · exact (hX _).mul hZ
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact perk_pad K (MvPolynomial.IsHomogeneous.sub
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => hX _) hZ) (by omega)
  · exact perk_pad K (MvPolynomial.IsHomogeneous.sub
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => perk_prod_hom K _)
      (MvPolynomial.isHomogeneous_X_pow _ _)) hD
  · refine perk_pad K (MvPolynomial.IsHomogeneous.sub
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_)
      ((MvPolynomial.isHomogeneous_X_pow _ _).C_mul _)) hD
    exact (MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => (perk_prod_hom K _).C_mul _).C_mul _

/-- The constraints evaluated at the point with homogenising coordinate `1` and witness
coordinates in the image of `F` are the images of the constraint values. -/
theorem perkPoly_eval (y : PerkPub F D b r t × (Fin t → Fin r → F)) (w : PerkPos D b → F)
    (c : PerkLab D b r t) :
    MvPolynomial.eval (fun o : Option (Fin (Fintype.card (PerkPos D b))) =>
        o.elim 1 fun j => algebraMap F K (w ((Fintype.equivFin _).symm j))) (perkPoly K y c) =
      algebraMap F K (perkVal y w c) := by
  rcases c with ⟨i, u, c, c'⟩ | ⟨i, u⟩ | k | ⟨s, l⟩ <;>
    simp [perkPoly, perkVal, perkV, perkZ, map_sum, map_prod, apply_ite (algebraMap F K),
      apply_ite (MvPolynomial.eval _)]

variable [NeZero b]

open Classical in
/-- The digit string read off a witness: at each digit position the digit whose entry is
`1`. -/
noncomputable def perkDigits (w : PerkPos D b → F) (i : PerkIdx D b) : PerkIdx D b :=
  fun u => if h : ∃ c, w (i, u, c) = 1 then h.choose else 0

open Classical in
/-- The permutation read off a witness: the inverse of its digit map when that map is a
bijection, else the identity. -/
noncomputable def perkDecPerm (w : PerkPos D b → F) : Equiv.Perm (PerkIdx D b) :=
  if h : Function.Bijective (perkDigits w) then (Equiv.ofBijective _ h).symm else 1

variable [Fintype K] [DecidableEq K]

variable (F D b r t) in
/-- **The permuted kernel relation of PERK** as a polynomial relation of degree `max 2 D`,
batched by a uniform vector of `K^m`. -/
noncomputable def perkRel (gen : PMF (PerkPub F D b r t × Equiv.Perm (PerkIdx D b))) :
    PolyRel F K where
  X := PerkPub F D b r t × Equiv.Perm (PerkIdx D b)
  Y := PerkPub F D b r t × (Fin t → Fin r → F)
  neX := ⟨((fun _ _ => 0, fun _ _ => 0), 1)⟩
  decY := Classical.decEq _
  gen := gen
  stmt := perkMap
  n := Fintype.card (PerkPos D b)
  m := Fintype.card (PerkLab D b r t)
  d := perkDeg D
  enc z j := if (z.2.symm ((Fintype.equivFin _).symm j).1) ((Fintype.equivFin _).symm j).2.1 =
      ((Fintype.equivFin _).symm j).2.2 then 1 else 0
  dec y w := (y.1, perkDecPerm fun v => w (Fintype.equivFin _ v))
  cons y l := perkPoly K y ((Fintype.equivFin _).symm l)
  cons_hom y _ := perkPoly_hom K y _
  Chal := Fin (Fintype.card (PerkLab D b r t)) → K
  coef ch := ch

/-- The constraint values of the relation at a witness over `F` are the images of
`perkVal`. -/
theorem perk_resid (gen : PMF (PerkPub F D b r t × Equiv.Perm (PerkIdx D b)))
    (y : (perkRel F K D b r t gen).Y) (w : Fin (perkRel F K D b r t gen).n → F)
    (l : Fin (perkRel F K D b r t gen).m) :
    (perkRel F K D b r t gen).resid y (fun i => algebraMap F K (w i)) l =
      algebraMap F K (perkVal y (fun v => w (Fintype.equivFin _ v))
        ((Fintype.equivFin _).symm l)) := by
  change MvPolynomial.eval (PolyRel.homPt (perkRel F K D b r t gen) (1 : K)
    (fun i => algebraMap F K (w i))) (perkPoly K y _) = _
  rw [← perkPoly_eval K y]
  congr
  funext j
  grind

omit [Fintype K] [DecidableEq K] [NeZero b] in
/-- A vector whose entries satisfy `w_c w_{c'} = δ_{c c'} w_c` and sum to `1` is the
indicator of each entry equal to `1`. -/
theorem perk_digit_unique (w : Fin b → F)
    (hp : ∀ c c', w c * w c' - (if c = c' then w c else 0) = 0) :
    ∀ c, w c = 1 → ∀ c', w c' = if c' = c then 1 else 0 := by
  intro c hc c'
  by_cases h : c' = c
  · simp [h, hc]
  · have h1 := hp c c'
    simp [hc, Ne.symm h] at h1
    simp [h, h1]

omit [Fintype K] [DecidableEq K] [NeZero b] in
/-- Such a vector has an entry equal to `1`. -/
theorem perk_digit_exists (w : Fin b → F)
    (hp : ∀ c c', w c * w c' - (if c = c' then w c else 0) = 0) (hs : ∑ c, w c - 1 = 0) :
    ∃ c, w c = 1 := by
  by_contra hne
  push Not at hne
  have h0 : ∀ c, w c = 0 := by
    grind
  simp [h0] at hs

omit [Fintype K] [DecidableEq K] [NeZero b] in
/-- A product of digit indicators is the indicator of the digit string. -/
theorem perk_prod_ind (a k : PerkIdx D b) :
    ∏ u, (if a u = k u then (1 : F) else 0) = if a = k then 1 else 0 := by
  rw [Finset.prod_boole]
  simp [funext_iff]

omit [Fintype K] [DecidableEq K] [NeZero b] in
/-- The constraint values vanish at the encoding of a permutation. -/
theorem perkVal_enc (z : PerkPub F D b r t × Equiv.Perm (PerkIdx D b)) (c : PerkLab D b r t) :
    perkVal (perkMap z) (fun v => if z.2.symm v.1 v.2.1 = v.2.2 then 1 else 0) c = 0 := by
  rcases c with ⟨i, u, c, c'⟩ | ⟨i, u⟩ | k | ⟨s, l⟩
  · simp only [perkVal]
    split_ifs <;> simp_all
  · simp [perkVal]
  · simp only [perkVal, perk_prod_ind]
    simp [Equiv.symm_apply_eq]
  · simp only [perkVal, perk_prod_ind, perkMap]
    simp [mul_ite]

/-- The relation is complete. -/
theorem perk_complete (gen : PMF (PerkPub F D b r t × Equiv.Perm (PerkIdx D b))) :
    (perkRel F K D b r t gen).Complete := by
  intro x
  funext l
  rw [perk_resid]
  have h := perkVal_enc x ((Fintype.equivFin _).symm l)
  simp only [Pi.zero_apply]
  convert congrArg (algebraMap F K) h using 2
  · simp [perkRel]
  · simp

/-- The relation is arithmetically sound. -/
theorem perk_arithSound (gen : PMF (PerkPub F D b r t × Equiv.Perm (PerkIdx D b))) :
    (perkRel F K D b r t gen).ArithSound := by
  intro y w h
  set w' : PerkPos D b → F := fun v => w (Fintype.equivFin _ v) with hw'
  have hv : ∀ c, perkVal y w' c = 0 := by
    intro c
    have h1 := (perk_resid K gen y w (Fintype.equivFin _ c)).symm.trans
      (congrFun h (Fintype.equivFin _ c))
    simp only [Equiv.symm_apply_apply] at h1
    exact (FaithfulSMul.algebraMap_injective F K) (h1.trans (map_zero _).symm)
  have hdig : ∀ i u c, w' (i, u, c) = if perkDigits w' i u = c then 1 else 0 := by
    intro i u c
    have hp := fun c c' => hv (.inl (i, u, c, c'))
    have hs := hv (.inr (.inl (i, u)))
    have hex := perk_digit_exists (fun c => w' (i, u, c)) hp hs
    have hd : perkDigits w' i u = hex.choose := by simp [perkDigits, hex]
    have h2 := perk_digit_unique (fun c => w' (i, u, c)) hp _ hex.choose_spec c
    rw [hd]
    simpa [eq_comm] using h2
  have hprod : ∀ i k, ∏ u, w' (i, u, k u) = if perkDigits w' i = k then 1 else 0 := by
    intro i k
    simp only [hdig]
    exact perk_prod_ind _ _
  have hsurj : Function.Surjective (perkDigits w') := by
    intro k
    have h1 := hv (.inr (.inr (.inl k)))
    simp only [perkVal, hprod] at h1
    by_contra hne
    push Not at hne
    simp [hne] at h1
  have hbij : Function.Bijective (perkDigits w') :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hπ : (perkDecPerm w').symm = Equiv.ofBijective _ hbij := by
    simp only [perkDecPerm, hbij, dite_true, Equiv.symm_symm]
  change perkMap (y.1, perkDecPerm w') = y
  refine Prod.ext rfl (funext fun s => funext fun l => ?_)
  have h1 := hv (.inr (.inr (.inr (s, l))))
  simp only [perkVal, hprod, mul_ite, mul_one, mul_zero] at h1
  simp only [perkMap, hπ, Equiv.ofBijective_apply]
  simpa [sub_eq_zero] using h1

/-- A uniform `κ ∈ 𝔽ᵗ` lies on a hyperplane `Σ_j κ_j a_j = c`, `a_{j₀} ≠ 0`, with
probability at most `1/|𝔽|`. -/
private theorem perk_hyperplane_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] {q : ℕ} (a : Fin q → 𝔽)
    (c : 𝔽) (j₀ : Fin q) (ha : a j₀ ≠ 0) :
    (PMF.uniformFintype (Fin q → 𝔽)).toOuterMeasure {κ | ∑ j, κ j * a j = c} ≤
      1 / Fintype.card 𝔽 := by
  classical
  let S : Finset (Fin q → 𝔽) := Finset.univ.filter fun κ => ∑ j, κ j * a j = c
  have hf : ∀ (κ : Fin q → 𝔽) (z : 𝔽),
      ∑ j, (κ + Pi.single j₀ z : Fin q → 𝔽) j * a j = ∑ j, κ j * a j + z * a j₀ := by
    intro κ z
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]
  have hinj : Function.Injective fun p : S × 𝔽 => (p.1 : Fin q → 𝔽) + Pi.single j₀ p.2 := by
    rintro ⟨⟨κ₁, h₁⟩, z₁⟩ ⟨⟨κ₂, h₂⟩, z₂⟩ he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hs := congrArg (fun κ => ∑ j, κ j * a j) he
    simp only [hf, h₁, h₂, add_right_inj] at hs
    have hz : z₁ = z₂ := mul_right_cancel₀ ha hs
    subst hz
    simp only [add_left_inj] at he
    subst he
    rfl
  have hcard : S.card * Fintype.card 𝔽 ≤ Fintype.card (Fin q → 𝔽) := by
    simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hS : {κ | ∑ j, κ j * a j = c} = (S : Set (Fin q → 𝔽)) := by
    ext κ
    simp [S]
  rw [hS, PMF.toOuterMeasure_uniformFintype_apply]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast hcard

/-- A uniform vector of `K^m` batches with error `1/|K|`. -/
theorem perk_batchErr (gen : PMF (PerkPub F D b r t × Equiv.Perm (PerkIdx D b))) :
    (perkRel F K D b r t gen).BatchErr (Fintype.card K : ℝ≥0∞)⁻¹ := by
  intro v hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have := perk_hyperplane_le (𝔽 := K) v 0 j hj
  rw [one_div] at this
  exact this

end PERK

end CatCrypt.Crypto.FiatShamirROM.MPCitH
