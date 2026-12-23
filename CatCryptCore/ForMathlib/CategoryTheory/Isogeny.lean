/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The algebra of isogenies in a preadditive category

Isogenies, dual isogenies, degrees, Hermitian forms and Kani's lemma, stated for a preadditive
category `C`. The geometry enters as structure: `DualStructure C` is a contravariant additive
involution that is the identity on objects (the dual isogeny on elliptic curves, the Rosati
adjoint on principally polarised abelian varieties), and `DegreeStructure C` adds a degree with
`f ≫ dual f = deg f • 𝟙` on torsion-free Hom groups.

## Main definitions

* `IsogenyCat.IsIsogeny`: a morphism with an inverse up to a nonzero natural number.
* `IsogenyCat.DualStructure`, `IsogenyCat.DegreeStructure`: the dual and the degree.
* `IsogenyCat.IsIsogenyOfDegree`: a polarised `n`-isogeny.
* `IsogenyCat.homForm`: the form `(f, g) ↦ dual g ≫ f` on `Hom(X, E)` with values in `End E`.
* `IsogenyCat.IsogenyDiamond`, `IsogenyCat.kaniMap`, `IsogenyCat.kaniDual`: a commuting square
  of isogenies and its morphism `A ⊞ B' ⟶ B ⊞ A'`.

## Main results

* `IsogenyCat.IsIsogeny.comp`, `IsogenyCat.IsIsogenyOfDegree.comp`: isogenies compose.
* `IsogenyCat.deg_dual`, `IsogenyCat.deg_comp`: the dual has the same degree, and the degree
  is multiplicative.
* `IsogenyCat.deg_add_add_deg_sub`: the parallelogram law for the degree.
* `IsogenyCat.eq_zero_or_eq_zero_of_comp_eq_zero`: no zero divisors.
* `IsogenyCat.IsIsogenyOfDegree.homForm_comp`: an `n`-isogeny is an `n`-similitude of the forms.
* `IsogenyCat.kani`: Kani's lemma, both composites of `kaniMap` and `kaniDual` are
  `(a + b) • 𝟙`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.4 and III.6.
* E. Kani, *The number of curves of genus two with elliptic differentials*, J. reine angew.
  Math. 485 (1997), §2.
* D. Robert, *On the efficient representation of isogenies*, ePrint 2024/1556, §2.

Search words: isogeny, dual isogeny, degree of an isogeny, Rosati involution, Kani's lemma,
isogeny diamond, parallelogram law.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.IsogenyCat

open CategoryTheory Limits Preadditive

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism of a preadditive category is an isogeny when it has an inverse up to a nonzero
natural number. In the category of abelian varieties these are the surjective homomorphisms
with finite kernel (Mumford, *Abelian Varieties*, §19). -/
def IsIsogeny {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (g : Y ⟶ X) (n : ℕ), n ≠ 0 ∧ f ≫ g = n • 𝟙 X ∧ g ≫ f = n • 𝟙 Y

/-- The identity is an isogeny. -/
theorem isIsogeny_id (X : C) : IsIsogeny (𝟙 X) :=
  ⟨𝟙 X, 1, by simp⟩

/-- Isogenies compose: the quasi-inverses compose in the opposite order and the integers
multiply. -/
theorem IsIsogeny.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIsogeny f)
    (hg : IsIsogeny g) : IsIsogeny (f ≫ g) := by
  obtain ⟨f', m, hm, hf1, hf2⟩ := hf
  obtain ⟨g', n, hn, hg1, hg2⟩ := hg
  refine ⟨g' ≫ f', n * m, Nat.mul_ne_zero hn hm, ?_, ?_⟩
  · calc (f ≫ g) ≫ g' ≫ f' = f ≫ (g ≫ g') ≫ f' := by simp only [Category.assoc]
      _ = (n * m) • 𝟙 X := by
        rw [hg1, nsmul_comp, Category.id_comp, comp_nsmul, hf1, smul_smul]
  · calc (g' ≫ f') ≫ f ≫ g = g' ≫ (f' ≫ f) ≫ g := by simp only [Category.assoc]
      _ = (n * m) • 𝟙 Z := by
        rw [hf2, nsmul_comp, Category.id_comp, comp_nsmul, hg2, smul_smul, mul_comm]

/-- The dual isogeny as structure on a preadditive category: a contravariant additive
involution that is the identity on objects. On elliptic curves it is the dual isogeny
(Silverman III.6.1, III.6.2); on principally polarised abelian varieties it is
`f ↦ λ_X⁻¹ ∘ f^∨ ∘ λ_Y`, the adjoint for the polarisations (the Rosati involution on `End`). -/
class DualStructure (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The dual of a morphism. -/
  dual : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  /-- The dual is an involution. -/
  dual_dual : ∀ {X Y : C} (f : X ⟶ Y), dual (dual f) = f
  /-- The dual reverses composition. -/
  dual_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dual (f ≫ g) = dual g ≫ dual f
  /-- The dual is additive. -/
  dual_add : ∀ {X Y : C} (f g : X ⟶ Y), dual (f + g) = dual f + dual g
  /-- The dual of an identity is the identity. -/
  dual_id : ∀ X : C, dual (𝟙 X) = 𝟙 X

export DualStructure (dual)

attribute [simp] DualStructure.dual_dual DualStructure.dual_comp DualStructure.dual_add
  DualStructure.dual_id

section Dual

variable [DualStructure C] {X Y : C}

/-- The dual of the zero morphism is zero. -/
@[simp]
theorem dual_zero : dual (0 : X ⟶ Y) = 0 := by
  simpa using DualStructure.dual_add (0 : X ⟶ Y) 0

/-- The dual as an additive map `Hom(X, Y) →+ Hom(Y, X)`. -/
def dualHom (X Y : C) : (X ⟶ Y) →+ (Y ⟶ X) where
  toFun := dual
  map_zero' := dual_zero
  map_add' := DualStructure.dual_add

/-- The dual commutes with negation. -/
@[simp]
theorem dual_neg (f : X ⟶ Y) : dual (-f) = -dual f :=
  map_neg (dualHom X Y) f

/-- The dual commutes with subtraction. -/
@[simp]
theorem dual_sub (f g : X ⟶ Y) : dual (f - g) = dual f - dual g :=
  map_sub (dualHom X Y) f g

/-- The dual commutes with multiplication by a natural number. -/
@[simp]
theorem dual_nsmul (n : ℕ) (f : X ⟶ Y) : dual (n • f) = n • dual f :=
  map_nsmul (dualHom X Y) n f

end Dual

/-- A polarised isogeny of degree `n` (an `n`-isogeny): `f ≫ dual f = n • 𝟙` and
`dual f ≫ f = n • 𝟙`. Anchor: Robert, ePrint 2024/1556, §2. -/
def IsIsogenyOfDegree [DualStructure C] (n : ℕ) {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≫ dual f = n • 𝟙 X ∧ dual f ≫ f = n • 𝟙 Y

/-- The composition of an `m`-isogeny and an `n`-isogeny is an `m * n`-isogeny. -/
theorem IsIsogenyOfDegree.comp [DualStructure C] {m n : ℕ} {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : IsIsogenyOfDegree m f) (hg : IsIsogenyOfDegree n g) :
    IsIsogenyOfDegree (m * n) (f ≫ g) := by
  constructor
  · calc (f ≫ g) ≫ dual (f ≫ g) = f ≫ (g ≫ dual g) ≫ dual f := by simp
      _ = (m * n) • 𝟙 X := by
        rw [hg.1, nsmul_comp, Category.id_comp, comp_nsmul, hf.1, smul_smul, mul_comm]
  · calc dual (f ≫ g) ≫ f ≫ g = dual g ≫ (dual f ≫ f) ≫ g := by simp
      _ = (m * n) • 𝟙 Z := by
        rw [hf.2, nsmul_comp, Category.id_comp, comp_nsmul, hg.2, smul_smul]

/-- An `n`-isogeny with `n ≠ 0` is an isogeny. -/
theorem IsIsogenyOfDegree.isIsogeny [DualStructure C] {n : ℕ} (hn : n ≠ 0) {X Y : C}
    {f : X ⟶ Y} (hf : IsIsogenyOfDegree n f) : IsIsogeny f :=
  ⟨dual f, n, hn, hf.1, hf.2⟩

/-- The degree as structure on a preadditive category with duals, as for elliptic curves:
`f ≫ dual f = deg f • 𝟙`, the degree vanishes at zero only, and the Hom groups have no torsion.
Anchor: Silverman III.6.2 and III.4.2(b). -/
class DegreeStructure (C : Type u) [Category.{v} C] [Preadditive C] extends
    DualStructure C where
  /-- The degree of a morphism, `0` at the zero morphism. -/
  deg : ∀ {X Y : C}, (X ⟶ Y) → ℕ
  /-- A morphism followed by its dual is multiplication by the degree. -/
  comp_dual : ∀ {X Y : C} (f : X ⟶ Y), f ≫ dual f = deg f • 𝟙 X
  /-- The degree vanishes exactly at the zero morphism. -/
  deg_eq_zero : ∀ {X Y : C} (f : X ⟶ Y), deg f = 0 ↔ f = 0
  /-- The Hom groups have no torsion. -/
  nsmul_injective : ∀ {X Y : C} (n : ℕ) (f : X ⟶ Y), n ≠ 0 → n • f = 0 → f = 0

export DegreeStructure (deg)

section Degree

variable [DegreeStructure C] {X Y Z : C}

/-- The zero morphism has degree zero. -/
@[simp]
theorem deg_zero : deg (0 : X ⟶ Y) = 0 :=
  (DegreeStructure.deg_eq_zero _).2 rfl

/-- Multiples of a nonzero morphism determine the multiplier. -/
theorem nsmul_left_cancel {f : X ⟶ Y} (hf : f ≠ 0) {m n : ℕ} (h : m • f = n • f) : m = n := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hk : k • f = 0 := by
    rw [add_nsmul] at h
    simpa using h
  by_contra hne
  exact hf (DegreeStructure.nsmul_injective k f (by omega) hk)

omit [DegreeStructure C] in
/-- Every morphism out of an object with zero identity is zero. -/
theorem eq_zero_of_id_eq_zero (hX : 𝟙 X = 0) (f : X ⟶ Y) : f = 0 := by
  rw [← Category.id_comp f, hX, zero_comp]

/-- The dual has the same degree: `f ≫ dual f ≫ f` is computed in two ways. -/
theorem deg_dual (f : X ⟶ Y) : deg (dual f) = deg f := by
  by_cases hf : f = 0
  · subst hf
    simp
  apply nsmul_left_cancel hf
  have h1 : f ≫ dual f ≫ f = deg f • f := by
    rw [← Category.assoc, DegreeStructure.comp_dual, nsmul_comp, Category.id_comp]
  have h2 : f ≫ dual f ≫ f = deg (dual f) • f := by
    have h := DegreeStructure.comp_dual (dual f)
    rw [DualStructure.dual_dual] at h
    rw [h, comp_nsmul, Category.comp_id]
  rw [← h1, ← h2]

/-- Every morphism is an isogeny of its degree. -/
theorem isIsogenyOfDegree_deg (f : X ⟶ Y) : IsIsogenyOfDegree (deg f) f := by
  refine ⟨DegreeStructure.comp_dual f, ?_⟩
  have h := DegreeStructure.comp_dual (dual f)
  rwa [DualStructure.dual_dual, deg_dual] at h

/-- The degree is multiplicative. Anchor: Silverman II.2.4(b). -/
theorem deg_comp (f : X ⟶ Y) (g : Y ⟶ Z) : deg (f ≫ g) = deg f * deg g := by
  by_cases hX : 𝟙 X = 0
  · rw [eq_zero_of_id_eq_zero hX (f ≫ g), eq_zero_of_id_eq_zero hX f]
    simp
  apply nsmul_left_cancel hX
  rw [← DegreeStructure.comp_dual, ← ((isIsogenyOfDegree_deg f).comp
    (isIsogenyOfDegree_deg g)).1]

/-- The parallelogram law: the degree is a quadratic form on `Hom(X, Y)`.
Anchor: Silverman III.6.3. -/
theorem deg_add_add_deg_sub (f g : X ⟶ Y) :
    deg (f + g) + deg (f - g) = 2 * deg f + 2 * deg g := by
  by_cases hX : 𝟙 X = 0
  · rw [eq_zero_of_id_eq_zero hX f, eq_zero_of_id_eq_zero hX g]
    simp
  apply nsmul_left_cancel hX
  have h : (f + g) ≫ dual (f + g) + (f - g) ≫ dual (f - g) =
      (2 * deg f + 2 * deg g) • 𝟙 X := by
    rw [DualStructure.dual_add, dual_sub]
    simp only [add_comp, comp_add, sub_comp, comp_sub, DegreeStructure.comp_dual]
    rw [two_mul, two_mul]
    simp only [add_nsmul]
    abel
  rw [← h, DegreeStructure.comp_dual, DegreeStructure.comp_dual, add_nsmul]

/-- A category with a degree has no zero divisors: a composition vanishes only when a factor
does. In particular `End X` is a domain. Anchor: Silverman III.4.2(c). -/
theorem eq_zero_or_eq_zero_of_comp_eq_zero (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    f = 0 ∨ g = 0 := by
  have hd := deg_comp f g
  rw [h, deg_zero] at hd
  exact (Nat.mul_eq_zero.1 hd.symm).imp (DegreeStructure.deg_eq_zero f).1
    (DegreeStructure.deg_eq_zero g).1

/-- A nonzero morphism is an isogeny. -/
theorem isIsogeny_of_ne_zero (f : X ⟶ Y) (hf : f ≠ 0) : IsIsogeny f :=
  (isIsogenyOfDegree_deg f).isIsogeny (fun h => hf ((DegreeStructure.deg_eq_zero f).1 h))

end Degree

/-! ## Hermitian forms and polarisations -/

section HomForm

variable [DualStructure C] {X Y : C}

/-- The form `(f, g) ↦ dual g ≫ f` on `Hom(X, E)` with values in `End E`. With the involution
`dual` on `End E` it is Hermitian (`dual_homForm`), and it is the form that the polarisation of
`X` induces on the module `Hom(X, E)`. Anchor: Kani, *Products of CM elliptic curves*, Collect.
Math. 62 (2011), §2. -/
def homForm (E : C) (f g : X ⟶ E) : E ⟶ E :=
  dual g ≫ f

/-- The form is Hermitian for the involution `dual`. -/
theorem dual_homForm (E : C) (f g : X ⟶ E) : dual (homForm E f g) = homForm E g f := by
  simp [homForm]

/-- An `n`-isogeny `φ : X ⟶ Y` induces an `n`-similitude `Hom(Y, E) → Hom(X, E)` of the
forms. -/
theorem IsIsogenyOfDegree.homForm_comp {n : ℕ} {φ : X ⟶ Y} (h : IsIsogenyOfDegree n φ)
    (E : C) (f g : Y ⟶ E) : homForm E (φ ≫ f) (φ ≫ g) = n • homForm E f g := by
  calc homForm E (φ ≫ f) (φ ≫ g) = dual g ≫ (dual φ ≫ φ) ≫ f := by simp [homForm]
    _ = n • homForm E f g := by
      rw [h.2, nsmul_comp, Category.id_comp, comp_nsmul]
      rfl

end HomForm

/-- For a category with a degree, the form at the diagonal is the degree. -/
theorem homForm_self [DegreeStructure C] {X : C} (E : C) (f : X ⟶ E) :
    homForm E f f = deg f • 𝟙 E :=
  (isIsogenyOfDegree_deg f).2

/-! ## Kani's lemma -/

section Kani

variable [DualStructure C] [HasBinaryBiproducts C] {A B A' B' : C}

/-- An isogeny diamond: a commuting square `f ≫ g' = g ≫ f'` in which `f`, `f'` are
`a`-isogenies and `g`, `g'` are `b`-isogenies. Anchor: Kani 1997, §2; Robert 2024/1556, §2. -/
structure IsogenyDiamond (a b : ℕ) (f : A ⟶ B) (g : A ⟶ A') (f' : A' ⟶ B') (g' : B ⟶ B') :
    Prop where
  /-- The square commutes. -/
  comm : f ≫ g' = g ≫ f'
  /-- The rotated square of duals commutes. In Kani's setting it follows from `comm` and the
  degrees when the Hom groups are torsion-free; it is a field so that the lemma holds in every
  preadditive category with a dual structure. -/
  comm_dual : dual f ≫ g = g' ≫ dual f'
  /-- `f` is an `a`-isogeny. -/
  isogeny_f : IsIsogenyOfDegree a f
  /-- `f'` is an `a`-isogeny. -/
  isogeny_f' : IsIsogenyOfDegree a f'
  /-- `g` is a `b`-isogeny. -/
  isogeny_g : IsIsogenyOfDegree b g
  /-- `g'` is a `b`-isogeny. -/
  isogeny_g' : IsIsogenyOfDegree b g'

/-- The morphism `A ⊞ B' ⟶ B ⊞ A'` of a diamond, with matrix `(f, dual g'; -g, dual f')`. -/
noncomputable def kaniMap (f : A ⟶ B) (g : A ⟶ A') (f' : A' ⟶ B') (g' : B ⟶ B') :
    A ⊞ B' ⟶ B ⊞ A' :=
  biprod.lift (biprod.desc f (dual g')) (biprod.desc (-g) (dual f'))

/-- The dual of `kaniMap` for the product polarisations, with matrix
`(dual f, -dual g; g', f')`. -/
noncomputable def kaniDual (f : A ⟶ B) (g : A ⟶ A') (f' : A' ⟶ B') (g' : B ⟶ B') :
    B ⊞ A' ⟶ A ⊞ B' :=
  biprod.lift (biprod.desc (dual f) (-dual g)) (biprod.desc g' f')

/-- **Kani's lemma.** The morphism of an isogeny diamond of degrees `a`, `b` is an
`(a + b)`-isogeny for the product polarisations. Anchor: Kani 1997, Thm 2.3; Robert 2024/1556,
§2 (the embedding lemma is its use with `a + b = 2 ^ e`). -/
theorem kani {a b : ℕ} {f : A ⟶ B} {g : A ⟶ A'} {f' : A' ⟶ B'} {g' : B ⟶ B'}
    (h : IsogenyDiamond a b f g f' g') :
    kaniMap f g f' g' ≫ kaniDual f g f' g' = (a + b) • 𝟙 (A ⊞ B') ∧
      kaniDual f g f' g' ≫ kaniMap f g f' g' = (a + b) • 𝟙 (B ⊞ A') := by
  have hc := h.comm
  have hd := h.comm_dual
  have hdc : dual g' ≫ dual f = dual f' ≫ dual g := by
    rw [← DualStructure.dual_comp, ← DualStructure.dual_comp, hc]
  have hdd : dual g ≫ f = f' ≫ dual g' := by
    simpa using congrArg dual hd
  constructor
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [kaniMap, kaniDual, hc, hdc, h.isogeny_f.1, h.isogeny_g.1, h.isogeny_f'.2,
        h.isogeny_g'.2, add_nsmul, add_comm, nsmul_comp, comp_nsmul]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [kaniMap, kaniDual, hd, hdd, h.isogeny_f.2, h.isogeny_g'.1, h.isogeny_g.2,
        h.isogeny_f'.1, add_nsmul, add_comm, nsmul_comp, comp_nsmul]

/-- The morphism of a diamond is an isogeny when `a + b ≠ 0`. -/
theorem kaniMap_isIsogeny {a b : ℕ} (hab : a + b ≠ 0) {f : A ⟶ B} {g : A ⟶ A'}
    {f' : A' ⟶ B'} {g' : B ⟶ B'} (h : IsogenyDiamond a b f g f' g') :
    IsIsogeny (kaniMap f g f' g') :=
  ⟨kaniDual f g f' g', a + b, hab, (kani h).1, (kani h).2⟩

end Kani

end CatCrypt.IsogenyCat
