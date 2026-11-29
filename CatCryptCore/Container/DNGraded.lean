/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Container.DNBang
public import CatCryptCore.Container.DNCert
public import PolyFun.PFunctor.Lens.BangLE
public import Mathlib.Data.Matrix.Mul

/-!
# Count matrices of the Diller–Nahm category

The graded exponential `PFunctor.bangLE n P` of PolyFun has the shapes of `P` and, at a shape,
the finite multisets of at most `n : ℕ∞` positions of `P` as positions: the exponential `!ₙ` of
bounded linear logic (Girard, Scedrov and Scott, *Bounded linear logic*, TCS 97, 1992). It is a
graded linear exponential comonad on lenses in the sense of Katsumata (*A double category
theoretic analysis of graded linear exponential comonads*, FoSSaCS 2018), the semantics of the
coeffect calculi of Brunel, Gaboardi, Mazza and Zdancewic (*A core quantitative coeffect
calculus*, ESOP 2014) and Ghica and Smith (*Bounded linear types in a resource semiring*, ESOP
2014).

A Diller–Nahm morphism has grade `n` when each position of its target demands at most `n a`
positions of its source (`DNLens.UsesLE`); grades multiply along composition. At finite
positions the count matrix of a morphism at a shape records the multiplicity of each source
position in the demand of each target position; composition is the matrix product
(`DNLens.countMat_comp`) and a price is the linear map of the matrix (`DNLens.price_eq_mulVec`).

The certificates of `CatCrypt.Container.DillerNahm` are instances. A costed function with use
counts has the upper triangular count matrix `[[n, c], [0, 1]]` (`clockMat`), and the composition
law `n₂ * n₁`, `c₂ + n₂ * c₁` is the product of these matrices; a costed function with a cost
vector has the matrix `[[1, c], [0, 1]]` over `Option ι` (`vecMat`), whose product adds the
costs; the use bound of an interpreted tree is the vector–matrix product of the use bound of the
tree and the use matrix of the handler.

## Main definitions

* `DNLens.UsesLE` — the dependent grade of a Diller–Nahm morphism;
* `DNLens.countMat` — the count matrix at a shape;
* `clockMat`, `vecMat` — the count matrices of `Clocked` and `VecCosted` certificates.

## Main results

* `DNLens.UsesLE.comp`, `DNLens.usesLE_const_iff` — grades multiply along composition, and a
  morphism of constant grade `n` is a lens out of `bangLE n`;
* `DNLens.countMat_comp`, `DNLens.countMat_id`, `DNLens.price_eq_mulVec`;
* `clockMat_mul`, `Clocked.countMat_toDN`, `Clocked.toDN_comp_of_countMat`,
  `clockBack_bind_of_countMat`, `vecMat_mul`, `VecCosted.toDN_comp_of_countMat`,
  `useBound_liftM_vecMul` — the composition laws of the certificates as matrix products.

Search words: graded exponential, bounded linear logic, graded comonad, coeffect, resource
semiring, use count, count matrix, affine monoid, Diller–Nahm, Dialectica.
-/

set_option autoImplicit false

@[expose] public section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃ uA uA₂ uB

namespace CatCrypt.Container

open PFunctor CategoryTheory
open scoped BigOperators

/-! ## Grades of Diller–Nahm morphisms -/

namespace DNLens

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}

/-- A Diller–Nahm morphism has grade `n` when each position of the target at the image of `a`
demands at most `n a` positions of the source. -/
def UsesLE (n : P.A → ℕ∞) (g : DNLens P Q) : Prop :=
  ∀ a y, ((g.toFunB a y).card : ℕ∞) ≤ n a

/-- A grade can be raised. -/
theorem UsesLE.mono {n n' : P.A → ℕ∞} {g : DNLens P Q} (hg : g.UsesLE n) (h : ∀ a, n a ≤ n' a) :
    g.UsesLE n' :=
  Lens.IsGraded.mono (g := g.toBangLens) hg h

/-- The identity has grade `1`. -/
theorem usesLE_id (P : PFunctor.{u, v}) : (DNLens.id P).UsesLE fun _ => 1 :=
  Lens.isGraded_bangCounit P

/-- An ordinary lens has grade `1`. -/
theorem usesLE_ofLens (l : Lens P Q) : (ofLens l).UsesLE fun _ => 1 :=
  fun _ _ => by simp [ofLens]

/-- **Grades multiply along composition.** -/
theorem UsesLE.comp {g : DNLens Q R} {f : DNLens P Q} {m : Q.A → ℕ∞} {n : P.A → ℕ∞}
    (hg : g.UsesLE m) (hf : f.UsesLE n) :
    (DNLens.comp g f).UsesLE fun a => m (f.toFunA a) * n a :=
  Lens.IsGraded.bangComp (g := g.toBangLens) (f := f.toBangLens) hg hf

/-- A morphism has constant grade `n` exactly when it is a lens out of the graded exponential
`bangLE n` followed by the inclusion of the exponential. -/
theorem usesLE_const_iff (n : ℕ∞) (g : DNLens P Q) :
    g.UsesLE (fun _ => n) ↔
      ∃ l : Lens (bangLE n P) Q, Lens.comp l (Lens.bangLEIncl n P) = g.toBangLens :=
  Lens.isGraded_const_iff n g.toBangLens

/-! ## Count matrices -/

/-- The count matrix at a shape: the multiplicity of the source position `x` in the demand of the
target position `y`. -/
def countMat [∀ a, DecidableEq (P.B a)] (g : DNLens P Q) (a : P.A) :
    Matrix (Q.B (g.toFunA a)) (P.B a) ℕ :=
  Matrix.of fun y x => (g.toFunB a y).count x

/-- **Composition is the product of count matrices.** -/
theorem countMat_comp [∀ b, Fintype (Q.B b)] [∀ a, DecidableEq (P.B a)]
    [∀ b, DecidableEq (Q.B b)] (g : DNLens Q R) (f : DNLens P Q) (a : P.A) :
    (DNLens.comp g f).countMat a = g.countMat (f.toFunA a) * f.countMat a :=
  Lens.countMat_bangComp g.toBangLens f.toBangLens a

/-- The count matrix of the identity is the identity matrix. -/
theorem countMat_id [∀ a, DecidableEq (P.B a)] (a : P.A) :
    (DNLens.id P).countMat a = (1 : Matrix (P.B a) (P.B a) ℕ) :=
  Lens.countMat_bangCounit a

/-- **A price is the linear map of the count matrix.** -/
theorem price_eq_mulVec [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)] (g : DNLens P Q)
    (p : ∀ a, P.B a → ℕ) (a : P.A) :
    g.price p a = (g.countMat a).mulVec (p a) := by
  funext y
  simp [price, countMat, Matrix.mulVec, dotProduct, Multiset.sum_map_eq_sum_count]

/-- The number of positions demanded is the row sum of the count matrix. -/
theorem card_eq_sum_countMat [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)] (g : DNLens P Q)
    (a : P.A) (y : Q.B (g.toFunA a)) :
    (g.toFunB a y).card = ∑ x, g.countMat a y x :=
  Lens.card_eq_sum_countMat g.toBangLens a y

end DNLens

/-! ## Use counts as upper triangular matrices -/

/-- The count matrix `[[n, c], [0, 1]]` of a costed function with `n` uses and cost `c`, rows and
columns ordered data token (`false`), clock tick (`true`). -/
def clockMat (n c : ℕ) : Matrix Bool Bool ℕ :=
  Matrix.of fun y x => bif y then (bif x then 1 else 0) else (bif x then c else n)

/-- **The composition law of use counts is the product of the affine matrices**: uses multiply,
and the cost is `c₂ + n₂ * c₁`. -/
theorem clockMat_mul (n₂ c₂ n₁ c₁ : ℕ) :
    clockMat n₂ c₂ * clockMat n₁ c₁ = clockMat (n₂ * n₁) (c₂ + n₂ * c₁) := by
  ext y x
  cases y <;> cases x <;> simp [clockMat, Matrix.mul_apply]

/-- The matrix of one use at no cost is the identity. -/
theorem clockMat_one : clockMat 1 0 = 1 := by
  ext y x
  cases y <;> cases x <;> simp [clockMat]

/-- The count matrix of the backward map with `n` uses and `c` clock ticks. -/
theorem countMat_clockBack (n c : ℕ) :
    Matrix.of (fun y x => (clockBack n c y).count x) = clockMat n c := by
  ext y x
  cases y <;> cases x <;> simp [clockBack, clockMat, Multiset.count_nsmul]

namespace Clocked

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The count matrix of a costed function with use counts is `[[uses, cost], [0, 1]]`. -/
theorem countMat_toDN (h : Clocked X Y) (a : X) :
    (toDN h).countMat a = clockMat (h.uses a) (h.cost a) :=
  countMat_clockBack _ _

/-- The composition law of `Clocked.toDN_comp`, derived from the product of count matrices. -/
theorem toDN_comp_of_countMat (g : Clocked Y Z) (f : Clocked X Y) :
    toDN (comp g f) = DNLens.comp (toDN g) (toDN f) :=
  DNLens.ext (fun _ => rfl) fun a b => Multiset.ext.2 fun x => by
    have h := congrFun (congrFun (DNLens.countMat_comp (toDN g) (toDN f) a) b) x
    rw [countMat_toDN, countMat_toDN, clockMat_mul] at h
    have h' := congrFun (congrFun (countMat_toDN (comp g f) a) b) x
    exact h'.trans h.symm

/-- A costed function with use counts has grade `max (uses + cost) 1`. -/
theorem usesLE_toDN (h : Clocked X Y) :
    (toDN h).UsesLE fun a => ((h.uses a + h.cost a : ℕ) : ℕ∞) ⊔ 1 := by
  intro a b
  cases b <;> simp [toDN, clockBack]

end Clocked

/-- The composition law `clockBack_bind` of backward maps, derived from the product of count
matrices. -/
theorem clockBack_bind_of_countMat (n₂ c₂ n₁ c₁ : ℕ) (b : Bool) :
    (clockBack n₂ c₂ b).bind (clockBack n₁ c₁) = clockBack (n₂ * n₁) (c₂ + n₂ * c₁) b :=
  (congrArg (fun g : DNLens (clockPos PUnit.{1}) (clockPos PUnit.{1}) => g.toFunB PUnit.unit b)
    (Clocked.toDN_comp_of_countMat (X := PUnit.{1}) ⟨id, fun _ => n₂, fun _ => c₂⟩
      ⟨id, fun _ => n₁, fun _ => c₁⟩)).symm

/-! ## Vector costs as unipotent matrices -/

section VecCosted

variable {ι : Type v₁} [DecidableEq ι]

/-- The count matrix `[[1, c], [0, 1]]` of a costed function with cost vector `c`, rows and columns
indexed by `none`, a data token, and `some i`, a tick of resource `i`. -/
def vecMat (c : ι →₀ ℕ) : Matrix (Option ι) (Option ι) ℕ :=
  Matrix.of fun y x => match y, x with
    | none, none => 1
    | none, some i => c i
    | some _, none => 0
    | some i, some j => if i = j then 1 else 0

/-- **The product of the matrices of two cost vectors is the matrix of their sum.** -/
theorem vecMat_mul [Fintype ι] (c₂ c₁ : ι →₀ ℕ) : vecMat c₂ * vecMat c₁ = vecMat (c₁ + c₂) := by
  ext y x
  cases y <;> cases x <;> simp [vecMat, Matrix.mul_apply, Fintype.sum_option]

/-- The matrix of the zero cost vector is the identity. -/
theorem vecMat_zero : vecMat (0 : ι →₀ ℕ) = 1 := by
  ext y x
  cases y <;> cases x <;> simp [vecMat, Matrix.one_apply]

namespace VecCosted

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The count matrix of the backward map of a cost vector. -/
theorem countMat_tokBack (c : ι →₀ ℕ) :
    Matrix.of (fun y x => (tokBack c y).count x) = vecMat c := by
  ext y x
  cases y <;> cases x <;> simp [tokBack, vecMat, Multiset.count_singleton, eq_comm,
    Multiset.count_map_eq_count' _ _ (Option.some_injective _)]

/-- The count matrix of a costed function with a cost vector is `[[1, cost], [0, 1]]`. -/
theorem countMat_toDN (h : VecCosted ι X Y) (a : X) : (toDN h).countMat a = vecMat (h.cost a) :=
  countMat_tokBack _

/-- The composition law of `VecCosted.toDN_comp` at finitely many resources, derived from the
product of count matrices. -/
theorem toDN_comp_of_countMat {ι : Type v₁} [Finite ι] (g : VecCosted ι Y Z)
    (f : VecCosted ι X Y) : toDN (comp g f) = DNLens.comp (toDN g) (toDN f) := by
  classical
  have := Fintype.ofFinite ι
  refine DNLens.ext (fun _ => rfl) fun a b => Multiset.ext.2 fun x => ?_
  have h := congrFun (congrFun (DNLens.countMat_comp (toDN g) (toDN f) a) b) x
  rw [countMat_toDN, countMat_toDN, vecMat_mul] at h
  have h' := congrFun (congrFun (countMat_toDN (comp g f) a) b) x
  exact h'.trans h.symm

end VecCosted

end VecCosted

/-! ## Use bounds of interpreted trees as vector–matrix products -/

section UseBound

open PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}} {ι ι' : Type*} {α : Type uB}

/-- The sum of the rows of a matrix weighted by a vector is the vector–matrix product. -/
theorem vecMul_eq_sum_smul [Fintype ι] (u : ι → ℕ∞) (d : Matrix ι ι' ℕ∞) :
    Matrix.vecMul u d = ∑ i, u i • d i := by
  funext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- **The composition rule of use bounds as a vector–matrix product.** A tree with use bound `u`
interpreted by a handler whose call of an operation `a` has use bound `c a ⬝ d` has use bound
`u ⬝ d`, where row `i` of `d` is the use vector of one call of resource `i`. This is
`useBound_liftM` with the sum written as a product. -/
theorem useBound_liftM_vecMul [Fintype ι] {c : P.A → ι → ℕ∞} {allowsP : (a : P.A) → P.B a → Prop}
    {c' : Q.A → ι' → ℕ∞} {allows : (a : Q.A) → Q.B a → Prop} {x : FreeM P α} {u : ι → ℕ∞}
    {h : (a : P.A) → FreeM Q (P.B a)} {d : Matrix ι ι' ℕ∞} (hx : UseBound c allowsP x u)
    (hh : ∀ a, UseBound c' allows (h a) (Matrix.vecMul (c a) d))
    (hdem : ∀ a, wpFold (OpSpec.demonicUnder allows) (h a) (allowsP a)) :
    UseBound c' allows (x.liftM h) (Matrix.vecMul u d) := by
  rw [vecMul_eq_sum_smul]
  exact useBound_liftM hx (fun a => vecMul_eq_sum_smul (c a) d ▸ hh a) hdem

end UseBound

end CatCrypt.Container
