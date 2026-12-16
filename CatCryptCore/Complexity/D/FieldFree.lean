/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.RingFree

/-!
# Generic field algorithms as a free theorem of D

A term of D whose ring is a finite ground type `g` and whose context holds the ring operations,
an inversion and, in the second form, a zero test, is a generic field algorithm. Its results on
two representations of the field correspond under a homomorphism of the operations, at equal
cost, by the abstraction theorem of D with cost (`Tm.abstraction_cost`), as for generic rings
(`RingFree`).

The operations are a record `FieldOps`: the ring operations of `RingOps` and an inversion. The
field laws play no part; for a field the inversion is `(·)⁻¹` with `0⁻¹ = 0`. A ring
homomorphism between fields commutes with the inversion (`map_inv₀`), so it is a homomorphism of
the operations (`FieldOps.isHom_ofField`). The context `fieldCtx g` holds the inversion in front
of the ring operations; `fieldZCtx g` holds in addition a zero test with a result in `bool`. A
zero test commutes with a map that sends zero to zero only when the map is injective; a ring
homomorphism out of a field is injective. The relation of the two environments with a zero test
(`fieldZEnv_rel`) therefore asks for an injective homomorphism, as the equality test of generic
groups (`GenericGroup.isoEnv_rel`).

## Main definitions

* `FieldOps`, `FieldOps.IsHom`, `FieldOps.ofField` — field operations and their homomorphisms;
* `fieldCtx`, `fieldZCtx`, `FieldCost`, `fieldEnv`, `fieldZEnv` — the operations as contexts
  of D.

## Main results

* `FieldOps.isHom_ofField` — a ring homomorphism of fields is a homomorphism of operations;
* `fieldEnv_rel`, `fieldZEnv_rel` — the operations of two representations are related;
* `field_free`, `field_commute`, `fieldZ_free` — related results at equal cost for every
  respecting term.

## References

* J. C. Reynolds, *Types, abstraction and parametric polymorphism*, IFIP Congress 1983;
* U. Maurer, *Abstract models of computation in cryptography*, IMA Cryptography and Coding 2005.

Search words: generic field algorithm, field inversion, zero test, representation independence,
free theorem, abstraction theorem, field homomorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

namespace FieldFree

open GenericGroup (homRel homRel_self homRel_of_ne el opT)
open RingFree

/-! ## Field operations and their homomorphisms -/

/-- The operations of a field on a carrier `X`: the ring operations and an inversion. -/
structure FieldOps (X : Type) extends RingOps X where
  /-- The inversion. -/
  inv : X → X

/-- The operations of a field structure, with the inversion `(·)⁻¹`. -/
def FieldOps.ofField (X : Type) [Field X] : FieldOps X :=
  { RingOps.ofRing X with inv := (·⁻¹) }

/-- A homomorphism of field operations: a homomorphism of the ring operations that commutes with
the inversion. -/
structure FieldOps.IsHom {X Y : Type} (M : FieldOps X) (N : FieldOps Y) (φ : X → Y) : Prop
    extends M.toRingOps.IsHom N.toRingOps φ where
  /-- The map commutes with the inversion. -/
  map_inv : ∀ a, φ (M.inv a) = N.inv (φ a)

/-- A ring homomorphism of fields is a homomorphism of their field operations. -/
theorem FieldOps.isHom_ofField {X Y : Type} [Field X] [Field Y] (φ : X →+* Y) :
    (FieldOps.ofField X).IsHom (FieldOps.ofField Y) φ :=
  { RingOps.isHom_ofRing φ with map_inv := map_inv₀ φ }

/-! ## The operations as contexts of D -/

/-- The context of the field operations at the carrier `g`: the inversion in front of the ring
operations. -/
abbrev fieldCtx (g : FTy) : List Ty := .arr (el g) (el g) :: ringCtx g

/-- The context of the field operations with a zero test, innermost. -/
abbrev fieldZCtx (g : FTy) : List Ty := .arr (el g) .bool :: fieldCtx g

/-- The steps charged to each field operation. -/
structure FieldCost extends RingCost where
  /-- The steps of an inversion. -/
  inv : ℕ
  /-- The steps of a zero test. -/
  isZero : ℕ

/-- The environment of the field operations `M` at the costs `c`. -/
def fieldEnv (g : FTy) (M : FieldOps g.den) (c : FieldCost) : Env (fieldCtx g) :=
  Env.cons (τ := .arr (el g) (el g)) (fun a : g.den => opT c.inv (M.inv a))
    (ringEnv g M.toRingOps c.toRingCost)

/-- The zero test at the zero `z` in `k` steps. -/
def zeroTestOp (g : FTy) (z : g.den) (k : ℕ) : Val (.arr (el g) .bool) :=
  fun a : g.den => opT k (@decide (a = z) (g.decEq a z))

/-- The environment of the field operations `M` and the zero test at the costs `c`. -/
def fieldZEnv (g : FTy) (M : FieldOps g.den) (c : FieldCost) : Env (fieldZCtx g) :=
  Env.cons (zeroTestOp g M.zero c.isZero) (fieldEnv g M c)

/-- The environment of the field operations `M` at the costs `c` with the input element `x`. -/
def fieldEnv₁ (g : FTy) (M : FieldOps g.den) (c : FieldCost) (x : g.den) :
    Env (el g :: fieldCtx g) :=
  Env.cons (τ := el g) x (fieldEnv g M c)

variable {g : FTy} {φ : g.den → g.den} {M N : FieldOps g.den}

/-! ## The free theorem -/

/-- The field operations of two representations are related by the graph of a homomorphism. -/
theorem fieldEnv_rel (hφ : M.IsHom N φ) (c : FieldCost) :
    EnvRelB (homRel g φ) (fieldEnv g M c) (fieldEnv g N c) := by
  refine EnvRelB.cons (ringEnv_rel hφ.toIsHom c.toRingCost) ?_
  intro (u : g.den) (v : g.den) huv
  have e : φ u = v := homRel_self.1 huv
  exact stepN_lift (.ret (homRel_self.2 (show φ (M.inv u) = N.inv v by
    rw [hφ.map_inv, e]))) _

/-- The field operations and zero tests of two representations are related by the graph of an
injective homomorphism, when the field is not `bool`. -/
theorem fieldZEnv_rel (hφ : M.IsHom N φ) (hinj : Function.Injective φ) (hg : FTy.bool ≠ g)
    (c : FieldCost) : EnvRelB (homRel g φ) (fieldZEnv g M c) (fieldZEnv g N c) := by
  refine EnvRelB.cons (fieldEnv_rel hφ c) ?_
  intro (u : g.den) (v : g.den) huv
  have e : φ u = v := homRel_self.1 huv
  refine stepN_lift (.ret ((homRel_of_ne hg).2 (show
    @decide (u = M.zero) (g.decEq u M.zero) = @decide (v = N.zero) (g.decEq v N.zero) from ?_))) _
  rw [← e, ← hφ.map_zero]
  exact decide_eq_decide.2 hinj.eq_iff.symm

/-- The free theorem of a generic field algorithm: a term over the field operations that respects
the graph of a homomorphism `φ` gives `φ`-related results at equal cost on the two
representations. -/
theorem field_free (hφ : M.IsHom N φ) (c : FieldCost) {τ : Ty} (t : Tm (fieldCtx g) τ)
    (ht : t.RespB (homRel g φ)) :
    CTree.Lift (Ty.relB (homRel g φ) τ) (t.eval (fieldEnv g M c)) (t.eval (fieldEnv g N c)) ∧
      (t.eval (fieldEnv g M c)).cost = (t.eval (fieldEnv g N c)).cost :=
  t.abstraction_cost ht (fieldEnv_rel hφ c)

/-- The free theorem of a generic field algorithm with zero tests: a term over the field
operations and the zero test that respects the graph of an injective homomorphism `φ` gives
`φ`-related results at equal cost on the two representations. -/
theorem fieldZ_free (hφ : M.IsHom N φ) (hinj : Function.Injective φ) (hg : FTy.bool ≠ g)
    (c : FieldCost) {τ : Ty} (t : Tm (fieldZCtx g) τ) (ht : t.RespB (homRel g φ)) :
    CTree.Lift (Ty.relB (homRel g φ) τ) (t.eval (fieldZEnv g M c)) (t.eval (fieldZEnv g N c)) ∧
      (t.eval (fieldZEnv g M c)).cost = (t.eval (fieldZEnv g N c)).cost :=
  t.abstraction_cost ht (fieldZEnv_rel hφ hinj hg c)

/-- A generic field algorithm with an input element commutes with a homomorphism: on the input
`φ x` over the operations `N` it returns, at equal cost and through the same effects, the image
under `φ` of its result on `x` over the operations `M`. -/
theorem field_commute (hφ : M.IsHom N φ) (c : FieldCost) (t : Tm (el g :: fieldCtx g) (el g))
    (ht : t.RespB (homRel g φ)) (x : g.den) :
    CTree.Lift (fun a b => φ a = b) (t.eval (fieldEnv₁ g M c x))
        (t.eval (fieldEnv₁ g N c (φ x))) ∧
      (t.eval (fieldEnv₁ g M c x)).cost = (t.eval (fieldEnv₁ g N c (φ x))).cost := by
  have h := t.abstraction_cost ht (ρ := fieldEnv₁ g M c x) (δ := fieldEnv₁ g N c (φ x))
    ((fieldEnv_rel hφ c).cons (τ := el g) (u := x) (v := φ x) (homRel_self.2 rfl))
  exact ⟨CTree.Lift.mono (fun _ _ hab => homRel_self.1 hab) h.1, h.2⟩

end FieldFree

end CatCrypt.Complexity.D
