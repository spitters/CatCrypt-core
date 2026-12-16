/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.GenericGroup
public import CatCryptCore.Complexity.D.FreeNI

/-!
# Generic ring and field algorithms as a free theorem of D

A term of D whose ring is a finite ground type `g` and whose ring operations are variables of its
context is a generic ring algorithm: its results on two representations of the ring correspond
under a ring homomorphism, at equal cost. The statement follows from the abstraction theorem of D
with cost (`Tm.abstraction_cost`), as for generic groups (`GenericGroup`).

The operations are a record `RingOps` (addition, multiplication, negation, zero, one) on the
carrier `g.den`; the ring laws play no part. The context `ringCtx g` holds the operations, and
an environment (`ringEnv`) charges each operation a fixed number of steps (`RingCost`). The base
relation is `homRel g φ` of `GenericGroup`: the graph of `φ : g.den → g.den` at `g` and equality
at every other finite ground type. When `φ` is a homomorphism of the operations, the environments
of two representations are related (`ringEnv_rel`).

A term that respects `homRel g φ` (`Tm.RespB`) treats the ring as an abstract type. It excludes a
literal of `g` other than a fixed point of `φ`, a sample, read or receipt of an element of `g`, a
primitive operation on `g` that does not commute with `φ`, and a branch, write or query at an
element of `g`. A respecting term gives `φ`-related results at equal cost (`ring_free`), and a
term with one input element and one output element commutes with `φ` (`ring_commute`). A field
algorithm over inversion or a division is not covered; the operations are those of a ring.

The concrete instance is Horner evaluation of a polynomial given by its coefficient list, highest
degree first (`hornerT`). Its value is `hornerSpec`, reached after `n · (a + m + 4)` steps for
`n` coefficients, addition cost `a` and multiplication cost `m` (`hornerT_eval`): `n`
multiplications and `n` additions. The term respects `homRel g φ` (`hornerT_respB`), so its
result on the coefficients `l` and the point `x` commutes with every ring homomorphism, at equal
cost (`hornerT_commute`); for a ring homomorphism of rings the value agrees with the image of
the value (`hornerSpec_map`, `hornerSpec_ofRing_map`), for instance reduction from the integers
to `ZMod q`.

## Main definitions

* `RingOps`, `RingOps.IsHom`, `RingOps.ofRing` — ring operations and their homomorphisms;
* `ringCtx`, `RingCost`, `ringEnv` — the operations as a context of D;
* `hornerStep`, `hornerT`, `hornerSpec` — Horner evaluation.

## Main results

* `ringEnv_rel` — the operations of two representations are related;
* `ring_free`, `ring_commute` — related results at equal cost for every respecting term;
* `RingOps.isHom_ofRing` — a ring homomorphism is a homomorphism of operations;
* `hornerT_eval`, `hornerT_cost`, `hornerT_respB`, `hornerT_commute` — Horner evaluation: its
  value, its number of steps and its commutation with homomorphisms;
* `hornerSpec_map`, `hornerSpec_ofRing_map` — the specification commutes with homomorphisms.

## References

* J. C. Reynolds, *Types, abstraction and parametric polymorphism*, IFIP Congress 1983;
* P. Wadler, *Theorems for free!*, FPCA 1989;
* U. Maurer, *Abstract models of computation in cryptography*, IMA Cryptography and Coding 2005.

Search words: generic ring algorithm, representation independence, free theorem, abstraction
theorem, Horner scheme, polynomial evaluation, ring homomorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

namespace RingFree

open GenericGroup (homRel homRel_self homRel_of_ne el opT)

/-! ## Ring operations and their homomorphisms -/

/-- The operations of a ring on a carrier `X`: addition, multiplication, negation, zero and one. -/
structure RingOps (X : Type) where
  /-- The addition. -/
  add : X → X → X
  /-- The multiplication. -/
  mul : X → X → X
  /-- The negation. -/
  neg : X → X
  /-- The zero. -/
  zero : X
  /-- The one. -/
  one : X

/-- The operations of a ring structure. -/
def RingOps.ofRing (X : Type) [Ring X] : RingOps X := ⟨(· + ·), (· * ·), (-·), 0, 1⟩

/-- A homomorphism of ring operations: a map that commutes with addition, multiplication, negation,
zero and one. -/
structure RingOps.IsHom {X Y : Type} (M : RingOps X) (N : RingOps Y) (φ : X → Y) : Prop where
  /-- The map commutes with addition. -/
  map_add : ∀ a b, φ (M.add a b) = N.add (φ a) (φ b)
  /-- The map commutes with multiplication. -/
  map_mul : ∀ a b, φ (M.mul a b) = N.mul (φ a) (φ b)
  /-- The map commutes with negation. -/
  map_neg : ∀ a, φ (M.neg a) = N.neg (φ a)
  /-- The map sends zero to zero. -/
  map_zero : φ M.zero = N.zero
  /-- The map sends one to one. -/
  map_one : φ M.one = N.one

/-- A ring homomorphism is a homomorphism of their ring operations. -/
theorem RingOps.isHom_ofRing {X Y : Type} [Ring X] [Ring Y] (φ : X →+* Y) :
    (RingOps.ofRing X).IsHom (RingOps.ofRing Y) φ :=
  ⟨φ.map_add, φ.map_mul, map_neg φ, φ.map_zero, φ.map_one⟩

/-! ## The operations as a context of D -/

/-- The context of the ring operations at the carrier `g`: addition, multiplication, negation,
zero and one, innermost first. -/
abbrev ringCtx (g : FTy) : List Ty :=
  [.arr (.prod (el g) (el g)) (el g), .arr (.prod (el g) (el g)) (el g), .arr (el g) (el g), el g,
    el g]

/-- The steps charged to each ring operation. -/
structure RingCost where
  /-- The steps of an addition. -/
  add : ℕ
  /-- The steps of a multiplication. -/
  mul : ℕ
  /-- The steps of a negation. -/
  neg : ℕ

/-- The environment of the ring operations `M` at the costs `c`. -/
def ringEnv (g : FTy) (M : RingOps g.den) (c : RingCost) : Env (ringCtx g) :=
  Env.cons (τ := .arr (.prod (el g) (el g)) (el g))
    (fun p : g.den × g.den => opT c.add (M.add p.1 p.2))
    (Env.cons (τ := .arr (.prod (el g) (el g)) (el g))
      (fun p : g.den × g.den => opT c.mul (M.mul p.1 p.2))
      (Env.cons (τ := .arr (el g) (el g)) (fun a : g.den => opT c.neg (M.neg a))
        (Env.cons (τ := el g) M.zero (Env.cons (τ := el g) M.one Env.nil))))

/-- The environment of the ring operations `M` at the costs `c` with the input element `x`. -/
def ringEnv₁ (g : FTy) (M : RingOps g.den) (c : RingCost) (x : g.den) : Env (el g :: ringCtx g) :=
  Env.cons (τ := el g) x (ringEnv g M c)

variable {g : FTy} {φ : g.den → g.den} {M N : RingOps g.den}

/-! ## The free theorem -/

/-- The operations of two representations are related by the graph of a homomorphism. -/
theorem ringEnv_rel (hφ : M.IsHom N φ) (c : RingCost) :
    EnvRelB (homRel g φ) (ringEnv g M c) (ringEnv g N c) := by
  intro τ x
  cases x with
  | here =>
    intro (u : g.den × g.den) (v : g.den × g.den) huv
    obtain ⟨h1, h2⟩ := huv
    have e1 : φ u.1 = v.1 := homRel_self.1 h1
    have e2 : φ u.2 = v.2 := homRel_self.1 h2
    exact stepN_lift (.ret (homRel_self.2 (show φ (M.add u.1 u.2) = N.add v.1 v.2 by
      rw [hφ.map_add, e1, e2]))) _
  | there x =>
    cases x with
    | here =>
      intro (u : g.den × g.den) (v : g.den × g.den) huv
      obtain ⟨h1, h2⟩ := huv
      have e1 : φ u.1 = v.1 := homRel_self.1 h1
      have e2 : φ u.2 = v.2 := homRel_self.1 h2
      exact stepN_lift (.ret (homRel_self.2 (show φ (M.mul u.1 u.2) = N.mul v.1 v.2 by
        rw [hφ.map_mul, e1, e2]))) _
    | there x =>
      cases x with
      | here =>
        intro (u : g.den) (v : g.den) huv
        have e : φ u = v := homRel_self.1 huv
        exact stepN_lift (.ret (homRel_self.2 (show φ (M.neg u) = N.neg v by
          rw [hφ.map_neg, e]))) _
      | there x =>
        cases x with
        | here => exact homRel_self.2 hφ.map_zero
        | there x =>
          cases x with
          | here => exact homRel_self.2 hφ.map_one
          | there x => cases x

/-- The free theorem of a generic ring algorithm: a term over the ring operations that respects
the graph of a homomorphism `φ` gives `φ`-related results at equal cost on the two
representations. -/
theorem ring_free (hφ : M.IsHom N φ) (c : RingCost) {τ : Ty} (t : Tm (ringCtx g) τ)
    (ht : t.RespB (homRel g φ)) :
    CTree.Lift (Ty.relB (homRel g φ) τ) (t.eval (ringEnv g M c)) (t.eval (ringEnv g N c)) ∧
      (t.eval (ringEnv g M c)).cost = (t.eval (ringEnv g N c)).cost :=
  t.abstraction_cost ht (ringEnv_rel hφ c)

/-- A generic ring algorithm with an input element commutes with a homomorphism: on the input
`φ x` over the operations `N` it returns, at equal cost and through the same effects, the image
under `φ` of its result on `x` over the operations `M`. -/
theorem ring_commute (hφ : M.IsHom N φ) (c : RingCost) (t : Tm (el g :: ringCtx g) (el g))
    (ht : t.RespB (homRel g φ)) (x : g.den) :
    CTree.Lift (fun a b => φ a = b) (t.eval (ringEnv₁ g M c x)) (t.eval (ringEnv₁ g N c (φ x))) ∧
      (t.eval (ringEnv₁ g M c x)).cost = (t.eval (ringEnv₁ g N c (φ x))).cost := by
  have h := t.abstraction_cost ht (ρ := ringEnv₁ g M c x) (δ := ringEnv₁ g N c (φ x))
    ((ringEnv_rel hφ c).cons (τ := el g) (u := x) (v := φ x) (homRel_self.2 rfl))
  exact ⟨CTree.Lift.mono (fun _ _ hab => homRel_self.1 hab) h.1, h.2⟩

/-! ## Horner evaluation -/

/-- The step of Horner evaluation on an accumulator and a coefficient: multiply the accumulator by
the point, then add the coefficient. The context holds the pair, the coefficients, the point and
the ring operations. -/
def hornerStep (g : FTy) : Tm (.prod (el g) (el g) :: .list (el g) :: el g :: ringCtx g) (el g) :=
  .letE (.app (.var (.there (.there (.there (.there .here)))))
      (.pair (.fst (.var .here)) (.var (.there (.there .here)))))
    (.app (.var (.there (.there (.there (.there .here)))))
      (.pair (.var .here) (.snd (.var (.there .here)))))

/-- Horner evaluation of the polynomial with the given coefficients, highest degree first, at a
point, as a term over the coefficients, the point and the ring operations. -/
def hornerT (g : FTy) : Tm (.list (el g) :: el g :: ringCtx g) (el g) :=
  .foldl (.lam (hornerStep g)) (.var (.there (.there (.there (.there (.there .here))))))
    (.var .here)

/-- The value of Horner evaluation over the operations `M`. -/
def hornerSpec (M : RingOps g.den) (x : g.den) (l : List g.den) : g.den :=
  l.foldl (fun acc a => M.add (M.mul acc x) a) M.zero

/-- The environment of Horner evaluation: the coefficients, the point and the ring operations. -/
def hornerEnv (g : FTy) (M : RingOps g.den) (c : RingCost) (x : g.den) (l : List g.den) :
    Env (.list (el g) :: el g :: ringCtx g) :=
  Env.cons (τ := .list (el g)) l (ringEnv₁ g M c x)

private theorem stepN_stepN {α : Type} (m k : ℕ) (t : CTree α) :
    stepN CTree.tick m (stepN CTree.tick k t) = stepN CTree.tick (m + k) t := by
  induction m with
  | zero => simp [stepN]
  | succ m ih => rw [Nat.add_right_comm]; exact congrArg CTree.tick ih

/-- One step of Horner evaluation: the next accumulator after `a + m + 3` steps. -/
theorem hornerStep_eval (c : RingCost) (x : g.den) (l : List g.den) (acc a : g.den) :
    (hornerStep g).eval (Env.cons (τ := .prod (el g) (el g)) (acc, a) (hornerEnv g M c x l)) =
      stepN CTree.tick (c.mul + c.add + 3) (CTree.ret (α := Val (el g))
        (M.add (M.mul acc x) a)) := by
  change (CTree.tick (stepN CTree.tick c.mul (.ret (M.mul acc x)))).bind
      (fun v => CTree.tick (CTree.tick (stepN CTree.tick c.add (.ret (M.add v a))))) = _
  rw [CTree.bind_tick, stepN_tick_bind, CTree.bind_ret,
    show c.mul + c.add + 3 = 1 + (c.mul + (2 + c.add)) by omega, ← stepN_stepN, ← stepN_stepN,
    ← stepN_stepN]
  rfl

/-- The fold of Horner evaluation from an accumulator. -/
theorem hornerT_foldT (c : RingCost) (x : g.den) (l₀ : List g.den) :
    ∀ (l : List g.den) (acc : g.den),
      foldT CTree.tick (a := el g) (c := el g)
          (fun v => (hornerStep g).eval (Env.cons v (hornerEnv g M c x l₀))) acc l =
        stepN CTree.tick (l.length * (c.mul + c.add + 4))
          (.ret (l.foldl (fun acc a => M.add (M.mul acc x) a) acc)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_mul]
    rfl
  | cons b l ih =>
    intro acc
    change (CTree.tick ((hornerStep g).eval
      (Env.cons (τ := .prod (el g) (el g)) (acc, b) (hornerEnv g M c x l₀)))).bind _ = _
    rw [hornerStep_eval, CTree.bind_tick, stepN_tick_bind]
    erw [CTree.bind_ret, ih, stepN_stepN]
    have hT : (b :: l).length * (c.mul + c.add + 4) =
        (c.mul + c.add + 3) + l.length * (c.mul + c.add + 4) + 1 := by
      simp only [List.length_cons]; ring
    rw [hT]
    rfl

/-- Horner evaluation returns the value after `n · (a + m + 4)` steps, for `n` coefficients,
addition cost `a` and multiplication cost `m`. -/
theorem hornerT_eval (c : RingCost) (x : g.den) (l : List g.den) :
    (hornerT g).eval (hornerEnv g M c x l) =
      stepN CTree.tick (l.length * (c.mul + c.add + 4)) (.ret (hornerSpec M x l)) :=
  hornerT_foldT c x l l M.zero

/-- The number of steps of Horner evaluation. -/
theorem hornerT_cost (c : RingCost) (x : g.den) (l : List g.den) :
    ((hornerT g).eval (hornerEnv g M c x l)).cost = l.length * (c.mul + c.add + 4) := by
  rw [hornerT_eval]
  exact (cost_stepN_tick (α := g.den) _ _).trans (Nat.add_zero _)

/-- Horner evaluation treats the ring as an abstract type: it respects the graph of every map of
a ring. -/
theorem hornerT_respB : (hornerT g).RespB (homRel g φ) := by
  simp only [hornerT, hornerStep, Tm.RespB, and_true]

/-- Horner evaluation commutes with every homomorphism, at equal cost: on the coefficients
`l.map φ` and the point `φ x` over the operations `N`, it returns the image under `φ` of its
result on `l` and `x` over the operations `M`. -/
theorem hornerT_commute (hφ : M.IsHom N φ) (c : RingCost) (x : g.den) (l : List g.den) :
    CTree.Lift (fun a b => φ a = b) ((hornerT g).eval (hornerEnv g M c x l))
        ((hornerT g).eval (hornerEnv g N c (φ x) (l.map φ))) ∧
      ((hornerT g).eval (hornerEnv g M c x l)).cost =
        ((hornerT g).eval (hornerEnv g N c (φ x) (l.map φ))).cost := by
  have hl : Ty.relB (homRel g φ) (.list (el g)) l (l.map φ) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ => homRel_self.2 rfl)
  have hx : EnvRelB (homRel g φ) (ringEnv₁ g M c x) (ringEnv₁ g N c (φ x)) :=
    (ringEnv_rel hφ c).cons (τ := el g) (u := x) (v := φ x) (homRel_self.2 rfl)
  have h := (hornerT g).abstraction_cost hornerT_respB (ρ := hornerEnv g M c x l)
    (δ := hornerEnv g N c (φ x) (l.map φ)) (hx.cons (τ := .list (el g)) hl)
  exact ⟨CTree.Lift.mono (fun _ _ hab => homRel_self.1 hab) h.1, h.2⟩

/-- The specification of Horner evaluation commutes with a homomorphism of operations. -/
theorem hornerSpec_map (hφ : M.IsHom N φ) (x : g.den) (l : List g.den) :
    φ (hornerSpec M x l) = hornerSpec N (φ x) (l.map φ) := by
  have h : ∀ (l : List g.den) (acc : g.den),
      φ (l.foldl (fun acc a => M.add (M.mul acc x) a) acc) =
        (l.map φ).foldl (fun acc a => N.add (N.mul acc (φ x)) a) (φ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; simp [ih, hφ.map_add, hφ.map_mul]
  rw [hornerSpec, hornerSpec, h, hφ.map_zero]

/-- Horner evaluation commutes with a ring homomorphism, for instance the reduction of the
integers to `ZMod q`. -/
theorem hornerSpec_ofRing_map {X Y : Type} [Ring X] [Ring Y] (φ : X →+* Y) (x : X) (l : List X) :
    φ (l.foldl (fun acc a => acc * x + a) 0) = (l.map φ).foldl (fun acc a => acc * φ x + a) 0 := by
  have h : ∀ (l : List X) (acc : X), φ (l.foldl (fun acc a => acc * x + a) acc) =
      (l.map φ).foldl (fun acc a => acc * φ x + a) (φ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; simp [ih]
  rw [h, φ.map_zero]

end RingFree

end CatCrypt.Complexity.D
