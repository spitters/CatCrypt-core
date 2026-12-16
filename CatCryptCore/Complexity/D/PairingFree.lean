/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.GenericGroup
public import CatCryptCore.Complexity.D.FreeNI

/-!
# Generic bilinear-group algorithms as a free theorem of D

A term of D over three finite ground types `g1`, `g2`, `gT`, whose group operations on each
and whose pairing `e : g1 × g2 → gT` are variables of its context, is a generic algorithm for a
bilinear group (the generic bilinear group model of Boneh–Boyen–Goh). Its results on two
representations of the three groups correspond under the three maps, at equal cost. The
statement is an instance of the abstraction theorem of D with cost (`Tm.abstraction_cost`), as
for one group in `GenericGroup`.

The operations are a record `BilOps`: the group operations `GrpOps` on each carrier and the
pairing; the group laws and bilinearity play no part. The context `pairCtx g1 g2 gT` holds the
pairing, then the operations of `g1`, `g2` and `gT`; `pairEqCtx` adds an equality test at
`gT`. An environment (`pairEnv`, `pairEqEnv`) charges each operation the steps of
`PairCost`. The base relation `pairRel g1 g2 gT φ1 φ2 φT` is the graph of `φ1` at `g1`, of
`φ2` at `g2`, of `φT` at `gT`, and equality at every other finite ground type.

Hypotheses. The three types are distinct (`Distinct g1 g2 gT`). The maps form a homomorphism
of bilinear operations (`BilOps.IsHom`): each `φi` is a homomorphism of the group operations
and `φT (e a b) = e' (φ1 a) (φ2 b)`. Under these the environments are related
(`pairEnv_rel`). With the equality test, `φT` is moreover injective and `bool` is none of the
three types (`pairEqEnv_rel`). The term respects `pairRel` (`Tm.RespB`), which is the
condition that it treats the three groups as abstract types: no literal, sample, read, branch,
write or query at a group element unless the map fixes it, and no primitive operation on a
group that does not commute with its map.

The concrete instance is the pairing-product check `e(a, b) = e(c, d)` (`checkT`), the
verification equation of KZG and BLS signatures: it returns the test after two pairings and
one equality test (`checkT_eval`, `checkT_cost`), respects every base relation (`checkT_respB`),
and so returns the same answer on the images of its inputs under
an injective homomorphism, at equal cost (`checkT_commute`).

## Main definitions

* `BilOps`, `BilOps.IsHom`, `PairCost` — operations of a bilinear group, their homomorphisms
  and their costs;
* `opsCtx`, `opsEnv`, `pairCtx`, `pairEnv`, `pairEqCtx`, `pairEqEnv`, `pairEnv₂` — the
  operations as a context of D;
* `Distinct`, `pairRel` — the graph of three maps at three distinct types;
* `checkCtx`, `checkEnv`, `checkT` — the pairing-product check.

## Main results

* `opsEnv_rel`, `pairEnv_rel`, `pairEqEnv_rel` — the operations of two representations are
  related;
* `pair_free`, `pairEq_free` — related results at equal cost for every respecting term;
* `pair_commute` — a respecting term with one input in each source group commutes with the
  homomorphism at the target group, at equal cost;
* `checkT_eval`, `checkT_cost`, `checkT_respB`, `checkT_commute` — the pairing-product
  check: its value, its number of steps, its respect of the relation and its invariance.

## References

* J. C. Reynolds, *Types, abstraction and parametric polymorphism*, IFIP Congress 1983;
* D. Boneh, X. Boyen, E.-J. Goh, *Hierarchical identity based encryption with constant size
  ciphertext*, EUROCRYPT 2005 (the generic bilinear group model);
* U. Maurer, *Abstract models of computation in cryptography*, IMA Cryptography and Coding 2005.

Search words: generic bilinear group model, pairing, generic algorithm, representation
independence, free theorem, pairing-product equation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

namespace PairingFree

open GenericGroup

/-! ## Operations of a bilinear group -/

/-- The operations of a bilinear group on three carriers: the group operations on each and the
pairing. -/
structure BilOps (g1 g2 gT : FTy) where
  /-- The operations of the first source group. -/
  op1 : GrpOps g1.den
  /-- The operations of the second source group. -/
  op2 : GrpOps g2.den
  /-- The operations of the target group. -/
  opT : GrpOps gT.den
  /-- The pairing. -/
  e : g1.den → g2.den → gT.den

/-- A homomorphism of bilinear operations: homomorphisms of the three groups that commute with
the pairings. -/
structure BilOps.IsHom {g1 g2 gT : FTy} (A B : BilOps g1 g2 gT) (φ1 : g1.den → g1.den)
    (φ2 : g2.den → g2.den) (φT : gT.den → gT.den) : Prop where
  /-- The map of the first source group is a homomorphism. -/
  hom1 : A.op1.IsHom B.op1 φ1
  /-- The map of the second source group is a homomorphism. -/
  hom2 : A.op2.IsHom B.op2 φ2
  /-- The map of the target group is a homomorphism. -/
  homT : A.opT.IsHom B.opT φT
  /-- The maps commute with the pairings. -/
  map_e : ∀ a b, φT (A.e a b) = B.e (φ1 a) (φ2 b)

/-- The steps charged to the operations of a bilinear group. -/
structure PairCost where
  /-- The costs of the operations of the first source group. -/
  c1 : OpCost
  /-- The costs of the operations of the second source group. -/
  c2 : OpCost
  /-- The costs of the operations of the target group, with its equality test. -/
  cT : OpCost
  /-- The steps of a pairing. -/
  pair : ℕ

/-! ## The operations as a context of D -/

/-- The group operations at `g` (multiplication, inverse, unit, innermost first) in front of the
context `Γ`. -/
abbrev opsCtx (g : FTy) (Γ : List Ty) : List Ty :=
  .arr (.prod (el g) (el g)) (el g) :: .arr (el g) (el g) :: el g :: Γ

/-- The type of the pairing. -/
abbrev pairTy (g1 g2 gT : FTy) : Ty := .arr (.prod (el g1) (el g2)) (el gT)

/-- The context of a bilinear group: the pairing, then the operations of `g1`, `g2` and
`gT`. -/
abbrev pairCtx (g1 g2 gT : FTy) : List Ty :=
  pairTy g1 g2 gT :: opsCtx g1 (opsCtx g2 (opsCtx gT []))

/-- The context of a bilinear group with an equality test at the target group, innermost. -/
abbrev pairEqCtx (g1 g2 gT : FTy) : List Ty :=
  .arr (.prod (el gT) (el gT)) .bool :: pairCtx g1 g2 gT

/-- The environment `ρ` extended by the group operations `M` at the costs `c`. -/
def opsEnv (g : FTy) (M : GrpOps g.den) (c : OpCost) {Γ : List Ty} (ρ : Env Γ) :
    Env (opsCtx g Γ) :=
  Env.cons (τ := .arr (.prod (el g) (el g)) (el g))
    (fun p : g.den × g.den => opT c.mul (M.mul p.1 p.2))
    (Env.cons (τ := .arr (el g) (el g)) (fun a : g.den => opT c.inv (M.inv a))
      (Env.cons (τ := el g) M.one ρ))

/-- The pairing `e` at `k` steps. -/
def pairOp {g1 g2 gT : FTy} (e : g1.den → g2.den → gT.den) (k : ℕ) : Val (pairTy g1 g2 gT) :=
  fun p : g1.den × g2.den => opT k (e p.1 p.2)

/-- The environment of the bilinear operations `A` at the costs `c`. -/
def pairEnv {g1 g2 gT : FTy} (A : BilOps g1 g2 gT) (c : PairCost) : Env (pairCtx g1 g2 gT) :=
  Env.cons (τ := pairTy g1 g2 gT) (pairOp A.e c.pair)
    (opsEnv g1 A.op1 c.c1 (opsEnv g2 A.op2 c.c2 (opsEnv gT A.opT c.cT Env.nil)))

/-- The environment of the bilinear operations `A` and the equality test at the target group. -/
def pairEqEnv {g1 g2 gT : FTy} (A : BilOps g1 g2 gT) (c : PairCost) :
    Env (pairEqCtx g1 g2 gT) :=
  Env.cons (eqOp gT c.cT.eq) (pairEnv A c)

/-- The environment of the bilinear operations `A` with an input element of each source group. -/
def pairEnv₂ {g1 g2 gT : FTy} (A : BilOps g1 g2 gT) (c : PairCost) (x : g1.den) (y : g2.den) :
    Env (el g1 :: el g2 :: pairCtx g1 g2 gT) :=
  Env.cons (τ := el g1) x (Env.cons (τ := el g2) y (pairEnv A c))

/-! ## The base relation of three maps -/

/-- Three finite ground types that are pairwise distinct. -/
structure Distinct (g1 g2 gT : FTy) : Prop where
  /-- The source groups differ. -/
  ne12 : g1 ≠ g2
  /-- The first source group differs from the target group. -/
  ne1T : g1 ≠ gT
  /-- The second source group differs from the target group. -/
  ne2T : g2 ≠ gT

/-- The graph of `φ1` at `g1`, of `φ2` at `g2`, of `φT` at `gT`, and equality at every
other finite ground type. -/
def pairRel (g1 g2 gT : FTy) (φ1 : g1.den → g1.den) (φ2 : g2.den → g2.den)
    (φT : gT.den → gT.den) : BRel := BRel.ofBase fun f a b =>
  if h1 : f = g1 then φ1 (cast (congrArg FTy.den h1) a) = cast (congrArg FTy.den h1) b
  else if h2 : f = g2 then φ2 (cast (congrArg FTy.den h2) a) = cast (congrArg FTy.den h2) b
  else if hT : f = gT then φT (cast (congrArg FTy.den hT) a) = cast (congrArg FTy.den hT) b
  else a = b

variable {g1 g2 gT : FTy} {φ1 : g1.den → g1.den} {φ2 : g2.den → g2.den} {φT : gT.den → gT.den}

/-- At the first source group, the base relation is the graph of `φ1`. -/
theorem pairRel_g1 {a b : g1.den} : pairRel g1 g2 gT φ1 φ2 φT g1 a b ↔ φ1 a = b := by
  simp [pairRel]

/-- At the second source group, the base relation is the graph of `φ2`. -/
theorem pairRel_g2 (hd : Distinct g1 g2 gT) {a b : g2.den} :
    pairRel g1 g2 gT φ1 φ2 φT g2 a b ↔ φ2 a = b := by
  simp [pairRel, hd.ne12.symm]

/-- At the target group, the base relation is the graph of `φT`. -/
theorem pairRel_gT (hd : Distinct g1 g2 gT) {a b : gT.den} :
    pairRel g1 g2 gT φ1 φ2 φT gT a b ↔ φT a = b := by
  simp [pairRel, hd.ne1T.symm, hd.ne2T.symm]

/-- Away from the three groups, the base relation is equality. -/
theorem pairRel_of_ne {f : FTy} (h1 : f ≠ g1) (h2 : f ≠ g2) (hT : f ≠ gT) {a b : f.den} :
    pairRel g1 g2 gT φ1 φ2 φT f a b ↔ a = b := by
  simp [pairRel, h1, h2, hT]

/-! ## The free theorem -/

/-- The group operations of two representations, related by the graph of a homomorphism at the
base relation, extend related environments to related environments. -/
theorem opsEnv_rel {R : BRel} {g : FTy} {φ : g.den → g.den} {M N : GrpOps g.den}
    (hR : ∀ a b : g.den, R g a b ↔ φ a = b) (hφ : M.IsHom N φ) (c : OpCost) {Γ : List Ty}
    {ρ δ : Env Γ} (h : EnvRelB R ρ δ) : EnvRelB R (opsEnv g M c ρ) (opsEnv g N c δ) := by
  refine ((h.cons ?_).cons ?_).cons ?_
  · exact (hR _ _).2 hφ.map_one
  · intro (u : g.den) (v : g.den) huv
    have e : φ u = v := (hR _ _).1 huv
    exact stepN_lift (.ret ((hR _ _).2 (show φ (M.inv u) = N.inv v by
      rw [hφ.map_inv, e]))) _
  · intro (u : g.den × g.den) (v : g.den × g.den) huv
    obtain ⟨h1, h2⟩ := huv
    have e1 : φ u.1 = v.1 := (hR _ _).1 h1
    have e2 : φ u.2 = v.2 := (hR _ _).1 h2
    exact stepN_lift (.ret ((hR _ _).2 (show φ (M.mul u.1 u.2) = N.mul v.1 v.2 by
      rw [hφ.map_mul, e1, e2]))) _

variable {A B : BilOps g1 g2 gT}

/-- The operations of two representations of a bilinear group are related by the graph of a
homomorphism of bilinear operations. -/
theorem pairEnv_rel (hd : Distinct g1 g2 gT) (hφ : A.IsHom B φ1 φ2 φT) (c : PairCost) :
    EnvRelB (pairRel g1 g2 gT φ1 φ2 φT) (pairEnv A c) (pairEnv B c) := by
  have h0 : EnvRelB (pairRel g1 g2 gT φ1 φ2 φT) Env.nil Env.nil := by
    intro τ x
    cases x
  refine EnvRelB.cons
    (opsEnv_rel (fun _ _ => pairRel_g1) hφ.hom1 c.c1
      (opsEnv_rel (fun _ _ => pairRel_g2 hd) hφ.hom2 c.c2
        (opsEnv_rel (fun _ _ => pairRel_gT hd) hφ.homT c.cT h0))) ?_
  intro (u : g1.den × g2.den) (v : g1.den × g2.den) huv
  obtain ⟨h1, h2⟩ := huv
  have e1 : φ1 u.1 = v.1 := pairRel_g1.1 h1
  have e2 : φ2 u.2 = v.2 := (pairRel_g2 hd).1 h2
  exact stepN_lift (.ret ((pairRel_gT hd).2 (show φT (A.e u.1 u.2) = B.e v.1 v.2 by
    rw [hφ.map_e, e1, e2]))) _

/-- The operations and equality tests of two representations of a bilinear group are related
by the graph of a homomorphism that is injective at the target group, when no group is
`bool`. -/
theorem pairEqEnv_rel (hd : Distinct g1 g2 gT) (hφ : A.IsHom B φ1 φ2 φT)
    (hinj : Function.Injective φT) (hb1 : FTy.bool ≠ g1) (hb2 : FTy.bool ≠ g2)
    (hbT : FTy.bool ≠ gT) (c : PairCost) :
    EnvRelB (pairRel g1 g2 gT φ1 φ2 φT) (pairEqEnv A c) (pairEqEnv B c) := by
  refine EnvRelB.cons (pairEnv_rel hd hφ c) ?_
  intro (u : gT.den × gT.den) (v : gT.den × gT.den) huv
  obtain ⟨h1, h2⟩ := huv
  have e1 : φT u.1 = v.1 := (pairRel_gT hd).1 h1
  have e2 : φT u.2 = v.2 := (pairRel_gT hd).1 h2
  refine stepN_lift (.ret ((pairRel_of_ne hb1 hb2 hbT).2 (show
    @decide (u.1 = u.2) (gT.decEq u.1 u.2) = @decide (v.1 = v.2) (gT.decEq v.1 v.2) from ?_))) _
  rw [← e1, ← e2]
  exact decide_eq_decide.2 hinj.eq_iff.symm

/-- The free theorem of a generic bilinear-group algorithm: a term over the bilinear operations
that respects the graph of a homomorphism gives related results at equal cost on the two
representations. -/
theorem pair_free (hd : Distinct g1 g2 gT) (hφ : A.IsHom B φ1 φ2 φT) (c : PairCost) {τ : Ty}
    (t : Tm (pairCtx g1 g2 gT) τ) (ht : t.RespB (pairRel g1 g2 gT φ1 φ2 φT)) :
    CTree.Lift (Ty.relB (pairRel g1 g2 gT φ1 φ2 φT) τ) (t.eval (pairEnv A c))
        (t.eval (pairEnv B c)) ∧
      (t.eval (pairEnv A c)).cost = (t.eval (pairEnv B c)).cost :=
  t.abstraction_cost ht (pairEnv_rel hd hφ c)

/-- The free theorem of a generic bilinear-group algorithm with equality tests at the target
group, for a homomorphism injective at the target group and groups other than `bool`. -/
theorem pairEq_free (hd : Distinct g1 g2 gT) (hφ : A.IsHom B φ1 φ2 φT)
    (hinj : Function.Injective φT) (hb1 : FTy.bool ≠ g1) (hb2 : FTy.bool ≠ g2)
    (hbT : FTy.bool ≠ gT) (c : PairCost) {τ : Ty} (t : Tm (pairEqCtx g1 g2 gT) τ)
    (ht : t.RespB (pairRel g1 g2 gT φ1 φ2 φT)) :
    CTree.Lift (Ty.relB (pairRel g1 g2 gT φ1 φ2 φT) τ) (t.eval (pairEqEnv A c))
        (t.eval (pairEqEnv B c)) ∧
      (t.eval (pairEqEnv A c)).cost = (t.eval (pairEqEnv B c)).cost :=
  t.abstraction_cost ht (pairEqEnv_rel hd hφ hinj hb1 hb2 hbT c)

/-- A generic bilinear-group algorithm with one input in each source group and a result in the
target group commutes with a homomorphism: on the inputs `φ1 x`, `φ2 y` over `B` it returns,
at equal cost and through the same effects, the image under `φT` of its result on `x`, `y`
over `A`. -/
theorem pair_commute (hd : Distinct g1 g2 gT) (hφ : A.IsHom B φ1 φ2 φT) (c : PairCost)
    (t : Tm (el g1 :: el g2 :: pairCtx g1 g2 gT) (el gT))
    (ht : t.RespB (pairRel g1 g2 gT φ1 φ2 φT)) (x : g1.den) (y : g2.den) :
    CTree.Lift (fun a b => φT a = b) (t.eval (pairEnv₂ A c x y))
        (t.eval (pairEnv₂ B c (φ1 x) (φ2 y))) ∧
      (t.eval (pairEnv₂ A c x y)).cost = (t.eval (pairEnv₂ B c (φ1 x) (φ2 y))).cost := by
  have h := t.abstraction_cost ht (ρ := pairEnv₂ A c x y) (δ := pairEnv₂ B c (φ1 x) (φ2 y))
    (((pairEnv_rel hd hφ c).cons (τ := el g2) (u := y) (v := φ2 y) ((pairRel_g2 hd).2 rfl)).cons
      (τ := el g1) (u := x) (v := φ1 x) (pairRel_g1.2 rfl))
  exact ⟨CTree.Lift.mono (fun _ _ hab => (pairRel_gT hd).1 hab) h.1, h.2⟩

/-! ## The pairing-product check -/

/-- The context of the pairing-product check: the inputs `a : g1`, `b : g2`, `c : g1`,
`d : g2`, innermost first, then the equality test and the bilinear operations. -/
abbrev checkCtx (g1 g2 gT : FTy) : List Ty :=
  el g1 :: el g2 :: el g1 :: el g2 :: pairEqCtx g1 g2 gT

/-- The pairing-product check `e(a, b) = e(c, d)` as a term over its inputs and the bilinear
operations. -/
def checkT (g1 g2 gT : FTy) : Tm (checkCtx g1 g2 gT) .bool :=
  .app (.var (.there (.there (.there (.there .here)))))
    (.pair (.app (.var (.there (.there (.there (.there (.there .here))))))
        (.pair (.var .here) (.var (.there .here))))
      (.app (.var (.there (.there (.there (.there (.there .here))))))
        (.pair (.var (.there (.there .here))) (.var (.there (.there (.there .here)))))))

/-- The environment of the pairing-product check on the inputs `a`, `b`, `a'`, `b'` over the
bilinear operations `A` at the costs `c`. -/
def checkEnv (A : BilOps g1 g2 gT) (c : PairCost) (a : g1.den) (b : g2.den) (a' : g1.den)
    (b' : g2.den) : Env (checkCtx g1 g2 gT) :=
  Env.cons (τ := el g1) a (Env.cons (τ := el g2) b
    (Env.cons (τ := el g1) a' (Env.cons (τ := el g2) b' (pairEqEnv A c))))

private theorem stepN_stepN {α : Type} (m k : ℕ) (t : CTree α) :
    stepN CTree.tick m (stepN CTree.tick k t) = stepN CTree.tick (m + k) t := by
  induction m with
  | zero => simp [stepN]
  | succ m ih => rw [Nat.add_right_comm]; exact congrArg CTree.tick ih

/-- The pairing-product check returns the test `e(a, b) = e(a', b')` after two pairings, one
equality test and three steps of application. -/
theorem checkT_eval (c : PairCost) (a : g1.den) (b : g2.den) (a' : g1.den) (b' : g2.den) :
    (checkT g1 g2 gT).eval (checkEnv A c a b a' b') =
      stepN CTree.tick (2 * c.pair + c.cT.eq + 3)
        (CTree.ret (α := Val .bool) (@decide (A.e a b = A.e a' b') (gT.decEq _ _))) := by
  change ((CTree.tick (stepN CTree.tick c.pair (CTree.ret (A.e a b)))).bind
      (fun u => (CTree.tick (stepN CTree.tick c.pair (CTree.ret (A.e a' b')))).bind
        (fun v => CTree.ret (u, v)))).bind
      (fun p : gT.den × gT.den => CTree.tick (stepN CTree.tick c.cT.eq
        (CTree.ret (α := Val .bool) (@decide (p.1 = p.2) (gT.decEq p.1 p.2))))) = _
  simp only [CTree.bind_tick, stepN_tick_bind, CTree.bind_ret]
  rw [show 2 * c.pair + c.cT.eq + 3 = 1 + (c.pair + (1 + (c.pair + (1 + c.cT.eq)))) by omega,
    ← stepN_stepN, ← stepN_stepN, ← stepN_stepN, ← stepN_stepN, ← stepN_stepN]
  rfl

/-- The number of steps of the pairing-product check. -/
theorem checkT_cost (c : PairCost) (a : g1.den) (b : g2.den) (a' : g1.den) (b' : g2.den) :
    ((checkT g1 g2 gT).eval (checkEnv A c a b a' b')).cost = 2 * c.pair + c.cT.eq + 3 := by
  rw [checkT_eval]
  exact (cost_stepN_tick (α := Bool) _ _).trans (Nat.add_zero _)

/-- The pairing-product check respects every base relation: it uses the groups only through
the operations of its context. -/
theorem checkT_respB (R : BRel) : (checkT g1 g2 gT).RespB R := by
  simp [checkT, Tm.RespB]

/-- The pairing-product check gives the same answer, at equal cost, on the images of its inputs
under a homomorphism of bilinear operations that is injective at the target group, when no group
is `bool`. -/
theorem checkT_commute (hd : Distinct g1 g2 gT) (hφ : A.IsHom B φ1 φ2 φT)
    (hinj : Function.Injective φT) (hb1 : FTy.bool ≠ g1) (hb2 : FTy.bool ≠ g2)
    (hbT : FTy.bool ≠ gT) (c : PairCost) (a : g1.den) (b : g2.den) (a' : g1.den)
    (b' : g2.den) :
    CTree.Lift Eq ((checkT g1 g2 gT).eval (checkEnv A c a b a' b'))
        ((checkT g1 g2 gT).eval (checkEnv B c (φ1 a) (φ2 b) (φ1 a') (φ2 b'))) ∧
      ((checkT g1 g2 gT).eval (checkEnv A c a b a' b')).cost =
        ((checkT g1 g2 gT).eval (checkEnv B c (φ1 a) (φ2 b) (φ1 a') (φ2 b'))).cost := by
  have hρ : EnvRelB (pairRel g1 g2 gT φ1 φ2 φT) (checkEnv A c a b a' b')
      (checkEnv B c (φ1 a) (φ2 b) (φ1 a') (φ2 b')) :=
    ((((pairEqEnv_rel hd hφ hinj hb1 hb2 hbT c).cons (τ := el g2) (u := b')
      (v := φ2 b') ((pairRel_g2 hd).2 rfl)).cons (τ := el g1) (u := a') (v := φ1 a')
      (pairRel_g1.2 rfl)).cons (τ := el g2) (u := b) (v := φ2 b) ((pairRel_g2 hd).2 rfl)).cons
      (τ := el g1) (u := a) (v := φ1 a) (pairRel_g1.2 rfl)
  have h := (checkT g1 g2 gT).abstraction_cost (checkT_respB _) hρ
  exact ⟨CTree.Lift.mono (fun _ _ hab => (pairRel_of_ne hb1 hb2 hbT).1 hab) h.1, h.2⟩

end PairingFree

end CatCrypt.Complexity.D
