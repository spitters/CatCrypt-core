/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostCore
public import CatCryptCore.XDijkstra.XCostMonadModel
public import CatCryptCore.Container.GodelFibrationW
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Graded Kleisli time and Diller–Nahm demand as cost gradings

The graded monads of timed trees `TimedM` and of tick-state programs `CostM` grade the Kleisli
categories of `SPComp` and of `TickM σ`: an arrow has grade `n` when it is the erasure of an
arrow into the graded monad at index `n`. Both gradings are the gradings by the cost models of
the two monads (`costModelGrading`).

The cost soundness `CostSound σ τ p k` of a Diller–Nahm morphism (a target position of time `n`
demands at most `k n` source positions, each of time `p n`) grades the Diller–Nahm category of
containers with upward closed time assignments by the pairs `(p, k)`, composed as
`(p₁ ∘ p₂, n ↦ k₂ n * k₁ (p₂ n))`. An efficient realiser of concrete UC emulation is a costed
morphism of this grading. At the cost bound of the cost model of `SPComp` for adversaries and
for the distinguishers of environments, efficient realisers compose with no hypothesis on the
environment times, and an environment with a time bound `EnvTimeBound` has a timed distinguisher.

A Diller–Nahm morphism is a morphism with expected demands whose weights are natural numbers:
a multiset is read as a finitely supported measure, and the reading preserves identities,
composites and prices.

## Main definitions

* `CatCrypt.Crypto.timedMGrading`, `CatCrypt.Crypto.costMGrading`: the gradings of the Kleisli
  categories by the graded monads `TimedM` and `CostM σ`.
* `CatCrypt.Crypto.DNTimedObj`, `CatCrypt.Crypto.DNTimed`: containers with an upward closed
  time assignment, with the Diller–Nahm morphisms.
* `CatCrypt.Crypto.DNGrade`: the monoid of demand grades `(p, k)`.
* `CatCrypt.Crypto.costSoundGrading`: the grading of `DNTimed` by `CostSound`.
* `CatCrypt.Crypto.UCDialectica.EffRealiserK`: an efficient realiser at the cost bound of the
  cost model of `SPComp`.
* `CatCrypt.Container.EDNLens.ofDNLens`: a Diller–Nahm morphism as a morphism with expected
  demands.

## Main results

* `CatCrypt.Crypto.timedMGrading_costed_iff`: the grading by `TimedM` is the grading by the cost
  model of `SPComp`.
* `CatCrypt.Crypto.costMGrading_costed_iff`: the grading by `CostM σ` is the grading by the
  cost model of `TickM σ`.
* `CatCrypt.Crypto.UCDialectica.EffRealiserK.costed`: the realiser of an efficient realiser is a
  costed morphism of `costSoundGrading`.
* `CatCrypt.Crypto.UCDialectica.EffRealiserK.trans`: efficient realisers at the cost bound
  compose.
* `CatCrypt.Crypto.UCTransparent.EnvTimeBound.envDistTime`: the distinguisher of an environment
  with a time bound `(n, o, q, tD)` has time `tD`.
* `CatCrypt.Container.EDNLens.ofDNLens_id`, `CatCrypt.Container.EDNLens.ofDNLens_comp`,
  `CatCrypt.Container.EDNLens.price_ofDNLens`: the reading of multisets as measures is a functor
  and preserves prices.

## References

* S. Katsumata, *Parametric effect monads and semantics of effect systems*, POPL 2014.
* S. Moss, T. von Glehn, *Dialectica models of type theory*, LICS 2018.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace CatCrypt.Crypto

open CategoryTheory UCMonad CatCrypt.Core CatCrypt.XDijkstra CatCrypt.Container PFunctor

/-! ## Graded Kleisli time -/

section Graded

/-- An arrow of `SPComp` is the erasure of an arrow into `TimedM n` iff its cost is at most
`n`. -/
theorem timedM_iff_costBounded {α β : Type} (f : α → SPComp β) (n : ℕ) :
    (∃ k : α → TimedM n β, ∀ a, (k a).erase.compile = f a) ↔ costBounded (T := SPComp) n f := by
  have h := costBounded_timeCostModel_iff f n
  rw [timeCostModel_eq] at h
  exact h.symm

/-- The grading of `KleisliCat SPComp` by the graded monad `TimedM`: an arrow has grade `n`
when it is the erasure of an arrow into `TimedM n`. -/
noncomputable def timedMGrading : CostGrading (KleisliCat SPComp) ℕ where
  Costed {X Y} f n := ∃ k : X → TimedM n Y, ∀ a, (k a).erase.compile = f a
  unit := 0
  overhead := 0
  mono h hle := (timedM_iff_costBounded _ _).2 (costBounded_mono hle
    ((timedM_iff_costBounded _ _).1 h))
  id_mem _ := (timedM_iff_costBounded _ _).2 costBounded_pure
  comp_mem {_ _ _ f f' g g'} hf hg := by
    have h := costBounded_bind ((timedM_iff_costBounded f g).1 hf)
      ((timedM_iff_costBounded f' g').1 hg)
    exact (timedM_iff_costBounded _ _).2 h

/-- The grading by `TimedM` is the grading by the cost model of `SPComp`. -/
theorem timedMGrading_costed_iff {α β : Type} (f : α → SPComp β) (n : ℕ) :
    timedMGrading.Costed (X := α) (Y := β) f n ↔
      (costModelGrading SPComp).Costed (X := α) (Y := β) f n :=
  timedM_iff_costBounded f n

variable (σ : Type)

/-- An arrow of `TickM σ` is the forgetful image of an arrow into `CostM σ n` iff its cost is at
most `n`. -/
theorem costM_iff_costBounded {α β : Type} (f : α → TickM σ β) (n : ℕ) :
    (∃ k : α → CostM σ n β, ∀ a, (k a).toTickM = f a) ↔ costBounded n f := by
  constructor
  · rintro ⟨k, hk⟩
    have h := CostM.costBounded_toTickM k
    have e : (fun a => (k a).toTickM) = f := funext hk
    rw [e] at h
    exact h
  · intro h
    exact ⟨costBoundedEquiv ⟨f, h⟩, fun a => rfl⟩

/-- The grading of `KleisliCat (TickM σ)` by the graded monad `CostM σ`: an arrow has grade `n`
when it is the forgetful image of an arrow into `CostM σ n`. -/
noncomputable def costMGrading : CostGrading (KleisliCat (TickM σ)) ℕ where
  Costed {X Y} f n := ∃ k : X → CostM σ n Y, ∀ a, (k a).toTickM = f a
  unit := 0
  overhead := 0
  mono h hle := (costM_iff_costBounded σ _ _).2 (costBounded_mono hle
    ((costM_iff_costBounded σ _ _).1 h))
  id_mem _ := (costM_iff_costBounded σ _ _).2 costBounded_pure
  comp_mem {_ _ _ f f' g g'} hf hg := by
    have h := costBounded_bind ((costM_iff_costBounded σ f g).1 hf)
      ((costM_iff_costBounded σ f' g').1 hg)
    exact (costM_iff_costBounded σ _ _).2 h

/-- The grading by `CostM σ` is the grading by the cost model of `TickM σ`. -/
theorem costMGrading_costed_iff {α β : Type} (f : α → TickM σ β) (n : ℕ) :
    (costMGrading σ).Costed (X := α) (Y := β) f n ↔
      (costModelGrading (TickM σ)).Costed (X := α) (Y := β) f n :=
  costM_iff_costBounded σ f n

end Graded

/-! ## Cost soundness of Diller–Nahm morphisms -/

section DN

/-- A container with an upward closed time assignment on its positions. -/
structure DNTimedObj : Type (max (u + 1) (v + 1)) where
  /-- The container. -/
  poly : PFunctor.{u, v}
  /-- The time assignment. -/
  time : TimeOf poly
  /-- The time assignment is upward closed. -/
  mono : ∀ a x m n, m ≤ n → time a x m → time a x n

set_option linter.checkUnivs false in
/-- The containers with upward closed time assignments, with the Diller–Nahm morphisms of the
underlying containers. -/
abbrev DNTimed : Type (max (u + 1) (v + 1)) :=
  InducedCategory DNCat.{u, v} fun X : DNTimedObj.{u, v} => DNCat.of X.poly

/-- A demand grade: a challenge of time `n` demands at most `size n` challenges, each of time
`time n`. -/
@[ext]
structure DNGrade where
  /-- The time of a demanded challenge. -/
  time : ℕ → ℕ
  /-- The number of demanded challenges. -/
  size : ℕ → ℕ

namespace DNGrade

/-- The pointwise order of demand grades. -/
instance : Preorder DNGrade where
  le g g' := (∀ n, g.time n ≤ g'.time n) ∧ ∀ n, g.size n ≤ g'.size n
  le_refl _ := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h k := ⟨fun n => (h.1 n).trans (k.1 n), fun n => (h.2 n).trans (k.2 n)⟩

/-- The composite of demand grades, written additively: the grade of a composite `f ≫ f'` at
grades `g` of `f` and `g'` of `f'`. The sum is not commutative. -/
instance : Add DNGrade :=
  ⟨fun g g' => ⟨g.time ∘ g'.time, fun n => g'.size n * g.size (g'.time n)⟩⟩

/-- The grade of the identity: time unchanged, one challenge. -/
instance : Zero DNGrade := ⟨⟨id, fun _ => 1⟩⟩

/-- The monoid of demand grades, written additively. -/
instance : AddMonoid DNGrade where
  add_assoc _ _ _ := by
    ext n
    · rfl
    · exact (Nat.mul_assoc _ _ _).symm
  zero_add _ := by
    ext n
    · rfl
    · exact Nat.mul_one _
  add_zero _ := by
    ext n
    · rfl
    · exact Nat.one_mul _
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

end DNGrade

/-- The grading of `DNTimed` by cost soundness: a morphism has grade `g` when a target position
of time `n` demands at most `g.size n` source positions, each of time `g.time n`. -/
def costSoundGrading : CostGrading DNTimed.{u, v} DNGrade where
  Costed {X Y} f g := CostSound X.time Y.time g.time g.size (f.hom : DNLens X.poly Y.poly)
  unit := 0
  overhead := 0
  mono {X Y} _ _ _ h hle := by
    intro u y n hy
    obtain ⟨hk, hall⟩ := h u y n hy
    exact ⟨hk.trans (hle.2 n), fun x hx => X.mono u x _ _ (hle.1 n) (hall x hx)⟩
  id_mem X := CostSound.id X.time
  comp_mem hf hg := by
    have h := CostSound.comp hf hg
    rw [add_zero]
    exact h

end DN

end CatCrypt.Crypto

/-! ## Efficient realisers -/

namespace CatCrypt.Crypto.UCDialectica

open CategoryTheory UCMonad CatCrypt.Core CatCrypt.Container CatCrypt.Crypto.UCConcrete PFunctor
open scoped ENNReal

/-- The time of an environment: the cost bound of its distinguisher. -/
def envDistTime {α β : Type} (Z : Env α β) (t : ℕ) : Prop :=
  costBounded (T := SPComp) t Z.dist

/-- An environment with a time bound `(n, o, q, tD)` whose distinguisher trees have bounded families
of continuation times has a distinguisher of time at most `tD`. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.EnvTimeBound.envDistTime {ζ E O : Type}
    {Z : Env (UCTransparent.Strat ζ E O) ζ} {ZT : UCTransparent.Strat.Timed ζ E O}
    {ZE : Env.Timed (UCTransparent.Strat ζ E O) ζ} {n o q tD : ℕ}
    (h : UCTransparent.EnvTimeBound Z ZT ZE n o q tD) (hb : ∀ z, (ZE.dist z).TimeBdd) :
    envDistTime Z tD :=
  (spKleisliTime_iff_costBounded _ _).1 ⟨fun z => (ZE.distCost z, ZE.dist z), fun z =>
    (congrArg (fun W => W.dist z) h.env_erases).symm, h.dist_le, hb⟩

/-- An efficient realiser at the cost bound of the cost model of `SPComp`: adversaries are timed
by their cost bound, environments by the cost bound of their distinguisher. -/
abbrev EffRealiserK (spec : UCSpec.{0, 0, 0, 0, 0})
    (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if)) {C : Type w} (e : C → ℝ≥0∞)
    (σ : C → ℕ → Prop) (p k : ℕ → ℕ) : Type w :=
  EffRealiser spec π F e σ (fun A t => costBounded t A) (fun Z t => envDistTime Z t) p k

/-- Efficient realisers at the cost bound compose, when the first simulator map sends an
adversary of time `n` to a simulator of time `q n`. -/
noncomputable def EffRealiserK.trans {hon out view leak₁ leak₂ leak₃ : Type}
    {C : Type w} {π₁ : hon → SPComp (out ⊕ leak₁)} {π₂ : hon → SPComp (out ⊕ leak₂)}
    {π₃ : hon → SPComp (out ⊕ leak₃)} {e : C → ℝ≥0∞} {σ : C → ℕ → Prop} {p₁ k₁ p₂ k₂ : ℕ → ℕ}
    (r₁ : EffRealiserK ⟨hon, out, leak₁, leak₂, view⟩ π₁ π₂ e σ p₁ k₁)
    (r₂ : EffRealiserK ⟨hon, out, leak₂, leak₃, view⟩ π₂ π₃ e σ p₂ k₂) (q : ℕ → ℕ)
    (hσ : ∀ x m n, m ≤ n → σ x m → σ x n) (hq : ∀ n, n ≤ q n)
    (hs : ∀ A n, costBounded n A → costBounded (q n) (r₁.sim A)) :
    EffRealiserK ⟨hon, out, leak₁, leak₃, view⟩ π₁ π₃ e σ (fun n => max (p₁ n) (p₂ (q n)))
      (fun n => k₁ n + k₂ (q n)) :=
  EffRealiser.trans r₁ r₂ q hσ (fun _ _ _ h hZ => costBounded_mono h hZ) hq hs

/-- The object of primitive challenges of a realiser, with an upward closed time. -/
def primObj {C : Type} (σ : C → ℕ → Prop) (hσ : ∀ x m n, m ≤ n → σ x m → σ x n) :
    DNTimedObj.{0, 0} :=
  ⟨monomial PUnit.{1} C, fun _ => σ, fun _ => hσ⟩

/-- The UC object of `spec` at the cost bound of adversaries and of distinguishers. -/
def ucObjK (spec : UCSpec.{0, 0, 0, 0, 0}) : DNTimedObj.{0, 0} :=
  ⟨ucPoly spec, ucTime spec (fun A t => costBounded t A) (fun Z t => envDistTime Z t),
    fun _ _ _ _ h hx => ⟨costBounded_mono h hx.1, costBounded_mono h hx.2⟩⟩

/-- The realiser of an efficient realiser at the cost bound is a costed morphism of
`costSoundGrading` at the grade `(p, k)`. -/
theorem EffRealiserK.costed {spec : UCSpec.{0, 0, 0, 0, 0}}
    {π : spec.hon → SPComp (spec.out ⊕ spec.leak)} {F : spec.hon → SPComp (spec.out ⊕ spec.sim_if)}
    {C : Type} {e : C → ℝ≥0∞} {σ : C → ℕ → Prop} {p k : ℕ → ℕ}
    (r : EffRealiserK spec π F e σ p k) (hσ : ∀ x m n, m ≤ n → σ x m → σ x n) :
    costSoundGrading.Costed (X := primObj σ hσ) (Y := ucObjK spec)
      ⟨realiser spec r.sim r.demand⟩ ⟨p, k⟩ :=
  r.cost

end CatCrypt.Crypto.UCDialectica

/-! ## Diller–Nahm morphisms as morphisms with expected demands -/

namespace CatCrypt.Container.EDNLens

open PFunctor
open scoped NNReal

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}

/-- A Diller–Nahm morphism as a morphism with expected demands: a multiset of positions is a
finitely supported measure with natural weights. -/
noncomputable def ofDNLens (g : DNLens P Q) : EDNLens P Q where
  toFunA := g.toFunA
  toFunB a y := WMeasure.ofMultiset (g.toFunB a y)

/-- The reading of multisets as measures preserves the identity. -/
theorem ofDNLens_id : ofDNLens (DNLens.id P) = EDNLens.id P :=
  EDNLens.ext (fun _ => rfl) fun _ y => WMeasure.ofMultiset_singleton y

/-- The reading of multisets as measures preserves composites. -/
theorem ofDNLens_comp (g : DNLens Q R) (f : DNLens P Q) :
    ofDNLens (DNLens.comp g f) = (ofDNLens g).comp (ofDNLens f) :=
  EDNLens.ext (fun _ => rfl) fun _ _ => WMeasure.ofMultiset_bind _ _

/-- The expected price of a Diller–Nahm morphism is the sum of the prices of its demand. -/
theorem price_ofDNLens (g : DNLens P Q) (p : ∀ a, P.B a → ℝ≥0) (a : P.A)
    (y : Q.B (g.toFunA a)) : (ofDNLens g).price p a y = ((g.toFunB a y).map (p a)).sum := by
  simp [price, ofDNLens, WMeasure.ofMultiset, map_multiset_sum, Multiset.map_map,
    Finsupp.linearCombination_single]

/-- At natural prices the expected price of a Diller–Nahm morphism is its price. -/
theorem price_ofDNLens_natCast (g : DNLens P Q) (p : ∀ a, P.B a → ℕ) (a : P.A)
    (y : Q.B (g.toFunA a)) :
    (ofDNLens g).price (fun a x => (p a x : ℝ≥0)) a y = (g.price p a y : ℝ≥0) := by
  rw [price_ofDNLens, DNLens.price, Nat.cast_multiset_sum, Multiset.map_map]
  rfl

end CatCrypt.Container.EDNLens
