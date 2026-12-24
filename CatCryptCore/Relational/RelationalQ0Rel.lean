/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Relational.RelationalQ0

/-!
# Graded relational liftings parametric in a relation algebra

`RelQ0Lift T` (`RelationalQ0.lean`) relates computations along classical relations
`α → β → Prop`. This file states the same four laws over an abstract relation algebra:
for each pair of types a complete lattice `Rel α β` of relations with converse, composition
and a graph map from functions, together with a classical shadow `Holds R a b`, the
proposition that the relation `R` relates the points `a` and `b`. The pure and bind laws of
a lifting are stated through the shadow; relation monotonicity is the lattice order.

Classical relations form the instance `PropRel`, whose shadow is the relation itself; at
`PropRel` the parametric class and `RelQ0Lift` are interconvertible, and the conversions are
mutually inverse. Every `RelQ0Lift` induces a lifting over every relation algebra by
pulling back along the shadow (`RelQ0LiftR.ofShadow`).

## Main definitions

* `RelAlgebra Rel` — relations as complete lattices with converse, composition, graph map
  and classical shadow.
* `PropRel` — classical relations `α → β → Prop`.
* `RelQ0LiftR Rel T` — a graded relational lifting of `T` along `Rel`.
* `RelQ0LiftR.ofShadow` — the lifting along `Rel` induced by a `RelQ0Lift`.
* `RelQ0LiftR.toRelQ0Lift` — the lifting at classical relations as a `RelQ0Lift`.

## Main results

* `RelQ0LiftR.liftR_propRel_iff` — at `PropRel` the induced lifting is the given one.
* `RelQ0LiftR.toRelQ0Lift_ofShadow`, `RelQ0LiftR.ofShadow_toRelQ0Lift` — the two conversions
  between `RelQ0Lift T` and `RelQ0LiftR PropRel T` are mutually inverse.

## References

* Weaver, N. — *Quantum relations*, Mem. AMS 215 (2012): relations as a lattice with
  converse, composition and graphs, the quantum instance being operator bimodules.
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for quantum programs*,
  POPL 2020: projective predicates on the tensor product as relations of a coupling logic.

Search words: relation algebra, allegory, quantum relation, classical shadow, relational
lifting, coupling, approximate relational logic.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt

open scoped ENNReal

/-- A **relation algebra** on types: for each pair of types a complete lattice `Rel α β` of
relations, with converse, composition and the graph of a function, and a classical shadow
`Holds R a b` (the relation `R` relates `a` to `b`). The shadow is monotone, sends graphs to
graphs of functions, converse to converse and composition into composition. The class states
no unit or associativity law for composition. -/
class RelAlgebra (Rel : Type → Type → Type) where
  /-- The lattice of relations between `α` and `β`. -/
  instLattice : ∀ α β, CompleteLattice (Rel α β)
  /-- The converse of a relation. -/
  conv : {α β : Type} → Rel α β → Rel β α
  /-- The composition of two relations. -/
  comp : {α β γ : Type} → Rel α β → Rel β γ → Rel α γ
  /-- The graph of a function. -/
  graph : {α β : Type} → (α → β) → Rel α β
  /-- The classical shadow: `R` relates the points `a` and `b`. -/
  Holds : {α β : Type} → Rel α β → α → β → Prop
  conv_conv : ∀ {α β : Type} (R : Rel α β), conv (conv R) = R
  conv_mono : ∀ {α β : Type} {R S : Rel α β}, R ≤ S → conv R ≤ conv S
  comp_mono : ∀ {α β γ : Type} {R R' : Rel α β} {S S' : Rel β γ},
    R ≤ R' → S ≤ S' → comp R S ≤ comp R' S'
  holds_mono : ∀ {α β : Type} {R S : Rel α β} {a : α} {b : β},
    R ≤ S → Holds R a b → Holds S a b
  holds_graph : ∀ {α β : Type} (f : α → β) (a : α) (b : β), Holds (graph f) a b ↔ f a = b
  holds_conv : ∀ {α β : Type} (R : Rel α β) (a : α) (b : β), Holds (conv R) b a ↔ Holds R a b
  holds_comp : ∀ {α β γ : Type} {R : Rel α β} {S : Rel β γ} {a : α} {b : β} {c : γ},
    Holds R a b → Holds S b c → Holds (comp R S) a c

attribute [instance_reducible, instance] RelAlgebra.instLattice


/-- **Classical relations** `α → β → Prop`, ordered by implication. -/
abbrev PropRel (α β : Type) : Type := α → β → Prop

/-- Classical relations as a relation algebra: converse swaps the arguments, composition is
the relational product, the graph of `f` is `f a = b`, and the shadow is the relation. -/
instance instRelAlgebraPropRel : RelAlgebra PropRel where
  instLattice _ _ := inferInstance
  conv R b a := R a b
  comp R S a c := ∃ b, R a b ∧ S b c
  graph f a b := f a = b
  Holds R a b := R a b
  conv_conv _ := rfl
  conv_mono h b a := h a b
  comp_mono hR hS a c := fun ⟨b, hab, hbc⟩ => ⟨b, hR a b hab, hS b c hbc⟩
  holds_mono h := h _ _
  holds_graph _ _ _ := Iff.rfl
  holds_conv _ _ _ := Iff.rfl
  holds_comp hab hbc := ⟨_, hab, hbc⟩

/-- A **graded relational lifting of `T` along the relation algebra `Rel`**: monad
operations `pure'`, `bind'` and a lifting `liftR ε R m₁ m₂` with the four laws of
`RelQ0Lift`, the pure and bind laws stated through the classical shadow `Holds`. -/
class RelQ0LiftR (Rel : Type → Type → Type) [RelAlgebra Rel] (T : Type → Type) where
  /-- The unit. -/
  pure' : {α : Type} → α → T α
  /-- The bind. -/
  bind' : {α β : Type} → T α → (α → T β) → T β
  /-- The graded lifting of a relation of `Rel` to computations. -/
  liftR : {α β : Type} → ℝ≥0∞ → Rel α β → T α → T β → Prop
  liftR_pure : ∀ {α β : Type} {a : α} {b : β} {R : Rel α β},
    RelAlgebra.Holds R a b → liftR 0 R (pure' a) (pure' b)
  liftR_bind : ∀ {α β α' β' : Type} {ε δ : ℝ≥0∞} {R : Rel α β} {S : Rel α' β'}
    {m₁ : T α} {m₂ : T β} {k₁ : α → T α'} {k₂ : β → T β'},
    liftR ε R m₁ m₂ → (∀ a b, RelAlgebra.Holds R a b → liftR δ S (k₁ a) (k₂ b)) →
    liftR (ε + δ) S (bind' m₁ k₁) (bind' m₂ k₂)
  liftR_mono_rel : ∀ {α β : Type} {ε : ℝ≥0∞} {R S : Rel α β} {m₁ : T α} {m₂ : T β},
    R ≤ S → liftR ε R m₁ m₂ → liftR ε S m₁ m₂
  liftR_mono_eps : ∀ {α β : Type} {ε ε' : ℝ≥0∞} {R : Rel α β} {m₁ : T α} {m₂ : T β},
    ε ≤ ε' → liftR ε R m₁ m₂ → liftR ε' R m₁ m₂

namespace RelQ0LiftR

/-- The lifting along a relation algebra induced by a `RelQ0Lift`: a relation `R` is lifted
as its classical shadow `Holds R`. -/
@[instance_reducible]
def ofShadow (Rel : Type → Type → Type) [RelAlgebra Rel] (T : Type → Type) [RelQ0Lift T] :
    RelQ0LiftR Rel T where
  pure' := RelQ0Lift.pure'
  bind' := RelQ0Lift.bind'
  liftR ε R m₁ m₂ := RelQ0Lift.liftR ε (RelAlgebra.Holds R) m₁ m₂
  liftR_pure h := RelQ0Lift.liftR_pure h
  liftR_bind hm hk := RelQ0Lift.liftR_bind hm hk
  liftR_mono_rel hRS h :=
    RelQ0Lift.liftR_mono_rel (fun _ _ hab => RelAlgebra.holds_mono hRS hab) h
  liftR_mono_eps hε h := RelQ0Lift.liftR_mono_eps hε h

/-- Every `RelQ0Lift` is a lifting along classical relations. -/
instance instOfRelQ0Lift (T : Type → Type) [RelQ0Lift T] : RelQ0LiftR PropRel T :=
  ofShadow PropRel T

/-- The unfolding lemma of `instOfRelQ0Lift`: at classical relations the lifting induced by a
`RelQ0Lift` is that lifting. -/
theorem liftR_propRel_iff {T : Type → Type} [RelQ0Lift T] {α β : Type} {ε : ℝ≥0∞}
    {R : α → β → Prop} {m₁ : T α} {m₂ : T β} :
    RelQ0LiftR.liftR (Rel := PropRel) ε R m₁ m₂ ↔ RelQ0Lift.liftR ε R m₁ m₂ :=
  Iff.rfl

/-- A lifting along classical relations is a `RelQ0Lift`. -/
@[instance_reducible]
def toRelQ0Lift {T : Type → Type} (L : RelQ0LiftR PropRel T) : RelQ0Lift T where
  pure' := L.pure'
  bind' := L.bind'
  liftR := L.liftR
  liftR_pure h := L.liftR_pure h
  liftR_bind hm hk := L.liftR_bind hm hk
  liftR_mono_rel hRS h := L.liftR_mono_rel (fun a b hab => hRS a b hab) h
  liftR_mono_eps hε h := L.liftR_mono_eps hε h

/-- Converting a `RelQ0Lift` to a lifting along classical relations and back is the
identity. -/
theorem toRelQ0Lift_ofShadow {T : Type → Type} (L : RelQ0Lift T) :
    toRelQ0Lift (@ofShadow PropRel _ T L) = L := by
  cases L
  rfl

/-- Converting a lifting along classical relations to a `RelQ0Lift` and back is the
identity. -/
theorem ofShadow_toRelQ0Lift {T : Type → Type} (L : RelQ0LiftR PropRel T) :
    @ofShadow PropRel _ T (toRelQ0Lift L) = L := by
  cases L
  rfl

end RelQ0LiftR

end CatCrypt
