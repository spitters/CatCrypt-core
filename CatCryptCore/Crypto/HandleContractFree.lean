/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HandleContract
public import CatCryptCore.Container.HFreeRelInversion
public import CatCryptCore.Container.RelLiftStateT

/-!
# The run rule of the handle contract in the relational model of containers

A program `KProg Q A β` is a tree of the free monad of the container with shapes `Q` and
positions `A`; its run against a provider step is the interpretation of the tree in the state
monad. The run rule `KProg.run_sim` is then the interpretation theorem `PFunctor.HFreeRel.liftM_rel`
at three data: the relational lifting of the state monad along a relation of states
(`stateRelLift`), the guarded identity relation of the container (`guardSig`), and the
abstraction theorem of the free monad at that relation (`hFreeRel_toFree_self`). The arrow form
`run_parametric` is the statement of Reynolds at the type of `fun st => p.run st`.

## Main definitions

* `KSig Q A` — the container with shapes `Q` and positions `A`
* `toFree`, `ofFree` — the isomorphism of `KProg Q A β` with the free monad of `KSig Q A`
* `stHandler` — the handler of `KSig Q A` in the state monad given by a provider step
* `stateRelLift R` — the relational lifting of the state monad along a relation of states
* `guardSig G` — the identity relation of `KSig Q A` restricted to the queries of `G`

## Main results

* `run_eq_liftM` — the run of a program is the interpretation of its tree in the state monad
* `hFreeRel_toFree_self` — a program is related to itself at the guarded identity exactly when
  its queries satisfy the guard
* `stepSimOn_iff_handlers` — per-query squares are the handler hypothesis of the interpretation
  theorem
* `run_sim_of_liftM_rel` — the run rule from `HFreeRel.liftM_rel`
* `stepSimOn_iff_liftFun`, `run_parametric` — the arrow form of squares and of the run rule
* `Threaded.eq_liftM` — the contract in the free-monad form
* `ofFree_toFree`, `toFree_ofFree` — the round trips
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HandleContract

open PFunctor

variable {Q A S S₁ S₂ β : Type}

/-- The container of a key interface: a shape per query, the answers as positions. -/
abbrev KSig (Q A : Type) : PFunctor.{0, 0} := ⟨Q, fun _ => A⟩

/-- A program as a tree of the free monad of `KSig Q A`. -/
def toFree : KProg Q A β → (KSig Q A).FreeM β
  | .ret b => .pure b
  | .query q k => .liftBind q fun a => toFree (k a)

/-- The program of a tree of the free monad of `KSig Q A`. -/
def ofFree : (KSig Q A).FreeM β → KProg Q A β
  | .pure b => .ret b
  | .liftBind q k => .query q fun a => ofFree (k a)

/-- Converting a program to a tree and back is the identity. -/
theorem ofFree_toFree (p : KProg Q A β) : ofFree (toFree p) = p := by
  induction p with
  | ret b => rfl
  | query q k ih => exact congrArg (KProg.query q) (funext ih)

/-- Converting a tree to a program and back is the identity. -/
theorem toFree_ofFree (x : (KSig Q A).FreeM β) : toFree (ofFree x) = x := by
  induction x with
  | pure b => rfl
  | lift_bind q k ih => exact congrArg (FreeM.liftBind q) (funext ih)

/-- The handler of `KSig Q A` in the state monad given by a provider step. -/
def stHandler (st : S → Q → A × S) : (q : Q) → StateM S A := fun q s => st s q

/-- The run of a program is the interpretation of its tree in the state monad. -/
theorem run_eq_liftM (st : S → Q → A × S) (p : KProg Q A β) (s : S) :
    p.run st s = FreeM.liftM (P := KSig Q A) (stHandler st) (toFree p) s := by
  induction p generalizing s with
  | ret b => rfl
  | query q k ih =>
    simp only [KProg.run, toFree, FreeM.liftM, ih]
    rfl

/-- The relational lifting of the state monads along a relation `R` of states: from related
states, results related by the given relation and related states. It is the state transformer of
the lifting of `Id`. -/
def stateRelLift (R : S₁ → S₂ → Prop) : RelLift (StateM S₁) (StateM S₂) :=
  RelLift.id.stateT R

/-- The identity relation of `KSig Q A` restricted to the queries of `G`. -/
def guardSig (G : Q → Prop) : SigRel (KSig Q A) (KSig Q A) where
  pos q q' := q = q' ∧ G q
  dir _ _ a a' := a = a'

/-- **The abstraction theorem at the guarded identity.** A program is related to itself exactly
when its queries satisfy the guard. -/
theorem hFreeRel_toFree_self (G : Q → Prop) (p : KProg Q A β) :
    HFreeRel (guardSig (A := A) G) Eq (toFree p) (toFree p) ↔ p.All G := by
  induction p with
  | ret b => exact ⟨fun _ => trivial, fun _ => HFreeRel.pure rfl⟩
  | query q k ih =>
    simp only [toFree, KProg.All, hFreeRel_liftBind_iff]
    constructor
    · rintro ⟨⟨-, hq⟩, h⟩
      exact ⟨hq, fun a => (ih a).1 (h a a rfl)⟩
    · rintro ⟨hq, h⟩
      refine ⟨⟨rfl, hq⟩, fun d d' hd => ?_⟩
      obtain rfl : d = d' := hd
      exact (ih d).2 (h d)

/-- Per-query squares are the handler hypothesis of the interpretation theorem. -/
theorem stepSimOn_iff_handlers (G : Q → Prop) (R : S₁ → S₂ → Prop) (st₁ : S₁ → Q → A × S₁)
    (st₂ : S₂ → Q → A × S₂) :
    StepSimOn G R st₁ st₂ ↔
      ∀ q q', (guardSig (A := A) G).pos q q' →
        (stateRelLift R).rel ((guardSig (A := A) G).dir q q') (stHandler st₁ q)
          (stHandler st₂ q') := by
  constructor
  · rintro h q q' ⟨rfl, hq⟩ s₁ s₂ hR
    exact h s₁ s₂ q hq hR
  · intro h s₁ s₂ q hq hR
    exact h q q ⟨rfl, hq⟩ s₁ s₂ hR

/-- **The run rule as an instance of the interpretation theorem.** The statement of
`KProg.run_sim`, proved from `HFreeRel.liftM_rel`. -/
theorem run_sim_of_liftM_rel {G : Q → Prop} {R : S₁ → S₂ → Prop} {st₁ : S₁ → Q → A × S₁}
    {st₂ : S₂ → Q → A × S₂} (h : StepSimOn G R st₁ st₂) (p : KProg Q A β) (hp : p.All G)
    (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (p.run st₁ s₁).1 = (p.run st₂ s₂).1 ∧ R (p.run st₁ s₁).2 (p.run st₂ s₂).2 := by
  rw [run_eq_liftM, run_eq_liftM]
  exact HFreeRel.liftM_rel (stateRelLift R) ((stepSimOn_iff_handlers G R st₁ st₂).1 h)
    ((hFreeRel_toFree_self G p).2 hp) s₁ s₂ hR

/-- The relation of results of a state-passing computation: equal values, related states. -/
def Post (R : S₁ → S₂ → Prop) (x : β × S₁) (y : β × S₂) : Prop := x.1 = y.1 ∧ R x.2 y.2

/-- A per-query square is the arrow relation (ParamTransfer's `R_arrow`, Mathlib's
`Relator.LiftFun`) at the type of provider steps. -/
theorem stepSimOn_iff_liftFun (G : Q → Prop) (R : S₁ → S₂ → Prop) (st₁ : S₁ → Q → A × S₁)
    (st₂ : S₂ → Q → A × S₂) :
    StepSimOn G R st₁ st₂ ↔
      Relator.LiftFun R (Relator.LiftFun (fun q q' => q = q' ∧ G q) (Post R)) st₁ st₂ := by
  grind [StepSimOn, Relator.LiftFun, Post]

/-- **The statement of Reynolds for the run.** The term `fun st => p.run st`, of type
`(S → Q → A × S) → S → β × S` for every `S`, is related to itself at the arrow relation built
from every relation `R` of states. -/
theorem run_parametric {G : Q → Prop} (p : KProg Q A β) (hp : p.All G) (R : S₁ → S₂ → Prop) :
    Relator.LiftFun (Relator.LiftFun R (Relator.LiftFun (fun q q' => q = q' ∧ G q) (Post R)))
      (Relator.LiftFun R (Post R)) (fun st => p.run (A := A) st) (fun st => p.run st) := by
  intro st₁ st₂ h s₁ s₂ hR
  exact KProg.run_sim ((stepSimOn_iff_liftFun G R st₁ st₂).2 h) p hp s₁ s₂ hR

/-- The contract in the free-monad form: the operation is the interpretation of a tree. -/
theorem Threaded.eq_liftM {In Out : Type} {G : Q → Prop} {st : S → Q → A × S}
    {op : In → S → Out × S} (C : Threaded st G op) (i : In) (s : S) :
    op i s = FreeM.liftM (P := KSig Q A) (stHandler st) (toFree (C.prog i)) s := by
  rw [C.eq, run_eq_liftM]

end CatCrypt.Crypto.HandleContract
