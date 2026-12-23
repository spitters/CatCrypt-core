/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Core.SPTreeTimedFree
public import PolyFun.PFunctor.Free.Cost

/-!
# Free-monad programs with step costs, a tree kind of `derive_timed`

`FreeProg P α` is the free monad `PFunctor.FreeM P α` of a signature `P : PFunctor.{0, 0}` at a
result type `α : Type`, as a constant without universe parameters: the table of tree kinds of
`CatCryptCore.Tactics.DeriveTimed` names a tree type, its nodes and its combinators by constants
that it applies without universe levels. The nodes `FreeProg.pure` and `FreeProg.liftBind` and the
combinators `FreeProg.bind` and `FreeProg.map` are the constructors and operations of `FreeM`.

The costed form `FreeProg.Timed P α` is a free-monad program over the ticked signature
`P + SPTree.TickSig`, whose position `tick n` charges `n` units and has one direction. A costed
node `Timed.liftBind a c k` calls `a` and follows each answer `b` by the tick `c b`, the cost of
computing the continuation `k b` from `b`. Erasure (`Timed.erase`) interprets the program by the
handler `FreeProg.eraseHandler`, which keeps the calls of `P` and drops the ticks. Sequencing
(`Timed.bind`) is the bind of the free monad, with the step cost of each continuation as a tick.

The time bound `Timed.TimeBound p n` is the charge bound `PFunctor.FreeM.IsChargeBound` of the
ticked program with the charge `FreeProg.tickCost`: one unit per call of `P` and `n` units per
`tick n`. The bound of a step-prefixed program `(c, p)` is the charge bound with `c` already spent
(`Timed.StepTimeBound`).

## Main definitions

* `FreeProg P α`, `FreeProg.pure`, `FreeProg.liftBind`, `FreeProg.bind`, `FreeProg.map`
* `FreeProg.Timed P α`, `FreeProg.Timed.erase`, `FreeProg.Timed.delay`, `FreeProg.Timed.bind`,
  `FreeProg.Timed.map`
* `FreeProg.tickCost`, `FreeProg.Timed.TimeBound`, `FreeProg.Timed.StepTimeBound`
* `FreeProg.freeProgKind` — the tree kind

## Main results

* `FreeProg.Timed.erase_bind`, `FreeProg.Timed.erase_map` — erasure commutes with sequencing and
  with mapping
* `FreeProg.Timed.stepTimeBound_liftBind_iff` — the bound of a call node
* `FreeProg.Timed.stepTimeBound_bind`, `FreeProg.Timed.stepTimeBound_map` — times add under
  sequencing and mapping
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Core

open PFunctor

/-- Programs over the signature `P` with results in `α`: the free monad `PFunctor.FreeM P α`. -/
def FreeProg (P : PFunctor.{0, 0}) (α : Type) : Type := FreeM P α

namespace FreeProg

variable {P : PFunctor.{0, 0}} {α β : Type}

/-- Return the value. -/
protected def pure (a : α) : FreeProg P α := FreeM.pure a

/-- Call the operation `a` and continue with `k` on its answer. -/
def liftBind (a : P.A) (k : P.B a → FreeProg P α) : FreeProg P α := FreeM.liftBind a k

/-- Run `p`, then continue with `f` on its result. -/
protected def bind (p : FreeProg P α) (f : α → FreeProg P β) : FreeProg P β := FreeM.bind p f

/-- The program `p` with `f` applied to its results. -/
protected def map (f : α → β) (p : FreeProg P α) : FreeProg P β := FreeM.map f p

/-- The handler into `FreeM P` that keeps each call of `P` and answers each tick with `()`. -/
def eraseHandler (P : PFunctor.{0, 0}) : Handler (FreeM P) (P + SPTree.TickSig) :=
  Handler.sum (Handler.id P) (Handler.mk fun _ => FreeM.pure PUnit.unit)

/-- The charge of a position of the ticked signature: one unit at a call of `P`, `n` at
`tick n`. -/
def tickCost : (P + SPTree.TickSig).A → ℕ
  | .inl _ => 1
  | .inr n => n

/-- A program with step costs: a program over the ticked signature `P + SPTree.TickSig`. -/
structure Timed (P : PFunctor.{0, 0}) (α : Type) : Type 1 where
  /-- The costed program of a program over the ticked signature. -/
  ofTree ::
  /-- The program over the ticked signature. -/
  tree : FreeM (P + SPTree.TickSig) α

namespace Timed

/-- Return the value. -/
protected def pure (a : α) : Timed P α := ⟨FreeM.pure a⟩

/-- Call `a` and continue, at step cost `c`, with `k`: each answer `b` is followed by the tick
`c b`. -/
def liftBind (a : P.A) (c : P.B a → ℕ) (k : P.B a → Timed P α) : Timed P α :=
  ⟨FreeM.liftBind (P := P + SPTree.TickSig) (.inl a) fun b =>
    FreeM.liftBind (P := P + SPTree.TickSig) (.inr (c b)) fun _ => (k b).tree⟩

/-- The underlying program: the calls of `P` kept and the ticks dropped. -/
def erase (p : Timed P α) : FreeProg P α :=
  (p.tree.liftM (eraseHandler P) : FreeM P α)

/-- The step cost `c` added in front of a step-prefixed program. -/
def delay (c : ℕ) (x : ℕ × Timed P α) : ℕ × Timed P α := (c + x.1, x.2)

/-- Run `p`, then continue with `f` on its result; the step cost of `f a` is a tick in front of
the program `f a`. -/
protected def bind (p : Timed P α) (f : α → ℕ × Timed P β) : ℕ × Timed P β :=
  (0, ⟨FreeM.bind p.tree fun a =>
    FreeM.liftBind (P := P + SPTree.TickSig) (.inr (f a).1) fun _ => (f a).2.tree⟩)

/-- Costed map: `f` at a result `a` costs `fc a`. -/
protected def map (f : α → β) (fc : α → ℕ) (p : Timed P α) : ℕ × Timed P β :=
  p.bind fun a => (fc a, Timed.pure (f a))

/-! ### Erasure -/

theorem erase_pure (a : α) : (Timed.pure a : Timed P α).erase = FreeProg.pure a := rfl

theorem erase_liftBind (a : P.A) (c : P.B a → ℕ) (k : P.B a → Timed P α) :
    (liftBind a c k).erase = FreeProg.liftBind a fun b => (k b).erase := rfl

/-- Erasure commutes with sequencing. -/
theorem erase_bind (p : Timed P α) (f : α → ℕ × Timed P β) :
    (p.bind f).2.erase = p.erase.bind fun a => (f a).2.erase := by
  obtain ⟨t⟩ := p
  induction t using FreeM.rec with
  | pure a => rfl
  | liftBind a r ih =>
    rcases a with a | n
    · exact congrArg (FreeM.liftBind a) (funext ih)
    · exact ih PUnit.unit

/-- Erasure commutes with mapping. -/
theorem erase_map (f : α → β) (fc : α → ℕ) (p : Timed P α) :
    (p.map f fc).2.erase = p.erase.map f := by
  rw [Timed.map, erase_bind]
  exact FreeM.bind_pure_comp f p.erase

/-- Erasure of a step-prefixed program commutes with `if`. -/
theorem erase_snd_ite (c : Prop) [Decidable c] (x y : ℕ × Timed P α) :
    (if c then x else y).2.erase = if c then x.2.erase else y.2.erase := by
  split <;> rfl

/-- Erasure of a step-prefixed program commutes with a dependent `if`. -/
theorem erase_snd_dite (c : Prop) [Decidable c] (x : c → ℕ × Timed P α)
    (y : ¬c → ℕ × Timed P α) :
    (if h : c then x h else y h).2.erase = if h : c then (x h).2.erase else (y h).2.erase := by
  split <;> rfl

/-- Erasure of a costed program commutes with an `if`. -/
theorem erase_ite (c : Prop) [Decidable c] (x y : Timed P α) :
    (if c then x else y).erase = if c then x.erase else y.erase := by
  split <;> rfl

/-! ### Time bounds -/

/-- `TimeBound p n`: on every path of `p`, the calls of `P` at one unit each and the step costs
add up to at most `n`. -/
def TimeBound (p : Timed P α) (n : ℕ) : Prop := p.tree.IsChargeBound tickCost n

/-- `StepTimeBound (c, p) n`: the step cost `c` followed by `p` takes time at most `n`. -/
def StepTimeBound (x : ℕ × Timed P α) (n : ℕ) : Prop := x.2.tree.IsChargeBound tickCost n x.1

/-- A step-prefixed program at step cost zero is bounded as its program. -/
theorem stepTimeBound_zero_iff (p : Timed P α) (n : ℕ) :
    StepTimeBound (0, p) n ↔ p.TimeBound n := Iff.rfl

/-- The step cost of a bounded step-prefixed program is within the bound. -/
theorem StepTimeBound.fst_le {x : ℕ × Timed P α} {n : ℕ} (h : StepTimeBound x n) : x.1 ≤ n := by
  obtain ⟨s, ⟨t⟩⟩ := x
  induction t using FreeM.rec generalizing s with
  | pure a => exact h
  | liftBind a r ih => exact (Nat.le_add_right _ _).trans h.1

theorem StepTimeBound.mono {x : ℕ × Timed P α} {m n : ℕ} (h : StepTimeBound x m)
    (hmn : m ≤ n) : StepTimeBound x n :=
  FreeM.IsChargeBound.mono h hmn

theorem TimeBound.mono {p : Timed P α} {m n : ℕ} (h : p.TimeBound m) (hmn : m ≤ n) :
    p.TimeBound n :=
  FreeM.IsChargeBound.mono h hmn

/-- A return is bounded by every number that bounds its step cost. -/
theorem stepTimeBound_pure_iff (s : ℕ) (a : α) (n : ℕ) :
    StepTimeBound (s, (Timed.pure a : Timed P α)) n ↔ s ≤ n := Iff.rfl

/-- The bound of a call node: the call costs one unit, also when it has no answer, and each
answer `b` continues at the step cost `c b`. -/
theorem stepTimeBound_liftBind_iff (s : ℕ) (a : P.A) (c : P.B a → ℕ) (k : P.B a → Timed P α)
    (n : ℕ) :
    StepTimeBound (s, liftBind a c k) n ↔
      s + 1 ≤ n ∧ ∀ b, StepTimeBound (s + 1 + c b, k b) n :=
  ⟨fun h => ⟨h.1, fun b => (h.2 b).2 PUnit.unit⟩,
    fun h => ⟨h.1, fun b => ⟨(h.2 b).fst_le, fun _ => h.2 b⟩⟩⟩

theorem stepTimeBound_delay {c : ℕ} {x : ℕ × Timed P α} {n : ℕ}
    (h : StepTimeBound x n) : StepTimeBound (delay c x) (c + n) :=
  FreeM.IsChargeBound.add_left h c

/-- Times add under sequencing. -/
theorem stepTimeBound_bind {p : Timed P α} {f : α → ℕ × Timed P β} {m n : ℕ}
    (hp : p.TimeBound m) (hf : ∀ a, StepTimeBound (f a) n) :
    StepTimeBound (p.bind f) (m + n) := by
  refine FreeM.IsChargeBound.bind hp fun a => ⟨?_, fun _ => ?_⟩
  · exact (Nat.zero_add _).symm ▸ (hf a).fst_le
  · exact (Nat.zero_add (f a).1).symm ▸ hf a

/-- The time of a costed map is at most the time of the program plus a bound `t` on the cost of
the function. -/
theorem stepTimeBound_map (f : α → β) {fc : α → ℕ} {p : Timed P α} {m t : ℕ}
    (hp : p.TimeBound m) (hf : ∀ a, fc a ≤ t) : StepTimeBound (p.map f fc) (m + t) :=
  stepTimeBound_bind hp fun a => (stepTimeBound_pure_iff (fc a) (f a) t).2 (hf a)

/-- A conditional is bounded by a bound of both branches. -/
theorem stepTimeBound_ite (c : Prop) [Decidable c] {x y : ℕ × Timed P α} {n : ℕ}
    (hx : StepTimeBound x n) (hy : StepTimeBound y n) :
    StepTimeBound (if c then x else y) n := by
  split <;> assumption

end Timed

open CatCrypt.Tactics.DeriveTimed in
/-- Free-monad programs `FreeProg P α`: `pure` and `liftBind` nodes, and the combinators
`FreeProg.bind` and `FreeProg.map`. -/
meta def freeProgKind : TreeKind where
  noun := "free-monad program"
  tree := ``CatCrypt.Core.FreeProg
  nParams := 2
  timed := ``CatCrypt.Core.FreeProg.Timed
  erase := ``CatCrypt.Core.FreeProg.Timed.erase
  delay := ``CatCrypt.Core.FreeProg.Timed.delay
  nodes := #[
    ⟨``CatCrypt.Core.FreeProg.pure, ``CatCrypt.Core.FreeProg.Timed.pure, #[.data]⟩,
    ⟨``CatCrypt.Core.FreeProg.liftBind, ``CatCrypt.Core.FreeProg.Timed.liftBind,
      #[.data, .cont 1]⟩]
  combinators := #[
    ⟨``CatCrypt.Core.FreeProg.bind, ``CatCrypt.Core.FreeProg.Timed.bind,
      #[.tree, .pairFn 1], true⟩,
    ⟨``CatCrypt.Core.FreeProg.map, ``CatCrypt.Core.FreeProg.Timed.map,
      #[.perCall 0 1, .tree], true⟩]
  eraseLemmas := #[``CatCrypt.Core.FreeProg.Timed.erase_pure,
    ``CatCrypt.Core.FreeProg.Timed.erase_liftBind,
    ``CatCrypt.Core.FreeProg.Timed.delay, ``CatCrypt.Core.FreeProg.Timed.erase_bind,
    ``CatCrypt.Core.FreeProg.Timed.erase_map,
    ``CatCrypt.Core.FreeProg.Timed.erase_snd_ite,
    ``CatCrypt.Core.FreeProg.Timed.erase_snd_dite]
  hatLemmas := #[``Prod.mk.eta, ``Sum.map_inl, ``Sum.map_inr,
    ``CatCrypt.Tactics.DeriveTimed.fst_ite, ``CatCrypt.Tactics.DeriveTimed.snd_ite,
    ``CatCrypt.Tactics.DeriveTimed.ite_prod_mk, ``CatCrypt.Core.FreeProg.Timed.erase_ite]
  stepTimeBound := some ``CatCrypt.Core.FreeProg.Timed.StepTimeBound

end FreeProg

end CatCrypt.Core

register_tree_kind CatCrypt.Core.FreeProg.freeProgKind
