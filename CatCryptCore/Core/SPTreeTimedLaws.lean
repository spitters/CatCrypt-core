/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.Core.SPTreeTimedOps
import all CatCryptCore.Core.SPTreeTimed

/-!
# Laws of the costed bind on step-timed trees

The unit and associativity laws of the costed bind `SPTree.Timed.bind`, the predicate
`SPTree.Timed.AllRet` that holds when a predicate holds at every leaf, and the relation between
the time of a tree and the query cost of its erasure. The graded monad `TimedM` of
`CatCryptCore.XDijkstra.XTimedMonad` and the timing tactics are built on these facts.

## Main definitions

* `SPTree.Timed.AllRet`: a predicate holds at every leaf of a tree.

## Main results

* `SPTree.Timed.bind_ret`, `SPTree.Timed.bind_bind`: the unit and associativity laws of the
  costed bind.
* `SPTree.Timed.queryCost_erase_le_time`: the query cost of the erasure is at most the time.
* `SPTree.Timed.TimeBdd.bind`: bounded continuation times are preserved by the costed bind.
-/

@[expose] public meta section
set_option autoImplicit false


namespace CatCrypt.Core.SPTree.Timed

variable {α β γ : Type}

/-! ## Laws of the costed bind -/

/-- Binding into leaves of step cost zero gives back the tree. -/
theorem bind_ret (t : SPTree.Timed α) : t.bind (fun a => (0, ret a)) = (0, t) := by
  induction t with
  | ret a => rfl
  | sample γ finγ neγ c k ih => simp only [bind, ih, Nat.add_zero]
  | sampleDist γ μ c k ih => simp only [bind, ih, Nat.add_zero]
  | get l c k ih => simp only [bind, ih, Nat.add_zero]
  | set l v c t ih => simp only [bind, ih, Nat.add_zero]
  | fail => rfl
  | load h₀ c t ih => simp only [bind, ih, Nat.add_zero]

/-- The costed bind after a costed bind, with the step cost of the inner result in front, is the
costed bind of the composed continuation. -/
theorem bind_bind (t : SPTree.Timed α) (f : α → ℕ × SPTree.Timed β)
    (g : β → ℕ × SPTree.Timed γ) :
    delay (t.bind f).1 ((t.bind f).2.bind g) =
      t.bind fun a => delay (f a).1 ((f a).2.bind g) := by
  induction t with
  | ret a => rfl
  | sample γ finγ neγ c k ih =>
    simp only [delay] at ih
    simp only [bind, ← ih, delay, Nat.add_assoc, Nat.add_zero]
  | sampleDist γ μ c k ih =>
    simp only [delay] at ih
    simp only [bind, ← ih, delay, Nat.add_assoc, Nat.add_zero]
  | get l c k ih =>
    simp only [delay] at ih
    simp only [bind, ← ih, delay, Nat.add_assoc, Nat.add_zero]
  | set l v c t ih =>
    simp only [delay] at ih
    simp only [bind, ← ih, delay, Nat.add_assoc, Nat.add_zero]
  | fail => rfl
  | load h₀ c t ih =>
    simp only [delay] at ih
    simp only [bind, ← ih, delay, Nat.add_assoc, Nat.add_zero]

/-! ## Leaves -/

/-- `Q` holds at every leaf `ret a` of the tree; `fail` has no leaf. -/
def AllRet (Q : α → Prop) : SPTree.Timed α → Prop
  | ret a => Q a
  | sample _ _ _ _ k => ∀ b, AllRet Q (k b)
  | sampleDist _ _ _ k => ∀ b, AllRet Q (k b)
  | get _ _ k => ∀ v, AllRet Q (k v)
  | set _ _ _ t => AllRet Q t
  | fail => True
  | load _ _ t => AllRet Q t

/-- `AllRet` is monotone in the predicate. -/
theorem allRet_mono {Q Q' : α → Prop} (h : ∀ a, Q a → Q' a) (t : SPTree.Timed α) :
    AllRet Q t → AllRet Q' t := by
  induction t with
  | ret a => exact h a
  | sample γ finγ neγ c k ih => exact fun hk b => ih b (hk b)
  | sampleDist γ μ c k ih => exact fun hk b => ih b (hk b)
  | get l c k ih => exact fun hk v => ih v (hk v)
  | set l v c t ih => exact ih
  | fail => exact id
  | load h₀ c t ih => exact ih

/-- Every leaf of a costed bind satisfies `Q` iff at every leaf `a` of the tree every leaf of
the continuation at `a` satisfies `Q`. -/
theorem allRet_bind (Q : β → Prop) (t : SPTree.Timed α) (f : α → ℕ × SPTree.Timed β) :
    AllRet Q (t.bind f).2 ↔ AllRet (fun a => AllRet Q (f a).2) t := by
  induction t with
  | ret a => rfl
  | sample γ finγ neγ c k ih => simp only [bind, AllRet, ih]
  | sampleDist γ μ c k ih => simp only [bind, AllRet, ih]
  | get l c k ih => simp only [bind, AllRet, ih]
  | set l v c t ih => simp only [bind, AllRet, ih]
  | fail => simp only [bind, AllRet]
  | load h₀ c t ih => simp only [bind, AllRet, ih]

/-- On a tree with bounded families of continuation times, the erasure has bounded branching
and its query cost is at most the time. -/
theorem queryBdd_erase_and_queryCost_le (t : SPTree.Timed α) (ht : t.TimeBdd) :
    t.erase.QueryBdd ∧ t.erase.queryCost ≤ t.time := by
  induction t with
  | ret a => exact ⟨trivial, by simp only [erase, SPTree.queryCost, time, le_refl]⟩
  | sample γ finγ neγ c k ih =>
    let _ := finγ
    simp only [erase, SPTree.queryCost, time]
    exact ⟨fun b => (ih b (ht b)).1, Nat.add_le_add_left
      (Finset.sup_mono_fun fun b _ => (ih b (ht b)).2.trans (Nat.le_add_left _ _)) 1⟩
  | sampleDist γ μ c k ih =>
    obtain ⟨hb, hk⟩ := ht
    have hle : ∀ b, (k b).erase.queryCost ≤ c b + (k b).time :=
      fun b => (ih b (hk b)).2.trans (Nat.le_add_left _ _)
    have hq : BddAbove (Set.range fun b => (k b).erase.queryCost) := by
      obtain ⟨M, hM⟩ := hb
      exact ⟨M, by rintro _ ⟨b, rfl⟩; exact (hle b).trans (hM ⟨b, rfl⟩)⟩
    simp only [erase, SPTree.queryCost, time, SPTree.QueryBdd]
    exact ⟨⟨hq, fun b => (ih b (hk b)).1⟩, Nat.add_le_add_left (ciSup_mono hb hle) 1⟩
  | get l c k ih =>
    simp only [erase, SPTree.queryCost, time]
    exact ⟨fun v => (ih v (ht v)).1, Nat.add_le_add_left
      (Finset.sup_mono_fun fun v _ => (ih v (ht v)).2.trans (Nat.le_add_left _ _)) 1⟩
  | set l v c t ih =>
    simp only [erase, SPTree.queryCost, time]
    exact ⟨(ih ht).1, by have := (ih ht).2; omega⟩
  | fail => exact ⟨trivial, by simp only [erase, SPTree.queryCost, time, le_refl]⟩
  | load h₀ c t ih =>
    simp only [erase, SPTree.queryCost, time]
    exact ⟨(ih ht).1, by have := (ih ht).2; omega⟩

/-- On a tree with bounded families of continuation times, the query cost of the erasure is at
most the time. -/
theorem queryCost_erase_le_time (t : SPTree.Timed α) (ht : t.TimeBdd) :
    t.erase.queryCost ≤ t.time :=
  (queryBdd_erase_and_queryCost_le t ht).2

/-- `ret` has bounded families of continuation times. -/
theorem timeBdd_ret (a : α) : (ret a).TimeBdd := trivial

/-- A costed bind of a tree with bounded families of continuation times, into continuations
with bounded families of continuation times and uniformly bounded times, has bounded families
of continuation times. -/
theorem TimeBdd.bind {t : SPTree.Timed α} {f : α → ℕ × SPTree.Timed β} {T : ℕ}
    (ht : t.TimeBdd) (hf : ∀ a, (f a).2.TimeBdd) (hfc : ∀ a, stepTime (f a) ≤ T) :
    (t.bind f).2.TimeBdd := by
  induction t with
  | ret a => exact hf a
  | sample γ finγ neγ c k ih => exact fun b => ih b (ht b)
  | sampleDist γ μ c k ih =>
    obtain ⟨⟨M, hM⟩, hk⟩ := ht
    refine ⟨⟨M + T, ?_⟩, fun b => ih b (hk b)⟩
    rintro _ ⟨b, rfl⟩
    have h1 := hM ⟨b, rfl⟩
    have h2 := stepTime_bind_le (k b) f T hfc
    simp only [stepTime] at h1 h2 ⊢
    omega
  | get l c k ih => exact fun v => ih v (ht v)
  | set l v c t ih => exact ih ht
  | fail => trivial
  | load h₀ c t ih => exact ih ht

end CatCrypt.Core.SPTree.Timed
