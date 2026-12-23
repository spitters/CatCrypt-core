/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOutcome
public import CatCryptCore.Complexity.D.Cost

/-!
# Lower bounds on the cost of a tree at a possible outcome

A bind costs at least its continuation at some outcome of the first tree that leads to a given
outcome of the bind, and a left fold costs at least the length of the list at every input where
it has an outcome.

## Main results

* `exists_isOutcome_le_cost_bind`: the continuation of a bind at an outcome of its head.
* `length_le_cost_foldT`: a left fold costs at least the length of its list.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CatCrypt.Core CatCrypt.Prob CatCrypt.Complexity.D UCTransparent

/-- A bind costs at least its continuation at some outcome of the first tree that leads to the
given outcome of the bind. -/
theorem exists_isOutcome_le_cost_bind (O : CTree.Oracle) {α β : Type} (t : CTree α)
    (k : α → CTree β) {y : β} (hy : IsOutcome ((t.bind k).run O) y) :
    ∃ a, IsOutcome ((k a).run O) y ∧ (k a).cost ≤ (t.bind k).cost := by
  induction t with
  | ret a => exact ⟨a, hy, le_rfl⟩
  | tick t ih =>
    obtain ⟨a, ha, hc⟩ := ih hy
    refine ⟨a, ha, ?_⟩
    rw [CTree.bind_tick, CTree.cost_tick]
    omega
  | sample f k' ih =>
    obtain ⟨x, -, hx⟩ := isOutcome_bind hy
    obtain ⟨a, ha, hc⟩ := ih x hx
    refine ⟨a, ha, hc.trans ?_⟩
    exact (Finset.le_sup (f := fun x => ((k' x).bind k).cost) (Finset.mem_univ x)).trans
      (Nat.le_add_left _ _)
  | get n f k' ih =>
    obtain ⟨x, -, hx⟩ := isOutcome_bind hy
    obtain ⟨a, ha, hc⟩ := ih x hx
    refine ⟨a, ha, hc.trans ?_⟩
    exact (Finset.le_sup (f := fun x => ((k' x).bind k).cost) (Finset.mem_univ x)).trans
      (Nat.le_add_left _ _)
  | set n f v k' ih =>
    obtain ⟨x, -, hx⟩ := isOutcome_bind hy
    obtain ⟨a, ha, hc⟩ := ih hx
    exact ⟨a, ha, hc.trans (Nat.le_add_left _ _)⟩
  | query d r x k' ih =>
    obtain ⟨z, -, hz⟩ := isOutcome_bind hy
    obtain ⟨a, ha, hc⟩ := ih z hz
    refine ⟨a, ha, hc.trans ?_⟩
    exact (Finset.le_sup (f := fun z => ((k' z).bind k).cost) (Finset.mem_univ z)).trans
      (Nat.le_add_left _ _)
  | fail =>
    obtain ⟨hp, hp', h⟩ := hy
    simp [SPComp.fail] at h

/-- A left fold costs at least the length of the list at every input where it has an outcome. -/
theorem length_le_cost_foldT (O : CTree.Oracle) {a c : Ty} (g : Val (.arr (.prod c a) c))
    (l : List (Val a)) :
    ∀ (acc : Val c) {y : Val c}, IsOutcome ((foldT CTree.tick g acc l).run O) y →
      l.length ≤ (foldT CTree.tick g acc l).cost := by
  induction l with
  | nil => intro acc y _; exact Nat.zero_le _
  | cons x xs ih =>
    intro acc y hy
    obtain ⟨a', ha, hc⟩ := exists_isOutcome_le_cost_bind O (g (acc, x))
      (fun acc' => foldT CTree.tick g acc' xs) hy
    have h1 := ih a' ha
    change xs.length + 1 ≤ 1 + ((g (acc, x)).bind fun acc' => foldT CTree.tick g acc' xs).cost
    omega

end CatCrypt.Crypto
