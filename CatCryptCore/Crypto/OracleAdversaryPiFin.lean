/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleAdversaryDist
public import CatCryptCore.Crypto.OracleAdversaryTimed
public import CatCryptCore.ForMathlib.PMFPi

/-!
# The product of `n` oracle trees and its costed form

The oracle tree `OracleAdv.piFin n g` runs the trees `g 0`, …, `g (n - 1)` in order and returns
the tuple of their outputs. Over the empty interface its distribution is the product
`PMF.piFin` of their distributions. Its costed form `OracleAdv.piFin.timed` charges each position
one unit, the step cost `gCost j` of its tree and the time of the costed tree `g j`, as
`SPComp.seqFin.tree.timed` does for computation trees.

`derive_timed` (with `CatCryptCore.Tactics.DerivePMF`) reflects a sample `PMF.piFin p` as
`OracleAdv.piFin n` of the trees of the components, closed by `OracleAdv.dist_piFin_of`, and
prices it by `OracleAdv.piFin.timed`, whose costed components are the costed forms of the
components with their step costs as the cost companion.

## Main definitions

* `OracleAdv.piFin` - the tree of the `n` trees in sequence, returning the tuple of outputs
* `OracleAdv.piFin.timed` - its costed form

## Main results

* `OracleAdv.dist_piFin` - the distribution of the tree is the product distribution
* `OracleAdv.dist_piFin_of` - the same, from the distributions of the components
* `OracleAdv.piFin.erase_timed` - erasure of the costed form
* `OracleAdv.piFin.stepTimeBound_timed` - the time is at most `∑ j, (1 + t j)` for time bounds
  `t j` of the step-prefixed costed components
* `OracleAdv.piFin.timeBound_timed` - under uniform bounds `c` and `T`, the time is at most
  `n * (1 + (c + T))`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace OracleAdv

variable {D R α : Type}

/-- The tree that runs `g 0`, …, `g (n - 1)` in order and returns the tuple of their outputs. -/
def piFin : (n : ℕ) → (Fin n → OracleAdv D R α) → OracleAdv D R (Fin n → α)
  | 0, _ => .ret Fin.elim0
  | n + 1, g => (g 0).bind fun a => (piFin n fun j => g j.succ).bind fun v =>
      .ret (Fin.cons a v : Fin (n + 1) → α)

/-- The distribution of the product tree is the product of the distributions of its
components. -/
theorem dist_piFin : ∀ (n : ℕ) (g : Fin n → OracleAdv Empty Empty α),
    (piFin n g).dist = PMF.piFin fun j => (g j).dist
  | 0, _ => rfl
  | n + 1, g => by
    simp only [piFin, PMF.piFin, dist_bind, dist_ret, dist_piFin n]
    rfl

/-- The product tree of trees with distributions `p j` has distribution `PMF.piFin p`. -/
theorem dist_piFin_of {n : ℕ} {g : Fin n → OracleAdv Empty Empty α} {p : Fin n → PMF α}
    (h : ∀ j, (g j).dist = p j) : (piFin n g).dist = PMF.piFin p := by
  rw [dist_piFin]
  exact congrArg PMF.piFin (funext h)

/-- The costed form of `piFin`: each position costs one unit, the step cost `gCost j` of its
tree and the time of the costed tree `g j`. -/
def piFin.timed : (n : ℕ) → (Fin n → Timed D R α) → (Fin n → ℕ) →
    ℕ × Timed D R (Fin n → α)
  | 0, _, _ => (0, .ret Fin.elim0)
  | n + 1, g, gCost =>
    Timed.delay (1 + gCost 0) ((g 0).bind fun a =>
      Timed.delay (piFin.timed n (fun j => g j.succ) fun j => gCost j.succ).1
        ((piFin.timed n (fun j => g j.succ) fun j => gCost j.succ).2.bind
          fun v => (0, .ret (Fin.cons a v : Fin (n + 1) → α))))

/-- Erasure of the costed form of `piFin`. -/
theorem piFin.erase_timed : ∀ (n : ℕ) (g : Fin n → Timed D R α) (gCost : Fin n → ℕ),
    (piFin.timed n g gCost).2.erase = piFin n fun j => (g j).erase
  | 0, _, _ => rfl
  | n + 1, g, gCost => by
    simp only [piFin.timed, piFin, Timed.delay, Timed.erase_bind, piFin.erase_timed n]
    rfl

/-- The time of the costed product is at most the sum over its positions of one plus a time
bound `t j` of the step-prefixed costed tree at `j`. -/
theorem piFin.stepTimeBound_timed : ∀ (n : ℕ) (g : Fin n → Timed D R α) (gCost : Fin n → ℕ)
    (t : Fin n → ℕ), (∀ j, Timed.StepTimeBound (gCost j, g j) (t j)) →
    Timed.StepTimeBound (piFin.timed n g gCost) (∑ j, (1 + t j))
  | 0, _, _, _, _ => ⟨le_rfl, trivial⟩
  | n + 1, g, gCost, t, h => by
    have ih := piFin.stepTimeBound_timed n (fun j => g j.succ) (fun j => gCost j.succ)
      (fun j => t j.succ) fun j => h j.succ
    obtain ⟨h01, h02⟩ := h 0
    dsimp only at h01 h02
    have hin : ∀ a, Timed.StepTimeBound
        (Timed.delay (piFin.timed n (fun j => g j.succ) fun j => gCost j.succ).1
          ((piFin.timed n (fun j => g j.succ) fun j => gCost j.succ).2.bind
            fun v => ((0 : ℕ), Timed.ret (Fin.cons a v : Fin (n + 1) → α))))
        (∑ j : Fin n, (1 + t j.succ)) := fun a => by
      have hb := Timed.timeBound_bind (n := 0) ih.2
        (f := fun v => ((0 : ℕ), Timed.ret (Fin.cons a v : Fin (n + 1) → α)))
        fun _ => ⟨le_rfl, trivial⟩
      exact (Timed.stepTimeBound_delay hb).mono (by have := ih.1; omega)
    have hb := Timed.stepTimeBound_delay (c := 1 + gCost 0) (Timed.timeBound_bind h02 hin)
    rw [piFin.timed, Fin.sum_univ_succ]
    exact hb.mono (by omega)

/-- The time of the costed product of `n` trees, each of step cost at most `c` and time at
most `T`, is at most `n * (1 + (c + T))`. -/
theorem piFin.timeBound_timed (n : ℕ) (g : Fin n → Timed D R α) (gCost : Fin n → ℕ) (c T : ℕ)
    (hc : ∀ j, gCost j ≤ c) (hT : ∀ j, (g j).TimeBound T) :
    Timed.StepTimeBound (piFin.timed n g gCost) (n * (1 + (c + T))) := by
  have := piFin.stepTimeBound_timed n g gCost (fun _ => c + T) fun j =>
    ⟨(hc j).trans (Nat.le_add_right c T), (hT j).mono (by have := hc j; dsimp only; omega)⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this

end OracleAdv

end CatCrypt.Crypto
