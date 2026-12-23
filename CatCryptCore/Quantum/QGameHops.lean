/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.RelationalOutcome
public import CatCryptCore.Crypto.UCMonad.CPCompUC

/-!
# Game hops for quantum games

A game-based security argument for quantum games is a chain of hops `G₀, G₁, …, G_k`, each
either exact (the two games accept with the same probability on every input) or a distance hop
(the acceptance probabilities differ by at most `εᵢ`). Exact hops come from the relational
judgement with the diagonal outcome relation on `Bool`, applied to inputs that couple with
themselves over the precondition. Distance hops come from a bound on the distance `cpSdist` of
the two prefixes followed by the same continuation. The hops compose by the triangle
inequality into the class `QGameAdvBound` of the quantum-game route, from which
`UCFromQGame` follows by instance search for total games.

## Main results

* `QGameHops.prTrue_eq_of_qRHoareOut_diag` — related games accept with the same probability.
* `QGameHops.qGameAdvBound_zero_of_qRHoareOut` — an exact hop.
* `QGameHops.qGameAdvBound_of_cpSdist_le` — a distance hop with a shared continuation.
* `QGameHops.qGameAdvBound_trans` — two hops compose.
* `QGameHops.qGameAdvBound_of_hops` — a chain of hops gives the sum of the bounds.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal Matrix ComplexOrder

noncomputable section

namespace CatCrypt.Quantum.QGameHops

open CatCrypt.Crypto.UCMonad.CPCompUC CatCrypt.Quantum.RelationalWP
open CatCrypt.Quantum.RelationalOutcome

variable {d : ℕ} {hon : Type}

/-- **Related games accept with the same probability.** -/
theorem prTrue_eq_of_qRHoareOut_diag {G₁ G₂ : CPComp d Bool} {P : Proj (d * d)}
    {Q : Bool → Proj (d * d)}
    (h : qRHoareOut P G₁.toQComp G₂.toQComp
      (fun a b => if a = b then Q a else Proj.bot (d * d)))
    {ρ : DensityMatrix d} (hρ : QCoupling P ρ.val ρ.val) :
    G₁.prTrue ρ = G₂.prTrue ρ := by
  rw [CPComp.prTrue_def, CPComp.prTrue_def, prTrue_Q, prTrue_Q,
    qRHoareOut_trace_eq_of_diag h hρ true]

/-- **Exact hop.** Games related by the diagonal outcome relation, on inputs that couple with
    themselves over the precondition, have advantage `0`. -/
theorem qGameAdvBound_zero_of_qRHoareOut {G₁ G₂ : hon → CPComp d Bool} {P : Proj (d * d)}
    {Q : Bool → Proj (d * d)} (hP : ∀ ρ : DensityMatrix d, QCoupling P ρ.val ρ.val)
    (h : ∀ x, qRHoareOut P (G₁ x).toQComp (G₂ x).toQComp
      (fun a b => if a = b then Q a else Proj.bot (d * d))) :
    QGameAdvBound G₁ G₂ 0 :=
  ⟨fun x ρ => by rw [prTrue_eq_of_qRHoareOut_diag (h x) (hP ρ), absDiff_self]⟩

/-- **Distance hop.** Prefixes at distance at most `ε`, followed by the same continuation,
    give games with advantage at most `ε`. -/
theorem qGameAdvBound_of_cpSdist_le {β : Type} {f g : hon → CPComp d β}
    (K : β → CPComp d Bool) {ε : ℝ≥0∞} (h : cpSdist f g ≤ ε) :
    QGameAdvBound (fun x => f x >>= K) (fun x => g x >>= K) ε :=
  ⟨fun x ρ => le_trans (show absDiff ((f x >>= K).prTrue ρ) ((g x >>= K).prTrue ρ) ≤ cpSdist f g
    from le_iSup_of_le K (le_iSup_of_le x (le_iSup_of_le ρ le_rfl))) h⟩

/-- **Two hops compose** by the triangle inequality. -/
theorem qGameAdvBound_trans {G₁ G₂ G₃ : hon → CPComp d Bool} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : QGameAdvBound G₁ G₂ ε₁) (h₂ : QGameAdvBound G₂ G₃ ε₂) :
    QGameAdvBound G₁ G₃ (ε₁ + ε₂) :=
  ⟨fun x ρ => (absDiff_triangle _ _ _).trans (add_le_add (h₁.bound x ρ) (h₂.bound x ρ))⟩

/-- **A chain of hops.** If consecutive games of `G 0, …, G k` have advantages at most `ε i`,
    the first and the last have advantage at most `∑ i < k, ε i`. -/
theorem qGameAdvBound_of_hops (G : ℕ → hon → CPComp d Bool) (ε : ℕ → ℝ≥0∞) (k : ℕ)
    (h : ∀ i < k, QGameAdvBound (G i) (G (i + 1)) (ε i)) :
    QGameAdvBound (G 0) (G k) (∑ i ∈ Finset.range k, ε i) := by
  induction k with
  | zero => exact ⟨fun x ρ => by simp [absDiff_self]⟩
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact qGameAdvBound_trans (ih fun i hi => h i (by omega)) (h k (by omega))

end CatCrypt.Quantum.QGameHops
