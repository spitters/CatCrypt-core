/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleRunMapBad
public import CatCryptCore.Crypto.UCTransparent

/-!
# Identical until bad, the acceptance bound

Two stateful oracles that are identical until bad, read through maps of their states to a common
space, give acceptance probabilities of every adversary that differ by at most the probability
that the run of the first ends in a bad state (`OracleAdv.accept_absDiff_le_bad`).

## Main results

* `OracleAdv.absDiff_fst_le_bad` — two distributions over a bit and a state that agree off the
  bad states give probabilities of `true` that differ by at most the probability of a bad state.
* `OracleAdv.accept_absDiff_le_bad` — the bound of identical until bad, through state maps.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

open scoped ENNReal

/-- Two distributions over pairs of a bit and a state that agree at every pair whose state is not
bad give probabilities of the bit `true` that differ by at most the probability, under the first,
of a bad state. -/
theorem absDiff_fst_le_bad {T : Type} (bad : T → Bool) (P₁ P₂ : PMF (Bool × T))
    (h : ∀ (a : Bool) (t : T), bad t = false → P₁ (a, t) = P₂ (a, t)) :
    absDiff ((P₁.map Prod.fst) true) ((P₂.map Prod.fst) true) ≤
      (P₁.map fun w => bad w.2) true := by
  have hQ : ∀ a : Bool, (P₁.map fun w => (w.1, bad w.2)) (a, false) =
      (P₂.map fun w => (w.1, bad w.2)) (a, false) := by
    intro a
    simp only [PMF.map_apply]
    refine tsum_congr fun w => ?_
    by_cases hw : (a, false) = (w.1, bad w.2)
    · have := h w.1 w.2 (Prod.mk.inj hw).2.symm
      simp only [hw, ite_true, Prod.mk.eta] at this ⊢
      exact this
    · simp only [hw, ite_false]
  have hfst : ∀ P : PMF (Bool × T), (P.map Prod.fst) true =
      (P.map fun w => (w.1, bad w.2)) (true, false) +
        (P.map fun w => (w.1, bad w.2)) (true, true) := by
    intro P
    rw [show (P.map Prod.fst) = (P.map fun w => (w.1, bad w.2)).map Prod.fst by
      rw [PMF.map_comp]; rfl]
    rw [add_comm]
    simp [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hsnd : ∀ P : PMF (Bool × T), (P.map fun w => bad w.2) true =
      (P.map fun w => (w.1, bad w.2)) (true, true) +
        (P.map fun w => (w.1, bad w.2)) (false, true) := by
    intro P
    rw [show (P.map fun w => bad w.2) = (P.map fun w => (w.1, bad w.2)).map Prod.snd by
      rw [PMF.map_comp]; rfl]
    simp [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have htot : ∀ P : PMF (Bool × T),
      ((P.map fun w => (w.1, bad w.2)) (true, false) +
        (P.map fun w => (w.1, bad w.2)) (false, false)) +
      ((P.map fun w => (w.1, bad w.2)) (true, true) +
        (P.map fun w => (w.1, bad w.2)) (false, true)) = 1 := by
    intro P
    rw [← PMF.tsum_coe (P.map fun w => (w.1, bad w.2)), tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  set Q₁ := P₁.map fun w => (w.1, bad w.2)
  set Q₂ := P₂.map fun w => (w.1, bad w.2)
  have hfin : Q₁ (true, false) + Q₁ (false, false) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (htot P₁ ▸ le_self_add)
  have heq : Q₂ (true, true) + Q₂ (false, true) = Q₁ (true, true) + Q₁ (false, true) := by
    have h2 := htot P₂
    rw [← hQ true, ← hQ false, ← htot P₁] at h2
    exact (ENNReal.add_right_inj hfin).1 h2
  rw [hfst P₁, hfst P₂, hsnd P₁, ← hQ true]
  refine (UCTransparent.absDiff_add_left_le _ _ _).trans (max_le le_self_add ?_)
  rw [← heq]
  exact le_self_add

/-- **Identical until bad, the bound.** Two stateful oracles that are identical until bad through
the state maps `f₁`, `f₂` (the hypotheses of `run_map_eq_off_bad`) give probabilities that an
adversary outputs `true`, from states with equal images, that differ by at most the probability
that the run against the first ends in a bad state. -/
theorem accept_absDiff_le_bad {D R S₁ S₂ T : Type} (O₁ : S₁ → D → PMF (R × S₁))
    (O₂ : S₂ → D → PMF (R × S₂)) (f₁ : S₁ → T) (f₂ : S₂ → T) (bad : T → Bool)
    (hmono₁ : ∀ s d, bad (f₁ s) = true → ∀ z ∈ (O₁ s d).support, bad (f₁ z.2) = true)
    (hmono₂ : ∀ s d, bad (f₂ s) = true → ∀ z ∈ (O₂ s d).support, bad (f₂ z.2) = true)
    (hstep : ∀ s₁ s₂ d, f₁ s₁ = f₂ s₂ → bad (f₁ s₁) = false → ∀ (r : R) (u : T),
      bad u = false →
        (O₁ s₁ d).map (Prod.map id f₁) (r, u) = (O₂ s₂ d).map (Prod.map id f₂) (r, u))
    (B : OracleAdv D R Bool) (s₁ : S₁) (s₂ : S₂) (hs : f₁ s₁ = f₂ s₂) :
    absDiff (((run O₁ B s₁).map Prod.fst) true) (((run O₂ B s₂).map Prod.fst) true) ≤
      ((run O₁ B s₁).map fun z => bad (f₁ z.2)) true := by
  have h := absDiff_fst_le_bad bad ((run O₁ B s₁).map (Prod.map id f₁))
    ((run O₂ B s₂).map (Prod.map id f₂))
    (run_map_eq_off_bad O₁ O₂ f₁ f₂ bad hmono₁ hmono₂ hstep B s₁ s₂ hs)
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp] at h
  exact h

end CatCrypt.Crypto.OracleAdv
