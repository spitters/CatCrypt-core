/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCIndexedDynamic
public import CatCryptCore.Crypto.UCPullback
public import CatCryptCore.Complexity.D.Asymptotic

/-!
# Asymptotic statistical realization of families of reactive systems

`RealizesAsym X Y` states that the family `X` of reactive systems, indexed by the security
parameter, realizes the family `Y` against every family of environments with polynomially many
activations, at a negligible advantage. The environments are not bounded in time, so the notion is
statistical: it is Definition 3 of D. Unruh, *Universally Composable Quantum Multi-Party
Computation* (EUROCRYPT 2010), for classical systems and a polynomial number of activations.

## Main definitions

* `RealizesAsym`: asymptotic statistical realization.

## Main results

* `isPolyBound_mul`: the product of two polynomially bounded functions is polynomially bounded.
* `RealizesAsym.refl`, `RealizesAsym.trans`: reflexivity and transitivity.
* `RealizesAsym.of_realizes_rounds`: a negligible bound for each activation suffices.
* `RealizesAsym.indexed_of_const`: indexed copies over any index types (Unruh, Theorem 13,
  statistical case).
* `RealizesAsym.map`: closure under environment pullbacks whose reduced environments make
  polynomially many activations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D MultiHybrid
open scoped ENNReal

/-- The product of two polynomially bounded functions is polynomially bounded. -/
theorem isPolyBound_mul {p q : ℕ → ℕ} (hp : IsPolyBound p) (hq : IsPolyBound q) :
    IsPolyBound fun n => p n * q n := by
  obtain ⟨c, d, hp⟩ := hp
  obtain ⟨c', d', hq⟩ := hq
  refine ⟨c * c', d + d', fun n => ?_⟩
  calc p n * q n ≤ (c * (n + 1) ^ d) * (c' * (n + 1) ^ d') := Nat.mul_le_mul (hp n) (hq n)
    _ = c * c' * (n + 1) ^ (d + d') := by ring

variable {τ υ ω E O E₁ O₁ : ℕ → Type}

/-- The family `X` realizes the family `Y` asymptotically against environments with polynomially
many activations: for every polynomially bounded `p` and every family of environments whose
member at `k` makes at most `p k` activations, the advantage at `k` is negligible in `k`. The
environments are not bounded in time, so this is the statistical notion. -/
def RealizesAsym (X : ∀ k, Sys (τ k) (E k) (O k)) (Y : ∀ k, Sys (υ k) (E k) (O k)) : Prop :=
  ∀ p : ℕ → ℕ, IsPolyBound p → ∀ (ζ : ℕ → Type)
    (Z : ∀ k, Env (Strat (ζ k) (E k) (O k)) (ζ k)), (∀ k, (Z k).input.rounds ≤ p k) →
      IsNegligible fun k => adv (X k) (Y k) (Z k)

/-- Every family realizes itself asymptotically. -/
theorem RealizesAsym.refl (X : ∀ k, Sys (τ k) (E k) (O k)) : RealizesAsym X X := by
  intro p _ ζ Z _
  simpa [adv_eq, absDiff_self] using isNegligible_zero

/-- Asymptotic realization is transitive. -/
theorem RealizesAsym.trans {X : ∀ k, Sys (τ k) (E k) (O k)} {Y : ∀ k, Sys (υ k) (E k) (O k)}
    {W : ∀ k, Sys (ω k) (E k) (O k)} (h₁ : RealizesAsym X Y) (h₂ : RealizesAsym Y W) :
    RealizesAsym X W := by
  intro p hp ζ Z hZ
  refine isNegligible_of_le_eventually
    (isNegligible_add (h₁ p hp ζ Z hZ) (h₂ p hp ζ Z hZ)) ⟨0, fun k _ => ?_⟩
  simp only [adv_eq]
  exact absDiff_triangle _ _ _

/-- **From concrete to asymptotic realization.** A bound of a negligible `ε k` for each
activation of the environment gives asymptotic realization. -/
theorem RealizesAsym.of_realizes_rounds {X : ∀ k, Sys (τ k) (E k) (O k)}
    {Y : ∀ k, Sys (υ k) (E k) (O k)} {ε : ℕ → ℝ≥0∞} (hε : IsNegligible ε)
    (h : ∀ k, Realizes (X k) (Y k) fun _ Z => Z.input.rounds * ε k) : RealizesAsym X Y := by
  intro p hp ζ Z hZ
  refine isNegligible_of_le_eventually (isNegligible_polyBound_mul hp hε) ⟨0, fun k _ => ?_⟩
  refine (h k (ζ k) (Z k)).trans ?_
  dsimp only
  gcongr
  exact hZ k

/-- **Polynomially many instances, statistical** (Unruh, Theorem 13, statistical case). If the
members realize each other at a negligible distance `ε k` against every environment, their
indexed copies over any index types realize each other asymptotically. -/
theorem RealizesAsym.indexed_of_const {ι : ℕ → Type} [∀ k, DecidableEq (ι k)]
    {X : ∀ k, Sys (τ k) (E k) (O k)} {Y : ∀ k, Sys (υ k) (E k) (O k)}
    (hX : ∀ k t e, SPComp.NoFail ((X k).step t e))
    (hY : ∀ k t e, SPComp.NoFail ((Y k).step t e))
    (idle : ∀ k, E k) {oX oY : ∀ k, O k} (hXi : ∀ k, IdleAt (X k) (idle k) (oX k))
    (hYi : ∀ k, IdleAt (Y k) (idle k) (oY k)) {ε : ℕ → ℝ≥0∞} (hε : IsNegligible ε)
    (h : ∀ k, Realizes (X k) (Y k) fun _ _ => ε k) :
    RealizesAsym (fun k => (X k).indexed (ι := ι k)) (fun k => (Y k).indexed (ι := ι k)) :=
  RealizesAsym.of_realizes_rounds hε fun k =>
    realizes_indexed_rounds_uniform (hY k) (hX k) (idle k) (hXi k) (hYi k) (h k) (ε k)
      fun _ _ => le_rfl

/-- **Closure under contexts.** A family of environment pullbacks whose reduced environments make
polynomially many activations sends asymptotically realizing families of admissible systems to
asymptotically realizing families. -/
theorem RealizesAsym.map {X : ∀ k, Sys (τ k) (E k) (O k)} {Y : ∀ k, Sys (υ k) (E k) (O k)}
    (F : ∀ k, EnvPullback (E k) (O k) (E₁ k) (O₁ k))
    (hF : ∃ Q : ℕ → ℕ, IsPolyBound Q ∧ ∀ (k : ℕ) (ζ : Type)
      (Z : Env (Strat ζ (E₁ k) (O₁ k)) ζ),
      ((F k).pull Z).input.rounds ≤ Q k * Z.input.rounds + Q k)
    (hX : ∀ k, (F k).Adm (X k)) (hY : ∀ k, (F k).Adm (Y k)) (h : RealizesAsym X Y) :
    RealizesAsym (fun k => (F k).map (X k)) (fun k => (F k).map (Y k)) := by
  intro p hp ζ Z hZ
  obtain ⟨Q, hQ, hpull⟩ := hF
  have hneg := h (fun k => Q k * p k + Q k) ((isPolyBound_mul hQ hp).add hQ)
    (fun k => (F k).Ctx (ζ k)) (fun k => (F k).pull (Z k)) fun k =>
      (hpull k (ζ k) (Z k)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hZ k)) _)
  exact isNegligible_of_le_eventually hneg
    ⟨0, fun k _ => ((F k).adv_map (hX k) (hY k) (Z k)).le⟩

end CatCrypt.Crypto.UCTransparent
