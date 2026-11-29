/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleFlagCount

/-!
# Invariants and flag probability of a run indexed by the number of calls

The invariant of `OracleFlagCount` is here a family `I k` indexed by the number `k` of calls made
so far, and it need only be kept by the calls made before a bound `N`. An adversary asking at
most `n` queries from a state satisfying `I k` with `k + n ≤ N` never makes a call past `N`, so
the conclusions of `run_flag_le_sum_of_inv`, `run_flagWhen_le_sum_of_inv` and `run_support_inv`
hold for it. This form serves invariants that bound a counter of the state by the number of
calls.

## Main results

* `OracleAdv.run_flag_le_sum_of_inv_idx` — the flag bound for an oracle on flagged states.
* `OracleAdv.run_flagWhen_le_sum_of_inv_idx` — the flag bound for `flagWhen bad O`.
* `OracleAdv.run_support_inv_idx` — each final state satisfies `I (k + j)` for some `j ≤ n`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

open scoped ENNReal

variable {D R σ α : Type}

/-- **Flag probability of a run along a count, with an invariant indexed by the calls.** Let
every call made from an unflagged state `t` satisfying `I k` with `k < N` set the flag with
probability at most `c (len t)` for a monotone `c`, and let each of its unflagged successors
satisfy `I (k + 1)` and have `len` at most `len t + ℓ`. An adversary asking at most `n` queries
from an unflagged state `t` satisfying `I k` with `k + n ≤ N` sets the flag with probability at
most `∑ i < n, c (len t + i * ℓ)`. -/
theorem run_flag_le_sum_of_inv_idx (O : σ × Bool → D → PMF (R × (σ × Bool)))
    (I : ℕ → σ → Prop) (len : σ → ℕ) (ℓ : ℕ) (c : ℕ → ℝ≥0∞) (hc : Monotone c) (N : ℕ)
    (hstep : ∀ k t d, k < N → I k t →
      (O (t, false) d).toOuterMeasure {x | x.2.2 = true} ≤ c (len t))
    (hlen : ∀ k t d, k < N → I k t → ∀ x ∈ (O (t, false) d).support, x.2.2 = false →
      I (k + 1) x.2.1 ∧ len x.2.1 ≤ len t + ℓ)
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBound n) (k : ℕ) (hk : k + n ≤ N) (t : σ)
    (ht : I k t) :
    (run O A (t, false)).toOuterMeasure {x | x.2.2 = true} ≤
      ∑ i ∈ Finset.range n, c (len t + i * ℓ) := by
  induction A generalizing n k t with
  | ret a => simp [PMF.toOuterMeasure_pure_apply]
  | rand p q ih =>
    rw [run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (run O (q b) (t, false)).toOuterMeasure _
        ≤ ∑' b, p b * ∑ i ∈ Finset.range n, c (len t + i * ℓ) :=
          tsum_le_tsum fun b => by gcongr; exact ih b n (hA b) k hk t ht
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d q ih =>
    cases n with
    | zero => exact hA.elim
    | succ n =>
    set T : ℝ≥0∞ := ∑ i ∈ Finset.range n, c (len t + (i + 1) * ℓ)
    rw [run_query, PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ x : R × (σ × Bool), O (t, false) d x *
        (run O (q x.1) x.2).toOuterMeasure {x | x.2.2 = true} ≤
        O (t, false) d x * ((if x.2.2 = true then 1 else 0) + T) := by
      intro x
      by_cases hx : x ∈ (O (t, false) d).support
      · gcongr
        obtain ⟨r, t', fl⟩ := x
        cases fl with
        | true =>
          exact ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))).trans
            (by simp)
        | false =>
          simp only [Bool.false_eq_true, ite_false, zero_add]
          obtain ⟨hI', hlen'⟩ := hlen k t d (by omega) ht _ hx rfl
          refine (ih r n (hA r) (k + 1) (by omega) t' hI').trans
            (Finset.sum_le_sum fun i _ => hc ?_)
          grind
      · simp_all [zero_mul]
    calc ∑' x, O (t, false) d x * (run O (q x.1) x.2).toOuterMeasure {x | x.2.2 = true}
        ≤ ∑' x, O (t, false) d x * ((if x.2.2 = true then 1 else 0) + T) :=
          tsum_le_tsum hterm
      _ = (O (t, false) d).toOuterMeasure {x | x.2.2 = true} + T := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_eq_tsum_ite]
      _ ≤ c (len t) + T := by gcongr; exact hstep k t d (by omega) ht
      _ = ∑ i ∈ Finset.range (n + 1), c (len t + i * ℓ) := by
          rw [Finset.sum_range_succ', zero_mul, add_zero, add_comm]

/-- **A bad flag along a count, with an invariant indexed by the calls.** Let every call of `O`
made from a state `s` satisfying `I k` with `k < N` reach states satisfying `I (k + 1)` with
`Ψ` at most `Ψ s + ℓ`, unless the transition is bad, and make a bad transition with probability
at most `c (Ψ s)` for a monotone `c`. An adversary asking at most `n` queries from `s`
satisfying `I k` with `k + n ≤ N` sets the flag of `flagWhen bad O` with probability at most
`∑ i < n, c (Ψ s + i * ℓ)`. -/
theorem run_flagWhen_le_sum_of_inv_idx (O : σ → D → PMF (R × σ))
    (bad : σ → D → R × σ → Prop) [∀ s d x, Decidable (bad s d x)] (I : ℕ → σ → Prop)
    (Ψ : σ → ℕ) (ℓ : ℕ) (c : ℕ → ℝ≥0∞) (hc : Monotone c) (N : ℕ)
    (hI : ∀ k s d, k < N → I k s → ∀ x ∈ (O s d).support, ¬ bad s d x →
      I (k + 1) x.2 ∧ Ψ x.2 ≤ Ψ s + ℓ)
    (hbad : ∀ k s d, k < N → I k s → (O s d).toOuterMeasure {x | bad s d x} ≤ c (Ψ s))
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBound n) (k : ℕ) (hk : k + n ≤ N) (s : σ)
    (hs : I k s) :
    (run (flagWhen bad O) A (s, false)).toOuterMeasure {y | y.2.2 = true} ≤
      ∑ i ∈ Finset.range n, c (Ψ s + i * ℓ) := by
  refine run_flag_le_sum_of_inv_idx (flagWhen bad O) I Ψ ℓ c hc N (fun k t d hk ht => ?_)
    (fun k t d hk ht x hx hf => ?_) A n hA k hk s hs
  · rw [flagWhen, PMF.toOuterMeasure_map_apply]
    refine (le_of_eq (congrArg _ ?_)).trans (hbad k t d hk ht)
    ext x
    simp
  · simp only [flagWhen, PMF.support_map, Set.mem_image] at hx
    obtain ⟨x₀, h₀, rfl⟩ := hx
    simp only [Bool.false_or, decide_eq_false_iff_not] at hf
    exact hI k t d hk ht x₀ h₀ hf

/-- **An invariant indexed by the calls holds at the end of a run.** Let every call made from a
state `s` satisfying `I k` with `k < N` reach states satisfying `I (k + 1)`. Each final state of
a run of an adversary asking at most `n` queries from `s` satisfying `I k` with `k + n ≤ N`
satisfies `I (k + j)` for some `j ≤ n`. -/
theorem run_support_inv_idx {S : Type} (O : S → D → PMF (R × S)) (I : ℕ → S → Prop) (N : ℕ)
    (hO : ∀ k s d x, k < N → I k s → x ∈ (O s d).support → I (k + 1) x.2)
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBound n) (k : ℕ) (hk : k + n ≤ N) (s : S)
    (hs : I k s) : ∀ x ∈ (run O A s).support, ∃ j ≤ n, I (k + j) x.2 := by
  induction A generalizing n k s with
  | ret a =>
    intro x hx
    rw [run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨0, Nat.zero_le _, hs⟩
  | rand p q ih =>
    intro x hx
    rw [run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact ih b n (hA b) k hk s hs x hx
  | query d q ih =>
    cases n with
    | zero => exact hA.elim
    | succ n =>
    intro x hx
    rw [run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨j, hj, hI⟩ := ih y.1 n (hA y.1) (k + 1) (by omega) y.2
      (hO k s d y (by omega) hs hy) x hx
    exact ⟨j + 1, by omega, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩

end CatCrypt.Crypto.OracleAdv
