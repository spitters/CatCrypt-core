/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleLazyMulti

/-!
# Runs of two oracles that answer alike off a bad set of states

Two oracles `O₁ O₂ : σ → D → PMF (R × σ)` that give the same distribution at every state outside
a set `Bad` of oracle states give runs of an adversary whose output distributions differ, on any
event, by at most the probability that the run reaches `Bad`. The run is flagged by
`flagWhen`: the flag is set by a call that starts in a bad state or ends in one, so it records
that the run visited `Bad`. The statements are the state form of `run_gap_le_flagWhen`, whose
bad set is a predicate of the transition.

## Main results

* `OracleAdv.run_gap_le_flag_of_agree_off` — the gap of the two runs on an event is at most the
  probability that the flagged run of the second oracle sets the flag.
* `OracleAdv.run_gap_le_bad_of_agree_off` — for a bad set that the second oracle never leaves,
  the gap is at most the probability that the run of the second oracle ends in `Bad`.
* `OracleAdv.run_gap_le_of_agree_off` — the gap is at most any bound on that probability that
  the caller supplies.
* `OracleAdv.abs_run_sub_le_of_agree_off` — the same bound on the absolute difference of the two
  probabilities as real numbers.
-/

@[expose] public section

namespace CatCrypt.Crypto.OracleAdv

open scoped ENNReal

variable {D R α σ : Type}

private theorem toOuterMeasure_le_one {β : Type} (q : PMF β) (t : Set β) :
    q.toOuterMeasure t ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' x, q x := tsum_le_tsum fun x => by unfold Set.indicator; split_ifs <;> simp
    _ = 1 := q.tsum_coe

/-- **Identical until bad, state form.** If `O₁` and `O₂` agree at every state outside `Bad`,
the output probabilities of any event differ by at most the probability that the run of `O₂`
flagged at the calls that start or end in `Bad` sets the flag. -/
theorem run_gap_le_flag_of_agree_off (Bad : σ → Prop) [DecidablePred Bad]
    (O₁ O₂ : σ → D → PMF (R × σ)) (h : ∀ s d, ¬ Bad s → O₁ s d = O₂ s d)
    (A : OracleAdv D R α) (s : σ) (E : Set α) :
    max ((run O₁ A s).toOuterMeasure {x | x.1 ∈ E} - (run O₂ A s).toOuterMeasure {x | x.1 ∈ E})
      ((run O₂ A s).toOuterMeasure {x | x.1 ∈ E} -
        (run O₁ A s).toOuterMeasure {x | x.1 ∈ E}) ≤
      (run (flagWhen (fun (s : σ) (_ : D) (x : R × σ) => Bad s ∨ Bad x.2) O₂) A
        (s, false)).toOuterMeasure {y | y.2.2 = true} :=
  run_gap_le_flagWhen _ O₁ O₂
    (fun s d x hx => by rw [h s d fun hb => hx (Or.inl hb)]) A s E

/-- The flag of the flagged run of `O₂` implies that the final state is bad, when `Bad` is
closed under the transitions of `O₂`. -/
theorem run_flag_le_bad (Bad : σ → Prop) [DecidablePred Bad] (O₂ : σ → D → PMF (R × σ))
    (hst : ∀ s d x, Bad s → x ∈ (O₂ s d).support → Bad x.2) (A : OracleAdv D R α) (s : σ) :
    (run (flagWhen (fun (s : σ) (_ : D) (x : R × σ) => Bad s ∨ Bad x.2) O₂) A
        (s, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (run O₂ A s).toOuterMeasure {y | Bad y.2} := by
  set F := flagWhen (fun (s : σ) (_ : D) (x : R × σ) => Bad s ∨ Bad x.2) O₂ with hF
  have hinv : ∀ y ∈ (run F A (s, false)).support, y.2.2 = true → Bad y.2.1 := by
    refine run_support_inv F (fun t => t.2 = true → Bad t.1) ?_ A (s, false) (by simp)
    rintro ⟨t, b⟩ d x hI hx
    simp only [hF, flagWhen, PMF.mem_support_map_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    intro hflag
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hflag
    rcases hflag with hb | hb | hb
    · exact hst t d z (hI hb) hz
    · exact hst t d z hb hz
    · exact hb
  have hmap := run_flagWhen_map (fun (s : σ) (_ : D) (x : R × σ) => Bad s ∨ Bad x.2) O₂ A s false
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ ?_
  rintro y ⟨hy, hysupp⟩
  exact hinv y hysupp hy

/-- **Identical until bad, with the bad event on the run of the second oracle.** If `O₁` and
`O₂` agree at every state outside `Bad` and `O₂` never leaves `Bad`, the output
probabilities of any event differ by at most the probability that the run of `O₂` ends in
`Bad`. -/
theorem run_gap_le_bad_of_agree_off (Bad : σ → Prop) (O₁ O₂ : σ → D → PMF (R × σ))
    (h : ∀ s d, ¬ Bad s → O₁ s d = O₂ s d)
    (hst : ∀ s d x, Bad s → x ∈ (O₂ s d).support → Bad x.2) (A : OracleAdv D R α) (s : σ)
    (E : Set α) :
    max ((run O₁ A s).toOuterMeasure {x | x.1 ∈ E} - (run O₂ A s).toOuterMeasure {x | x.1 ∈ E})
      ((run O₂ A s).toOuterMeasure {x | x.1 ∈ E} -
        (run O₁ A s).toOuterMeasure {x | x.1 ∈ E}) ≤
      (run O₂ A s).toOuterMeasure {y | Bad y.2} := by
  classical
  exact (run_gap_le_flag_of_agree_off Bad O₁ O₂ h A s E).trans (run_flag_le_bad Bad O₂ hst A s)

/-- **Identical until bad, with a bound on the bad event supplied by the caller.** -/
theorem run_gap_le_of_agree_off (Bad : σ → Prop) (O₁ O₂ : σ → D → PMF (R × σ))
    (h : ∀ s d, ¬ Bad s → O₁ s d = O₂ s d)
    (hst : ∀ s d x, Bad s → x ∈ (O₂ s d).support → Bad x.2) (A : OracleAdv D R α) (s : σ)
    (E : Set α) (ε : ℝ≥0∞) (hε : (run O₂ A s).toOuterMeasure {y | Bad y.2} ≤ ε) :
    max ((run O₁ A s).toOuterMeasure {x | x.1 ∈ E} - (run O₂ A s).toOuterMeasure {x | x.1 ∈ E})
      ((run O₂ A s).toOuterMeasure {x | x.1 ∈ E} -
        (run O₁ A s).toOuterMeasure {x | x.1 ∈ E}) ≤ ε :=
  (run_gap_le_bad_of_agree_off Bad O₁ O₂ h hst A s E).trans hε

/-- **Identical until bad, on real-valued probabilities.** The absolute difference of the two
output probabilities of an event is at most the bound `ε` on the probability that the run of
`O₂` ends in `Bad`. -/
theorem abs_run_sub_le_of_agree_off (Bad : σ → Prop) (O₁ O₂ : σ → D → PMF (R × σ))
    (h : ∀ s d, ¬ Bad s → O₁ s d = O₂ s d)
    (hst : ∀ s d x, Bad s → x ∈ (O₂ s d).support → Bad x.2) (A : OracleAdv D R α) (s : σ)
    (E : Set α) (ε : ℝ≥0∞) (hε : (run O₂ A s).toOuterMeasure {y | Bad y.2} ≤ ε) (hε' : ε ≠ ⊤) :
    |((run O₁ A s).toOuterMeasure {x | x.1 ∈ E}).toReal -
        ((run O₂ A s).toOuterMeasure {x | x.1 ∈ E}).toReal| ≤ ε.toReal := by
  have hgap := run_gap_le_of_agree_off Bad O₁ O₂ h hst A s E ε hε
  have h1 : (run O₁ A s).toOuterMeasure {x | x.1 ∈ E} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
  have h2 : (run O₂ A s).toOuterMeasure {x | x.1 ∈ E} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
  have hab := (max_le_iff.mp hgap)
  rw [abs_sub_le_iff]
  constructor
  · have := tsub_le_iff_left.mp hab.1
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2, hε'⟩) this
    rw [ENNReal.toReal_add h2 hε'] at this
    linarith
  · have := tsub_le_iff_left.mp hab.2
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, hε'⟩) this
    rw [ENNReal.toReal_add h1 hε'] at this
    linarith

end CatCrypt.Crypto.OracleAdv
