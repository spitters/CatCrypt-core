/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleAdversary

/-!
# Run lemmas for adaptive oracle adversaries with flagged oracle states

Equations and invariants for `OracleAdv.run` against stateful oracles whose
state carries a flag. A flag is either a Boolean (identical until bad) or an
optional reason recording the first event of interest, which the oracle never
changes once it is set.

## Main definitions

* `OracleAdv.withFlag O bad` — the oracle `O` with a sticky Boolean flag set by
  the transition predicate `bad`
* `OracleAdv.withReason O reason` — the oracle `O` with an optional reason set by
  the first transition on which `reason` returns a value

## Main results

* `OracleAdv.run_withFlag_map` — forgetting the flag of `withFlag O bad` gives the
  run against `O`
* `OracleAdv.run_withReason_map` — forgetting the reason of `withReason O reason`
  gives the run against `O`
* `OracleAdv.run_flag_event_eq` — two flagged oracles that agree on every
  transition into an unflagged state give runs with the same probability of
  every event contained in the unflagged outcomes
* `OracleAdv.run_map_reason_eq` — two oracles with sticky reasons that agree on
  every transition from a state without a reason give runs with the same
  distribution of the final reason
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open scoped ENNReal

namespace OracleAdv

variable {D R α : Type}

/-- A distribution whose support lies in the fibre of `f` over `c` maps to the
point mass at `c`. -/
theorem _root_.PMF.map_eq_pure_of_support {β γ : Type} (p : PMF β) (f : β → γ) (c : γ)
    (h : ∀ x ∈ p.support, f x = c) : p.map f = PMF.pure c := by
  have : p.map f = p.map (fun _ => c) := by
    ext y
    simp only [PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ p.support
    · rw [h x hx]
    · simp [(PMF.apply_eq_zero_iff p x).mpr hx]
  rw [this]
  exact PMF.map_const p c

/-! ## Boolean flags -/

section Flag

variable {σ : Type}

/-- The oracle `O` with a sticky flag: a transition from `t` on query `d` to
answer `r` and state `t'` sets the flag when `bad t d r t'` holds. -/
noncomputable def withFlag (O : σ → D → PMF (R × σ)) (bad : σ → D → R → σ → Bool) :
    σ × Bool → D → PMF (R × (σ × Bool)) :=
  fun s d => (O s.1 d).map fun x => (x.1, (x.2, s.2 || bad s.1 d x.1 x.2))

/-- Forgetting the flag of `withFlag O bad` gives the run against `O`. -/
theorem run_withFlag_map (O : σ → D → PMF (R × σ)) (bad : σ → D → R → σ → Bool)
    (A : OracleAdv D R α) (s : σ × Bool) :
    (run (withFlag O bad) A s).map (Prod.map id Prod.fst) = run O A s.1 := by
  refine run_map_state (withFlag O bad) O Prod.fst (fun s d => ?_) A s
  simp only [withFlag, PMF.map_comp]
  exact PMF.map_id _

theorem withFlag_sticky (O : σ → D → PMF (R × σ)) (bad : σ → D → R → σ → Bool)
    (t : σ) (d : D) (r : R) (t' : σ) : withFlag O bad (t, true) d (r, (t', false)) = 0 := by
  simp [withFlag, PMF.map_apply]

/-- Two flagged oracles with sticky flags that agree on every transition into an
unflagged state give runs with the same probability of every event of unflagged
outcomes. -/
theorem run_flag_event_eq (O₁ O₂ : σ × Bool → D → PMF (R × (σ × Bool)))
    (h₁ : ∀ t d r t', O₁ (t, true) d (r, (t', false)) = 0)
    (h₂ : ∀ t d r t', O₂ (t, true) d (r, (t', false)) = 0)
    (hagree : ∀ s d r t', O₁ s d (r, (t', false)) = O₂ s d (r, (t', false)))
    (A : OracleAdv D R α) (s : σ × Bool) (P : α → σ → Prop) :
    (run O₁ A s).toOuterMeasure {x | x.2.2 = false ∧ P x.1 x.2.1} =
      (run O₂ A s).toOuterMeasure {x | x.2.2 = false ∧ P x.1 x.2.1} := by
  classical
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  obtain ⟨a, t', f⟩ := x
  cases f with
  | true => simp [Set.indicator]
  | false =>
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · exact run_apply_flag_false_eq O₁ O₂ h₁ h₂ hagree A s a t'
    · rfl

end Flag

/-! ## First-event reasons -/

section Reason

variable {σ ρ : Type}

/-- The oracle `O` with an optional reason: a state without a reason takes the
value of `reason t d r t'` on the transition from `t` on query `d` to answer `r`
and state `t'`; a state with a reason keeps it. -/
noncomputable def withReason (O : σ → D → PMF (R × σ))
    (reason : σ → D → R → σ → Option ρ) : σ × Option ρ → D → PMF (R × (σ × Option ρ)) :=
  fun s d => (O s.1 d).map fun x => (x.1, (x.2, s.2.or (reason s.1 d x.1 x.2)))

/-- Forgetting the reason of `withReason O reason` gives the run against `O`. -/
theorem run_withReason_map (O : σ → D → PMF (R × σ)) (reason : σ → D → R → σ → Option ρ)
    (A : OracleAdv D R α) (s : σ × Option ρ) :
    (run (withReason O reason) A s).map (Prod.map id Prod.fst) = run O A s.1 := by
  refine run_map_state (withReason O reason) O Prod.fst (fun s d => ?_) A s
  simp only [withReason, PMF.map_comp]
  exact PMF.map_id _

theorem withReason_sticky (O : σ → D → PMF (R × σ)) (reason : σ → D → R → σ → Option ρ)
    (t : σ) (c : ρ) (d : D) (x : R × (σ × Option ρ))
    (hx : x ∈ (withReason O reason (t, some c) d).support) : x.2.2 = some c := by
  simp only [withReason, PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, -, rfl⟩ := hx
  rfl

/-- A run started from a state with reason `c` against an oracle that keeps
reasons ends with reason `c`. -/
theorem run_map_reason_of_some (O : σ × Option ρ → D → PMF (R × (σ × Option ρ)))
    (hO : ∀ t c d x, x ∈ (O (t, some c) d).support → x.2.2 = some c)
    (A : OracleAdv D R α) (t : σ) (c : ρ) :
    (run O A (t, some c)).map (fun x => x.2.2) = PMF.pure (some c) := by
  refine PMF.map_eq_pure_of_support _ _ _ ?_
  refine run_support_inv O (fun s => s.2 = some c) ?_ A (t, some c) rfl
  intro s d x hs hx
  obtain ⟨t₀, o⟩ := s
  simp only at hs
  subst hs
  exact hO t₀ c d x hx

/-- Two oracles that keep reasons, agree on every transition from a state without a
reason into a state without a reason, and give every reason the same probability
on every transition from a state without a reason, give runs with the same
distribution of the final reason. -/
theorem run_map_reason_eq (O₁ O₂ : σ × Option ρ → D → PMF (R × (σ × Option ρ)))
    (h₁ : ∀ t c d x, x ∈ (O₁ (t, some c) d).support → x.2.2 = some c)
    (h₂ : ∀ t c d x, x ∈ (O₂ (t, some c) d).support → x.2.2 = some c)
    (hnone : ∀ t d r t', O₁ (t, none) d (r, (t', none)) = O₂ (t, none) d (r, (t', none)))
    (hsome : ∀ t d c, (O₁ (t, none) d).map (fun x => x.2.2) (some c) =
      (O₂ (t, none) d).map (fun x => x.2.2) (some c))
    (A : OracleAdv D R α) (s : σ × Option ρ) :
    (run O₁ A s).map (fun x => x.2.2) = (run O₂ A s).map (fun x => x.2.2) := by
  classical
  obtain ⟨t, o⟩ := s
  cases o with
  | some c => rw [run_map_reason_of_some O₁ h₁, run_map_reason_of_some O₂ h₂]
  | none =>
    induction A generalizing t with
    | ret a => rfl
    | rand p k ih => simp only [run_rand, PMF.map_bind, ih]
    | query d k ih =>
      simp only [run_query, PMF.map_bind]
      -- the continuation, as a function of the outcome, is the same for both oracles
      set G : R × (σ × Option ρ) → PMF (Option ρ) := fun x =>
        (run O₁ (k x.1) x.2).map fun y => y.2.2 with hG
      have hG₂ : (fun x : R × (σ × Option ρ) => (run O₂ (k x.1) x.2).map fun y => y.2.2) = G := by
        funext x
        obtain ⟨r, t', o'⟩ := x
        cases o' with
        | some c =>
          simp only [hG]
          rw [run_map_reason_of_some O₁ h₁, run_map_reason_of_some O₂ h₂]
        | none => exact (ih r t').symm
      rw [hG₂]
      have hGs : ∀ (x : R × (σ × Option ρ)) c, x.2.2 = some c → G x = PMF.pure (some c) := by
        intro x c hx
        obtain ⟨r, t', o'⟩ := x
        simp only at hx
        subst hx
        exact run_map_reason_of_some O₁ h₁ _ _ _
      ext v
      simp only [PMF.bind_apply]
      have split : ∀ (O : R × (σ × Option ρ) → ℝ≥0∞) (x : R × (σ × Option ρ)),
          O x * G x v = (if x.2.2 = none then O x * G x v else 0) +
            (if x.2.2 = none then 0 else if x.2.2 = v then O x else 0) := by
        intro O x
        cases hx : x.2.2 with
        | none => simp
        | some c =>
          rw [hGs x c hx, PMF.pure_apply]
          by_cases hv : v = some c
          · subst hv; simp
          · simp [hv, Ne.symm hv]
      rw [tsum_congr (split (O₁ (t, none) d)), tsum_congr (split (O₂ (t, none) d)),
        ENNReal.tsum_add, ENNReal.tsum_add]
      congr 1
      · refine tsum_congr fun x => ?_
        obtain ⟨r, t', o'⟩ := x
        cases o' with
        | none => simp [hnone]
        | some c => simp
      · cases v with
        | none =>
          have z : ∀ (O : R × (σ × Option ρ) → ℝ≥0∞) (x : R × (σ × Option ρ)),
              (if x.2.2 = none then 0 else if x.2.2 = none then O x else 0) = 0 := by
            intro O x
            by_cases h : x.2.2 = none
            · rw [ite_eq_left h]
            · rw [ite_eq_right h, ite_eq_right h]
          rw [tsum_congr (z _), tsum_congr (z _)]
        | some c =>
          have e₁ := PMF.map_apply (fun x : R × (σ × Option ρ) => x.2.2) (O₁ (t, none) d) (some c)
          have e₂ := PMF.map_apply (fun x : R × (σ × Option ρ) => x.2.2) (O₂ (t, none) d) (some c)
          have h := hsome t d c
          rw [e₁, e₂] at h
          have k : ∀ O : R × (σ × Option ρ) → ℝ≥0∞,
              (∑' x : R × (σ × Option ρ), if x.2.2 = none then 0 else
                if x.2.2 = some c then O x else 0) =
              ∑' x : R × (σ × Option ρ), if some c = x.2.2 then O x else 0 := by
            intro O
            refine tsum_congr fun x => ?_
            cases x.2.2 <;> simp [eq_comm]
          rw [k, k]
          convert h

end Reason

end OracleAdv

end CatCrypt.Crypto
