/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleStop
public import CatCryptCore.GameLang.LinkStop
public import CatCryptCore.Crypto.OracleRunMapBad

/-!
# Runs of oracle adversaries up to a flag and a stop

Two stateful oracles `O₁` and `O₂` are related by a state map `g`, with a sticky flag `F` on the
states of `O₁` only and a sticky stop `Z` on the states of `O₂`. When the calls of `O₁` from
states off the flag and off the stop agree, mapped by `g`, with the calls of `O₂` on every
transition into a state off the stop, the expectations of outcome functions that agree along `g`
off the flag and are constant at the stop differ by at most the probability of the flag at the
end of the run of `O₁`. This is the one-sided form of the step up to a bad event: the flag lives
on one side only, and the other side may stop where the first side has no observation.

The step is stated for runs of adversaries (`run_upToFlag`), and for keyed games with a judge
(`acceptJudge_upToFlag`). Two weakenings of the step hypothesis follow: the outcomes on the flag
may be mapped by a second map chosen per state and call (`run_upToFlagAlt`), and the invariant
may be indexed by the number of queries the adversary may still ask (`run_upToFlagAltIdx`). An
invariant that holds only below a bound on a call counter is such an indexed invariant
(`counterInv`, `counterInv_step`). A sticky flag that every call `d` sets with probability at most
`cost d * ε` is set by an adversary of cost at most `n` with probability at most `n * ε`
(`run_flag_le_mul`).

## Main definitions

* `OracleAdv.flagMass F p` — the probability of the flag `F` at the end of a run `p`
* `OracleAdv.flagProb K F B` — the probability of the flag in the keyed game `K` under `B`
* `OracleAdv.RetAll P p` — every result of the program `p` satisfies `P`
* `OracleAdv.counterInv L c n` — the indexed invariant of an invariant `L` at a call counter

## Main results

* `OracleAdv.run_upToFlag`, `OracleAdv.acceptJudge_upToFlag` — the one-sided step up to a flag
* `OracleAdv.run_upToFlagAlt`, `OracleAdv.acceptJudge_upToFlagAlt`, `OracleAdv.hstepAlt_of_eq` —
  the step with a second map on the flag
* `OracleAdv.run_upToFlagAltIdx`, `OracleAdv.acceptJudge_upToFlagAltIdx` — the step with a second
  map on the flag, for an invariant indexed by the remaining queries
* `OracleAdv.run_flag_le_mul` — the bound of a flag by the cost of the adversary
* `OracleAdv.run_support_retAll`, `OracleAdv.tsum_run_query_le` — results of programs that satisfy
  a predicate
* `OracleAdv.isQueryBound_of_by_one` — a bound of cost one per query is a query bound
* `OracleAdv.counterInv_step`, `OracleAdv.counterInv_init` — the indexed invariant of an invariant
  at a call counter
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Sums against distributions -/

section Sums

variable {X Y : Type}

/-- A sum against a bind is the sum against the first distribution of the inner sums. -/
theorem tsum_bind_mul (p : PMF X) (q : X → PMF Y) (f : Y → ℝ≥0∞) :
    ∑' y, (p.bind q) y * f y = ∑' x, p x * ∑' y, q x y * f y := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact tsum_comm

/-- A sum against a point mass is the value at the point. -/
theorem tsum_pure_mul (x : X) (f : X → ℝ≥0∞) : ∑' y, PMF.pure x y * f y = f x := by
  rw [tsum_eq_single x (fun y hy => by simp [PMF.pure_apply, hy])]
  simp

/-- A sum against a distribution of a function constant on its support is the constant. -/
theorem tsum_mul_eq_of_support (p : PMF X) (f : X → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ x ∈ p.support, f x = c) : ∑' x, p x * f x = c := by
  calc ∑' x, p x * f x = ∑' x, p x * c := tsum_congr fun x => by
        by_cases hx : x ∈ p.support
        · rw [h x hx]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hx, zero_mul, zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A sum against a distribution of a function bounded by one is at most one. -/
theorem tsum_mul_le_one (p : PMF X) (f : X → ℝ≥0∞) (h : ∀ x, f x ≤ 1) :
    ∑' x, p x * f x ≤ 1 := by
  calc ∑' x, p x * f x ≤ ∑' x, p x * 1 := tsum_le_tsum fun x => by gcongr; exact h x
    _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A pointwise bound on the support by a sum gives the bound of the sums. -/
theorem tsum_mul_le_add (p : PMF X) (a b c : X → ℝ≥0∞)
    (h : ∀ x ∈ p.support, a x ≤ b x + c x) :
    ∑' x, p x * a x ≤ ∑' x, p x * b x + ∑' x, p x * c x := by
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [← mul_add]
    gcongr
    exact h x hx
  · simp [(PMF.apply_eq_zero_iff _ _).2 hx]

open Classical in
/-- **Two distributions that agree off a set** give the same sum of a function that is constant
on the set: the masses of the set agree as well. -/
theorem tsum_mul_eq_of_eq_off (μ ν : PMF X) (Z : X → Prop) (o : ℝ≥0∞) (H : X → ℝ≥0∞)
    (hH : ∀ x, Z x → H x = o) (h : ∀ x, ¬ Z x → μ x = ν x) :
    ∑' x, μ x * H x = ∑' x, ν x * H x := by
  have hm : ∀ π : PMF X, ∑' x, π x * H x =
      (∑' x, if Z x then π x else 0) * o + ∑' x, if Z x then 0 else π x * H x := by
    intro π
    rw [ENNReal.tsum_eq_ite_add_ite _ Z, ← ENNReal.tsum_mul_right]
    congr 1
    exact tsum_congr fun x => by by_cases hx : Z x <;> simp [hx, hH x]
  have hZ : (∑' x, if Z x then μ x else 0) = ∑' x, if Z x then ν x else 0 := by
    have h1 := μ.tsum_coe
    have h2 := ν.tsum_coe
    rw [ENNReal.tsum_eq_ite_add_ite _ Z] at h1 h2
    have e : (∑' x, if Z x then 0 else μ x) = ∑' x, if Z x then 0 else ν x :=
      tsum_congr fun x => by by_cases hx : Z x <;> simp [hx, h x]
    rw [e] at h1
    have hfin : (∑' x, if Z x then 0 else ν x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (h2 ▸ le_add_self)
    exact (ENNReal.add_left_inj hfin).1 (h1.trans h2.symm)
  rw [hm μ, hm ν, hZ]
  congr 1
  exact tsum_congr fun x => by by_cases hx : Z x <;> simp [hx, h x]

end Sums

/-! ## The one-sided step up to a flag -/

section UpToFlag

variable {D R α W S : Type} (O₁ : W → D → PMF (R × W)) (O₂ : S → D → PMF (R × S)) (g : W → S)
  (F : W → Prop) [DecidablePred F] (Z : S → Prop)

/-- The probability of the flag `F` at the end of a run: the sum of its indicator. -/
noncomputable def flagMass (p : PMF (α × W)) : ℝ≥0∞ :=
  ∑' y, p y * (if F y.2 then 1 else 0)

/-- From a state of a sticky flag the run ends in the flag. -/
theorem flagMass_run_of_flag (hF : ∀ w d, F w → ∀ y ∈ (O₁ w d).support, F y.2)
    (A : OracleAdv D R α) (w : W) (hw : F w) : flagMass F (OracleAdv.run O₁ A w) = 1 := by
  refine tsum_mul_eq_of_support _ _ _ fun y hy => ?_
  have := OracleAdv.run_support_inv O₁ F (fun s d x hs hx => hF s d hs x hx) A w hw y hy
  simp [this]

/-- From a state of a sticky stop with a constant outcome, the expectation is the constant. -/
theorem tsum_run_of_stop (hZ₂ : ∀ s d, Z s → ∀ y ∈ (O₂ s d).support, Z y.2)
    (f₂ : α × S → ℝ≥0∞) (o : ℝ≥0∞) (hZo : ∀ a s, Z s → f₂ (a, s) = o)
    (A : OracleAdv D R α) (s : S) (hs : Z s) :
    ∑' z, OracleAdv.run O₂ A s z * f₂ z = o := by
  refine tsum_mul_eq_of_support _ _ _ fun z hz => hZo z.1 z.2 ?_
  exact OracleAdv.run_support_inv O₂ Z (fun s d x hs hx => hZ₂ s d hs x hx) A s hs z hz

/-- From a state whose image is in a sticky stop, the expectation of an outcome that is the
constant `o` off the flag is within the probability of the flag of `o`. -/
theorem tsum_run_of_stop_left (hZ₁ : ∀ w d, Z (g w) → ∀ y ∈ (O₁ w d).support, Z (g y.2))
    (f₁ : α × W → ℝ≥0∞) (f₂ : α × S → ℝ≥0∞) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hf₁ : ∀ y, f₁ y ≤ 1) (hZo : ∀ a s, Z s → f₂ (a, s) = o)
    (hout : ∀ a w, ¬ F w → f₁ (a, w) = f₂ (a, g w)) (A : OracleAdv D R α) (w : W)
    (hw : Z (g w)) :
    ∑' y, OracleAdv.run O₁ A w y * f₁ y ≤ o + flagMass F (OracleAdv.run O₁ A w) ∧
      o ≤ ∑' y, OracleAdv.run O₁ A w y * f₁ y + flagMass F (OracleAdv.run O₁ A w) := by
  have hsupp := OracleAdv.run_support_inv O₁ (fun w => Z (g w))
    (fun s d x hs hx => hZ₁ s d hs x hx) A w hw
  have hpt : ∀ y ∈ (OracleAdv.run O₁ A w).support,
      f₁ y ≤ o + (if F y.2 then 1 else 0) ∧ o ≤ f₁ y + (if F y.2 then 1 else 0) := by
    intro y hy
    by_cases hF : F y.2
    · simp only [hF, ↓reduceIte]
      exact ⟨(hf₁ y).trans le_add_self, ho.trans le_add_self⟩
    · have e : f₁ y = o := (hout y.1 y.2 hF).trans (hZo _ _ (hsupp y hy))
      simp [hF, e]
  constructor
  · refine (tsum_mul_le_add _ _ (fun _ => o) _ fun y hy => (hpt y hy).1).trans_eq ?_
    rw [tsum_mul_eq_of_support _ _ o fun _ _ => rfl]
    rfl
  · have := tsum_mul_le_add (OracleAdv.run O₁ A w) (fun _ => o) f₁ _ fun y hy => (hpt y hy).2
    rwa [tsum_mul_eq_of_support _ (fun _ => o) o fun _ _ => rfl] at this

/-- **The one-sided step up to a flag.** Let `g` map the states of `O₁` to those of `O₂`, let `F`
be a sticky flag on the states of `O₁`, and `Z` a stop on the states of `O₂`, sticky in `O₂` and,
read through `g`, in `O₁`. Let the calls of `O₁` from states of an invariant `Inv` off the flag
and off the stop agree, mapped by `g`, with the calls of `O₂` on every transition into a state off
the stop, and keep `Inv` on the transitions off the flag and off the stop. Let `f₁` and `f₂` be
outcome functions bounded by one that agree along `g` off the flag, with `f₂` the constant `o` at
the stop. From a state of `Inv`, of the flag or of the stop, each expectation is at most the other
plus the probability of the flag at the end of the run of `O₁`. -/
theorem run_upToFlag (Inv : W → Prop)
    (hF : ∀ w d, F w → ∀ y ∈ (O₁ w d).support, F y.2)
    (hZ₁ : ∀ w d, Z (g w) → ∀ y ∈ (O₁ w d).support, Z (g y.2))
    (hZ₂ : ∀ s d, Z s → ∀ y ∈ (O₂ s d).support, Z y.2)
    (hinv : ∀ w d, Inv w → ¬ F w → ¬ Z (g w) → ∀ y ∈ (O₁ w d).support, ¬ F y.2 →
      ¬ Z (g y.2) → Inv y.2)
    (hstep : ∀ w d, Inv w → ¬ F w → ¬ Z (g w) → ∀ z, ¬ Z z.2 →
      (O₁ w d).map (Prod.map id g) z = O₂ (g w) d z)
    (f₁ : α × W → ℝ≥0∞) (f₂ : α × S → ℝ≥0∞) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hf₁ : ∀ y, f₁ y ≤ 1) (hf₂ : ∀ y, f₂ y ≤ 1) (hZo : ∀ a s, Z s → f₂ (a, s) = o)
    (hout : ∀ a w, ¬ F w → f₁ (a, w) = f₂ (a, g w)) (A : OracleAdv D R α) (w : W)
    (hw : Inv w ∨ F w ∨ Z (g w)) :
    ∑' y, OracleAdv.run O₁ A w y * f₁ y ≤
        ∑' z, OracleAdv.run O₂ A (g w) z * f₂ z + flagMass F (OracleAdv.run O₁ A w) ∧
      ∑' z, OracleAdv.run O₂ A (g w) z * f₂ z ≤
        ∑' y, OracleAdv.run O₁ A w y * f₁ y + flagMass F (OracleAdv.run O₁ A w) := by
  -- the case of a flagged state
  have hflag : ∀ (B : OracleAdv D R α) (v : W), F v →
      ∑' y, OracleAdv.run O₁ B v y * f₁ y ≤
          ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z + flagMass F (OracleAdv.run O₁ B v) ∧
        ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z ≤
          ∑' y, OracleAdv.run O₁ B v y * f₁ y + flagMass F (OracleAdv.run O₁ B v) := by
    intro B v hv
    rw [flagMass_run_of_flag O₁ F hF B v hv]
    exact ⟨(tsum_mul_le_one _ _ hf₁).trans le_add_self,
      (tsum_mul_le_one _ _ hf₂).trans le_add_self⟩
  -- the case of a stopped state off the flag
  have hstop : ∀ (B : OracleAdv D R α) (v : W), Z (g v) →
      ∑' y, OracleAdv.run O₁ B v y * f₁ y ≤
          ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z + flagMass F (OracleAdv.run O₁ B v) ∧
        ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z ≤
          ∑' y, OracleAdv.run O₁ B v y * f₁ y + flagMass F (OracleAdv.run O₁ B v) := by
    intro B v hv
    rw [tsum_run_of_stop O₂ Z hZ₂ f₂ o hZo B (g v) hv]
    exact tsum_run_of_stop_left O₁ g F Z hZ₁ f₁ f₂ o ho hf₁ hZo hout B v hv
  induction A generalizing w with
  | ret a =>
    simp only [OracleAdv.run_ret, flagMass, tsum_pure_mul]
    by_cases hFw : F w
    · simp only [hFw, ↓reduceIte]
      exact ⟨(hf₁ _).trans le_add_self, (hf₂ _).trans le_add_self⟩
    · simp [hFw, hout a w hFw]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, flagMass, tsum_bind_mul]
    exact ⟨tsum_mul_le_add _ _ _ _ fun b _ => (ih b w hw).1,
      tsum_mul_le_add _ _ _ _ fun b _ => (ih b w hw).2⟩
  | query d k ih =>
    by_cases hFw : F w
    · exact hflag _ w hFw
    by_cases hZw : Z (g w)
    · exact hstop _ w hZw
    have hIw : Inv w := by tauto
    classical
    simp only [OracleAdv.run_query, flagMass, tsum_bind_mul]
    let H : R × S → ℝ≥0∞ := fun z =>
      if Z z.2 then o else ∑' x, OracleAdv.run O₂ (k z.1) z.2 x * f₂ x
    have hR : ∑' z, O₂ (g w) d z * ∑' x, OracleAdv.run O₂ (k z.1) z.2 x * f₂ x =
        ∑' y, O₁ w d y * H (Prod.map id g y) := by
      calc _ = ∑' z, O₂ (g w) d z * H z := tsum_congr fun z => by
            by_cases hz : Z z.2
            · simp only [H, ite_eq_left hz, tsum_run_of_stop O₂ Z hZ₂ f₂ o hZo _ z.2 hz]
            · simp only [H, ite_eq_right hz]
        _ = ∑' z, (O₁ w d).map (Prod.map id g) z * H z :=
            tsum_mul_eq_of_eq_off _ _ (fun z => Z z.2) o H (fun z hz => ite_eq_left hz)
              fun z hz => (hstep w d hIw hFw hZw z hz).symm
        _ = _ := OracleAdv.tsum_map_mul _ _ _
    rw [hR]
    have hpt : ∀ y ∈ (O₁ w d).support,
        ∑' x, OracleAdv.run O₁ (k y.1) y.2 x * f₁ x ≤
            H (Prod.map id g y) + flagMass F (OracleAdv.run O₁ (k y.1) y.2) ∧
          H (Prod.map id g y) ≤
            ∑' x, OracleAdv.run O₁ (k y.1) y.2 x * f₁ x +
              flagMass F (OracleAdv.run O₁ (k y.1) y.2) := by
      intro y hy
      by_cases hFy : F y.2
      · rw [flagMass_run_of_flag O₁ F hF _ y.2 hFy]
        refine ⟨(tsum_mul_le_one _ _ hf₁).trans le_add_self, le_add_self.trans' ?_⟩
        by_cases hZy : Z (g y.2)
        · exact (ite_eq_left hZy).trans_le ho
        · exact (ite_eq_right hZy).trans_le (tsum_mul_le_one _ _ hf₂)
      by_cases hZy : Z (g y.2)
      · have e : H (Prod.map id g y) = o := ite_eq_left hZy
        rw [e]
        exact tsum_run_of_stop_left O₁ g F Z hZ₁ f₁ f₂ o ho hf₁ hZo hout _ y.2 hZy
      · have e : H (Prod.map id g y) =
            ∑' x, OracleAdv.run O₂ (k y.1) (g y.2) x * f₂ x := ite_eq_right hZy
        rw [e]
        exact ih y.1 y.2 (Or.inl (hinv w d hIw hFw hZw y hy hFy hZy))
    exact ⟨tsum_mul_le_add _ _ _ _ fun y hy => (hpt y hy).1,
      tsum_mul_le_add _ _ _ _ fun y hy => (hpt y hy).2⟩

end UpToFlag

/-! ## The one-sided step up to a flag for keyed games -/

section UpToFlagGame

variable {Q A' α : Type} (K₁ K₂ : KeyedGame Q A') (g : K₁.State → K₂.State)
  (F : K₁.State → Prop) [DecidablePred F] (Z : K₂.State → Prop)

/-- The probability of the flag `F` at the end of the run of `B` in the keyed game `K₁`. -/
noncomputable def flagProb (B : OracleAdv Q A' α) : ℝ≥0∞ :=
  flagMass F (K₁.keyDist.bind fun k => OracleAdv.run (K₁.oracle k) B K₁.init)

/-- **The one-sided step up to a flag for keyed games.** Let the keyed game `K₂` have a single
key `k₂`, and let every key `k` of `K₁` satisfy the hypotheses of `run_upToFlag` for the oracles
`K₁.oracle k` and `K₂.oracle k₂`, the state map `g` and the initial states. For judges `j₁` and
`j₂` that agree along `g` off the flag, with `j₂` answering `true` with the probability `o` at the
stop, the acceptances differ by at most the probability of the flag in `K₁`. -/
theorem acceptJudge_upToFlag (Inv : K₁.State → Prop) (k₂ : K₂.Key)
    (hk₂ : K₂.keyDist = PMF.pure k₂) (hinit : g K₁.init = K₂.init)
    (h₀ : Inv K₁.init ∨ F K₁.init ∨ Z (g K₁.init))
    (hF : ∀ k w q, F w → ∀ y ∈ (K₁.oracle k w q).support, F y.2)
    (hZ₁ : ∀ k w q, Z (g w) → ∀ y ∈ (K₁.oracle k w q).support, Z (g y.2))
    (hZ₂ : ∀ s q, Z s → ∀ y ∈ (K₂.oracle k₂ s q).support, Z y.2)
    (hinv : ∀ k w q, Inv w → ¬ F w → ¬ Z (g w) → ∀ y ∈ (K₁.oracle k w q).support, ¬ F y.2 →
      ¬ Z (g y.2) → Inv y.2)
    (hstep : ∀ k w q, Inv w → ¬ F w → ¬ Z (g w) → ∀ z, ¬ Z z.2 →
      (K₁.oracle k w q).map (Prod.map id g) z = K₂.oracle k₂ (g w) q z)
    (j₁ : α × K₁.State → PMF Bool) (j₂ : α × K₂.State → PMF Bool) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hZo : ∀ a s, Z s → j₂ (a, s) true = o) (hout : ∀ a w, ¬ F w → j₁ (a, w) = j₂ (a, g w))
    (B : OracleAdv Q A' α) :
    absDiff (K₁.acceptJudge j₁ B) (K₂.acceptJudge j₂ B) ≤ flagProb K₁ F B := by
  have hrun := fun k => run_upToFlag (K₁.oracle k) (K₂.oracle k₂) g F Z Inv (hF k) (hZ₁ k) hZ₂
    (hinv k) (hstep k) (fun y => j₁ y true) (fun y => j₂ y true) o ho
    (fun y => PMF.coe_le_one _ _) (fun y => PMF.coe_le_one _ _) hZo
    (fun a w hw => by rw [hout a w hw]) B K₁.init h₀
  unfold KeyedGame.acceptJudge flagProb
  rw [hk₂, PMF.pure_bind, PMF.bind_apply, PMF.bind_apply]
  simp only [PMF.bind_apply]
  rw [flagMass, tsum_bind_mul]
  rw [hinit] at hrun
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
  · rw [add_comm]
    refine (tsum_mul_le_add _ _ (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B K₂.init z *
      j₂ z true) _ fun k _ => (hrun k).1).trans_eq ?_
    rw [tsum_mul_eq_of_support _ _ _ fun _ _ => rfl, add_comm]
    rfl
  · have := tsum_mul_le_add K₁.keyDist (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B
      K₂.init z * j₂ z true) _ _ fun k _ => (hrun k).2
    rw [tsum_mul_eq_of_support _ (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B
      K₂.init z * j₂ z true) _ fun _ _ => rfl] at this
    exact this

end UpToFlagGame

/-! ## A sticky flag bounded by the cost of the adversary -/

section FlagCount

variable {D R α W : Type} (O : W → D → PMF (R × W)) (F : W → Prop) [DecidablePred F]

/-- **A flag bounded by the cost of the adversary.** Let every call `d` of `O` from a state of
the invariant `Inv` off the flag set the flag with probability at most `cost d * ε` and keep
`Inv` on its transitions off the flag. From a state of `Inv` off the flag, an adversary of cost at
most `n` ends in the flag with probability at most `n * ε`. -/
theorem run_flag_le_mul (Inv : W → Prop) (cost : D → ℕ) (ε : ℝ≥0∞)
    (hinv : ∀ w d, Inv w → ¬ F w → ∀ y ∈ (O w d).support, ¬ F y.2 → Inv y.2)
    (hbad : ∀ w d, Inv w → ¬ F w → flagMass F (O w d) ≤ cost d * ε)
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBoundBy cost n) (w : W) (hw : Inv w)
    (hFw : ¬ F w) :
    flagMass F (OracleAdv.run O A w) ≤ n * ε := by
  induction A generalizing n w with
  | ret a =>
    simp only [OracleAdv.run_ret, flagMass, tsum_pure_mul, hFw, ↓reduceIte]
    exact zero_le
  | rand p k ih =>
    simp only [OracleAdv.run_rand, flagMass, tsum_bind_mul]
    calc _ ≤ ∑' b, p b * ((n : ℝ≥0∞) * ε) :=
          tsum_le_tsum fun b => by gcongr; exact ih b n (hA b) w hw hFw
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    obtain ⟨hc, hk⟩ := hA
    simp only [OracleAdv.run_query, flagMass, tsum_bind_mul]
    have hpt : ∀ y ∈ (O w d).support,
        flagMass F (OracleAdv.run O (k y.1) y.2) ≤
          (if F y.2 then 1 else 0) + ((n - cost d : ℕ) : ℝ≥0∞) * ε := by
      intro y hy
      by_cases hFy : F y.2
      · simp only [hFy, ↓reduceIte]
        exact (tsum_mul_le_one _ _ fun x => by split_ifs <;> simp).trans le_self_add
      · simp only [hFy, ↓reduceIte, zero_add]
        exact ih y.1 (n - cost d) (hk y.1) y.2 (hinv w d hw hFw y hy hFy) hFy
    calc _ ≤ ∑' y, O w d y * (if F y.2 then 1 else 0) +
          ∑' y, O w d y * (((n - cost d : ℕ) : ℝ≥0∞) * ε) :=
          tsum_mul_le_add _ _ _ _ hpt
      _ ≤ (cost d : ℝ≥0∞) * ε + ((n - cost d : ℕ) : ℝ≥0∞) * ε := by
          rw [ENNReal.tsum_mul_right (f := fun y => O w d y), PMF.tsum_coe, one_mul]
          gcongr
          exact hbad w d hw hFw
      _ = n * ε := by
          rw [← add_mul]
          congr 1
          exact_mod_cast (by omega : cost d + (n - cost d) = n)

end FlagCount

/-! ## Programs whose results satisfy a predicate -/

section RetAll

variable {D R β γ : Type}

/-- Every result of the program `p` satisfies `P`. -/
def RetAll (P : β → Prop) : OracleAdv D R β → Prop
  | .ret b => P b
  | .rand _ k => ∀ x, RetAll P (k x)
  | .query _ k => ∀ r, RetAll P (k r)

/-- Every outcome of a run of a program whose results satisfy `P` satisfies `P`. -/
theorem run_support_retAll {S : Type} (O : S → D → PMF (R × S)) (P : β → Prop)
    (p : OracleAdv D R β) (hp : RetAll P p) (s : S) :
    ∀ y ∈ (OracleAdv.run O p s).support, P y.1 := by
  induction p generalizing s with
  | ret b =>
    intro y hy
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    exact hp
  | rand q k ih =>
    intro y hy
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, -, hx⟩ := hy
    exact ih x (hp x) s y hx
  | query d k ih =>
    intro y hy
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, -, hx⟩ := hy
    exact ih x.1 (hp x.1) x.2 y hx

/-- The results of a bind satisfy `P` when the results of the program satisfy `Q` and the
continuation at every result satisfying `Q` has results satisfying `P`. -/
theorem retAll_bind (P : γ → Prop) (Q : β → Prop) (p : OracleAdv D R β)
    (k : β → OracleAdv D R γ) (hp : RetAll Q p) (hk : ∀ b, Q b → RetAll P (k b)) :
    RetAll P (p.bind k) := by
  induction p with
  | ret b => exact hk b hp
  | rand q k' ih => exact fun x => ih x (hp x)
  | query d k' ih => exact fun r => ih r (hp r)

/-- Every program satisfies the true predicate at its results. -/
theorem retAll_true (p : OracleAdv D R β) : RetAll (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | rand q k ih => exact ih
  | query d k ih => exact ih

/-- A sum over a run of a query is at most the probability of the bad answers when the outcome
is at most one and vanishes on every result of the continuation at another answer. -/
theorem tsum_run_query_le {S : Type} (O : S → D → PMF (R × S)) (d : D)
    (k : R → OracleAdv D R β) (s : S) (f : β → ℝ≥0∞) (bad : Set R) (hf : ∀ b, f b ≤ 1)
    (hk : ∀ r, r ∉ bad → RetAll (fun b => f b = 0) (k r)) :
    ∑' x, OracleAdv.run O (.query d k) s x * f x.1 ≤ (O s d).toOuterMeasure {y | y.1 ∈ bad} := by
  classical
  rw [OracleAdv.run_query, tsum_bind_mul, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y.1 ∈ bad
  · rw [Set.indicator_of_mem (show y ∈ {y : R × S | y.1 ∈ bad} from hy)]
    calc _ ≤ O s d y * 1 := by gcongr; exact tsum_mul_le_one _ _ fun x => hf x.1
      _ = _ := mul_one _
  · rw [tsum_mul_eq_of_support _ _ 0 fun x hx =>
      run_support_retAll O _ _ (hk y.1 hy) y.2 x hx, mul_zero]
    exact zero_le

/-- A sum over a run of a query is at most `ε` when it is at most `ε` after every answer. -/
theorem tsum_run_query_le_of {S : Type} (O : S → D → PMF (R × S)) (d : D)
    (k : R → OracleAdv D R β) (s : S) (f : β → ℝ≥0∞) (ε : ℝ≥0∞)
    (hk : ∀ r s', ∑' x, OracleAdv.run O (k r) s' x * f x.1 ≤ ε) :
    ∑' x, OracleAdv.run O (.query d k) s x * f x.1 ≤ ε := by
  rw [OracleAdv.run_query, tsum_bind_mul]
  calc _ ≤ ∑' y, O s d y * ε := tsum_le_tsum fun y => by gcongr; exact hk y.1 y.2
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The results of a program satisfy a consequence of a predicate they satisfy. -/
theorem RetAll.mono {P Q : β → Prop} {p : OracleAdv D R β} (hp : RetAll P p)
    (h : ∀ b, P b → Q b) : RetAll Q p := by
  induction p with
  | ret b => exact h b hp
  | rand q k ih => exact fun x => ih x (hp x)
  | query d k ih => exact fun r => ih r (hp r)

end RetAll

/-! ## The one-sided step up to a flag with a second map on the flag -/

section UpToFlagAlt

variable {D R α W S : Type} (O₁ : W → D → PMF (R × W)) (O₂ : S → D → PMF (R × S)) (g : W → S)
  (F : W → Prop) [DecidablePred F] (Z : S → Prop)

/-- **The one-sided step up to a flag with a second map on the flag.** As `run_upToFlag`, with the
step hypothesis weakened: from a state of `Inv` off the flag and off the stop, the call of `O₁`,
with its outcomes off the flag mapped by `g` and those on the flag by a map `ψ` chosen for the
state and the call, agrees with the call of `O₂` on every transition into a state off the stop. -/
theorem run_upToFlagAlt (Inv : W → Prop)
    (hF : ∀ w d, F w → ∀ y ∈ (O₁ w d).support, F y.2)
    (hZ₁ : ∀ w d, Z (g w) → ∀ y ∈ (O₁ w d).support, Z (g y.2))
    (hZ₂ : ∀ s d, Z s → ∀ y ∈ (O₂ s d).support, Z y.2)
    (hinv : ∀ w d, Inv w → ¬ F w → ¬ Z (g w) → ∀ y ∈ (O₁ w d).support, ¬ F y.2 →
      ¬ Z (g y.2) → Inv y.2)
    (hstep : ∀ w d, Inv w → ¬ F w → ¬ Z (g w) → ∃ ψ : R × W → R × S, ∀ z, ¬ Z z.2 →
      (O₁ w d).map (fun y => if F y.2 then ψ y else Prod.map id g y) z = O₂ (g w) d z)
    (f₁ : α × W → ℝ≥0∞) (f₂ : α × S → ℝ≥0∞) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hf₁ : ∀ y, f₁ y ≤ 1) (hf₂ : ∀ y, f₂ y ≤ 1) (hZo : ∀ a s, Z s → f₂ (a, s) = o)
    (hout : ∀ a w, ¬ F w → f₁ (a, w) = f₂ (a, g w)) (A : OracleAdv D R α) (w : W)
    (hw : Inv w ∨ F w ∨ Z (g w)) :
    ∑' y, OracleAdv.run O₁ A w y * f₁ y ≤
        ∑' z, OracleAdv.run O₂ A (g w) z * f₂ z + flagMass F (OracleAdv.run O₁ A w) ∧
      ∑' z, OracleAdv.run O₂ A (g w) z * f₂ z ≤
        ∑' y, OracleAdv.run O₁ A w y * f₁ y + flagMass F (OracleAdv.run O₁ A w) := by
  have hflag : ∀ (B : OracleAdv D R α) (v : W), F v →
      ∑' y, OracleAdv.run O₁ B v y * f₁ y ≤
          ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z + flagMass F (OracleAdv.run O₁ B v) ∧
        ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z ≤
          ∑' y, OracleAdv.run O₁ B v y * f₁ y + flagMass F (OracleAdv.run O₁ B v) := by
    intro B v hv
    rw [flagMass_run_of_flag O₁ F hF B v hv]
    exact ⟨(tsum_mul_le_one _ _ hf₁).trans le_add_self,
      (tsum_mul_le_one _ _ hf₂).trans le_add_self⟩
  have hstop : ∀ (B : OracleAdv D R α) (v : W), Z (g v) →
      ∑' y, OracleAdv.run O₁ B v y * f₁ y ≤
          ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z + flagMass F (OracleAdv.run O₁ B v) ∧
        ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z ≤
          ∑' y, OracleAdv.run O₁ B v y * f₁ y + flagMass F (OracleAdv.run O₁ B v) := by
    intro B v hv
    rw [tsum_run_of_stop O₂ Z hZ₂ f₂ o hZo B (g v) hv]
    exact tsum_run_of_stop_left O₁ g F Z hZ₁ f₁ f₂ o ho hf₁ hZo hout B v hv
  induction A generalizing w with
  | ret a =>
    simp only [OracleAdv.run_ret, flagMass, tsum_pure_mul]
    by_cases hFw : F w
    · simp only [hFw, ↓reduceIte]
      exact ⟨(hf₁ _).trans le_add_self, (hf₂ _).trans le_add_self⟩
    · simp [hFw, hout a w hFw]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, flagMass, tsum_bind_mul]
    exact ⟨tsum_mul_le_add _ _ _ _ fun b _ => (ih b w hw).1,
      tsum_mul_le_add _ _ _ _ fun b _ => (ih b w hw).2⟩
  | query d k ih =>
    by_cases hFw : F w
    · exact hflag _ w hFw
    by_cases hZw : Z (g w)
    · exact hstop _ w hZw
    have hIw : Inv w := by tauto
    obtain ⟨ψ, hψ⟩ := hstep w d hIw hFw hZw
    classical
    simp only [OracleAdv.run_query, flagMass, tsum_bind_mul]
    let H : R × S → ℝ≥0∞ := fun z =>
      if Z z.2 then o else ∑' x, OracleAdv.run O₂ (k z.1) z.2 x * f₂ x
    let φ : R × W → R × S := fun y => if F y.2 then ψ y else Prod.map id g y
    have hH : ∀ z, H z ≤ 1 := by
      intro z
      by_cases hz : Z z.2
      · exact (ite_eq_left hz).trans_le ho
      · exact (ite_eq_right hz).trans_le (tsum_mul_le_one _ _ hf₂)
    have hR : ∑' z, O₂ (g w) d z * ∑' x, OracleAdv.run O₂ (k z.1) z.2 x * f₂ x =
        ∑' y, O₁ w d y * H (φ y) := by
      calc _ = ∑' z, O₂ (g w) d z * H z := tsum_congr fun z => by
            by_cases hz : Z z.2
            · simp only [H, ite_eq_left hz, tsum_run_of_stop O₂ Z hZ₂ f₂ o hZo _ z.2 hz]
            · simp only [H, ite_eq_right hz]
        _ = ∑' z, (O₁ w d).map φ z * H z :=
            tsum_mul_eq_of_eq_off _ _ (fun z => Z z.2) o H (fun z hz => ite_eq_left hz)
              fun z hz => (hψ z hz).symm
        _ = _ := OracleAdv.tsum_map_mul _ _ _
    rw [hR]
    have hpt : ∀ y ∈ (O₁ w d).support,
        ∑' x, OracleAdv.run O₁ (k y.1) y.2 x * f₁ x ≤
            H (φ y) + flagMass F (OracleAdv.run O₁ (k y.1) y.2) ∧
          H (φ y) ≤
            ∑' x, OracleAdv.run O₁ (k y.1) y.2 x * f₁ x +
              flagMass F (OracleAdv.run O₁ (k y.1) y.2) := by
      intro y hy
      by_cases hFy : F y.2
      · rw [flagMass_run_of_flag O₁ F hF _ y.2 hFy]
        exact ⟨(tsum_mul_le_one _ _ hf₁).trans le_add_self, le_add_self.trans' (hH _)⟩
      have eφ : φ y = Prod.map id g y := ite_eq_right hFy
      rw [eφ]
      by_cases hZy : Z (g y.2)
      · have e : H (Prod.map id g y) = o := ite_eq_left hZy
        rw [e]
        exact tsum_run_of_stop_left O₁ g F Z hZ₁ f₁ f₂ o ho hf₁ hZo hout _ y.2 hZy
      · have e : H (Prod.map id g y) =
            ∑' x, OracleAdv.run O₂ (k y.1) (g y.2) x * f₂ x := ite_eq_right hZy
        rw [e]
        exact ih y.1 y.2 (Or.inl (hinv w d hIw hFw hZw y hy hFy hZy))
    exact ⟨tsum_mul_le_add _ _ _ _ fun y hy => (hpt y hy).1,
      tsum_mul_le_add _ _ _ _ fun y hy => (hpt y hy).2⟩

/-- **An exact step equation is a step equation with a second map on the flag**: take the state
map itself on the flag. -/
theorem hstepAlt_of_eq (w : W) (d : D)
    (h : ∀ z, ¬ Z z.2 → (O₁ w d).map (Prod.map id g) z = O₂ (g w) d z) :
    ∃ ψ : R × W → R × S, ∀ z, ¬ Z z.2 →
      (O₁ w d).map (fun y => if F y.2 then ψ y else Prod.map id g y) z = O₂ (g w) d z :=
  ⟨Prod.map id g, fun z hz => by simpa only [ite_self] using h z hz⟩

end UpToFlagAlt

section UpToFlagAltGame

variable {Q A' α : Type} (K₁ K₂ : KeyedGame Q A') (g : K₁.State → K₂.State)
  (F : K₁.State → Prop) [DecidablePred F] (Z : K₂.State → Prop)

/-- **The one-sided step up to a flag for keyed games, with a second map on the flag**: as
`acceptJudge_upToFlag`, with the step hypothesis of `run_upToFlagAlt`. -/
theorem acceptJudge_upToFlagAlt (Inv : K₁.State → Prop) (k₂ : K₂.Key)
    (hk₂ : K₂.keyDist = PMF.pure k₂) (hinit : g K₁.init = K₂.init)
    (h₀ : Inv K₁.init ∨ F K₁.init ∨ Z (g K₁.init))
    (hF : ∀ k w q, F w → ∀ y ∈ (K₁.oracle k w q).support, F y.2)
    (hZ₁ : ∀ k w q, Z (g w) → ∀ y ∈ (K₁.oracle k w q).support, Z (g y.2))
    (hZ₂ : ∀ s q, Z s → ∀ y ∈ (K₂.oracle k₂ s q).support, Z y.2)
    (hinv : ∀ k w q, Inv w → ¬ F w → ¬ Z (g w) → ∀ y ∈ (K₁.oracle k w q).support, ¬ F y.2 →
      ¬ Z (g y.2) → Inv y.2)
    (hstep : ∀ k w q, Inv w → ¬ F w → ¬ Z (g w) → ∃ ψ : A' × K₁.State → A' × K₂.State,
      ∀ z, ¬ Z z.2 →
        (K₁.oracle k w q).map (fun y => if F y.2 then ψ y else Prod.map id g y) z =
          K₂.oracle k₂ (g w) q z)
    (j₁ : α × K₁.State → PMF Bool) (j₂ : α × K₂.State → PMF Bool) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hZo : ∀ a s, Z s → j₂ (a, s) true = o) (hout : ∀ a w, ¬ F w → j₁ (a, w) = j₂ (a, g w))
    (B : OracleAdv Q A' α) :
    absDiff (K₁.acceptJudge j₁ B) (K₂.acceptJudge j₂ B) ≤ flagProb K₁ F B := by
  have hrun := fun k => run_upToFlagAlt (K₁.oracle k) (K₂.oracle k₂) g F Z Inv (hF k) (hZ₁ k) hZ₂
    (hinv k) (hstep k) (fun y => j₁ y true) (fun y => j₂ y true) o ho
    (fun y => PMF.coe_le_one _ _) (fun y => PMF.coe_le_one _ _) hZo
    (fun a w hw => by rw [hout a w hw]) B K₁.init h₀
  unfold KeyedGame.acceptJudge flagProb
  rw [hk₂, PMF.pure_bind, PMF.bind_apply, PMF.bind_apply]
  simp only [PMF.bind_apply]
  rw [flagMass, tsum_bind_mul]
  rw [hinit] at hrun
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
  · rw [add_comm]
    refine (tsum_mul_le_add _ _ (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B K₂.init z *
      j₂ z true) _ fun k _ => (hrun k).1).trans_eq ?_
    rw [tsum_mul_eq_of_support _ _ _ fun _ _ => rfl, add_comm]
    rfl
  · have := tsum_mul_le_add K₁.keyDist (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B
      K₂.init z * j₂ z true) _ _ fun k _ => (hrun k).2
    rw [tsum_mul_eq_of_support _ (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B
      K₂.init z * j₂ z true) _ fun _ _ => rfl] at this
    exact this

end UpToFlagAltGame

/-! ## Query bounds -/

/-- **A bound of cost one per query is a query bound.** -/
theorem isQueryBound_of_by_one {D R α : Type} (A : OracleAdv D R α) (n : ℕ)
    (hA : A.IsQueryBoundBy (fun _ => 1) n) : A.IsQueryBound n := by
  induction A generalizing n with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b n (hA b)
  | query d k ih =>
    obtain ⟨h1, hk⟩ := hA
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by grind⟩
    exact fun r => ih r m (by simpa using hk r)

/-! ## The one-sided step up to a flag for an indexed invariant -/

section UpToFlagAltIdx

variable {D R α W S : Type} (O₁ : W → D → PMF (R × W)) (O₂ : S → D → PMF (R × S)) (g : W → S)
  (F : W → Prop) [DecidablePred F] (Z : S → Prop)

/-- **The one-sided step up to a flag with a second map on the flag, for an invariant indexed by
the remaining queries.** As `run_upToFlagAlt`, with `Inv k` the invariant of a state from which
at most `k` queries remain: from a state of `Inv (k + 1)` off the flag and off the stop, the call
of `O₁`, with its outcomes off the flag mapped by `g` and those on the flag by a map `ψ`, agrees
with the call of `O₂` on every transition into a state off the stop, and its transitions off the
flag and off the stop reach states of `Inv k`. For an adversary asking at most `n` queries, from
a state of `Inv n`, of the flag or of the stop, each expectation is at most the other plus the
probability of the flag at the end of the run of `O₁`. -/
theorem run_upToFlagAltIdx (Inv : ℕ → W → Prop)
    (hF : ∀ w d, F w → ∀ y ∈ (O₁ w d).support, F y.2)
    (hZ₁ : ∀ w d, Z (g w) → ∀ y ∈ (O₁ w d).support, Z (g y.2))
    (hZ₂ : ∀ s d, Z s → ∀ y ∈ (O₂ s d).support, Z y.2)
    (hinv : ∀ k w d, Inv (k + 1) w → ¬ F w → ¬ Z (g w) → ∀ y ∈ (O₁ w d).support, ¬ F y.2 →
      ¬ Z (g y.2) → Inv k y.2)
    (hstep : ∀ k w d, Inv (k + 1) w → ¬ F w → ¬ Z (g w) → ∃ ψ : R × W → R × S, ∀ z, ¬ Z z.2 →
      (O₁ w d).map (fun y => if F y.2 then ψ y else Prod.map id g y) z = O₂ (g w) d z)
    (f₁ : α × W → ℝ≥0∞) (f₂ : α × S → ℝ≥0∞) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hf₁ : ∀ y, f₁ y ≤ 1) (hf₂ : ∀ y, f₂ y ≤ 1) (hZo : ∀ a s, Z s → f₂ (a, s) = o)
    (hout : ∀ a w, ¬ F w → f₁ (a, w) = f₂ (a, g w)) (A : OracleAdv D R α) (n : ℕ)
    (hA : A.IsQueryBound n) (w : W) (hw : Inv n w ∨ F w ∨ Z (g w)) :
    ∑' y, OracleAdv.run O₁ A w y * f₁ y ≤
        ∑' z, OracleAdv.run O₂ A (g w) z * f₂ z + flagMass F (OracleAdv.run O₁ A w) ∧
      ∑' z, OracleAdv.run O₂ A (g w) z * f₂ z ≤
        ∑' y, OracleAdv.run O₁ A w y * f₁ y + flagMass F (OracleAdv.run O₁ A w) := by
  have hflag : ∀ (B : OracleAdv D R α) (v : W), F v →
      ∑' y, OracleAdv.run O₁ B v y * f₁ y ≤
          ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z + flagMass F (OracleAdv.run O₁ B v) ∧
        ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z ≤
          ∑' y, OracleAdv.run O₁ B v y * f₁ y + flagMass F (OracleAdv.run O₁ B v) := by
    intro B v hv
    rw [flagMass_run_of_flag O₁ F hF B v hv]
    exact ⟨(tsum_mul_le_one _ _ hf₁).trans le_add_self,
      (tsum_mul_le_one _ _ hf₂).trans le_add_self⟩
  have hstop : ∀ (B : OracleAdv D R α) (v : W), Z (g v) →
      ∑' y, OracleAdv.run O₁ B v y * f₁ y ≤
          ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z + flagMass F (OracleAdv.run O₁ B v) ∧
        ∑' z, OracleAdv.run O₂ B (g v) z * f₂ z ≤
          ∑' y, OracleAdv.run O₁ B v y * f₁ y + flagMass F (OracleAdv.run O₁ B v) := by
    intro B v hv
    rw [tsum_run_of_stop O₂ Z hZ₂ f₂ o hZo B (g v) hv]
    exact tsum_run_of_stop_left O₁ g F Z hZ₁ f₁ f₂ o ho hf₁ hZo hout B v hv
  induction A generalizing n w with
  | ret a =>
    simp only [OracleAdv.run_ret, flagMass, tsum_pure_mul]
    by_cases hFw : F w
    · simp only [hFw, ↓reduceIte]
      exact ⟨(hf₁ _).trans le_add_self, (hf₂ _).trans le_add_self⟩
    · simp [hFw, hout a w hFw]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, flagMass, tsum_bind_mul]
    exact ⟨tsum_mul_le_add _ _ _ _ fun b _ => (ih b n (hA b) w hw).1,
      tsum_mul_le_add _ _ _ _ fun b _ => (ih b n (hA b) w hw).2⟩
  | query d k ih =>
    by_cases hFw : F w
    · exact hflag _ w hFw
    by_cases hZw : Z (g w)
    · exact hstop _ w hZw
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      cases n with
      | zero => exact hA.elim
      | succ m => exact ⟨m, rfl⟩
    have hk : ∀ r, (k r).IsQueryBound m := hA
    have hIw : Inv (m + 1) w := by tauto
    obtain ⟨ψ, hψ⟩ := hstep m w d hIw hFw hZw
    classical
    simp only [OracleAdv.run_query, flagMass, tsum_bind_mul]
    let H : R × S → ℝ≥0∞ := fun z =>
      if Z z.2 then o else ∑' x, OracleAdv.run O₂ (k z.1) z.2 x * f₂ x
    let φ : R × W → R × S := fun y => if F y.2 then ψ y else Prod.map id g y
    have hH : ∀ z, H z ≤ 1 := by
      intro z
      by_cases hz : Z z.2
      · exact (ite_eq_left hz).trans_le ho
      · exact (ite_eq_right hz).trans_le (tsum_mul_le_one _ _ hf₂)
    have hR : ∑' z, O₂ (g w) d z * ∑' x, OracleAdv.run O₂ (k z.1) z.2 x * f₂ x =
        ∑' y, O₁ w d y * H (φ y) := by
      calc _ = ∑' z, O₂ (g w) d z * H z := tsum_congr fun z => by
            by_cases hz : Z z.2
            · simp only [H, ite_eq_left hz, tsum_run_of_stop O₂ Z hZ₂ f₂ o hZo _ z.2 hz]
            · simp only [H, ite_eq_right hz]
        _ = ∑' z, (O₁ w d).map φ z * H z :=
            tsum_mul_eq_of_eq_off _ _ (fun z => Z z.2) o H (fun z hz => ite_eq_left hz)
              fun z hz => (hψ z hz).symm
        _ = _ := OracleAdv.tsum_map_mul _ _ _
    rw [hR]
    have hpt : ∀ y ∈ (O₁ w d).support,
        ∑' x, OracleAdv.run O₁ (k y.1) y.2 x * f₁ x ≤
            H (φ y) + flagMass F (OracleAdv.run O₁ (k y.1) y.2) ∧
          H (φ y) ≤
            ∑' x, OracleAdv.run O₁ (k y.1) y.2 x * f₁ x +
              flagMass F (OracleAdv.run O₁ (k y.1) y.2) := by
      intro y hy
      by_cases hFy : F y.2
      · rw [flagMass_run_of_flag O₁ F hF _ y.2 hFy]
        exact ⟨(tsum_mul_le_one _ _ hf₁).trans le_add_self, le_add_self.trans' (hH _)⟩
      have eφ : φ y = Prod.map id g y := ite_eq_right hFy
      rw [eφ]
      by_cases hZy : Z (g y.2)
      · have e : H (Prod.map id g y) = o := ite_eq_left hZy
        rw [e]
        exact tsum_run_of_stop_left O₁ g F Z hZ₁ f₁ f₂ o ho hf₁ hZo hout _ y.2 hZy
      · have e : H (Prod.map id g y) =
            ∑' x, OracleAdv.run O₂ (k y.1) (g y.2) x * f₂ x := ite_eq_right hZy
        rw [e]
        exact ih y.1 m (hk y.1) y.2 (Or.inl (hinv m w d hIw hFw hZw y hy hFy hZy))
    exact ⟨tsum_mul_le_add _ _ _ _ fun y hy => (hpt y hy).1,
      tsum_mul_le_add _ _ _ _ fun y hy => (hpt y hy).2⟩

end UpToFlagAltIdx

section UpToFlagAltIdxGame

variable {Q A' α : Type} (K₁ K₂ : KeyedGame Q A') (g : K₁.State → K₂.State)
  (F : K₁.State → Prop) [DecidablePred F] (Z : K₂.State → Prop)

/-- **The one-sided step up to a flag for keyed games, for an indexed invariant**: as
`acceptJudge_upToFlagAlt`, with the hypotheses of `run_upToFlagAltIdx`, for an adversary asking
at most `n` queries from an initial state of `Inv n`. -/
theorem acceptJudge_upToFlagAltIdx (Inv : ℕ → K₁.State → Prop) (k₂ : K₂.Key) (n : ℕ)
    (hk₂ : K₂.keyDist = PMF.pure k₂) (hinit : g K₁.init = K₂.init)
    (h₀ : Inv n K₁.init ∨ F K₁.init ∨ Z (g K₁.init))
    (hF : ∀ k w q, F w → ∀ y ∈ (K₁.oracle k w q).support, F y.2)
    (hZ₁ : ∀ k w q, Z (g w) → ∀ y ∈ (K₁.oracle k w q).support, Z (g y.2))
    (hZ₂ : ∀ s q, Z s → ∀ y ∈ (K₂.oracle k₂ s q).support, Z y.2)
    (hinv : ∀ i k w q, Inv (i + 1) w → ¬ F w → ¬ Z (g w) →
      ∀ y ∈ (K₁.oracle k w q).support, ¬ F y.2 → ¬ Z (g y.2) → Inv i y.2)
    (hstep : ∀ i k w q, Inv (i + 1) w → ¬ F w → ¬ Z (g w) →
      ∃ ψ : A' × K₁.State → A' × K₂.State, ∀ z, ¬ Z z.2 →
        (K₁.oracle k w q).map (fun y => if F y.2 then ψ y else Prod.map id g y) z =
          K₂.oracle k₂ (g w) q z)
    (j₁ : α × K₁.State → PMF Bool) (j₂ : α × K₂.State → PMF Bool) (o : ℝ≥0∞) (ho : o ≤ 1)
    (hZo : ∀ a s, Z s → j₂ (a, s) true = o) (hout : ∀ a w, ¬ F w → j₁ (a, w) = j₂ (a, g w))
    (B : OracleAdv Q A' α) (hB : B.IsQueryBound n) :
    absDiff (K₁.acceptJudge j₁ B) (K₂.acceptJudge j₂ B) ≤ flagProb K₁ F B := by
  have hrun := fun k => run_upToFlagAltIdx (K₁.oracle k) (K₂.oracle k₂) g F Z Inv (hF k)
    (hZ₁ k) hZ₂ (fun i => hinv i k) (fun i => hstep i k) (fun y => j₁ y true)
    (fun y => j₂ y true) o ho (fun y => PMF.coe_le_one _ _) (fun y => PMF.coe_le_one _ _) hZo
    (fun a w hw => by rw [hout a w hw]) B n hB K₁.init h₀
  unfold KeyedGame.acceptJudge flagProb
  rw [hk₂, PMF.pure_bind, PMF.bind_apply, PMF.bind_apply]
  simp only [PMF.bind_apply]
  rw [flagMass, tsum_bind_mul]
  rw [hinit] at hrun
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
  · rw [add_comm]
    refine (tsum_mul_le_add _ _ (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B K₂.init z *
      j₂ z true) _ fun k _ => (hrun k).1).trans_eq ?_
    rw [tsum_mul_eq_of_support _ _ _ fun _ _ => rfl, add_comm]
    rfl
  · have := tsum_mul_le_add K₁.keyDist (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B
      K₂.init z * j₂ z true) _ _ fun k _ => (hrun k).2
    rw [tsum_mul_eq_of_support _ (fun _ => ∑' z, OracleAdv.run (K₂.oracle k₂) B
      K₂.init z * j₂ z true) _ fun _ _ => rfl] at this
    exact this

end UpToFlagAltIdxGame

/-! ## The indexed invariant of an invariant at a call counter -/

section Counter

variable {D R W S : Type} (O₁ : W → D → PMF (R × W)) (g : W → S) (F : W → Prop) (Z : S → Prop)

/-- **The indexed invariant of an invariant at a call counter**: from a state at which at most
`k` of `n` queries remain, the invariant `L` holds at the counter `c + (n - k)`. -/
def counterInv (L : ℕ → W → Prop) (c n : ℕ) (k : ℕ) (w : W) : Prop :=
  k ≤ n ∧ L (c + (n - k)) w

/-- **An invariant kept by each call below a counter bound gives the indexed invariant.** Let a
call of `O₁` off the flag and off the stop keep `L` from the counter `c'` to `c' + 1` whenever
`c' + 1 < N`. Then for `c + n < N` the indexed invariant `counterInv L c n` meets the invariant
hypothesis of `run_upToFlagAltIdx`. -/
theorem counterInv_step (L : ℕ → W → Prop) (N c n : ℕ) (hcn : c + n < N)
    (hL : ∀ c' w d, L c' w → c' + 1 < N → ¬ F w → ¬ Z (g w) → ∀ y ∈ (O₁ w d).support,
      ¬ F y.2 → ¬ Z (g y.2) → L (c' + 1) y.2) :
    ∀ k w d, counterInv L c n (k + 1) w → ¬ F w → ¬ Z (g w) → ∀ y ∈ (O₁ w d).support,
      ¬ F y.2 → ¬ Z (g y.2) → counterInv L c n k y.2 := by
  intro k w d hw hFw hZw y hy hFy hZy
  obtain ⟨hk, hLw⟩ := hw
  refine ⟨by omega, ?_⟩
  have e : c + (n - k) = c + (n - (k + 1)) + 1 := by omega
  rw [e]
  exact hL _ w d hLw (by omega) hFw hZw y hy hFy hZy

/-- The indexed invariant holds at the start of the run: at `n` remaining queries it is `L` at
the counter `c`. -/
theorem counterInv_init (L : ℕ → W → Prop) (c n : ℕ) (w : W) (hw : L c w) :
    counterInv L c n n w :=
  ⟨le_rfl, by simpa using hw⟩

end Counter

end CatCrypt.Crypto.OracleAdv
