/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.SignerHybridHidden

/-!
# The flag of the hybrid game, class by class

The hybrid game `hybStep Ds` answers the signing query from a state with `n` signed messages
with the sampler `Ds n`. When every sampler `Ds n` has its attempts in their classes and the
class-wise hidden-key bound `Γ`, a run of the hybrid game sets the flag with probability at most
the class-wise collision bound `Σ_c q·(L_c + n_c + μc c·q)·Γ c` of the game at one sampler.

## Main definitions

* `hybContRun` — the rest of a run of the hybrid game after a signing attempt

## Main statements

* `run_hyb_flag_le_cls` — the class-wise collision bound for the hybrid game
* `hybFlagProb_le_cls` — the flag probability of the `k`-th hybrid game is at most the
  expectation over the generator of `Σ_c qS·(q c + Vc c + μc c·qS)·Γ(x, w) c`
* `hybFlagProb_le_cls_qH` — the same with `qH` hash queries in place of the class-wise bounds
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.OracleForking
open scoped ENNReal

section HybFlag

variable {G : Protocol} {α : Type} (Ds : ℕ → G.Sampler) (xw : G.Stmt × G.Wit)

/-- A transition of the hybrid game from the state `s` is the transition of the game at the
sampler `Ds` of the number of signed messages of `s`. -/
theorem hybStep_eq_attStep (s : G.Tables × Bool) (d : G.Query) :
    toOracle (hybStep Ds xw) s d = toOracle (attStep (Ds s.1.signed.length) xw) s d := by
  cases d <;> rfl

/-- Unfolding lemma of `hybStep` at a hash query: it is the hash query of the real game. -/
theorem hybStep_inl (s : G.Tables × Bool) (k : G.Key) :
    toOracle (hybStep Ds xw) s (.inl k) = toOracle (realStep xw) s (.inl k) := rfl

/-- A run of the hybrid game extends the tables. -/
theorem run_hyb_support_le (A : OracleAdv G.Query G.Answer α)
    (s : G.Tables × Bool) (y : α × (G.Tables × Bool))
    (hy : y ∈ (OracleAdv.run (toOracle (hybStep Ds xw)) A s).support) : s.1.Le y.2.1 := by
  induction A generalizing s with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Protocol.Tables.Le.refl _
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ih b s hb
  | query d k ih =>
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨o, ho, hy⟩ := hy
    rw [hybStep_eq_attStep] at ho
    exact (attStep_support (Ds s.1.signed.length) xw s d o ho).1.trans (ih o.1 o.2 hy)

/-- A run of the hybrid game from a state with the flag set ends with the flag set. -/
theorem run_hyb_support_flag (A : OracleAdv G.Query G.Answer α)
    (s : G.Tables × Bool) (y : α × (G.Tables × Bool))
    (hy : y ∈ (OracleAdv.run (toOracle (hybStep Ds xw)) A s).support) (hs : s.2 = true) :
    y.2.2 = true := by
  induction A generalizing s with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hs
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ih b s hb hs
  | query d k ih =>
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨o, ho, hy⟩ := hy
    obtain ⟨t, b⟩ := s
    dsimp only at hs
    subst hs
    exact ih o.1 o.2 hy (hybStep_flag Ds xw t d o ho)

/-- A run of the hybrid game from tables in which `k₀` is defined defines `k₀` at the end. -/
theorem run_hyb_keys_eq_one (A : OracleAdv G.Query G.Answer α)
    (s : G.Tables × Bool) (k₀ : G.Key) (hk : k₀ ∈ s.1.keys) (E : Set (α × (G.Tables × Bool)))
    (hE : ∀ y, k₀ ∈ y.2.1.keys → y ∈ E) :
    (OracleAdv.run (toOracle (hybStep Ds xw)) A s).toOuterMeasure E = 1 :=
  toOuterMeasure_eq_one_of_support _ _ fun y hy =>
    hE y ((run_hyb_support_le Ds xw A s y hy).keys_subset hk)

/-- **Hidden entries change the flag only where they are reached**, for the hybrid game. -/
theorem run_hyb_addRejs_flag_le (l : List (G.Key × G.Ch))
    (A : OracleAdv G.Query G.Answer α) (t : G.Tables) (b : Bool) :
    (OracleAdv.run (toOracle (hybStep Ds xw)) A (t.addRejs l, b)).toOuterMeasure
        {y | y.2.2 = true} ≤
      (OracleAdv.run (toOracle (hybStep Ds xw)) A (t, b)).toOuterMeasure
        {y | y.2.2 = true ∨ ∃ p ∈ l, p.1 ∈ y.2.1.keys} := by
  induction A generalizing t b with
  | ret a =>
    simp only [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | exact absurd (Or.inl h1) h2
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    exact tsum_le_tsum fun c => mul_le_mul_right (ih c t b) _
  | query d k ih =>
    by_cases hb : b = true ∨ ∃ p ∈ l, p.1 ∈ t.keys
    · refine (toOuterMeasure_le_one _ _).trans (le_of_eq ?_)
      refine (toOuterMeasure_eq_one_of_support _ _ fun y hy => ?_).symm
      rcases hb with hb | ⟨p, hp, hk⟩
      · exact Or.inl (run_hyb_support_flag Ds xw _ (t, b) y hy hb)
      · exact Or.inr ⟨p, hp, (run_hyb_support_le Ds xw _ (t, b) y hy).keys_subset hk⟩
    simp only [not_or, Bool.not_eq_true, not_exists, not_and] at hb
    obtain ⟨rfl, hk⟩ := hb
    cases d with
    | inl key =>
      by_cases hke : key ∈ l.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hke
        refine (toOuterMeasure_le_one _ _).trans (le_of_eq ?_)
        refine (toOuterMeasure_eq_one_of_support _ _ fun y hy => ?_).symm
        rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
        obtain ⟨o, ho, hy⟩ := hy
        exact Or.inr ⟨p, hp, (run_hyb_support_le Ds xw _ o.2 y hy).keys_subset
          (realStep_key_inl xw _ _ o ho)⟩
      · rw [OracleAdv.run_query, OracleAdv.run_query, hybStep_inl, hybStep_inl,
          realStep_addRejs_inl xw l t false key hke,
          PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        exact tsum_le_tsum fun o => mul_le_mul_right (ih o.1 o.2.1 o.2.2) _
    | inr m =>
      have hsg : (t.addRejs l).signed = t.signed := rfl
      rw [OracleAdv.run_query, OracleAdv.run_query, hybStep_eq_attStep, hybStep_eq_attStep]
      simp only [hsg, toOracle, attStep, Step.toPMF, attSign_bind, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun e => mul_le_mul_right
        (tsum_le_tsum fun a => mul_le_mul_right ?_ _) _
      by_cases hc : ∃ i, a.key (a.vals t.lookupAll e) i ∈ l.map Prod.fst
      · obtain ⟨i, hi⟩ := hc
        obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hi
        refine (toOuterMeasure_le_one _ _).trans (le_of_eq
          (run_hyb_keys_eq_one Ds xw _ _ p.1 ?_ _ fun y hy => Or.inr ⟨p, hp, hy⟩).symm)
        rw [hpk]
        exact attSignOut_key _ _ _ _ _ i
      · rw [attSignOut_addRejs t false m e a l fun i hi => hc ⟨i, hi⟩]
        exact ih _ _ _

/-- Along a run of the hybrid game whose samplers have their attempts in their classes, with
at most `q` signing queries and hash queries of total cost at most `n` for the class `c`,
the tables gain at most `n + μc c·q` points of class `c`. -/
theorem run_hyb_support_size_cls (κ : G.Classes) (hκ : ∀ j, G.AttClassesAt κ (Ds j) xw)
    (A : OracleAdv G.Query G.Answer α) (c : κ.ι) (h q n : ℕ) (hA : IsQueryBound₂ A h q)
    (hn : A.IsQueryBoundBy (κ.hashCost c) n) (s : G.Tables × Bool) (y : α × (G.Tables × Bool))
    (hy : y ∈ (OracleAdv.run (toOracle (hybStep Ds xw)) A s).support) :
    κ.count y.2.1.keys c ≤ κ.count s.1.keys c + n + κ.μc c * q := by
  induction A generalizing h q n s with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    change κ.count s.1.keys c ≤ _
    omega
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ih b h q n (hA b) (hn b) s hb
  | query d k ih =>
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨o, ho, hy⟩ := hy
    rw [hybStep_eq_attStep] at ho
    have hs := attStep_count_le (Ds s.1.signed.length) xw κ (hκ _) s d o ho c
    obtain ⟨hn1, hn2⟩ := hn
    cases d with
    | inl key =>
      cases h with
      | zero => exact hA.elim
      | succ h =>
        have := ih o.1 h q _ (hA o.1) (hn2 o.1) o.2 hy
        simp only [Sum.elim_inl] at hs
        omega
    | inr m =>
      cases q with
      | zero => exact hA.elim
      | succ q =>
        have := ih o.1 h q _ (hA o.1) (hn2 o.1) o.2 hy
        simp only [Sum.elim_inr] at hs
        rw [Nat.mul_succ]
        omega

/-- The rest of a run of the hybrid game after a signing attempt on `m` from `t` with the
trace `tr`, the flag cleared and the hidden entries left out. -/
noncomputable def hybContRun (k : G.Answer → OracleAdv G.Query G.Answer α) (t : G.Tables)
    (m : G.Msg) (tr : G.Trace) : PMF (α × (G.Tables × Bool)) :=
  OracleAdv.run (toOracle (hybStep Ds xw)) (k (traceOut t false m tr).1)
    ((traceOut t false m tr).2.1, false)

/-- One signing attempt in the induction of `run_hyb_flag_le_cls`. -/
theorem hyb_flag_sign_term_le_cls (κ : G.Classes) {Γ : κ.ι → ℝ≥0∞}
    (k : G.Answer → OracleAdv G.Query G.Answer α) (n : κ.ι → ℕ) (q : ℕ) (t : G.Tables)
    (ht : t.rej = []) (m : G.Msg) (e : Fin G.μ → G.Ch) {a : G.Attempt}
    (hκ : ∀ v i, κ.cls (a.key v i) = κ.ecls i)
    (ih : ∀ c (t' : G.Tables), t'.rej = [] →
      (OracleAdv.run (toOracle (hybStep Ds xw)) (k c) (t', false)).toOuterMeasure
        {y | y.2.2 = true} ≤ flagBoundCls κ Γ n q t') :
    (OracleAdv.run (toOracle (hybStep Ds xw)) (k (attSignOut t false m e a).1)
        (attSignOut t false m e a).2).toOuterMeasure {y | y.2.2 = true} ≤
      ∑ c, ((q * (κ.count t.keys c + κ.μc c + n c + κ.μc c * q) : ℕ) : ℝ≥0∞) * Γ c +
        ∑ i, (if a.pub (a.vals t.lookup e) i then 0 else
          (hybContRun Ds xw k t m (a.guessView t.lookup e i)).toOuterMeasure
            {y | a.key (a.vals t.lookup e) i ∈ y.2.1.keys}) := by
  set v := a.vals t.lookup e with hv
  by_cases hc : ∃ i, a.pub v i = false ∧ (t.lookup (a.key v i)).isSome
  · obtain ⟨i, hf, hi⟩ := hc
    refine (toOuterMeasure_le_one _ _).trans (le_trans ?_ le_add_self)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i =>
      if a.pub v i then 0 else
        (hybContRun Ds xw k t m (a.guessView t.lookup e i)).toOuterMeasure
          {y | a.key v i ∈ y.2.1.keys}) (fun _ _ => zero_le) (Finset.mem_univ i))
    have hg : a.guessView t.lookup e i = ([], [], none) := by
      simp only [Protocol.Attempt.guessView, ← hv, hi, Bool.or_true, ite_true]
    simp only [hf, Bool.false_eq_true, ite_false, hg]
    refine (run_hyb_keys_eq_one Ds xw _ _ _ ?_ _ fun y hy => hy).symm
    exact (le_traceOut t false m _).keys_subset (Protocol.lookup_isSome_mem_keys hi)
  simp only [not_exists, not_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  rw [attSignOut_of_fresh t false m e a
    (fun i hf => (Protocol.lookupAll_of_rej_nil ht _).trans (hc i hf))
    (fun i _ _ _ => by rw [ht]; exact lookupIn_nil _)]
  set T₀ : G.Tables := (traceOut t false m (a.trace v)).2.1
  have hT : ({ T₀ with rej := t.rej ++ a.hidEntries v } : G.Tables) =
      T₀.addRejs (a.hidEntries v) := by
    simp only [Protocol.Tables.addRejs, T₀, rej_traceOut, ht, List.nil_append,
      List.append_nil]
  rw [hT]
  refine (run_hyb_addRejs_flag_le Ds xw _ _ T₀ false).trans ?_
  refine (MeasureTheory.measure_mono (fun y hy => hy)).trans ?_
  rw [Set.ofPred_or]
  refine le_trans (MeasureTheory.measure_union_le _ _) (add_le_add ?_ ?_)
  · refine (ih _ T₀ (by rw [rej_traceOut, ht])).trans
      (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ zero_le)
    have h1 : κ.count T₀.keys c ≤ κ.count t.keys c +
        κ.count ((a.evEntries v).map Prod.fst) c +
        κ.count ((a.pubEntries v).map Prod.fst) c :=
      count_traceOut_le κ t false m (a.trace v) c
    have h2 := Protocol.Attempt.count_trace_entries κ hκ v c
    exact_mod_cast Nat.mul_le_mul_left _ (by omega)
  · calc _ ≤ (hybContRun Ds xw k t m (a.trace v)).toOuterMeasure
            (⋃ i ∈ Finset.univ.filter (fun i => a.pub v i = false),
              {y | a.key v i ∈ y.2.1.keys}) := by
          refine MeasureTheory.measure_mono fun y hy => ?_
          obtain ⟨p, hp, hk⟩ := hy
          obtain ⟨i, hi, rfl⟩ := Protocol.Attempt.mem_entries hp
          simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, by simpa using hi, hk⟩
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => a.pub v i = false),
            (hybContRun Ds xw k t m (a.trace v)).toOuterMeasure
              {y | a.key v i ∈ y.2.1.keys} :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ i ∈ Finset.univ.filter (fun i => a.pub v i = false),
            (if a.pub v i then 0 else
              (hybContRun Ds xw k t m (a.guessView t.lookup e i)).toOuterMeasure
                {y | a.key v i ∈ y.2.1.keys}) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : a.pub v i = false := (Finset.mem_filter.mp hi).2
          have hg : a.guessView t.lookup e i = a.trace v := by
            simp only [Protocol.Attempt.guessView, ← hv, hi', hc i hi', Option.isSome_none,
              Bool.or_false, Bool.false_eq_true, ite_false]
          rw [hi', hg]
          rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A hash query in the induction of `run_hyb_flag_le_cls`. -/
theorem hyb_flag_hash_step_le_cls (κ : G.Classes) {Γ : κ.ι → ℝ≥0∞}
    (k : G.Answer → OracleAdv G.Query G.Answer α) (n : κ.ι → ℕ) (q : ℕ) (t : G.Tables)
    (ht : t.rej = []) (key : G.Key) (hn : ∀ c, κ.hashCost c (.inl key) ≤ n c)
    (ih : ∀ c (t' : G.Tables), t'.rej = [] →
      (OracleAdv.run (toOracle (hybStep Ds xw)) (k c) (t', false)).toOuterMeasure
        {y | y.2.2 = true} ≤ flagBoundCls κ Γ (fun c => n c - κ.hashCost c (.inl key)) q t') :
    (OracleAdv.run (toOracle (hybStep Ds xw)) (.query (.inl key) k) (t, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ flagBoundCls κ Γ n q t := by
  rw [OracleAdv.run_query]
  simp only [toOracle, hybStep, hybStepOf, realHashStep]
  cases hl : t.lookup key with
  | some e =>
    simp only [Step.toPMF, PMF.pure_bind]
    refine (ih _ t ht).trans
      (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ zero_le)
    exact_mod_cast Nat.mul_le_mul_left _ (by dsimp only; omega)
  | none =>
    have hr : lookupIn t.rej key = none := by rw [ht]; exact lookupIn_nil key
    simp only [hr, Step.toPMF, PMF.bind_map, Function.comp_def, PMF.toOuterMeasure_bind_apply]
    calc ∑' e, PMF.uniformFintype G.Ch e * (OracleAdv.run (toOracle (hybStep Ds xw))
          (k (.inl e)) ({ t with hash := t.hash ++ [(key, e)] }, false)).toOuterMeasure _
        ≤ ∑' e, PMF.uniformFintype G.Ch e * flagBoundCls κ Γ n q t := by
          refine tsum_le_tsum fun e => mul_le_mul_right ?_ _
          refine (ih _ { t with hash := t.hash ++ [(key, e)] } ht).trans
            (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ zero_le)
          have h1 := hn c
          have h2 := count_hash_append κ t key e c
          exact_mod_cast Nat.mul_le_mul_left _ (by dsimp only; omega)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The guess terms of a signing attempt from a sampler `D` in the induction of
`run_hyb_flag_le_cls`: the expectation over the values and the attempts of the number of
hidden entries whose point is defined at the end of the rest of the hybrid run is at most
`Σ_c (L_c + μc c + n_c + μc c·q)·Γ c`. -/
theorem hyb_flag_guess_le_cls (κ : G.Classes) {Γ : κ.ι → ℝ≥0∞} (D : G.Sampler)
    (hκD : G.AttClassesAt κ D xw) (hΓD : G.AttKeyBoundClsAt κ D xw Γ)
    (hκ : ∀ j, G.AttClassesAt κ (Ds j) xw) (k : G.Answer → OracleAdv G.Query G.Answer α)
    (h q : ℕ) (n : κ.ι → ℕ) (hk : ∀ r, IsQueryBound₂ (k r) h q)
    (hn : ∀ c r, (k r).IsQueryBoundBy (κ.hashCost c) (n c)) (t : G.Tables) (m : G.Msg) :
    ∑' e, PMF.uniformFintype (Fin G.μ → G.Ch) e * ∑' a, D xw m e a *
      ∑ i, (if a.pub (a.vals t.lookup e) i then 0 else
        (hybContRun Ds xw k t m (a.guessView t.lookup e i)).toOuterMeasure
          {y | a.key (a.vals t.lookup e) i ∈ y.2.1.keys}) ≤
      ∑ c, ((κ.count t.keys c + κ.μc c + n c + κ.μc c * q : ℕ) : ℝ≥0∞) * Γ c := by
  simp only [← Finset.sum_fiberwise Finset.univ κ.ecls]
  rw [tsum_mul_tsum_dep_finsetSum]
  refine Finset.sum_le_sum fun c _ => ?_
  refine tsum_att_guess_le_cls D xw κ hκD hΓD c m t.lookup (hybContRun Ds xw k t m) _
    fun e a ha i y hy => ?_
  have h1 := run_hyb_support_size_cls Ds xw κ hκ _ c h q (n c) (hk _) (hn c _) _ y hy
  have h2 := Protocol.Attempt.count_guessView_le κ (hκD m e a ha) t.lookup e i c
  have h3 := count_traceOut_le κ t false m (a.guessView t.lookup e i) c
  dsimp only at h1
  omega

/-- A signing query in the induction of `run_hyb_flag_le_cls`. -/
theorem hyb_flag_sign_step_le_cls (κ : G.Classes) {Γ : κ.ι → ℝ≥0∞}
    (hκ : ∀ j, G.AttClassesAt κ (Ds j) xw) (hΓ : ∀ j, G.AttKeyBoundClsAt κ (Ds j) xw Γ)
    (k : G.Answer → OracleAdv G.Query G.Answer α) (h q : ℕ) (n : κ.ι → ℕ)
    (hk : ∀ r, IsQueryBound₂ (k r) h q)
    (hn : ∀ c r, (k r).IsQueryBoundBy (κ.hashCost c) (n c)) (t : G.Tables) (ht : t.rej = [])
    (m : G.Msg)
    (ih : ∀ c (t' : G.Tables), t'.rej = [] →
      (OracleAdv.run (toOracle (hybStep Ds xw)) (k c) (t', false)).toOuterMeasure
        {y | y.2.2 = true} ≤ flagBoundCls κ Γ n q t') :
    (OracleAdv.run (toOracle (hybStep Ds xw)) (.query (.inr m) k) (t, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ flagBoundCls κ Γ n (q + 1) t := by
  set D : G.Sampler := Ds t.signed.length with hD
  set N : κ.ι → ℕ := fun c => κ.count t.keys c + κ.μc c + n c + κ.μc c * q with hN
  set B : ℝ≥0∞ := ∑ c, ((q * N c : ℕ) : ℝ≥0∞) * Γ c with hB
  set S : (Fin G.μ → G.Ch) → G.Attempt → ℝ≥0∞ := fun e a =>
    ∑ i, (if a.pub (a.vals t.lookup e) i then 0 else
      (hybContRun Ds xw k t m (a.guessView t.lookup e i)).toOuterMeasure
        {y | a.key (a.vals t.lookup e) i ∈ y.2.1.keys}) with hS
  have hterm : ∀ e a, a ∈ (D xw m e).support →
      (OracleAdv.run (toOracle (hybStep Ds xw)) (k (attSignOut t false m e a).1)
        (attSignOut t false m e a).2).toOuterMeasure {y | y.2.2 = true} ≤ B + S e a :=
    fun e a ha => hyb_flag_sign_term_le_cls Ds xw κ k n q t ht m e (hκ _ m e a ha) ih
  have hsum : ∑' e, PMF.uniformFintype (Fin G.μ → G.Ch) e *
      ∑' a, D xw m e a * S e a ≤ ∑ c, (N c : ℝ≥0∞) * Γ c :=
    hyb_flag_guess_le_cls Ds xw κ D (hκ _) (hΓ _) hκ k h q n hk hn t m
  rw [OracleAdv.run_query, hybStep_eq_attStep]
  simp only [toOracle, attStep, Step.toPMF, attSign_bind, PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' e, PMF.uniformFintype (Fin G.μ → G.Ch) e *
        ∑' a, D xw m e a * (B + S e a) :=
        tsum_le_tsum fun e => mul_le_mul_right
          (tsum_le_tsum fun a => by
            by_cases ha : D xw m e a = 0
            · simp [show (Ds t.signed.length xw m e) a = 0 from ha]
            · exact mul_le_mul_right (hterm e a ((PMF.mem_support_iff _ _).mpr ha)) _) _
    _ = B + ∑' e, PMF.uniformFintype (Fin G.μ → G.Ch) e *
          ∑' a, D xw m e a * S e a := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ B + ∑ c, (N c : ℝ≥0∞) * Γ c := add_le_add_right hsum _
    _ = _ := by
        rw [hB, flagBoundCls, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hN]
        push_cast
        ring

/-- **Class-wise collision bound for the hybrid game.** For samplers `Ds j` whose attempts
are in their classes with class-wise hidden-key bound `Γ` at the pair, from tables with no
hidden entry, with `L_c` points of class `c` and the flag cleared, a run of the hybrid game
asking at most `q` signing queries and hash queries of total cost at most `n c` for each
class `c` sets the flag with probability at most `Σ_c q·(L_c + n c + μc c·q)·Γ c`. -/
theorem run_hyb_flag_le_cls (κ : G.Classes) {Γ : κ.ι → ℝ≥0∞}
    (hκ : ∀ j, G.AttClassesAt κ (Ds j) xw) (hΓ : ∀ j, G.AttKeyBoundClsAt κ (Ds j) xw Γ)
    (A : OracleAdv G.Query G.Answer α) (h q : ℕ)
    (hA : IsQueryBound₂ A h q) (n : κ.ι → ℕ) (hn : ∀ c, A.IsQueryBoundBy (κ.hashCost c) (n c))
    (t : G.Tables) (ht : t.rej = []) :
    (OracleAdv.run (toOracle (hybStep Ds xw)) A (t, false)).toOuterMeasure {y | y.2.2 = true} ≤
      flagBoundCls κ Γ n q t := by
  induction A generalizing h q n t with
  | ret a => simp [PMF.toOuterMeasure_pure_apply]
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (OracleAdv.run (toOracle (hybStep Ds xw)) (k b) (t, false)).toOuterMeasure _
        ≤ ∑' b, p b * flagBoundCls κ Γ n q t :=
          tsum_le_tsum fun b =>
            mul_le_mul_right (ih b h q (hA b) n (fun c => hn c b) t ht) _
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    cases d with
    | inl key =>
      cases h with
      | zero => exact hA.elim
      | succ h =>
        exact hyb_flag_hash_step_le_cls Ds xw κ k n q t ht key (fun c => (hn c).1)
          fun a t' ht' => ih a h q (hA a) _ (fun c => (hn c).2 a) t' ht'
    | inr m =>
      have hn' : ∀ c r, (k r).IsQueryBoundBy (κ.hashCost c) (n c) := fun c r => by
        simpa [Protocol.Classes.hashCost] using (hn c).2 r
      cases q with
      | zero => exact hA.elim
      | succ q =>
        exact hyb_flag_sign_step_le_cls Ds xw κ hκ hΓ k h q n hA hn' t ht m
          fun a t' ht' => ih a h q (hA a) n (fun c => hn' c a) t' ht'

end HybFlag

section HybFlagGame

variable {G : Protocol}

/-- **The flag of the `k`-th hybrid game, class by class.** For samplers `D`, `D'` and `C`
whose attempts at the generated pairs `xw` are in their classes with class-wise hidden-key
bound `Γ xw`, and every adversary with at most `qH` hash and `qS` signing queries whose hash
queries at points of class `c` are at most `q c` on every path, the run of the hybrid game
whose signing query `j` uses `D'` for `j < k`, `C` for `j = k` and `D` for `j > k` sets
the flag with probability at most the expectation over the generator of
`Σ_c qS·(q c + Vc c + μc c·qS)·Γ(x, w) c`. -/
theorem hybFlagProb_le_cls (κ : G.Classes) (D D' C : G.Sampler) (k : ℕ)
    {Γ : G.Stmt × G.Wit → κ.ι → ℝ≥0∞}
    (hκ : ∀ xw ∈ G.gen.support, G.AttClassesAt κ D xw ∧ G.AttClassesAt κ D' xw ∧
      G.AttClassesAt κ C xw)
    (hΓ : ∀ xw ∈ G.gen.support, G.AttKeyBoundClsAt κ D xw (Γ xw) ∧
      G.AttKeyBoundClsAt κ D' xw (Γ xw) ∧ G.AttKeyBoundClsAt κ C xw (Γ xw))
    {qH qS : ℕ} (A : G.Adversary qH qS) (q : κ.ι → ℕ)
    (hq : ∀ x c, (A.run x).IsQueryBoundBy (κ.hashCost c) (q c)) :
    hybFlagProb D D' C k A ≤
      ∑' xw, G.gen xw * ∑ c, ((qS * (q c + κ.Vc c + κ.μc c * qS) : ℕ) : ℝ≥0∞) * Γ xw c := by
  unfold hybFlagProb
  refine tsum_le_tsum fun xw => ?_
  by_cases hxw : xw ∈ G.gen.support
  · refine mul_le_mul_right ?_ _
    have hB := isQueryBound₂_withVerify xw.1 _ qH qS (A.isQueryBound xw.1)
    obtain ⟨hD, hD', hC⟩ := hκ xw hxw
    obtain ⟨gD, gD', gC⟩ := hΓ xw hxw
    refine (run_hyb_flag_le_cls _ xw κ (Γ := Γ xw) (fun j => ?_) (fun j => ?_) _ (qH + G.V) qS
      hB (fun c => q c + κ.Vc c) (fun c => isQueryBoundBy_withVerify_cls κ c xw.1 _ _ (hq xw.1 c))
      Protocol.Tables.empty rfl).trans (le_of_eq ?_)
    · split_ifs <;> assumption
    · split_ifs <;> assumption
    · simp [flagBoundCls, Protocol.Tables.empty, Protocol.Tables.keys, Protocol.Classes.count]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hxw]

/-- **The flag of the `k`-th hybrid game with `qH` hash queries.** The bound
`hybFlagProb_le_cls` with every class charged the `qH` hash queries of the adversary. -/
theorem hybFlagProb_le_cls_qH (κ : G.Classes) (D D' C : G.Sampler) (k : ℕ)
    {Γ : G.Stmt × G.Wit → κ.ι → ℝ≥0∞}
    (hκ : ∀ xw ∈ G.gen.support, G.AttClassesAt κ D xw ∧ G.AttClassesAt κ D' xw ∧
      G.AttClassesAt κ C xw)
    (hΓ : ∀ xw ∈ G.gen.support, G.AttKeyBoundClsAt κ D xw (Γ xw) ∧
      G.AttKeyBoundClsAt κ D' xw (Γ xw) ∧ G.AttKeyBoundClsAt κ C xw (Γ xw))
    {qH qS : ℕ} (A : G.Adversary qH qS) :
    hybFlagProb D D' C k A ≤
      ∑' xw, G.gen xw * ∑ c, ((qS * (qH + κ.Vc c + κ.μc c * qS) : ℕ) : ℝ≥0∞) * Γ xw c :=
  hybFlagProb_le_cls κ D D' C k hκ hΓ A (fun _ => qH) fun x _ =>
    (A.isQueryBound x).isQueryBoundBy_left
      (fun _ => by simp only [Protocol.Classes.hashCost, Sum.elim_inl]; split <;> simp)
      fun _ => rfl

end HybFlagGame

end CatCrypt.Crypto.FiatShamirROM
