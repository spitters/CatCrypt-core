/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleStopFlag
public import CatCryptCore.Crypto.OracleRunMapBad
public import CatCryptCore.Crypto.KDFLazyEager

/-!
# Stopped adversaries and identical-until-bad bounds for key-schedule games

Facts about oracle adversaries that the key-schedule games of Brzuska, Delignat-Lavaud, Egger,
Fournet, Kohbrok, Kohlweiss, "Key-schedule Security for the TLS 1.3 Standard", IACR ePrint
2021/467 ("BDEFKK"), use, stated for every oracle: an adversary stopped at an answer (the
adversary `𝒜ᵢ` of BDEFKK Appendix D.1), programs whose queries of a set end them, programs whose
results inherit a property of the answers, and two forms of identical until bad. The file states
no numbered result of BDEFKK; it serves the proof of Lemma D.4 (`resalt_le`, through
`run_stopAt_le`) and the bad-event steps of the node lemmas of Appendix E.

## Main definitions

* `stopAt W i B` — the adversary `B` stopped at the first answer satisfying `W`, outputting `i`.
* `TermOK`, `StepOK` — every query of a set `T` in a program is its last query.
* `PassOK` — every result of a program reached through answers satisfying `Pa` satisfies `Pr`.
* `flagO` — an oracle with a flag set at chosen calls.

## Main results

* `run_stopAt_le`, `run_stopAt_eq` — the stopped adversary against an oracle that answers like a
  second one off the stop, and against an oracle that never stops it.
* `simOracle_le` — the relation of `run_stopAt_le` lifts through a simulator whose programs end
  at every query that may stop.
* `isQueryBound_stopAt` — a stopped adversary asks no more queries.
* `absDiff_run_le_bad` — identical until bad: two oracles that agree off the calls that make
  the first one bad differ in acceptance by at most the probability of a bad final state.
* `OracleAdv.run_le_off_bad`, `absDiff_le_bad` — identical until bad, as an inequality of runs
  and as a bound of the difference of acceptances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Adversaries stopped at an answer -/

section Stop

variable {D R S : Type}

/-- **The adversary `B` stopped at an answer**: it runs `B` and outputs `i` at the first answer
satisfying `W`. -/
def stopAt (W : R → Bool) (i : Bool) : OracleAdv D R Bool → OracleAdv D R Bool
  | .ret b => .ret b
  | .rand p k => .rand p fun x => stopAt W i (k x)
  | .query q k => .query q fun a => if W a then .ret i else stopAt W i (k a)

/-- **The stopped adversary against an oracle that answers like a second one off the stop.** Let
`O₁` give at most the mass of `O₂` to every outcome whose answer does not stop, from states of an
invariant kept by those outcomes. For an outcome function `f` that is `0` at `i`, the expectation
of `f` under `stopAt W i B` against `O₁` is at most its expectation under `B` against `O₂`. -/
theorem run_stopAt_le (O₁ O₂ : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (h1 : ∀ s d z, Inv s → W z.1 = false → O₁ s d z ≤ O₂ s d z)
    (h2 : ∀ s d z, Inv s → z ∈ (O₁ s d).support → W z.1 = false → Inv z.2)
    (f : Bool → ℝ≥0∞) (i : Bool) (hi : f i = 0) (B : OracleAdv D R Bool) (s : S)
    (hs : Inv s) :
    ∑' y, OracleAdv.run O₁ (stopAt W i B) s y * f y.1 ≤
      ∑' y, OracleAdv.run O₂ B s y * f y.1 := by
  induction B generalizing s with
  | ret b => exact le_rfl
  | rand p k ih =>
    simp only [stopAt, OracleAdv.run_rand, OracleAdv.tsum_bind_mul]
    exact tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x s hs)
  | query d k ih =>
    simp only [stopAt, OracleAdv.run_query, OracleAdv.tsum_bind_mul]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ (O₁ s d).support
    · cases hw : W z.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_le_mul' (h1 s d z hs hw) (ih z.1 z.2 (h2 s d z hs hz hw))
      · simp [hi]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hz, zero_mul]
      exact zero_le

/-- **The stopped adversary against an oracle that never stops it**: from states of an invariant
kept by every outcome, at whose answers `W` is false, `stopAt W i B` runs as `B`. -/
theorem run_stopAt_eq (O : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (h : ∀ s d z, Inv s → z ∈ (O s d).support → W z.1 = false ∧ Inv z.2) (i : Bool)
    (B : OracleAdv D R Bool) (s : S) (hs : Inv s) :
    OracleAdv.run O (stopAt W i B) s = OracleAdv.run O B s := by
  induction B generalizing s with
  | ret b => rfl
  | rand p k ih =>
    simp only [stopAt, OracleAdv.run_rand]
    exact congrArg _ (funext fun x => ih x s hs)
  | query d k ih =>
    simp only [stopAt, OracleAdv.run_query]
    refine PMF.bind_congr_support _ _ _ fun z hz => ?_
    obtain ⟨hw, hi⟩ := h s d z hs hz
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact ih z.1 z.2 hi

end Stop

/-- A stopped adversary asks no more queries than the adversary. -/
theorem isQueryBound_stopAt {D R : Type} (Wn : R → Bool) (i : Bool) (B : OracleAdv D R Bool)
    (n : ℕ) (hB : B.IsQueryBound n) : (stopAt Wn i B).IsQueryBound n := by
  induction B generalizing n with
  | ret b => trivial
  | rand p k ih => exact fun b => ih b n (hB b)
  | query d k ih =>
    cases n with
    | zero => exact hB.elim
    | succ n =>
      intro a
      grind [stopAt, OracleAdv.IsQueryBound]

/-! ## Programs that end at the queries that may stop -/

section Term

variable {D R S U : Type}

/-- Every query of `T` in the simulator program `P` is its last: the continuation returns the
answer. -/
def TermOK (T : D → Prop) : OracleAdv D R (R × U) → Prop
  | .ret _ => True
  | .rand _ k => ∀ x, TermOK T (k x)
  | .query d k => (T d → ∀ a, ∃ u, k a = .ret (a, u)) ∧ ∀ a, TermOK T (k a)

/-- Every query of `T` in the protocol program `P` is its last: the continuation returns the
answer. -/
def StepOK (T : D → Prop) : OracleAdv D R (U × R) → Prop
  | .ret _ => True
  | .rand _ k => ∀ x, StepOK T (k x)
  | .query d k => (T d → ∀ a, ∃ u, k a = .ret (u, a)) ∧ ∀ a, StepOK T (k a)

/-- A protocol program that ends at the queries of `T` gives a simulator program that does. -/
theorem termOK_swap (T : D → Prop) (P : OracleAdv D R (U × R)) (hP : StepOK T P) :
    TermOK T (P.bind fun p => .ret (p.2, p.1)) := by
  induction P with
  | ret x => trivial
  | rand p k ih => exact fun x => ih x (hP x)
  | query d k ih =>
    refine ⟨fun hd a => ?_, fun a => ih a (hP.2 a)⟩
    obtain ⟨u, hu⟩ := hP.1 hd a
    exact ⟨u, by simp only [hu]; rfl⟩

/-- **The relation of `run_stopAt_le` through one program.** Let `O₁` give at most the mass of
`O₂` to every outcome whose answer does not stop, keep an invariant on those outcomes, and stop
only at queries of `T`. A program that ends at every query of `T` gives, against `O₁`, at most
the mass against `O₂` to every outcome whose answer does not stop, and keeps the invariant. -/
theorem run_le_of_termOK (O₁ O₂ : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (T : D → Prop)
    (h1 : ∀ s d z, Inv s → W z.1 = false → O₁ s d z ≤ O₂ s d z)
    (h2 : ∀ s d z, Inv s → z ∈ (O₁ s d).support → W z.1 = false → Inv z.2)
    (h3 : ∀ s d z, Inv s → z ∈ (O₁ s d).support → W z.1 = true → T d)
    (P : OracleAdv D R (R × U)) (hP : TermOK T P) (s : S) (hs : Inv s) :
    (∀ y, W y.1.1 = false → OracleAdv.run O₁ P s y ≤ OracleAdv.run O₂ P s y) ∧
      ∀ y ∈ (OracleAdv.run O₁ P s).support, W y.1.1 = false → Inv y.2 := by
  induction P generalizing s with
  | ret x =>
    refine ⟨fun y _ => le_rfl, fun y hy _ => ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    exact hs
  | rand p k ih =>
    refine ⟨fun y hy => ?_, fun y hy hw => ?_⟩
    · simp only [OracleAdv.run_rand, PMF.bind_apply]
      exact tsum_le_tsum fun x => mul_le_mul' le_rfl ((ih x (hP x) s hs).1 y hy)
    · rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
      obtain ⟨x, -, hx⟩ := hy
      exact (ih x (hP x) s hs).2 y hx hw
  | query d k ih =>
    refine ⟨fun y hy => ?_, fun y hy hw => ?_⟩
    · simp only [OracleAdv.run_query, PMF.bind_apply]
      refine tsum_le_tsum fun z => ?_
      by_cases hz : z ∈ (O₁ s d).support
      · cases hwz : W z.1
        · exact mul_le_mul' (h1 s d z hs hwz)
            ((ih z.1 (hP.2 z.1) z.2 (h2 s d z hs hz hwz)).1 y hy)
        · obtain ⟨u, hu⟩ := hP.1 (h3 s d z hs hz hwz) z.1
          have hne : y ≠ ((z.1, u), z.2) := by
            rintro rfl
            simp_all
          rw [hu, OracleAdv.run_ret, PMF.pure_apply]
          simp [hne]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hz, zero_mul]
        exact zero_le
    · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
      obtain ⟨z, hz, hy⟩ := hy
      cases hwz : W z.1
      · exact (ih z.1 (hP.2 z.1) z.2 (h2 s d z hs hz hwz)).2 y hy hw
      · obtain ⟨u, hu⟩ := hP.1 (h3 s d z hs hz hwz) z.1
        rw [hu, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
        subst hy
        simp_all

/-- **The relation of `run_stopAt_le` through a simulator** whose programs end at every query
that may stop: the composite oracles satisfy it again, with the invariant on the inner state. -/
theorem simOracle_le (O₁ O₂ : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (T : D → Prop)
    (h1 : ∀ s d z, Inv s → W z.1 = false → O₁ s d z ≤ O₂ s d z)
    (h2 : ∀ s d z, Inv s → z ∈ (O₁ s d).support → W z.1 = false → Inv z.2)
    (h3 : ∀ s d z, Inv s → z ∈ (O₁ s d).support → W z.1 = true → T d)
    (impl : U → D → OracleAdv D R (R × U)) (hI : ∀ u d, TermOK T (impl u d)) :
    (∀ s d z, Inv s.2 → W z.1 = false →
        OracleAdv.simOracle impl O₁ s d z ≤ OracleAdv.simOracle impl O₂ s d z) ∧
      ∀ s d z, Inv s.2 → z ∈ (OracleAdv.simOracle impl O₁ s d).support → W z.1 = false →
        Inv z.2.2 := by
  refine ⟨fun s d z hs hw => ?_, fun s d z hs hz hw => ?_⟩
  · simp only [OracleAdv.simOracle, PMF.map_apply]
    refine tsum_le_tsum fun x => ?_
    split_ifs with h
    · subst h
      exact (run_le_of_termOK O₁ O₂ W Inv T h1 h2 h3 _ (hI s.1 d) s.2 hs).1 x hw
    · exact le_rfl
  · simp only [OracleAdv.simOracle, PMF.mem_support_map_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact (run_le_of_termOK O₁ O₂ W Inv T h1 h2 h3 _ (hI s.1 d) s.2 hs).2 x hx hw

end Term

/-! ## Programs whose results inherit a property of the answers -/

section Pass

variable {D R S β γ : Type}

/-- Every result of the program `p` reached through answers satisfying `Pa` and samples in the
support satisfies `Pr`. -/
def PassOK (Pa : R → Prop) (Pr : β → Prop) : OracleAdv D R β → Prop
  | .ret b => Pr b
  | .rand p k => ∀ x ∈ p.support, PassOK Pa Pr (k x)
  | .query _ k => ∀ a, Pa a → PassOK Pa Pr (k a)

/-- Against an oracle that answers `Pa` and keeps an invariant, every outcome of a run of a
program of `PassOK Pa Pr` satisfies `Pr` and the invariant. -/
theorem run_support_passOK (O : S → D → PMF (R × S)) (Pa : R → Prop) (Pr : β → Prop)
    (Inv : S → Prop) (hO : ∀ s d z, Inv s → z ∈ (O s d).support → Pa z.1 ∧ Inv z.2)
    (p : OracleAdv D R β) (hp : PassOK Pa Pr p) (s : S) (hs : Inv s) :
    ∀ y ∈ (OracleAdv.run O p s).support, Pr y.1 ∧ Inv y.2 := by
  induction p generalizing s with
  | ret b =>
    intro y hy
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hp, hs⟩
  | rand q k ih =>
    intro y hy
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ih x (hp x hx) s hs y hy
  | query d k ih =>
    intro y hy
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨ha, hi⟩ := hO s d z hs hz
    exact ih z.1 (hp z.1 ha) z.2 hi y hy

/-- The results of a bind satisfy `Pr` when those of the program satisfy `Q` and the
continuation at every result of `Q` has results of `Pr`. -/
theorem passOK_bind (Pa : R → Prop) (Q : β → Prop) (Pr : γ → Prop) (p : OracleAdv D R β)
    (k : β → OracleAdv D R γ) (hp : PassOK Pa Q p) (hk : ∀ b, Q b → PassOK Pa Pr (k b)) :
    PassOK Pa Pr (p.bind k) := by
  induction p with
  | ret b => exact hk b hp
  | rand q k' ih => exact fun x hx => ih x (hp x hx)
  | query d k' ih => exact fun a ha => ih a (hp a ha)

/-- The results of a simulated program satisfy `Pr` at their first component when the results
of the program satisfy `Pr` and those of the simulator programs answer `Pa`. -/
theorem passOK_simulate {D' R' : Type} (Pa : R → Prop) (Pa' : R' → Prop) (Pr : β → Prop)
    (impl : S → D → OracleAdv D' R' (R × S)) (hI : ∀ s d, PassOK Pa' (fun x => Pa x.1) (impl s d))
    (A : OracleAdv D R β) (hA : PassOK Pa Pr A) (s : S) :
    PassOK Pa' (fun x : β × S => Pr x.1) (OracleAdv.simulate impl A s) := by
  induction A generalizing s with
  | ret b => exact hA
  | rand q k ih => exact fun x hx => ih x (hA x hx) s
  | query d k ih =>
    exact passOK_bind Pa' (fun x => Pa x.1) _ _ _ (hI s d) fun x hx => ih x.1 (hA x.1 hx) x.2

end Pass

/-! ## Inequalities of acceptances -/

/-- The mass at `b` of the first marginal is the expectation of the indicator of `b`. -/
theorem map_fst_apply {X : Type} (p : PMF (Bool × X)) (b : Bool) :
    (p.map Prod.fst) b = ∑' y, p y * (if y.1 = b then 1 else 0) := by
  rw [PMF.map_apply]
  refine tsum_congr fun y => ?_
  by_cases h : y.1 = b
  · simp [h]
  · have h' : ¬ b = y.1 := fun e => h e.symm
    simp [h, h']

/-- Of two distributions on `Bool`, the one with less mass at `false` has more at `true`. -/
theorem pmf_true_le (p q : PMF Bool) (h : q false ≤ p false) : p true ≤ q true := by
  have hp := p.tsum_coe
  have hq := q.tsum_coe
  rw [tsum_bool] at hp hq
  by_contra hlt
  have := ENNReal.add_lt_add_of_le_of_lt (PMF.apply_ne_top q false) h (not_le.1 hlt)
  rw [hp, hq] at this
  exact lt_irrefl _ this

/-- A point between `x₀` and `x₁` is at most as far from `c` as one of them. -/
theorem absDiff_le_max {x₀ y x₁ c : ℝ≥0∞} (h0 : x₀ ≤ y) (h1 : y ≤ x₁) :
    absDiff y c ≤ max (absDiff x₀ c) (absDiff x₁ c) := by
  unfold absDiff
  refine sup_le ?_ ?_
  · exact le_max_of_le_right (le_sup_of_le_left (tsub_le_tsub_right h1 c))
  · exact le_max_of_le_left (le_sup_of_le_right (tsub_le_tsub_left h0 c))

/-- Off a win, a map of `μ` by `f₁` gives at most the mass of the map by `f₂` when `f₂` agrees
with `f₁` at every point that `f₁` does not send to a win. -/
theorem map_le_map_fun {X Y : Type} (μ : PMF X) (f₁ f₂ : X → Y) (P : Y → Prop)
    (h : ∀ x, P (f₁ x) → f₂ x = f₁ x) (z : Y) (hz : P z) : μ.map f₁ z ≤ μ.map f₂ z := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.trans (h x (h₁ ▸ hz)).symm) h₂
  · exact zero_le
  · exact le_rfl

/-- A map gives at most the mass of a second map at every point whose preimages bound it. -/
theorem map_le_map_of {X Y : Type} (p q : PMF X) (f : X → Y) (P : Y → Prop)
    (h : ∀ x, P (f x) → p x ≤ q x) (z : Y) (hz : P z) : p.map f z ≤ q.map f z := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  split_ifs with h₁
  · exact h x (h₁ ▸ hz)
  · exact le_rfl

/-! ## Identical until a flag -/

section Flag

variable {K S D R : Type}

/-- The oracle `O` with a flag on its states, set at a call at which `trig` holds and kept. -/
noncomputable def flagO (O : S → D → PMF (R × S)) (trig : S → D → Bool) :
    S × Bool → D → PMF (R × (S × Bool)) :=
  fun s d => (O s.1 d).map fun x => (x.1, (x.2, s.2 || trig s.1 d))

/-- The run of the flagged oracle, with the flag dropped, is the run of the oracle. -/
theorem run_flagO_fst (O : S → D → PMF (R × S)) (trig : S → D → Bool) {α : Type}
    (B : OracleAdv D R α) (s : S) (b : Bool) :
    (OracleAdv.run (flagO O trig) B (s, b)).map (Prod.map id Prod.fst) = OracleAdv.run O B s :=
  OracleAdv.run_map_state_of_inv (flagO O trig) O Prod.fst (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun s d _ => by
      simp only [flagO, PMF.map_comp]
      exact PMF.map_id _ ▸ rfl) B (s, b) trivial

/-- A map gives mass zero to a point that no point of the support reaches. -/
theorem map_apply_eq_zero {X Y : Type} (p : PMF X) (f : X → Y) (z : Y)
    (h : ∀ x ∈ p.support, f x = z → False) : p.map f z = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨x, hx, rfl⟩
  exact h x hx rfl

/-- Two distributions that agree at every point of the fibre of `z` have maps that agree
at `z`. -/
theorem map_apply_eq_of_fibre {X Y : Type} (p q : PMF X) (g : X → Y) (z : Y)
    (h : ∀ x, g x = z → p x = q x) : p.map g z = q.map g z := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  split_ifs with hx
  · exact h x hx.symm
  · rfl

/-- **Identical until a flag, on pairs of Booleans.** Two distributions of an output and a flag
that agree at every point with the flag cleared differ in the probability of the output `true`
by at most the probability of the flag. -/
theorem absDiff_fst_le_snd (p q : PMF (Bool × Bool)) (h : ∀ a, p (a, false) = q (a, false)) :
    absDiff ((p.map Prod.fst) true) ((q.map Prod.fst) true) ≤ (p.map Prod.snd) true := by
  have hf : ∀ r : PMF (Bool × Bool), (r.map Prod.fst) true = r (true, false) + r (true, true) := by
    intro r
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    simp only [↓reduceIte, add_zero]
    exact add_comm _ _
  have hs : ∀ r : PMF (Bool × Bool), (r.map Prod.snd) true = r (false, true) + r (true, true) := by
    intro r
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp [add_comm]
  have hsum : ∀ r : PMF (Bool × Bool),
      (r (false, false) + r (true, false)) + (r (false, true) + r (true, true)) = 1 := by
    intro r
    rw [← r.tsum_coe, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    ac_rfl
  have e1 := hsum p
  have e2 := hsum q
  rw [← h false, ← h true] at e2
  have hne : p (false, false) + p (true, false) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (e1 ▸ le_self_add)
  have hb : p (false, true) + p (true, true) = q (false, true) + q (true, true) :=
    (ENNReal.add_right_inj hne).1 (e1.trans e2.symm)
  rw [hf, hf, hs]
  refine max_le ?_ ?_
  · rw [tsub_le_iff_right, ← h true]
    exact le_trans (add_le_add le_self_add le_add_self) (le_of_eq (add_comm _ _))
  · rw [tsub_le_iff_right, hb, ← h true]
    exact le_trans (add_le_add le_self_add le_add_self) (le_of_eq (add_comm _ _))

/-- **Identical until bad, as an advantage bound.** Let the calls of `O` keep the bad states
of `bad`, and let the calls of `O` and `O'` agree, into states that are not bad, at the calls
from a state that is not bad at which `trig` does not hold; at the calls at which `trig` holds,
let `O` go to bad states. The probabilities of the output `true` under `O` and `O'` differ by
at most the probability of a bad final state under `O`. -/
theorem absDiff_run_le_bad (μ : PMF K) (O O' : K → S → D → PMF (R × S)) (bad : S → Bool)
    (trig : S → D → Bool) (s₀ : S) (hs₀ : bad s₀ = false)
    (hmono : ∀ k s d, bad s = true → ∀ x ∈ (O k s d).support, bad x.2 = true)
    (hoff : ∀ k s d, bad s = false → trig s d = false →
      O' k s d = O k s d ∧ ∀ x ∈ (O k s d).support, bad x.2 = false)
    (hon : ∀ k s d, bad s = false → trig s d = true → ∀ x ∈ (O k s d).support, bad x.2 = true)
    (B : OracleAdv D R Bool) :
    absDiff ((μ.bind fun k => (OracleAdv.run (O k) B s₀).map Prod.fst) true)
        ((μ.bind fun k => (OracleAdv.run (O' k) B s₀).map Prod.fst) true) ≤
      (μ.bind fun k => (OracleAdv.run (O k) B s₀).map fun x => bad x.2) true := by
  set P₁ : PMF (Bool × Bool) :=
    μ.bind fun k => (OracleAdv.run (O k) B s₀).map fun x => (x.1, bad x.2) with hP₁
  set P₂ : PMF (Bool × Bool) :=
    μ.bind fun k => (OracleAdv.run (flagO (O' k) trig) B (s₀, false)).map
      fun x => (x.1, x.2.2) with hP₂
  have hagree : ∀ k (a : Bool) (t : S × Bool), t.2 = false →
      (OracleAdv.run (O k) B s₀).map (Prod.map id fun s => (s, bad s)) (a, t) =
        (OracleAdv.run (flagO (O' k) trig) B (s₀, false)).map (Prod.map id id) (a, t) := by
    intro k a t ht
    refine OracleAdv.run_map_eq_off_bad (O k) (flagO (O' k) trig) (fun s => (s, bad s)) id
      Prod.snd (fun s d h z hz => hmono k s d h z hz) ?_ ?_ B s₀ (s₀, false) (by simp [hs₀])
      a t ht
    · intro s d h z hz
      simp only [flagO, PMF.support_map, Set.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      simp_all
    · intro s₁ s₂ d hs hb r u hu
      simp only [id] at hs hb
      subst hs
      cases ht' : trig s₁ d
      · obtain ⟨he, hsupp⟩ := hoff k s₁ d hb ht'
        congr 1
        simp only [flagO, Prod.map_id, PMF.map_id, he, ht', hb, Bool.or_false]
        exact map_congr_support _ _ _ fun x hx => Prod.ext rfl (Prod.ext rfl (hsupp x hx))
      · rw [map_apply_eq_zero _ _ _ fun x hx he => ?_, map_apply_eq_zero _ _ _ fun x hx he => ?_]
        · simp only [Prod.map, id, flagO, PMF.support_map, Set.mem_image] at hx he
          obtain ⟨y, -, rfl⟩ := hx
          simp only [Prod.mk.injEq] at he
          rw [← he.2] at hu
          simp [ht'] at hu
        · simp only [Prod.map, id, Prod.mk.injEq] at he
          rw [← he.2] at hu
          simp [hon k s₁ d hb ht' x hx] at hu
  have h₁ : (μ.bind fun k => (OracleAdv.run (O k) B s₀).map Prod.fst) = P₁.map Prod.fst := by
    simp only [hP₁, PMF.map_bind, PMF.map_comp]
    rfl
  have h₂ : (μ.bind fun k => (OracleAdv.run (O' k) B s₀).map Prod.fst) = P₂.map Prod.fst := by
    simp only [hP₂, PMF.map_bind, PMF.map_comp, ← run_flagO_fst (O' _) trig B s₀ false]
    rfl
  have h₃ : (μ.bind fun k => (OracleAdv.run (O k) B s₀).map fun x => bad x.2) =
      P₁.map Prod.snd := by
    simp only [hP₁, PMF.map_bind, PMF.map_comp]
    rfl
  rw [h₁, h₂, h₃]
  refine absDiff_fst_le_snd P₁ P₂ fun a => ?_
  simp only [hP₁, hP₂, PMF.bind_apply]
  refine tsum_congr fun k => congrArg _ ?_
  rw [show (fun x : Bool × S => (x.1, bad x.2)) =
      (fun y : Bool × (S × Bool) => (y.1, y.2.2)) ∘ Prod.map id (fun s => (s, bad s)) from rfl,
    ← PMF.map_comp,
    show (fun x : Bool × (S × Bool) => (x.1, x.2.2)) =
      (fun y : Bool × (S × Bool) => (y.1, y.2.2)) ∘ Prod.map id id from rfl,
    ← PMF.map_comp]
  refine map_apply_eq_of_fibre _ _ _ _ fun y hy => ?_
  obtain ⟨b, t⟩ := y
  simp only [Prod.mk.injEq] at hy
  have := hagree k b t hy.2
  simp only [Prod.map_id, PMF.map_id] at this ⊢
  exact this

end Flag

/-! ## Identical until bad, as an inequality -/

section UpToBad

variable {D R S α : Type}

/-- **Identical until bad, as an inequality.** Let `O₁` never leave the bad states and give, from
a state that is not bad, at most the mass of `O₂` to every outcome that is not bad. Every run
against `O₁` gives at most the mass of the run against `O₂` to every outcome that is not bad. -/
theorem OracleAdv.run_le_off_bad (O₁ O₂ : S → D → PMF (R × S)) (bad : S → Bool)
    (hmono : ∀ s d, bad s = true → ∀ z ∈ (O₁ s d).support, bad z.2 = true)
    (hle : ∀ s d z, bad s = false → bad z.2 = false → O₁ s d z ≤ O₂ s d z)
    (X : OracleAdv D R α) (s : S) (y : α × S) (hy : bad y.2 = false) :
    OracleAdv.run O₁ X s y ≤ OracleAdv.run O₂ X s y := by
  induction X generalizing s with
  | ret a => exact le_rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.bind_apply]
    exact tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x s)
  | query d k ih =>
    simp only [OracleAdv.run_query, PMF.bind_apply]
    refine tsum_le_tsum fun z => ?_
    cases hz : bad z.2
    · cases hs : bad s
      · exact mul_le_mul' (hle s d z hs hz) (ih z.1 z.2)
      · have h0 : O₁ s d z = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hm
          simp [hmono s d hs z hm] at hz
        rw [h0, zero_mul]
        exact zero_le
    · have h0 : OracleAdv.run O₁ (k z.1) z.2 y = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hm
        have := OracleAdv.run_support_inv O₁ (fun s => bad s = true)
          (fun s d x h hx => hmono s d h x hx) (k z.1) z.2 hz y hm
        simp_all
      rw [h0, mul_zero]
      exact zero_le

/-- **The acceptances of two distributions related off a bad set** differ by at most the mass
of the bad set under the first. -/
theorem absDiff_le_bad {X : Type} (P₁ P₂ : PMF (Bool × X)) (bad : X → Bool)
    (h : ∀ y, bad y.2 = false → P₁ y ≤ P₂ y) :
    absDiff ((P₁.map Prod.fst) true) ((P₂.map Prod.fst) true) ≤
      (P₁.map fun y => bad y.2) true := by
  have key : ∀ b, (P₁.map Prod.fst) b ≤ (P₂.map Prod.fst) b + (P₁.map fun y => bad y.2) true := by
    intro b
    rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun y => ?_
    cases hy : bad y.2
    · have := h y hy
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  have hsum : ∀ P : PMF (Bool × X),
      (P.map Prod.fst) false + (P.map Prod.fst) true = 1 := fun P => by
    have := (P.map Prod.fst).tsum_coe
    rwa [tsum_bool] at this
  have h2 : (P₂.map Prod.fst) true ≤ (P₁.map Prod.fst) true + (P₁.map fun y => bad y.2) true := by
    refine ENNReal.le_of_add_le_add_left (PMF.apply_ne_top (P₂.map Prod.fst) false) ?_
    rw [hsum P₂, ← hsum P₁]
    calc (P₁.map Prod.fst) false + (P₁.map Prod.fst) true
        ≤ ((P₂.map Prod.fst) false + (P₁.map fun y => bad y.2) true) +
            (P₁.map Prod.fst) true := add_le_add (key false) le_rfl
      _ = _ := by ring
  unfold absDiff
  exact sup_le (tsub_le_iff_left.2 (key true)) (tsub_le_iff_left.2 h2)

end UpToBad

end CatCrypt.Crypto.TLS.KeySchedule
