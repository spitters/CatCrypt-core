/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleSimulation
public import CatCryptCore.Crypto.OracleAdversaryStateMap
public import CatCryptCore.Crypto.SPCompPMF
public import CatCryptCore.Crypto.Advantage

/-!
# Runs of oracle adversaries up to a stop

A stop of a run of an adaptive oracle adversary (`OracleAdv`) is a set `Z` of oracle states,
kept by every call, at which the outcome of the game is a fixed observation of the state,
typically a fair coin, whatever the rest of the run. The lemmas of this module compare runs
that differ only at and after a stop.

## Main definitions

* `OracleAdv.stopView Z obs` — the view of a transition that keeps the observation `obs` of a
  target state in `Z` and the whole transition otherwise
* `OracleAdv.stopReduction impl stopU judgeU A` — the reduction that simulates `A` through
  `impl` and outputs a coin when the simulator state is stopped and `judgeU` otherwise

## Main results

* `OracleAdv.run_map_eq_of_agree_off_stop_map` — two oracles, related by a state map under an
  invariant, that agree off a stop give the same outcome distribution for an outcome that is an
  observation of the state at the stop
* `OracleAdv.run_map_eq_of_agree_off_stop` — the same for two oracles on one state space
* `OracleAdv.run_map_eq_of_agree_off_stop_const` — oracles that agree on every call into states
  outside the stop give the same distribution of an outcome that is constant at the stop
* `OracleAdv.bind_run_bind_eq_coin_of_flip` — a stop at which no challenge has been answered
  and after which none can be answered: replacing the outcome by a coin at the stop keeps the
  outcome distribution, when a bit flip of the state commutes with the oracle before any
  challenge and negates the outcome at the stop
* `OracleAdv.bind_run_apply_eq_of_agree_stop`, `OracleAdv.bind_run_bind_add_eq_of_agree_stop` —
  two oracles that agree before any challenge give the same runs into the stop, so the gap of
  their outcome distributions is the gap of their versions with a coin at the stop
* `OracleAdv.run_stopReduction` — a reduction that simulates a game up to a stop and outputs a
  coin there has the outcome distribution of the game with a coin at the stop
* `OracleAdv.two_mul_advantage_liftPMF_le` — the hop inequality for the indistinguishability
  advantage `2 * Advantage (liftPMF p) G`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

namespace OracleAdv

variable {D R α γ : Type} {S W : Type}

/-! ## Probability mass functions that agree off a point or a set -/

/-- Two probability mass functions that agree at every point other than `v₀` are equal. -/
theorem _root_.PMF.eq_of_apply_eq_of_ne {X : Type} (P Q : PMF X) (v₀ : X)
    (h : ∀ v, v ≠ v₀ → P v = Q v) : P = Q := by
  classical
  have hP := P.tsum_coe
  have hQ := Q.tsum_coe
  rw [tsum_eq_add_tsum_ite v₀] at hP hQ
  have hT : (∑' v, if v = v₀ then 0 else P v) = ∑' v, if v = v₀ then 0 else Q v :=
    tsum_congr fun v => by
      split_ifs with hv
      · rfl
      · exact h v hv
  have hfin : (∑' v, if v = v₀ then 0 else Q v) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hQ ▸ le_add_self)
  have h0 : P v₀ = Q v₀ := by
    rw [hT] at hP
    exact (ENNReal.add_left_inj hfin).1 (hP.trans hQ.symm)
  ext v
  by_cases hv : v = v₀
  · subst hv
    exact h0
  · exact h v hv

open Classical in
/-- The view of a transition `x` of an oracle: the observation `obs x.2` when the target state
is in `Z`, and the whole transition otherwise. -/
noncomputable def stopView (Z : S → Prop) (obs : S → γ) (x : R × S) : γ ⊕ (R × S) :=
  if Z x.2 then .inl (obs x.2) else .inr x

/-- Two distributions of transitions that agree on every transition into a state outside `Z`
have the same view with a constant observation at `Z`. -/
theorem map_stopView_eq_of_agree (p q : PMF (R × S)) (Z : S → Prop) (o : γ)
    (h : ∀ x, ¬ Z x.2 → p x = q x) :
    p.map (stopView Z fun _ => o) = q.map (stopView Z fun _ => o) := by
  refine PMF.eq_of_apply_eq_of_ne _ _ (.inl o) fun v hv => ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : Z x.2
  · have : v ≠ stopView Z (fun _ => o) x := by simpa [stopView, hx] using hv
    simp [this]
  · rw [h x hx]

/-! ## Agreement off a stop -/

/-- A run from a state of a stop `Z`, kept by every call together with the observation `obs`,
has as outcome the observation of its initial state, for an outcome that is `obs` at `Z`. -/
theorem run_map_eq_pure_of_stop (O : S → D → PMF (R × S)) (Z : S → Prop) (obs : S → γ)
    (out : α × S → γ) (hO : ∀ s d, Z s → ∀ x ∈ (O s d).support, Z x.2 ∧ obs x.2 = obs s)
    (hout : ∀ a s, Z s → out (a, s) = obs s) (A : OracleAdv D R α) (s : S) (hs : Z s) :
    (run O A s).map out = PMF.pure (obs s) := by
  have hsupp := run_support_inv O (fun t => Z t ∧ obs t = obs s)
    (fun t d x ht hx => ⟨(hO t d ht.1 x hx).1, (hO t d ht.1 x hx).2.trans ht.2⟩) A s ⟨hs, rfl⟩
  calc (run O A s).map out = (run O A s).bind fun _ => PMF.pure (obs s) := by
        rw [← PMF.bind_pure_comp]
        exact PMF.bind_congr_support _ _ _ fun x hx => by
          obtain ⟨h1, h2⟩ := hsupp x hx
          simp [← h2, ← hout x.1 x.2 h1]
    _ = PMF.pure (obs s) := PMF.bind_const _ _

/-- **Agreement off a stop, along a state map.** Let `g` map the states of `O₁` to those of
`O₂` under an invariant `Inv` kept by the calls of `O₁` from states outside its stop `stop`, with
`stop` corresponding to the stop `Z` of `O₂`. Let both stops be kept with their observations, and
let the calls of `O₁` outside the stop, mapped by `g`, and of `O₂` have the same view
`stopView Z obs`. Outcomes that agree along `g` outside the stops and are the observations at
the stops have the same distribution. -/
theorem run_map_eq_of_agree_off_stop_map (O₁ : W → D → PMF (R × W)) (O₂ : S → D → PMF (R × S))
    (g : W → S) (Inv stop : W → Prop) (Z : S → Prop) (obs₁ : W → γ) (obs : S → γ)
    (out₁ : α × W → γ) (out₂ : α × S → γ)
    (hstop : ∀ w, Inv w → (stop w ↔ Z (g w)))
    (hobs : ∀ w, Inv w → stop w → obs₁ w = obs (g w))
    (h₁ : ∀ w d, stop w → ∀ y ∈ (O₁ w d).support, stop y.2 ∧ obs₁ y.2 = obs₁ w)
    (h₂ : ∀ s d, Z s → ∀ y ∈ (O₂ s d).support, Z y.2 ∧ obs y.2 = obs s)
    (hout₁ : ∀ a w, stop w → out₁ (a, w) = obs₁ w)
    (hout₂ : ∀ a s, Z s → out₂ (a, s) = obs s)
    (hout : ∀ a w, Inv w → ¬ stop w → out₁ (a, w) = out₂ (a, g w))
    (hinv : ∀ w d, Inv w → ¬ stop w → ∀ y ∈ (O₁ w d).support, Inv y.2)
    (hagree : ∀ w d, Inv w → ¬ stop w →
      ((O₁ w d).map (Prod.map id g)).map (stopView Z obs) = (O₂ (g w) d).map (stopView Z obs))
    (A : OracleAdv D R α) (w : W) (hw : Inv w) :
    (run O₁ A w).map out₁ = (run O₂ A (g w)).map out₂ := by
  induction A generalizing w with
  | ret a =>
    simp only [run_ret, PMF.pure_map]
    by_cases hs : stop w
    · rw [hout₁ a w hs, hout₂ a (g w) ((hstop w hw).1 hs), hobs w hw hs]
    · rw [hout a w hw hs]
  | rand p k ih =>
    simp only [run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b w hw)
  | query d k ih =>
    by_cases hs : stop w
    · rw [run_map_eq_pure_of_stop O₁ stop obs₁ out₁ h₁ hout₁ _ w hs,
        run_map_eq_pure_of_stop O₂ Z obs out₂ h₂ hout₂ _ (g w) ((hstop w hw).1 hs),
        hobs w hw hs]
    · let G : γ ⊕ (R × S) → PMF γ :=
        Sum.elim PMF.pure fun z => (run O₂ (k z.1) z.2).map out₂
      have hG : ∀ z, (run O₂ (k z.1) z.2).map out₂ = G (stopView Z obs z) := by
        intro z
        by_cases hz : Z z.2
        · simp [G, stopView, hz, run_map_eq_pure_of_stop O₂ Z obs out₂ h₂ hout₂ _ z.2 hz]
        · simp [G, stopView, hz]
      rw [run_query, run_query, PMF.map_bind, PMF.map_bind]
      calc (O₁ w d).bind (fun y => (run O₁ (k y.1) y.2).map out₁)
          = (O₁ w d).bind (fun y => G (stopView Z obs (Prod.map id g y))) :=
            PMF.bind_congr_support _ _ _ fun y hy => by
              have hy' := hinv w d hw hs y hy
              by_cases hsy : stop y.2
              · rw [run_map_eq_pure_of_stop O₁ stop obs₁ out₁ h₁ hout₁ _ y.2 hsy,
                  hobs y.2 hy' hsy]
                simp [G, stopView, (hstop y.2 hy').1 hsy]
              · rw [ih y.1 y.2 hy']
                exact hG (y.1, g y.2)
        _ = (((O₁ w d).map (Prod.map id g)).map (stopView Z obs)).bind G := by
            rw [PMF.bind_map, PMF.bind_map]
            rfl
        _ = ((O₂ (g w) d).map (stopView Z obs)).bind G := by rw [hagree w d hw hs]
        _ = (O₂ (g w) d).bind (fun z => (run O₂ (k z.1) z.2).map out₂) := by
            rw [PMF.bind_map]
            exact congrArg _ (funext fun z => (hG z).symm)

/-- **Agreement off a stop.** Let both oracles keep the stop `Z` with its observation `obs`, and
let their calls from states outside `Z` have the same view `stopView Z obs`: they agree on every
transition into a state outside `Z`, and give each observation at `Z` the same mass. An outcome
that is `obs` at `Z` has the same distribution under both. -/
theorem run_map_eq_of_agree_off_stop (O O' : S → D → PMF (R × S)) (Z : S → Prop)
    (obs : S → γ) (out : α × S → γ)
    (hZ : ∀ s d, Z s → ∀ x ∈ (O s d).support, Z x.2 ∧ obs x.2 = obs s)
    (hZ' : ∀ s d, Z s → ∀ x ∈ (O' s d).support, Z x.2 ∧ obs x.2 = obs s)
    (hagree : ∀ s d, ¬ Z s → (O s d).map (stopView Z obs) = (O' s d).map (stopView Z obs))
    (hout : ∀ a s, Z s → out (a, s) = obs s) (A : OracleAdv D R α) (s : S) :
    (run O A s).map out = (run O' A s).map out :=
  run_map_eq_of_agree_off_stop_map O O' id (fun _ => True) Z Z obs obs out out
    (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) hZ hZ' hout hout (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => trivial) (fun w d _ hs => by simpa [PMF.map_id] using hagree w d hs)
    A s trivial

/-- **Agreement off a stop, constant outcome.** Two oracles that keep the stop `Z` and agree on
every call from a state outside `Z` into a state outside `Z` give the same distribution of an
outcome that is constant at `Z`: the answers and states at and after the stop are free. -/
theorem run_map_eq_of_agree_off_stop_const (O O' : S → D → PMF (R × S)) (Z : S → Prop)
    (out : α × S → γ) (o : γ)
    (hZ : ∀ s d, Z s → ∀ x ∈ (O s d).support, Z x.2)
    (hZ' : ∀ s d, Z s → ∀ x ∈ (O' s d).support, Z x.2)
    (hagree : ∀ s d, ¬ Z s → ∀ x, ¬ Z x.2 → O s d x = O' s d x)
    (hout : ∀ a s, Z s → out (a, s) = o) (A : OracleAdv D R α) (s : S) :
    (run O A s).map out = (run O' A s).map out :=
  run_map_eq_of_agree_off_stop O O' Z (fun _ => o) out
    (fun s d hs x hx => ⟨hZ s d hs x hx, rfl⟩) (fun s d hs x hx => ⟨hZ' s d hs x hx, rfl⟩)
    (fun s d hs => map_stopView_eq_of_agree _ _ Z o (hagree s d hs)) hout A s

/-! ## Runs before a challenge -/

/-- A run from a state of a sticky set `U` gives probability zero to every outcome outside
`U`. The Boolean form is `run_apply_eq_zero_of_bad` of `Messaging/SMCorrupt`. -/
theorem run_apply_eq_zero_of_sticky (O : S → D → PMF (R × S)) (U : S → Prop)
    (hU : ∀ s d, U s → ∀ y ∈ (O s d).support, U y.2) (A : OracleAdv D R α) (s : S)
    (hs : U s) (y : α × S) (hy : ¬ U y.2) : run O A s y = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  exact hy (run_support_inv O U (fun t d x ht hx => hU t d ht x hx) A s hs y hmem)

/-- **Identical before a sticky event, along a state map.** Let `f` map the states of `O₂` to
those of `O₁`, with the sticky sets `U₁` and `U₂` corresponding. If from states outside `U₂` the
calls of `O₂`, mapped by `f`, and of `O₁` agree on every outcome outside `U₁`, then so do the
runs. The Boolean form with an invariant is `run_map_apply_eq_of_agree` of
`Messaging/SMCorrupt`. -/
theorem run_map_apply_eq_of_agree_off {S₁ S₂ : Type} (O₁ : S₁ → D → PMF (R × S₁))
    (O₂ : S₂ → D → PMF (R × S₂)) (f : S₂ → S₁) (U₁ : S₁ → Prop) (U₂ : S₂ → Prop)
    (hb : ∀ s, U₁ (f s) ↔ U₂ s)
    (h₁ : ∀ s d, U₁ s → ∀ y ∈ (O₁ s d).support, U₁ y.2)
    (h₂ : ∀ s d, U₂ s → ∀ y ∈ (O₂ s d).support, U₂ y.2)
    (hagree : ∀ s d, ¬ U₂ s → ∀ y, ¬ U₁ y.2 →
      (O₂ s d).map (Prod.map id f) y = O₁ (f s) d y)
    (A : OracleAdv D R α) (s : S₂) (y : α × S₁) (hy : ¬ U₁ y.2) :
    (run O₂ A s).map (Prod.map id f) y = run O₁ A (f s) y := by
  have hzero : ∀ (B : OracleAdv D R α) (t : S₂), U₂ t →
      (run O₂ B t).map (Prod.map id f) y = 0 := by
    intro B t ht
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    split
    · rename_i hxy
      refine run_apply_eq_zero_of_sticky O₂ U₂ h₂ B t ht x ?_
      rw [← hb]
      rw [hxy] at hy
      exact hy
    · rfl
  induction A generalizing s with
  | ret a => simp only [run_ret, PMF.pure_map, Prod.map_apply, id_eq]
  | rand p k ih =>
    rw [run_rand, run_rand, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun b => by rw [ih b s]
  | query d k ih =>
    by_cases hbs : U₂ s
    · rw [hzero _ s hbs]
      exact (run_apply_eq_zero_of_sticky O₁ U₁ h₁ _ (f s) ((hb s).2 hbs) y hy).symm
    · rw [run_query, run_query, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
      have hA : ∀ x, O₂ s d x * (run O₂ (k x.1) x.2).map (Prod.map id f) y =
          O₂ s d x * run O₁ (k x.1) (f x.2) y := by
        intro x
        by_cases hbx : U₂ x.2
        · rw [hzero _ x.2 hbx, run_apply_eq_zero_of_sticky O₁ U₁ h₁ _ (f x.2)
            ((hb x.2).2 hbx) y hy]
        · rw [ih x.1 x.2]
      rw [tsum_congr hA]
      have hB : (∑' x, O₂ s d x * run O₁ (k x.1) (f x.2) y) =
          ∑' z, (O₂ s d).map (Prod.map id f) z * run O₁ (k z.1) z.2 y := by
        rw [← PMF.bind_apply, ← PMF.bind_apply, PMF.bind_map]
        rfl
      rw [hB]
      refine tsum_congr fun z => ?_
      by_cases hz : U₁ z.2
      · rw [run_apply_eq_zero_of_sticky O₁ U₁ h₁ _ z.2 hz y hy, mul_zero, mul_zero]
      · rw [hagree s d hbs z hz]

/-- A map by an involution evaluates at the image of the point. -/
theorem _root_.PMF.map_apply_of_involutive {X : Type} (p : PMF X) (f : X → X)
    (hf : Function.Involutive f) (y : X) : p.map f y = p (f y) := by
  rw [PMF.map_apply, tsum_eq_single (f y)]
  · simp [hf y]
  · intro x hx
    have : y ≠ f x := fun h => hx (by rw [h, hf x])
    simp [this]

/-- A sum over `X` is the sum over the points of `P` plus the sum over the other points. -/
theorem _root_.ENNReal.tsum_eq_ite_add_ite {X : Type} (f : X → ℝ≥0∞) (P : X → Prop)
    [DecidablePred P] :
    ∑' x, f x = (∑' x, if P x then f x else 0) + ∑' x, if P x then 0 else f x := by
  rw [← tsum_add]
  exact tsum_congr fun x => by split_ifs <;> simp

/-- The final states of runs from initial states drawn from `μ` satisfy the invariant
`Z → ¬ U` when every call keeps it and the initial states do. -/
theorem bind_run_support_stop (O : S → D → PMF (R × S)) (μ : PMF S) (U Z : S → Prop)
    (hZ0 : ∀ s ∈ μ.support, Z s → ¬ U s)
    (hZU : ∀ s d, (Z s → ¬ U s) → ∀ y ∈ (O s d).support, Z y.2 → ¬ U y.2)
    (A : OracleAdv D R α) :
    ∀ x ∈ (μ.bind fun s => run O A s).support, Z x.2 → ¬ U x.2 := by
  intro x hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  exact run_support_inv O (fun t => Z t → ¬ U t) (fun t d y ht hy => hZU t d ht y hy) A s
    (hZ0 s hs) x hx

/-- **A stop without challenges, by a bit flip.** Let `U` ("a challenge was answered") be
sticky, let every final state in the stop `Z` satisfy `¬ U` (an invariant `Z → ¬ U` of every
call and of the initial states), and let `flip` be an involution of the states that keeps `U`,
`Z` and the initial distribution, commutes with every call outside `U` into states outside `U`,
and negates the outcome at `Z`. Then the outcome distribution is unchanged when the outcome is
replaced by a fair coin at `Z`. -/
theorem bind_run_bind_eq_coin_of_flip (O : S → D → PMF (R × S)) (μ : PMF S) (flip : S → S)
    (U Z : S → Prop) [DecidablePred Z] (out : α × S → PMF Bool)
    (hinvol : Function.Involutive flip) (hUflip : ∀ s, U (flip s) ↔ U s)
    (hZflip : ∀ s, Z (flip s) ↔ Z s) (hμ : ∀ s, μ (flip s) = μ s)
    (hU : ∀ s d, U s → ∀ y ∈ (O s d).support, U y.2)
    (hZ0 : ∀ s ∈ μ.support, Z s → ¬ U s)
    (hZU : ∀ s d, (Z s → ¬ U s) → ∀ y ∈ (O s d).support, Z y.2 → ¬ U y.2)
    (hcomm : ∀ s d, ¬ U s → ∀ y, ¬ U y.2 →
      (O s d).map (Prod.map id flip) y = O (flip s) d y)
    (hout : ∀ a s, Z s → out (a, flip s) = (out (a, s)).map not)
    (A : OracleAdv D R α) :
    (μ.bind fun s => run O A s).bind out =
      (μ.bind fun s => run O A s).bind
        fun x => if Z x.2 then PMF.uniformFintype Bool else out x := by
  set ν := μ.bind fun s => run O A s with hν
  have hsupp := bind_run_support_stop O μ U Z hZ0 hZU A
  have hzero : ∀ y, Z y.2 → U y.2 → ν y = 0 := fun y hz hu =>
    (PMF.apply_eq_zero_iff _ _).2 fun hy => hsupp y hy hz hu
  have hK : ∀ y, ¬ U y.2 → ν (y.1, flip y.2) = ν y := by
    intro y hy
    rw [hν, PMF.bind_apply, PMF.bind_apply]
    calc ∑' s, μ s * run O A s (y.1, flip y.2)
        = ∑' s, μ (flip s) * run O A (flip s) y := tsum_congr fun s => by
          rw [hμ, ← run_map_apply_eq_of_agree_off O O flip U U hUflip hU hU hcomm A s y hy,
            PMF.map_apply_of_involutive _ _ (fun x => Prod.ext rfl (hinvol x.2))]
          rfl
      _ = ∑' s, μ s * run O A s y :=
          (hinvol.toPerm flip).tsum_eq fun s => μ s * run O A s y
  have hK' : ∀ y, Z y.2 → ν (y.1, flip y.2) = ν y := by
    intro y hz
    by_cases hu : U y.2
    · rw [hzero y hz hu, hzero (y.1, flip y.2) ((hZflip _).2 hz) ((hUflip _).2 hu)]
    · exact hK y hu
  have hσ : Function.Involutive (Prod.map (id : α → α) flip) := fun x =>
    Prod.ext rfl (hinvol x.2)
  have hTF : (∑' x, if Z x.2 then ν x * out x true else 0) =
      ∑' x, if Z x.2 then ν x * out x false else 0 := by
    rw [← (hσ.toPerm _).tsum_eq]
    refine tsum_congr fun x => ?_
    by_cases hz : Z x.2
    · have e : (hσ.toPerm _) x = (x.1, flip x.2) := rfl
      have hz' : Z (x.1, flip x.2).2 := (hZflip _).2 hz
      simp only [e, hz', hz, ↓reduceIte]
      rw [hK' x hz, hout x.1 x.2 hz, PMF.map_apply_of_involutive _ _ (fun b => Bool.not_not b)]
      rfl
    · simp [hz, hZflip]
  have hsum : ∀ x, out x false + out x true = 1 := fun x => by
    rw [← tsum_bool, PMF.tsum_coe]
  have hM : (∑' x, if Z x.2 then ν x * out x true else 0) +
      (∑' x, if Z x.2 then ν x * out x false else 0) = ∑' x, if Z x.2 then ν x else 0 := by
    rw [← tsum_add]
    refine tsum_congr fun x => ?_
    split_ifs
    · rw [← mul_add, add_comm, hsum, mul_one]
    · simp
  have hC : (∑' x, if Z x.2 then ν x * PMF.uniformFintype Bool true else 0) =
      (∑' x, if Z x.2 then ν x else 0) / 2 := by
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    split_ifs
    · simp [PMF.uniformFintype_apply]
    · simp
  refine PMF.eq_of_apply_eq_of_ne _ _ false fun v hv => ?_
  obtain rfl : v = true := by simpa using hv
  rw [PMF.bind_apply, PMF.bind_apply,
    ENNReal.tsum_eq_ite_add_ite _ fun x : α × S => Z x.2,
    ENNReal.tsum_eq_ite_add_ite (fun x => ν x * (if Z x.2 then _ else out x) true)
      fun x : α × S => Z x.2]
  congr 1
  · have h1 : (∑' x, if Z x.2 then ν x * (if Z x.2 then PMF.uniformFintype Bool else out x) true
        else 0) = ∑' x, if Z x.2 then ν x * PMF.uniformFintype Bool true else 0 :=
      tsum_congr fun x => by split_ifs <;> rfl
    rw [h1, hC, ← hM, ← hTF, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul]
  · exact tsum_congr fun x => by split_ifs <;> rfl

/-- **Two hybrids that differ only after a challenge.** Two oracles that keep the sticky set
`U` and the invariant `Z → ¬ U`, and agree on every call outside `U` into states outside `U`,
give the same probability to every final state in the stop `Z`. -/
theorem bind_run_apply_eq_of_agree_stop (O₁ O₂ : S → D → PMF (R × S)) (μ : PMF S)
    (U Z : S → Prop)
    (hU₁ : ∀ s d, U s → ∀ y ∈ (O₁ s d).support, U y.2)
    (hU₂ : ∀ s d, U s → ∀ y ∈ (O₂ s d).support, U y.2)
    (hZ0 : ∀ s ∈ μ.support, Z s → ¬ U s)
    (hZU₁ : ∀ s d, (Z s → ¬ U s) → ∀ y ∈ (O₁ s d).support, Z y.2 → ¬ U y.2)
    (hZU₂ : ∀ s d, (Z s → ¬ U s) → ∀ y ∈ (O₂ s d).support, Z y.2 → ¬ U y.2)
    (hagree : ∀ s d, ¬ U s → ∀ y, ¬ U y.2 → O₁ s d y = O₂ s d y)
    (A : OracleAdv D R α) (y : α × S) (hy : Z y.2) :
    (μ.bind fun s => run O₁ A s) y = (μ.bind fun s => run O₂ A s) y := by
  by_cases hu : U y.2
  · rw [(PMF.apply_eq_zero_iff _ _).2
        fun h => bind_run_support_stop O₁ μ U Z hZ0 hZU₁ A y h hy hu,
      (PMF.apply_eq_zero_iff _ _).2
        fun h => bind_run_support_stop O₂ μ U Z hZ0 hZU₂ A y h hy hu]
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun s => ?_
    have h := run_map_apply_eq_of_agree_off O₁ O₂ id U U (fun _ => Iff.rfl) hU₁ hU₂
      (fun s d hs y hy => by simpa [PMF.map_id] using (hagree s d hs y hy).symm) A s y hu
    simp only [Prod.map_id, PMF.map_id, id_eq] at h
    rw [h]

/-- Two distributions of final pairs that agree on the stop `Z` have the same gap of their
outcome distributions for two outcomes that agree outside `Z`: the gap of two hybrids is the
gap of their versions with another outcome, such as a coin, at the stop. -/
theorem bind_add_eq_of_agree_stop (ν₁ ν₂ : PMF (α × S)) (Z : S → Prop)
    (hν : ∀ y, Z y.2 → ν₁ y = ν₂ y) (out out' : α × S → PMF Bool)
    (hout : ∀ x, ¬ Z x.2 → out x = out' x) (b : Bool) :
    (ν₁.bind out) b + (ν₂.bind out') b = (ν₂.bind out) b + (ν₁.bind out') b := by
  classical
  simp only [PMF.bind_apply]
  rw [ENNReal.tsum_eq_ite_add_ite (fun x => ν₁ x * out x b) fun x : α × S => Z x.2,
    ENNReal.tsum_eq_ite_add_ite (fun x => ν₂ x * out' x b) fun x : α × S => Z x.2,
    ENNReal.tsum_eq_ite_add_ite (fun x => ν₂ x * out x b) fun x : α × S => Z x.2,
    ENNReal.tsum_eq_ite_add_ite (fun x => ν₁ x * out' x b) fun x : α × S => Z x.2]
  have e1 : (∑' x, if Z x.2 then ν₁ x * out x b else 0) =
      ∑' x, if Z x.2 then ν₂ x * out x b else 0 :=
    tsum_congr fun x => by by_cases h : Z x.2 <;> simp [h, hν x]
  have e2 : (∑' x, if Z x.2 then ν₂ x * out' x b else 0) =
      ∑' x, if Z x.2 then ν₁ x * out' x b else 0 :=
    tsum_congr fun x => by by_cases h : Z x.2 <;> simp [h, hν x]
  have e3 : ∀ ν : PMF (α × S), (∑' x, if Z x.2 then 0 else ν x * out x b) =
      ∑' x, if Z x.2 then 0 else ν x * out' x b :=
    fun ν => tsum_congr fun x => by by_cases h : Z x.2 <;> simp [h, hout x]
  rw [e1, e2, e3 ν₁, e3 ν₂]
  ring

/-- **Two hybrids that differ only after a challenge, gap form.** Under the hypotheses of
`bind_run_apply_eq_of_agree_stop`, the gap of the outcome distributions of the two hybrids is
the gap of their versions with a coin at the stop. -/
theorem bind_run_bind_add_eq_of_agree_stop (O₁ O₂ : S → D → PMF (R × S)) (μ : PMF S)
    (U Z : S → Prop) [DecidablePred Z]
    (hU₁ : ∀ s d, U s → ∀ y ∈ (O₁ s d).support, U y.2)
    (hU₂ : ∀ s d, U s → ∀ y ∈ (O₂ s d).support, U y.2)
    (hZ0 : ∀ s ∈ μ.support, Z s → ¬ U s)
    (hZU₁ : ∀ s d, (Z s → ¬ U s) → ∀ y ∈ (O₁ s d).support, Z y.2 → ¬ U y.2)
    (hZU₂ : ∀ s d, (Z s → ¬ U s) → ∀ y ∈ (O₂ s d).support, Z y.2 → ¬ U y.2)
    (hagree : ∀ s d, ¬ U s → ∀ y, ¬ U y.2 → O₁ s d y = O₂ s d y)
    (out : α × S → PMF Bool) (A : OracleAdv D R α) (b : Bool) :
    ((μ.bind fun s => run O₁ A s).bind out) b +
        ((μ.bind fun s => run O₂ A s).bind
          fun x => if Z x.2 then PMF.uniformFintype Bool else out x) b =
      ((μ.bind fun s => run O₂ A s).bind out) b +
        ((μ.bind fun s => run O₁ A s).bind
          fun x => if Z x.2 then PMF.uniformFintype Bool else out x) b :=
  bind_add_eq_of_agree_stop _ _ Z
    (bind_run_apply_eq_of_agree_stop O₁ O₂ μ U Z hU₁ hU₂ hZ0 hZU₁ hZU₂ hagree A) out _
    (fun x hx => by simp [hx]) b

/-! ## A reduction up to the stop -/

/-- The reduction that runs `A` under the simulator `impl` from the simulator state `u` and
outputs a fair coin when the final simulator state is stopped (`stopU`) and `judgeU` of the
output and the simulator state otherwise. -/
noncomputable def stopReduction {D' R' U : Type} (impl : U → D → OracleAdv D' R' (R × U))
    (stopU : U → Bool) (judgeU : α × U → PMF Bool) (A : OracleAdv D R α) (u : U) :
    OracleAdv D' R' Bool :=
  (simulate impl A u).bind fun x =>
    rand (if stopU x.2 then PMF.uniformFintype Bool else judgeU x) ret

/-- The output of `stopReduction` is the outcome of `A` against the composite oracle
`simOracle impl P`, a coin at a stopped simulator state and `judgeU` otherwise. -/
theorem run_stopReduction_map_fst {D' R' U V : Type} (impl : U → D → OracleAdv D' R' (R × U))
    (P : V → D' → PMF (R' × V)) (stopU : U → Bool) (judgeU : α × U → PMF Bool)
    (A : OracleAdv D R α) (u : U) (v : V) :
    (run P (stopReduction impl stopU judgeU A u) v).map Prod.fst =
      (run (simOracle impl P) A (u, v)).bind fun x =>
        if stopU x.2.1 then PMF.uniformFintype Bool else judgeU (x.1, x.2.1) := by
  unfold stopReduction
  rw [run_bind, run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]

/-- A simulator that answers `r₀` and keeps its state once stopped keeps the stop in the
composite oracle. -/
theorem simOracle_stop_sticky {D' R' U V : Type} (impl : U → D → OracleAdv D' R' (R × U))
    (P : V → D' → PMF (R' × V)) (stopU : U → Bool) (r₀ : R)
    (hfrozen : ∀ u d, stopU u = true → impl u d = ret (r₀, u)) :
    ∀ w d, stopU w.1 = true → ∀ y ∈ (simOracle impl P w d).support, stopU y.2.1 = true := by
  intro w d hw y hy
  simp [simOracle, hfrozen w.1 d hw] at hy
  grind

/-- **A reduction up to the stop.** Let `g` map the joint states of the simulator `impl` and
the primitive oracle `P` to the states of the game `H`, under an invariant `Inv` kept by every
call from an unstopped state, with the stopped simulator states corresponding to the stop `Z`
of `H`, which is sticky. Let the composite oracle, mapped by `g`, agree with `H` on every call
from an unstopped state into a state outside `Z`, and let `judgeU` agree with `judge` along `g`.
The output of `stopReduction` is the outcome of `H` with a coin at the stop. -/
theorem run_stopReduction {D' R' U V : Type} (impl : U → D → OracleAdv D' R' (R × U))
    (P : V → D' → PMF (R' × V)) (H : S → D → PMF (R × S)) (g : U × V → S)
    (Inv : U × V → Prop) (stopU : U → Bool) (Z : S → Prop) [DecidablePred Z]
    (judgeU : α × U → PMF Bool) (judge : α × S → PMF Bool)
    (hstop : ∀ w, Inv w → (stopU w.1 = true ↔ Z (g w)))
    (hsticky : ∀ w d, stopU w.1 = true → ∀ y ∈ (simOracle impl P w d).support,
      stopU y.2.1 = true)
    (hstep : ∀ w d, Inv w → stopU w.1 = false → ∀ y, ¬ Z y.2 →
      (simOracle impl P w d).map (Prod.map id g) y = H (g w) d y)
    (hinv : ∀ w d, Inv w → stopU w.1 = false → ∀ y ∈ (simOracle impl P w d).support, Inv y.2)
    (hjudge : ∀ a w, Inv w → stopU w.1 = false → judgeU (a, w.1) = judge (a, g w))
    (hZ : ∀ s d, Z s → ∀ x ∈ (H s d).support, Z x.2)
    (A : OracleAdv D R α) (w₀ : U × V) (h₀ : Inv w₀) :
    (run P (stopReduction impl stopU judgeU A w₀.1) w₀.2).map Prod.fst =
      (run H A (g w₀)).bind fun x => if Z x.2 then PMF.uniformFintype Bool else judge x := by
  rw [run_stopReduction_map_fst]
  have key := run_map_eq_of_agree_off_stop_map (simOracle impl P) H g Inv
    (fun w => stopU w.1 = true) Z (fun _ => PMF.uniformFintype Bool)
    (fun _ => PMF.uniformFintype Bool)
    (fun x => if stopU x.2.1 then PMF.uniformFintype Bool else judgeU (x.1, x.2.1))
    (fun x => if Z x.2 then PMF.uniformFintype Bool else judge x) hstop (fun _ _ _ => rfl)
    (fun w d hw y hy => ⟨hsticky w d hw y hy, rfl⟩) (fun s d hs y hy => ⟨hZ s d hs y hy, rfl⟩)
    (fun a w hw => by simp [hw]) (fun a s hs => by simp [hs])
    (fun a w hw hs => by
      have hf : stopU w.1 = false := by simpa using hs
      have hz : ¬ Z (g w) := fun h => hs ((hstop w hw).2 h)
      simp [hf, hz, hjudge a w hw hf])
    (fun w d hw hs => hinv w d hw (by simpa using hs))
    (fun w d hw hs => map_stopView_eq_of_agree _ _ Z _ (hstep w d hw (by simpa using hs)))
    A w₀ h₀
  calc _ = ((run (simOracle impl P) A w₀).map
        (fun x => if stopU x.2.1 then PMF.uniformFintype Bool else judgeU (x.1, x.2.1))).bind
          id := by rw [PMF.bind_map]; rfl
    _ = _ := by rw [key, PMF.bind_map]; rfl

/-! ## The hop -/

/-- **The hop inequality** for the indistinguishability advantage `2 * Advantage (liftPMF p) G`
against a reference game `G`: the advantage of `p` is at most that of `p'` plus twice the
distinguishing advantage of `p` and `p'`. With `p` and `p'` the outcome distributions of a
reduction at the two values of a primitive bit, the last term is twice the primitive
advantage. -/
theorem two_mul_advantage_liftPMF_le (p p' : PMF Bool) (G : SPComp Bool) :
    2 * Advantage (liftPMF p) G ≤
      2 * Advantage (liftPMF p') G + 2 * Advantage (liftPMF p) (liftPMF p') := by
  rw [← mul_add]
  gcongr
  unfold Advantage
  simp only [prTrue_liftPMF]
  rw [add_comm]
  exact abs_diff_triangle _ _ _

/-! ## `run_map_eq_of_cut` as an instance of agreement off a stop -/

example {β : Type} (O : S → D → PMF (R × S)) (Stop : S → Prop) [DecidablePred Stop]
    (g : S → β) (r₀ : R)
    (hO : ∀ s d, Stop s → ∀ x ∈ (O s d).support, Stop x.2 ∧ g x.2 = g s)
    (A : OracleAdv D R α) (s : S) :
    (run (fun s d => (O s d).map fun x => if Stop x.2 then (r₀, x.2) else x) A s).map
        (fun x => g x.2) = (run O A s).map (fun x => g x.2) := by
  refine run_map_eq_of_agree_off_stop _ O Stop g _ ?_ hO ?_ (fun _ _ _ => rfl) A s
  · intro s d hs x hx
    rw [PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hO s d hs y hy
    grind
  · intro s d _
    rw [PMF.map_comp]
    congr 1
    funext x
    by_cases hx : Stop x.2 <;> simp [stopView, hx]

end OracleAdv

end CatCrypt.Crypto
