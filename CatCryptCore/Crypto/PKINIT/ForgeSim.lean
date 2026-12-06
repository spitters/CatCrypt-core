/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.X3DHSquareSigned

/-!
# A forger for one signing key slot of an oracle game

An oracle game `O` whose state holds, among other data, an optional signing key pair (a key
slot) drawn at its first use. A `bad` transition is a signature that verifies under the key of the
slot on a message the slot did not sign. `ForgeSim Sg O` collects the data of a forger against the
signature scheme `Sg` that simulates `O` with the challenge key in the slot, answering the signing
of the slot by the signing oracle, and the facts that make it a simulation: the step of the forger
is the step of `O` with the key pair in place, a `bad` transition is a forgery, the signing log
stays inside the signed messages, a corruption ends the `bad` transitions, and the slot is read
only at the trigger events.

## Main definitions

* `ForgeSim`: the forger simulation of one key slot.
* `ForgeSim.loop`: the forger, `stopRed` at the step of the simulation.

## Main results

* `ForgeSim.flag_lazy`: the key pair of the slot drawn at the start.
* `ForgeSim.flag_le_forge`: the forger simulates `O` up to its first forgery.
* `ForgeSim.flag_le_eufcma`: the probability of a `bad` transition is at most the EUF-CMA
  advantage of the forger.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signatures

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.AKE.X3DHSquareSigned (stopRed run_flagWhen_false
  run_map_obs_eq_bind_run_set_of_trigger)
open CatCrypt.Crypto.AKE.X3DHSquareGDH (toOuterMeasure_le_one)
open scoped ENNReal

/-- **A forger simulation for one signing key slot of an oracle `O`.** The state carries an
optional key pair read by `get` and replaced by `set`; the forger with the challenge key `pk`
answers an event by `step pk`, which runs `O` with the key pair `(pk, sk)` in place against the
signing oracle of `sk`, outputs `forgery pk` when it is a forgery, and keeps the signing log by
`logNext pk`. `bad` is the transition the forger detects, `signed` the messages signed in the
slot, `cor` the events after which no `bad` transition happens (the state is `dead`), and `trig`
the events at which `O` reads the slot. -/
structure ForgeSim {σ D R M VK SK Sig : Type} (Sg : PSigScheme M VK SK Sig)
    (O : σ → D → PMF (R × σ)) where
  /-- The key pair in the slot. -/
  get : σ → Option (VK × SK)
  /-- The state with the key pair of the slot replaced. -/
  set : Option (VK × SK) → σ → σ
  /-- The transition detected by the forger. -/
  bad : σ → D → R × σ → Prop
  /-- The messages signed in the slot. -/
  signed : σ → M → Prop
  /-- The events after which no `bad` transition happens. -/
  cor : σ → D → Prop
  /-- The states from which no `bad` transition happens. -/
  dead : σ → Prop
  /-- The events at which `O` reads the slot. -/
  trig : σ → D → Prop
  /-- The step of the forger. -/
  step : VK → σ → D → OracleAdv M Sig (R × σ)
  /-- The forgery found at a step. -/
  forgery : VK → σ → D → Option (M × Sig)
  /-- The signing log after a step. -/
  logNext : VK → σ → List (M × Sig) → D → R × σ → List (M × Sig)
  /-- The slot holds the key pair it was set to. -/
  get_set : ∀ v s, get (set v s) = v
  /-- The last setting of the slot wins. -/
  set_set : ∀ v w s, set v (set w s) = set v s
  /-- Setting the slot to its content leaves the state unchanged. -/
  set_get : ∀ s, set (get s) s = s
  /-- A step keeps a key pair in the slot. -/
  keep : ∀ s d, ∀ x ∈ (O s d).support, ∀ v, get s = some v → get x.2 = some v
  /-- The step of the forger is the step of `O` with `(pk, sk)` in the slot, the slot emptied
  afterwards, and the log extended by `logNext`. -/
  run_step : ∀ pk sk t d L, get t = none → ¬ cor t d →
    OracleAdv.run (signOracle Sg sk) (step pk t d) L =
      (O (set (some (pk, sk)) t) d).map fun x => ((x.1, set none x.2), logNext pk t L d x)
  /-- A `bad` transition with `(pk, _)` in the slot is a forgery found by the forger. -/
  forgery_of_bad : ∀ pk sk t d, ∀ x ∈ (O (set (some (pk, sk)) t) d).support,
    bad (set (some (pk, sk)) t) d x → forgery pk t d ≠ none
  /-- A forgery verifies under `pk` on a message the slot did not sign. -/
  forgery_some : ∀ pk t d f, forgery pk t d = some f →
    Sg.verify pk f.1 f.2 = true ∧ ¬ signed t f.1
  /-- At a step with a forgery the log is unchanged. -/
  logNext_forgery : ∀ pk t d f L x, forgery pk t d = some f → logNext pk t L d x = L
  /-- The signing log stays inside the signed messages. -/
  logNext_signed : ∀ pk sk t d L, (∀ y ∈ L, signed t y.1) → ¬ cor t d →
    ∀ x ∈ (O (set (some (pk, sk)) t) d).support, ∀ y ∈ logNext pk t L d x,
      signed (set none x.2) y.1
  /-- A `cor` event is no `bad` transition and leads to a dead state. -/
  cor_dead : ∀ pk sk t d, cor t d → ∀ x ∈ (O (set (some (pk, sk)) t) d).support,
    ¬ bad (set (some (pk, sk)) t) d x ∧ dead x.2
  /-- A dead state makes no `bad` transition and stays dead. -/
  dead_step : ∀ s d, dead s → ∀ x ∈ (O s d).support, ¬ bad s d x ∧ dead x.2
  /-- At a trigger event from an empty slot, `O` draws the key coins. -/
  trig_draw : ∀ s d, get s = none → trig s d →
    O s d = (PMF.uniformFintype Sg.KR).bind fun kr => O (set (some (Sg.keygen kr)) s) d
  /-- Off the trigger events, `O` commutes with setting the slot. -/
  set_comm : ∀ k s d, get s = none → ¬ trig s d →
    O (set (some k) s) d = (O s d).map (Prod.map id (set (some k)))
  /-- Off the trigger events, an empty slot stays empty. -/
  get_of_not_trig : ∀ s d, get s = none → ¬ trig s d → ∀ x ∈ (O s d).support, get x.2 = none
  /-- A `bad` transition happens at a trigger event. -/
  trig_of_bad : ∀ s d x, bad s d x → trig s d
  /-- A `bad` transition does not read the slot before the step. -/
  bad_set : ∀ v s d x, bad (set v s) d x ↔ bad s d x

namespace ForgeSim

variable {σ D R M VK SK Sig : Type} {Sg : PSigScheme M VK SK Sig} {O : σ → D → PMF (R × σ)}
  (F : ForgeSim Sg O)

/-- The loop of the forger: `stopRed` at the step, the forgery and a final signing query at
`m₀`. -/
noncomputable def loop (pk : VK) (m₀ : M) :
    OracleAdv D R Bool → σ → OracleAdv M Sig (M × Sig) :=
  stopRed (F.step pk) (F.forgery pk) (.query m₀ fun σ => .ret (m₀, σ))

open Classical in
/-- From a dead state no `bad` transition happens. -/
theorem flag_dead (B : OracleAdv D R Bool) (s : σ) (hs : F.dead s) :
    (OracleAdv.run (OracleAdv.flagWhen F.bad O) B (s, false)).toOuterMeasure
      {y | y.2.2 = true} = 0 := by
  refine le_antisymm ?_ zero_le
  refine (OracleAdv.run_flagWhen_le_of_inv O F.bad (fun _ _ _ => False) F.dead
    (fun t d ht x hx => Or.inr (F.dead_step t d ht x hx)) B s hs).trans
      (run_flagWhen_false O B s).le

open Classical in
/-- **The forger simulates `O`.** From a state `t` with an empty slot and a signing log `L` of
signed messages, the probability that `O` with `(pk, sk)` in the slot makes a `bad` transition is
at most the probability that the loop of the forger outputs a fresh valid forgery. -/
theorem flag_le_forge [DecidableEq M] (pk : VK) (sk : SK) (m₀ : M) (B : OracleAdv D R Bool)
    (t : σ) (L : List (M × Sig)) (hk : F.get t = none) (hL : ∀ y ∈ L, F.signed t y.1) :
    (OracleAdv.run (OracleAdv.flagWhen F.bad O) B
        (F.set (some (pk, sk)) t, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (signOracle Sg sk) (F.loop pk m₀ B t) L).toOuterMeasure
        {x | (Sg.verify pk x.1.1 x.1.2 && !(x.2.map Prod.fst).contains x.1.1) = true} := by
  induction B generalizing t L with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    simp
  | rand μ k ih =>
    rw [OracleAdv.run_rand, loop, stopRed, ← loop, OracleAdv.run_rand,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    exact tsum_le_tsum fun b => mul_le_mul_right (ih b t L hk hL) _
  | query e k ih =>
    by_cases hc : F.cor t e
    · refine le_of_eq_of_le ?_ zero_le
      rw [OracleAdv.run_query, PMF.toOuterMeasure_bind_apply]
      refine tsum_eq_zero_iff.mpr fun x => ?_
      by_cases hx : x ∈ (OracleAdv.flagWhen F.bad O (F.set (some (pk, sk)) t, false) e).support
      · simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨hb, hd⟩ := F.cor_dead pk sk t e hc y hy
        simp only [hb, decide_false, Bool.or_false]
        rw [F.flag_dead (k y.1) y.2 hd, mul_zero]
      · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hx, zero_mul]
    rw [OracleAdv.run_query, loop, stopRed, ← loop, OracleAdv.run_bind,
      F.run_step pk sk t e L hk hc, PMF.bind_map]
    rcases hf : F.forgery pk t e with _ | f
    · simp only [OracleAdv.flagWhen, PMF.bind_map]
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (O (F.set (some (pk, sk)) t) e).support
      · refine mul_le_mul_right ?_ _
        have hb : ¬ F.bad (F.set (some (pk, sk)) t) e x := fun h =>
          F.forgery_of_bad pk sk t e x hx h hf
        have hxk := F.keep _ e x hx (pk, sk) (F.get_set _ _)
        have hx2 : F.set (some (pk, sk)) (F.set none x.2) = x.2 := by
          rw [F.set_set, ← hxk, F.set_get]
        have := ih x.1 (F.set none x.2) (F.logNext pk t L e x) (F.get_set _ _)
          (F.logNext_signed pk sk t e L hL hc x hx)
        rw [hx2] at this
        simpa [hb] using this
      · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hx, zero_mul, zero_mul]
    · obtain ⟨hv, hs⟩ := F.forgery_some pk t e f hf
      have hnot : ∀ σ', (f.1, σ') ∉ L := fun σ' h => hs (hL (f.1, σ') h)
      refine (toOuterMeasure_le_one _ _).trans (le_of_eq ?_)
      rw [eq_comm, PMF.toOuterMeasure_apply_eq_one_iff]
      intro y hy
      simp only [PMF.mem_support_bind_iff, OracleAdv.run_ret] at hy
      obtain ⟨x, -, hy⟩ := hy
      simp only [Function.comp_apply, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [F.logNext_forgery pk t e f L x hf, hv, hnot]

open Classical in
/-- **The key pair of the slot drawn at the start.** From a state with an empty slot, the
probability of a `bad` transition is the average over the key coins of that probability from the
state with the key pair of the coins in the slot. -/
theorem flag_lazy (B : OracleAdv D R Bool) (s₀ : σ) (h₀ : F.get s₀ = none) :
    (OracleAdv.run (OracleAdv.flagWhen F.bad O) B (s₀, false)).toOuterMeasure
        {y | y.2.2 = true} =
      ∑' kr, PMF.uniformFintype Sg.KR kr *
        (OracleAdv.run (OracleAdv.flagWhen F.bad O) B
          (F.set (some (Sg.keygen kr)) s₀, false)).toOuterMeasure {y | y.2.2 = true} := by
  have h := run_map_obs_eq_bind_run_set_of_trigger (PMF.uniformFintype Sg.KR)
    (OracleAdv.flagWhen F.bad O)
    (fun kr (s : σ × Bool) => (F.set (some (Sg.keygen kr)) s.1, s.2))
    Prod.snd (fun _ _ => rfl) (fun s => F.get s.1 = none) (fun s d => F.trig s.1 d)
    (fun s d hs hcs => by
      simp only [OracleAdv.flagWhen]
      rw [F.trig_draw s.1 d hs hcs, PMF.map_bind]
      simp only [F.bad_set])
    (fun k s d hs hcs => by
      simp only [OracleAdv.flagWhen]
      rw [F.set_comm _ s.1 d hs hcs, PMF.map_comp, PMF.map_comp]
      congr 1
      funext x
      have h1 : ¬ F.bad s.1 d x := fun h => hcs (F.trig_of_bad s.1 d x h)
      have h2 : ¬ F.bad (F.set (some (Sg.keygen k)) s.1) d
          (Prod.map id (F.set (some (Sg.keygen k))) x) :=
        fun h => hcs (F.trig_of_bad s.1 d _ ((F.bad_set _ _ _ _).1 h))
      simp [h1, h2])
    (fun s d hs hcs x hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact F.get_of_not_trig s.1 d hs hcs y hy)
    B (s₀, false) h₀
  have hm : ∀ s, (OracleAdv.run (OracleAdv.flagWhen F.bad O) B s).toOuterMeasure
      {y | y.2.2 = true} =
      ((OracleAdv.run (OracleAdv.flagWhen F.bad O) B s).map
        fun y => (y.1, y.2.2)).toOuterMeasure {z | z.2 = true} := fun s => by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hm, h, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun kr => ?_
  rw [hm]

open Classical in
/-- **A `bad` transition is a forgery.** From a state with an empty slot and no signed message,
the probability of a `bad` transition is at most the EUF-CMA advantage of the forger. -/
theorem flag_le_eufcma [DecidableEq M] (m₀ : M) (B : OracleAdv D R Bool) (s₀ : σ)
    (h₀ : F.get s₀ = none) :
    (OracleAdv.run (OracleAdv.flagWhen F.bad O) B (s₀, false)).toOuterMeasure
        {y | y.2.2 = true} ≤
      eufcmaAdvantage Sg.toSigScheme (toEUFAdversary fun pk => F.loop pk m₀ B s₀) := by
  rw [F.flag_lazy B s₀ h₀, eufcmaAdvantage_toEUFAdversary, eufDist, PMF.bind_apply]
  refine tsum_le_tsum fun kr => mul_le_mul_right ?_ _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact F.flag_le_forge _ _ m₀ B s₀ [] h₀ (by simp)

end ForgeSim

end CatCrypt.Crypto.Signatures
