/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCTransparent
public import CatCryptCore.Crypto.UCTransparentIndist

/-!
# Transfer of a bad event across a realization

The probability `prBad S bad Z` that the run of `Z` against `S` visits a bad state is the
acceptance probability of an environment against the system `S.withBad bad`, which outputs the
bad bit of its new state beside its output. A realization between the systems that output the
bad bits therefore transfers the bad event, with the bound at that environment.

A realization `Indist S T ε` alone does not transfer a bad event that reads the state: two
systems with equal views can have bad events of different probabilities. The hypothesis of
`prBad_le_of_indist` asks for the realization between the systems that expose the bad bit,
that is, for a bad event computable from the view.

## Main results

* `withBad S bad` — the system `S` that also outputs the bad bit of its new state.
* `flagStrat Z`, `flagEnv Z` — the strategy `Z` that also keeps the disjunction of the bad bits
  it observes, and the environment that outputs that flag.
* `prBad_eq_flagEnv` — `prBad S bad Z` is the acceptance probability of `flagEnv Z` against
  `withBad S bad`.
* `prBad_le_of_indist` — `prBad S bS Z ≤ prBad T bT Z + ε (ζ × Bool) (flagEnv Z)` when
  `withBad S bS` realizes `withBad T bT` with bound `ε`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {τ υ ζ E O : Type}

/-- The system `S` that outputs, beside its output, the bad bit of its new state. -/
noncomputable def withBad (S : Sys τ E O) (bad : τ → Bool) : Sys τ E (O × Bool) where
  init := S.init
  step t e := SPComp.map (fun p => (p.1, (p.2, bad p.1))) (S.step t e)

/-- The strategy `Z` that keeps, beside its state, the disjunction of the bad bits it observes,
started at `b`. -/
noncomputable def flagStrat (Z : Strat ζ E O) (b : Bool) : Strat (ζ × Bool) E (O × Bool) where
  rounds := Z.rounds
  init := (Z.init, b)
  next zb := SPComp.map (fun a => ((a.1, zb.2), a.2)) (Z.next zb.1)
  obs zb o := SPComp.map (fun z => (z, zb.2 || o.2)) (Z.obs zb.1 o.1)
  next_noFail _ :=
    CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (Z.next_noFail _) fun _ =>
      SPComp.pure_noFail _
  obs_noFail _ _ :=
    CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (Z.obs_noFail _ _) fun _ =>
      SPComp.pure_noFail _

/-- The environment `Z` with the strategy `flagStrat`, started at the bad bit `b`, whose
distinguisher outputs the flag. -/
noncomputable def flagEnv (Z : Env (Strat ζ E O) ζ) (b : Bool) :
    Env (Strat (ζ × Bool) E (O × Bool)) (ζ × Bool) where
  input := flagStrat Z.input b
  heap := Z.heap
  dist zb := SPComp.pure zb.2

/-- The run against `withBad S bad` with the flag kept by the strategy is the run against `S`
with the flag of `loop`. -/
theorem loop_withBad (S : Sys τ E O) (bad : τ → Bool) (Z : Strat ζ E O) (b₀ : Bool) {β : Type} :
    ∀ (n : ℕ) (z : ζ) (t : τ) (b : Bool) (K : ζ × τ × Bool → SPComp β),
      SPComp.bind (loop (withBad S bad) (fun _ => false) (flagStrat Z b₀) n ((z, b), t, false))
          (fun c => K (c.1.1, c.2.1, c.1.2)) =
        SPComp.bind (loop S bad Z n (z, t, b)) K := by
  intro n
  induction n with
  | zero => intro z t b K; simp [loop, SPComp.pure_bind]
  | succ n ih =>
    intro z t b K
    have hs : ∀ t e, (withBad S bad).step t e =
        SPComp.map (fun p => (p.1, (p.2, bad p.1))) (S.step t e) := fun _ _ => rfl
    have hn : ∀ zb, (flagStrat Z b₀).next zb =
        SPComp.map (fun a => ((a.1, zb.2), a.2)) (Z.next zb.1) := fun _ => rfl
    have ho : ∀ zb o, (flagStrat Z b₀).obs zb o =
        SPComp.map (fun z => (z, zb.2 || o.2)) (Z.obs zb.1 o.1) := fun _ _ => rfl
    simp only [loop, hs, hn, ho, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, Bool.or_false]
    congr 1; funext a; congr 1; funext p; congr 1; funext z'
    exact ih _ _ _ _

/-- **The bad event as an acceptance probability.** When the initial state is good,
`prBad S bad Z` is the probability that `flagEnv Z false` accepts against `withBad S bad`. -/
theorem prBad_eq_flagEnv (S : Sys τ E O) (bad : τ → Bool) (hinit : bad S.init = false)
    (Z : Env (Strat ζ E O) ζ) :
    prBad S bad Z = prTrue (SPComp.bind (view (withBad S bad) (flagEnv Z false).input)
      (flagEnv Z false).dist) Z.heap := by
  unfold prBad run view
  rw [hinit, ← loop_withBad S bad Z.input false _ _ _ _ fun c => SPComp.pure c.2.2]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- **Transfer of a bad event.** If the systems that output the bad bits realize each other with
bound `ε`, the bad event of `S` has probability at most that of `T` plus the bound at
`flagEnv Z false`. -/
theorem prBad_le_of_indist (S : Sys τ E O) (T : Sys υ E O) (bS : τ → Bool) (bT : υ → Bool)
    (hS : bS S.init = false) (hT : bT T.init = false)
    {ε : (ζ : Type) → Env (Strat ζ E (O × Bool)) ζ → ℝ≥0∞}
    (h : Indist (withBad S bS) (withBad T bT) ε) (Z : Env (Strat ζ E O) ζ) :
    prBad S bS Z ≤ prBad T bT Z + ε (ζ × Bool) (flagEnv Z false) := by
  rw [prBad_eq_flagEnv S bS hS, prBad_eq_flagEnv T bT hT]
  have hg : absDiff
      (prTrue (SPComp.bind (view (withBad S bS) (flagEnv Z false).input)
        (flagEnv Z false).dist) Z.heap)
      (prTrue (SPComp.bind (view (withBad T bT) (flagEnv Z false).input)
        (flagEnv Z false).dist) Z.heap) ≤ ε (ζ × Bool) (flagEnv Z false) :=
    h (ζ × Bool) (flagEnv Z false)
  grind only [le_add_of_absDiff_le]

end CatCrypt.Crypto.SquirrelLogic
