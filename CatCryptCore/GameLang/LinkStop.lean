/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleStop
public import CatCryptCore.GameLang.Pass.CollOver

/-!
# Hops by linking: the stop form and the idealisation of one summand

A hop of a protocol `R` over a keyed game `K` is one application of `KeyedGame.advantage_over`:
the advantage between `K₀.over R` and `K₁.over R` is that of the reduction `R.simRed B`. This
module adds two forms of that hop.

The stop form judges the final protocol state as well as the output of the adversary: the
judge `stopJudge stopU judgeU` outputs a fair coin at a stopped protocol state (a bad event, a
gate) and `judgeU` of the output and the protocol state otherwise. The acceptance of `K.over R`
under this judge is the acceptance in `K` of `OracleAdv.stopReduction`
(`Crypto/OracleStop.lean`), so a hop over a protocol whose adversary may be stopped is still one
reduction.

The idealisation of one summand: over the sum `K₁.sum K₂` of two keyed games, the advantage
between `(K₁.sum K₂).over R` and `(K₁.sum K₂').over R` is that of the pair `K₂`/`K₂'` at
`sumRed K₁ (R.simRed B)`, and the advantage between `(K₁.sum K₂).over R` and
`(K₁'.sum K₂).over R` is that of the pair `K₁`/`K₁'` at `sumRedRight K₂ (R.simRed B)`, where
`sumRedRight` draws the key of the right game and answers its queries itself (the mirror of
`sumRed`).

## Main definitions

* `KeyedGame.acceptJudge`, `KeyedGame.stopJudge` — the acceptance of a keyed game under a judge
  of the output and the final oracle state, and the judge with a coin at a stopped protocol
  state
* `sumSimRight`, `sumRedRight` — the adversary of the left game of a sum

## Main results

* `KeyedGame.acceptJudge_over_stop`, `KeyedGame.advantage_over_stop` — the stop form of
  `accept_over` and `advantage_over`
* `KeyedGame.accept_sum_left`, `KeyedGame.advantage_sum_left`, `KeyedGame.realizes_sum_left` —
  the left summand idealised
* `KeyedGame.advantage_over_sum_right`, `KeyedGame.advantage_over_sum_left` — a protocol over a
  sum with one summand replaced
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## The stop form of a hop over a protocol -/

section Stop

variable {υ Q A Q' A' α : Type}

/-- The acceptance probability of the adversary `B` in the keyed game `G` under the judge
`judge` of the output and the final oracle state. -/
noncomputable def _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.acceptJudge
    (G : KeyedGame Q A) (judge : α × G.State → PMF Bool) (B : OracleAdv Q A α) : ℝ≥0∞ :=
  (G.keyDist.bind fun k => (OracleAdv.run (G.oracle k) B G.init).bind judge) true

/-- The judge with a stop: a fair coin when the protocol state is stopped (`stopU`), and
`judgeU` of the output and the protocol state otherwise; the state of the game underneath is
not read. -/
noncomputable def _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.stopJudge {S : Type}
    (stopU : υ → Bool) (judgeU : α × υ → PMF Bool) (x : α × (υ × S)) : PMF Bool :=
  if stopU x.2.1 then PMF.uniformFintype Bool else judgeU (x.1, x.2.1)

/-- **The stop form of `accept_over`.** The acceptance of `B` in `K.over R` under the judge with
a stop is the acceptance in `K` of the reduction that simulates `B` through `R` and outputs a
coin at a stopped protocol state. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.acceptJudge_over_stop
    (K : KeyedGame Q' A') (R : OProt υ Q A Q' A') (stopU : υ → Bool)
    (judgeU : α × υ → PMF Bool) (B : OracleAdv Q A α) :
    (K.over R).acceptJudge (KeyedGame.stopJudge stopU judgeU) B =
      K.accept (OracleAdv.stopReduction R.impl stopU judgeU B R.init) := by
  unfold KeyedGame.acceptJudge KeyedGame.accept
  congr 1
  refine congrArg _ (funext fun k => ?_)
  rw [OracleAdv.run_stopReduction_map_fst]
  rfl

/-- **The stop form of `advantage_over`.** The gap of the acceptances of `B` in `K₀.over R` and
`K₁.over R` under the judge with a stop is the advantage between `K₀` and `K₁` of the stop
reduction through `R`. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_over_stop
    (K₀ K₁ : KeyedGame Q' A') (R : OProt υ Q A Q' A') (stopU : υ → Bool)
    (judgeU : α × υ → PMF Bool) (B : OracleAdv Q A α) :
    absDiff ((K₀.over R).acceptJudge (KeyedGame.stopJudge stopU judgeU) B)
        ((K₁.over R).acceptJudge (KeyedGame.stopJudge stopU judgeU) B) =
      KeyedGame.advantage K₀ K₁ (OracleAdv.stopReduction R.impl stopU judgeU B R.init) := by
  rw [KeyedGame.acceptJudge_over_stop, KeyedGame.acceptJudge_over_stop]
  rfl

end Stop

/-! ## The left summand idealised -/

section SumLeft

variable {Q A Q' A' : Type}

/-- **The adversary of the left game of a sum** that runs `B` and answers its queries of the
right side by the oracle of `G` at the key `g`, from the state `s` of `G`. -/
noncomputable def sumSimRight {α : Type} (G : KeyedGame Q' A')
    (g : G.Key) : OracleAdv (Q ⊕ Q') (A ⊕ A') α → G.State → OracleAdv Q A α
  | .ret a, _ => .ret a
  | .rand p f, s => .rand p fun x => sumSimRight G g (f x) s
  | .query (.inl q) f, s => .query q fun a => sumSimRight G g (f (.inl a)) s
  | .query (.inr q) f, s => .rand (G.oracle g s q) fun r => sumSimRight G g (f (.inr r.1)) r.2

/-- **The reduction of an adversary of a sum** to the left game: draw the key of `G` and run
`sumSimRight` from the initial state of `G`. -/
noncomputable def sumRedRight {α : Type} (G : KeyedGame Q' A')
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) : OracleAdv Q A α :=
  .rand G.keyDist fun g => sumSimRight G g B G.init

/-- The run of an adversary against a sum is the run of its simulation against the left game. -/
theorem OracleAdv.run_sum_simRight {α : Type} (K : KeyedGame Q A) (G : KeyedGame Q' A')
    (k : K.Key) (g : G.Key) (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) :
    ∀ (s : K.State) (t : G.State),
      (OracleAdv.run ((K.sum G).oracle (k, g)) B (s, t)).map Prod.fst =
        (OracleAdv.run (K.oracle k) (sumSimRight G g B t) s).map Prod.fst := by
  induction B with
  | ret a => intro s t; simp [sumSimRight, OracleAdv.run_ret, PMF.pure_map]
  | rand p f ih =>
    intro s t
    simp only [sumSimRight, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x s t)
  | query d f ih =>
    intro s t
    cases d with
    | inl q =>
      simp only [sumSimRight, OracleAdv.run_query, PMF.map_bind, KeyedGame.sum, PMF.bind_map]
      exact congrArg _ (funext fun r => ih (.inl r.1) r.2 t)
    | inr q =>
      simp only [sumSimRight, OracleAdv.run_query, OracleAdv.run_rand, PMF.map_bind,
        KeyedGame.sum, PMF.bind_map]
      exact congrArg _ (funext fun r => ih (.inr r.1) s r.2)

/-- **The acceptance of a sum** is the acceptance of the reduction against the left game. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.accept_sum_left (K : KeyedGame Q A)
    (G : KeyedGame Q' A') (B : OracleAdv (Q ⊕ Q') (A ⊕ A') Bool) :
    (K.sum G).accept B = K.accept (sumRedRight G B) := by
  change ((K.keyDist.bind fun k => G.keyDist.map fun g => (k, g)).bind fun kg =>
      (OracleAdv.run ((K.sum G).oracle kg) B (K.init, G.init)).map Prod.fst) true =
    (K.keyDist.bind fun k => (OracleAdv.run (K.oracle k) (sumRedRight G B) K.init).map
      Prod.fst) true
  simp only [sumRedRight, OracleAdv.run_rand, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
  congr 2
  funext k
  congr 1
  funext g
  exact OracleAdv.run_sum_simRight K G k g B K.init G.init

/-- **The advantage against two sums** with the same right game is the advantage of the
reduction against the left games. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_sum_left
    (K₀ K₁ : KeyedGame Q A) (G : KeyedGame Q' A') (B : OracleAdv (Q ⊕ Q') (A ⊕ A') Bool) :
    KeyedGame.advantage (K₀.sum G) (K₁.sum G) B =
      KeyedGame.advantage K₀ K₁ (sumRedRight G B) := by
  simp only [KeyedGame.advantage, KeyedGame.accept_sum_left]

/-- **A realization of keyed games transfers to their sums with a keyed game on the right**,
with the bound at the reduction. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.realizes_sum_left
    {K₀ K₁ : KeyedGame Q A} (G : KeyedGame Q' A') {ε : OracleAdv Q A Bool → ℝ≥0∞}
    (h : (gameTheory Q A).Realizes K₀ K₁ ε) :
    (gameTheory (Q ⊕ Q') (A ⊕ A')).Realizes (K₀.sum G) (K₁.sum G)
      fun B => ε (sumRedRight G B) := fun B => by
  change KeyedGame.advantage (K₀.sum G) (K₁.sum G) B ≤ ε (sumRedRight G B)
  exact le_of_eq_of_le (KeyedGame.advantage_sum_left K₀ K₁ G B) (h _)

end SumLeft

/-! ## A protocol over a sum with one summand replaced -/

section OverSum

variable {υ Q A Q₁ A₁ Q₂ A₂ : Type}

/-- **A protocol over a sum, the right summand replaced.** The advantage of `B` between
`(K₁.sum K₂).over R` and `(K₁.sum K₂').over R` is the advantage between `K₂` and `K₂'` of the
reduction that simulates `B` through `R` and answers the queries of `K₁` itself. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_over_sum_right
    (K₁ : KeyedGame Q₁ A₁) (K₂ K₂' : KeyedGame Q₂ A₂) (R : OProt υ Q A (Q₁ ⊕ Q₂) (A₁ ⊕ A₂))
    (B : OracleAdv Q A Bool) :
    KeyedGame.advantage ((K₁.sum K₂).over R) ((K₁.sum K₂').over R) B =
      KeyedGame.advantage K₂ K₂' (sumRed K₁ (R.simRed B)) := by
  rw [KeyedGame.advantage_over, KeyedGame.advantage_sum]

/-- **A protocol over a sum, the left summand replaced.** The advantage of `B` between
`(K₁.sum K₂).over R` and `(K₁'.sum K₂).over R` is the advantage between `K₁` and `K₁'` of the
reduction that simulates `B` through `R` and answers the queries of `K₂` itself. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_over_sum_left
    (K₁ K₁' : KeyedGame Q₁ A₁) (K₂ : KeyedGame Q₂ A₂) (R : OProt υ Q A (Q₁ ⊕ Q₂) (A₁ ⊕ A₂))
    (B : OracleAdv Q A Bool) :
    KeyedGame.advantage ((K₁.sum K₂).over R) ((K₁'.sum K₂).over R) B =
      KeyedGame.advantage K₁ K₁' (sumRedRight K₂ (R.simRed B)) := by
  rw [KeyedGame.advantage_over, KeyedGame.advantage_sum_left]

end OverSum

end CatCrypt.GameLang
