/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleAdversaryTimed
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.ForMathlib.PMFUniform
import CatCryptCore.Tactics.DeriveTimed

/-!
# The snPRF-ODH game and the oracle game with the public values as oracles

* `SnQuery`, `OdhAns`, `SnPrfOdhAdversary`, `snPrfOdhOracle`, `snPrfOdhGame`,
  `snPrfOdhAdvantage` — the snPRF-ODH game.
* `OdhQuery`, `odhOracle`, `odhGame` — the oracle game with the public values as oracles.
* `snPrfOdhRed` — the reduction; `run_odhOracle` — running against `odhOracle` is running the
  reduction against `snPrfOdhOracle`; `advantage_odhGame` — the advantage between the oracle
  games is the snPRF-ODH advantage of the reduction.
* `snPrfOdhRed.timed`, `snPrfOdhRed.erase_timed` — the costed reduction of `derive_timed` and
  its erasure; `snPrfOdhRed.timeBound_timed` — a costed adversary of time `T` is run in time
  `5 * T + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## The snPRF-ODH game -/

/-- Queries of the snPRF-ODH game: the challenge at a label and the oracle `ODHu` at a group
element and a label. -/
inductive SnQuery (P M : Type)
  /-- The challenge at the label `x`. -/
  | chal (x : M)
  /-- The oracle `ODHu` at `(S, x)`. -/
  | odhU (S : P) (x : M)

/-- Answers of the PRF-ODH games: a group element, a key, or a refusal. -/
inductive OdhAns (P K : Type)
  /-- A group element. -/
  | pt (p : P)
  /-- A key. -/
  | key (k : K)
  /-- A refused query. -/
  | refused

/-- An snPRF-ODH adversary: on the public values `g^u` and `g^v`, an oracle adversary of the
challenge and `ODHu`. -/
abbrev SnPrfOdhAdversary (P M K : Type) := P → P → OracleAdv (SnQuery P M) (OdhAns P K) Bool

section Game

variable {X P M K : Type}

/-- The oracle of the snPRF-ODH game with challenge bit `b`, exponents `κ.1` and random key
`κ.2`. The state is the challenge label, once asked, and whether `ODHu` has answered. The
challenge is answered once; `ODHu` is answered once, after the challenge, at
`(S, x) ≠ (g^v, x*)`. -/
noncomputable def snPrfOdhOracle [DecidableEq P] [DecidableEq M] (pub : X → P)
    (odh : X → P → M → K) (b : Bool) (κ : (X × X) × K) :
    Option M × Bool → SnQuery P M → PMF (OdhAns P K × (Option M × Bool))
  | (none, t), .chal x =>
    PMF.pure (.key (if b then odh κ.1.1 (pub κ.1.2) x else κ.2), (some x, t))
  | (some x', t), .chal _ => PMF.pure (.refused, (some x', t))
  | (none, t), .odhU _ _ => PMF.pure (.refused, (none, t))
  | (some x', false), .odhU S x =>
    if S = pub κ.1.2 ∧ x = x' then PMF.pure (.refused, (some x', false))
    else PMF.pure (.key (odh κ.1.1 S x), (some x', true))
  | (some x', true), .odhU _ _ => PMF.pure (.refused, (some x', true))

variable [Fintype X] [Nonempty X] [Fintype K] [Nonempty K] [DecidableEq P] [DecidableEq M]

/-- **The snPRF-ODH experiment** with challenge bit `b`: uniform exponents `u`, `v` and a
uniform key, and the adversary on `(g^u, g^v)` against `snPrfOdhOracle`. -/
noncomputable def snPrfOdhGame (pub : X → P) (odh : X → P → M → K)
    (A : SnPrfOdhAdversary P M K) (b : Bool) : PMF Bool :=
  (PMF.uniformFintype ((X × X) × K)).bind fun κ =>
    (OracleAdv.run (snPrfOdhOracle pub odh b κ) (A (pub κ.1.1) (pub κ.1.2)) (none, false)).map
      Prod.fst

/-- The snPRF-ODH advantage: the distance between the two challenge bits. -/
noncomputable def snPrfOdhAdvantage (pub : X → P) (odh : X → P → M → K)
    (A : SnPrfOdhAdversary P M K) : ℝ≥0∞ :=
  Advantage (liftPMF (snPrfOdhGame pub odh A true)) (liftPMF (snPrfOdhGame pub odh A false))

end Game

/-! ## The oracle game and the reduction -/

/-- Queries of the oracle game: the public values `g^u`, `g^v`, the challenge and `ODHu`. -/
inductive OdhQuery (P M : Type)
  /-- The public value `g^u`. -/
  | gu
  /-- The public value `g^v`. -/
  | gv
  /-- The challenge at the label `x`. -/
  | chal (x : M)
  /-- The oracle `ODHu` at `(S, x)`. -/
  | odhU (S : P) (x : M)

section Red

variable {X P M K : Type}

/-- **The reduction to snPRF-ODH.** On the public values `pu`, `pv`, it runs `B`, answering
`gu` and `gv` by `pu` and `pv` and forwarding the challenge and `ODHu`. -/
def snPrfOdhRed (pu pv : P) :
    OracleAdv (OdhQuery P M) (OdhAns P K) Bool → OracleAdv (SnQuery P M) (OdhAns P K) Bool
  | .ret x => .ret x
  | .rand p k => .rand p fun y => snPrfOdhRed pu pv (k y)
  | .query .gu k => snPrfOdhRed pu pv (k (.pt pu))
  | .query .gv k => snPrfOdhRed pu pv (k (.pt pv))
  | .query (.chal x) k => .query (.chal x) fun a => snPrfOdhRed pu pv (k a)
  | .query (.odhU S x) k => .query (.odhU S x) fun a => snPrfOdhRed pu pv (k a)

/-- The oracle of the oracle game: `gu` and `gv` answer the public values, the challenge and
`ODHu` answer as in the snPRF-ODH game. -/
noncomputable def odhOracle [DecidableEq P] [DecidableEq M] (pub : X → P)
    (odh : X → P → M → K) (b : Bool) (κ : (X × X) × K) :
    Option M × Bool → OdhQuery P M → PMF (OdhAns P K × (Option M × Bool))
  | s, .gu => PMF.pure (.pt (pub κ.1.1), s)
  | s, .gv => PMF.pure (.pt (pub κ.1.2), s)
  | s, .chal x => snPrfOdhOracle pub odh b κ s (.chal x)
  | s, .odhU S x => snPrfOdhOracle pub odh b κ s (.odhU S x)

/-- Running against `odhOracle` is running the reduction on the public values against
`snPrfOdhOracle`. -/
theorem run_odhOracle [DecidableEq P] [DecidableEq M] (pub : X → P) (odh : X → P → M → K)
    (b : Bool) (κ : (X × X) × K) (B : OracleAdv (OdhQuery P M) (OdhAns P K) Bool)
    (s : Option M × Bool) :
    OracleAdv.run (odhOracle pub odh b κ) B s =
      OracleAdv.run (snPrfOdhOracle pub odh b κ) (snPrfOdhRed (pub κ.1.1) (pub κ.1.2) B) s := by
  induction B generalizing s with
  | ret x => rfl
  | rand p k ih => simp only [snPrfOdhRed, OracleAdv.run_rand, ih]
  | query d k ih =>
    cases d with
    | gu => simp [snPrfOdhRed, odhOracle, ih]
    | gv => simp [snPrfOdhRed, odhOracle, ih]
    | chal x => simp only [snPrfOdhRed, odhOracle, OracleAdv.run_query, ih]
    | odhU S x => simp only [snPrfOdhRed, odhOracle, OracleAdv.run_query, ih]

variable [Fintype X] [Nonempty X] [Fintype K] [Nonempty K] [DecidableEq P] [DecidableEq M]

/-- **The oracle game** with challenge bit `b`: uniform exponents and key, and the oracle
`odhOracle` from the state before the challenge. -/
noncomputable def odhGame (pub : X → P) (odh : X → P → M → K) (b : Bool) :
    KeyedGame (OdhQuery P M) (OdhAns P K) where
  Key := (X × X) × K
  State := Option M × Bool
  keyDist := PMF.uniformFintype ((X × X) × K)
  oracle := odhOracle pub odh b
  init := (none, false)

/-- **The oracle game is snPRF-ODH.** The advantage of an oracle adversary `B` between the
oracle games is the snPRF-ODH advantage of `snPrfOdhRed` of `B`. -/
theorem advantage_odhGame (pub : X → P) (odh : X → P → M → K)
    (B : OracleAdv (OdhQuery P M) (OdhAns P K) Bool) :
    KeyedGame.advantage (odhGame pub odh true) (odhGame pub odh false) B =
      snPrfOdhAdvantage pub odh (fun pu pv => snPrfOdhRed pu pv B) := by
  have hacc : ∀ b, KeyedGame.accept (odhGame pub odh b) B =
      snPrfOdhGame pub odh (fun pu pv => snPrfOdhRed pu pv B) b true := by
    intro b
    simp only [KeyedGame.accept, odhGame, snPrfOdhGame, run_odhOracle]
  simp only [KeyedGame.advantage, snPrfOdhAdvantage, Advantage, prTrue_liftPMF, hacc, absDiff]

end Red

/-! ## Running time of the reduction -/

section Timed

open OracleAdv.Timed

derive_timed snPrfOdhRed

/-- **Time of the reduction to snPRF-ODH.** A costed adversary of time `T` is run by the costed
reduction in time at most `5 * T + 1`: each node of the adversary costs at most five units, its
own and the answer of `gu`, `gv` or the forwarding of a query. -/
theorem snPrfOdhRed.timeBound_timed {P M K : Type} (pu pv : P) :
    ∀ (Bt : OracleAdv.Timed (OdhQuery P M) (OdhAns P K) Bool) {T : ℕ}, Bt.TimeBound T →
      StepTimeBound (snPrfOdhRed.timed pu pv Bt) (5 * T + 1) := by
  intro Bt
  induction Bt with
  | ret a =>
    intro T _
    rw [snPrfOdhRed.timed.eq_1]
    exact ⟨by dsimp only; omega, trivial⟩
  | rand p c k ih =>
    intro T hT
    rw [snPrfOdhRed.timed.eq_1]
    dsimp only
    obtain ⟨h1, h2⟩ := hT
    refine ⟨by omega, by omega, fun y => ?_⟩
    have hc := (h2 y).1
    have hs := ih y (h2 y).2
    have hs1 := hs.1
    dsimp only
    exact ⟨by omega, hs.2.mono (by omega)⟩
  | query d c k ih =>
    intro T hT
    rw [snPrfOdhRed.timed.eq_1]
    obtain ⟨h1, h2⟩ := hT
    cases d with
    | gu =>
      have hc := (h2 (.pt pu)).1
      have hs := ih (.pt pu) (h2 (.pt pu)).2
      have hs1 := hs.1
      dsimp only [delay]
      exact ⟨by omega, hs.2.mono (by omega)⟩
    | gv =>
      have hc := (h2 (.pt pv)).1
      have hs := ih (.pt pv) (h2 (.pt pv)).2
      have hs1 := hs.1
      dsimp only [delay]
      exact ⟨by omega, hs.2.mono (by omega)⟩
    | chal x =>
      dsimp only [delay]
      refine ⟨by omega, by omega, fun a => ?_⟩
      have hc := (h2 a).1
      have hs := ih a (h2 a).2
      have hs1 := hs.1
      dsimp only
      exact ⟨by omega, hs.2.mono (by omega)⟩
    | odhU S x =>
      dsimp only [delay]
      refine ⟨by omega, by omega, fun a => ?_⟩
      have hc := (h2 a).1
      have hs := ih a (h2 a).2
      have hs1 := hs.1
      dsimp only
      exact ⟨by omega, hs.2.mono (by omega)⟩

end Timed

end CatCrypt.Crypto.SquirrelLogic
