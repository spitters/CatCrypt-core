/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.CryptoRule.RuleTimed
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.OracleSimulation

/-!
# Running time of the reduction of `ddh`

The reduction `ddhRed P d ι Z` is `ddhOfOracle` of the reduction of `Z` against the oracle
protocol of the simulator `P.ddhSim d ι`. Its costed form on the triple `(x, y, z)` is the
costed reduction `OProt.reduction.timed` with every query of `g^a`, `g^b`, `g^(ab)` answered by
`x`, `y`, `z` at one unit (`OracleAdv.Timed.simulate`); its time is the time of
`SimProto.reduction_timeBound` plus one unit per query. No module imports this file.

## Main results

* `ddhRed.timed` — the costed reduction on a triple, an oracle adversary with no queries.
* `ddhRed.run_erase_timed` — its erasure, run against any oracle and lifted to a computation,
  is `ddhRed` on the triple.
* `ddhRed.timeBound_timed` — its time, under the call bound `q` of the simulator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.OracleAdv.Timed

variable {N : NameSig} {F : FunSig N} {A : ActSig} {W : Type}
  [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- The step of the costed reduction answering the query `v` at the triple `t`: one unit, and
the answer `ddhAns t v`. -/
def ddhAnsTimed (t : W × W × W) (s : Unit) (v : DHVar) :
    ℕ × OracleAdv.Timed Empty Empty (W × Unit) :=
  (1, .ret (ddhAns t v, s))

/-- **The costed reduction of `ddh`** on the triple `(x, y, z)`: the costed reduction of `Z`
against the oracle protocol of `P.ddhSim d ι`, with each query answered by `ddhAnsTimed`. -/
noncomputable def ddhRed.timed (P : SqProto N F A) (d : DHSpot N F) (ι : W → F.D) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (distCost nextCost : ζ → ℕ)
    (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) (x y z : W) : ℕ × OracleAdv.Timed Empty Empty (Bool × Unit) :=
  delay (OProt.reduction.timed (P.ddhSim d ι).oprot Z distCost nextCost stepCost obsCost).1
    (simulate (ddhAnsTimed (x, y, z))
      (OProt.reduction.timed (P.ddhSim d ι).oprot Z distCost nextCost stepCost obsCost).2 ())

/-- Answering every query `v` by `ddhAns t v` and running against any oracle gives the output of
the run against the stateless oracle of the triple `t`. -/
theorem run_simulate_ddhAns (t : W × W × W) {U : Type} (O' : U → Empty → PMF (Empty × U))
    (B : OracleAdv DHVar W Bool) (s : Unit) (u : U) :
    (OracleAdv.run O' (OracleAdv.simulate (fun s v => (ddhAnsTimed t s v).2.erase) B s) u).map
      (fun p => p.1.1) = (OracleAdv.run (ddhTripleOracle t) B ()).map Prod.fst := by
  induction B generalizing s u with
  | ret a => simp [OracleAdv.simulate, PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.run_rand, PMF.map_bind, ih]
  | query v k ih =>
    simp only [OracleAdv.simulate, OracleAdv.run_query, ddhTripleOracle, PMF.pure_bind]
    exact ih _ s u

/-- **Erasure of the costed reduction.** Run against any oracle and lifted to a computation,
the erasure of `ddhRed.timed` is `ddhRed` on the triple. -/
theorem ddhRed.run_erase_timed (P : SqProto N F A) (d : DHSpot N F) (ι : W → F.D) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (distCost nextCost : ζ → ℕ)
    (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) (x y z : W) {U : Type} (O' : U → Empty → PMF (Empty × U))
    (u : U) :
    liftPMF ((OracleAdv.run O'
        (ddhRed.timed P d ι Z distCost nextCost stepCost obsCost x y z).2.erase u).map
          fun p => p.1.1) = ddhRed P d ι Z x y z := by
  rw [ddhRed.timed, delay, erase_simulate, OProt.reduction.erase_timed, run_simulate_ddhAns]
  rfl

/-- **Time of the reduction of `ddh`.** If every instance of the simulator `P.ddhSim d ι` makes
at most `q` calls, the distinguisher of `Z` costs at most `cd`, the steps `next` and `obs` of `Z`
at most `cn` and `co`, and the cost companion `stepCost` of the steps of the oracle protocol at
most `cs`, then the costed reduction on any triple takes the time of
`SimProto.reduction_timeBound` and one unit for each of its at most `Z.input.rounds * q`
queries. -/
theorem ddhRed.timeBound_timed (P : SqProto N F A) (d : DHSpot N F) (ι : W → F.D) (q : ℕ)
    (hq : ∀ a i, ((P.ddhSim d ι).cond a i).calls + ((P.ddhSim d ι).out a i).calls ≤ q)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (distCost nextCost : ζ → ℕ) (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (x y z : W) :
    StepTimeBound (ddhRed.timed P d ι Z distCost nextCost stepCost obsCost x y z)
      (1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6)) +
        Z.input.rounds * q) := by
  have hR := (P.ddhSim d ι).reduction_timeBound q hq Z distCost nextCost stepCost obsCost hd hn
    hs ho
  have hQ : (OProt.reduction.timed (P.ddhSim d ι).oprot Z distCost nextCost stepCost
      obsCost).2.erase.IsQueryBound (Z.input.rounds * q) := by
    rw [OProt.reduction.erase_timed]
    exact (P.ddhSim d ι).isQueryBound_reduction q hq Z
  have hS := timeBound_simulate (ddhAnsTimed (x, y, z)) (t := 1)
    (fun _ _ => ⟨le_rfl, trivial⟩) hR.2 hQ ()
  have h := stepTimeBound_delay
    (c := (OProt.reduction.timed (P.ddhSim d ι).oprot Z distCost nextCost stepCost obsCost).1) hS
  exact h.mono (by have := hR.1; omega)

end CatCrypt.Crypto.SquirrelLogic
