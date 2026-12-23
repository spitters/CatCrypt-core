/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Squirrel.CryptoRule.RuleTimed
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reduction of the `cca1` oracle protocol

The reduction `(P.ccaOProt …).reduction Z` of an environment `Z` against the protocol over the
IND-CCA1 oracle, its costed form `OProt.reduction.timed` and its time, as the instance at `cca1`
of the time theorem `SimProto.reduction_timeBound` of the generic crypto rule. No module imports
this file.

## Main results

* `ccaOProt_reduction_timeBound` — the time of the costed reduction against `ccaOProt`, given
  the call bound `q` of `isQueryBound_ccaReduction` and bounds on the costs of the environment's
  steps and of the cost companion of the steps of `ccaOProt`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCTransparent

open CatCrypt.Crypto.OracleAdv.Timed in
/-- **Running time of the reduction of `cca1`.** Under the call bound `q` of
`isQueryBound_ccaReduction`, if the distinguisher of `Z` costs at most `cd`, the steps `next` and
`obs` of `Z` at most `cn` and `co`, and the cost companion `stepCost` of the steps of
`P.ccaOProt …` at most `cs`, then the costed reduction takes
`1 + Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6)` steps: per activation of `Z`,
the time of its steps, one step of the oracle protocol (the valuation and at most `q` oracle
calls) and the constant `12`. -/
theorem ccaOProt_reduction_timeBound {N : NameSig} {F : FunSig N} {A : ActSig}
    [DecidableEq F.Fn] [DecidableEq F.Hs] {PK : Type} (P : SqProto N F A) (d : CCASpot N F)
    (a₀ : A.Act) (i₀ : A.Ix a₀) (m m' : STm N F Empty) (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) (q : ℕ)
    (hq : ∀ a i, d.qCount (P.cond a i) + d.qCount (P.out a i) + d.qCount m +
      d.qCount m' + 1 ≤ q) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (distCost nextCost : ζ → ℕ)
    (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co) :
    StepTimeBound
      (OProt.reduction.timed (P.ccaOProt d a₀ i₀ m m' pkMsg decMsg) Z distCost nextCost stepCost
        obsCost)
      (1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6))) := by
  refine (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).reduction_timeBound q (fun a i => ?_) Z distCost
    nextCost stepCost obsCost hd hn hs ho
  have hc := d.calls_simT (A := A) pkMsg decMsg (P.cond a i)
  have hqa := hq a i
  simp only [SqProto.ccaSim]
  split
  · have h1 := d.calls_simT (A := A) pkMsg decMsg m
    have h2 := d.calls_simT (A := A) pkMsg decMsg m'
    change (d.simT pkMsg decMsg (P.cond a i)).calls +
      ((∑ j : Fin 2, (![d.simT pkMsg decMsg m, d.simT pkMsg decMsg m'] j).calls) + 1) ≤ q
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · have hout := d.calls_simT (A := A) pkMsg decMsg (P.out a i)
    omega

end CatCrypt.Crypto.SquirrelLogic
