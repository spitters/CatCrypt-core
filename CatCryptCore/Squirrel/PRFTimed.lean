/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.PRF
public import CatCryptCore.Squirrel.CryptoRule.RuleTimed
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reduction of `prf`

The costed form of `prfRed`, the oracle adversary that runs an environment against the oracle
form of a protocol, by `derive_reduction`. No module imports this file.

## Main results

* `prfRed.timed`, `prfRed.erase_timed` — the costed form of `prfRed` and its erasure.
* `prfRed_timeBound` — the time of `prfRed`, given a bound on the calls of the instances of the
  PRF simulator, through `SimProto.reduction_timeBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

derive_reduction prfRed

open CatCrypt.Crypto.OracleAdv.Timed in
/-- **Running time of the reduction of `prf`.** If the condition and the output terms of every
instance of the PRF simulator `P.prfSim k enc` make at most `q` calls together, the distinguisher
of `Z` costs at most `cd`, the steps `next` and `obs` of `Z` at most `cn` and `co`, and the cost
companion `stepCost` of the steps of `P.toOProt k enc` at most `cs`, then the costed reduction
takes `6 + Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 7)` steps: the instance at the
PRF simulator of the time theorem `SimProto.reduction_timeBound` of the `crypto` rule. -/
theorem prfRed_timeBound {N : NameSig} {F : FunSig N} {A : ActSig} {R : Type}
    (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) (encCost : R → ℕ) (q : ℕ)
    (hq : ∀ a i, ((P.prfSim k enc).cond a i).calls + ((P.prfSim k enc).out a i).calls ≤ q)
    {ζ : Type} (Z : UCConcrete.Env (UCTransparent.Strat ζ (SqEv F A) (SqOut F)) ζ)
    (distCost nextCost : ζ → ℕ) (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co) :
    StepTimeBound (prfRed.timed P k enc encCost Z distCost nextCost stepCost obsCost)
      (5 + (1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6)))) :=
  stepTimeBound_delay
    ((P.prfSim k enc).reduction_timeBound q hq Z distCost nextCost stepCost obsCost hd hn hs ho)
end CatCrypt.Crypto.SquirrelLogic
