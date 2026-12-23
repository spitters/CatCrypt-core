/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.IntCtxtAD
public import CatCryptCore.Squirrel.IntCtxtTimed
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.UCConcreteTimed
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reduction of the INT-CTXT rule with associated data

The costed form of `SqProtoS.intCtxtAdRedFrom`, of which `SqProtoS.intCtxtAdRed` is the instance
at the initial states of the protocol over the oracle, by `derive_timed`, with its erasure
theorem, and its time. No module imports this file.

## Main results

* `SqProtoS.intCtxtAdRedFrom.timed`, `SqProtoS.intCtxtAdRedFrom.erase_timed` — the costed form
  of the reduction and its erasure.
* `intCtxtAdRedFrom_timeBound` — the reduction takes the draw of the names, the cost of the
  initial state and, per activation of the environment, the time of its steps, of a step of the
  protocol over the oracle and a constant.
* `SqProtoS.intCtxtAdRed.timed`, `SqProtoS.intCtxtAdRed.erase_timed`,
  `SqProtoS.intCtxtAdRed.timeBound_timed` — the same at the initial states.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto OracleAdv OracleAdv.Timed

derive_timed SqProtoS.intCtxtAdRedFrom

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the INT-CTXT reduction with associated data.** If the initial states cost
at most `cI`, the distinguisher of `Z` is charged one step, its steps `next` and `obs` cost at
most `cn` and `co`, the cost companion `stepCost` of the steps of the protocol over the oracle at
most `cs`, and the oracle program of each step runs in time `s`, then the costed reduction takes
`4 + cI + Z.input.rounds * (cn + cs + s + co + 12) + 7` steps. -/
theorem intCtxtAdRedFrom_timeBound {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}
    (P : SqProtoS N F A C) (d : AdSpot N F) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × SqProtoS.StoreBox F C))
    (initCost : NameVal N → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × (SqHist F A × SqProtoS.StoreBox F C) → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cI cn cs co s : ℕ} (hI : ∀ ν, initCost ν ≤ cI)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.oprotAd d (Classical.arbitrary _)).step t e)).TimeBound s) :
    StepTimeBound (SqProtoS.intCtxtAdRedFrom.timed P d Z init initCost nextCost stepCost obsCost)
      (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) := by
  have H := fun ν => OProt.reduce.timeBound_timed (P.oprotAd d (Classical.arbitrary _)) Z.input
    (fun _ => Core.SPComp.pure true) (fun _ => 1) nextCost stepCost obsCost (cd := 1)
    (fun _ => le_rfl) hn hs ho hP Z.input.rounds Z.input.init (init ν) Z.heap
  unfold SqProtoS.intCtxtAdRedFrom.timed
  refine stepTimeBound_delay_rand (D₀ := 0) _ _ _ _ (by omega) (fun ν => ?_) (fun ν => ?_)
  · have := (H ν).1
    have := hI ν
    omega
  · exact (H ν).mono (by have := hI ν; omega)

open CatCrypt.Crypto.UCTransparent in
/-- The costed form of `SqProtoS.intCtxtAdRed`: the costed form of `intCtxtAdRedFrom` at the
initial states of the protocol over the oracle. -/
noncomputable def SqProtoS.intCtxtAdRed.timed {N : NameSig} {F : FunSig N} {A : ActSig}
    {C : CellSig} (P : SqProtoS N F A C) (d : AdSpot N F) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (initCost : NameVal N → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A × SqProtoS.StoreBox F C → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) : ℕ × OracleAdv.Timed d.Q (SqIcAns F) Bool :=
  SqProtoS.intCtxtAdRedFrom.timed P d Z (fun ν => (P.oprotAd d (d.hide ν)).init) initCost
    nextCost stepCost obsCost

open CatCrypt.Crypto.UCTransparent in
/-- Erasure of the costed INT-CTXT reduction with associated data. -/
theorem SqProtoS.intCtxtAdRed.erase_timed {N : NameSig} {F : FunSig N} {A : ActSig}
    {C : CellSig} (P : SqProtoS N F A C) (d : AdSpot N F) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (initCost : NameVal N → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A × SqProtoS.StoreBox F C → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) :
    (SqProtoS.intCtxtAdRed.timed P d Z initCost nextCost stepCost obsCost).2.erase =
      P.intCtxtAdRed d Z :=
  SqProtoS.intCtxtAdRedFrom.erase_timed P d Z _ initCost nextCost stepCost obsCost

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the INT-CTXT reduction with associated data** `SqProtoS.intCtxtAdRed`: the
bound of `intCtxtAdRedFrom_timeBound` at the initial states of the protocol over the oracle. -/
theorem SqProtoS.intCtxtAdRed.timeBound_timed {N : NameSig} {F : FunSig N} {A : ActSig}
    {C : CellSig} (P : SqProtoS N F A C) (d : AdSpot N F) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (initCost : NameVal N → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A × SqProtoS.StoreBox F C → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cI cn cs co s : ℕ} (hI : ∀ ν, initCost ν ≤ cI)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.oprotAd d (Classical.arbitrary _)).step t e)).TimeBound s) :
    StepTimeBound (SqProtoS.intCtxtAdRed.timed P d Z initCost nextCost stepCost obsCost)
      (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) :=
  intCtxtAdRedFrom_timeBound P d Z _ initCost nextCost stepCost obsCost hI hn hs ho hP

end CatCrypt.Crypto.SquirrelLogic
