/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Crypto.UCPullbackTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength

/-!
# Running time of the environment reduction of `fa`

The costed form of `ctxEnv`, the environment transformer of the reduction of `fa`, by
`derive_reduction`. No module imports this file.

## Main results

* `ctxEnv.timed`, `ctxEnv.erase_timed` — the costed form of `ctxEnv` and its erasure.
* `ctxEnv_dist_le` — the costed distinguisher of `ctxEnv C Z` costs one step more than that of
  `Z`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

derive_reduction ctxEnv

open CatCrypt.Core CatCrypt.Crypto.UCTransparent in
/-- **Running time of the costed distinguisher of `ctxEnv`**: on the state `zs`, it costs at
most the cost of the distinguisher of `Z` on `zs.1` plus `1`. -/
theorem ctxEnv_dist_le {N : NameSig} {F : FunSig N} (C : STm N F Unit) {ζ : Type} {A : ActSig}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (dist : ζ → SPTree.Timed Bool) (distCost : ζ → ℕ) (zs : ζ × SqMsg F) {tD : ℕ}
    (hd : SPTree.Timed.stepTime (distCost zs.1, dist zs.1) ≤ tD) :
    SPTree.Timed.stepTime (ctxEnv.dist.tree.timed C Z dist distCost zs) ≤ tD + 1 := by
  obtain ⟨z, m⟩ := zs
  change SPTree.Timed.stepTime ((SPTree.Timed.ret z).bind fun x => (1 + distCost x, dist x))
    ≤ tD + 1
  simp only [SPTree.Timed.bind, SPTree.Timed.stepTime] at hd ⊢
  grind

end CatCrypt.Crypto.SquirrelLogic
