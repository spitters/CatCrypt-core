/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ITreeSem
public import CatCryptCore.GameLang.BridgeTest

/-!
# Witness of the adequacy of the tree semantics

The headline `Pkg.indist_treeSys` at the game `tbGame` of `BridgeTest`, with the parameter values
`tbRho` and the encoding `tbEnc`.

## Main results

* `Pkg.indist_treeSys_witness` — the game of `tbGame` and the system of its tree are
  indistinguishable at the bound `0`, below `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open CatCrypt.GameLang.BridgeTest
open scoped ENNReal

/-- **`Pkg.indist_treeSys` at `tbGame`, `tbRho` and `tbEnc`.** The game of `tbGame` and the system
of its tree from the initial seed and memory are indistinguishable at the bound `0`, which is
below `1`. -/
theorem Pkg.indist_treeSys_witness :
    Indist (tbGame.game tbRho tbEnc).sys
        (treeSys tbRho (tbGame.tree tbRho tbEnc (tbGame.treeInit, .idle)) tbGame.initMem)
        (fun _ _ => 0) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨Pkg.indist_treeSys tbRho tbEnc tbGame, zero_lt_one⟩

end CatCrypt.GameLang
