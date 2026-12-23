/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.NMDHComp
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DeriveReductionPMF
import CatCryptCore.Tactics.StdCosts

/-!
# Time certificates of the reductions of the CV2EC compromise bounds

The costed forms of `nmcCdhRed` and `nmcGdhRed`, the reductions of CV2EC Theorem 3 and of the
Sec. IV-D GapDH bound. Each draws its two key tables by the key generation of the group, a
sequence `SPComp.seqVec` of samples of the field `keygen` of its binder, and then calls the
computation `nmcOutK`, the lift of the sampling program that runs the simulator against the
replicated adversary, derived by `derive_reduction` through `derivePMF` as a certified callee.
The derivations are wrapped in `time_cert_try`, so that a derivation the tactic does not complete
is recorded as a time-certificate exception and adds no declaration. No module imports this one.

## Main definitions

* `nmcOutK.timed`, `nmcOutK.tree.timed`: the costed forms of the simulator's output.
* `nmcCdhRed.tree.timed`, `nmcGdhRed.tree.timed`: the costed forms of the reductions, with
  their erasure theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib.NMDH

time_cert_try derive_reduction nmcOutK

time_cert_try derive_reduction nmcCdhRed

time_cert_try derive_reduction nmcGdhRed

end CatCrypt.GameLang.Lib.NMDH
