/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.NMCDH
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of the `n x m` CDH game of the library

The costed form of `nmCdhRed`, the CDH adversary that rerandomises its challenge at every index,
runs an adversary of the replication against the ideal answers at the rerandomised public values,
logs the unblinded test arguments and outputs the logged argument at a uniform index, derived by
the existing tactic. The derivation is wrapped in `time_cert_try`, so that a derivation the tactic
does not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib.NMDH

time_cert_try derive_reduction nmCdhRed

end CatCrypt.GameLang.Lib.NMDH
