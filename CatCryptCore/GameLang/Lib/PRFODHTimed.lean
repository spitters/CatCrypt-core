/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.PRFODH
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificate of the reduction of the PRF-ODH equivalence

The costed form of `prfOdhRed`, the adversary of the oracle game `odhGame` that asks each call of
an adversary of the replication as its query and reads each answer as its encoding (an instance
of `OracleAdv.mapQueryAnswer`), derived by the existing tactic. The derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.

## Main results

* `prfOdhRed.timed` and its erasure and time theorems, when the derivation completes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction prfOdhRed

end CatCrypt.GameLang.Lib
