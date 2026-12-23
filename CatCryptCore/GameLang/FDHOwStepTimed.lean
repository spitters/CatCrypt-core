/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHOwStep
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of `ow(f)` from game 13

The costed form of `fdhOwRed`, the environment run against the protocol of the context of the
`crypto` step `ow(f)` of the FDH trace, derived by the existing tactic. The derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.

## Main results

* the costed form of `fdhOwRed` and its erasure and time theorems, when the tactic derives them.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

time_cert_try derive_reduction fdhOwRed

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
