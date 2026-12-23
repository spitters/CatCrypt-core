/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.PRF
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of the PRF equivalence

The costed form of `prfRawAdv`, the adversary of the PRF game that runs an adversary of the raw
interface of the PRF equivalence with each raw query asked as its query `prfDec` and each answer
read as the value of its encoding (an instance of `OracleAdv.mapQueryAnswer`), derived by the
existing tactic. The derivation is wrapped in `time_cert_try`, so that a derivation the tactic
does not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

time_cert_try derive_reduction prfRawAdv

end CatCrypt.Crypto.SquirrelLogic
