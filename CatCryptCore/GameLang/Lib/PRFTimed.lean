/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.PRF
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificate of the reduction of the PRF game of the library

The costed form of `prfRed`, the adversary of the PRF game that asks each call `hash(vs)` of an
adversary of the replication as the query `rfDec vs` and reads each answer as its encoding (an
instance of `OracleAdv.mapQueryAnswer`), derived by the existing tactic. The derivation is
wrapped in `time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction prfRed

end CatCrypt.GameLang.Lib
