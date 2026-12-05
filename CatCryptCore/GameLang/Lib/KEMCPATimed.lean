/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.KEMCPA
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of the KEM-CPA game of the library

The costed form of `kemRed`, the adversary of the IND-CPA game that runs an adversary of the
replication against the oracle answering its calls with the public key, the encapsulation and the
key it is given, derived by the existing tactic. The derivation is
wrapped in `time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction kemRed

end CatCrypt.GameLang.Lib
