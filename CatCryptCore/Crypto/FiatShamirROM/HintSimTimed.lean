/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.HintSim
public import CatCryptCore.Crypto.FiatShamirROM.Timed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the hinted reductions

The costed forms of `hintDist` and `hintExtractReduction`, the hint-HVZK distinguisher and the
relation reduction of the hinted simulated game. Each derivation is wrapped in `time_cert_try`,
so that a derivation the existing tactic does not complete is recorded as a time-certificate
exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

time_cert_try derive_reduction hintDist

time_cert_try derive_reduction hintExtractReduction

end CatCrypt.Crypto.FiatShamirROM
