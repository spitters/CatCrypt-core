/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AKEMMU
public import CatCryptCore.GameLang.Lib.KEMCCATimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveTimeBound
/-!
# Time certificates of the reductions of the n-user Outsider-CCA game of an authenticated KEM

The costed forms of the reduction of the n-user Outsider-CCA games to the 2-user game:
`akemEnc` and `akemDecap`, an encapsulation and a decapsulation of a user, `akemImpl`, one query
of the simulation of the hybrid at `(u, v, i)`, and `akemRed`, the reduction. Each derivation is
wrapped in `time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction akemEnc
time_cert_try derive_reduction akemDecap
time_cert_try derive_reduction akemImpl
time_cert_try derive_reduction akemRed

end CatCrypt.GameLang.Lib
