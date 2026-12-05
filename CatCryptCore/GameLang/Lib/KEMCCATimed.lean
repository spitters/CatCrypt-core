/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.KEMCCA
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveTimeBound
/-!
# Time certificates of the reductions of the KEM-CCA game of the library

The costed forms of the reductions of `ind_cca2(Encap)`: `kemChalImpl`, one query of the
simulation of the hybrid oracle with the challenge embedded in one slot, and `kemChalRun`, the
program of the reduction at a slot to the IND-CCA game of the KEM, derived by the existing
tactic. Each derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not
complete is recorded as a time-certificate exception and adds no declaration. No module imports
this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction kemChalImpl
time_cert_try derive_time_bound kemChalImpl
time_cert_try derive_reduction kemChalRun
time_cert_try derive_reduction kemChalRed
time_cert_try derive_reduction kemHybRed

end CatCrypt.GameLang.Lib
