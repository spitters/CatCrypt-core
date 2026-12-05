/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.MACPrim
public import CatCryptCore.GameLang.Lib.MAC
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificates of the reductions of the MAC games with corruption

The costed forms of the reductions of the MAC games with corruption: the forger `macForger`, the
reduction `macRed`, the adversaries `macCheckAdv` and `macFlagAdv` against the tagging oracle with
checks, the relabelling `macRelabel` of an adversary of the replication and the reduction
`macLibRed`, derived by the existing tactic. Each derivation is wrapped in `time_cert_try`, so
that a derivation the tactic does not complete is recorded as a time-certificate exception and
adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.MacCma

time_cert_try derive_reduction macForger
time_cert_try derive_reduction macRed
time_cert_try derive_reduction macCheckAdv
time_cert_try derive_reduction macFlagAdv

end CatCrypt.Crypto.MacCma

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction macRelabel
time_cert_try derive_reduction macLibRed

end CatCrypt.GameLang.Lib
