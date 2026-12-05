/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.UC
public import CatCryptCore.Crypto.KeySchedule.TLSTimed
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the simulator maps of the key-schedule UC statement

The costed forms of `OProt.withSub`, `OProt.toSimulator` and `ksSimulator` of
`CatCrypt.Crypto.KeySchedule.UC`, derived by `derive_timed`. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. The certificates of `OProt.impl` and
`OProt.simRed` come from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

time_cert_try derive_timed OProt.withSub

time_cert_try derive_timed OProt.toSimulator

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.KeySchedule

time_cert_try derive_timed ksSimulator

end CatCrypt.Crypto.KeySchedule
