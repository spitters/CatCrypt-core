/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.OutputFresh
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reduction of the freshness bound of the output keys

The costed form of the reduction `freshRed` of `OutputFresh.lean`, which runs an adversary of the
key-schedule game against the key package of one name with the other components simulated,
derived by `derive_reduction`. The derivation is wrapped in `time_cert_try`, so that a derivation
the tactic does not complete is recorded as a time-certificate exception and adds no
declaration. The certificates of `OProt.impl` and `OProt.simRed` come from
`CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

time_cert_try derive_reduction freshRed

end CatCrypt.Crypto.KeySchedule
