/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Layer
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reduction of a hop of a key-derivation graph

The costed form of the reduction `hopRed` of `Layer.lean`, derived by `derive_reduction`. The
derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is
recorded as a time-certificate exception and adds no declaration. The certificate of the oracle
`OProt.impl` it calls comes from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

time_cert_try derive_reduction hopRed

end CatCrypt.Crypto.KeySchedule
