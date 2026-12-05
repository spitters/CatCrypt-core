/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordBound
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reductions of the Bertie record bound

The costed form of the reduction `recRed` of `RecordBound.lean`, which runs the record phase
after the key-schedule phase, derived by
`derive_reduction`. The derivation is wrapped in `time_cert_try`, so that a derivation the
tactic does not complete is recorded as a time-certificate exception and adds no declaration.
The certificate of `nameLG` is in `HandleBytesTimed.lean`.
The certificates of `OProt.impl` and `OProt.simRed` come from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie.RecordBound

time_cert_try derive_reduction recRed

end CatCrypt.Crypto.TLS.Bertie.RecordBound
