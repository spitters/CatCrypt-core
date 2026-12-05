/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.TLS
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Core.SPTreeTimed

/-!
# Running time of the reductions of the TLS 1.3 key schedule

The costed forms of the reduction of the hop of a source `srcRed` of `Node.lean` and of the
collision finders `tlsXtrAdv`, `tlsXpdAdv` of `TLS.lean`, derived by `derive_reduction`. Each
derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is
recorded as a time-certificate exception and adds no declaration. The certificate of the oracle
`OProt.impl` they call comes from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

time_cert_try derive_reduction srcRed

time_cert_try derive_reduction tlsXtrAdv

time_cert_try derive_reduction tlsXpdAdv

end CatCrypt.Crypto.KeySchedule
