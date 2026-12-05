/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordMultiLink
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reductions of the Bertie record link for `q` connections

The costed form of the reduction `bytesRedQ` of `RecordMultiLink.lean`, which runs the handle
form of the extracted operations with the monitor of transcript digests, derived by
`derive_reduction`; the lift `liftI` is derived in `RecordMultiTimed.lean`. The derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. The certificates of `OProt.impl` and
`OProt.simRed` come from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie.RecordMultiLink

time_cert_try derive_reduction bytesRedQ

end CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
