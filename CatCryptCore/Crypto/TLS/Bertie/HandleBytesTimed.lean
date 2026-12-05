/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleBytes
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reductions of the Bertie key-schedule corollary

The costed forms of the renamings `nameL` and `nameLG` of `HandleHub.lean`, which turn an
adversary against the hub game into one against the key-schedule game, of the encoding `secL`
of the read query, and of the layer `pubL` and the reduction
`bytesRed` of `HandleBytes.lean`, derived by `derive_reduction`. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. The certificates of `OProt.impl` and
`OProt.simRed` come from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie.HandleHub

time_cert_try derive_reduction nameL

time_cert_try derive_reduction nameLG

time_cert_try derive_reduction secL

end CatCrypt.Crypto.TLS.Bertie.HandleHub

namespace CatCrypt.Crypto.TLS.Bertie.HandleBytes

time_cert_try derive_reduction pubL

time_cert_try derive_reduction bytesRed

end CatCrypt.Crypto.TLS.Bertie.HandleBytes
