/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordLink
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reductions of the Bertie record link

The costed forms of the adversary transformations of `RecordLink.lean`: the reduction `readRedG`
that reads the keys of `CAT` and `SAT` after an adversary at the interface with reads, and the
record reduction `recRedG`, derived by `derive_reduction`. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. The certificates of `OProt.impl` and
`OProt.simRed` come from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie.RecordLink

time_cert_try derive_reduction readRedG

time_cert_try derive_reduction recRedG

end CatCrypt.Crypto.TLS.Bertie.RecordLink
