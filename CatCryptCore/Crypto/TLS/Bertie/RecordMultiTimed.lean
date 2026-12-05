/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordMulti
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the reductions of the Bertie record bound for `q` connections

The costed forms of the adversary transformations of `RecordMulti.lean`: the lift `liftQ` of a
key-schedule adversary to the interface with reads, the reduction `readRedQ` that reads the keys
of the `q` connections after the key phase, the record reduction `recRedQ` and the forwarding
`fwdI` of one connection, derived by `derive_reduction`. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. The certificates of `OProt.impl` and
`OProt.simRed` come from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie.RecordMulti

time_cert_try derive_reduction liftI

time_cert_try derive_reduction liftQ

time_cert_try derive_reduction readRedQ

time_cert_try derive_reduction recRedQ

time_cert_try derive_reduction fwdI

end CatCrypt.Crypto.TLS.Bertie.RecordMulti
