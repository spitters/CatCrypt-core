/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SessionPackages
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveTimed

/-!
# Time certificates of the reductions of the session packages

The costed forms of the reductions `installRed` and `ckaAdvAt` of
`CatCrypt.Crypto.Messaging.SessionPackages`, by `derive_reduction`. Each derivation is wrapped in
`time_cert_try`, so that a derivation the existing tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

time_cert_try derive_reduction installRed (adv := B)

time_cert_try derive_reduction ckaAdvAt (adv := B)

end CatCrypt.Crypto.Messaging
