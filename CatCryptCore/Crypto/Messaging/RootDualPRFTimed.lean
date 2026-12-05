/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.RootDualPRF
public import CatCryptCore.Crypto.Messaging.SMCorruptTimed
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveTimed

/-!
# Time certificates of the dual-PRF reduction of the root hop

The costed forms of the tree `smRootPRFTreeOf` and the reduction `smcRootPRFRed` of
`CatCrypt.Crypto.Messaging.RootDualPRF`, by `derive_timed` and `derive_reduction`. Each
derivation is wrapped in `time_cert_try`, so that a derivation the existing tactic does not
complete is recorded as a time-certificate exception and adds no declaration. No module imports
this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

time_cert_try derive_timed smRootPRFTreeOf

time_cert_try derive_reduction smcRootPRFRed (adv := A)
end CatCrypt.Crypto.Messaging
