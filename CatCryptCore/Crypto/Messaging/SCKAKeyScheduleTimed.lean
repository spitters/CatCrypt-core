/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SCKAKeySchedule
public import CatCryptCore.Crypto.HybridArgumentTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the reductions of `CatCryptCore.Crypto.Messaging.SCKAKeySchedule`

The costed forms of the key-schedule reductions `ksFoldRed`, `ksSCKARed`, `ksRootRed` and `ksStepRed`. Each derivation is wrapped in `time_cert_try`, so that a derivation the existing tactic does
not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

time_cert_try derive_reduction ksFoldRed

time_cert_try derive_reduction ksSCKARed

time_cert_try derive_reduction ksRootRed

time_cert_try derive_reduction ksStepRed

end CatCrypt.Crypto.Messaging
