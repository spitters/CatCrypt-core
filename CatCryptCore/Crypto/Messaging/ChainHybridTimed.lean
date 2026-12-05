/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ChainHybrid
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DerivePMF
import CatCryptCore.Tactics.DeriveTimed

/-!
# Time certificates of the reductions of the chain hybrid

The costed forms of the simulators `chainFSImpl`, `chainPRFImpl`, `chainOneTimeImpl` and of the
reductions `chainFSRed`, `chainPRFRed`, `chainOneTimeRed` of
`CatCrypt.Crypto.Messaging.ChainHybrid`, by `derive_timed` and `derive_reduction`. Each
derivation is wrapped in `time_cert_try`, so that a derivation the existing tactic does not
complete is recorded as a time-certificate exception and adds no declaration. No module imports
this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

time_cert_try derive_timed chainFSImpl

time_cert_try derive_reduction chainFSRed (adv := A)

time_cert_try derive_timed chainPRFImpl

time_cert_try derive_reduction chainPRFRed (adv := A)

time_cert_try derive_timed chainOneTimeImpl

time_cert_try derive_reduction chainOneTimeRed (adv := A)

end CatCrypt.Crypto.Messaging
