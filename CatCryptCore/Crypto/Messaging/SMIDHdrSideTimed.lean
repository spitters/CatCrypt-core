/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDHdrSide
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the side-channel reduction of the immediate-decryption scheme with headers

The costed form of `acdIDSideRed`, the reduction of the identification bound of the header-aware
model to `sm_corrupt_game`. The derivation is wrapped in `time_cert_try`, so that a derivation the
existing tactic does not complete is recorded as a time-certificate exception and adds no
declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

time_cert_try derive_timed_structure CatCrypt.Crypto.Messaging.SMCorruptAdv

time_cert_try derive_reduction acdIDSideRed

end CatCrypt.Crypto.Messaging
