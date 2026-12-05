/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.FSAEADOneTime
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DerivePMF
import CatCryptCore.Tactics.DeriveTimed

/-!
# Time certificates of the one-time encryption reduction

The costed forms of the simulator `fsCorrOneTimeImpl`, the reduction `fsCorrOneTimeRed` and the
distinguisher `oneTimeGuess` of `CatCrypt.Crypto.Messaging.FSAEADOneTime`, by `derive_timed` and
`derive_reduction`. Each derivation is wrapped in `time_cert_try`, so that a derivation the
existing tactic does not complete is recorded as a time-certificate exception and adds no
declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

time_cert_try derive_timed fsCorrOneTimeImpl

time_cert_try derive_reduction fsCorrOneTimeRed (adv := B)

time_cert_try derive_timed oneTimeGuess
end CatCrypt.Crypto.Messaging
