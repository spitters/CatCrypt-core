/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCCA
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of the KEM IND-CCA equivalence

The costed form of `kemCcaRed`, the adversary of the KEM IND-CCA game of core that runs the cut
of an adversary of the keyed game `kccGame` with each query answered by `kccImpl`, derived by the
existing tactic. The derivation is wrapped in `time_cert_try`, so that a derivation the tactic
does not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

time_cert_try derive_reduction kemCcaRed

end CatCrypt.Crypto.SquirrelLogic
