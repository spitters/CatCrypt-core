/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollOver
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of an adversary of a sum of keyed games

The costed form of `sumRed`, the adversary of the right game of a sum that draws the key of the
left game and answers its queries itself (`sumSimLeft`), derived by the existing tactic. The
derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is
recorded as a time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

time_cert_try derive_reduction sumRed

end CatCrypt.GameLang
