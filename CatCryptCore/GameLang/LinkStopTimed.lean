/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkStop
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of an adversary of a sum to its left game

The costed form of `sumRedRight`, the adversary of the left game of a sum that draws the key of
the right game and answers its queries itself (`sumSimRight`), derived by the existing tactic
inside `time_cert_try`. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

time_cert_try derive_reduction sumRedRight

end CatCrypt.GameLang
