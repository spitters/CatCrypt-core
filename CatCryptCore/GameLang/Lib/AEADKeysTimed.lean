/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADKeys
public import CatCryptCore.Crypto.UCRoundHybridTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveTimed
import CatCryptCore.Tactics.DeriveTimeBound
/-!
# Time certificates of the reductions of `int_ctxt`

The costed forms of `otcpaRed`, `cpaKeyRed` and `ctxtStage₂`, with the time theorem of `otcpaRed`,
derived over the costed session implementation of `UCRoundHybridTimed`. The costed forms of `ctxtOneRed`, the reduction of the single-key INT-CTXT game to one-time
INT-CTXT, and of `ctxtKeyRed`, that reduction at the session reduction of a key, derived by the
existing tactic. Each derivation is wrapped in `time_cert_try`, so that a derivation the tactic
does not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

derive_timed otcpaRed
derive_time_bound otcpaRed
derive_timed cpaKeyRed
derive_timed ctxtStage₂

time_cert_try derive_reduction ctxtOneRed

time_cert_try derive_reduction ctxtKeyRed

time_cert_try derive_time_bound cpaKeyRed

end CatCrypt.GameLang.Lib
