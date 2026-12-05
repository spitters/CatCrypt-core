/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADKeysCorrupt
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificates of the reductions of `int_ctxt_corrupt`

The costed forms of `ctxtCorOneRed`, the reduction with corruption to one-time INT-CTXT, which
runs the adversary until its first encryption and continues it from the seal until its
corruption, and of `ctxtCorKeyRed`, that reduction at the session reduction of a key, derived by
the existing tactic. Each derivation is wrapped in `time_cert_try`, so that a derivation the
tactic does not complete is recorded as a time-certificate exception and adds no declaration. No
module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction ctxtCorOneRed

time_cert_try derive_reduction ctxtCorKeyRed

end CatCrypt.GameLang.Lib
