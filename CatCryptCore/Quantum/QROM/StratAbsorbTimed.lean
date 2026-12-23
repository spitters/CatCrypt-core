/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratAbsorb
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the absorbing environment

The costed mirror of `QStratAcc` and the costed form of `absorbAcc`, the environment that runs a signer program itself with a
routed query at its table of programmed points. The derivation is wrapped in `time_cert_try`,
so that a derivation the tactic does not complete is recorded as a time-certificate exception
and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.QROM

time_cert_try derive_timed_structure QStratAcc

time_cert_try derive_reduction absorbAcc

end CatCrypt.Quantum.QROM
