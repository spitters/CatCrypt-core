/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCPKINITDefer
public import CatCryptCore.Crypto.UCTransparentMultiTimed
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveSimulator
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Running time of the PKINIT simulator on the adversary port

The derivation of the time certificates of `pkinitSimProtA` and `pkinitSimA` of
`UCPKINITDefer.lean`, their costed forms by `derive_reduction`. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception. No module imports this file.

## Main results

* The costed forms `pkinitSimProtA.timed` and `pkinitSimA.timed`, when the derivations
  complete.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

time_cert_try derive_reduction pkinitSimProtA

time_cert_try derive_reduction pkinitSimA

end CatCrypt.Crypto.PKINIT
