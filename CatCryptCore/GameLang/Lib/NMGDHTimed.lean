/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.NMGDH
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DerivePMF
public import CatCryptCore.Tactics.StdCosts

/-!
# Time certificate of the reduction of the `n x m` GDH game to GapDH

The costed form of `nmRed`, the GapDH adversary that rerandomises its challenge at the `n` and `m`
indices, runs an adversary of the replication against the ideal answers at the rerandomised public
values and outputs the first unblinded accepted test argument. Its body is `liftPMF` of a sampling
program, so `derive_timed` derives it by the rule of `CatCryptCore.Tactics.DerivePMF`: the two
rerandomisations are products of samples of the field `Rr.rer`, priced by its cost companion
`rerCost`, and the run of the adversary is priced by the costed step of the oracle. The derivation
is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib.NMDH

time_cert_try derive_timed nmRed

end CatCrypt.GameLang.Lib.NMDH
