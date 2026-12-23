/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.KEMKEQuantum
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the composed reduction of the quantum key-exchange corollary

The reduction `kemkeQuantumRed` of the bound of `KEMKE.kemke_real_or_random_quantum`: the
reduction `kemCpaRed` of session `i`, run on the reduction against `kemSim` of the behavioral
environment of the quantum environment `Z`. The derivation of its costed form by the existing
tactic is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is
recorded as a time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {m : ℕ} {V Rc K PK SK C : Type} [Fintype V] [Nonempty V] [Fintype Rc] [Nonempty Rc]
  [Fintype K] [Nonempty K] [AddGroup K]

/-- The reduction of session `i` in the bound of `kemke_real_or_random_quantum`, as a function of
the quantum environment `Z`. -/
noncomputable def kemkeQuantumRed (kg : V → PK × SK) (ec : PK → Rc → K × C) {d : ℕ}
    (Z : QEnv (SqEv (kFun m V Rc K kg ec) (kActs m))
      (SqOut (kFun m V Rc K kg ec)) d) (i : ℕ) : PK → C → K → PMF Bool :=
  kemCpaRed ec (fun j : Fin m => j)
    ((kemSim kg ec).oprot.reduction (Z.behavEnv (Classical.arbitrary _))) i

time_cert_try derive_reduction kemkeQuantumRed

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE
