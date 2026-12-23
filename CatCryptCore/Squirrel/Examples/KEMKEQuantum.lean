/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.KEMKE
public import CatCryptCore.Squirrel.Quantum

/-!
# KEM-based key exchange against quantum environments

The real-or-random theorem `kemke_real_or_random` of the key exchange of Boyd, Cliff,
González Nieto and Paterson, stated against quantum environments with a classical interface
(`QEnvRealizes`), as in the case studies `kemKE_BCGNP_Init.sp` and `kemKE_BCGNP_Resp.sp` of
Baelde, Dallon, Delaune, Jacomme and Koutsos, "Robust Logical Foundations for Mechanizing
Post-Quantum Cryptography in Squirrel" (CCS 2026). The bound at a quantum environment `Z` is the
sum over the sessions of the IND-CPA advantages of the KEM against the reductions `kemCpaRed` run
on the reduction of the behavioral environment of `Z` against the simulator `kemSim`.

## Main results

* `kemke_real_or_random_quantum` — the real protocol and the protocol with random session keys
  are equivalent against quantum environments.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {m : ℕ} {V Rc K PK SK C : Type} [Fintype V] [Nonempty V] [Fintype Rc] [Nonempty Rc]
  [Fintype K] [Nonempty K] [AddGroup K]

/-- The events of the key exchange are inhabited: the publication with the empty input. -/
instance sqEv_nonempty (kg : V → PK × SK) (ec : PK → Rc → K × C) :
    Nonempty (SqEv (kFun m V Rc K kg ec) (kActs m)) :=
  ⟨⟨KAct.pub, (), .empty⟩⟩

/-- **Real-or-random session keys against quantum environments.** At every quantum environment
`Z` with a classical interface, the gap between the real key exchange and the key exchange with
random session keys is at most the sum over the `m` sessions of the IND-CPA advantages of the KEM
`S` against the reductions `kemCpaRed`, run on the reduction against `kemSim` of the behavioral
environment of `Z`. -/
theorem kemke_real_or_random_quantum (kg : V → PK × SK) (ec : PK → Rc → K × C)
    (S : KEM.Games.Scheme PK SK K C) (hkg : S.keygen = (PMF.uniformFintype V).map kg)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype Rc).map (ec pk)) :
    QEnvRealizes (kemke (m := m) kg ec true).sys (kemkeX kg ec false).sys fun _ Z =>
      ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
        (kemCpaRed ec (fun j : Fin m => j)
          ((kemSim kg ec).oprot.reduction (Z.behavEnv (Classical.arbitrary _))) i) :=
  QEnvRealizes.ofIndist (kemke_real_or_random kg ec S hkg henc)

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE
