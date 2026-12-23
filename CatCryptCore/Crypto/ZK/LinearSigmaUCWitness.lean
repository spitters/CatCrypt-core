/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ZK.LinearSigmaUC
public import CatCryptCore.Examples.Schnorr
public import CatCryptCore.Examples.ToyPairingGroup

/-!
# Witness of the honest-verifier UC zero knowledge of linear Σ-protocols

`linearSigma_uc_zk_secure` at the group `g₁GroupParam (zmodPairingGroup 2)`, no scalar and no
equation, one statement with the trivial linear relation and the generator that returns it with
the empty witness. The statement is the UC emulation at error `0`, so the bound has no
remainder.

## Main results

* `linearSigma_uc_zk_secure_witness` — the real Σ-protocol of the trivial relation UC-emulates
  its ideal functionality at error `0`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Examples
open CatCrypt.Crypto.ZK.SigmaUCZK

/-- The group of the witness: `G₁` of the pairing group of `ZMod 2`. -/
noncomputable abbrev witnessGroup : GroupParam :=
  Schnorr.g₁GroupParam (zmodPairingGroup 2)

/-- The linear relation with no element, no equation and no scalar on every statement. -/
def trivialRelation : Unit → LinearRelation witnessGroup 0 0 :=
  fun _ => ⟨[], fun i => i.elim0⟩

/-- The generator that returns the statement `()` with the empty witness. -/
noncomputable def trivialGen : PMF (Unit × (Fin 0 → witnessGroup.Scalar)) :=
  PMF.pure ((), fun i => i.elim0)

/-- **`linearSigma_uc_zk_secure` at `g₁GroupParam (zmodPairingGroup 2)`, `n = m = 0`,
`trivialRelation` and `trivialGen`.** -/
theorem linearSigma_uc_zk_secure_witness :
    UCEmulates 0
      (sigmaUCZKSpec (linearSigma witnessGroup 0 0 trivialRelation trivialGen).toSigmaProtocol
        Unit)
      (sigma_real (linearSigma witnessGroup 0 0 trivialRelation trivialGen).toSigmaProtocol)
      (sigma_ideal (linearSigma witnessGroup 0 0 trivialRelation trivialGen).toSigmaProtocol) :=
  linearSigma_uc_zk_secure trivialRelation trivialGen Unit

end CatCrypt.Crypto.FiatShamirROM
