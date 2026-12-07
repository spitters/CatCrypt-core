/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SigmaProtocol.SurfaceDeps

/-!
# Witness of the Σ-protocol of the extracted functions

`extSigma_eq` at the ristretto255 encodings `ristrettoEncoding`, with no scalar and no
equation, and the generator that returns the empty instance with the empty witness.

## Main results

* `extSigma_eq_witness` — at these parameters, `extSigma` is the Σ-protocol `linearSigma` of the
  decoded relations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SigmaProtocol.SurfaceDeps

open CatCrypt.Examples CatCrypt.Crypto.FiatShamirROM CatCrypt.Crypto.Ristretto255

/-- The extracted instance with no element, no equation, no image and no scalar. -/
def emptyInstance : SigmaProofs.Instance_T := (#[], #[], #[], 0)

/-- The empty instance is well formed with no scalar and no equation. -/
theorem emptyInstance_wf : WellFormed ristrettoEncoding 0 0 emptyInstance := by
  exact ⟨rfl, rfl, fun i => i.elim0⟩

/-- The generator that returns the empty instance with the empty witness. -/
noncomputable def emptyGen :
    PMF (ExtStmt ristrettoEncoding 0 0 × (Fin 0 → RistrettoParam.Scalar)) :=
  PMF.pure (⟨emptyInstance, emptyInstance_wf⟩, fun i => i.elim0)

/-- **`extSigma_eq` at `ristrettoEncoding`, `n = m = 0` and `emptyGen`.** -/
theorem extSigma_eq_witness :
    extSigma ristrettoEncoding 0 0 emptyGen =
      linearSigma RistrettoParam 0 0
        (fun s : ExtStmt ristrettoEncoding 0 0 => decodeRel ristrettoEncoding 0 0 s.1)
        emptyGen :=
  extSigma_eq

end CatCrypt.Crypto.SigmaProtocol.SurfaceDeps
