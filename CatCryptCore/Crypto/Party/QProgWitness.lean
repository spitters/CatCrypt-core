/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.QProg

/-!
# Witness of the denotation of parallel composition of quantum programs

`QPartyProg.toQRSys_par` at the programs that return `()` at once.

## Main results

* `toQRSys_par_witness` — the denotation of the parallel composition of two returning quantum
  programs is step-equivalent to the parallel composition of their denotations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Party.QPartyProg

open CatCrypt.Quantum.ReactiveUC

/-- **`toQRSys_par` at `QPartyProg.ret ()` on both sides**, over the one-qubit register `Bool`. -/
theorem toQRSys_par_witness :
    QRSys.StepEq
      (⟨_, toQRSys (par (QPartyProg.ret () : QPartyProg Bool Unit Unit Unit) (QPartyProg.ret ()))⟩ :
        QRSys.Obj Bool (Unit ⊕ Unit) (Unit ⊕ Unit))
      ⟨_, (toQRSys (QPartyProg.ret () : QPartyProg Bool Unit Unit Unit)).par
        (toQRSys (QPartyProg.ret () : QPartyProg Bool Unit Unit Unit))⟩ :=
  toQRSys_par _ _

end CatCrypt.Crypto.Party.QPartyProg
