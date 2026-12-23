/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.OpenSystem
public import CatCryptCore.Quantum.QRealizesMem

/-!
# An operation on the right factor is a relabelled framed operation

For a subinstrument `q` on `N`, its operation `frameLeft q M` on the right factor of
`M × N` is the framed operation `q.frame M` relabelled along the swap of the factors.

## Main results

* `frameLeft_eq_relabel_frame`: `frameLeft q M = relabel (Equiv.prodComm N M) (q.frame M)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.OpenSystem

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

/-- An operation on the right factor is the framed operation, relabelled along the swap of the
factors. -/
theorem frameLeft_eq_relabel_frame {M N β : Type} [Fintype M] [Fintype N]
    (q : SubInstrument N N β) :
    frameLeft q M = relabel (Equiv.prodComm N M) (q.frame M) :=
  DSubInstrument.ext <| funext fun _ => LinearMap.ext fun _ => rfl

end CatCrypt.Quantum.OpenSystem
