/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.Derived

/-!
# Witness of the opacity of a program

`toSys_opaque` at the program that returns `()` at once, for the equality view.

## Main results

* `toSys_opaque_witness` — the denotation of `Prog.ret ()` is opaque for the equality view.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Party

open CatCrypt.Core CatCrypt.Crypto.UCTransparent

/-- **`toSys_opaque` at `Prog.ret ()` and the equality view.** -/
theorem toSys_opaque_witness :
    (Prog.toSys (Prog.ret () : Prog Unit Unit Unit)).Opaque PubView.eqView :=
  Prog.toSys_opaque (RA := fun _ _ => True) (ProgE.ViewRel.ret trivial)

end CatCrypt.Crypto.Party
