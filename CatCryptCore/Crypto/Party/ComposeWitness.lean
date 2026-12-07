/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.Compose

/-!
# Witness of the denotation of parallel composition

`toSys_par` at the programs that return `()` at once.

## Main results

* `toSys_par_witness` — the denotation of the parallel composition of two returning programs is
  step-equivalent to the parallel composition of their denotations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Party

open CatCrypt.Core CatCrypt.Crypto.UCTransparent

/-- The program that returns `()` at once. -/
abbrev skip : Prog Unit Unit Unit := Prog.ret ()

/-- **`toSys_par` at `Prog.ret ()` on both sides.** -/
theorem toSys_par_witness :
    Sys.StepEq ⟨_, Prog.toSys (Prog.par (skip : Prog Unit Unit Unit) skip)⟩
      ⟨_, (Prog.toSys skip).par (Prog.toSys skip)⟩ :=
  Prog.toSys_par _ _

end CatCrypt.Crypto.Party
