/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Flow

/-!
# Function symbols from extracted functions parametric in a dependency class

The hax extraction of a crate through haxpipe gives its functions as Lean definitions parametric
in an instance of the crate's dependency class `<X>Deps`, the class of the primitives the crate
calls and does not define. A `DepsFam` lists such functions as symbols: for a symbol `f` and an
instance `c` of the class, `run f c` reads the arguments of `f` from a message, applies the
extracted function at `c` and writes its result as a message.

The function signature `DepsFam.funSig Φ c` has one function symbol for each extracted function,
interpreted at the instance `c`, and no hash symbol. A flow description over this signature calls
the extracted code in the terms of its blocks; at the concrete instance of the crate's
`SurfaceDeps`, `funSig` gives the Squirrel meaning of the symbols.

## Main results

* `DepsFam` — symbols and, for each symbol and instance, the extracted function on messages.
* `DepsFam.funSig` — the function signature of the symbols at an instance.
* `DepsFam.eval_fn` — the value of the term `f(t)` is the extracted function at the instance
  applied to the value of `t`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

/-- **A family of extracted functions parametric in a dependency instance.** The data type `D`
of the messages, the symbols `Sym`, and for a symbol `f` and an instance `c : C` of the
dependency class the function `run f c` on messages: it reads the arguments of the extracted
function from a message, applies the function at `c` and writes the result. -/
structure DepsFam (N : NameSig) (C : Type) where
  /-- Data type of messages. -/
  D : Type
  /-- Symbols, one for each extracted function. -/
  Sym : Type
  /-- The extracted function of a symbol at an instance, on messages. -/
  run : Sym → C → Msg N D → Msg N D

namespace DepsFam

variable {N : NameSig} {C : Type} (Φ : DepsFam N C)

/-- **The function signature of a family at the instance `c`**: the symbols of `Φ` as function
symbols, each interpreted as its extracted function at `c`, and no hash symbol. -/
def funSig (c : C) : FunSig N where
  D := Φ.D
  Fn := Φ.Sym
  Hs := Empty
  fn f := Φ.run f c
  hash h := h.elim

/-- **A symbol computes its extracted function.** In the signature at the instance `c`, the value
of the term `f(t)` is the extracted function of `f` at `c` applied to the value of `t`. -/
theorem eval_fn (c : C) {V : Type} (f : Φ.Sym) (t : STm N (Φ.funSig c) V) (ν : NameVal N)
    (inp : Msg N Φ.D) (ρ : V → Msg N Φ.D) :
    (STm.fn f t).eval ν inp ρ = Φ.run f c (t.eval ν inp ρ) := by
  simp only [STm.eval, funSig]

end DepsFam

end CatCrypt.Crypto.SquirrelLogic
