/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Typing
public import CatCryptCore.GameLang.SigOfPrims

/-!
# The typed interpretation of a signature of typed primitives

The signature `PrimSig.toCvSig P` of a signature of typed primitives (the signature of every import
from CryptoVerif) interprets a function symbol by its typed function at values of its argument
types. It is a typed interpretation of the signature (`CvSig.Typed`, `GameLang/Typing.lean`):
the typed function of a symbol applied to the tuple of a heterogeneous list of its argument
carriers (`PrimSig.toCvSig_typed`). Type soundness (`GameLang/TypeSound.lean`) and the typing of
the reductions of contexts (`GameLang/TypedAdvSound.lean`), which take a typed interpretation,
therefore apply at every imported signature.

## Main results

* `HList.toTProd` — a heterogeneous list of carriers as a typed tuple.
* `PrimSig.vals_toTProd` — the values of a heterogeneous list are the values of its tuple.
* `PrimSig.toCvSig_typed` — the typed interpretation of `PrimSig.toCvSig P`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

variable (P : PrimSig)

/-- A heterogeneous list of carriers as a typed tuple. -/
def HList.toTProd : {ts : List P.Ty} → HList P.Car ts → List.TProd P.Car ts
  | [], .nil => PUnit.unit
  | _ :: _, .cons x xs => (x, HList.toTProd xs)

/-- **The values of a heterogeneous list are the values of its tuple.** -/
theorem PrimSig.vals_toTProd :
    ∀ {ts : List P.toCvSig.Ty} (xs : HList P.toCvSig.Car ts),
      xs.vals = P.vals ts (HList.toTProd P xs)
  | [], .nil => rfl
  | _ :: _, .cons x xs => by
    rw [HList.vals, PrimSig.vals_toTProd xs]
    rfl

/-- **The typed interpretation of a signature of typed primitives**: a function symbol is its
typed function at the tuple of a heterogeneous list of its argument carriers. -/
def PrimSig.toCvSig_typed : (P.toCvSig).Typed where
  interpT f xs := TFun.apply (P.fn f) (HList.toTProd P xs)
  interp_vals f xs :=
    (congrArg ((P.toCvSig).interp f) (PrimSig.vals_toTProd P xs)).trans
      (P.toCvSig_interp f (HList.toTProd P xs))

end CatCrypt.GameLang
