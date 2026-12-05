/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Typing
public import CatCryptCore.GameLang.WFTest

/-!
# Tests of the typing of the game language

On the FDH fixture of `SyntaxTest`: the typing of the keyed hash `hash(hk, x[iH])` and the
refusal of its arguments in the wrong order, the checker on the FDH game under its inferred
types, the ill-typed variant of `WFTest` refused by the checker, and the bridge from the
well-formedness check. The interpretation of the fixture returns the default element of the
result type, so it is typed (`fdhTyped`).

## Main results

* `fdhTyped` — the typed interpretation of the FDH signature.
* `t_hash_hasTy`, `t_hash_swapped` — a typed term and its ill-typed variant.
* `t_fdhGame_typeCheck`, `t_fdhGame_wellTyped`, `t_fdhGame_wellTyped_of_wf` — the FDH game is
  well typed, by the checker and from its well-formedness.
* `t_fdhIllTyped_typeCheck` — the ill-typed variant is refused.
* `t_interp_fst` — a function symbol at typed arguments has its result type.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.TypingTest

open SyntaxTest WFTest

/-- **The typed interpretation of the FDH signature**: every symbol returns the default element
of its result type. -/
noncomputable def fdhTyped : fdhSig.Typed where
  interpT _ _ := default
  interp_vals _ _ := rfl

/-- The types of the hash key `hk = 0` and the hashed argument `x = 1`. -/
def hashTys : TyEnv fdhSig := ⟨[(0, FdhTy.key), (1, FdhTy.dom)], []⟩

/-- The keyed hash `hash(hk, x[iH])`. -/
noncomputable def hashTerm : Exp fdhSig := .app FdhFn.hash [.var 0 [], .var 1 [.idx 0]]

/-- The keyed hash with its arguments in the wrong order, `hash(x[iH], hk)`. -/
noncomputable def hashSwapped : Exp fdhSig := .app FdhFn.hash [.var 1 [.idx 0], .var 0 []]

/-- `hash(hk, x[iH])` has the type of hash values. -/
theorem t_hash_hasTy : Exp.HasTy hashTys hashTerm FdhTy.dom :=
  (Exp.hasTy_iff _ _ _).mpr (by decide)

/-- `hash(x[iH], hk)` has no type. -/
theorem t_hash_swapped (t : fdhSig.Ty) : ¬ Exp.HasTy hashTys hashSwapped t := by
  have h : hashSwapped.ty? hashTys = none := by decide
  rw [Exp.hasTy_iff, h]
  exact fun h => nomatch h

/-- The checker accepts the FDH game under its inferred types. -/
theorem t_fdhGame_typeCheck : fdhGame.typeCheck fdhGame.tyEnv = true := by decide

/-- The FDH game is well typed, by the checker. -/
theorem t_fdhGame_wellTyped : fdhGame.WellTyped fdhGame.tyEnv :=
  (Pkg.typeCheck_iff _ _).mp t_fdhGame_typeCheck

/-- The FDH game is well typed, from its well-formedness. -/
theorem t_fdhGame_wellTyped_of_wf : fdhGame.WellTyped fdhGame.tyEnv :=
  Pkg.wellTyped_of_wf (Pkg.wfB_sound _ (by decide))

/-- The checker refuses the FDH game whose hash takes its arguments in the wrong order. -/
theorem t_fdhIllTyped_typeCheck : fdhIllTyped.typeCheck fdhIllTyped.tyEnv = false := by decide

/-- Under the typed interpretation, the hash at a key and a hashed value is a hash value. -/
theorem t_interp_fst (k x : Val fdhSig) (hk : k.1 = FdhTy.key) (hx : x.1 = FdhTy.dom) :
    (fdhSig.interp FdhFn.hash [k, x]).1 = FdhTy.dom :=
  fdhTyped.interp_fst FdhFn.hash [k, x] (by simp [hk, hx]; rfl)

end CatCrypt.GameLang.TypingTest
