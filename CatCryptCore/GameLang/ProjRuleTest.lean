/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ProjRule

/-!
# Test of the projection rule at a pair symbol

A signature of typed primitives with a pair symbol `pair : a × b → pr` and its two projections
`fst : pr → a` and `snd : pr → b`. The two projection rules `fst(pair(x₀, x₁)) → x₀` and
`snd(pair(x₀, x₁)) → x₁` are sound at well-typed instances, by `PrimSig.proj_soundTyped` at the
curried laws of the projections.

## Main results

* `ProjRuleTest.pairFst_soundTyped`, `ProjRuleTest.pairSnd_soundTyped` — the two projection rules
  are sound at well-typed instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ProjRuleTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

/-- The types of the test signature: the two components, the pairs, Booleans and indices. -/
inductive PTy
  | a
  | b
  | pr
  | bool
  | idx
  deriving DecidableEq

/-- The carriers of the test signature. -/
def pCar : PTy → Type
  | .a => Bool
  | .b => ℕ
  | .pr => Bool × ℕ
  | .bool => Bool
  | .idx => ℕ

instance pCarDecEq (t : PTy) : DecidableEq (pCar t) := by
  cases t <;> unfold pCar <;> infer_instance

instance pCarInhabited (t : PTy) : Inhabited (pCar t) := by
  cases t <;> unfold pCar <;> infer_instance

/-- The symbols of the test signature: the pair and its two projections. -/
inductive PFn
  | pair
  | fst
  | snd
  deriving DecidableEq

/-- The test signature of typed primitives. -/
noncomputable def pPrim : PrimSig where
  Ty := PTy
  Car := pCar
  dist _ := PMF.pure default
  Fn := PFn
  dom
    | .pair => [.a, .b]
    | .fst | .snd => [.pr]
  cod
    | .pair => .pr
    | .fst => .a
    | .snd => .b
  fn
    | .pair => fun (x : Bool) (y : ℕ) => (x, y)
    | .fst => fun (q : Bool × ℕ) => q.1
    | .snd => fun (q : Bool × ℕ) => q.2
  boolTy := .bool
  ofBool b := b
  idxTy := .idx
  ofIdx n := n
  toIdx n := n
  toIdx_ofIdx _ := rfl
  EvName := Empty
  TblName := Empty
  tblTy e := e.elim

/-- Test law: the first projection of a pair, in the curried form of a law field of a
primitives structure (unfolding of `fn`). -/
theorem fst_pair (x : Bool) (y : ℕ) : (fun q : Bool × ℕ => q.1) (x, y) = x := rfl

/-- Test law: the second projection of a pair, in the curried form of a law field of a
primitives structure (unfolding of `fn`). -/
theorem snd_pair (x : Bool) (y : ℕ) : (fun q : Bool × ℕ => q.2) (x, y) = y := rfl

/-- **The first projection rule is sound at well-typed instances.** -/
theorem pairFst_soundTyped :
    Rule.SoundTyped (S := pPrim.toCvSigTot)
      (.app PFn.fst [.app PFn.pair (Lib.splitVars 2)]) (.var 0 []) [] :=
  pPrim.proj_soundTyped PFn.pair PFn.fst 0 rfl rfl (by
    rintro ⟨x, y, ⟨⟩⟩
    exact congrArg (fun z => some (⟨_, z⟩ : (t : pPrim.Ty) × pPrim.Car t)) (fst_pair x y))

/-- **The second projection rule is sound at well-typed instances.** -/
theorem pairSnd_soundTyped :
    Rule.SoundTyped (S := pPrim.toCvSigTot)
      (.app PFn.snd [.app PFn.pair (Lib.splitVars 2)]) (.var 1 []) [] :=
  pPrim.proj_soundTyped PFn.pair PFn.snd 1 rfl rfl (by
    rintro ⟨x, y, ⟨⟩⟩
    exact congrArg (fun z => some (⟨_, z⟩ : (t : pPrim.Ty) × pPrim.Car t)) (snd_pair x y))

end CatCrypt.GameLang.ProjRuleTest
