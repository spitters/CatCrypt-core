/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Check
public import CatCryptCore.GameLang.BridgeTest

/-!
# Witness of the soundness of the check on codes

The headline `Seq.check_sound` at the game `tbGame` of `BridgeTest` and its coding `tbCoding`: a
table of two type codes (Booleans and indices), two function symbols (the Boolean constants) and
one oracle name.

## Main results

* `tbTab`, `tbCoding` — the table and the coding of `tbSig` and `tbIface`.
* `Seq.check_sound_witness` — the check of the empty step list accepts the code of `tbGame`, and
  `Seq.check_sound` gives the game the list reaches and its code.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic CatCrypt.GameLang.BridgeTest

/-- The table of `tbSig`: the type codes `0` (Booleans) and `1` (indices), the two Boolean
constants of type `0`, and one oracle. -/
def tbTab : SigTab where
  nTy := 2
  nFn := 2
  nEv := 0
  nTbl := 0
  nOrc := 1
  dom _ := []
  cod _ := 0
  boolTy := 0
  idxTy := 1
  tblTy t := t.elim0

/-- The decoding of the type codes of `tbTab`. -/
def tbDecTy : Fin 2 → TbTy := ![.bool, .idx]

/-- The encoding of the types of `tbSig`. -/
def tbEncTy : TbTy → Fin 2
  | .bool => 0
  | .idx => 1

/-- The decoding of the function symbols of `tbTab`. -/
def tbDecFn : Fin 2 → Bool := ![false, true]

/-- The encoding of the function symbols of `tbSig`. -/
def tbEncFn (b : Bool) : Fin 2 := if b then 1 else 0

/-- The decoding of the type codes of `tbTab` is injective. -/
theorem tbDecTy_injective : Function.Injective tbDecTy := by decide

/-- The decoding of the function symbols of `tbTab` is injective. -/
theorem tbDecFn_injective : Function.Injective tbDecFn := by decide

/-- The decoding of `tbTab` as a map of signatures. -/
def tbDecMap : CvSig.Map tbTab.sig tbSig where
  ty := tbDecTy
  fn := tbDecFn
  ev e := e.elim0
  tbl t := t.elim0
  ty_inj := tbDecTy_injective
  fn_inj := tbDecFn_injective
  dom_fn _ := rfl
  cod_fn _ := rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl t := t.elim0

/-- **The coding of `tbSig` and `tbIface`** by the table `tbTab`. -/
def tbCoding : GameCoding tbSig tbIface where
  tab := tbTab
  map := tbDecMap
  orc _ := .flip
  encTy := tbEncTy
  encFn := tbEncFn
  encEv e := e.elim
  encTbl t := t.elim
  encOrc _ := ⟨0, Nat.one_pos⟩
  ty_enc t := by cases t <;> rfl
  fn_enc b := by cases b <;> rfl
  ev_enc e := e.elim
  tbl_enc t := t.elim
  orc_enc o := by cases o; rfl

/-- **`Seq.check_sound` at `tbCoding`, the empty step list and `tbGame`.** The check accepts the
code of `tbGame`, so the list reaches a game, and its code is the code the checker returns. -/
theorem Seq.check_sound_witness :
    Seq.check tbCoding ([] : List (Step tbSig tbIface)) (tbCoding.enc tbGame) = true ∧
      ∃ G', Seq.run ([] : List (Step tbSig tbIface)) tbGame = some G' ∧
        Seq.runCode tbCoding ([] : List (Step tbSig tbIface)) (tbCoding.enc tbGame) =
          some (tbCoding.enc G') := by
  have h : Seq.check tbCoding ([] : List (Step tbSig tbIface)) (tbCoding.enc tbGame) = true := by
    simp [Seq.check, Seq.runCode, Seq.run]
  exact ⟨h, Seq.check_sound tbCoding h⟩

end CatCrypt.GameLang
