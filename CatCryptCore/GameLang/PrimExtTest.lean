/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PrimExt

/-!
# Tests of the conservative extension of a signature of typed primitives

A signature `bPrim` with two type codes, Booleans and indices, and the negation `not`, is extended
by tables of `n + 1` Booleans (`tabExt n`), with the symbols `get(t, i)`, the entry of `t` at the
slot `i mod (n + 1)`, and `set(t, i, b)`, the table with that entry replaced by `b`. The game

```
foreach i₀ <= n₀ do O(x₅ : bool) := y₆ <- not(x₅[i₀]); return y₆
```

is mapped into the extension, its image is the literal game over the included symbols, and the
two realize one another with bound `0`.

## Main results

* `bPrim`, `tabExt`, `bIface`, `bEnc`, `bGame`, `bGameExt` — the fixture.
* `tab_interp_get`, `tab_interp_set` — the new symbols at values of their types.
* `bGame_mapSig` — the image of the game in the extension is the literal game.
* `bGame_indist` — the game and its image realize one another with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.PrimExtTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

/-- Type codes of the test: Booleans and replication indices. -/
inductive BTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the test. -/
def bCar : BTy → Type
  | .bool => Bool
  | .idx => ℕ

/-- Decidable equality of the carriers. -/
instance bCar.instDecidableEq (t : BTy) : DecidableEq (bCar t) := by
  cases t <;> unfold bCar <;> infer_instance

/-- Default elements of the carriers. -/
instance bCar.instInhabited (t : BTy) : Inhabited (bCar t) := by
  cases t <;> unfold bCar <;> infer_instance

/-- Function symbols of the test: the negation of Booleans. -/
inductive BFn
  /-- Negation. -/
  | not
  deriving DecidableEq

/-- The signature of the test: Booleans, indices and negation. -/
noncomputable def bPrim : PrimSig where
  Ty := BTy
  Car := bCar
  dist _ := PMF.pure default
  Fn := BFn
  dom _ := [.bool]
  cod _ := .bool
  fn _ := fun (b : Bool) => !b
  boolTy := .bool
  ofBool b := (b : Bool)
  idxTy := .idx
  ofIdx n := (n : ℕ)
  toIdx n := (n : ℕ)
  toIdx_ofIdx _ := rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- New type codes of the extension: tables. -/
inductive TabTy
  /-- Tables of Booleans. -/
  | tab
  deriving DecidableEq

/-- New function symbols of the extension. -/
inductive TabFn
  /-- The entry of a table at a slot. -/
  | get
  /-- A table with the entry at a slot replaced. -/
  | set
  deriving DecidableEq

/-- The slot of an index value in a table of `n + 1` entries. -/
def tabSlot (n i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- **The extension by tables of `n + 1` Booleans**, drawn uniformly, with `get` and `set`. -/
noncomputable def tabExt (n : ℕ) : PrimExt bPrim where
  Ty := TabTy
  Car _ := Fin (n + 1) → Bool
  dist _ := PMF.uniformFintype _
  Fn := TabFn
  dom
    | .get => [.inr .tab, .inl .idx]
    | .set => [.inr .tab, .inl .idx, .inl .bool]
  cod
    | .get => .inl .bool
    | .set => .inr .tab
  fn
    | .get => fun (t : Fin (n + 1) → Bool) (i : ℕ) => t (tabSlot n i)
    | .set => fun (t : Fin (n + 1) → Bool) (i : ℕ) (b : Bool) => Function.update t (tabSlot n i) b

/-- The extended signature of the test. -/
noncomputable abbrev tabSig (n : ℕ) : CvSig := (bPrim.ext (tabExt n)).toCvSigTot

/-- `get(t, i)` at a table and an index is the entry at the slot of the index. -/
theorem tab_interp_get (n : ℕ) (t : Fin (n + 1) → Bool) (i : ℕ) :
    (tabSig n).interp (.inr .get) [⟨.inr .tab, t⟩, ⟨.inl .idx, i⟩] =
      ⟨.inl .bool, t (tabSlot n i)⟩ :=
  rfl

/-- `set(t, i, b)` at a table, an index and a Boolean replaces the entry at the slot. -/
theorem tab_interp_set (n : ℕ) (t : Fin (n + 1) → Bool) (i : ℕ) (b : Bool) :
    (tabSig n).interp (.inr .set) [⟨.inr .tab, t⟩, ⟨.inl .idx, i⟩, ⟨.inl .bool, b⟩] =
      ⟨.inr .tab, Function.update t (tabSlot n i) b⟩ :=
  rfl

/-- The interface of the test: one oracle with two instances, from Booleans to Booleans. -/
def bIface : CvIface where
  Orc := Unit
  Idx _ := Fin 2
  fin _ := inferInstance
  decOrc := inferInstance
  decIdx _ := inferInstance
  Arg _ := Bool
  Res _ := Bool
  Ev := Unit
  decEv := inferInstance

/-- The encodings of the test: an instance by its index, an argument as a Boolean value. -/
noncomputable def bEnc : ExportEnc bPrim.toCvSigTot bIface where
  idx _ i := [i.val]
  arg _ b := [⟨BTy.bool, (b : Bool)⟩]
  res _ _ := false
  ev _ _ := ()

/-- The game: a replicated oracle returning the negation of its argument. -/
noncomputable def bGame : Game bPrim.toCvSigTot bIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, BTy.bool)]
    (.assign 6 (.app BFn.not [.var 5 [.idx 0]]) (.ret [.var 6 [.idx 0]] 0)))
  sites := []

/-- The game written over the included type codes and symbols of the extension. -/
noncomputable def bGameExt (n : ℕ) : Game (tabSig n) bIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, .inl BTy.bool)]
    (.assign 6 (.app (.inl BFn.not) [.var 5 [.idx 0]]) (.ret [.var 6 [.idx 0]] 0)))
  sites := []

/-- **The image of the game in the extension is the literal game.** -/
theorem bGame_mapSig :
    bGame.mapSig (bPrim.extMap (tabExt 3)) (ImpSig.Map.empty _) id = bGameExt 3 := by
  decide +kernel

/-- The patterns of the game bind or test. -/
theorem bGame_noAppPat : bGame.allDecl (fun _ b _ => b.noAppPat) = true := by
  decide +kernel

/-- **The game and its image in the extension realize one another** with bound `0`. -/
theorem bGame_indist (ρ : ParamVal) :
    Indist ((bGameExt 3).game ρ (bPrim.extEnc (tabExt 3) bEnc)).sys (bGame.game ρ bEnc).sys
        (fun _ _ => 0) ∧
      Indist (bGame.game ρ bEnc).sys ((bGameExt 3).game ρ (bPrim.extEnc (tabExt 3) bEnc)).sys
        (fun _ _ => 0) := by
  rw [← bGame_mapSig]
  exact bPrim.indist_extEnc (tabExt 3) ρ bGame bEnc bGame_noAppPat

end CatCrypt.GameLang.PrimExtTest
