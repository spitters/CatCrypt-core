/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Syntax

/-!
# Protocols with mutable cells

Squirrel's mutable cells (Baelde, Delaune, Moreau, CSF 2020; Baelde, Delaune, Jacomme, Koutsos,
Moreau, CSF 2022): a cell `s(i)` has an initial term and is updated by assignments executed with
an action. A protocol term reads a cell as a variable: the terms of a protocol with cells have
type `STm N F (CRef C)`, the value of `var r` being the value of the cell `r` before the action,
as the history macros of `CatCrypt.Crypto.SquirrelLogic.Semantics` are the variables of
`STm N F (HRef A)`.

## Main results

* `CellSig`, `CRef` — cell symbols with the finite index type of each symbol, and cell
  references `⟨c, i⟩`.
* `CellSig.empty` — the signature without cells.
* `SqProtoS` — a protocol with cells: the initial term of every cell, and for every action
  instance a condition, an output, the update term of each updated cell and the dependencies.
* `SqProto.toS` — a protocol without cells as a protocol with the empty cell signature.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

/-- A cell signature: cell symbols `Cell` and the index type `Idx c` of the symbol `c`, both
finite with decidable equality. -/
structure CellSig where
  /-- Cell symbols. -/
  Cell : Type
  /-- Index type of a cell symbol. -/
  Idx : Cell → Type
  /-- Finitely many cell symbols. -/
  [cellFin : Fintype Cell]
  /-- Decidable equality of cell symbols. -/
  [cellDec : DecidableEq Cell]
  /-- Finitely many indices. -/
  [idxFin : ∀ c, Fintype (Idx c)]
  /-- Decidable equality of indices. -/
  [idxDec : ∀ c, DecidableEq (Idx c)]

attribute [instance] CellSig.cellFin CellSig.cellDec CellSig.idxFin CellSig.idxDec

/-- Cell references: a cell symbol with an index. -/
abbrev CRef (C : CellSig) := (c : C.Cell) × C.Idx c

/-- The cell signature without cells. -/
def CellSig.empty : CellSig where
  Cell := Empty
  Idx _ := Empty

/-- A protocol of Squirrel with mutable cells: the initial term `init r` of every cell, which
reads names only, and for every action instance `(a, i)` a condition `cond a i`, an output
`out a i` and, for every cell `r`, the update term `upd a i r` (`none` when the action does not
assign `r`), terms that read the input of the action and the cells before it, and the dependency
relation: `dep a i b j = true` when the instance `(b, j)` precedes `(a, i)` in every trace. -/
structure SqProtoS (N : NameSig) (F : FunSig N) (A : ActSig) (C : CellSig) where
  /-- Initial term of a cell. -/
  init : CRef C → STm N F Empty
  /-- Condition of an action instance. -/
  cond : (a : A.Act) → A.Ix a → STm N F (CRef C)
  /-- Output of an action instance. -/
  out : (a : A.Act) → A.Ix a → STm N F (CRef C)
  /-- Update term of a cell at an action instance. -/
  upd : (a : A.Act) → A.Ix a → CRef C → Option (STm N F (CRef C))
  /-- Dependencies: `(b, j)` precedes `(a, i)`. -/
  dep : (a : A.Act) → A.Ix a → (b : A.Act) → A.Ix b → Bool

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- A protocol without cells as a protocol with the empty cell signature: the same conditions,
outputs and dependencies, and no update. -/
def SqProto.toS (P : SqProto N F A) : SqProtoS N F A CellSig.empty where
  init r := r.1.elim
  cond a i := (P.cond a i).bind Empty.elim
  out a i := (P.out a i).bind Empty.elim
  upd _ _ _ := none
  dep := P.dep

end CatCrypt.Crypto.SquirrelLogic
