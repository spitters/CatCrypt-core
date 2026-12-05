/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.DropCells
public import CatCryptCore.GameLang.CryptoTest

/-!
# Tests of the removal of write-only cells

A game over the signature of `CryptoTest` with a log cell `1` updated from itself, which no
other term reads.

```
cells: c₁ := f()
O'(y₅) := c₁ := f(c₁, y₅); return y₅
```

## Main results

* `tLogGame`, `tNoLog`, `t_dropOk`, `t_dropCells`, `t_realizes_dropCells` — the game, the game
  without the log, the check, the removal and its soundness.
* `tReadLog`, `t_dropOk_read` — a game that returns the log, refused.
* `tTwoLogs`, `t_dropOk_two`, `t_dropCells_two`, `t_realizes_dropCells_two`, `t_dropOk_two_one` —
  two logs, the second updated from itself and the first (a decryption log written from a log of
  the same side): both write-only together, the second alone, and the first alone refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.DropCellsTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.CryptoTest

/-- The game with a log cell updated from itself. -/
def tLogGame : Game tSig tIface where
  init := []
  cells := [(1, TTy.blk, .app TFn.f [])]
  oracles := .decl () [(5, TTy.blk)]
    (.setCell 1 (.app TFn.f [.cell 1, .var 5 []]) (.ret [.var 5 []] 0))
  sites := []

/-- The game without the log. -/
def tNoLog : Game tSig tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)] (.ret [.var 5 []] 0)
  sites := []

/-- The log cell is write-only: its only read is in the term written to it. -/
theorem t_dropOk : tLogGame.dropOk [1] = true := by decide

/-- Removing the log gives the game without it. -/
theorem t_dropCells : tLogGame.dropCells [1] = tNoLog := by decide

/-- **Test of `Pkg.realizes_dropCells`** at a self-updating log. -/
theorem t_realizes_dropCells (ρ : ParamVal) :
    Realizes (tLogGame.game ρ tEnc).sys (tNoLog.game ρ tEnc).sys fun _ _ => 0 := by
  have h := Pkg.realizes_dropCells ρ tEnc [1] tLogGame t_dropOk
  rwa [t_dropCells] at h

/-- A game that returns the log. -/
def tReadLog : Game tSig tIface where
  init := []
  cells := [(1, TTy.blk, .app TFn.f [])]
  oracles := .decl () [(5, TTy.blk)]
    (.setCell 1 (.app TFn.f [.cell 1, .var 5 []]) (.ret [.cell 1] 0))
  sites := []

/-- **Negative test.** A log that a returned term reads is not write-only. -/
theorem t_dropOk_read : tReadLog.dropOk [1] = false := by decide

/-- A game with two logs: `c₁ := f(c₁, y₅); c₂ := f(c₂, c₁); return y₅`. -/
def tTwoLogs : Game tSig tIface where
  init := []
  cells := [(1, TTy.blk, .app TFn.f []), (2, TTy.blk, .app TFn.f [])]
  oracles := .decl () [(5, TTy.blk)]
    (.setCell 1 (.app TFn.f [.cell 1, .var 5 []])
      (.setCell 2 (.app TFn.f [.cell 2, .cell 1]) (.ret [.var 5 []] 0)))
  sites := []

/-- Both logs are write-only together: each is read only by the terms written to the logs. -/
theorem t_dropOk_two : tTwoLogs.dropOk [1, 2] = true := by decide

/-- Removing both logs gives the game without a log. -/
theorem t_dropCells_two : tTwoLogs.dropCells [1, 2] = tNoLog := by decide

/-- **Test of `Pkg.realizes_dropCells`** at two logs, one updated from the other. -/
theorem t_realizes_dropCells_two (ρ : ParamVal) :
    Realizes (tTwoLogs.game ρ tEnc).sys (tNoLog.game ρ tEnc).sys fun _ _ => 0 := by
  have h := Pkg.realizes_dropCells ρ tEnc [1, 2] tTwoLogs t_dropOk_two
  rwa [t_dropCells_two] at h

/-- The second log alone is write-only: the first is not dropped, and the second is read only by
its own update. -/
example : tTwoLogs.dropOk [2] = true := by decide

/-- **Negative test.** The first log alone is not write-only: the update of the second log, which
stays, reads it. -/
theorem t_dropOk_two_one : tTwoLogs.dropOk [1] = false := by decide

end CatCrypt.GameLang.DropCellsTest
