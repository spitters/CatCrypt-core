/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Syntax

/-!
# The cells a term of the game language reads

Whether a term reads a cell, and the value of a term that does not read a cell at environments
that differ only on that cell. The passes `simplify` (facts kept across a write of a cell) and
`inlineLocal` (definitions read across a write of a cell) use it.

## Main results

* `Exp.readsCell`, `Exp.readsCellList` — whether a term reads a cell.
* `Exp.eval_of_readsCell`, `Exp.evalList_of_readsCell` — the value of a term that does not read
  a cell is independent of it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

variable {S : CvSig}

mutual

/-- Whether a term reads the cell `c`. -/
def Exp.readsCell (c : CellId) : Exp S → Bool
  | .var _ ix => Exp.readsCellList c ix
  | .idx _ => false
  | .cell d => d == c
  | .isDef _ ix => Exp.readsCellList c ix
  | .app _ args => Exp.readsCellList c args

/-- Whether a term of a list reads the cell `c`. -/
def Exp.readsCellList (c : CellId) : List (Exp S) → Bool
  | [] => false
  | m :: ms => m.readsCell c || Exp.readsCellList c ms

end

section ReadsCell

variable {c : CellId} {e e' : ExpEnv S}

mutual

/-- A term that does not read the cell `c` evaluates equally at environments that differ only on
`c`. -/
theorem Exp.eval_of_readsCell (hi : e.idx = e'.idx) (hr : e.read = e'.read)
    (hd : e.defd = e'.defd) (hc : ∀ d, d ≠ c → e.cell d = e'.cell d) :
    ∀ m : Exp S, m.readsCell c = false → m.eval e = m.eval e'
  | .var y ix, hm => by
    rw [Exp.eval, Exp.eval, hr,
      Exp.evalList_of_readsCell hi hr hd hc ix (by simpa only [Exp.readsCell] using hm)]
  | .idx i, _ => by rw [Exp.eval, Exp.eval, hi]
  | .cell d, hm => by
    simp only [Exp.readsCell, beq_eq_false_iff_ne] at hm
    rw [Exp.eval, Exp.eval, hc d hm]
  | .isDef y ix, hm => by
    rw [Exp.eval, Exp.eval, hd,
      Exp.evalList_of_readsCell hi hr hd hc ix (by simpa only [Exp.readsCell] using hm)]
  | .app f args, hm => by
    rw [Exp.eval, Exp.eval,
      Exp.evalList_of_readsCell hi hr hd hc args (by simpa only [Exp.readsCell] using hm)]

/-- `Exp.eval_of_readsCell` on lists of terms. -/
theorem Exp.evalList_of_readsCell (hi : e.idx = e'.idx) (hr : e.read = e'.read)
    (hd : e.defd = e'.defd) (hc : ∀ d, d ≠ c → e.cell d = e'.cell d) :
    ∀ ms : List (Exp S), Exp.readsCellList c ms = false → Exp.evalList e ms = Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, hm => by
    simp only [Exp.readsCellList, Bool.or_eq_false_iff] at hm
    rw [Exp.evalList, Exp.evalList, Exp.eval_of_readsCell hi hr hd hc m hm.1,
      Exp.evalList_of_readsCell hi hr hd hc ms hm.2]

end

end ReadsCell

end CatCrypt.GameLang
