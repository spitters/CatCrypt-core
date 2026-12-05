/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.ROM
/-!
# Tests of `rom` as an equivalence of the library

The realization 2-cells of `romEquiv` and `romEquivTyped` at a grade equal to the replication
parameters, their sides as the replications of the one-shot games, the cells of the one-shot
games, and the argument variables of the operations.

## Main results

* `t_romEquiv_realizes`, `t_romEquivTyped_realizes` — the 2-cells of the equivalences.
* `t_romEquiv_lhs`, `t_romEquiv_rhs`, `t_romEquivTyped_lhs`, `t_romEquivTyped_rhs` — the sides
  are the replications of the one-shot games.
* `t_romEquiv_cells` — the left package has no cell and the right package keeps the table in
  the cell `0`.
* `t_romVars_key` — the key `0` and the draw `2` are not argument variables of `rom`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

section Default

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] (Y : RomSyms S M D) (nq : RomOp → ParamId) (hnq : Function.Injective nq)
  (dflt : List (Val S))

/-- The 2-cell of `rom` at a grade equal to the replication parameters. -/
theorem t_romEquiv_realizes (q : RomOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes
      (((romEquiv Y nq hnq dflt).lhs q).repl ρ dflt)
      (((romEquiv Y nq hnq dflt).rhs q).repl ρ dflt)
      fun _ => romBound D q :=
  (romEquiv Y nq hnq dflt).realizes q ρ hρ

/-- The left package of `rom` is the replication of the left one-shot game. -/
theorem t_romEquiv_lhs (q : RomOp → ℕ) :
    (romEquiv Y nq hnq dflt).lhs q = (romOneShotL Y).reuse q 0 nq :=
  rfl

/-- The right package of `rom` is the replication of the right one-shot game. -/
theorem t_romEquiv_rhs (q : RomOp → ℕ) :
    (romEquiv Y nq hnq dflt).rhs q = (romOneShotR Y).reuse q 0 nq :=
  rfl

/-- The left package of `rom` has no cell, the right package keeps the table in the cell `0`. -/
theorem t_romEquiv_cells (q : RomOp → ℕ) :
    ((romEquiv Y nq hnq dflt).lhs q).cells = [] ∧
      ((romEquiv Y nq hnq dflt).rhs q).cells = [(0, Y.tabTy, .app Y.emptyFn [])] :=
  ⟨rfl, rfl⟩

/-- The key `0` and the draw `2` are not argument variables of `rom`. -/
theorem t_romVars_key (o : RomOp) : (0 : Var) ∉ romVars o ∧ (2 : Var) ∉ romVars o := by
  cases o <;> decide

end Default

section Typed

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] (Y : RomSyms S M D (fun v t => v.1 = t)) (nq : RomOp → ParamId)
  (hnq : Function.Injective nq) (dflt : List (Val S))

/-- The 2-cell of `rom` against typed adversaries at a grade equal to the replication
parameters. -/
theorem t_romEquivTyped_realizes (q : RomOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes
      (((romEquivTyped Y nq hnq dflt).lhs q).repl ρ dflt)
      (((romEquivTyped Y nq hnq dflt).rhs q).repl ρ dflt)
      fun B => (romEquivTyped Y nq hnq dflt).bound q (B.cap q Prod.fst dflt) :=
  (romEquivTyped Y nq hnq dflt).realizes q ρ hρ

/-- The left package of `rom` against typed adversaries is the replication of the left one-shot
game. -/
theorem t_romEquivTyped_lhs (q : RomOp → ℕ) :
    (romEquivTyped Y nq hnq dflt).lhs q = (romOneShotL Y).reuse q 0 nq :=
  rfl

/-- The right package of `rom` against typed adversaries is the replication of the right one-shot
game. -/
theorem t_romEquivTyped_rhs (q : RomOp → ℕ) :
    (romEquivTyped Y nq hnq dflt).rhs q = (romOneShotR Y).reuse q 0 nq :=
  rfl

end Typed

end CatCrypt.GameLang.Lib
