/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.HopColl

/-!
# Tests of the collision search

A game with a replicated oracle that draws a block and tests it twice against its argument:

```
game:    foreach i₀ <= n₀ do O(x₅ : blk) :=
           x₁ <-R blk; z₆ <- eq(x₁[i₀], x₅[i₀]); z₇ <- eq(x₁[i₀], x₅[i₀]); return z₆
result:  foreach i₀ <= n₀ do O(x₅ : blk) :=
           z₆ <- false(); z₇ <- false(); return z₆
```

The draw search reads the candidate `drawVal x₁ blk none` from the game, and the kernel checks
that it maps the game to its result. A second game draws `x₁` at the first activation and tests it
against `false()`; the law search finds that test.

## Main results

* `tSig`, `tSyms`, `tIface`, `tEnc`, `tGame`, `tGame'`, `lGame`, `lGame'` — the fixture.
* `t_drawCands`, `t_drawHit` — the draw candidates of the game and the hit, by `decide +kernel`.
* `t_hopColl_sound` — the soundness of the hit on the game.
* `t_lawHit` — the law search on the game of a law, by `decide +kernel`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.HopCollTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- Type codes of the test: Booleans, replication indices and blocks. -/
inductive TTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Blocks. -/
  | blk
  deriving DecidableEq

/-- Carriers of the test. -/
def tCar : TTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .blk => Bool

instance (t : TTy) : DecidableEq (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

instance (t : TTy) : Inhabited (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

/-- Function symbols of the test: equality of blocks and the constant `false`. -/
inductive TFn
  /-- Equality of blocks. -/
  | eq
  /-- The constant `false`. -/
  | ff
  deriving DecidableEq

/-- The interpretation of the function symbols. -/
def tInterp : TFn → List ((t : TTy) × tCar t) → (t : TTy) × tCar t
  | .eq, [a, b] => ⟨.bool, decide (a = b)⟩
  | .eq, _ => ⟨.bool, false⟩
  | .ff, _ => ⟨.bool, false⟩

/-- The signature of the test. -/
noncomputable def tSig : CvSig where
  Ty := TTy
  Car := tCar
  dist := fun _ => PMF.pure default
  Fn := TFn
  dom
    | .eq => [.blk, .blk]
    | .ff => []
  cod := fun _ => .bool
  interp := tInterp
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- Type codes of the signature have decidable equality. -/
instance : DecidableEq tSig.Ty := inferInstanceAs (DecidableEq TTy)

/-- Function symbols of the signature have decidable equality. -/
instance : DecidableEq tSig.Fn := inferInstanceAs (DecidableEq TFn)

/-- The symbols of the test. -/
def tSyms : CollSyms tSig := ⟨TFn.eq, TFn.ff⟩

/-- The interface of the test: one oracle with two instances, from blocks to Booleans. -/
def tIface : CvIface where
  Orc := Unit
  Idx := fun _ => Fin 2
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg _ := Bool
  Res _ := Bool
  Ev := Unit
  decEv := inferInstance

/-- The oracle names of the test interface are finite. -/
instance : Fintype tIface.Orc := inferInstanceAs (Fintype Unit)

/-- The encodings of the test: an instance by its index. -/
def tEnc : ExportEnc tSig tIface where
  idx _ i := [i.val]
  arg _ b := [⟨TTy.blk, (b : Bool)⟩]
  res _ _ := false
  ev _ _ := ()

/-- The test term `eq(x₁[i₀], x₅[i₀])`. -/
def tTest : Exp tSig := .app TFn.eq [.var 1 [.idx 0], .var 5 [.idx 0]]

/-- The game: in each instance, a draw of the block `x₁` tested twice against the argument. -/
def tGame : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.sample 1 TTy.blk (.assign 6 tTest (.assign 7 tTest (.ret [.var 6 [.idx 0]] 0)))))
  sites := []

/-- The game with the draw removed and both tests replaced by `false`. -/
def tGame' : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.ff []) (.assign 7 (.app TFn.ff []) (.ret [.var 6 [.idx 0]] 0))))
  sites := []

/-- The draw candidates of the game: the draw `x₁` of type `blk`, tested without a function. -/
theorem t_drawCands : tGame.drawCands tSyms = [(1, TTy.blk, none)] :=
  @of_decide_eq_true _ (instDecidableEqList _ _) (by decide +kernel)

/-- **The collision search finds the draw `x₁`**, the candidate that maps the game to its
result. -/
theorem t_drawHit : drawHit tSyms tGame tGame' = some (1, TTy.blk, none) :=
  @of_decide_eq_true _ ((inferInstance : DecidableEq (Option (DrawCand tSig))) _ _)
    (by decide +kernel)

/-- The equality symbol decides the tests of `x₁`, with the identity as reading. -/
theorem t_eqFn : tSyms.EqFn TTy.blk none id := fun _ _ => rfl

/-- The symbols of the test mean equality and `false`. -/
theorem t_syms_valid : tSyms.Valid :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- The arguments of the exported calls of the game have their sizes. -/
theorem t_argsSized : tEnc.ArgsSized tGame := by
  intro o xs b hd a
  simp only [tGame, Pkg.decls, OSet.decls, List.flatMap_nil, List.append_nil,
    List.mem_singleton] at hd
  obtain ⟨rfl, rfl, rfl⟩ := hd
  simp [tEnc]

/-- **Soundness of the hit**: the game realizes its result at the call bound of the tests of
`x₁` times the collision probability of a block. -/
theorem t_hopColl_sound (ρ : ParamVal) :
    Indist (tGame.game ρ tEnc).sys (tGame'.game ρ tEnc).sys fun _ _ =>
      ((collTCtx tSyms 1 none tGame).callBound ρ tEnc (.inr CollTOp.test) : ℝ≥0∞) *
        collProb (tSig.dist TTy.blk) (fnVal (S := tSig) TTy.blk none) :=
  hopColl_sound ρ tEnc tSyms t_syms_valid t_argsSized (d := (1, TTy.blk, none)) t_drawHit
    ⟨id, t_eqFn⟩

/-- The game of a law: the block `x₁` drawn at the first activation and tested in every instance
against `false()`. -/
def lGame : Game tSig tIface where
  init := [(1, TTy.blk)]
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.eq [.var 1 [], .app TFn.ff []]) (.ret [.var 6 [.idx 0]] 0)))
  sites := []

/-- The game of the law with its test replaced by `false()`. -/
def lGame' : Game tSig tIface where
  init := [(1, TTy.blk)]
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.ff []) (.ret [.var 6 [.idx 0]] 0)))
  sites := []

/-- **The law search finds the test of `x₁` against `false()`**, at the probability `0`. -/
theorem t_lawHit :
    collHit tSyms (LawCand.term fun _ _ => 0) (lGame.lawCands tSyms) lGame lGame' =
      some ([(1, TTy.blk)], .var 1 [], .app TFn.ff []) :=
  @of_decide_eq_true _ ((inferInstance : DecidableEq (Option (LawCand tSig))) _ _)
    (by decide +kernel)

end CatCrypt.GameLang.HopCollTest
