/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Coll

/-!
# Tests of the pass `simplifyColl`

A game with one oracle that compares a block drawn at the first activation with its argument:

```
game:    r₀ <-R blk;  O(x₅ : blk) := z₆ <- eq(r₀, x₅); return z₆
result:               O(x₅ : blk) := z₆ <- false(); return z₆
```

## Main results

* `tSig`, `tCert`, `tIface`, `tEnc`, `tGame`, `tGame'` — the signature, the certificate, the
  interface and its encodings, the game and the game with the test replaced by `false`.
* `t_simplifyColl` — the pass removes the draw and replaces the test by `false`, by `decide`.
* `t_simplifyColl_sound` — the soundness of that step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CollTest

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

/-- Function symbols of the test: equality and the constant `false`. -/
inductive TFn
  /-- Equality of values. -/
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
  dom := fun _ => []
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

/-- The certificate: the block `r₀`, with `eq` and `ff`. -/
noncomputable def tCert : CollCert tSig where
  r := 0
  t := TTy.blk
  eqF := TFn.eq
  falseF := TFn.ff
  eq_interp _ _ := rfl
  false_interp := rfl

/-- The interface of the test: one oracle from Booleans to Booleans. -/
def tIface : CvIface where
  Orc := Unit
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg _ := Bool
  Res _ := Bool
  Ev := Unit
  decEv := inferInstance

/-- The oracle names of the test interface are finite. -/
instance : Finite tIface.Orc := inferInstanceAs (Finite Unit)

/-- The decoding of a returned Boolean. -/
def tDecBool : List (Val tSig) → Bool
  | [⟨.bool, b⟩] => b
  | _ => false

/-- The encodings of the test. -/
def tEnc : ExportEnc tSig tIface where
  idx _ _ := []
  arg _ b := [⟨TTy.blk, (b : Bool)⟩]
  res _ vs := tDecBool vs
  ev _ _ := ()

/-- The game: `r₀ <-R blk; O(x₅) := z₆ <- eq(r₀, x₅); return z₆`. -/
def tGame : Game tSig tIface where
  init := [(0, TTy.blk)]
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.eq [.var 0 [], .var 5 []]) (.ret [.var 6 []] 0))
  sites := []

/-- The game with the test replaced by `false`: `O(x₅) := z₆ <- false(); return z₆`. -/
def tGame' : Game tSig tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)] (.assign 6 (.app TFn.ff []) (.ret [.var 6 []] 0))
  sites := []

/-- **Test of `simplifyColl`.** The pass removes the draw of `r₀` and replaces the test of `r₀`
against the argument by `false`. -/
theorem t_simplifyColl : simplifyColl tCert tGame = some tGame' := by decide

/-- **Test of `simplifyColl_sound`.** The game realizes the game with the test replaced by
`false`, with bound the number of tests times the collision probability of a block. -/
theorem t_simplifyColl_sound (ρ : ParamVal)
    (m : (ζ : Type) → Env (Strat ζ (CvCall tIface) (CvOut tIface)) ζ → ℕ)
    (hm : ∀ ζ Z, (((collCtx tCert tGame).den ρ tEnc).prot.reduction Z).IsQueryBound (m ζ Z)) :
    Realizes (tGame.game ρ tEnc).sys (tGame'.game ρ tEnc).sys
      fun ζ Z =>
        (m ζ Z : ℝ≥0∞) * collProb (tSig.dist TTy.blk) fun v => (⟨TTy.blk, v⟩ : Val tSig) :=
  simplifyColl_sound tCert ρ tEnc t_simplifyColl m hm

end CatCrypt.GameLang.CollTest
