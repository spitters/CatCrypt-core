/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.Lib.Equiv

/-!
# Tests of the `crypto` step: a one-oracle PRF-style equivalence

An equivalence with one operation `O(x)`: on the left side the key `k` is drawn at the first
activation and `O(x)` returns `f(k, x)`; on the right side the value `r` is drawn at the first
activation and `O(x)` returns `r`. Its bound is the advantage between the keyed games of the two
sides. The context exports one oracle, `O'(y)`, which calls `O(y)` and returns the result.

```
left:    k <-R key;  O(x) := return f(k, x)
right:   r <-R blk;  O(x) := return r
context: O'(y) := z <- call O(y); return z
```

## Main results

* `tSig`, `tReal`, `tIdeal`, `tEquiv`, `tIface`, `tEnc`, `tCtx`, `tGame`, `tGame'` — the
  signature, the two sides, the equivalence, the interface and its encodings, the context, and
  the games with the left and the right side substituted.
* `t_crypto` — `crypto` accepts the game with the left side and returns the game with the right
  side, by `decide`.
* `t_crypto_sound` — the soundness of that step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

/-- Type codes of the test: Booleans, replication indices, keys and blocks. -/
inductive TTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Keys. -/
  | key
  /-- Blocks. -/
  | blk
  deriving DecidableEq

/-- Carriers of the test. -/
def tCar : TTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .key => Bool
  | .blk => Bool

instance (t : TTy) : DecidableEq (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

instance (t : TTy) : Inhabited (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

/-- Function symbols of the test: the keyed function `f`. -/
inductive TFn
  /-- The keyed function. -/
  | f
  deriving DecidableEq

/-- The interpretation of `f`: the exclusive or of a key and a block. -/
def tInterp : TFn → List ((t : TTy) × tCar t) → (t : TTy) × tCar t
  | .f, [⟨.key, k⟩, ⟨.blk, x⟩] => ⟨.blk, xor (k : Bool) (x : Bool)⟩
  | .f, _ => ⟨.blk, false⟩

/-- The signature of the test. -/
noncomputable def tSig : CvSig where
  Ty := TTy
  Car := tCar
  dist := fun _ => PMF.pure default
  Fn := TFn
  dom := fun _ => [.key, .blk]
  cod := fun _ => .blk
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

/-- The left side: the key `0`, and `O(x₁) := return f(k, x₁)`. -/
def tReal : Side tSig Unit where
  keys := [(0, TTy.key)]
  args _ := [1]
  res _ := [.app TFn.f [.var 0 [], .var 1 []]]

/-- The right side: the block `2`, and `O(x₁) := return r`. -/
def tIdeal : Side tSig Unit where
  keys := [(2, TTy.blk)]
  args _ := [1]
  res _ := [.var 2 []]

/-- The side conditions of the package of the left side. -/
theorem tReal_toPkgOk : tReal.toPkgOk [()] = true := by decide

/-- The side conditions of the package of the right side. -/
theorem tIdeal_toPkgOk : tIdeal.toPkgOk [()] = true := by decide

/-- The equivalence of the test, the packages of its sides, with bound the advantage between the
keyed games of its sides. -/
noncomputable def tEquiv : CvEquiv tSig :=
  CvEquiv.ofSides (fun _ => [TTy.blk]) (fun _ => [TTy.blk]) tReal tIdeal [()]
    (fun _ => List.mem_singleton_self _) (fun _ => 0) (fun _ _ _ => rfl) []
    tReal_toPkgOk tIdeal_toPkgOk (KeyedGame.advantage tReal.keyed tIdeal.keyed) fun _ => le_rfl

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
instance : Fintype tIface.Orc := inferInstanceAs (Fintype Unit)

/-- The decoding of a returned block. -/
def tDecBlk : List (Val tSig) → Bool
  | [⟨.blk, b⟩] => b
  | _ => false

/-- The encodings of the test. -/
def tEnc : ExportEnc tSig tIface where
  idx _ _ := []
  arg _ b := [⟨TTy.blk, (b : Bool)⟩]
  res _ vs := tDecBlk vs
  ev _ _ := ()

/-- The context: `O'(y₅) := z₆ <- call O(y₅); return z₆`. -/
noncomputable def tCtx : CryptoCtx tSig tEquiv tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)] (.call [6] () [.var 5 []] (.ret [.var 6 []] 0))
  sites := []

/-- The context with the left side substituted. -/
def tGame : Game tSig tIface where
  init := [(0, TTy.key)]
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.f [.var 0 [], .var 5 []]) (.ret [.var 6 []] 0))
  sites := []

/-- The context with the right side substituted. -/
def tGame' : Game tSig tIface where
  init := [(2, TTy.blk)]
  cells := []
  oracles := .decl () [(5, TTy.blk)] (.assign 6 (.var 2 []) (.ret [.var 6 []] 0))
  sites := []

/-- **Test of `crypto`.** The step accepts the game with the left side and returns the game with
the right side. -/
theorem t_crypto : crypto tEquiv tCtx tGame = some tGame' := by decide

/-- **Test of `crypto_sound`.** The game with the left side realizes the game with the right
side with the bound of the step. -/
theorem t_crypto_sound (ρ : ParamVal) :
    Realizes (tGame.game ρ tEnc).sys (tGame'.game ρ tEnc).sys (cryptoBound ρ tEnc tEquiv tCtx) :=
  crypto_sound ρ tEnc t_crypto

end CatCrypt.GameLang.CryptoTest
