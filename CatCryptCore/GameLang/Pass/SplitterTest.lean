/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Splitter

/-!
# Tests of the equivalence `splitter`

A signature with a pair type and its projections, and a context with one oracle that reads both
components of the drawn pair:

```
context:  O(x₅ : blk) := z₆ <- call fst(); z₇ <- call snd(); return (z₆, z₇)
left:     r₀ <-R pair;           fst() := π₁(r₀), snd() := π₂(r₀)
right:    r₁ <-R blk; r₂ <-R blk; fst() := r₁,     snd() := r₂
```

## Main results

* `tSig`, `tCert`, `tIface`, `tEnc`, `tCtx` — the signature, the certificate, the interface, its
  encodings and the context.
* `t_crypto_splitter` — the `crypto` step at the splitter accepts the context with the left side
  plugged and returns it with the right side plugged, by `decide`.
* `t_crypto_splitter_sound` — the soundness of that step.
* `t_splitter_bound` — the bound of the step is `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SplitterTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- Type codes of the test: Booleans, replication indices, blocks and pairs of blocks. -/
inductive TTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Blocks. -/
  | blk
  /-- Pairs of blocks. -/
  | pair
  deriving DecidableEq

/-- Carriers of the test. -/
def tCar : TTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .blk => Bool
  | .pair => Bool × Bool

instance (t : TTy) : DecidableEq (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

instance (t : TTy) : Inhabited (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

/-- Function symbols of the test: the two projections of a pair. -/
inductive TFn
  /-- The first projection. -/
  | fst
  /-- The second projection. -/
  | snd
  deriving DecidableEq

/-- The first component of a pair. -/
def tFst (x : tCar .pair) : tCar .blk := x.1

/-- The second component of a pair. -/
def tSnd (x : tCar .pair) : tCar .blk := x.2

/-- The interpretation of the function symbols. -/
def tInterp : TFn → List ((t : TTy) × tCar t) → (t : TTy) × tCar t
  | .fst, [⟨.pair, x⟩] => ⟨.blk, tFst x⟩
  | .snd, [⟨.pair, x⟩] => ⟨.blk, tSnd x⟩
  | _, _ => ⟨.bool, false⟩

/-- The signature of the test; every type is drawn at its default element. -/
noncomputable def tSig : CvSig where
  Ty := TTy
  Car := tCar
  dist := fun _ => PMF.pure default
  Fn := TFn
  dom := fun _ => []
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

/-- The certificate: the pair `r₀` against the blocks `r₁`, `r₂`. -/
noncomputable def tCert : SplitCert tSig where
  r := 0
  r₁ := 1
  r₂ := 2
  r₁_ne_r₂ := by decide
  T := TTy.pair
  T₁ := TTy.blk
  T₂ := TTy.blk
  fstF := TFn.fst
  sndF := TFn.snd
  π₁ := tFst
  π₂ := tSnd
  fst_interp _ := rfl
  snd_interp _ := rfl
  split_dist := by
    change (PMF.pure (default : Bool × Bool)).map (fun x => (tFst x, tSnd x)) =
      (PMF.pure (default : Bool)).bind fun a => (PMF.pure (default : Bool)).map fun b => (a, b)
    simp only [PMF.pure_bind, PMF.pure_map]
    exact PMF.pure_map _ _

/-- The interface of the test: one oracle from blocks to pairs of blocks. -/
def tIface : CvIface where
  Orc := Unit
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg _ := Bool
  Res _ := Bool × Bool
  Ev := Unit
  decEv := inferInstance

/-- The oracle names of the test interface are finite. -/
instance : Fintype tIface.Orc := inferInstanceAs (Fintype Unit)

/-- The decoding of two returned blocks. -/
def tDecPair : List (Val tSig) → Bool × Bool
  | [⟨.blk, a⟩, ⟨.blk, b⟩] => (a, b)
  | _ => (false, false)

/-- The encodings of the test. -/
def tEnc : ExportEnc tSig tIface where
  idx _ _ := []
  arg _ b := [⟨TTy.blk, (b : Bool)⟩]
  res _ vs := tDecPair vs
  ev _ _ := ()

/-- The context: `O(x₅) := z₆ <- call fst(); z₇ <- call snd(); return (z₆, z₇)`. -/
noncomputable def tCtx : CryptoCtx tSig tCert.splitterEquiv tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.call [6] SplitOp.fst [] (.call [7] SplitOp.snd [] (.ret [.var 6 [], .var 7 []] 0)))
  sites := []

/-- **Test of the splitter.** The `crypto` step at the splitter accepts the context with the left
side plugged and returns the context with the right side plugged. -/
theorem t_crypto_splitter :
    crypto tCert.splitterEquiv tCtx (tCtx.plugPkg (tCert.splitterEquiv.lhs 0)) =
      some (tCtx.plugPkg (tCert.splitterEquiv.rhs 0)) := by
  decide

/-- **Test of the soundness of the splitter step**: the game with the pair drawn at once realizes
the game with its components drawn separately. -/
theorem t_crypto_splitter_sound (ρ : ParamVal) :
    Realizes ((tCtx.plugPkg (tCert.splitterEquiv.lhs 0)).game ρ tEnc).sys
      ((tCtx.plugPkg (tCert.splitterEquiv.rhs 0)).game ρ tEnc).sys
      (cryptoBound ρ tEnc tCert.splitterEquiv tCtx) :=
  crypto_sound ρ tEnc t_crypto_splitter

/-- **The bound of the splitter step is `0`.** -/
theorem t_splitter_bound (ρ : ParamVal) (ζ : Type)
    (Z : Env (Strat ζ (CvCall tIface) (CvOut tIface)) ζ) :
    cryptoBound ρ tEnc tCert.splitterEquiv tCtx ζ Z = 0 := rfl

end CatCrypt.GameLang.SplitterTest
