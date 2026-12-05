/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Deep

/-!
# Tests of the SSProve interface of the game language

A signature with a uniform type `coin` and a type `biased` whose default distribution is a point
mass, both carried by the Booleans, and a game with one oracle drawing a coin:

```
O() := x0 <-R coin; return(x0)
```

## Main results

* `t21_sample_uniform`, `t21_sample_biased` — a draw from the uniform type is `RawCode.sample`
  in the image, a draw from the biased type is an `embed` of its distribution.
* `t18_exports`, `t18_agree` — the deep image of the game exports one operation, and its game
  and the reference game realize one another at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.DeepTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete CatCrypt.Deep

/-- Type codes of the test. -/
inductive T21Ty
  /-- Booleans drawn uniformly. -/
  | coin
  /-- Booleans drawn as `true`. -/
  | biased
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the test. -/
def t21Car : T21Ty → Type
  | .coin => Bool
  | .biased => Bool
  | .idx => ℕ

instance (t : T21Ty) : DecidableEq (t21Car t) := by
  cases t <;> unfold t21Car <;> infer_instance

instance (t : T21Ty) : Inhabited (t21Car t) := by
  cases t <;> unfold t21Car <;> infer_instance

/-- Default distributions of the test: uniform on `coin`, a point mass elsewhere. -/
noncomputable def t21Dist : (t : T21Ty) → PMF (t21Car t)
  | .coin => PMF.uniformFintype Bool
  | .biased => PMF.pure true
  | .idx => PMF.pure (0 : ℕ)

/-- The signature of the test: the Boolean constants are the function symbols. -/
noncomputable def t21Sig : CvSig where
  Ty := T21Ty
  Car := t21Car
  dist := t21Dist
  Fn := Bool
  dom := fun _ => []
  cod := fun _ => .coin
  interp := fun c _ => ⟨.coin, (c : Bool)⟩
  boolTy := .coin
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The uniform codes of the test: `coin` only. -/
noncomputable def t21Unif : UnifCodes t21Sig
  | .coin => some (@UnifCode.mk t21Sig T21Ty.coin (inferInstanceAs (Fintype Bool))
      (inferInstanceAs (Nonempty Bool)) rfl)
  | _ => none

/-- The numbering of the imported operations of a game: there is none. -/
def t21Num : (ImpSig.empty t21Sig).Op → ℕ := fun q => Empty.elim q

/-- A draw from the uniform type is `RawCode.sample` in the image. -/
theorem t21_sample_uniform (ρ : ParamVal) (s : HSt t21Sig) :
    rawH (Imp := ImpSig.empty t21Sig) ρ t21Unif t21Num (.sample T21Ty.coin) s =
      .bind (@RawCode.sample (t21Sig.Car T21Ty.coin) (inferInstanceAs (Fintype Bool))
        (inferInstanceAs (Nonempty Bool))) fun v => .ret (v, s) :=
  rfl

/-- A draw from the biased type is an `embed` of its distribution in the image. -/
theorem t21_sample_biased (ρ : ParamVal) (s : HSt t21Sig) :
    rawH (Imp := ImpSig.empty t21Sig) ρ t21Unif t21Num (.sample T21Ty.biased) s =
      .embed (liftPMF ((t21Sig.dist T21Ty.biased).map fun v => (v, s))) :=
  rfl

/-- The interface of the test: one oracle without arguments returning a Boolean. -/
def t18Iface : CvIface where
  Orc := Unit
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg := fun _ => Unit
  Res := fun _ => Bool
  Ev := Unit
  decEv := inferInstance

/-- The decoding of a returned Boolean. -/
def t18DecBool : List (Val t21Sig) → Bool
  | [⟨.coin, b⟩] => b
  | _ => false

/-- The encodings of the test. -/
def t18Enc : ExportEnc t21Sig t18Iface where
  idx _ _ := []
  arg _ _ := []
  res _ vs := t18DecBool vs
  ev e _ := Empty.elim e

/-- The game of the test: `O() := x0 <-R coin; return(x0)`. -/
def t18Game : Game t21Sig t18Iface where
  init := []
  cells := []
  oracles := .decl () [] (.sample 0 T21Ty.coin (.ret [.var 0 []] 0))
  sites := []

/-- The deep image of the game exports one operation. -/
theorem t18_exports (ρ : ParamVal) :
    (t18Game.toDeep ρ t21Unif t21Num t18Enc).exports.ops =
      [(0, DeepDom t21Sig t18Iface, DeepCod t21Sig t18Iface)] :=
  rfl

/-- The game of the deep image and the reference game realize one another at distance `0`. -/
theorem t18_agree (ρ : ParamVal) :
    Realizes (t18Game.game ρ t18Enc).sys (t18Game.deepGame ρ t21Unif t21Num t18Enc).sys
        (fun _ _ => 0) ∧
      Realizes (t18Game.deepGame ρ t21Unif t21Num t18Enc).sys (t18Game.game ρ t18Enc).sys
        (fun _ _ => 0) :=
  Pkg.toDeep_agree ρ t21Unif t21Num t18Enc t18Game

end CatCrypt.GameLang.DeepTest
