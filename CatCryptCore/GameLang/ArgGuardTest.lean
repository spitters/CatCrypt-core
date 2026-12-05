/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF
public import CatCryptCore.ForMathlib.PMFUniformDefs

/-!
# Tests of guards on arguments

A game with one oracle whose guard reads its argument:

```
put(x0 : bool) [x0] := return(x0) [site 1]
```

A call of `put` with the argument `false` is refused: the step leaves the configuration as it
is, so the game state is unchanged and the instance stays unused (`ag_refused`,
`ag_refused_unused`). From the configuration after that refused call, the call of `put` with the
argument `true` is accepted (`ag_accepted_later`). The guard is well formed under the facts of the
arguments (`ag_wfB`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ArgGuardTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete

/-- Type codes of the test: Booleans and replication indices. -/
inductive AgTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the test. -/
def agCar : AgTy → Type
  | .bool => Bool
  | .idx => ℕ

instance (t : AgTy) : DecidableEq (agCar t) := by
  cases t <;> unfold agCar <;> infer_instance

instance (t : AgTy) : Inhabited (agCar t) := by
  cases t <;> unfold agCar <;> infer_instance

/-- The default distributions of the test: a fair bit, and the index `0`. -/
noncomputable def agDist : (t : AgTy) → PMF (agCar t)
  | .bool => (PMF.uniformFintype Bool : PMF Bool)
  | .idx => (PMF.pure 0 : PMF ℕ)

/-- The signature of the test: the Boolean constants are the function symbols. -/
noncomputable abbrev agSig : CvSig where
  Ty := AgTy
  Car := agCar
  dist := agDist
  Fn := Bool
  dom := fun _ => []
  cod := fun _ => .bool
  interp := fun c _ => ⟨.bool, (c : Bool)⟩
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The oracle of the test. -/
inductive AgOrc
  /-- The oracle whose guard reads its argument. -/
  | put
  deriving DecidableEq

/-- The interface of the test: `put` takes a Boolean and returns a Boolean. -/
abbrev agIface : CvIface where
  Orc := AgOrc
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg := fun _ => Bool
  Res := fun _ => Bool
  Ev := Unit
  decEv := inferInstance

/-- The decoding of a returned Boolean. -/
def agDecBool : List (Val agSig) → Bool
  | [⟨.bool, b⟩] => b
  | _ => false

/-- The encodings of the test: the argument of `put` is one Boolean value. -/
def agEnc : ExportEnc agSig agIface where
  idx _ _ := []
  arg _ b := [⟨AgTy.bool, (b : Bool)⟩]
  res _ vs := agDecBool vs
  ev _ _ := ()

/-- The game of the test: `put(x0 : bool) [x0] := return(x0)`. -/
noncomputable def agGame : Game agSig agIface where
  init := []
  cells := []
  oracles := .decl AgOrc.put [(0, AgTy.bool)] (.ret [.var 0 []] 1) [.var 0 []]
  sites := []

/-- The parameter values of the test. -/
def agRho : ParamVal := fun _ => 0

/-- The denoted game of the test. -/
noncomputable abbrev agG : CvGame agIface := agGame.game agRho agEnc

/-- The call of `put` with the argument `b`. -/
abbrev agCall (b : Bool) : CvCall agIface := ⟨AgOrc.put, (), b⟩

/-- The instance of `put` exists at the initial state. -/
theorem ag_inst :
    agGame.inst? agRho agGame.initSt.avail AgOrc.put (agEnc.idx AgOrc.put ()) =
      some ([], [(0, AgTy.bool)], .ret [.var 0 []] 1) := by
  simp [Pkg.inst?, Pkg.siteList, agGame, Pkg.initSt, Pkg.oset?, OSet.inst?, agEnc]

/-- The guard of `put` holds on the argument `b` exactly when `b` is true. -/
theorem ag_guardOk (b : Bool) :
    agGame.guardOk agRho agGame.initSt.mem agGame.initSt.avail AgOrc.put
      (agEnc.idx AgOrc.put ()) (agEnc.arg AgOrc.put b) = b := by
  cases b <;> rfl

/-- The call of `put` with the argument `false` is refused at the initial configuration. -/
theorem ag_blocked_false : agG.blocked agG.sys.init (agCall false) = true := by
  simp [CvGame.blocked, CvGame.sys, Pkg.den, ag_inst, ag_guardOk]

/-- **A refused call changes nothing.** The step of the call of `put` with the argument `false`
returns the initial configuration and no output. -/
theorem ag_refused :
    agG.sys.step agG.sys.init (agCall false) = SPComp.pure (agG.sys.init, (none, [])) :=
  sys_step_blocked agG _ _ ag_blocked_false

/-- Test: after the refused call, whose configuration is the initial one (`ag_refused`), the
instance of `put` is unused. -/
theorem ag_refused_unused : (agG.sys.init : CvConf agG).used AgOrc.put () = false := rfl

/-- **The call succeeds later.** At the configuration after the refused call, the call of `put`
with the argument `true` is not refused. -/
theorem ag_accepted_later : agG.blocked agG.sys.init (agCall true) = false := by
  simp [CvGame.blocked, CvGame.sys, Pkg.den, ag_inst, ag_guardOk]

/-- The type environment of the test: the argument `x0` is a Boolean. -/
abbrev agT : TyEnv agSig := ⟨[(0, AgTy.bool)], []⟩

/-- The guard reads the argument `x0`, which is defined under the facts of the arguments. -/
theorem ag_guard_rdOk : (Exp.var 0 [] : Exp agSig).rdOk (varFacts [] [0]) [] = true := by
  decide

/-- Without the facts of the arguments the read of `x0` by the guard is not allowed. -/
theorem ag_guard_rdOk_nil : (Exp.var 0 [] : Exp agSig).rdOk [] [] = false := by
  decide

/-- The oracle set of the test is well formed, with the site of its `return` at the empty
context. -/
theorem ag_wfB :
    agGame.oracles.wfB agT (fun _ => some { cur := [], facts := [], arr := [] }) [] [] = true := by
  decide

end CatCrypt.GameLang.ArgGuardTest
