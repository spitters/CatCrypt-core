/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation

/-!
# Tests of the reference denotation: an oracle defined at two sites

A game whose oracle `start(b)` returns to site `1` when `b` holds and to site `2` otherwise; both
sites define the oracle `O`, which returns `true` at site `1` and `false` at site `2`.

```
start(b : bool) := if b then return() [site 1] else return() [site 2]
site 1: O() := return(true)
site 2: O() := return(false)
```

## Main results

* `t3Sig`, `t3Iface`, `t3Enc`, `t3Game` — the signature, the interface, the encodings and the
  game.
* `t3_site` — after `start(b)`, the oracle `O` is available, the site of the branch taken holds
  it, and the call of `O` runs the body of that site.

A second game tests guards: `get` is guarded by the definedness of an array that `set` defines.

```
set() := x5 <- true; yield
get() [defined(x5)] := return(x5)
```

* `t4_refused` — at the start the call of `get` is refused and leaves the configuration, so the
  instance stays unused.
* `t4_accepted` — `get` is unavailable at the start, available after `set`, and returns `true`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.DenotationTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

/-- Type codes of the test: Booleans and replication indices. -/
inductive T3Ty
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the test. -/
def t3Car : T3Ty → Type
  | .bool => Bool
  | .idx => ℕ

instance (t : T3Ty) : DecidableEq (t3Car t) := by
  cases t <;> unfold t3Car <;> infer_instance

instance (t : T3Ty) : Inhabited (t3Car t) := by
  cases t <;> unfold t3Car <;> infer_instance

/-- The signature of the test: the Boolean constants are the function symbols. -/
noncomputable def t3Sig : CvSig where
  Ty := T3Ty
  Car := t3Car
  dist := fun _ => PMF.pure default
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

/-- Oracles of the test. -/
inductive T3Orc
  /-- The oracle choosing the site. -/
  | start
  /-- The oracle defined at both sites. -/
  | O
  deriving DecidableEq

/-- The interface of the test: `start` takes a Boolean, `O` returns one. -/
def t3Iface : CvIface where
  Orc := T3Orc
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg | .start => Bool | .O => Unit
  Res | .start => Unit | .O => Bool
  Ev := Unit
  decEv := inferInstance

/-- The decoding of a returned Boolean. -/
def t3DecBool : List (Val t3Sig) → Bool
  | [⟨.bool, b⟩] => b
  | _ => false

/-- The encodings of the test. -/
def t3Enc : ExportEnc t3Sig t3Iface where
  idx _ _ := []
  arg
    | .start, b => [⟨T3Ty.bool, (b : Bool)⟩]
    | .O, _ => []
  res
    | .start, _ => ()
    | .O, vs => t3DecBool vs
  ev _ _ := ()

/-- The game of the test; the argument of `start` is the variable `0`. -/
noncomputable def t3Game : Game t3Sig t3Iface where
  init := []
  cells := []
  oracles := .decl T3Orc.start [(0, T3Ty.bool)] (.ite (.var 0 []) (.ret [] 1) (.ret [] 2))
  sites := [(1, .decl T3Orc.O [] (.ret [.app true []] 3)),
    (2, .decl T3Orc.O [] (.ret [.app false []] 3))]

/-- **Test T3.** After `start(b)`, the oracle `O` is available, the oracle set of the site of the
branch taken is available at the empty index list, and the call of `O` returns `b`: the body run
is the one of the site of the branch taken. -/
theorem t3_site (b : Bool) :
    ((t3Game.den (fun _ => 0) t3Enc).body (t3Game.den (fun _ => 0) t3Enc).init T3Orc.start ()
        b).bind (fun r =>
      ((t3Game.den (fun _ => 0) t3Enc).body r.1 T3Orc.O () ()).bind fun r' =>
        .ret ((t3Game.den (fun _ => 0) t3Enc).avail r.1 T3Orc.O (),
          r.1.avail (some (if b then 1 else 2)) [], r'.2.1)) =
      (.ret (true, some [], .ret b) :
        OracleAdv Empty Empty (Bool × Option IdxEnv × CvRet Bool)) := by
  cases b <;> rfl

/-- Oracles of the guard test. -/
inductive T4Orc
  /-- The oracle defining the array `5`. -/
  | set
  /-- The oracle guarded by the definedness of the array `5`. -/
  | get
  deriving DecidableEq

/-- The interface of the guard test: no arguments, `get` returns a Boolean. -/
def t4Iface : CvIface where
  Orc := T4Orc
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg := fun _ => Unit
  Res | .set => Unit | .get => Bool
  Ev := Unit
  decEv := inferInstance

/-- The encodings of the guard test. -/
def t4Enc : ExportEnc t3Sig t4Iface where
  idx _ _ := []
  arg _ _ := []
  res
    | .set, _ => ()
    | .get, vs => t3DecBool vs
  ev _ _ := ()

/-- The game of the guard test: `set` defines the array `5`, and `get`, guarded by the
definedness of `5`, returns it. -/
noncomputable def t4Game : Game t3Sig t4Iface where
  init := []
  cells := []
  oracles := .par (.decl T4Orc.set [] (.assign 5 (.app true []) .yield))
    (.decl T4Orc.get [] (.ret [.var 5 []] 3) [.isDef 5 []])
  sites := []

/-- The call of `get` in the guard test. -/
def t4Get : CvCall t4Iface := ⟨T4Orc.get, (), ()⟩

/-- **Test T4, refusal.** At the start, `get` is unavailable, since the array `5` is undefined:
its call is refused and leaves the configuration, and with it the instance, unchanged. -/
theorem t4_refused :
    (t4Game.game (fun _ => 0) t4Enc).sys.step (t4Game.game (fun _ => 0) t4Enc).sys.init t4Get =
      SPComp.pure ((t4Game.game (fun _ => 0) t4Enc).sys.init, (none, [])) :=
  sys_step_blocked _ _ _ rfl

/-- **Test T4, acceptance.** `get` is refused at the start (its instance exists, its guard fails)
and accepted after `set` has defined the array `5`; its call then returns `true`. -/
theorem t4_accepted :
    ((t4Game.den (fun _ => 0) t4Enc).body (t4Game.den (fun _ => 0) t4Enc).init T4Orc.set ()
        ()).bind (fun r =>
      ((t4Game.den (fun _ => 0) t4Enc).body r.1 T4Orc.get () ()).bind fun r' =>
        .ret ((t4Game.den (fun _ => 0) t4Enc).avail (t4Game.den (fun _ => 0) t4Enc).init
            T4Orc.get () &&
            (t4Game.den (fun _ => 0) t4Enc).acc (t4Game.den (fun _ => 0) t4Enc).init
              T4Orc.get () (),
          (t4Game.den (fun _ => 0) t4Enc).avail r.1 T4Orc.get () &&
            (t4Game.den (fun _ => 0) t4Enc).acc r.1 T4Orc.get () (), r'.2.1)) =
      (.ret (false, true, .ret true) :
        OracleAdv Empty Empty (Bool × Bool × CvRet Bool)) := by
  rfl

end CatCrypt.GameLang.DenotationTest
