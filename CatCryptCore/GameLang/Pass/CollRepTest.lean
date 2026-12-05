/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollRep

/-!
# Tests of the collisions of replicated draws

A signature with a table of two Boolean entries, read at the slot of an index value, and two games
over it, with the table `r₀` drawn at the first activation:

```
tests:   O(a₅, b₆ : idx, y₇ : ent) := z₈ <- eq(f(at(r₀, a₅)), y₇);
                                      z₉ <- eq(f(at(r₀, a₅)), f(at(r₀, b₆))); return (z₈, z₉)
result:  O(a₅, b₆, y₇)             := z₈ <- false(); z₉ <- eq(slot(a₅), slot(b₆)); return (z₈, z₉)

pairs:   O(a₅, b₆, y₇) := z₈ <- at(r₀, a₅); z₉ <- eq(f(at(r₀, a₅)), f(at(r₀, b₆))); return (z₈, z₉)
result:  O(a₅, b₆, y₇) := z₈ <- at(r₀, a₅); z₉ <- eq(slot(a₅), slot(b₆));         return (z₈, z₉)
```

## Main results

* `tSig`, `tCert`, `tIface`, `tEnc` — the signature, the certificate, the interface and its
  encodings.
* `t_simplifyCollRep`, `t_simplifyCollRep_sound` — the tests without the draws read, and the bound
  of the step.
* `t_simplifyCollPair`, `t_simplifyCollPair_sound` — the pairs with the draws read, and the bound
  `C(2, 2) · P_f` of the step.
* `t_simplifyCollRep_refused` — the step refuses a game that reads the table outside a test.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CollRepTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- Type codes of the test: Booleans, replication indices, tables and entries. -/
inductive TTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Tables of two entries. -/
  | tbl
  /-- Entries. -/
  | ent
  deriving DecidableEq

/-- Carriers of the test. -/
def tCar : TTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .tbl => Bool × Bool
  | .ent => Bool

instance (t : TTy) : DecidableEq (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

instance (t : TTy) : Inhabited (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

/-- Function symbols of the test: equality, `false`, the read of a table, the function of the
collisions and the slot of an index. -/
inductive TFn
  /-- Equality of values. -/
  | eq
  /-- The constant `false`. -/
  | ff
  /-- The entry of a table at an index. -/
  | at
  /-- The function of the collisions. -/
  | f
  /-- The slot of an index. -/
  | slot
  deriving DecidableEq

/-- The slot of an index: `0` at slot `0`, every other index at slot `1`. -/
def tSlotNat (k : ℕ) : Fin 2 := if k = 0 then 0 else 1

/-- The slot of a value: the index `0` at slot `0`, every other value at slot `1`. -/
def tSlot : ((t : TTy) × tCar t) → Fin 2
  | ⟨.idx, k⟩ => tSlotNat k
  | _ => 1

/-- The entry of a table at a slot. -/
def tEntry (x : tCar .tbl) (i : Fin 2) : tCar .ent := if i = 0 then x.1 else x.2

/-- The interpretation of the function symbols; `f` is the identity on entries. -/
def tInterp : TFn → List ((t : TTy) × tCar t) → (t : TTy) × tCar t
  | .eq, [a, b] => ⟨.bool, decide (a = b)⟩
  | .ff, _ => ⟨.bool, false⟩
  | .at, [⟨.tbl, x⟩, a] => ⟨.ent, tEntry x (tSlot a)⟩
  | .f, [⟨.ent, v⟩] => ⟨.ent, v⟩
  | .slot, [a] => ⟨.idx, ((tSlot a : ℕ) : ℕ)⟩
  | _, _ => ⟨.bool, false⟩

/-- The signature of the test; every type is drawn at its default element. -/
noncomputable def tSig : CvSig where
  Ty := TTy
  Car := tCar
  dist := fun _ => PMF.pure default
  Fn := TFn
  dom := fun _ => []
  cod := fun _ => .ent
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

/-- The certificate: the table `r₀` of two entries, `f` the identity. -/
noncomputable def tCert : CollRepCert tSig where
  r := 0
  T := TTy.tbl
  t := TTy.ent
  n := 2
  slot := tSlot
  entry := tEntry
  atF := TFn.at
  at_interp _ _ := rfl
  fF := TFn.f
  g v := ⟨TTy.ent, v⟩
  f_interp _ := rfl
  eqF := TFn.eq
  eq_interp _ _ := rfl
  falseF := TFn.ff
  false_interp := rfl
  slotF := TFn.slot
  slot_interp _ := rfl
  entry_dist i := by
    change (PMF.pure (default : Bool × Bool)).map (fun x => tEntry x i) = PMF.pure (default : Bool)
    refine (PMF.pure_map _ _).trans ?_
    fin_cases i <;> rfl
  indep i j _ := by
    change (PMF.pure (default : Bool × Bool)).map (fun x => (tEntry x i, tEntry x j)) =
      (PMF.pure (default : Bool)).bind fun a => (PMF.pure (default : Bool)).map fun b => (a, b)
    simp only [PMF.pure_bind, PMF.pure_map]
    refine (PMF.pure_map _ _).trans ?_
    fin_cases i <;> fin_cases j <;> rfl

/-- The interface of the test: one oracle from two indices and an entry to two Booleans. -/
def tIface : CvIface where
  Orc := Unit
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg _ := ℕ × ℕ × Bool
  Res _ := Bool × Bool
  Ev := Unit
  decEv := inferInstance

/-- The oracle names of the test interface are finite. -/
instance : Finite tIface.Orc := inferInstanceAs (Finite Unit)

/-- The decoding of two returned values. -/
def tDecPair : List (Val tSig) → Bool × Bool
  | [⟨.bool, a⟩, ⟨.bool, b⟩] => (a, b)
  | [⟨.ent, a⟩, ⟨.bool, b⟩] => (a, b)
  | _ => (false, false)

/-- The encodings of the test. -/
def tEnc : ExportEnc tSig tIface where
  idx _ _ := []
  arg _ abv := [⟨TTy.idx, abv.1⟩, ⟨TTy.idx, abv.2.1⟩, ⟨TTy.ent, abv.2.2⟩]
  res _ vs := tDecPair vs
  ev _ _ := ()

/-- `f(at(r₀, x))`. -/
noncomputable def fAt0 (x : Var) : Exp tSig := .app TFn.f [.app TFn.at [.var 0 [], .var x []]]

/-- The arguments of the oracle of the test games. -/
def tArgs : List (Var × tSig.Ty) := [(5, TTy.idx), (6, TTy.idx), (7, TTy.ent)]

/-- The game with the tests: `z₈ <- eq(f(at(r₀, a₅)), y₇); z₉ <- eq(f(at(r₀, a₅)), f(at(r₀, b₆)))`. -/
noncomputable def tGame : Game tSig tIface where
  init := [(0, TTy.tbl)]
  cells := []
  oracles := .decl () tArgs
    (.assign 8 (.app TFn.eq [fAt0 5, .var 7 []])
      (.assign 9 (.app TFn.eq [fAt0 5, fAt0 6]) (.ret [.var 8 [], .var 9 []] 0)))
  sites := []

/-- The game with the tests eliminated: `z₈ <- false(); z₉ <- eq(slot(a₅), slot(b₆))`. -/
noncomputable def tGame' : Game tSig tIface where
  init := []
  cells := []
  oracles := .decl () tArgs
    (.assign 8 (.app TFn.ff [])
      (.assign 9 (.app TFn.eq [.app TFn.slot [.var 5 []], .app TFn.slot [.var 6 []]])
        (.ret [.var 8 [], .var 9 []] 0)))
  sites := []

/-- **Test of `simplifyCollRep`.** The test against the argument becomes `false()`, the test of
two entries becomes the test of their slots, and the draw of the table is removed. -/
theorem t_simplifyCollRep : tCert.simplifyCollRep tGame = some tGame' := by decide

/-- **Test of `simplifyCollRep_sound`.** The bound is the number of tests times `P_f`. -/
theorem t_simplifyCollRep_sound (ρ : ParamVal)
    (m : (ζ : Type) → Env (Strat ζ (CvCall tIface) (CvOut tIface)) ζ → ℕ)
    (hm : ∀ ζ Z, (((assignCtx tCert.collRepEquiv tCert.repMatch tGame).den ρ tEnc).prot.reduction
      Z).IsQueryBound (m ζ Z)) :
    Realizes (tGame.game ρ tEnc).sys (tGame'.game ρ tEnc).sys
      fun ζ Z => (m ζ Z : ℝ≥0∞) * tCert.collP :=
  tCert.simplifyCollRep_sound ρ tEnc t_simplifyCollRep m hm

/-- The game with the table read: `z₈ <- at(r₀, a₅); z₉ <- eq(f(at(r₀, a₅)), f(at(r₀, b₆)))`. -/
noncomputable def tPairGame : Game tSig tIface where
  init := [(0, TTy.tbl)]
  cells := []
  oracles := .decl () tArgs
    (.assign 8 (.app TFn.at [.var 0 [], .var 5 []])
      (.assign 9 (.app TFn.eq [fAt0 5, fAt0 6]) (.ret [.var 8 [], .var 9 []] 0)))
  sites := []

/-- The game with the pair eliminated: `z₈ <- at(r₀, a₅); z₉ <- eq(slot(a₅), slot(b₆))`. -/
noncomputable def tPairGame' : Game tSig tIface where
  init := [(0, TTy.tbl)]
  cells := []
  oracles := .decl () tArgs
    (.assign 8 (.app TFn.at [.var 0 [], .var 5 []])
      (.assign 9 (.app TFn.eq [.app TFn.slot [.var 5 []], .app TFn.slot [.var 6 []]])
        (.ret [.var 8 [], .var 9 []] 0)))
  sites := []

/-- **Test of `simplifyCollPair`.** The test of two entries becomes the test of their slots; the
read of the table stays. -/
theorem t_simplifyCollPair : tCert.simplifyCollPair tPairGame = some tPairGame' := by decide

/-- **Test of `simplifyCollPair_sound`.** The bound is `C(2, 2) · P_f = P_f`. -/
theorem t_simplifyCollPair_sound (ρ : ParamVal) :
    Realizes (tPairGame.game ρ tEnc).sys (tPairGame'.game ρ tEnc).sys
      fun _ _ => ((Nat.choose 2 2 : ℕ) : ℝ≥0∞) * tCert.collP :=
  tCert.simplifyCollPair_sound ρ tEnc t_simplifyCollPair

/-- **Negative test.** `simplifyCollRep` refuses the game that reads the table outside a test:
the table would occur in the context. -/
theorem t_simplifyCollRep_refused : tCert.simplifyCollRep tPairGame = none := by decide

end CatCrypt.GameLang.CollRepTest
