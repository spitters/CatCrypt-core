/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Early
public import CatCryptCore.Crypto.UCGlobal
public import CatCryptCore.Crypto.UCPullback
public import CatCryptCore.Crypto.TraceEqLaws
public import CatCryptCore.ForMathlib.PMFUniform
public import CatCryptCore.Squirrel.GameLang.Sig
public import CatCryptCore.Squirrel.State.Hist
public import CatCryptCore.Squirrel.BadTransfer

/-!
# A Squirrel protocol with cells as a package of the game language

The package `P.toPkg` of a protocol `P : SqProtoS N F A C` has one oracle per action instance
`(a, i)`, without replication. The instance is available when every instance it depends on has
run: its guard is the list of the tests `isDef done[b, j]` over the instances `(b, j)` with
`P.dep a i b j`. The condition of the instance is not a guard: the body computes
`exec := exec ∧ cond` in a package cell, as `stepKS` does, so that a failed condition consumes
the instance. The names are the draws of the first activation, one per name `n[i]`; a protocol
cell `r` is a value cell with an assignment flag, read as the initial term of `r` while the flag
is false.

## Main results

* `sqIface`, `sqEnc` — the interface (an oracle per action instance, the argument the input,
  the result the value of `exec` and the output, the events the entries of the history) and
  its encoding as values of `sqSig`.
* `SqProtoS.body`, `SqProtoS.guard`, `SqProtoS.toPkg` — the body and the guard of an
  instance, and the package.
* `SqProtoS.toPkg_earlyB` — the package is in the early-sampling fragment.
* `SqProtoS.initDist_toPkg` — the draws of the first activation are the values of the names
  under a uniformly drawn valuation (`nameKey`).
* `SqProtoS.toPkg_avail` — an instance is available exactly when every instance it depends on
  has run, read off the `done` arrays.
* `sqAdapter`, `SqProtoS.sysS`, `SqProtoS.keyedS` — the adapter between the events and outputs
  of Squirrel and the calls and outputs of the package, and the system and the keyed system of
  the protocol read from the package.
* `CellsEnc`, `NamesEnc`, `entryBinds` — memories whose cells encode a store, whose name arrays
  hold a valuation, and the writes of the history arrays of an entry.
* `SqProtoS.eval_toExp` — a term of the protocol, as an expression, evaluates to its value at a
  memory that encodes the valuation, the input and the store.
* `SqProtoS.body_detRun` — the body of an instance runs deterministically (`Body.detRun`) to the
  `exec` value and output of the entry of the event (`SqProtoS.entryOf`), its event, and a memory
  whose cells encode the store after the step.
* `SqProtoS.toPkg_body_run` — a call of the oracle of an enabled instance, from a state whose
  initial draws have run, is the point mass at the result of `stepKS`, the event of its entry
  and the state with the memory after the body.
* `SqProtoS.MemEnc`, `SqProtoS.Inv` — a memory that encodes a valuation and a history, and the
  invariant relating a configuration of the package to a history.
* `SqProtoS.keyedS_step_hist` — at a configuration of the invariant, a step of the keyed system
  of the package is the point mass at a configuration of the invariant after the step `stepKS`,
  with its output.
* `SqProtoS.toPkg_hist` — the run of the keyed system on any events reaches a configuration of
  the invariant at the history of `stepKS` on the same events.
* `SqProtoS.keyedS_indist_stepSys`, `SqProtoS.view_keyedS_stepSys` — with the key of a
  valuation, the keyed system of the package realizes at distance `0` the system of the steps
  `stepKS` (`SqProtoS.stepSys`), and the two have the same views.
* `SqProtoS.lazy_step_map`, `SqProtoS.view_sysS` — the lazily keyed system of the package steps
  as the system of the package, read through `SqProtoS.lazyConf`, so the view of the system is
  the average over the valuations of the views of the keyed system.
* `SqProtoS.valOf`, `SqProtoS.absS` — the valuation held by a configuration and its Squirrel
  state: the valuation, the history of its log and the store after that history.
* `SqProtoS.prBad_sysS_eq` — a bad event of Squirrel states read at the configurations of the
  system, as an average over the valuations of the bad event of the steps `stepKS`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-! ## Constant expressions and decoders -/

/-- The Boolean `b` as an expression of `sqSig`. -/
def sqBoolE (b : Bool) : Exp (sqSig N F) := .app (SqFn.bool b) []

/-- The empty message as an expression of `sqSig`: the first projection of a Boolean. -/
def sqEmptyE : Exp (sqSig N F) := .app SqFn.fst [sqBoolE false]

/-- The conditional `if c then t else u` as an expression of `sqSig`. -/
def sqIteE (c t u : Exp (sqSig N F)) : Exp (sqSig N F) := .app SqFn.ite [c, t, u]

/-- A value of a replication index as a number; `0` at a value of another type. -/
def asIdx : (t : SqTy N) × t.Car F → ℕ
  | ⟨.idx, n⟩ => n
  | _ => 0

/-- The action instance of a code (`ActSig.instCode`); `none` beyond the number of instances. -/
noncomputable def ActSig.decodeInst (A : ActSig) (n : ℕ) : Option ((a : A.Act) × A.Ix a) :=
  if h : n < Fintype.card ((a : A.Act) × A.Ix a) then
    some ((Fintype.equivFin ((a : A.Act) × A.Ix a)).symm ⟨n, h⟩)
  else none

/-- Decoding the code of an action instance gives the instance. -/
theorem ActSig.decodeInst_instCode (A : ActSig) (x : (a : A.Act) × A.Ix a) :
    A.decodeInst (A.instCode x) = some x := by
  unfold ActSig.decodeInst ActSig.instCode
  simp only [Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]

/-! ## Variables -/

/-- The number of history variables of the action instances of `A`. -/
noncomputable abbrev ActSig.histVarCount (A : ActSig) : ℕ :=
  Fintype.card (SqHistVar × ((a : A.Act) × A.Ix a))

/-- History variables lie below `A.histVarCount`. -/
theorem ActSig.varCode_lt (A : ActSig) (k : SqHistVar) (x : (a : A.Act) × A.Ix a) :
    A.varCode k x < A.histVarCount :=
  (Fintype.equivFin _ (k, x)).isLt

/-- The variable of the name `n[i]`: above the history variables, at the position of `(n, i)`
in an enumeration of the names. -/
noncomputable def sqNameVar (A : ActSig) (n : (s : N.Sym) × N.Idx s) : Var :=
  A.histVarCount + Fintype.equivFin ((s : N.Sym) × N.Idx s) n

/-- The variable of the input argument of a call: above the name variables. -/
noncomputable def sqArgVar (N : NameSig) (A : ActSig) : Var :=
  A.histVarCount + Fintype.card ((s : N.Sym) × N.Idx s)

/-- The variable of the code argument of a call, the code of the called instance. -/
noncomputable def sqCodeVar (N : NameSig) (A : ActSig) : Var := sqArgVar N A + 1

/-- The temporary variable of the new value of the protocol cell `r`. -/
noncomputable def sqTmpVar (N : NameSig) (A : ActSig) (C : CellSig) (r : CRef C) : Var :=
  sqArgVar N A + 2 + Fintype.equivFin (CRef C) r

/-- The expression of the name `n[i]`: the read of its variable. -/
noncomputable def sqNameE (F : FunSig N) (A : ActSig) (s : N.Sym) (i : N.Idx s) :
    Exp (sqSig N F) :=
  .var (sqNameVar A ⟨s, i⟩) []

/-- The expression of the input of a call. -/
noncomputable def sqInpE (F : FunSig N) (A : ActSig) : Exp (sqSig N F) :=
  .var (sqArgVar N A) []

/-- The expression of the history variable `k` of the instance `x`. -/
noncomputable def sqHistE (F : FunSig N) (k : SqHistVar) (x : (a : A.Act) × A.Ix a) :
    Exp (sqSig N F) :=
  .var (A.varCode k x) []

/-! ## The interface and its encoding -/

/-- **The interface of the package of a protocol.** An oracle per action instance, without
replication; the argument is the input, the result the value of `exec` with the output, and an
event an entry of the history (`none` at an ill-formed event, which the package does not
raise). -/
noncomputable abbrev sqIface (F : FunSig N) (A : ActSig) : CvIface where
  Orc := (a : A.Act) × A.Ix a
  Idx _ := Unit
  fin _ := inferInstance
  decOrc := inferInstance
  decIdx _ := inferInstance
  Arg _ := SqMsg F
  Res _ := SqOut F
  Ev := Option (Entry A (SqMsg F))
  decEv := Classical.decEq _

/-- **The encoding of the interface.** No replication index; the arguments of a call of `x` on
the input `m` are `m` and the code of `x`; a result `[b, m]` is the value `b` of `exec` with the
output `m`; an event `[c, inp, ex, out]` is the entry of the instance of code `c`. -/
noncomputable def sqEnc (F : FunSig N) (A : ActSig) : ExportEnc (sqSig N F) (sqIface F A) where
  idx _ _ := []
  arg o m := [msgVal m, ⟨SqTy.idx, A.instCode o⟩]
  res _ vs := match vs with
    | [b, m] => (((asMsg b).isTrue, asMsg m) : SqOut F)
    | _ => ((false, .empty) : SqOut F)
  ev _ vs := match vs with
    | [c, inp, ex, out] => (A.decodeInst (asIdx c)).map fun x =>
        ({ act := x.1, ix := x.2, inp := asMsg inp, exec := (asMsg ex).isTrue,
           out := asMsg out } : Entry A (SqMsg F))
    | _ => none

/-- Bodies of the package of a protocol. -/
abbrev SqBody (N : NameSig) (F : FunSig N) := Body (sqSig N F) (ImpSig.empty (sqSig N F))

/-- The assignments of the bindings `l`, in order, then `k`. -/
def sqAssigns (l : List (Var × Exp (sqSig N F))) (k : SqBody N F) : SqBody N F :=
  l.foldr (fun b k => .assign b.1 b.2 k) k

/-- The cell writes of the bindings `l`, in order, then `k`. -/
def sqSetCells (l : List (CellId × Exp (sqSig N F))) (k : SqBody N F) : SqBody N F :=
  l.foldr (fun b k => .setCell b.1 b.2 k) k

/-- The assignments draw no random value. -/
@[simp] theorem sqAssigns_hasSample (l : List (Var × Exp (sqSig N F))) (k : SqBody N F) :
    (sqAssigns l k).hasSample = k.hasSample := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [sqAssigns, Body.hasSample] using ih

/-- The cell writes draw no random value. -/
@[simp] theorem sqSetCells_hasSample (l : List (CellId × Exp (sqSig N F))) (k : SqBody N F) :
    (sqSetCells l k).hasSample = k.hasSample := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [sqSetCells, Body.hasSample] using ih

/-! ## The package -/

/-- The end of a call of `x`: the event of its entry, and the return of its `exec` value and
its output. -/
noncomputable def sqFinE (F : FunSig N) (x : (a : A.Act) × A.Ix a) : SqBody N F :=
  .event () [.var (sqCodeVar N A) [], sqInpE F A, sqHistE F .exec x, sqHistE F .output x]
    (.ret [sqHistE F .exec x, sqHistE F .output x] 0)

namespace SqProtoS

variable (P : SqProtoS N F A C)

/-- The expression of the protocol cell `r`: its value cell when its flag is set, otherwise its
initial term, as `cellVal` reads a store. -/
noncomputable def cellE (r : CRef C) : Exp (sqSig N F) :=
  sqIteE (.cell (C.setCode r)) (.cell (C.valCode r))
    ((P.init r).toExp (sqNameE F A) sqEmptyE fun e => e.elim)

/-- The cells assigned by the instance `(a, i)`, with their update terms. -/
noncomputable def updList (a : A.Act) (i : A.Ix a) : List (CRef C × STm N F (CRef C)) :=
  (Finset.univ : Finset (CRef C)).toList.filterMap fun r => (P.upd a i r).map fun t => (r, t)

/-- **The body of the instance `x = (a, i)`.** It marks `x` done and records its input; the new
`exec` value is the old one conjoined with the condition, written to the `exec` cell and to the
`exec` array of `x`. When it is true, the output is computed, every assigned cell takes the
value of its update term (all read from the cells before the action, through temporaries) and
its flag is set; otherwise the output is empty. The call raises the event of its entry and
returns `exec` with the output. -/
noncomputable def body (x : (a : A.Act) × A.Ix a) : SqBody N F :=
  .assign (A.varCode .done x) (sqBoolE true) <|
  .assign (A.varCode .input x) (sqInpE F A) <|
  .assign (A.varCode .exec x)
    (sqIteE (.cell sqExecCell)
      (sqIteE ((P.cond x.1 x.2).toExp (sqNameE F A) (sqInpE F A) P.cellE)
        (sqBoolE true) (sqBoolE false))
      (sqBoolE false)) <|
  .setCell sqExecCell (sqHistE F .exec x) <|
  .ite (sqHistE F .exec x)
    (.assign (A.varCode .output x)
      ((P.out x.1 x.2).toExp (sqNameE F A) (sqInpE F A) P.cellE) <|
      sqAssigns ((P.updList x.1 x.2).map fun rt =>
        (sqTmpVar N A C rt.1, rt.2.toExp (sqNameE F A) (sqInpE F A) P.cellE)) <|
      sqSetCells ((P.updList x.1 x.2).flatMap fun rt =>
        [(C.valCode rt.1, .var (sqTmpVar N A C rt.1) []), (C.setCode rt.1, sqBoolE true)]) <|
      sqFinE F x)
    (.assign (A.varCode .output x) sqEmptyE (sqFinE F x))

/-- The guard of the instance `x = (a, i)`: every instance `(b, j)` it depends on is done. -/
noncomputable def guard (x : (a : A.Act) × A.Ix a) : List (Exp (sqSig N F)) :=
  ((Finset.univ.filter fun y : (b : A.Act) × A.Ix b => P.dep x.1 x.2 y.1 y.2 = true).toList).map
    fun y => .isDef (A.varCode .done y) []

/-- The argument variables of every oracle: the input and the code of the instance. -/
noncomputable def args : List (Var × (sqSig N F).Ty) :=
  [(sqArgVar N A, SqTy.msg), (sqCodeVar N A, SqTy.idx)]

/-- The oracle set of the instances `l`: one declaration per instance, with its guard. -/
noncomputable def osetOf (l : List ((a : A.Act) × A.Ix a)) :
    OSet (sqSig N F) (ImpSig.empty (sqSig N F)) (sqIface F A) :=
  l.foldr (fun x Q => .par (.decl x (args (N := N) (F := F) (A := A)) (P.body x) (P.guard x)) Q)
    .nil

/-- An enumeration of the names. -/
noncomputable def nameList (N : NameSig) : List ((s : N.Sym) × N.Idx s) :=
  (Finset.univ : Finset ((s : N.Sym) × N.Idx s)).toList

/-- **The package of a protocol with cells.** The first activation draws every name; the cells
are `exec` (initially true) and, for every protocol cell, a value cell and an assignment flag
(initially false); the initial oracle set has one oracle per action instance; the returns go to
a site with no oracle. -/
noncomputable def toPkg : Game (sqSig N F) (sqIface F A) where
  init := (nameList N).map fun n => (sqNameVar A n, SqTy.name n.1)
  cells := (sqExecCell, SqTy.msg, sqBoolE true) ::
    (Finset.univ : Finset (CRef C)).toList.flatMap fun r =>
      [(C.valCode r, SqTy.msg, sqEmptyE), (C.setCode r, SqTy.msg, sqBoolE false)]
  oracles := P.osetOf (Finset.univ : Finset ((a : A.Act) × A.Ix a)).toList
  sites := [(0, .nil)]

/-! ## The early-sampling fragment -/

/-- The body of an instance draws no random value. -/
theorem body_hasSample (x : (a : A.Act) × A.Ix a) : (P.body x).hasSample = false := by
  simp [body, sqFinE, Body.hasSample]

/-- **The package is in the early-sampling fragment.** -/
theorem toPkg_earlyB : P.toPkg.EarlyB = true := by
  have h : ∀ l, (P.osetOf l).hasSample = false := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simpa [osetOf, OSet.hasSample, body_hasSample] using ih
  simp [Pkg.EarlyB, toPkg, h, OSet.hasSample]

end SqProtoS

/-! ## The draws of the first activation -/

/-- The valuation `ν` with the name `n` set to `w`. -/
def NameVal.upd (ν : NameVal N) (n : (s : N.Sym) × N.Idx s) (w : N.Val n.1) : NameVal N :=
  Function.update ν n.1 (Function.update (ν n.1) n.2 w)

/-- The updated name has the new value. -/
@[simp] theorem NameVal.upd_self (ν : NameVal N) (n : (s : N.Sym) × N.Idx s) (w : N.Val n.1) :
    NameVal.upd ν n w n.1 n.2 = w := by
  simp [NameVal.upd]

/-- The other names keep their values. -/
theorem NameVal.upd_ne (ν : NameVal N) (n m : (s : N.Sym) × N.Idx s) (w : N.Val n.1)
    (h : m ≠ n) : NameVal.upd ν n w m.1 m.2 = ν m.1 m.2 := by
  obtain ⟨s, i⟩ := m
  obtain ⟨s', j⟩ := n
  by_cases hs : s = s'
  · subst hs
    have hij : i ≠ j := fun hij => h (by rw [hij])
    simp [NameVal.upd, hij]
  · simp [NameVal.upd, Function.update_of_ne hs]

/-- Updating a name to its own value. -/
theorem NameVal.upd_eq (ν : NameVal N) (n : (s : N.Sym) × N.Idx s) :
    NameVal.upd ν n (ν n.1 n.2) = ν := by
  simp [NameVal.upd]

/-- Updating a name twice. -/
theorem NameVal.upd_upd (ν : NameVal N) (n : (s : N.Sym) × N.Idx s) (w w' : N.Val n.1) :
    NameVal.upd (NameVal.upd ν n w) n w' = NameVal.upd ν n w' := by
  simp [NameVal.upd]

/-- **A uniform valuation is a uniform valuation with one name redrawn.** -/
theorem uniform_nameVal_eq_bind_upd (n : (s : N.Sym) × N.Idx s) :
    PMF.uniformFintype (NameVal N) =
      (PMF.uniformFintype (N.Val n.1)).bind fun w =>
        (PMF.uniformFintype (NameVal N)).map fun ν => NameVal.upd ν n w := by
  let E : N.Val n.1 × NameVal N ≃ NameVal N × N.Val n.1 :=
    { toFun := fun p => (NameVal.upd p.2 n p.1, p.2 n.1 n.2)
      invFun := fun q => (q.1 n.1 n.2, NameVal.upd q.1 n q.2)
      left_inv := fun p => by simp [NameVal.upd_upd, NameVal.upd_eq]
      right_inv := fun q => by simp [NameVal.upd_upd, NameVal.upd_eq] }
  have h : ((PMF.uniformFintype (N.Val n.1)).bind fun w =>
      (PMF.uniformFintype (NameVal N)).map fun ν => NameVal.upd ν n w) =
      ((PMF.uniformFintype (N.Val n.1 × NameVal N)).map E).map Prod.fst := by
    rw [PMF.map_comp, PMF.uniform_prod_eq_bind, PMF.map_bind]
    congr 1
    funext w
    rw [PMF.map_comp]
    rfl
  rw [h, PMF.uniformFintype_map_equiv E, PMF.map_uniform_fst]

/-- The value of the name `n` under the valuation `ν`, as a value of `sqSig`. -/
def sqNameVal (F : FunSig N) (ν : NameVal N) (n : (s : N.Sym) × N.Idx s) : Val (sqSig N F) :=
  ⟨SqTy.name n.1, ν n.1 n.2⟩

/-- The values of the names `L` under the valuation `ν`, as values of `sqSig`. -/
def nameKeyOf (F : FunSig N) (L : List ((s : N.Sym) × N.Idx s)) (ν : NameVal N) :
    List (Val (sqSig N F)) :=
  L.map fun n => sqNameVal F ν n

/-- The draws of distinct names `L`, at any variables, are the values of the names under a
uniform valuation. -/
theorem initDist_names (v : ((s : N.Sym) × N.Idx s) → Var) :
    ∀ L : List ((s : N.Sym) × N.Idx s), L.Nodup →
      initDist (S := sqSig N F) (L.map fun n => (v n, SqTy.name n.1)) =
        (PMF.uniformFintype (NameVal N)).map (nameKeyOf F L)
  | [], _ => by
    exact (PMF.map_const _ _).symm
  | n :: L, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, initDist, initDist_names v L h.2]
    conv_rhs => rw [uniform_nameVal_eq_bind_upd n, PMF.map_bind]
    refine congrArg (PMF.bind (PMF.uniformFintype (N.Val n.1))) (funext fun w => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext ν
    simp only [Function.comp_apply, nameKeyOf, sqNameVal, List.map_cons]
    refine congrArg₂ List.cons ?_ (List.map_congr_left fun m hm => ?_)
    · grind [NameVal.upd_self]
    · rw [NameVal.upd_ne ν n m w (fun hmn => h.1 (hmn ▸ hm))]

/-- The values of the names under the valuation `ν`, in the order of the draws of the package. -/
noncomputable def nameKey (F : FunSig N) (ν : NameVal N) : List (Val (sqSig N F)) :=
  nameKeyOf F (SqProtoS.nameList N) ν

namespace SqProtoS

variable (P : SqProtoS N F A C)

/-- **The draws of the first activation are a uniform valuation of the names.** -/
theorem initDist_toPkg :
    initDist P.toPkg.init = (PMF.uniformFintype (NameVal N)).map (nameKey F) :=
  initDist_names _ _ (Finset.nodup_toList _)

/-! ## Availability -/

/-- The instance `x` in the oracle set of the instances `l` has its declaration's guard. -/
theorem osetOf_guard? (ρ : ParamVal) (l : List ((a : A.Act) × A.Ix a))
    (x : (a : A.Act) × A.Ix a) :
    (P.osetOf l).guard? ρ [] x [] = if x ∈ l then some ([], P.guard x) else none := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y = x
    · subst hy; simp [osetOf, OSet.guard?]
    · simp only [osetOf, List.foldr_cons, OSet.guard?] at ih ⊢
      simp [hy, ih, List.mem_cons, Ne.symm hy]

/-- The instance `x` in the oracle set of the instances `l` has its declaration. -/
theorem osetOf_inst? (ρ : ParamVal) (l : List ((a : A.Act) × A.Ix a))
    (x : (a : A.Act) × A.Ix a) :
    (P.osetOf l).inst? ρ [] x [] =
      if x ∈ l then some ([], args (N := N) (F := F) (A := A), P.body x) else none := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y = x
    · subst hy; simp [osetOf, OSet.inst?]
    · simp only [osetOf, List.foldr_cons, OSet.inst?] at ih ⊢
      simp [hy, ih, List.mem_cons, Ne.symm hy]

/-- A Boolean value of `sqSig` is true exactly when the Boolean is. -/
theorem sq_boolVal_eq_true (b : Bool) :
    (sqSig N F).boolVal b = (sqSig N F).boolVal true ↔ b = true := by
  cases b
  · refine iff_of_false (fun h => ?_) Bool.false_ne_true
    change (⟨SqTy.msg, Msg.bool false⟩ : Val (sqSig N F)) = ⟨SqTy.msg, Msg.bool true⟩ at h
    cases h
  · exact iff_of_true rfl rfl

/-- **Availability of an instance.** At a state whose initial oracle set is available at the
empty index list, every instance `x` is available. -/
theorem toPkg_avail (ρ : ParamVal) (st : DenSt (sqSig N F)) (hst : st.avail none [] = some [])
    (x : (a : A.Act) × A.Ix a) : (P.toPkg.den ρ (sqEnc F A)).avail st x () = true := by
  simp [Pkg.den, sqEnc, Pkg.inst?, Pkg.siteList, hst, Pkg.oset?, toPkg, osetOf_inst?]

/-- **The argument check of an instance.** At a state whose initial oracle set is available at
the empty index list, a call of the instance `x` on any input is accepted exactly when every
instance it depends on has its `done` array defined. -/
theorem toPkg_acc (ρ : ParamVal) (st : DenSt (sqSig N F)) (hst : st.avail none [] = some [])
    (x : (a : A.Act) × A.Ix a) (m : (sqIface F A).Arg x) :
    (P.toPkg.den ρ (sqEnc F A)).acc st x () m =
      decide (∀ y : (b : A.Act) × A.Ix b, P.dep x.1 x.2 y.1 y.2 = true →
        (st.mem.arr (A.varCode .done y) []).isSome) := by
  have hg : P.toPkg.guard? ρ st.avail x [] = some ([], P.guard x) := by
    simp [Pkg.guard?, Pkg.siteList, hst, Pkg.oset?, toPkg, osetOf_guard?]
  have hi : P.toPkg.inst? ρ st.avail x [] =
      some ([], args (N := N) (F := F) (A := A), P.body x) := by
    simp [Pkg.inst?, Pkg.siteList, hst, Pkg.oset?, toPkg, osetOf_inst?]
  have hne : ∀ y : (b : A.Act) × A.Ix b,
      A.varCode .done y ∉ P.toPkg.init.map Prod.fst := by
    intro y hy
    simp only [toPkg, List.map_map, List.mem_map, Function.comp_apply] at hy
    obtain ⟨n, -, hn⟩ := hy
    have := A.varCode_lt .done y
    simp only [sqNameVar] at hn
    grind
  have hna : ∀ (y : (b : A.Act) × A.Ix b) (vs : List (Val (sqSig N F))),
      A.varCode .done y ∉ (((args (N := N) (F := F) (A := A)).map Prod.fst).zip vs).map
        Prod.fst := by
    intro y vs h
    obtain ⟨p, hp, hpy⟩ := List.mem_map.1 h
    have h1 := (List.of_mem_zip hp).1
    have hlt : A.varCode .done y < sqArgVar N A :=
      lt_of_lt_of_le (A.varCode_lt .done y) (Nat.le_add_right _ _)
    simp only [args, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1
    simp only [sqCodeVar] at h1
    grind
  simp only [Pkg.den, sqEnc, Pkg.guardOk, hg, Pkg.argBinds, hi]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Mem.guardHolds, guard, List.all_map, List.all_eq_true, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, decide_eq_true_eq]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  simp only [Exp.eval, Exp.evalList, sq_boolVal_eq_true]
  simp [Mem.env, Mem.write_arr_eq_of_not_mem _ _ _ _ (hna y _), Mem.erase, hne y]

end SqProtoS

/-! ## The adapter and the systems -/

/-- The call of the package for a Squirrel event: the instance, no index, the input. -/
def sqCall (e : SqEv F A) : CvCall (sqIface F A) := ⟨⟨e.act, e.ix⟩, (), e.inp⟩

/-- The Squirrel output of an output of the package: the result of a returned call, and
`(false, empty)` at a refused call, as `stepKS` answers an event that is not enabled. -/
def sqOutOf : CvOut (sqIface F A) → SqOut F
  | (some ⟨_, .ret r⟩, _) => r
  | _ => (false, .empty)

/-- **The adapter**: the environment pullback of the port relabelling by `sqCall` on events and
`sqOutOf` on outputs, from systems over the package's calls to systems over Squirrel events. -/
noncomputable def sqAdapter (F : FunSig N) (A : ActSig) :
    EnvPullback (CvCall (sqIface F A)) (CvOut (sqIface F A)) (SqEv F A) (SqOut F) :=
  (Open.mapPorts sqCall sqOutOf).toEnvPullback

namespace SqProtoS

variable (P : SqProtoS N F A C)

/-- The parameter values of the package: it has no parameter. -/
abbrev sqRho : ParamVal := fun _ => 0

/-- The game of the package of `P`. -/
noncomputable abbrev game : CvGame (sqIface F A) := P.toPkg.game sqRho (sqEnc F A)

/-- **The system of a protocol with cells, read from its package**: the system of the game
through the adapter. -/
noncomputable def sysS : Sys (CvConf P.game) (SqEv F A) (SqOut F) :=
  (sqAdapter F A).map P.game.sys

/-- **The keyed system of a protocol with cells, read from its package**: the keyed system of
the game (`Pkg.keyedOf`) with the key of the valuation `ν` (`nameKey`), on the ports of the
adapter. -/
noncomputable def keyedS :
    KeyedSys (NameVal N) (Unit × CvConf P.game) (SqEv F A) (SqOut F) where
  init := (P.toPkg.keyedOf sqRho (sqEnc F A)).init
  step ν t e := SPComp.map (fun q => (q.1, sqOutOf q.2))
    ((P.toPkg.keyedOf sqRho (sqEnc F A)).step (nameKey F ν) t (sqCall e))
  step₀ t e := SPComp.map (fun q => (q.1, sqOutOf q.2))
    ((P.toPkg.keyedOf sqRho (sqEnc F A)).step₀ t (sqCall e))
  uses t e := (P.toPkg.keyedOf sqRho (sqEnc F A)).uses t (sqCall e)

end SqProtoS

/-! ## The body of an instance as a step of the protocol -/

/-- Updates of a function along a list leave a point that no update names. -/
private theorem foldl_update_of_forall_ne {α γ β : Type} [DecidableEq α] (g : α × γ → β)
    (a : α) : ∀ (l : List (α × γ)) (c : α → β), (∀ b ∈ l, b.1 ≠ a) →
      l.foldl (fun c b => Function.update c b.1 (g b)) c a = c a
  | [], _, _ => rfl
  | b :: l, c, h => by
    rw [List.foldl_cons, foldl_update_of_forall_ne g a l _ fun b' hb' => h b' (by simp [hb'])]
    exact Function.update_of_ne (Ne.symm (h b (by simp))) _ _

/-- Updates of a function along a list that all give the point `a` the value `v`, at least
one of them, give it the value `v`. -/
private theorem foldl_update_of_forall_eq {α γ β : Type} [DecidableEq α] (g : α × γ → β)
    (a : α) (v : β) : ∀ (l : List (α × γ)) (c : α → β), (∃ b ∈ l, b.1 = a) →
      (∀ b ∈ l, b.1 = a → g b = v) →
      l.foldl (fun c b => Function.update c b.1 (g b)) c a = v
  | [], _, h, _ => by simp at h
  | b :: l, c, h, hv => by
    rw [List.foldl_cons]
    by_cases hl : ∃ b' ∈ l, b'.1 = a
    · exact foldl_update_of_forall_eq g a v l _ hl fun b' hb' => hv b' (by simp [hb'])
    · have hb : b.1 = a := by
        obtain ⟨b', hb', hfa⟩ := h
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hfa
        · exact absurd ⟨b', hb', hfa⟩ hl
      rw [foldl_update_of_forall_ne g a l _ fun b' hb' hfa => hl ⟨b', hb', hfa⟩, ← hb,
        Function.update_self]
      exact hv b (by simp) hb

/-- Name variables lie below the input variable. -/
theorem sqNameVar_lt_sqArgVar (n : (s : N.Sym) × N.Idx s) : sqNameVar A n < sqArgVar N A :=
  Nat.add_lt_add_left (Fintype.equivFin _ n).isLt _

/-- History variables lie below the input variable. -/
theorem varCode_lt_sqArgVar (k : SqHistVar) (x : (a : A.Act) × A.Ix a) :
    A.varCode k x < sqArgVar N A :=
  lt_of_lt_of_le (A.varCode_lt k x) (Nat.le_add_right _ _)

/-- The code variable lies below the temporary variables. -/
theorem sqCodeVar_lt_sqTmpVar (r : CRef C) : sqCodeVar N A < sqTmpVar N A C r :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

/-- Distinct protocol cells have distinct temporary variables. -/
theorem sqTmpVar_injective : Function.Injective (sqTmpVar N A C) := fun _ _ h =>
  (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

/-- The cells of the memory `m` encode the store `w`: the flag cell of every protocol cell is
whether it is assigned, and the value cell of an assigned cell holds its value. -/
def CellsEnc (w : SqStore F C) (m : Mem (sqSig N F)) : Prop :=
  ∀ r, m.cell (C.setCode r) = msgVal (.bool (w r).isSome) ∧
    ∀ v, w r = some v → m.cell (C.valCode r) = msgVal v

/-- The arrays of the names in the memory `m` hold their values under the valuation `ν`. -/
def NamesEnc (A : ActSig) (ν : NameVal N) (m : Mem (sqSig N F)) : Prop :=
  ∀ n, m.arr (sqNameVar A n) [] = some (sqNameVal F ν n)

/-- The value of the history variable `k` of the entry `E`: true for `done`, then its input,
its `exec` value and its output. -/
noncomputable def entryVal (E : Entry A (SqMsg F)) : SqHistVar → Val (sqSig N F)
  | .done => msgVal (.bool true)
  | .input => msgVal E.inp
  | .exec => msgVal (.bool E.exec)
  | .output => msgVal E.out

/-- The writes of the history arrays of the entry `E`, in the order of the body. -/
noncomputable def entryBinds (E : Entry A (SqMsg F)) : List (Var × Val (sqSig N F)) :=
  [SqHistVar.done, .input, .exec, .output].map fun k => (A.varCode k E.key, entryVal E k)

/-- The history arrays of an entry, once written, hold its values. -/
theorem entryBinds_arr_self (m : Mem (sqSig N F)) (E : Entry A (SqMsg F)) (k : SqHistVar) :
    (m.write [] (entryBinds E)).arr (A.varCode k E.key) [] = some (entryVal E k) := by
  refine Mem.write_arr_of_forall_eq _ _ _ _ _ ⟨(A.varCode k E.key, entryVal E k), ?_, rfl⟩ ?_
  · cases k <;> simp [entryBinds]
  · intro b hb heq
    obtain ⟨k', -, rfl⟩ := List.mem_map.1 hb
    obtain ⟨rfl, -⟩ := A.varCode_injective heq
    rfl

/-- The writes of the history arrays of an entry keep the other arrays. -/
theorem entryBinds_arr_ne (m : Mem (sqSig N F)) (E : Entry A (SqMsg F)) (v : Var)
    (hv : ∀ k, A.varCode k E.key ≠ v) : (m.write [] (entryBinds E)).arr v = m.arr v :=
  Mem.write_arr_eq_of_not_mem _ _ _ _ fun hx => by
    obtain ⟨b, hb, hbx⟩ := List.mem_map.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    exact hv k hbx

/-- The code of the instance `x` as a value of `sqSig`. -/
noncomputable def sqCodeVal (F : FunSig N) (A : ActSig) (x : (a : A.Act) × A.Ix a) :
    Val (sqSig N F) :=
  ⟨SqTy.idx, A.instCode x⟩

/-- A variable read at the empty index list. -/
theorem eval_var_nil (m : Mem (sqSig N F)) (v : Var) (a : Val (sqSig N F))
    (h : m.arr v [] = some a) : (Exp.var v [] : Exp (sqSig N F)).eval (m.env []) = a := by
  simp [Exp.eval, Exp.evalList, Mem.env, h]

/-- The expression of a name reads its value. -/
theorem eval_sqNameE (ν : NameVal N) (m : Mem (sqSig N F)) (hn : NamesEnc A ν m)
    (s : N.Sym) (i : N.Idx s) :
    (sqNameE F A s i).eval (m.env []) = (⟨SqTy.name s, ν s i⟩ : Val (sqSig N F)) :=
  eval_var_nil m _ _ (hn ⟨s, i⟩)

/-- The empty message expression evaluates to the empty message. -/
theorem eval_sqEmptyE (e : ExpEnv (sqSig N F)) :
    (sqEmptyE : Exp (sqSig N F)).eval e = msgVal .empty := by
  simp only [sqEmptyE, sqBoolE, Exp.eval, Exp.evalList, sqSig_interp]
  rfl

/-- Unfolding lemma of `sqInterp` at the conditional of a message. -/
theorem sqInterp_ite (c : SqMsg F) (a b : Val (sqSig N F)) :
    sqInterp SqFn.ite ([msgVal c, a, b] : List (Val (sqSig N F))) =
      if c.isTrue then asMsg a else asMsg b :=
  rfl

/-- The event of the code of `x`, an input, an `exec` value and an output decodes to the entry
of `x` with these values. -/
theorem sqEnc_ev (x : (a : A.Act) × A.Ix a) (inp : SqMsg F) (b : Bool) (o : SqMsg F) :
    (sqEnc F A).ev () [sqCodeVal F A x, msgVal inp, msgVal (.bool b), msgVal o] =
      some { act := x.1, ix := x.2, inp := inp, exec := b, out := o } := by
  change (A.decodeInst (A.instCode x)).map _ = _
  rw [ActSig.decodeInst_instCode]
  rfl

/-- Unfolding lemma of `sqEnc` at a result: an `exec` value and an output. -/
theorem sqEnc_res (x : (a : A.Act) × A.Ix a) (b : Bool) (o : SqMsg F) :
    (sqEnc F A).res x [msgVal (.bool b), msgVal o] = (b, o) := rfl

namespace SqProtoS

variable (P : SqProtoS N F A C)

/-- The expression of a protocol cell reads its value in the store the cells encode. -/
theorem eval_cellE (ν : NameVal N) (w : SqStore F C) (m : Mem (sqSig N F))
    (hn : NamesEnc A ν m) (hw : CellsEnc w m) (r : CRef C) :
    (P.cellE r).eval (m.env []) = msgVal (P.cellVal ν w r) := by
  obtain ⟨hs, hv⟩ := hw r
  have hinit : ((P.init r).toExp (sqNameE F A) sqEmptyE fun e => e.elim).eval (m.env []) =
      msgVal ((P.init r).eval ν .empty Empty.elim) :=
    STm.eval_toExp _ ν .empty Empty.elim _ _ _ (eval_sqNameE ν m hn) (eval_sqEmptyE _)
      (fun x => x.elim) _
  have hcell : ∀ c, (m.env []).cell c = m.cell c := fun _ => rfl
  simp only [cellE, sqIteE, Exp.eval, Exp.evalList, sqSig_interp, hcell, hs, hinit, cellVal]
  cases hwr : w r with
  | none => rfl
  | some v => rw [hv v hwr]; rfl

/-- **The terms of the protocol as expressions.** At a memory whose name arrays hold the
valuation `ν`, whose input array holds `inp` and whose cells encode the store `w`, a term of the
protocol evaluates to its value. -/
theorem eval_toExp (ν : NameVal N) (w : SqStore F C) (inp : SqMsg F) (m : Mem (sqSig N F))
    (hn : NamesEnc A ν m) (hi : m.arr (sqArgVar N A) [] = some (msgVal inp))
    (hw : CellsEnc w m) (t : STm N F (CRef C)) :
    (t.toExp (sqNameE F A) (sqInpE F A) P.cellE).eval (m.env []) =
      msgVal (t.eval ν inp (P.cellVal ν w)) :=
  STm.eval_toExp _ ν inp _ _ _ _ (eval_sqNameE ν m hn) (eval_var_nil m _ _ hi)
    (P.eval_cellE ν w m hn hw) t

/-- The cells assigned by an instance are those with an update term. -/
theorem mem_updList (a : A.Act) (i : A.Ix a) (r : CRef C) (t : STm N F (CRef C)) :
    (r, t) ∈ P.updList a i ↔ P.upd a i r = some t := by
  simp [updList, Option.map_eq_some_iff]

end SqProtoS

/-- The assignments of the bindings `l`, when each term has a fixed value at the memories of a
property kept by writes of the assigned variables, write those values. -/
theorem detRun_sqAssigns (ρ : ParamVal) (Q : Mem (sqSig N F) → Prop)
    (val : Var × Exp (sqSig N F) → Val (sqSig N F)) (k : SqBody N F) :
    ∀ (l : List (Var × Exp (sqSig N F))) (m : Mem (sqSig N F))
      (ev : List ((sqSig N F).EvName × List (Val (sqSig N F)))),
      Q m → (∀ b ∈ l, ∀ m', Q m' → b.2.eval (m'.env []) = val b) →
      (∀ b ∈ l, ∀ m' v, Q m' → Q (m'.write [] [(b.1, v)])) →
      (sqAssigns l k).detRun ρ [] (m, ev) =
        k.detRun ρ [] (m.write [] (l.map fun b => (b.1, val b)), ev)
  | [], _, _, _, _, _ => rfl
  | b :: l, m, ev, hQ, hv, hp => by
    have ih := detRun_sqAssigns ρ Q val k l (m.write [] [(b.1, val b)]) ev
      (hp b (by simp) m _ hQ) (fun b' hb' => hv b' (by simp [hb']))
      (fun b' hb' => hp b' (by simp [hb']))
    rw [sqAssigns, List.foldr_cons, Body.detRun_assign, hv b (by simp) m hQ]
    exact ih

/-- The cell writes of the bindings `l`, when each term has a fixed value at the memories with
the arrays of `m`, write those values in order. -/
theorem detRun_sqSetCells (ρ : ParamVal) (val : CellId × Exp (sqSig N F) → Val (sqSig N F))
    (k : SqBody N F) :
    ∀ (l : List (CellId × Exp (sqSig N F))) (m : Mem (sqSig N F))
      (ev : List ((sqSig N F).EvName × List (Val (sqSig N F)))),
      (∀ b ∈ l, ∀ m' : Mem (sqSig N F), m'.arr = m.arr → b.2.eval (m'.env []) = val b) →
      (sqSetCells l k).detRun ρ [] (m, ev) =
        k.detRun ρ []
          ({ m with cell := l.foldl (fun c b => Function.update c b.1 (val b)) m.cell }, ev)
  | [], _, _, _ => rfl
  | b :: l, m, ev, hv => by
    have ih := detRun_sqSetCells ρ val k l
      { m with cell := Function.update m.cell b.1 (val b) } ev
      (fun b' hb' => hv b' (by simp [hb']))
    rw [sqSetCells, List.foldr_cons, Body.detRun_setCell, hv b (by simp) m rfl]
    exact ih

/-- The end of a call of `x` raises the event of the code, the input, the `exec` value and the
output that the memory holds, and returns the last two. -/
theorem detRun_sqFinE (ρ : ParamVal) (x : (a : A.Act) × A.Ix a) (m : Mem (sqSig N F))
    {c i a o : Val (sqSig N F)} (hc : m.arr (sqCodeVar N A) [] = some c)
    (hi : m.arr (sqArgVar N A) [] = some i) (ha : m.arr (A.varCode .exec x) [] = some a)
    (ho : m.arr (A.varCode .output x) [] = some o) :
    (sqFinE F x).detRun ρ [] (m, []) =
      some ((.ret [a, o], some 0), (m, [((), [c, i, a, o])])) := by
  rw [sqFinE]
  erw [Body.detRun_event, Body.detRun_ret]
  simp only [List.map_cons, List.map_nil, sqInpE, sqHistE, eval_var_nil m _ _ hc,
    eval_var_nil m _ _ hi, eval_var_nil m _ _ ha, eval_var_nil m _ _ ho, List.nil_append]
  rfl

namespace SqProtoS

variable (P : SqProtoS N F A C)

/-- The entry of the event `e` after the history and store `t` at the valuation `ν`: its `exec`
value is the previous one conjoined with the condition, its output the value of the output term
when it is true and the empty message otherwise. -/
noncomputable def entryOf (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    Entry A (SqMsg F) where
  act := e.act
  ix := e.ix
  inp := e.inp
  exec := histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp
  out := if histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp then
    P.outVal ν t.2 e.act e.ix e.inp else .empty

/-- A step at an enabled event appends the entry of the event, updates the store when its
`exec` value is true, and outputs its `exec` value and output. -/
theorem stepKS_of_enabled (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A)
    (hen : P.Enabled t.1 e.act e.ix) :
    P.stepKS ν t e = ((P.entryOf ν t e :: t.1,
      if (P.entryOf ν t e).exec then P.updStore ν t.2 e.act e.ix e.inp else t.2),
      ((P.entryOf ν t e).exec, (P.entryOf ν t e).out)) := by
  simp [stepKS, hen, entryOf]

/-- The part of the body of the instance of `e` after its output when its `exec` value is true:
the temporaries take the values of the update terms, the assigned cells take them and their
flags are set, and the call ends. From a memory `m₅` of a property `Q` kept by writes of the
temporaries, whose arrays outside the temporaries are those of `m` with the history arrays of
the entry `E` written and whose cells are those of `m` with `exec` set, it ends in a memory
whose cells encode the updated store. -/
theorem detRun_upd (ν : NameVal N) (h : SqHist F A) (w : SqStore F C) (e : SqEv F A)
    (m : Mem (sqSig N F)) (hw : CellsEnc w m)
    (hc : m.arr (sqCodeVar N A) [] = some (sqCodeVal F A ⟨e.act, e.ix⟩))
    (hi : m.arr (sqArgVar N A) [] = some (msgVal e.inp)) (Q : Mem (sqSig N F) → Prop)
    (hQw : ∀ (m' : Mem (sqSig N F)) (bs : List (Var × Val (sqSig N F))), Q m' →
      (∀ b ∈ bs, b.1 < A.histVarCount ∨ sqArgVar N A < b.1) → Q (m'.write [] bs))
    (hQ : ∀ m', Q m' →
      NamesEnc A ν m' ∧ m'.arr (sqArgVar N A) [] = some (msgVal e.inp) ∧ CellsEnc w m')
    (E : Entry A (SqMsg F)) (hE : E = P.entryOf ν (h, w) e) (hb : E.exec = true)
    (m₅ : Mem (sqSig N F)) (hQ5 : Q m₅)
    (hm5c : m₅.cell = Function.update m.cell sqExecCell (msgVal (.bool E.exec)))
    (hA5 : m₅.arr = (m.write [] (entryBinds E)).arr) :
    ∃ m' : Mem (sqSig N F),
      Body.detRun sqRho [] (sqAssigns ((P.updList e.act e.ix).map fun rt =>
        (sqTmpVar N A C rt.1, rt.2.toExp (sqNameE F A) (sqInpE F A) P.cellE))
          (sqSetCells ((P.updList e.act e.ix).flatMap fun rt =>
            [(C.valCode rt.1, .var (sqTmpVar N A C rt.1) []), (C.setCode rt.1, sqBoolE true)])
            (sqFinE F ⟨e.act, e.ix⟩))) (m₅, []) =
        some ((.ret [msgVal (.bool true), msgVal E.out], some 0),
          (m', [((), [sqCodeVal F A ⟨e.act, e.ix⟩, msgVal e.inp,
            msgVal (.bool true), msgVal E.out])])) ∧
      m'.cell sqExecCell = msgVal (.bool true) ∧
      CellsEnc (P.updStore ν w e.act e.ix e.inp) m' ∧
      ∀ v, (∀ r, v ≠ sqTmpVar N A C r) → m'.arr v = (m.write [] (entryBinds E)).arr v := by
  set x : (a : A.Act) × A.Ix a := ⟨e.act, e.ix⟩ with hxd
  have hcE : ∀ k, A.varCode k x ≠ sqCodeVar N A := fun k =>
    Nat.ne_of_lt (lt_trans (varCode_lt_sqArgVar k x) (Nat.lt_succ_self _))
  have hiE : ∀ k, A.varCode k x ≠ sqArgVar N A := fun k =>
    Nat.ne_of_lt (varCode_lt_sqArgVar k x)
  have hQ5' := hQ m₅ hQ5
  rw [detRun_sqAssigns sqRho Q (fun bb => bb.2.eval (m₅.env [])) _ _ m₅ [] hQ5 ?hv ?hp]
  case hv =>
    intro bb hbb m' hQ'
    obtain ⟨rt, -, rfl⟩ := List.mem_map.1 hbb
    have hQ'' := hQ m' hQ'
    rw [P.eval_toExp ν w e.inp m' hQ''.1 hQ''.2.1 hQ''.2.2,
      P.eval_toExp ν w e.inp m₅ hQ5'.1 hQ5'.2.1 hQ5'.2.2]
  case hp =>
    intro bb hbb m' v hQ'
    obtain ⟨rt, -, rfl⟩ := List.mem_map.1 hbb
    exact hQw m' _ hQ' fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact Or.inr (lt_trans (Nat.lt_succ_self _) (sqCodeVar_lt_sqTmpVar rt.1))
  generalize hm6 : m₅.write [] (List.map (fun b => (b.1, b.2.eval (m₅.env [])))
    (List.map (fun rt => (sqTmpVar N A C rt.1, rt.2.toExp (sqNameE F A) (sqInpE F A) P.cellE))
      (P.updList x.1 x.2))) = m₆
  have hm6t : ∀ r t, P.upd e.act e.ix r = some t →
      m₆.arr (sqTmpVar N A C r) [] = some (msgVal (t.eval ν e.inp (P.cellVal ν w))) := by
    intro r t ht
    rw [← hm6]
    refine Mem.write_arr_of_forall_eq _ _ _ _ _ ⟨_, List.mem_map.2 ⟨_, List.mem_map.2
      ⟨(r, t), (P.mem_updList _ _ r t).2 ht, rfl⟩, rfl⟩, rfl⟩ ?_
    intro b hb heq
    obtain ⟨bb, hbb, rfl⟩ := List.mem_map.1 hb
    obtain ⟨⟨r', t'⟩, hrt, rfl⟩ := List.mem_map.1 hbb
    obtain rfl : r' = r := sqTmpVar_injective heq
    obtain rfl : t' = t := Option.some.inj (((P.mem_updList _ _ _ _).1 hrt).symm.trans ht)
    exact P.eval_toExp ν w e.inp m₅ hQ5'.1 hQ5'.2.1 hQ5'.2.2 t'
  have hm6n : ∀ v, (∀ r, v ≠ sqTmpVar N A C r) → m₆.arr v = m₅.arr v := by
    intro v hv
    rw [← hm6]
    refine Mem.write_arr_eq_of_not_mem _ _ _ _ fun hx => ?_
    obtain ⟨b, hb, hbx⟩ := List.mem_map.1 hx
    obtain ⟨bb, hbb, rfl⟩ := List.mem_map.1 hb
    obtain ⟨rt, -, rfl⟩ := List.mem_map.1 hbb
    exact hv rt.1 hbx.symm
  have hm6c : m₆.cell = m₅.cell := by rw [← hm6, Mem.write_cell]
  rw [detRun_sqSetCells sqRho (fun bb => bb.2.eval (m₆.env [])) _ _ m₆ [] ?hvC]
  case hvC =>
    intro bb hbb m' hm'
    obtain ⟨rt, -, hb⟩ := List.mem_flatMap.1 hbb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl
    · simp only [Exp.eval, Exp.evalList, Mem.env, hm']
    · rfl
  generalize hmT : Mem.mk m₆.arr (List.foldl (fun c b => Function.update c b.1
    (b.2.eval (m₆.env []))) m₆.cell (List.flatMap (fun rt => [(C.valCode rt.1,
      Exp.var (sqTmpVar N A C rt.1) []), (C.setCode rt.1, sqBoolE true)])
        (P.updList x.1 x.2))) m₆.tbl = mT
  have hTA : ∀ v, (∀ r, v ≠ sqTmpVar N A C r) →
      mT.arr v = (m.write [] (entryBinds E)).arr v := fun v hv => by
    rw [← hmT, hm6n v hv, hA5]
  have htC : ∀ r, sqCodeVar N A ≠ sqTmpVar N A C r := fun r =>
    Nat.ne_of_lt (sqCodeVar_lt_sqTmpVar r)
  have htA : ∀ r, sqArgVar N A ≠ sqTmpVar N A C r := fun r =>
    Nat.ne_of_lt (lt_trans (Nat.lt_succ_self _) (sqCodeVar_lt_sqTmpVar r))
  have htH : ∀ k r, A.varCode k x ≠ sqTmpVar N A C r := fun k r =>
    Nat.ne_of_lt (lt_trans (varCode_lt_sqArgVar k x) (lt_trans (Nat.lt_succ_self _)
      (sqCodeVar_lt_sqTmpVar r)))
  have hEk : E.key = x := by rw [hE]; rfl
  have hcT : mT.arr (sqCodeVar N A) [] = some (sqCodeVal F A x) := by
    rw [hTA _ htC, entryBinds_arr_ne _ _ _ (hEk ▸ hcE)]; exact hc
  have hiT : mT.arr (sqArgVar N A) [] = some (msgVal e.inp) := by
    rw [hTA _ htA, entryBinds_arr_ne _ _ _ (hEk ▸ hiE)]; exact hi
  have haT : mT.arr (A.varCode .exec x) [] = some (msgVal (.bool E.exec)) := by
    rw [hTA _ (htH .exec), ← hEk]; exact entryBinds_arr_self m E .exec
  have hoT : mT.arr (A.varCode .output x) [] = some (msgVal E.out) := by
    rw [hTA _ (htH .output), ← hEk]; exact entryBinds_arr_self m E .output
  rw [detRun_sqFinE _ x mT hcT hiT haT hoT]
  have hc5 : ∀ c, c ≠ sqExecCell → m₆.cell c = m.cell c := fun c hc' => by
    rw [hm6c, hm5c, Function.update_of_ne hc']
  refine ⟨mT, ?_, ?_, ?_, hTA⟩
  · rw [hb]
  · rw [← hmT]
    dsimp only
    rw [foldl_update_of_forall_ne _ _ _ _ fun b hb' => ?_, hm6c, hm5c,
      Function.update_self, hb]
    obtain ⟨rt, -, hb'⟩ := List.mem_flatMap.1 hb'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact C.valCode_ne_exec _
    · exact C.setCode_ne_exec _
  · refine fun r => ?_
    rw [← hmT]
    dsimp only
    cases hu : P.upd e.act e.ix r with
    | none =>
      have hne : ∀ b ∈ List.flatMap (fun rt => [(C.valCode rt.1,
          (Exp.var (sqTmpVar N A C rt.1) [] : Exp (sqSig N F))),
            (C.setCode rt.1, sqBoolE true)]) (P.updList x.1 x.2),
          b.1 ≠ C.setCode r ∧ b.1 ≠ C.valCode r := by
        intro b hb'
        obtain ⟨rt, hrt, hb'⟩ := List.mem_flatMap.1 hb'
        have hr : rt.1 ≠ r := fun h' => by
          have := (P.mem_updList _ _ _ _).1 hrt
          rw [h'] at this
          rw [hu] at this
          cases this
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨C.valCode_ne_setCode _ _, fun h' => hr (C.valCode_injective h')⟩
        · exact ⟨fun h' => hr (C.setCode_injective h'),
            fun h' => C.valCode_ne_setCode _ _ h'.symm⟩
      have hus : P.updStore ν w e.act e.ix e.inp r = w r := by simp [updStore, hu]
      rw [hus]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [foldl_update_of_forall_ne _ _ _ _ fun b hb' => (hne b hb').1,
          hc5 _ (C.setCode_ne_exec r)]
        exact (hw r).1
      · rw [foldl_update_of_forall_ne _ _ _ _ fun b hb' => (hne b hb').2,
          hc5 _ (C.valCode_ne_exec r)]
        exact (hw r).2 v hv
    | some t =>
      have hmem : (r, t) ∈ P.updList x.1 x.2 := (P.mem_updList _ _ _ _).2 hu
      have hus : P.updStore ν w e.act e.ix e.inp r =
          some (t.eval ν e.inp (P.cellVal ν w)) := by
        simp [updStore, hu]
      rw [hus]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [foldl_update_of_forall_eq _ _ (msgVal (.bool true)) _ _
          ⟨(C.setCode r, sqBoolE true), List.mem_flatMap.2 ⟨(r, t), hmem, by simp⟩, rfl⟩ ?_]
        · rfl
        · intro b hb' heq
          obtain ⟨rt, -, hb'⟩ := List.mem_flatMap.1 hb'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
          rcases hb' with rfl | rfl
          · exact absurd heq (C.valCode_ne_setCode _ _)
          · rfl
      · obtain rfl := Option.some.inj hv
        rw [foldl_update_of_forall_eq _ _ (msgVal (t.eval ν e.inp (P.cellVal ν w))) _ _
          ⟨(C.valCode r, .var (sqTmpVar N A C r) []),
            List.mem_flatMap.2 ⟨(r, t), hmem, by simp⟩, rfl⟩ ?_]
        intro b hb' heq
        obtain ⟨rt, -, hb'⟩ := List.mem_flatMap.1 hb'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
        rcases hb' with rfl | rfl
        · obtain rfl : rt.1 = r := C.valCode_injective heq
          exact eval_var_nil _ _ _ (hm6t rt.1 t hu)
        · exact absurd heq.symm (C.valCode_ne_setCode _ _)

/-- **The body of an instance runs the step of the protocol.** From a memory whose name arrays
hold the valuation `ν`, whose argument arrays hold the input of the event `e` and the code of
its instance, whose `exec` cell holds the `exec` value of the history `h` and whose cells encode
the store `w`, the body of the instance of `e` returns the `exec` value and the output of the
entry of `e` (`entryOf`), raises the event of that entry, and ends in a memory whose `exec` cell
holds the new `exec` value, whose cells encode the store after the step (the update terms all
read before the action), and whose arrays, except the temporaries, are those of the memory with
the history arrays of the entry written. -/
theorem body_detRun (ν : NameVal N) (h : SqHist F A) (w : SqStore F C) (e : SqEv F A)
    (m : Mem (sqSig N F)) (hn : NamesEnc A ν m)
    (hi : m.arr (sqArgVar N A) [] = some (msgVal e.inp))
    (hc : m.arr (sqCodeVar N A) [] = some (sqCodeVal F A ⟨e.act, e.ix⟩))
    (hx : m.cell sqExecCell = msgVal (.bool (histExec h))) (hw : CellsEnc w m) :
    ∃ m' : Mem (sqSig N F),
      (P.body ⟨e.act, e.ix⟩).detRun sqRho [] (m, []) =
        some ((.ret [msgVal (.bool (P.entryOf ν (h, w) e).exec),
            msgVal (P.entryOf ν (h, w) e).out], some 0),
          (m', [((), [sqCodeVal F A ⟨e.act, e.ix⟩, msgVal e.inp,
            msgVal (.bool (P.entryOf ν (h, w) e).exec),
            msgVal (P.entryOf ν (h, w) e).out])])) ∧
      m'.cell sqExecCell = msgVal (.bool (P.entryOf ν (h, w) e).exec) ∧
      CellsEnc (if (P.entryOf ν (h, w) e).exec then P.updStore ν w e.act e.ix e.inp else w)
        m' ∧
      ∀ v, (∀ r, v ≠ sqTmpVar N A C r) →
        m'.arr v = (m.write [] (entryBinds (P.entryOf ν (h, w) e))).arr v := by
  set x : (a : A.Act) × A.Ix a := ⟨e.act, e.ix⟩ with hxd
  set E := P.entryOf ν (h, w) e with hE
  let Q : Mem (sqSig N F) → Prop := fun m' =>
    NamesEnc A ν m' ∧ m'.arr (sqArgVar N A) [] = some (msgVal e.inp) ∧ CellsEnc w m'
  have hQw : ∀ (m' : Mem (sqSig N F)) (bs : List (Var × Val (sqSig N F))), Q m' →
      (∀ b ∈ bs, b.1 < A.histVarCount ∨ sqArgVar N A < b.1) → Q (m'.write [] bs) := by
    intro m' bs hQ hb
    refine ⟨fun n => ?_, ?_, fun r => ?_⟩
    · rw [Mem.write_arr_eq_of_not_mem _ _ bs m' fun hx => ?_]
      · exact hQ.1 n
      · obtain ⟨b, hb', heq⟩ := List.mem_map.1 hx
        rcases hb b hb' with h1 | h1
        · exact absurd (heq ▸ h1) (not_lt.2 (Nat.le_add_right _ _))
        · exact absurd (heq ▸ h1) (not_lt.2 (le_of_lt (sqNameVar_lt_sqArgVar n)))
    · rw [Mem.write_arr_eq_of_not_mem _ _ bs m' fun hx => ?_]
      · exact hQ.2.1
      · obtain ⟨b, hb', heq⟩ := List.mem_map.1 hx
        rcases hb b hb' with h1 | h1
        · exact absurd (heq ▸ h1) (not_lt.2 (Nat.le_add_right _ _))
        · exact absurd (heq ▸ h1) (lt_irrefl _)
    · simpa only [Mem.write_cell] using hQ.2.2 r
  have hQh : ∀ (m' : Mem (sqSig N F)) (k : SqHistVar) (a : Val (sqSig N F)), Q m' →
      Q (m'.write [] [(A.varCode k x, a)]) := fun m' k a hQ =>
    hQw m' _ hQ fun b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact Or.inl (A.varCode_lt k x)
  have eInp : ∀ m' : Mem (sqSig N F), Q m' → (sqInpE F A).eval (m'.env []) = msgVal e.inp :=
    fun m' hQ => eval_var_nil m' _ _ hQ.2.1
  have hQ0 : Q m := ⟨hn, hi, hw⟩
  simp only [body, Body.detRun_assign, Body.detRun_setCell, Body.detRun_ite, IdxEnv.vals,
    List.map_nil]
  rw [show (sqBoolE true : Exp (sqSig N F)).eval (m.env []) = msgVal (.bool true) from rfl]
  generalize hm1 : m.write [] [(A.varCode .done x, msgVal (.bool true))] = m1
  have hQ1 : Q m1 := hm1 ▸ hQh m _ _ hQ0
  rw [eInp m1 hQ1]
  generalize hm2 : m1.write [] [(A.varCode .input x, msgVal e.inp)] = m2
  have hQ2 : Q m2 := hm2 ▸ hQh m1 _ _ hQ1
  have hc2 : (m2.env []).cell sqExecCell = msgVal (.bool (histExec h)) := by
    change m2.cell sqExecCell = _
    rw [← hm2, ← hm1, Mem.write_cell, Mem.write_cell, hx]
  have e3 : (sqIteE (.cell sqExecCell)
      (sqIteE ((P.cond x.1 x.2).toExp (sqNameE F A) (sqInpE F A) P.cellE)
        (sqBoolE true) (sqBoolE false)) (sqBoolE false)).eval (m2.env []) =
      msgVal (.bool E.exec) := by
    simp only [sqIteE, Exp.eval, Exp.evalList, sqSig_interp, hc2,
      P.eval_toExp ν w e.inp m2 hQ2.1 hQ2.2.1 hQ2.2.2]
    simp only [sqInterp_ite]
    simp only [hE, entryOf, condVal]
    cases histExec h <;> cases ((P.cond e.act e.ix).eval ν e.inp (P.cellVal ν w)).isTrue <;> rfl
  rw [e3]
  generalize hm3 : m2.write [] [(A.varCode .exec x, msgVal (.bool E.exec))] = m3
  have hQ3 : Q m3 := hm3 ▸ hQh m2 _ _ hQ2
  have e4 : (sqHistE F .exec x).eval (m3.env []) = msgVal (.bool E.exec) :=
    eval_var_nil _ _ _ (by rw [← hm3]; simp [Mem.write])
  rw [e4]
  generalize hm4 : Mem.mk m3.arr (Function.update m3.cell sqExecCell (msgVal (.bool E.exec)))
    m3.tbl = m4
  have hm4a : m4.arr = m3.arr := by rw [← hm4]
  have hm4c : m4.cell = Function.update m3.cell sqExecCell (msgVal (.bool E.exec)) := by
    rw [← hm4]
  have e5 : (sqHistE F .exec x).eval (m4.env []) = msgVal (.bool E.exec) :=
    eval_var_nil _ _ _ (by rw [hm4a, ← hm3]; simp [Mem.write])
  rw [e5]
  have hQ4 : Q m4 := by
    refine ⟨fun n => ?_, ?_, fun r => ?_⟩
    · rw [hm4a]; exact hQ3.1 n
    · rw [hm4a]; exact hQ3.2.1
    · rw [hm4c, Function.update_of_ne (C.setCode_ne_exec r),
        Function.update_of_ne (C.valCode_ne_exec r)]
      exact hQ3.2.2 r
  have hcE : ∀ k, A.varCode k x ≠ sqCodeVar N A := fun k =>
    Nat.ne_of_lt (lt_trans (varCode_lt_sqArgVar k x) (Nat.lt_succ_self _))
  have hiE : ∀ k, A.varCode k x ≠ sqArgVar N A := fun k =>
    Nat.ne_of_lt (varCode_lt_sqArgVar k x)
  cases hb : E.exec
  · have hf : ((msgVal (Msg.bool false) : Val (sqSig N F)) = (sqSig N F).boolVal true) =
        False :=
      eq_false fun h' => Bool.false_ne_true ((sq_boolVal_eq_true false).1 h')
    simp only [hf, ↓reduceIte]
    rw [eval_sqEmptyE]
    generalize hm5 : m4.write [] [(A.varCode .output x, msgVal .empty)] = m5
    have hout : E.out = .empty := by
      rw [hE] at hb ⊢
      simp only [entryOf] at hb ⊢
      simp [hb]
    have hA : m5.arr = (m.write [] (entryBinds E)).arr := by
      rw [← hm5, ← hm4, ← hm3, ← hm2, ← hm1]
      simp only [entryBinds, entryVal, List.map_cons, List.map_nil, hout, hb]
      rfl
    have hc5 : m5.arr (sqCodeVar N A) [] = some (sqCodeVal F A x) := by
      rw [hA, entryBinds_arr_ne _ _ _ hcE]; exact hc
    have hi5 : m5.arr (sqArgVar N A) [] = some (msgVal e.inp) := by
      rw [hA, entryBinds_arr_ne _ _ _ hiE]; exact hi
    have ha5 : m5.arr (A.varCode .exec x) [] = some (msgVal (.bool E.exec)) := by
      rw [hA]; exact entryBinds_arr_self m E .exec
    have ho5 : m5.arr (A.varCode .output x) [] = some (msgVal E.out) := by
      rw [hA]; exact entryBinds_arr_self m E .output
    rw [detRun_sqFinE _ x m5 hc5 hi5 ha5 ho5]
    refine ⟨m5, ?_, ?_, ?_, fun v _ => by rw [hA]⟩
    · rw [hb]
    · rw [← hm5, Mem.write_cell, hm4c, Function.update_self, hb]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine fun r => ?_
      rw [← hm5, Mem.write_cell]
      exact hQ4.2.2 r
  · have ht : ((msgVal (Msg.bool true) : Val (sqSig N F)) = (sqSig N F).boolVal true) =
        True :=
      eq_true rfl
    simp only [ht, ↓reduceIte]
    rw [P.eval_toExp ν w e.inp m4 hQ4.1 hQ4.2.1 hQ4.2.2]
    have hout : E.out = (P.out x.1 x.2).eval ν e.inp (P.cellVal ν w) := by
      rw [hE] at hb ⊢
      simp only [entryOf] at hb ⊢
      simp only [hb, ↓reduceIte, outVal]
      rfl
    rw [← hout]
    generalize hm5 : m4.write [] [(A.varCode .output x, msgVal E.out)] = m5
    have hQ5 : Q m5 := hm5 ▸ hQh m4 _ _ hQ4
    have hA5 : m5.arr = (m.write [] (entryBinds E)).arr := by
      rw [← hm5, ← hm4, ← hm3, ← hm2, ← hm1]
      simp only [entryBinds, entryVal, List.map_cons, List.map_nil, hb]
      rfl
    have hm5c : m5.cell = Function.update m.cell sqExecCell (msgVal (.bool E.exec)) := by
      rw [← hm5, Mem.write_cell, hm4c, ← hm3, Mem.write_cell, ← hm2, Mem.write_cell, ← hm1,
        Mem.write_cell]
    exact P.detRun_upd ν h w e m hw hc hi Q hQw (fun _ h' => h') E hE hb m5 hQ5 hm5c hA5

/-- **The oracle of an action instance runs the step of the protocol.** From a state whose
initial draws have run, whose initial oracle set is available, whose name arrays hold the
valuation `ν`, whose `exec` cell holds the `exec` value of the history `h` and whose cells
encode the store `w`, a call of the oracle of the instance of an event `e` enabled after `h` is
the point mass at: the state after the call, with the memory `m'`; the result of the step
`stepKS` (the `exec` value and the output); and the event of the entry it appends to the
history. The memory `m'` has the `exec` cell of the new history, cells encoding the new store,
and, outside the temporaries, the arrays of the memory with the arguments and the history arrays
of the entry written. -/
theorem toPkg_body_run (ν : NameVal N) (h : SqHist F A) (w : SqStore F C) (e : SqEv F A)
    (st : DenSt (sqSig N F)) (hs : st.started = true) (hav : st.avail none [] = some [])
    (hn : NamesEnc A ν st.mem) (hx : st.mem.cell sqExecCell = msgVal (.bool (histExec h)))
    (hw : CellsEnc w st.mem) (hen : P.Enabled h e.act e.ix) :
    ∃ m' : Mem (sqSig N F),
      OracleAdv.run (noOracle Unit)
          ((P.toPkg.den sqRho (sqEnc F A)).body st ⟨e.act, e.ix⟩ () e.inp) () =
        PMF.pure ((st.after [] (some 0) m', CvRet.ret (P.stepKS ν (h, w) e).2,
          [some (P.entryOf ν (h, w) e)]), ()) ∧
      m'.cell sqExecCell = msgVal (.bool (histExec (P.stepKS ν (h, w) e).1.1)) ∧
      CellsEnc (P.stepKS ν (h, w) e).1.2 m' ∧
      ∀ v, (∀ r, v ≠ sqTmpVar N A C r) →
        m'.arr v = ((st.mem.write [] [(sqArgVar N A, msgVal e.inp),
          (sqCodeVar N A, sqCodeVal F A ⟨e.act, e.ix⟩)]).write []
            (entryBinds (P.entryOf ν (h, w) e))).arr v := by
  set x : (a : A.Act) × A.Ix a := ⟨e.act, e.ix⟩ with hxd
  set m0 := st.mem.write [] [(sqArgVar N A, msgVal e.inp), (sqCodeVar N A, sqCodeVal F A x)]
    with hm0
  have hcA : sqCodeVar N A ≠ sqArgVar N A := Nat.ne_of_gt (Nat.lt_succ_self _)
  have hn0 : NamesEnc A ν m0 := fun n => by
    rw [hm0, Mem.write_arr_eq_of_not_mem _ _ _ _ fun hx => ?_]
    · exact hn n
    · obtain ⟨b, hb, heq⟩ := List.mem_map.1 hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      have hlt := sqNameVar_lt_sqArgVar (A := A) n
      rcases hb with rfl | rfl
      · exact absurd heq (Nat.ne_of_gt hlt)
      · exact absurd heq (Nat.ne_of_gt (lt_trans hlt (Nat.lt_succ_self _)))
  have hi0 : m0.arr (sqArgVar N A) [] = some (msgVal e.inp) := by
    refine Mem.write_arr_of_forall_eq _ _ _ _ _ ⟨_, List.mem_cons_self, rfl⟩ fun b hb heq => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl
    · rfl
    · exact absurd heq hcA
  have hc0 : m0.arr (sqCodeVar N A) [] = some (sqCodeVal F A x) := by
    refine Mem.write_arr_of_forall_eq _ _ _ _ _ ⟨(sqCodeVar N A, sqCodeVal F A x), by simp, rfl⟩
      fun b hb heq => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl
    · exact absurd heq.symm hcA
    · rfl
  have hx0 : m0.cell sqExecCell = msgVal (.bool (histExec h)) := by
    rw [hm0, Mem.write_cell, hx]
  have hw0 : CellsEnc w m0 := fun r => by rw [hm0, Mem.write_cell]; exact hw r
  obtain ⟨m', h1, h2, h3, h4⟩ := P.body_detRun ν h w e m0 hn0 hi0 hc0 hx0 hw0
  have hinst : P.toPkg.inst? sqRho st.avail x ((sqEnc F A).idx x ()) =
      some ([], args (N := N) (F := F) (A := A), P.body x) := by
    simp [Pkg.inst?, Pkg.siteList, hav, Pkg.oset?, toPkg, osetOf_inst?, sqEnc]
  rw [stepKS_of_enabled _ _ _ _ hen]
  refine ⟨m', ?_, h2, h3, h4⟩
  refine (Pkg.run_body_of_detRun sqRho (sqEnc F A) P.toPkg (noOracle Unit) st _ () e.inp () hs
    hinst h1).trans ?_
  exact congrArg (fun z => PMF.pure (z, ())) (Prod.ext rfl (Prod.ext
    (congrArg CvRet.ret (sqEnc_res _ _ _)) (congrArg (· :: []) (sqEnc_ev _ _ _ _))))

/-! ## The configurations of the package along a history -/

/-- The memory `m` of the package encodes the valuation `ν` and the history `h`: its name arrays
hold `ν`, its `exec` cell holds the `exec` value of `h`, its cells encode the store after `h`
(`storeOf`), and the `done` array of an instance is defined exactly when the instance has run
in `h`. -/
def MemEnc (ν : NameVal N) (h : SqHist F A) (m : Mem (sqSig N F)) : Prop :=
  NamesEnc A ν m ∧ m.cell sqExecCell = msgVal (.bool (histExec h)) ∧
    CellsEnc (P.storeOf ν h) m ∧
    ∀ y : (a : A.Act) × A.Ix a,
      (m.arr (A.varCode .done y) []).isSome = true ↔ y ∈ h.map Entry.key

/-- **The invariant of the package along a history.** The configuration `c` of the game of the
package corresponds to the history `h` at the valuation `ν`: its state, with the draws of the
first activation fixed to the values of the names (`nameKey`), has the initial oracle set
available and a memory that encodes `ν` and `h` (`MemEnc`); the draws have run unless `h` is
empty; the used instances are those of `h`; no abort has run; and the log holds the entries of
`h`, oldest first. -/
def Inv (ν : NameVal N) (h : SqHist F A) (c : CvConf P.game) : Prop :=
  (c.st.1.fixKey P.toPkg.init (nameKey F ν)).avail none [] = some [] ∧
    P.MemEnc ν h (c.st.1.fixKey P.toPkg.init (nameKey F ν)).mem ∧
    (c.st.1.started = true ∨ h = []) ∧
    (∀ y : (a : A.Act) × A.Ix a, c.used y () = true ↔ y ∈ h.map Entry.key) ∧
    c.stopped = false ∧ c.log = h.reverse.map some

/-- The history recorded in the log of a configuration of the game of the package: its entries,
newest first. -/
def histOf (c : CvConf P.game) : SqHist F A := (c.log.filterMap id).reverse

/-- At a configuration of the invariant at `h`, the log records `h`. -/
theorem histOf_of_inv {ν : NameVal N} {h : SqHist F A} {c : CvConf P.game} (hc : P.Inv ν h c) :
    P.histOf c = h := by
  simp [histOf, hc.2.2.2.2.2, List.filterMap_map]

/-- The cell `c` of the initial memory of the package of a protocol is the initial value of the
declaration of `c`, when it is the only one. -/
theorem initMem_cell (c : CellId) (t : (sqSig N F).Ty) (M : Exp (sqSig N F))
    (hmem : (c, t, M) ∈ P.toPkg.cells) (huniq : ∀ p ∈ P.toPkg.cells, p.1 = c → p = (c, t, M)) :
    P.toPkg.initMem.cell c = M.eval ((Mem.empty (sqSig N F)).env []) := by
  unfold Pkg.initMem
  cases hf : P.toPkg.cells.find? (·.1 == c) with
  | none =>
    have := List.find?_eq_none.1 hf _ hmem
    simp at this
  | some p =>
    have hp := List.find?_some hf
    have hpe := huniq p (List.mem_of_find?_eq_some hf) (by simpa using hp)
    simp only [hf, hpe]

/-- The initial memory of the package with the names drawn to the values of `ν` encodes `ν` and
the empty history. -/
theorem memEnc_init (ν : NameVal N) :
    P.MemEnc ν [] (P.toPkg.initMem.write [] (keyBinds P.toPkg.init (nameKey F ν))) := by
  have hkb : keyBinds P.toPkg.init (nameKey F ν) =
      (nameList N).map fun n => (sqNameVar A n, sqNameVal F ν n) := by
    simp [keyBinds, toPkg, nameKey, nameKeyOf, List.zip_map', List.map_map]
  rw [hkb]
  refine ⟨fun n => ?_, ?_, fun r => ?_, fun y => ?_⟩
  · refine Mem.write_arr_of_forall_eq _ _ _ _ _
      ⟨_, List.mem_map.2 ⟨n, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, rfl⟩ ?_
    intro b hb heq
    obtain ⟨n', -, rfl⟩ := List.mem_map.1 hb
    obtain rfl : n' = n :=
      (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel heq))
    rfl
  · rw [Mem.write_cell]
    rfl
  · rw [Mem.write_cell]
    refine ⟨?_, fun v hv => by cases hv⟩
    rw [P.initMem_cell (C.setCode r) SqTy.msg (sqBoolE false) ?_ ?_]
    · rfl
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
        ⟨r, Finset.mem_toList.2 (Finset.mem_univ _), by simp⟩)
    · intro p hp hpc
      rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd hpc.symm (C.setCode_ne_exec r)
      · obtain ⟨r', -, hp⟩ := List.mem_flatMap.1 hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · exact absurd hpc (C.valCode_ne_setCode _ _)
        · obtain rfl : r' = r := C.setCode_injective hpc
          rfl
  · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ fun hx => ?_]
    · simp [Pkg.initMem]
    · obtain ⟨b, hb, heq⟩ := List.mem_map.1 hx
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
      have := A.varCode_lt .done y
      simp only [sqNameVar] at heq
      grind

/-- The initial configuration of the keyed system of the package satisfies the invariant at the
empty history. -/
theorem inv_init (ν : NameVal N) : P.Inv ν [] P.keyedS.init.2 := by
  refine ⟨rfl, ?_, Or.inr rfl, fun y => ?_, rfl, rfl⟩
  · exact P.memEnc_init ν
  · simp [keyedS, Pkg.keyedOf, CvGame.sys]

/-- A call of an instance at a configuration of the invariant at `h` is refused exactly when the
event is not enabled after `h`. -/
theorem blocked_iff (ν : NameVal N) (h : SqHist F A) (c : CvConf P.game) (hc : P.Inv ν h c)
    (e : SqEv F A) : P.game.blocked c (sqCall e) = true ↔ ¬ P.Enabled h e.act e.ix := by
  obtain ⟨hav, ⟨-, -, -, hd⟩, -, hu, hst, -⟩ := hc
  have hblk : P.game.blocked c (sqCall e) = (c.stopped || c.used ⟨e.act, e.ix⟩ () ||
      !(P.toPkg.den sqRho (sqEnc F A)).avail (c.st.1.fixKey P.toPkg.init (nameKey F ν))
        ⟨e.act, e.ix⟩ () ||
      !(P.toPkg.den sqRho (sqEnc F A)).acc (c.st.1.fixKey P.toPkg.init (nameKey F ν))
        ⟨e.act, e.ix⟩ () e.inp) := by
    rw [← Pkg.blocked_confFix sqRho (sqEnc F A) P.toPkg (nameKey F ν) c]
    rfl
  rw [hblk, P.toPkg_avail sqRho _ hav, P.toPkg_acc sqRho _ hav]
  simp only [hst, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    hu, hd, Enabled]
  grind

/-- **One step of the package along a history.** At a configuration of the invariant at the
history `h`, a step of the keyed system of the package at the valuation `ν` is the point mass at
a configuration of the invariant at the history after the step `stepKS` (from `h` and its store
`storeOf`), with the output of that step. -/
theorem keyedS_step_hist (ν : NameVal N) (h : SqHist F A) (c : CvConf P.game)
    (hc : P.Inv ν h c) (e : SqEv F A) :
    ∃ c' : CvConf P.game,
      P.keyedS.step ν ((), c) e =
        SPComp.pure (((), c'), (P.stepKS ν (h, P.storeOf ν h) e).2) ∧
      P.Inv ν (P.stepKS ν (h, P.storeOf ν h) e).1.1 c' := by
  have hplug : P.keyedS.step ν ((), c) e = SPComp.map (fun q => (q.1, sqOutOf q.2))
      (liftPMF ((P.toPkg.keyedOracle sqRho (sqEnc F A) (nameKey F ν) c (sqCall e)).map
        fun r => (((), r.2), r.1))) := by
    change SPComp.map (fun q => (q.1, sqOutOf q.2)) (OProt.oracle.plugStep
      (P.toPkg.keyedOracle sqRho (sqEnc F A) (nameKey F ν)) ((), c) (sqCall e)) = _
    rw [oracle_plugStep]
  by_cases hen : P.Enabled h e.act e.ix
  · have hb : P.game.blocked c (sqCall e) = false := by
      cases hbk : P.game.blocked c (sqCall e)
      · rfl
      · exact absurd hen ((P.blocked_iff ν h c hc e).1 hbk)
    obtain ⟨hav, ⟨hn, hx, hw, hd⟩, -, hu, hst, hlog⟩ := hc
    set st := c.st.1.fixKey P.toPkg.init (nameKey F ν) with hstd
    have hsst : st.started = true := by
      rw [hstd]
      unfold DenSt.fixKey
      cases hs : c.st.1.started <;> simp [hs]
    obtain ⟨m', h1, h2, h3, h4⟩ :=
      P.toPkg_body_run ν h (P.storeOf ν h) e st hsst hav hn hx hw hen
    set E := P.entryOf ν (h, P.storeOf ν h) e with hE
    have hstore : (if E.exec then P.updStore ν (P.storeOf ν h) e.act e.ix e.inp
        else P.storeOf ν h) = P.storeOf ν (E :: h) := rfl
    rw [P.stepKS_of_enabled ν _ e hen] at h1 h2 h3 ⊢
    dsimp only at h1 h2 h3 ⊢
    rw [hstore] at h3
    let r : P.game.State × CvRet (SqOut F) × List (sqIface F A).Ev :=
      ((st.after [] (some 0) m', ()), CvRet.ret (E.exec, E.out), [some E])
    have hfix : ((P.game.ans c (sqCall e) r).1.st.1.fixKey P.toPkg.init (nameKey F ν)) =
        st.after [] (some 0) m' := rfl
    have htmp : ∀ v r, v < sqArgVar N A → v ≠ sqTmpVar N A C r := fun v r hv heq => by
      have := sqCodeVar_lt_sqTmpVar (N := N) (A := A) (C := C) r
      unfold sqCodeVar at this
      grind
    have hargs : ∀ v, v < sqArgVar N A → ∀ b ∈ [(sqArgVar N A, msgVal e.inp),
        (sqCodeVar N A, sqCodeVal F A ⟨e.act, e.ix⟩)], b.1 ≠ v := by
      intro v hv b hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl <;> simp only [sqCodeVar] <;> grind
    have hold : ∀ v, v < sqArgVar N A → (∀ k, A.varCode k E.key ≠ v) →
        m'.arr v = st.mem.arr v := fun v hv hk => by
      rw [h4 v (htmp v · hv), entryBinds_arr_ne _ _ _ hk,
        Mem.write_arr_eq_of_not_mem _ _ _ _ fun hx => by
          obtain ⟨b, hb, hbx⟩ := List.mem_map.1 hx
          exact hargs v hv b hb hbx]
    refine ⟨(P.game.ans c (sqCall e) r).1, ?_, ?_⟩
    · rw [hplug]
      simp only [Pkg.keyedOracle, hb, Bool.false_eq_true, ite_false]
      unfold Pkg.gameBody
      erw [h1, PMF.pure_map, PMF.pure_map, PMF.pure_map, ← liftPMF_pure, SPComp.map_pure]
      rfl
    · refine ⟨?_, ⟨fun n => ?_, h2, h3, fun y => ?_⟩, Or.inl rfl, fun y => ?_, ?_, ?_⟩
      · rw [hfix]
        simpa [DenSt.after] using hav
      · rw [hfix]
        change m'.arr _ _ = _
        rw [hold _ (sqNameVar_lt_sqArgVar n) fun k heq => ?_]
        · exact hn n
        · have := A.varCode_lt k E.key
          simp only [sqNameVar] at heq
          grind
      · rw [hfix]
        change (m'.arr _ _).isSome = true ↔ _
        by_cases hy : y = E.key
        · subst hy
          rw [h4 _ (htmp _ · (varCode_lt_sqArgVar _ _)), entryBinds_arr_self]
          simp only [Option.isSome_some, true_iff, List.map_cons, List.mem_cons]
          exact Or.inl rfl
        · rw [hold _ (varCode_lt_sqArgVar _ _) fun k heq => hy
            (A.varCode_injective heq).2.symm, hd y, List.map_cons, List.mem_cons]
          exact ⟨Or.inr, fun h' => h'.resolve_left hy⟩
      · change Function.update c.used ⟨e.act, e.ix⟩
          (Function.update (c.used ⟨e.act, e.ix⟩) () true) y () = true ↔
            y ∈ (E :: h).map Entry.key
        by_cases hy : y = ⟨e.act, e.ix⟩
        · subst hy
          simp only [Function.update_self, true_iff, List.map_cons, List.mem_cons]
          exact Or.inl rfl
        · rw [Function.update_of_ne hy, hu y, List.map_cons, List.mem_cons]
          exact ⟨Or.inr, fun h' => h'.resolve_left hy⟩
      · simp [CvGame.ans, CvGame.next, hst, CvRet.isAbort]
      · change c.log ++ [some E] = (E :: h).reverse.map some
        simp [hlog]
  · have hb : P.game.blocked c (sqCall e) = true := (P.blocked_iff ν h c hc e).2 hen
    have hs : P.stepKS ν (h, P.storeOf ν h) e = ((h, P.storeOf ν h), (false, .empty)) := by
      simp [stepKS, hen]
    refine ⟨c, ?_, ?_⟩
    · rw [hplug, hs]
      simp only [Pkg.keyedOracle, hb, ite_true, PMF.pure_map, ← liftPMF_pure, SPComp.map_pure,
        sqOutOf]
    · rw [hs]
      exact hc

/-- The run of the keyed system of the package at the valuation `ν` on the events `es`, the
newest first: the distribution of the state reached. -/
noncomputable def keyedRun (ν : NameVal N) : List (SqEv F A) → SPComp (Unit × CvConf P.game)
  | [] => SPComp.pure P.keyedS.init
  | e :: es => SPComp.bind (keyedRun ν es) fun t => SPComp.map Prod.fst (P.keyedS.step ν t e)

/-- The history after the events `es`, the newest first, under the steps `stepKS` at the
valuation `ν` from the empty history and its store. -/
noncomputable def histRun (ν : NameVal N) : List (SqEv F A) → SqHist F A
  | [] => []
  | e :: es => (P.stepKS ν (histRun ν es, P.storeOf ν (histRun ν es)) e).1.1

/-- **The configurations of the package along a history.** The run of the keyed system of the
package at the valuation `ν` on any events is the point mass at a configuration of the invariant
at the history that the steps `stepKS` reach on the same events. -/
theorem toPkg_hist (ν : NameVal N) (es : List (SqEv F A)) :
    ∃ c : CvConf P.game, P.keyedRun ν es = SPComp.pure ((), c) ∧ P.Inv ν (P.histRun ν es) c := by
  induction es with
  | nil => exact ⟨P.keyedS.init.2, rfl, P.inv_init ν⟩
  | cons e es ih =>
    obtain ⟨c, hrun, hc⟩ := ih
    obtain ⟨c', hstep, hc'⟩ := P.keyedS_step_hist ν _ c hc e
    refine ⟨c', ?_, hc'⟩
    rw [keyedRun, hrun, SPComp.pure_bind, hstep, SPComp.map_pure]

/-- The system of the steps `stepKS` of a protocol at the valuation `ν`, from the empty history
and the empty store. -/
noncomputable def stepSys (ν : NameVal N) :
    Sys (SqHist F A × SqStore F C) (SqEv F A) (SqOut F) where
  init := ([], fun _ => none)
  step t e := SPComp.pure (P.stepKS ν t e)

/-- The initial configuration of the keyed system of the package satisfies the invariant at the
history of its log. -/
theorem inv_histOf_init (ν : NameVal N) :
    P.Inv ν (P.histOf P.keyedS.init.2) P.keyedS.init.2 := by
  rw [P.histOf_of_inv (P.inv_init ν)]
  exact P.inv_init ν

/-- The initial configuration of the keyed system of the package is read as the initial state of
the system of the steps `stepKS`. -/
theorem histOf_init_stepSys (ν : NameVal N) :
    (P.histOf P.keyedS.init.2, P.storeOf ν (P.histOf P.keyedS.init.2)) = (P.stepSys ν).init := by
  rw [P.histOf_of_inv (P.inv_init ν)]
  rfl

/-- A step of the keyed system of the package from a configuration of the invariant at the
history of its log is a point mass at such a configuration. -/
theorem keyedS_stepSys_pres (ν : NameVal N) (t : Unit × CvConf P.game) (e : SqEv F A)
    (ht : P.Inv ν (P.histOf t.2) t.2) :
    ∃ (α : Type) (c : SPComp α) (g : α → (Unit × CvConf P.game) × SqOut F),
      (P.keyedS.withKey ν).step t e = SPComp.bind c (fun a => SPComp.pure (g a)) ∧
        ∀ a, P.Inv ν (P.histOf (g a).1.2) (g a).1.2 := by
  rcases t with ⟨⟨⟩, c⟩
  obtain ⟨c', hstep, hc'⟩ := P.keyedS_step_hist ν _ c ht e
  refine ⟨Unit, SPComp.pure (), fun _ => (((), c'),
    (P.stepKS ν (P.histOf c, P.storeOf ν (P.histOf c)) e).2), ?_, fun _ => ?_⟩
  · rw [KeyedSys.withKey_step, hstep, SPComp.pure_bind]
  · change P.Inv ν (P.histOf c') c'
    rw [P.histOf_of_inv hc']
    exact hc'

/-- A step of the keyed system of the package from a configuration of the invariant at the
history of its log, read as the history with its store, is the step `stepKS`. -/
theorem keyedS_stepSys_step (ν : NameVal N) (t : Unit × CvConf P.game) (e : SqEv F A)
    (ht : P.Inv ν (P.histOf t.2) t.2) :
    SPComp.map (fun p => ((P.histOf p.1.2, P.storeOf ν (P.histOf p.1.2)), p.2))
        ((P.keyedS.withKey ν).step t e) =
      (P.stepSys ν).step (P.histOf t.2, P.storeOf ν (P.histOf t.2)) e := by
  rcases t with ⟨⟨⟩, c⟩
  obtain ⟨c', hstep, hc'⟩ := P.keyedS_step_hist ν _ c ht e
  rw [KeyedSys.withKey_step, hstep, SPComp.map_pure]
  change SPComp.pure ((P.histOf c', P.storeOf ν (P.histOf c')), _) =
    SPComp.pure (P.stepKS ν (P.histOf c, P.storeOf ν (P.histOf c)) e)
  rw [P.histOf_of_inv hc', ← P.stepKS_storeOf]

/-- **The package runs the protocol.** At every valuation `ν`, the keyed system of the package
with the key of `ν` realizes at distance `0` the system of the steps `stepKS` at `ν`; a
configuration of the package is read as the history of its log (`histOf`) with its store. -/
theorem keyedS_indist_stepSys (ν : NameVal N) :
    Indist (P.keyedS.withKey ν) (P.stepSys ν) fun _ _ => 0 :=
  realizes_zero_of_stepMap_on _ _ (fun t => P.Inv ν (P.histOf t.2) t.2)
    (fun t => (P.histOf t.2, P.storeOf ν (P.histOf t.2))) (P.inv_histOf_init ν)
    (P.histOf_init_stepSys ν) (P.keyedS_stepSys_pres ν) (P.keyedS_stepSys_step ν)

end SqProtoS

namespace SqProtoS

variable (P : SqProtoS N F A C)

/-- At every valuation `ν`, the keyed system of the package with the key of `ν` and the system of
the steps `stepKS` at `ν` have the same views. -/
theorem view_keyedS_stepSys (ν : NameVal N) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view (P.keyedS.withKey ν) Z = view (P.stepSys ν) Z :=
  view_eq_of_stepMap_on _ _ (fun t => P.Inv ν (P.histOf t.2) t.2)
    (fun t => (P.histOf t.2, P.storeOf ν (P.histOf t.2))) (P.inv_histOf_init ν)
    (P.histOf_init_stepSys ν) (P.keyedS_stepSys_pres ν) (P.keyedS_stepSys_step ν) Z

/-! ## The system as the lazily keyed system -/

/-- Unfolding lemma of `sysS`: a step is the step of the game on the call of the event, with the
Squirrel output of its output. -/
theorem sysS_step (c : CvConf P.game) (e : SqEv F A) :
    P.sysS.step c e = SPComp.map (fun q => (q.1, sqOutOf q.2)) (P.game.sys.step c (sqCall e)) :=
  rfl

/-- The configuration of the game that a state of the lazily keyed system of the package stands
for: the configuration itself without a valuation, and with the valuation `ν` the configuration
with the draws of the first activation fixed to the values of the names under `ν`. -/
noncomputable def lazyConf (t : Option (NameVal N) × (Unit × CvConf P.game)) : CvConf P.game :=
  t.1.elim t.2.2 fun ν => P.toPkg.confFix sqRho (sqEnc F A) (nameKey F ν) t.2.2

/-- An event that does not read the valuation steps without it. -/
theorem keyedS_step_of_not_uses (ν : NameVal N) (t : Unit × CvConf P.game) (e : SqEv F A)
    (hu : P.keyedS.uses t e = false) : P.keyedS.step ν t e = P.keyedS.step₀ t e := by
  simp only [keyedS]
  rw [Pkg.keyedOf_step_of_not_uses _ _ _ _ _ _ hu]

/-- A step of the lazily keyed system with the valuation `ν`, read as a configuration of the game,
is the step of the system from the configuration with the draws fixed to `ν`. -/
theorem lazy_step_map_some (ν : NameVal N) (c : CvConf P.game) (e : SqEv F A) :
    SPComp.map (fun p => (P.lazyConf p.1, p.2))
        ((P.keyedS.lazy (PMF.uniformFintype (NameVal N))).step (some ν, ((), c)) e) =
      P.sysS.step (P.toPkg.confFix sqRho (sqEnc F A) (nameKey F ν) c) e := by
  rw [sysS_step, ← P.toPkg.keyedOf_step_map sqRho (sqEnc F A) (nameKey F ν) c (sqCall e)]
  simp only [KeyedSys.lazy, KeyedSys.lazyStep, keyedS, lazyConf, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind, Option.elim]

/-- **The first call as a draw of the valuation.** An unrefused call of the game of the package
from a configuration whose initial draws have not run is the average over a uniform valuation `ν`
of the call from the configuration with the draws fixed to `ν`. -/
theorem game_step_eq_bind (c : CvConf P.game) (a : CvCall (sqIface F A))
    (hb : P.game.blocked c a = false) (hs : c.st.1.started = false) :
    P.game.sys.step c a =
      SPComp.bind (liftPMF (PMF.uniformFintype (NameVal N))) fun ν =>
        P.game.sys.step (P.toPkg.confFix sqRho (sqEnc F A) (nameKey F ν) c) a := by
  rw [P.toPkg.game_step_unblocked sqRho (sqEnc F A) c a hb,
    P.toPkg.gameBody_eq_bind sqRho (sqEnc F A) _ a hs
      (P.toPkg.avail_of_unblocked sqRho (sqEnc F A) hb), initDist_toPkg, PMF.bind_map]
  erw [PMF.map_bind, ← liftPMF_bind_liftPMF]
  congr 1
  funext ν
  rw [P.toPkg.game_step_unblocked sqRho (sqEnc F A) _ a
    (by rw [Pkg.blocked_confFix]; exact hb)]
  rfl

/-- **The lazily keyed system steps as the system of the package.** A step of the lazily keyed
system of the package, read as a configuration of the game (`lazyConf`), is the step of the
system of the package. -/
theorem lazy_step_map (t : Option (NameVal N) × (Unit × CvConf P.game)) (e : SqEv F A) :
    SPComp.map (fun p => (P.lazyConf p.1, p.2))
        ((P.keyedS.lazy (PMF.uniformFintype (NameVal N))).step t e) =
      P.sysS.step (P.lazyConf t) e := by
  rcases t with ⟨_ | ν, ⟨⟩, c⟩
  · cases hu : P.keyedS.uses ((), c) e
    · rw [KeyedSys.lazy_step_none_of_not_uses _ _ hu]
      simp only [keyedS, Pkg.keyedOf, lazyConf, sysS_step, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind, Option.elim]
    · have hb : P.game.blocked c (sqCall e) = false ∧ c.st.1.started = false := by
        simpa [keyedS, Pkg.keyedOf] using hu
      rw [KeyedSys.lazy_step_none_of_uses _ _ hu]
      have hF := fun ν => P.lazy_step_map_some ν c e
      simp only [KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind] at hF ⊢
      simp only [hF]
      rw [sampleFrom_ofPMF_eq_liftPMF]
      simp only [lazyConf, Option.elim, sysS_step, P.game_step_eq_bind c _ hb.1 hb.2,
        SPComp.map, SPComp.bind_assoc]
  · exact P.lazy_step_map_some ν c e

/-- **The view of the system of a protocol with cells** is the average over the valuations of
the views of the keyed system of the package with the valuation drawn at the start. -/
theorem view_sysS {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view P.sysS Z =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν => view (P.keyedS.withKey ν) Z := by
  rw [← view_eq_of_stepMap _ _ P.lazyConf rfl P.lazy_step_map Z,
    KeyedSys.view_lazy _ _ P.keyedS_step_of_not_uses, CatCrypt.NonUniform.ofPMF_uniformFintype,
    CatCrypt.NonUniform.sampleFrom_uniform]

/-! ## The Squirrel state of a configuration -/

/-- The arrays of the names of a memory hold the values of at most one valuation. -/
theorem namesEnc_unique {ν ν' : NameVal N} {m : Mem (sqSig N F)} (h : NamesEnc A ν m)
    (h' : NamesEnc A ν' m) : ν = ν' := by
  funext s i
  have := (h ⟨s, i⟩).symm.trans (h' ⟨s, i⟩)
  simp only [Option.some.injEq, sqNameVal] at this
  grind

open Classical in
/-- The valuation of the names that a configuration of the game of the package holds: the values
of the name arrays of its memory, once the draws of the first activation have run. -/
noncomputable def valOf (c : CvConf P.game) : Option (NameVal N) :=
  if h : c.st.1.started = true ∧ ∃ ν, NamesEnc A ν c.st.1.mem then some (Classical.choose h.2)
  else none

/-- **The Squirrel state of a configuration** of the game of the package: the valuation it holds,
the history of its log and the store after that history; the state without valuation and with
the empty history while it holds no valuation. -/
noncomputable def absS (c : CvConf P.game) : SqStateS F A C :=
  match P.valOf c with
  | none => (none, ([], fun _ => none))
  | some ν => (some ν, (P.histOf c, P.storeOf ν (P.histOf c)))

/-- Fixing the initial draws of a configuration whose draws have run leaves it. -/
theorem confFix_of_started (k : List (Val (sqSig N F))) (c : CvConf P.game)
    (hs : c.st.1.started = true) : P.toPkg.confFix sqRho (sqEnc F A) k c = c := by
  have hf : DenSt.fixKey P.toPkg.init k c.st.1 = c.st.1 := ite_eq_left hs
  simp only [Pkg.confFix, hf]

/-- At a configuration of the invariant at `h` whose draws have run, the Squirrel state is the
valuation, `h` and its store. -/
theorem absS_of_inv {ν : NameVal N} {h : SqHist F A} {c : CvConf P.game} (hc : P.Inv ν h c)
    (hs : c.st.1.started = true) : P.absS c = (some ν, (h, P.storeOf ν h)) := by
  have hf : DenSt.fixKey P.toPkg.init (nameKey F ν) c.st.1 = c.st.1 := ite_eq_left hs
  have hn : NamesEnc A ν c.st.1.mem := by
    have := hc.2.1.1
    rwa [hf] at this
  have hv : P.valOf c = some ν := by
    unfold valOf
    split
    · next hex => exact congrArg some (namesEnc_unique (Classical.choose_spec hex.2) hn)
    · next hex => exact absurd ⟨hs, ν, hn⟩ hex
  simp only [absS, hv, P.histOf_of_inv hc]

/-- A configuration whose log is empty has the Squirrel state of a valuation or none, with the
empty history and the empty store. -/
theorem absS_of_histOf_nil (c : CvConf P.game) (hh : P.histOf c = []) :
    ∃ o, P.absS c = (o, ([], fun _ => none)) := by
  unfold absS
  cases P.valOf c with
  | none => exact ⟨none, rfl⟩
  | some ν => exact ⟨some ν, by rw [hh]; rfl⟩

/-- The states of the lazily keyed system of the package that its runs reach: the initial state,
and the states with a valuation `ν` whose configuration satisfies the invariant at the history of
its log. -/
def LazyInv (t : Option (NameVal N) × (Unit × CvConf P.game)) : Prop :=
  t = (none, P.keyedS.init) ∨ ∃ ν, t.1 = some ν ∧ P.Inv ν (P.histOf t.2.2) t.2.2

/-- A step of the lazily keyed system of the package from a reached state reaches reached
states. -/
theorem lazy_pres (t : Option (NameVal N) × (Unit × CvConf P.game)) (e : SqEv F A)
    (ht : P.LazyInv t) :
    ∃ (α : Type) (c : SPComp α)
      (g : α → (Option (NameVal N) × (Unit × CvConf P.game)) × SqOut F),
      (P.keyedS.lazy (PMF.uniformFintype (NameVal N))).step t e =
          SPComp.bind c (fun a => SPComp.pure (g a)) ∧ ∀ a, P.LazyInv (g a).1 := by
  rcases ht with rfl | ⟨ν, ht1, ht⟩
  · cases hu : P.keyedS.uses P.keyedS.init e
    · have hb : P.game.blocked P.keyedS.init.2 (sqCall e) = true := by
        have hs0 : P.keyedS.init.2.st.1.started = false := rfl
        cases hbk : P.game.blocked P.keyedS.init.2 (sqCall e)
        · have h1 : P.keyedS.uses P.keyedS.init e = true := by
            change (!P.game.blocked _ _ && !P.keyedS.init.2.st.1.started) = true
            rw [hbk, hs0]
            rfl
          rw [hu] at h1
          exact absurd h1 Bool.false_ne_true
        · rfl
      refine ⟨Unit, SPComp.pure (), fun _ => ((none, P.keyedS.init), (false, .empty)), ?_,
        fun _ => Or.inl rfl⟩
      rw [KeyedSys.lazy_step_none_of_not_uses _ _ hu]
      simp only [keyedS, Pkg.keyedOf, SPComp.map]
      erw [sys_step_blocked _ _ _ hb]
      simp only [SPComp.pure_bind]
      rfl
    · have hc := fun ν => P.keyedS_step_hist ν [] P.keyedS.init.2 (P.inv_init ν) e
      refine ⟨NameVal N, CatCrypt.NonUniform.sampleFrom
          (CatCrypt.NonUniform.ofPMF (PMF.uniformFintype (NameVal N))),
        fun ν => ((some ν, ((), Classical.choose (hc ν))),
          (P.stepKS ν ([], P.storeOf ν []) e).2), ?_, fun ν => Or.inr ⟨ν, rfl, ?_⟩⟩
      · rw [KeyedSys.lazy_step_none_of_uses _ _ hu]
        refine congrArg (SPComp.bind _) (funext fun ν => ?_)
        erw [(Classical.choose_spec (hc ν)).1, SPComp.pure_bind]
      · have h' := (Classical.choose_spec (hc ν)).2
        change P.Inv ν (P.histOf (Classical.choose (hc ν))) (Classical.choose (hc ν))
        rwa [P.histOf_of_inv h']
  · rcases t with ⟨o, ⟨⟩, c⟩
    obtain rfl : o = some ν := ht1
    obtain ⟨c', hstep, hc'⟩ := P.keyedS_step_hist ν _ c ht e
    refine ⟨Unit, SPComp.pure (), fun _ => ((some ν, ((), c')),
      (P.stepKS ν (P.histOf c, P.storeOf ν (P.histOf c)) e).2), ?_,
      fun _ => Or.inr ⟨ν, rfl, ?_⟩⟩
    · simp only [KeyedSys.lazy, KeyedSys.lazyStep, hstep, SPComp.pure_bind]
    · change P.Inv ν (P.histOf c') c'
      rwa [P.histOf_of_inv hc']

/-- At a reached state of the lazily keyed system of the package, a bad event of Squirrel states
that is false at the empty history takes the same value at its configuration and at the
configuration it stands for (`lazyConf`). -/
theorem bad_absS_lazyConf (bad : SqStateS F A C → Bool)
    (h0 : ∀ o, bad (o, ([], fun _ => none)) = false)
    (t : Option (NameVal N) × (Unit × CvConf P.game)) (ht : P.LazyInv t) :
    bad (P.absS t.2.2) = bad (P.absS (P.lazyConf t)) := by
  rcases ht with rfl | ⟨ν, ht1, ht⟩
  · rfl
  · rcases t with ⟨o, ⟨⟩, c⟩
    obtain rfl : o = some ν := ht1
    cases hs : c.st.1.started
    · have hh : P.histOf c = [] := ht.2.2.1.resolve_left (by simp [hs])
      obtain ⟨o₁, h₁⟩ := P.absS_of_histOf_nil c hh
      obtain ⟨o₂, h₂⟩ := P.absS_of_histOf_nil (P.lazyConf (some ν, ((), c))) hh
      simp only [h₁, h₂, h0]
    · simp only [lazyConf, Option.elim, P.confFix_of_started _ c hs]

/-- At a configuration of the keyed system of the package that satisfies the invariant at the
history of its log, a bad event of Squirrel states that is false at the empty history takes the
same value at its Squirrel state and at the valuation `ν` with that history and its store. -/
theorem bad_absS_of_inv (bad : SqStateS F A C → Bool)
    (h0 : ∀ o, bad (o, ([], fun _ => none)) = false) (ν : NameVal N) (c : CvConf P.game)
    (hc : P.Inv ν (P.histOf c) c) :
    bad (P.absS c) = bad (some ν, (P.histOf c, P.storeOf ν (P.histOf c))) := by
  cases hs : c.st.1.started
  · have hh : P.histOf c = [] := hc.2.2.1.resolve_left (by simp [hs])
    obtain ⟨o, h₁⟩ := P.absS_of_histOf_nil c hh
    rw [h₁, h0, hh]
    exact (h0 _).symm
  · rw [P.absS_of_inv hc hs]

open CatCrypt.NonUniform in
open scoped ENNReal in
/-- **The bad event of a protocol with cells, averaged over the valuations.** For a bad event
of Squirrel states that is false at the empty history and store, its probability in the run of
the protocol, read at the Squirrel states of the configurations (`absS`), is the average over
the valuations `ν` of its probability in the run of the steps `stepKS` at `ν`. -/
theorem prBad_sysS_eq (bad : SqStateS F A C → Bool)
    (h0 : ∀ o, bad (o, ([], fun _ => none)) = false) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sysS (fun c => bad (P.absS c)) Z = ∑ ν : NameVal N,
      (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ * prBad (P.stepSys ν) (fun t => bad (some ν, t)) Z := by
  have hb0 : bad (P.absS P.keyedS.init.2) = false := by
    obtain ⟨o, h⟩ := P.absS_of_histOf_nil P.keyedS.init.2 rfl
    rw [h, h0]
  rw [← prBad_eq_of_stepMap_on (P.keyedS.lazy (PMF.uniformFintype (NameVal N))) P.sysS
    P.LazyInv P.lazyConf (fun t => bad (P.absS t.2.2)) (fun c => bad (P.absS c)) (Or.inl rfl)
    rfl (fun t ht => P.bad_absS_lazyConf bad h0 t ht) (fun t e ht => P.lazy_pres t e ht)
    (fun t e _ => P.lazy_step_map t e) Z]
  let Kb : KeyedSys (NameVal N) (Unit × CvConf P.game) (SqEv F A) (SqOut F × Bool) :=
    { init := P.keyedS.init
      step := fun ν t e => (withBad (P.keyedS.withKey ν) fun t => bad (P.absS t.2)).step t e
      step₀ := fun t e =>
        SPComp.map (fun p => (p.1, (p.2, bad (P.absS p.1.2)))) (P.keyedS.step₀ t e)
      uses := P.keyedS.uses }
  rw [prBad_eq_flagEnv _ _ hb0 Z]
  have e1 : view (withBad (P.keyedS.lazy (PMF.uniformFintype (NameVal N)))
      fun t => bad (P.absS t.2.2)) (flagEnv Z false).input =
      view (Kb.lazy (PMF.uniformFintype (NameVal N))) (flagEnv Z false).input := by
    refine view_eq_of_stepMap (withBad (P.keyedS.lazy (PMF.uniformFintype (NameVal N)))
      fun t => bad (P.absS t.2.2)) (Kb.lazy (PMF.uniformFintype (NameVal N))) id rfl ?_ _
    rintro ⟨_ | ν, t⟩ e
    · cases hu : P.keyedS.uses t e
      · simp only [withBad, KeyedSys.lazy, KeyedSys.lazyStep, hu, Kb, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind, id, Bool.false_eq_true, ite_false]
      · simp only [withBad, KeyedSys.lazy, KeyedSys.lazyStep, hu, Kb, KeyedSys.withKey,
          SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, id, ite_true]
    · simp only [withBad, KeyedSys.lazy, KeyedSys.lazyStep, Kb, KeyedSys.withKey, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind, id]
  rw [e1, KeyedSys.view_lazy _ _ (fun ν t e hu => by
      simp only [Kb, withBad, KeyedSys.withKey]
      rw [P.keyedS_step_of_not_uses ν t e hu]),
    ofPMF_uniformFintype, sampleFrom_uniform, SPComp.bind_assoc, prTrue_bind_sample]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← prBad_eq_of_stepMap_on (P.keyedS.withKey ν) (P.stepSys ν)
    (fun t => P.Inv ν (P.histOf t.2) t.2) (fun t => (P.histOf t.2, P.storeOf ν (P.histOf t.2)))
    (fun t => bad (P.absS t.2)) (fun t => bad (some ν, t)) (P.inv_histOf_init ν)
    (P.histOf_init_stepSys ν) (fun t ht => P.bad_absS_of_inv bad h0 ν t.2 ht)
    (P.keyedS_stepSys_pres ν) (P.keyedS_stepSys_step ν) Z, prBad_eq_flagEnv _ _ hb0 Z]
  rfl

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic
