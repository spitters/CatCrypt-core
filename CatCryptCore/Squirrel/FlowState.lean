/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Flow
public import CatCryptCore.Squirrel.State.Fresh

/-!
# Flow descriptions as protocols with cells

A block of a flow description reads, through its variables `Fin b`, the inputs of the earlier
blocks of its session. The generator `FlowDesc.toSqS` gives these reads a protocol with cells:
the cell signature `FlowDesc.cells` has one cell for every role, session and block, the success
action of a block writes its input to the cell of its block, and the variable `k` of a block
reads the cell of block `k` of the same session. A cell is local to its session, as in the
pure-cell discipline of SAPIC+.

## Main results

* `Block.guard` — the conjunction of the checks of a block, over its variables;
  `Block.isTrue_eval_guard`.
* `FlowDesc.cells`, `FlowDesc.cellAt`, `FlowDesc.cellOf` — the cells of a description, the cell
  of a block of a session and the cell of an action instance.
* `FlowDesc.toSqS` — the protocol with cells of a description.
* `FlowDesc.inputAt`, `FlowDesc.earlier` — the input recorded in a history for a cell, and the
  earlier inputs of the session of an action instance.
* `FlowDesc.storeOf_toSqS` — the store after a history holds at each cell the input of the
  newest executed success entry of its block.
* `FlowDesc.toSqS_condVal`, `FlowDesc.toSqS_outVal` — **adequacy**: at the store of a history,
  the condition and the output of an action instance are those of its block evaluated at the
  earlier inputs of its session in that history.
* `FlowDesc.toSqS_fresh` — a name that occurs in no block of a
  description is fresh (`SqProtoS.Fresh`) in its protocol with cells, the side condition of
  `fresh_localS`.
* `FlowDesc.toSqS_stepKS_of_sqOK`, `FlowDesc.indist_toSqS`, `FlowDesc.indist_toS_toSqS` —
  on a description that reads no earlier input, a step of `toSqS` is a step of `toSq` with the
  store added, and `toSqS` realizes `toSq` and `(toSq D).toS` at distance `0` in both
  directions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig}

namespace Block

variable {Evt V : Type}

/-- The guard of a block over its variables: the conjunction of the terms of its checks. -/
def guard (B : Block N F Evt V) : STm N F V :=
  STm.conj (B.checks.map Check.tm)

/-- The guard of a block holds when each of its checks holds. -/
theorem isTrue_eval_guard (B : Block N F Evt V) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    (B.guard.eval ν inp ρ).isTrue = B.checks.all fun c => (c.tm.eval ν inp ρ).isTrue := by
  simp [guard, STm.isTrue_eval_conj, List.all_map, Function.comp_def]

end Block

namespace FlowDesc

variable (D : FlowDesc N F A) [Fintype D.Role] [DecidableEq D.Role] [∀ r, Fintype (D.Sess r)]
  [∀ r, DecidableEq (D.Sess r)]

/-- The cells of a description: one cell symbol for every role, indexed by a session of the
role and a block. -/
def cells : CellSig where
  Cell := D.Role
  Idx r := D.Sess r × Fin (D.len r)

/-- The cell of block `b` of session `s` of role `r`. -/
def cellAt (r : D.Role) (s : D.Sess r) (b : Fin (D.len r)) : CRef D.cells := ⟨r, (s, b)⟩

/-- The cell of the block of the action instance `(a, i)`. -/
def cellOf (a : A.Act) (i : A.Ix a) : CRef D.cells := D.cellAt (D.role a) (D.sess a i) (D.pos a)

/-- The substitution of the variables of the block of `(a, i)`: the earlier input `k` is the
cell of block `k` of the same session. -/
def cellSub (a : A.Act) (i : A.Ix a) (k : Fin (D.pos a).val) : STm N F (CRef D.cells) :=
  .var (D.cellAt (D.role a) (D.sess a i) ⟨k.val, k.isLt.trans (D.pos a).isLt⟩)

/-- **The protocol with cells of a flow description.** A success action has the guard of its
block and its output, a failure action the negated guard and the failure output, both with the
earlier inputs read from the cells of the session; a success action writes its input to the
cell of its block. The cells start at `false`; the dependencies are those of `toSq`. -/
@[simps]
noncomputable def toSqS : SqProtoS N F A D.cells where
  init _ := .bool false
  cond a i := bif D.ok a then (D.blkAt a i).guard.bind (D.cellSub a i)
    else .ite ((D.blkAt a i).guard.bind (D.cellSub a i)) (.bool false) (.bool true)
  out a i := bif D.ok a then (D.blkAt a i).out.bind (D.cellSub a i)
    else ((D.blkAt a i).onFail.map (STm.bind (D.cellSub a i))).getD (.bool false)
  upd a i r := if D.ok a = true ∧ r = D.cellOf a i then some .input else none
  dep := D.toSq.dep

/-- The entries of a history that write the cell `c`: executed success entries of its block. -/
def writes (c : CRef D.cells) (x : Entry A (SqMsg F)) : Bool :=
  x.exec && D.ok x.act && decide (D.cellOf x.act x.ix = c)

/-- The input recorded in the history `h` for the cell `c`: the input of the newest executed
success entry of its block, or `false` when there is none. -/
def inputAt (h : SqHist F A) (c : CRef D.cells) : SqMsg F :=
  ((h.find? (D.writes c)).map Entry.inp).getD (.bool false)

/-- The earlier inputs of the session of `(a, i)` recorded in the history `h`: the input `k` is
the one recorded for the cell of block `k` of the session. -/
def earlier (h : SqHist F A) (a : A.Act) (i : A.Ix a) : Fin (D.pos a).val → SqMsg F :=
  fun k => D.inputAt h (D.cellAt (D.role a) (D.sess a i) ⟨k.val, k.isLt.trans (D.pos a).isLt⟩)

/-- The store after a history holds, at each cell, the input of the newest executed success
entry of its block. -/
theorem storeOf_toSqS (ν : NameVal N) (h : SqHist F A) (c : CRef D.cells) :
    D.toSqS.storeOf ν h c = (h.find? (D.writes c)).map Entry.inp := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    by_cases hw : D.writes c x = true
    · have hx : x.exec = true ∧ D.ok x.act = true ∧ D.cellOf x.act x.ix = c := by
        grind [writes]
      simp [SqProtoS.storeOf, SqProtoS.updStore, hw, hx, STm.eval]
    · simp only [SqProtoS.storeOf, List.find?_cons, hw, ← ih]
      split
      · simp only [SqProtoS.updStore, toSqS_upd]
        split_ifs with hc
        · grind [writes]
        · rfl
      · rfl

/-- The value of a cell at the store after a history is the input recorded for it. -/
theorem cellVal_storeOf_toSqS (ν : NameVal N) (h : SqHist F A) :
    D.toSqS.cellVal ν (D.toSqS.storeOf ν h) = D.inputAt h := by
  funext c
  simp only [SqProtoS.cellVal, storeOf_toSqS, inputAt, toSqS_init, STm.eval]

/-- A term of the block of `(a, i)` with its variables read from the cells evaluates, at the
store after `h`, as the term at the earlier inputs of the session recorded in `h`. -/
theorem eval_bind_cellSub (ν : NameVal N) (inp : SqMsg F) (h : SqHist F A) (a : A.Act)
    (i : A.Ix a) (t : STm N F (Fin (D.pos a).val)) :
    (t.bind (D.cellSub a i)).eval ν inp (D.toSqS.cellVal ν (D.toSqS.storeOf ν h)) =
      t.eval ν inp (D.earlier h a i) := by
  rw [STm.eval_bind, cellVal_storeOf_toSqS]
  rfl

/-- **Adequacy of the condition.** At the store after the history `h`, the condition of the
instance `(a, i)` holds exactly when every check of its block holds at the earlier inputs of its
session recorded in `h` (a success action), or when some check fails (a failure action). -/
theorem toSqS_condVal (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    D.toSqS.condVal ν (D.toSqS.storeOf ν h) a i inp =
      bif D.ok a then (D.blkAt a i).checks.all fun c => (c.tm.eval ν inp (D.earlier h a i)).isTrue
      else !(D.blkAt a i).checks.all fun c => (c.tm.eval ν inp (D.earlier h a i)).isTrue := by
  cases hok : D.ok a
  · simp only [SqProtoS.condVal, toSqS_cond, hok, Bool.cond_false, STm.eval, eval_bind_cellSub,
      Block.isTrue_eval_guard]
    split <;> simp_all [Msg.isTrue]
  · simp only [SqProtoS.condVal, toSqS_cond, hok, Bool.cond_true, eval_bind_cellSub,
      Block.isTrue_eval_guard]

/-- **Adequacy of the output.** At the store after the history `h`, the output of the instance
`(a, i)` is the output of its block (a success action) or its failure output (a failure action),
evaluated at the earlier inputs of its session recorded in `h`. -/
theorem toSqS_outVal (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    D.toSqS.outVal ν (D.toSqS.storeOf ν h) a i inp =
      bif D.ok a then (D.blkAt a i).out.eval ν inp (D.earlier h a i)
      else ((D.blkAt a i).onFail.map fun t => t.eval ν inp (D.earlier h a i)).getD
        (.bool false) := by
  cases hok : D.ok a
  · cases hf : (D.blkAt a i).onFail <;>
      simp [SqProtoS.outVal, toSqS_out, hok, hf, STm.eval, eval_bind_cellSub]
  · simp [SqProtoS.outVal, toSqS_out, hok, eval_bind_cellSub]

/-- **Freshness of a name in `toSqS`.** A name that occurs in no guard, output and failure
output of the blocks of a description occurs in no term of its protocol with cells. -/
theorem toSqS_fresh (s : N.Sym) (y : N.Idx s)
    (hB : ∀ a i, (D.blkAt a i).guard.occurs s y = false ∧ (D.blkAt a i).out.occurs s y = false ∧
      ∀ t, (D.blkAt a i).onFail = some t → t.occurs s y = false) :
    D.toSqS.Fresh s y := by
  have hσ : ∀ a i x, (D.cellSub a i x).occurs s y = false := fun _ _ _ => rfl
  refine ⟨fun _ => rfl, fun a i => ⟨?_, ?_, ?_⟩⟩
  · rw [toSqS_cond]
    cases D.ok a <;>
      simp [STm.occurs, STm.occurs_bind_eq_false s y _ (hσ a i) _ (hB a i).1]
  · rw [toSqS_out]
    cases hok : D.ok a
    · cases hf : (D.blkAt a i).onFail with
      | none => rfl
      | some t =>
        simp [STm.occurs_bind_eq_false s y _ (hσ a i) _ ((hB a i).2.2 t hf)]
    · simp [STm.occurs_bind_eq_false s y _ (hσ a i) _ (hB a i).2.1]
  · intro r u hu
    simp only [toSqS_upd] at hu
    split_ifs at hu
    cases hu
    rfl

/-! ## Descriptions that read no earlier input -/

omit [Fintype D.Role] [DecidableEq D.Role] [∀ r, Fintype (D.Sess r)]
  [∀ r, DecidableEq (D.Sess r)] in
/-- On a description that reads no earlier input, the closed condition of a block holds exactly
when its guard holds, at any value of the earlier inputs. -/
theorem isTrue_condTm (hD : D.SqOK) (a : A.Act) (i : A.Ix a) (ν : NameVal N) (inp : SqMsg F)
    (ρ : Fin (D.pos a).val → SqMsg F) :
    ((D.blkAt a i).condTm.eval ν inp Empty.elim).isTrue =
      ((D.blkAt a i).guard.eval ν inp ρ).isTrue := by
  have hN : (D.blkAt a i).NoVar := hD _ _ _
  simp only [Block.condTm, Block.isTrue_eval_guard, STm.isTrue_eval_conj, List.all_map]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Function.comp_apply]
  exact forall₂_congr fun c hc => by rw [Check.isTrue_eval_closeTm (hN.1 c hc) ν inp ρ]

/-- On a description that reads no earlier input, the condition of `toSqS` at any store is that
of `toSq`. -/
theorem toSqS_condVal_of_sqOK (hD : D.SqOK) (ν : NameVal N) (w : SqStore F D.cells) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) :
    D.toSqS.condVal ν w a i inp = D.toSq.condVal ν a i inp := by
  have hc := D.isTrue_condTm hD a i ν inp
    (fun x => (D.cellSub a i x).eval ν inp (D.toSqS.cellVal ν w))
  cases hok : D.ok a
  · simp only [SqProtoS.condVal, SqProto.condVal, toSqS_cond, toSq, hok, Bool.cond_false, STm.eval,
      STm.eval_bind]
    rw [hc]
  · simp only [SqProtoS.condVal, SqProto.condVal, toSqS_cond, toSq, hok, Bool.cond_true,
      STm.eval_bind]
    exact hc.symm

/-- On a description that reads no earlier input, the output of `toSqS` at any store is that of
`toSq`. -/
theorem toSqS_outVal_of_sqOK (hD : D.SqOK) (ν : NameVal N) (w : SqStore F D.cells) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) :
    D.toSqS.outVal ν w a i inp = D.toSq.outVal ν a i inp := by
  have hN : (D.blkAt a i).NoVar := hD _ _ _
  cases hok : D.ok a
  · cases hf : (D.blkAt a i).onFail with
    | none =>
      simp only [SqProtoS.outVal, SqProto.outVal, toSqS_out, toSq, hok, Bool.cond_false, hf,
        Option.map_none, Option.getD_none]
      rfl
    | some t =>
      simp only [SqProtoS.outVal, SqProto.outVal, toSqS_out, toSq, hok, Bool.cond_false, hf,
        Option.map_some, Option.getD_some, STm.eval_bind]
      exact (STm.eval_close (hN.2.2.2 t hf) ν inp _).symm
  · simp only [SqProtoS.outVal, SqProto.outVal, toSqS_out, toSq, hok, Bool.cond_true, STm.eval_bind]
    exact (STm.eval_close hN.2.2.1 ν inp _).symm

/-- On a description that reads no earlier input, a step of `toSqS` from any store makes the
step of `toSq` on the history and gives its output. -/
theorem toSqS_stepKS_of_sqOK (hD : D.SqOK) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F D.cells) (e : SqEv F A) :
    (D.toSqS.stepKS ν (h, w) e).1.1 = (D.toSq.stepK ν h e).1 ∧
      (D.toSqS.stepKS ν (h, w) e).2 = (D.toSq.stepK ν h e).2 := by
  have hen : D.toSqS.Enabled h e.act e.ix ↔ D.toSq.Enabled h e.act e.ix := Iff.rfl
  unfold SqProtoS.stepKS SqProto.stepK
  split_ifs <;>
    simp_all [toSqS_condVal_of_sqOK D hD, toSqS_outVal_of_sqOK D hD]

/-- **`toSqS` and `toSq`.** On a description that reads no earlier input, the protocol with
cells and the protocol of the description realize each other at distance `0`. -/
theorem indist_toSqS (hD : D.SqOK) :
    Indist D.toSqS.sysS D.toSq.sys (fun _ _ => 0) ∧
      Indist D.toSq.sys D.toSqS.sysS (fun _ _ => 0) := by
  have hv : ∀ {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)),
      view D.toSqS.sysS Z = view D.toSq.sys Z := by
    intro ζ Z
    rw [D.toSq.view_sys, D.toSqS.view_sysS]
    refine congrArg (SPComp.bind _) (funext fun ν => ?_)
    rw [D.toSqS.view_keyedS_stepSys ν Z]
    refine view_eq_of_stepMap _ _ Prod.fst rfl (fun t e => ?_) Z
    rcases t with ⟨h, w⟩
    simp [SqProtoS.stepSys, SPComp.map_pure, KeyedSys.withKey_step, SqProto.keyed,
      (toSqS_stepKS_of_sqOK D hD _ _ _ _).1, (toSqS_stepKS_of_sqOK D hD _ _ _ _).2]
  have h : Indist D.toSqS.sysS D.toSq.sys (fun _ _ => 0) := fun ζ => by
    rw [show (view D.toSqS.sysS : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) =
      view D.toSq.sys from funext hv]
    exact DistC.refl _
  exact ⟨h, fun ζ => (h ζ).symm⟩

/-- **`toSqS` and the embedding of `toSq`.** On a description that reads no earlier input, the
embedding `(toSq D).toS` and `toSqS D` realize each other at distance `0`: they have the same
views. -/
theorem indist_toS_toSqS (hD : D.SqOK) :
    Indist D.toSq.toS.sysS D.toSqS.sysS (fun _ _ => 0) ∧
      Indist D.toSqS.sysS D.toSq.toS.sysS (fun _ _ => 0) :=
  ⟨(D.indist_toSqS hD).2, (D.indist_toSqS hD).1⟩

end FlowDesc

end CatCrypt.Crypto.SquirrelLogic
