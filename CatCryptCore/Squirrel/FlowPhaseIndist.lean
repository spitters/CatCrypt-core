/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPhase

/-!
# Phase edge of the readings of a flow description

The protocol with cells, tables and phases `FlowDescP.toSqSP` of a description whose blocks all
have phase 0 and which has no switch block is indistinguishable at distance `0` from the protocol
`FlowDescT.toSqST` of its table part, in both directions.

The proof relates the systems of the steps `stepKS` at every valuation by the state map that
forgets the phase cell, on the invariant that the phase cell is unassigned.

## Main results

* `FlowDescP.Phase0Only` — every block has phase 0 and no block is a switch block.
* `FlowDescP.projS` — the store of the cells of `toSqST` of a store of `toSqSP`.
* `FlowDescP.condVal_projS`, `FlowDescP.outVal_projS`, `FlowDescP.updStore_projS`,
  `FlowDescP.updStore_phC` — the condition, the output and the updates of `toSqSP` at a store
  whose phase cell is unassigned are those of `toSqST` at its projection, and the updates leave
  the phase cell unassigned.
* `FlowDescP.stepKS_projS` — `toSqSP` is a step map of `toSqST` on those stores.
* `FlowDescP.indist_toSqSP_toSqST` — **the phase edge**: `toSqSP` and `toSqST` realize each
  other at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig}

namespace FlowDescP

variable (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)]

/-- Every block of the description has phase 0 and no block is a switch block. -/
def Phase0Only : Prop := ∀ r s b, P.phase r s b = false ∧ P.switch r s b = false

/-- The store of the cells of `toSqST` of a store of `toSqSP`: the phase cell is forgotten. -/
def projS (w : SqStore F P.cellsP) : SqStore F P.T.cellsT := fun r => w (P.emb r)

variable {P}

/-- The values of the cells of `toSqST` at a store of `toSqSP` are their values in `toSqST` at
its projection. -/
theorem cellVal_projS (ν : NameVal N) (w : SqStore F P.cellsP) :
    (fun r => P.toSqSP.cellVal ν w (P.emb r)) = P.T.toSqST.cellVal ν (P.projS w) := by
  funext r
  simp only [SqProtoS.cellVal, projS, toSqSP_init, FlowDescT.toSqST_init]

/-- At a store whose phase cell is unassigned, the condition of `toSqSP` is the condition of
`toSqST` at the projection, when every block has phase 0. -/
theorem condVal_projS (hP : P.Phase0Only) (ν : NameVal N) (w : SqStore F P.cellsP)
    (hw : w P.phC = none) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    P.toSqSP.condVal ν w a i inp = P.T.toSqST.condVal ν (P.projS w) a i inp := by
  have hb : ((P.T.toSqST.cond a i).bind fun r => .var (P.emb r)).eval ν inp
      (P.toSqSP.cellVal ν w) =
      (P.T.toSqST.cond a i).eval ν inp (P.T.toSqST.cellVal ν (P.projS w)) := by
    rw [STm.eval_bind, ← cellVal_projS ν w]
    rfl
  have hph : P.phaseAt a i = false := (hP _ _ _).1
  have hp : P.toSqSP.cellVal ν w P.phC = .bool false := by
    simp only [SqProtoS.cellVal, hw, toSqSP_init, Option.getD_none, STm.eval]
  simp only [SqProtoS.condVal, toSqSP_cond, phTest, hph, hp, hb, STm.eval, Msg.isTrue,
    Bool.cond_false, ite_true, ite_false, Bool.false_eq_true]

/-- The output of `toSqSP` at a store is the output of `toSqST` at its projection. -/
theorem outVal_projS (ν : NameVal N) (w : SqStore F P.cellsP) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    P.toSqSP.outVal ν w a i inp = P.T.toSqST.outVal ν (P.projS w) a i inp := by
  rw [SqProtoS.outVal, SqProtoS.outVal, ← cellVal_projS ν w]
  simp only [toSqSP, STm.eval_bind]
  rfl

/-- The projection of the store after the updates of `toSqSP` is the store after the updates of
`toSqST` at the projection. -/
theorem updStore_projS (ν : NameVal N) (w : SqStore F P.cellsP) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    P.projS (P.toSqSP.updStore ν w a i inp) = P.T.toSqST.updStore ν (P.projS w) a i inp := by
  funext r
  have hu : P.toSqSP.upd a i (P.emb r) =
      (P.T.toSqST.upd a i r).map (STm.bind fun r => .var (P.emb r)) := rfl
  simp only [projS, SqProtoS.updStore, hu]
  cases P.T.toSqST.upd a i r with
  | none => rfl
  | some t =>
    simp only [Option.map_some]
    rw [STm.eval_bind, ← cellVal_projS ν w]
    rfl

/-- Without a switch block, the updates of `toSqSP` leave the phase cell as it is. -/
theorem updStore_phC (hP : P.Phase0Only) (ν : NameVal N) (w : SqStore F P.cellsP) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) :
    P.toSqSP.updStore ν w a i inp P.phC = w P.phC := by
  have hs : P.switchAt a i = false := (hP _ _ _).2
  have hu : P.toSqSP.upd a i P.phC = none := by
    change P.phUpd a i = none
    simp [phUpd, hs]
  simp only [SqProtoS.updStore, hu]

/-- **`toSqSP` is a step map of `toSqST`** at a store whose phase cell is unassigned, when every
block has phase 0 and no block is a switch block: the history and the output of a step agree,
the projection of the store after it is the store after the step of `toSqST` at the projection,
and the phase cell stays unassigned. -/
theorem stepKS_projS (hP : P.Phase0Only) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F P.cellsP) (hw : w P.phC = none) (e : SqEv F A) :
    (P.toSqSP.stepKS ν (h, w) e).1.1 = (P.T.toSqST.stepKS ν (h, P.projS w) e).1.1 ∧
      P.projS (P.toSqSP.stepKS ν (h, w) e).1.2 =
        (P.T.toSqST.stepKS ν (h, P.projS w) e).1.2 ∧
      (P.toSqSP.stepKS ν (h, w) e).2 = (P.T.toSqST.stepKS ν (h, P.projS w) e).2 ∧
      (P.toSqSP.stepKS ν (h, w) e).1.2 P.phC = none := by
  have hen : P.toSqSP.Enabled h e.act e.ix ↔ P.T.toSqST.Enabled h e.act e.ix := Iff.rfl
  unfold SqProtoS.stepKS
  split_ifs <;>
    simp_all [condVal_projS hP ν w hw, outVal_projS, updStore_projS, updStore_phC hP]

/-- **The phase edge.** On a description with phases whose blocks all have phase 0 and none of
which is a switch block, the protocol with cells, tables and phases and the protocol with cells
and tables of its table part realize each other at distance `0`. -/
theorem indist_toSqSP_toSqST (hP : P.Phase0Only) :
    Indist P.toSqSP.sysS P.T.toSqST.sysS (fun _ _ => 0) ∧
      Indist P.T.toSqST.sysS P.toSqSP.sysS (fun _ _ => 0) := by
  have hv : ∀ {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)),
      view P.toSqSP.sysS Z = view P.T.toSqST.sysS Z := by
    intro ζ Z
    rw [P.toSqSP.view_sysS, P.T.toSqST.view_sysS]
    refine congrArg (SPComp.bind _) (funext fun ν => ?_)
    rw [P.toSqSP.view_keyedS_stepSys ν Z, P.T.toSqST.view_keyedS_stepSys ν Z]
    refine view_eq_of_stepMap_on _ _ (fun t => t.2 P.phC = none)
      (fun t => (t.1, P.projS t.2)) rfl rfl (fun t e ht => ?_) (fun t e ht => ?_) Z
    · rcases t with ⟨h, w⟩
      refine ⟨Unit, SPComp.pure (), fun _ => P.toSqSP.stepKS ν (h, w) e, ?_, fun _ => ?_⟩
      · simp [SqProtoS.stepSys, SPComp.pure_bind]
      · exact (stepKS_projS hP ν h w ht e).2.2.2
    · rcases t with ⟨h, w⟩
      have hs := stepKS_projS hP ν h w ht e
      simp [SqProtoS.stepSys, SPComp.map_pure, hs.1, hs.2.1, hs.2.2.1]
  have h : Indist P.toSqSP.sysS P.T.toSqST.sysS (fun _ _ => 0) := fun ζ => by
    rw [show (view P.toSqSP.sysS : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) =
      view P.T.toSqST.sysS from funext hv]
    exact DistC.refl _
  exact ⟨h, fun ζ => (h ζ).symm⟩

end FlowDescP

end CatCrypt.Crypto.SquirrelLogic
