/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.SideState

/-!
# Tests of the stateful acceptance lemmas of slot specifications

Two slot specifications with two slots without arguments and one cell, at every parameter value
that admits the call bound `2`.

## Main results

* `SideStateTest.accept_specA` — route A (`SlotSpec.accept_repl_stateMap`): the slot `false`
  answers once and then no value; the replication accepts as the keyed game `gameA` whose state
  is the flag of that slot.
* `SideStateTest.accept_specB` — route B (`SlotSpec.accept_repl_guard`): the slot `true` answers
  only after a call of the slot `false`; the replication accepts as the keyed game `gameB`, which
  answers every query, accepts the reduction through the guard filter.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.SideStateTest

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} (X : SqExt N F)

/-- The value of the Boolean constant `b`. -/
noncomputable abbrev bExp (b : Bool) : Exp (sqSigX N F X) := .app (SqFn.bool b) []

/-- Two slots without arguments and without names, one cell `0` initialised to `b₀`; the slot
`false` has the condition `cf` and writes `wf` to the cell `0`, the slot `true` has the condition
`ct` and writes `wt`; both return `true`. -/
noncomputable def spec (b₀ : Bool) (cf ct : Exp (sqSigX N F X))
    (wf wt : List (CellId × Exp (sqSigX N F X))) :
    SlotSpec X Bool (fun _ => 0) (fun _ => Unit) where
  names := []
  names_nodup := List.nodup_nil
  ops := [⟨false, ()⟩, ⟨true, ()⟩]
  mem_ops op := by rcases op with ⟨_ | _, ⟨⟩⟩ <;> simp
  q _ := 2
  cells := [(0, SqTy.msg, bExp X b₀)]
  cond o _ := if o then ct else cf
  writes o _ := if o then wt else wf
  ret _ _ := bExp X true
  tmpl _ _ := .bool true
  argOk _ _ _ := True
  ret_eval := by intros; rfl

/-- The specification of route A: the slot `false` answers while the cell `0` holds `true` and
sets it to `false`; the slot `true` always answers. -/
noncomputable abbrev specA : SlotSpec X Bool (fun _ => 0) (fun _ => Unit) :=
  spec X true (.cell 0) (bExp X true) [(0, bExp X false)] []

/-- A keyed game whose state is the flag of the slot `false`: the slot `false` answers `true`
once and then no value, the slot `true` always answers `true`. -/
noncomputable def gameA :
    KeyedGame (((_ : Bool) × Unit) × List (Val (sqSigX N F X))) (List (Val (sqSigX N F X))) where
  Key := Unit
  State := Bool
  keyDist := PMF.pure ()
  oracle _ s x :=
    if x.1.1 then PMF.pure ([msgVal (.bool true)], s)
    else if s then PMF.pure ([msgVal (.bool true)], false) else PMF.pure ([], s)
  init := true

/-- Route A: the replication of `specA` accepts as `gameA`; a second call of the slot `false`
answers no value and keeps the state. -/
theorem accept_specA (ρ : ParamVal) (nq : ((_ : Bool) × Unit) → ParamId)
    (hρ : ∀ op, 2 ≤ ρ (nq op))
    (B : OracleAdv (((_ : Bool) × Unit) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool)
    (hB : B.IsSlotBound (wfSlot X (fun _ : Bool => 0)) (wfBudget (specA X).grade)) :
    (((specA X).pkg nq).repl ρ []).accept B =
      (gameA X).accept (OracleAdv.mapQueryAnswer id id B) := by
  refine (specA X).accept_repl_stateMap ρ nq hρ (gameA X) (fun _ => ()) ?_ id id
    (fun _ c => decide (c 0 = (sqSigX N F X).boolVal true)) (fun _ _ => True) ?_ ?_ B hB
  · exact (PMF.map_const _ _).symm
  · intro k
    exact ⟨trivial, decide_eq_true rfl⟩
  · intro k s o ix args _ _ hlt
    refine ⟨?_, trivial⟩
    have hcell : ((specA X).callMem k s.2.st.1 (s.1 ⟨o, ix⟩) (o := o) args).cell 0 =
        (specA X).cellsOf ρ nq s 0 :=
      congrFun ((specA X).callMem_cell k s.2.st.1 _ (o := o) args) 0
    cases o
    · by_cases hc : (specA X).cellsOf ρ nq s 0 = (sqSigX N F X).boolVal true
      · have hc' := hcell.trans hc
        rw [(specA X).cellsOf_next_of_cond ρ nq k s false ix args hlt hc']
        have hans : (specA X).callAns ρ nq k s false ix args = [msgVal (.bool true)] :=
          ite_eq_left_of_eq_true _ _ (eq_true hc')
        have hne : ∀ (ι : IdxEnv) (M : Mem (sqSigX N F X)),
            (SlotSpec.writeMem ι [(0, bExp X false)] M).cell 0 ≠ (sqSigX N F X).boolVal true := by
          intro ι M h
          change msgVal (X := X) (Msg.bool false) = msgVal (Msg.bool true) at h
          grind
        simp only [gameA, hc, decide_true, Bool.false_eq_true, ↓reduceIte, id, PMF.pure_map,
          Prod.map, hans]
        have hd := decide_eq_false (hne [(0, s.1 ⟨false, ix⟩)]
          ((specA X).callMem k s.2.st.1 (s.1 ⟨false, ix⟩) (o := false) args))
        exact (congrArg (fun b => PMF.pure ([msgVal (X := X) (Msg.bool true)], b)) hd).symm
      · have hc' : ((specA X).cond false ix).eval (((specA X).callMem k s.2.st.1
            (s.1 ⟨false, ix⟩) args).env [(0, s.1 ⟨false, ix⟩)]) ≠ (sqSigX N F X).boolVal true :=
          fun h => hc (hcell.symm.trans h)
        rw [(specA X).cellsOf_next_of_cond_ne ρ nq k s false ix args hc',
          (specA X).callAns_of_cond_ne ρ nq k s false ix args hc']
        simp [gameA, hc, PMF.map_id]
    · have hans : (specA X).callAns ρ nq k s true ix args = [msgVal (.bool true)] :=
        ite_eq_left_of_eq_true _ _ (eq_true rfl)
      rw [(specA X).cellsOf_next_of_cond ρ nq k s true ix args hlt rfl, hans]
      have hcells : (SlotSpec.writeMem [(0, s.1 ⟨true, ix⟩)] ((specA X).writes true ix)
          ((specA X).callMem k s.2.st.1 (s.1 ⟨true, ix⟩) (o := true) args)).cell =
            (specA X).cellsOf ρ nq s :=
        (specA X).callMem_cell k s.2.st.1 _ (o := true) args
      rw [hcells]
      simp [gameA, PMF.map_id]

/-- The specification of route B: the slot `false` always answers and sets the cell `0` to
`true`; the slot `true` answers while the cell `0` holds `true`. -/
noncomputable abbrev specB : SlotSpec X Bool (fun _ => 0) (fun _ => Unit) :=
  spec X false (bExp X true) (.cell 0) [(0, bExp X true)] []

/-- A keyed game that answers `true` to every query. -/
noncomputable def gameB :
    KeyedGame (((_ : Bool) × Unit) × List (Val (sqSigX N F X))) (SqMsg F) where
  Key := Unit
  State := Unit
  keyDist := PMF.pure ()
  oracle _ s _ := PMF.pure (.bool true, s)
  init := ()

/-- The guard and the update of the filter of route B: a call of the slot `false` passes and sets
the flag; a call of the slot `true` passes when the flag is set. -/
def guardB (t : Bool) (x : ((_ : Bool) × Unit) × List (Val (sqSigX N F X))) : Bool :=
  !x.1.1 || t

/-- Route B: the replication of `specB` accepts as `gameB` accepts the reduction through the guard
filter; the calls of the slot `true` before a call of the slot `false` never reach `gameB`. -/
theorem accept_specB (ρ : ParamVal) (nq : ((_ : Bool) × Unit) → ParamId)
    (hρ : ∀ op, 2 ≤ ρ (nq op))
    (B : OracleAdv (((_ : Bool) × Unit) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool)
    (hB : B.IsSlotBound (wfSlot X (fun _ : Bool => 0)) (wfBudget (specB X).grade)) :
    (((specB X).pkg nq).repl ρ []).accept B =
      (gameB X).accept ((OProt.guardFilter
        (decide (((specB X).pkg nq).initMem.cell 0 = (sqSigX N F X).boolVal true))
        (guardB X) (guardB X) [] id (fun a => [msgVal a])).simRed B) := by
  refine (specB X).accept_repl_guard ρ nq hρ (fun _ _ _ => trivial) (gameB X) (fun _ => ()) ?_ id
    id (fun c => decide (c 0 = (sqSigX N F X).boolVal true)) (guardB X) (guardB X)
    (fun _ _ => ()) (fun _ _ => True) (fun _ => ⟨trivial, rfl⟩) ?_ ?_ ?_ B hB
  · exact (PMF.map_const _ _).symm
  · intro k s o ix args _ _ _
    have hcell : ((specB X).callMem k s.2.st.1 (s.1 ⟨o, ix⟩) (o := o) args).cell 0 =
        (specB X).cellsOf ρ nq s 0 :=
      congrFun ((specB X).callMem_cell k s.2.st.1 _ (o := o) args) 0
    cases o
    · exact iff_of_true rfl (by simp [guardB])
    · change ((specB X).callMem k s.2.st.1 (s.1 ⟨true, ix⟩) args).cell 0 = _ ↔ _
      rw [hcell]
      simp [guardB]
  · intro k s o ix args _ _ hpre
    obtain ⟨hlt, -, -, -, -, -, hc⟩ := hpre
    rw [(specB X).cellsOf_next_of_cond ρ nq k s o ix args hlt hc]
    cases o
    · exact (decide_eq_true rfl).trans (by simp [guardB])
    · have hcells : (SlotSpec.writeMem [(0, s.1 ⟨true, ix⟩)] ((specB X).writes true ix)
          ((specB X).callMem k s.2.st.1 (s.1 ⟨true, ix⟩) (o := true) args)).cell =
            (specB X).cellsOf ρ nq s :=
        (specB X).callMem_cell k s.2.st.1 _ (o := true) args
      rw [hcells]
      simp [guardB]
  · intro ν s o ix args _ _ _
    exact ⟨by simp [gameB, PMF.map_id]; rfl, trivial⟩

end CatCrypt.Crypto.SquirrelLogic.SideStateTest
