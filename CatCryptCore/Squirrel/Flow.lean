/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.History

/-!
# Flow descriptions of protocols and their Squirrel protocols

A flow description lists, for every role and session, the blocks of the role in program order.
A block receives one input, evaluates its checks, logs at most one event and outputs one term,
or a failure output when a check fails. A check is a Boolean term or a finite search over a list
of indices (Squirrel's `try find`). The terms of block `b` of a role read, through variables of
type `Fin b`, the inputs of the earlier blocks of the same session. The generator `toSq` turns a
description into a protocol of `CatCryptCore.Squirrel.Syntax`: one action per block and
one per failure output, with the dependencies of program order. A correspondence over the events
of a description is a local formula over the histories of that protocol. Histories and the term
utilities are those of `CatCryptCore.Squirrel.History`.

## Main results

* `Check`, `Block`, `FlowDesc` — checks, blocks and flow descriptions; the action signature `A`
  of a description names its actions, each the success or the failure action of one block.
* `FlowDesc.SqOK` — no block reads an earlier input.
* `FlowDesc.toSq` — the protocol of a description; `FlowDesc.toSq_cond_isTrue`: on a
  description in `SqOK`, the condition of a success action holds exactly when every check of
  its block holds, at every value of the earlier inputs.
* `FlowDesc.evOf`, `FlowDesc.evLog` — the event an action instance logs at an input, and the
  event log of a history.
* `Corr`, `Corr.comp` — a correspondence: every event `ea(ū)` is preceded by an executed event
  `eb(v̄)` with `rel ū v̄`; its local formula over the histories of `toSq`.
  `Corr.comp_iff_log`: the formula holds exactly when the event log before the entry satisfies
  the correspondence.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N}

/-! ## Flow descriptions -/

/-- A check of a block: a Boolean term, or a finite search over the indices of the list `L`
(Squirrel's `try find`), which holds when `c a` holds for some `a` of `L`. -/
inductive Check (N : NameSig) (F : FunSig N) (V : Type) : Type 1 where
  /-- The Boolean term `c`. -/
  | test (c : STm N F V)
  /-- The search for an index `a` of `L` at which `c a` holds. -/
  | find {I : Type} (L : List I) (c : I → STm N F V)

namespace Check

variable {V : Type}

/-- The term of a check. -/
def tm : Check N F V → STm N F V
  | test c => c
  | find L c => STm.anyOf L c

/-- The term of a check with every variable replaced by the constant `false`. -/
def closeTm : Check N F V → STm N F Empty
  | test c => c.close
  | find L c => STm.anyOf L fun a => (c a).close

/-- A check reads no variable. -/
def NoVar : Check N F V → Prop
  | test c => c.noVar = true
  | find L c => ∀ a ∈ L, (c a).noVar = true

/-- A check that reads no variable evaluates as its closed term. -/
theorem isTrue_eval_closeTm {c : Check N F V} (hc : c.NoVar) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    (c.closeTm.eval ν inp Empty.elim).isTrue = (c.tm.eval ν inp ρ).isTrue := by
  cases c with
  | test c => simp only [closeTm, tm, STm.eval_close hc ν inp ρ]
  | find L c =>
    simp only [closeTm, tm, STm.isTrue_eval_anyOf]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    exact exists_congr fun a => and_congr_right fun ha => by rw [STm.eval_close (hc a ha) ν inp ρ]

end Check

/-- A block: its checks, at most one event with its arguments, its output, and its output when a
check fails (`none`: the block has no failure action). The terms read the input of the block
(`STm.input`), the names and, through `V`, the inputs of the earlier blocks of the session. -/
structure Block (N : NameSig) (F : FunSig N) (Evt V : Type) : Type 1 where
  /-- The checks, all of which must hold. -/
  checks : List (Check N F V)
  /-- The event logged when the checks hold, with its arguments. -/
  event : Option (Evt × List (STm N F V))
  /-- The output when the checks hold. -/
  out : STm N F V
  /-- The output when a check fails. -/
  onFail : Option (STm N F V)

namespace Block

variable {Evt V : Type}

/-- The condition of a block: the conjunction of its closed checks. -/
def condTm (B : Block N F Evt V) : STm N F Empty :=
  STm.conj (B.checks.map Check.closeTm)

/-- A block reads no variable: neither its checks, nor its event arguments, nor its outputs. -/
def NoVar (B : Block N F Evt V) : Prop :=
  (∀ c ∈ B.checks, c.NoVar) ∧ (∀ e, B.event = some e → ∀ t ∈ e.2, t.noVar = true) ∧
    B.out.noVar = true ∧ ∀ t, B.onFail = some t → t.noVar = true

end Block

/-- A flow description over the action signature `A`: roles, the session index type of each
role, its number of blocks and its blocks in program order, the events, and the naming of the
blocks by the actions of `A`. Action `a` is the success action (`ok a = true`) or the failure
action of block `pos a` of role `role a`, and its instance `i` is the session `sess a i`. -/
structure FlowDesc (N : NameSig) (F : FunSig N) (A : ActSig) : Type 1 where
  /-- Roles. -/
  Role : Type
  /-- Session indices of a role. -/
  Sess : Role → Type
  /-- Number of blocks of a role. -/
  len : Role → ℕ
  /-- Events. -/
  Evt : Type
  /-- Block `b` of session `s` of role `r`; its variables are the inputs of the blocks before
  `b`. -/
  blk : (r : Role) → Sess r → (b : Fin (len r)) → Block N F Evt (Fin b.val)
  /-- The role of an action. -/
  role : A.Act → Role
  /-- The block of an action. -/
  pos : (a : A.Act) → Fin (len (role a))
  /-- Whether an action is the success action of its block. -/
  ok : A.Act → Bool
  /-- The session of an action instance. -/
  sess : (a : A.Act) → A.Ix a → Sess (role a)

namespace FlowDesc

variable {A : ActSig} (D : FlowDesc N F A)

/-- The block of the action instance `(a, i)`. -/
def blkAt (a : A.Act) (i : A.Ix a) : Block N F D.Evt (Fin (D.pos a).val) :=
  D.blk (D.role a) (D.sess a i) (D.pos a)

/-- The description reads no earlier input: every block reads no variable. -/
def SqOK : Prop := ∀ r s b, (D.blk r s b).NoVar

open Classical in
/-- **The protocol of a flow description.** A success action has the condition of its block and
its output; a failure action has the negated condition, written `if c then false else true`,
and the failure output. The instance `(a, i)` depends on `(b, j)` when `(b, j)` is the success
action of the block before that of `(a, i)` in the same session. -/
noncomputable def toSq : SqProto N F A where
  cond a i := bif D.ok a then (D.blkAt a i).condTm
    else .ite (D.blkAt a i).condTm (.bool false) (.bool true)
  out a i := bif D.ok a then (D.blkAt a i).out.close
    else ((D.blkAt a i).onFail.map STm.close).getD (.bool false)
  dep a i b j := decide ((D.pos b).val + 1 = (D.pos a).val) && D.ok b &&
    decide ((⟨D.role a, D.sess a i⟩ : (r : D.Role) × D.Sess r) = ⟨D.role b, D.sess b j⟩)

/-- **Adequacy of the condition.** On a description that reads no earlier input, the condition
of a success action holds exactly when every check of its block holds, whatever the values `ρ`
of the earlier inputs. -/
theorem toSq_cond_isTrue (hD : D.SqOK) (a : A.Act) (i : A.Ix a) (ha : D.ok a = true)
    (ν : NameVal N) (inp : SqMsg F) (ρ : Fin (D.pos a).val → SqMsg F) :
    ((D.toSq.cond a i).eval ν inp Empty.elim).isTrue =
      (D.blkAt a i).checks.all fun c => (c.tm.eval ν inp ρ).isTrue := by
  simp only [toSq, ha, Bool.cond_true, Block.condTm, STm.isTrue_eval_conj, List.all_map]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Function.comp_apply]
  exact forall₂_congr fun c hc => by
    rw [Check.isTrue_eval_closeTm ((hD _ _ _).1 c hc) ν inp ρ]

/-- The event that the instance `(a, i)` of `toSq` logs at the input `inp`: the event of its
block, with its arguments evaluated, when `a` is a success action whose condition holds. -/
noncomputable def evOf (ν : NameVal N) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    Option (D.Evt × List (SqMsg F)) :=
  if D.ok a = true ∧ ((D.toSq.cond a i).eval ν inp Empty.elim).isTrue = true then
    (D.blkAt a i).event.map fun e => (e.1, e.2.map fun t => t.close.eval ν inp Empty.elim)
  else none

/-- The event log of a history: the events of its executed entries, newest first. -/
noncomputable def evLog (ν : NameVal N) (h : SqHist F A) : List (D.Evt × List (SqMsg F)) :=
  h.filterMap fun y => if y.exec then D.evOf ν y.act y.ix y.inp else none

end FlowDesc

/-! ## Correspondences -/

/-- A correspondence over the events of `D`: every event `ea(ū)` is preceded by an event
`eb(v̄)` with `rel ū v̄`. -/
structure Corr {A : ActSig} (D : FlowDesc N F A) where
  /-- The event that is to be justified. -/
  ea : D.Evt
  /-- The event that justifies it. -/
  eb : D.Evt
  /-- The relation between their arguments. -/
  rel : List (SqMsg F) → List (SqMsg F) → Prop

namespace Corr

variable {A : ActSig} {D : FlowDesc N F A}

open Classical in
/-- **The local formula of a correspondence.** At the entry `x` with the history `pre` before
it: if `x` logs `ea(ū)`, some executed entry of `pre` logs `eb(v̄)` with `rel ū v̄`. -/
noncomputable def comp (φ : Corr D) (ν : NameVal N) (pre : SqHist F A)
    (x : Entry A (SqMsg F)) : Bool :=
  decide (∀ u, D.evOf ν x.act x.ix x.inp = some (φ.ea, u) →
    ∃ y ∈ pre, y.exec = true ∧ ∃ v, D.evOf ν y.act y.ix y.inp = some (φ.eb, v) ∧ φ.rel u v)

/-- **The formula reads the event log.** The local formula of a correspondence holds at `x` after
`pre` exactly when every event `ea(ū)` that `x` logs has an event `eb(v̄)` with `rel ū v̄` in the
event log of `pre`. -/
theorem comp_iff_log (φ : Corr D) (ν : NameVal N) (pre : SqHist F A)
    (x : Entry A (SqMsg F)) :
    φ.comp ν pre x = true ↔ ∀ u, D.evOf ν x.act x.ix x.inp = some (φ.ea, u) →
      ∃ v, (φ.eb, v) ∈ D.evLog ν pre ∧ φ.rel u v := by
  grind [comp, FlowDesc.evLog]

end Corr

end CatCrypt.Crypto.SquirrelLogic
