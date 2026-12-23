/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.History
public import CatCryptCore.Squirrel.State.Syntax
public import CatCryptCore.Crypto.UCTransparent

/-!
# Events, histories and the step function of a protocol with cells

The data of a run of a Squirrel protocol that do not depend on the system it denotes: events,
outputs and bounds, the macros `exec` and `frame` of a history, and, for a protocol with cells,
the enabledness of an action instance, the values of its condition, output and cells at a store,
the updated store and the step function `stepKS` at a valuation of the names.

## Main results

* `Ev`, `SqEv`, `SqOut`, `SqBound` — events (an action instance and an input), outputs (the
  value of `exec` and the output message) and bounds (a value for every environment).
* `Entry.key`, `histExec`, `frameOf` — the action instance of an entry, and the `exec` and
  `frame` macros of a history.
* `SqStore`, `SqStateS` — stores of the cells (`none`: the initial value) and the states of the
  system of a protocol with cells.
* `SqProtoS.Enabled`, `SqProtoS.condVal`, `SqProtoS.outVal`, `SqProtoS.cellVal`,
  `SqProtoS.updStore` — enabledness, the values of a condition, an output and a cell in a
  store, and the store after the updates of an action instance.
* `SqProtoS.stepKS` — one activation at a valuation of the names.
* `SqProtoS.storeOf`, `SqProtoS.stepKS_storeOf` — the store as a function of the valuation and
  the history, kept by every step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- An event: an action instance and the input message of the attacker. -/
structure Ev (A : ActSig) (M : Type) where
  /-- The action. -/
  act : A.Act
  /-- Its index. -/
  ix : A.Ix act
  /-- The input. -/
  inp : M

variable {N : NameSig} {F : FunSig N} {A : ActSig} {M : Type}

/-- The action instance of an entry. -/
def Entry.key (x : Entry A M) : (a : A.Act) × A.Ix a := ⟨x.act, x.ix⟩

/-- The value of the `exec` macro after a history: `true` initially, then that of the newest
entry. -/
def histExec : Hist A M → Bool
  | [] => true
  | x :: _ => x.exec

/-- Unfolding lemma of `histExec` at a nonempty history. -/
@[simp] theorem histExec_cons (x : Entry A M) (h : Hist A M) : histExec (x :: h) = x.exec := rfl

/-- Events of the protocols over `F` and `A`. -/
abbrev SqEv (F : FunSig N) (A : ActSig) := Ev A (SqMsg F)

/-- Outputs of the protocols over `F`: the value of `exec` and the output message. -/
abbrev SqOut (F : FunSig N) := Bool × SqMsg F

/-- Bounds: a value for every environment of the protocols over `F` and `A`. -/
abbrev SqBound (F : FunSig N) (A : ActSig) :=
  (ζ : Type) → Env (Strat ζ (SqEv F A) (SqOut F)) ζ → ℝ≥0∞

/-- The observer's frame of a history: for each entry, newest first, the pair of its `exec`
value and its output, as in Squirrel's `frame` macro. -/
def frameOf : SqHist F A → SqMsg F
  | [] => .empty
  | x :: h => .pair (.bool x.exec) (.pair x.out (frameOf h))

/-! ## Protocols with cells -/

variable {C : CellSig}

/-- Stores of the cells of `C`: an assigned value, or `none` for the initial value. -/
abbrev SqStore (F : FunSig N) (C : CellSig) := CRef C → Option (SqMsg F)

/-- States of the system of a protocol with cells: the valuation of the names once drawn, the
history and the store. -/
abbrev SqStateS (F : FunSig N) (A : ActSig) (C : CellSig) :=
  Option (NameVal N) × (SqHist F A × SqStore F C)

namespace SqProtoS

/-- The action instance `(a, i)` is enabled after the history `h`: it has not been executed,
and every instance it depends on has. -/
def Enabled (P : SqProtoS N F A C) {M : Type} (h : Hist A M) (a : A.Act) (i : A.Ix a) : Prop :=
  (⟨a, i⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key ∧
    ∀ b j, P.dep a i b j = true → (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key

/-- The value of the cell `r` in the store `w` at the valuation `ν`: the assigned value, or the
initial term at `ν`. -/
noncomputable def cellVal (P : SqProtoS N F A C) (ν : NameVal N) (w : SqStore F C)
    (r : CRef C) : SqMsg F :=
  (w r).getD ((P.init r).eval ν .empty Empty.elim)

/-- The truth value of the condition of `(a, i)` at the valuation `ν`, the store `w` and the
input `inp`. -/
noncomputable def condVal (P : SqProtoS N F A C) (ν : NameVal N) (w : SqStore F C)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) : Bool :=
  ((P.cond a i).eval ν inp (P.cellVal ν w)).isTrue

/-- The value of the output of `(a, i)` at the valuation `ν`, the store `w` and the input
`inp`. -/
noncomputable def outVal (P : SqProtoS N F A C) (ν : NameVal N) (w : SqStore F C)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) : SqMsg F :=
  (P.out a i).eval ν inp (P.cellVal ν w)

/-- The store after the updates of `(a, i)`: every assigned cell takes the value of its update
term at the store `w` before the action, the other cells keep their value. -/
noncomputable def updStore (P : SqProtoS N F A C) (ν : NameVal N) (w : SqStore F C)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) : SqStore F C := fun r =>
  match P.upd a i r with
  | some t => some (t.eval ν inp (P.cellVal ν w))
  | none => w r

open Classical in
/-- One activation at the valuation `ν`: an enabled event appends its entry, whose `exec` value
is the conjunction of the previous one with the condition, outputs that value with the output,
or the empty message when `exec` is false, and, when `exec` is true, performs the updates; an
event that is not enabled leaves the state and outputs `(false, empty)`. -/
noncomputable def stepKS (P : SqProtoS N F A C) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) : (SqHist F A × SqStore F C) × SqOut F :=
  if P.Enabled t.1 e.act e.ix then
    ((⟨e.act, e.ix, e.inp, histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp,
        if histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp then P.outVal ν t.2 e.act e.ix e.inp
        else .empty⟩ :: t.1,
      if histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp then
        P.updStore ν t.2 e.act e.ix e.inp else t.2),
      (histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp,
        if histExec t.1 && P.condVal ν t.2 e.act e.ix e.inp then P.outVal ν t.2 e.act e.ix e.inp
        else .empty))
  else (t, (false, .empty))

/-! ## The store as a function of the history -/

/-- The store after a history, the newest entry first, at the valuation `ν`: an entry whose
`exec` value is true performs the updates of its instance. -/
noncomputable def storeOf (P : SqProtoS N F A C) (ν : NameVal N) : SqHist F A → SqStore F C
  | [] => fun _ => none
  | x :: h => if x.exec then P.updStore ν (P.storeOf ν h) x.act x.ix x.inp else P.storeOf ν h

/-- A step from a history with its store reaches a history with its store. -/
theorem stepKS_storeOf (P : SqProtoS N F A C) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) :
    (P.stepKS ν (h, P.storeOf ν h) e).1.2 = P.storeOf ν (P.stepKS ν (h, P.storeOf ν h) e).1.1 := by
  unfold stepKS
  split_ifs <;> simp_all [storeOf]

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic
