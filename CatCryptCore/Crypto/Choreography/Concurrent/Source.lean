/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ContainerChor

/-!
# Viaduct source language

The source language of Acay, Gancher, Recto and Myers, "Secure Synthesis of Distributed
Cryptographic Applications" (CSF 2024, §III–§V), parametric in the local computation
language and in the label type.

## Main definitions

* `LocalLang`: values, operators and a pure partial evaluation function.
* `Expr`, `Stmt`: expressions over variables and statements `let`, `input`, `output`,
  `declassify`, `endorse`, `if` with a continuation, and `skip`. Each binding carries the
  label of the bound variable. Variables bound inside a branch of `if` are local to it.
* `Event`, `eventContainer`: the events of a run (`input h`, `output h v`,
  `assign x ℓ v`, `stuck`) with dependent responses, as a container.
* `Stmt.denote`: the denotation of a statement as a free-monad event tree.
* `runHonestM`, `Stmt.runHonest`: the honest handler, which feeds each host's input queue,
  records outputs and answers `assign` with the computed value.
* `Stmt.eval`: a direct big-step evaluator.
* `Stmt.boundVars`, `Stmt.hosts`, `Stmt.wellScopedB`.

## Main results

* `Stmt.runHonest_eq_eval`: the honest handler run of the denotation equals the big-step
  evaluator.
* `Stmt.denote_declassify`, `Stmt.denote_endorse`: both denote a `let` of the variable.
* `Expr.eval_congr`, `Expr.evalList_congr`: evaluation depends only on the variables read.
* `Env.set_self`: rebinding a variable to its value leaves the environment unchanged.
* `Stmt.runHonest_letE_var_self`: rebinding a defined variable to itself does not change
  the honest run.
* `Stmt.wellScopedB_iff`: the Boolean scope check decides `Stmt.WellScoped`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Crypto.Choreography.ContainerChor

/-- A local computation language: values, operators, a pure partial evaluation function
and the reading of a value as a Boolean guard. -/
structure LocalLang where
  /-- Values. -/
  Val : Type
  /-- Operators. -/
  Op : Type
  /-- Evaluation of an operator on its arguments; `none` on failure. -/
  eval : Op → List Val → Option Val
  /-- The Boolean a value denotes as a guard; `none` if it is not a Boolean. -/
  toBool : Val → Option Bool

/-- Program variables. -/
abbrev Var := ℕ

/-- Expressions of the local language over program variables. -/
inductive Expr (LL : LocalLang) where
  | var (x : Var)
  | lit (v : LL.Val)
  | op (o : LL.Op) (args : List (Expr LL))

/-- Environments: partial maps from variables to values. -/
abbrev Env (LL : LocalLang) := Var → Option LL.Val

/-- The environment `ρ` with `x` bound to `v`. -/
def Env.set {LL : LocalLang} (ρ : Env LL) (x : Var) (v : LL.Val) : Env LL :=
  fun y => if y = x then some v else ρ y

mutual
/-- Evaluation of an expression in an environment. -/
def Expr.eval {LL : LocalLang} (ρ : Env LL) : Expr LL → Option LL.Val
  | .var x => ρ x
  | .lit v => some v
  | .op o args => (Expr.evalList ρ args).bind (LL.eval o)

/-- Evaluation of a list of expressions in an environment. -/
def Expr.evalList {LL : LocalLang} (ρ : Env LL) : List (Expr LL) → Option (List LL.Val)
  | [] => some []
  | e :: es => (Expr.eval ρ e).bind fun v => (Expr.evalList ρ es).map (v :: ·)
end

mutual
/-- The variables an expression reads. -/
def Expr.vars {LL : LocalLang} : Expr LL → List Var
  | .var x => [x]
  | .lit _ => []
  | .op _ args => Expr.varsList args

/-- The variables a list of expressions reads. -/
def Expr.varsList {LL : LocalLang} : List (Expr LL) → List Var
  | [] => []
  | e :: es => Expr.vars e ++ Expr.varsList es
end

mutual
/-- Evaluation of an expression depends only on the variables it reads. -/
theorem Expr.eval_congr {LL : LocalLang} {ρ₁ ρ₂ : Env LL} :
    (e : Expr LL) → (∀ y ∈ e.vars, ρ₁ y = ρ₂ y) → e.eval ρ₁ = e.eval ρ₂
  | .var x, h => by simpa [Expr.eval, Expr.vars] using h x (by simp [Expr.vars])
  | .lit _, _ => by simp [Expr.eval]
  | .op _ args, h => by
    simp only [Expr.eval]
    rw [Expr.evalList_congr args (by simpa [Expr.vars] using h)]

/-- Evaluation of a list of expressions depends only on the variables it reads. -/
theorem Expr.evalList_congr {LL : LocalLang} {ρ₁ ρ₂ : Env LL} :
    (es : List (Expr LL)) → (∀ y ∈ Expr.varsList es, ρ₁ y = ρ₂ y) →
      Expr.evalList ρ₁ es = Expr.evalList ρ₂ es
  | [], _ => by simp [Expr.evalList]
  | e :: es, h => by
    simp only [Expr.evalList]
    rw [Expr.eval_congr e (fun y hy => h y (by simp [Expr.varsList, hy])),
      Expr.evalList_congr es (fun y hy => h y (by simp [Expr.varsList, hy]))]
end

/-- Rebinding a variable to the value it already has leaves the environment unchanged. -/
theorem Env.set_self {LL : LocalLang} {ρ : Env LL} {x : Var} {v : LL.Val}
    (h : ρ x = some v) : Env.set ρ x v = ρ := by
  funext y; unfold Env.set; split <;> simp_all

/-- Statements of the source language over hosts `H` and labels `L`. -/
inductive Stmt (LL : LocalLang) (H L : Type) where
  /-- The empty statement. -/
  | skip
  /-- `let x : l := e; s`. -/
  | letE (x : Var) (l : L) (e : Expr LL) (s : Stmt LL H L)
  /-- `let x : l := input from h; s`. -/
  | input (x : Var) (l : L) (h : H) (s : Stmt LL H L)
  /-- `output e to h; s`. -/
  | output (e : Expr LL) (h : H) (s : Stmt LL H L)
  /-- `let x : l := declassify y; s`. -/
  | declassify (x : Var) (l : L) (y : Var) (s : Stmt LL H L)
  /-- `let x : l := endorse y; s`. -/
  | endorse (x : Var) (l : L) (y : Var) (s : Stmt LL H L)
  /-- `if x then s₁ else s₂; s`; variables bound in the branches are local to them. -/
  | ite (x : Var) (s₁ s₂ s : Stmt LL H L)

/-! ### Events and the denotation -/

/-- Events of a run. -/
inductive Event (LL : LocalLang) (H L : Type) where
  /-- Host `h` supplies an input. -/
  | input (h : H)
  /-- Host `h` receives the output `v`. -/
  | output (h : H) (v : LL.Val)
  /-- Variable `x` of label `l` is bound to the computed value `v`. -/
  | assign (x : Var) (l : L) (v : LL.Val)
  /-- Evaluation failed. -/
  | stuck

/-- The response type of an event. -/
def Event.Resp {LL : LocalLang} {H L : Type} : Event LL H L → Type
  | .input _ => LL.Val
  | .output _ _ => Unit
  | .assign _ _ _ => LL.Val
  | .stuck => Empty

/-- The container of events with their dependent responses. -/
def eventContainer (LL : LocalLang) (H L : Type) : Container where
  Shape := Event LL H L
  Pos := Event.Resp

/-- Event trees of the source language. -/
abbrev EvTree (LL : LocalLang) (H L : Type) (α : Type) : Type :=
  (eventContainer LL H L).FreeM α

variable {LL : LocalLang} {H L : Type}

/-- The stuck event tree. -/
def stuckM {α : Type} : EvTree LL H L α :=
  .op Event.stuck (fun e => Empty.elim e)

/-- Bind variable `x` of label `l` to the value `ov` through an `assign` event and continue
with `k` on the response; stuck when `ov` is `none`. -/
def assignThen (x : Var) (l : L) (ov : Option LL.Val) (k : LL.Val → EvTree LL H L Unit) :
    EvTree LL H L Unit :=
  match ov with
  | none => stuckM
  | some v => .op (Event.assign x l v) k

/-- The denotation of a statement in an environment as an event tree. -/
def Stmt.denote : Stmt LL H L → Env LL → EvTree LL H L Unit
  | .skip, _ => .ret ()
  | .letE x l e s, ρ => assignThen x l (e.eval ρ) (fun v => s.denote (Env.set ρ x v))
  | .input x l h s, ρ =>
      .op (Event.input h) (fun v =>
        .op (Event.assign x l v) (fun v' => s.denote (Env.set ρ x v')))
  | .output e h s, ρ =>
      match e.eval ρ with
      | none => stuckM
      | some v => .op (Event.output h v) (fun _ => s.denote ρ)
  | .declassify x l y s, ρ => assignThen x l (ρ y) (fun v => s.denote (Env.set ρ x v))
  | .endorse x l y s, ρ => assignThen x l (ρ y) (fun v => s.denote (Env.set ρ x v))
  | .ite x s₁ s₂ s, ρ =>
      match (ρ x).bind LL.toBool with
      | none => stuckM
      | some b => (if b then s₁.denote ρ else s₂.denote ρ).bind (fun _ => s.denote ρ)

/-- Declassification denotes the identity on values: it binds `x` as `let x := y` does. -/
theorem Stmt.denote_declassify (x : Var) (l : L) (y : Var) (s : Stmt LL H L) (ρ : Env LL) :
    (Stmt.declassify x l y s).denote ρ = (Stmt.letE x l (.var y) s).denote ρ := by
  simp only [Stmt.denote, Expr.eval]

/-- Endorsement denotes the identity on values: it binds `x` as `let x := y` does. -/
theorem Stmt.denote_endorse (x : Var) (l : L) (y : Var) (s : Stmt LL H L) (ρ : Env LL) :
    (Stmt.endorse x l y s).denote ρ = (Stmt.letE x l (.var y) s).denote ρ := by
  simp only [Stmt.denote, Expr.eval]

/-! ### The honest handler -/

/-- The state of an honest run: each host's queue of pending inputs and the outputs so far,
in order. -/
abbrev HState (LL : LocalLang) (H : Type) : Type :=
  (H → List LL.Val) × List (H × LL.Val)

/-- Take the next input of host `h`; `none` if its queue is empty. -/
def HState.pop [DecidableEq H] (σ : HState LL H) (h : H) : Option (LL.Val × HState LL H) :=
  match σ.1 h with
  | [] => none
  | v :: vs => some (v, (Function.update σ.1 h vs, σ.2))

/-- Record the output `v` to host `h`. -/
def HState.emit (σ : HState LL H) (h : H) (v : LL.Val) : HState LL H :=
  (σ.1, σ.2 ++ [(h, v)])

/-- The honest handler of event trees: inputs come from the hosts' queues, outputs are
recorded, `assign` is answered with the computed value, and `stuck` fails. -/
def runHonestM [DecidableEq H] {α : Type} :
    EvTree LL H L α → HState LL H → Option (α × HState LL H)
  | .ret a, σ => some (a, σ)
  | .op (Event.input h) k, σ => (σ.pop h).bind fun p => runHonestM (k p.1) p.2
  | .op (Event.output h v) k, σ => runHonestM (k ()) (σ.emit h v)
  | .op (Event.assign _ _ v) k, σ => runHonestM (k v) σ
  | .op Event.stuck _, _ => none

/-- The honest run of a `bind` of event trees runs the first tree and then the continuation from
the resulting state. -/
theorem runHonestM_bind [DecidableEq H] {α β : Type} (m : EvTree LL H L α)
    (f : α → EvTree LL H L β) (σ : HState LL H) :
    runHonestM (m.bind f) σ = (runHonestM m σ).bind fun p => runHonestM (f p.1) p.2 := by
  induction m generalizing σ with
  | ret a => rfl
  | op s k ih =>
    cases s with
    | input h =>
      simp only [Container.FreeM.bind, runHonestM, Option.bind_assoc]
      congr 1; funext p; exact ih p.1 p.2
    | output h v => exact ih () _
    | assign x l v => exact ih v σ
    | stuck => rfl

/-- The honest run of a statement: the final state, or `none` on failure. -/
def Stmt.runHonest [DecidableEq H] (s : Stmt LL H L) (ρ : Env LL) (σ : HState LL H) :
    Option (HState LL H) :=
  (runHonestM (s.denote ρ) σ).map Prod.snd

section Unfold

variable [DecidableEq H]

/-- The honest run of `skip` returns the state unchanged. -/
theorem Stmt.runHonest_skip (ρ : Env LL) (σ : HState LL H) :
    (Stmt.skip : Stmt LL H L).runHonest ρ σ = some σ := by
  simp [Stmt.runHonest, Stmt.denote, runHonestM]

/-- The honest run of a `let` evaluates the expression and continues with the variable bound to
its value. -/
theorem Stmt.runHonest_letE (x : Var) (l : L) (e : Expr LL) (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) :
    (Stmt.letE x l e s).runHonest ρ σ =
      (e.eval ρ).bind fun v => s.runHonest (Env.set ρ x v) σ := by
  unfold Stmt.runHonest
  cases h : e.eval ρ <;> simp [Stmt.denote, assignThen, runHonestM, stuckM, h]

/-- The honest run of an input takes the next value from the queue of the host and continues with
the variable bound to it. -/
theorem Stmt.runHonest_input (x : Var) (l : L) (h : H) (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) :
    (Stmt.input x l h s).runHonest ρ σ =
      (σ.pop h).bind fun p => s.runHonest (Env.set ρ x p.1) p.2 := by
  simp [Stmt.runHonest, Stmt.denote, runHonestM, Option.map_bind]

/-- The honest run of an output evaluates the expression, records the value at the host and
continues. -/
theorem Stmt.runHonest_output (e : Expr LL) (h : H) (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) :
    (Stmt.output e h s).runHonest ρ σ =
      (e.eval ρ).bind fun v => s.runHonest ρ (σ.emit h v) := by
  unfold Stmt.runHonest
  cases hv : e.eval ρ <;> simp [Stmt.denote, runHonestM, stuckM, hv]

/-- The honest run of a declassification binds the value of the source variable and continues. -/
theorem Stmt.runHonest_declassify (x : Var) (l : L) (y : Var) (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) :
    (Stmt.declassify x l y s).runHonest ρ σ =
      (ρ y).bind fun v => s.runHonest (Env.set ρ x v) σ := by
  unfold Stmt.runHonest
  cases hv : ρ y <;> simp [Stmt.denote, assignThen, runHonestM, stuckM, hv]

/-- The honest run of an endorsement binds the value of the source variable and continues. -/
theorem Stmt.runHonest_endorse (x : Var) (l : L) (y : Var) (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) :
    (Stmt.endorse x l y s).runHonest ρ σ =
      (ρ y).bind fun v => s.runHonest (Env.set ρ x v) σ := by
  unfold Stmt.runHonest
  cases hv : ρ y <;> simp [Stmt.denote, assignThen, runHonestM, stuckM, hv]

/-- The honest run of a conditional runs the branch selected by the Boolean value of the guard
and then the continuation. -/
theorem Stmt.runHonest_ite (x : Var) (s₁ s₂ s : Stmt LL H L) (ρ : Env LL) (σ : HState LL H) :
    (Stmt.ite x s₁ s₂ s).runHonest ρ σ =
      ((ρ x).bind LL.toBool).bind fun b =>
        (if b then s₁.runHonest ρ σ else s₂.runHonest ρ σ).bind fun σ' => s.runHonest ρ σ' := by
  unfold Stmt.runHonest
  cases hb : (ρ x).bind LL.toBool with
  | none => simp [Stmt.denote, hb, runHonestM, stuckM]
  | some b =>
    cases b <;> simp [Stmt.denote, hb, runHonestM_bind, Option.map_bind, Option.bind_map]

/-- Rebinding a defined variable to itself does not change the honest run. -/
theorem Stmt.runHonest_letE_var_self (x : Var) (l : L) (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) (hx : ρ x ≠ none) :
    (Stmt.letE x l (.var x) s).runHonest ρ σ = s.runHonest ρ σ := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
  rw [Stmt.runHonest_letE]
  simp [Expr.eval, hv, Env.set_self hv]

end Unfold

/-! ### Big-step evaluation -/

/-- Direct big-step evaluation of a statement: the final state, or `none` on failure. -/
def Stmt.eval [DecidableEq H] : Stmt LL H L → Env LL → HState LL H → Option (HState LL H)
  | .skip, _, σ => some σ
  | .letE x _ e s, ρ, σ => (e.eval ρ).bind fun v => s.eval (Env.set ρ x v) σ
  | .input x _ h s, ρ, σ => (σ.pop h).bind fun p => s.eval (Env.set ρ x p.1) p.2
  | .output e h s, ρ, σ => (e.eval ρ).bind fun v => s.eval ρ (σ.emit h v)
  | .declassify x _ y s, ρ, σ => (ρ y).bind fun v => s.eval (Env.set ρ x v) σ
  | .endorse x _ y s, ρ, σ => (ρ y).bind fun v => s.eval (Env.set ρ x v) σ
  | .ite x s₁ s₂ s, ρ, σ =>
      ((ρ x).bind LL.toBool).bind fun b =>
        (if b then s₁.eval ρ σ else s₂.eval ρ σ).bind fun σ' => s.eval ρ σ'

/-- The honest handler run of the denotation agrees with big-step evaluation. -/
theorem Stmt.runHonest_eq_eval [DecidableEq H] (s : Stmt LL H L) (ρ : Env LL)
    (σ : HState LL H) : s.runHonest ρ σ = s.eval ρ σ := by
  induction s generalizing ρ σ with
  | skip => simp [Stmt.runHonest_skip, Stmt.eval]
  | letE x l e s ih => simp [Stmt.runHonest_letE, Stmt.eval, ih]
  | input x l h s ih => simp [Stmt.runHonest_input, Stmt.eval, ih]
  | output e h s ih => simp [Stmt.runHonest_output, Stmt.eval, ih]
  | declassify x l y s ih => simp [Stmt.runHonest_declassify, Stmt.eval, ih]
  | endorse x l y s ih => simp [Stmt.runHonest_endorse, Stmt.eval, ih]
  | ite x s₁ s₂ s ih₁ ih₂ ih => simp [Stmt.runHonest_ite, Stmt.eval, ih₁, ih₂, ih]

/-- The outputs of a closed program under the honest handler, on the hosts' input
queues `inputs`. -/
def Stmt.run [DecidableEq H] (s : Stmt LL H L) (inputs : H → List LL.Val) :
    Option (List (H × LL.Val)) :=
  (s.eval (fun _ => none) (inputs, [])).map Prod.snd

/-! ### Syntactic helpers -/

/-- The variables a statement binds, including those bound inside branches. -/
def Stmt.boundVars : Stmt LL H L → List Var
  | .skip => []
  | .letE x _ _ s => x :: s.boundVars
  | .input x _ _ s => x :: s.boundVars
  | .output _ _ s => s.boundVars
  | .declassify x _ _ s => x :: s.boundVars
  | .endorse x _ _ s => x :: s.boundVars
  | .ite _ s₁ s₂ s => s₁.boundVars ++ s₂.boundVars ++ s.boundVars

/-- The hosts a statement names in `input` and `output`. -/
def Stmt.hosts : Stmt LL H L → List H
  | .skip => []
  | .letE _ _ _ s => s.hosts
  | .input _ _ h s => h :: s.hosts
  | .output _ h s => h :: s.hosts
  | .declassify _ _ _ s => s.hosts
  | .endorse _ _ _ s => s.hosts
  | .ite _ s₁ s₂ s => s₁.hosts ++ s₂.hosts ++ s.hosts

/-- Well-scopedness: every variable read is bound in the context `Γ` or earlier in the
statement; variables bound in a branch are not in scope after it. -/
inductive Stmt.WellScoped : List Var → Stmt LL H L → Prop
  | skip (Γ : List Var) : Stmt.WellScoped Γ .skip
  | letE (Γ : List Var) (x : Var) (l : L) (e : Expr LL) (s : Stmt LL H L) :
      (∀ y ∈ e.vars, y ∈ Γ) → Stmt.WellScoped (x :: Γ) s →
      Stmt.WellScoped Γ (.letE x l e s)
  | input (Γ : List Var) (x : Var) (l : L) (h : H) (s : Stmt LL H L) :
      Stmt.WellScoped (x :: Γ) s → Stmt.WellScoped Γ (.input x l h s)
  | output (Γ : List Var) (e : Expr LL) (h : H) (s : Stmt LL H L) :
      (∀ y ∈ e.vars, y ∈ Γ) → Stmt.WellScoped Γ s → Stmt.WellScoped Γ (.output e h s)
  | declassify (Γ : List Var) (x : Var) (l : L) (y : Var) (s : Stmt LL H L) :
      y ∈ Γ → Stmt.WellScoped (x :: Γ) s → Stmt.WellScoped Γ (.declassify x l y s)
  | endorse (Γ : List Var) (x : Var) (l : L) (y : Var) (s : Stmt LL H L) :
      y ∈ Γ → Stmt.WellScoped (x :: Γ) s → Stmt.WellScoped Γ (.endorse x l y s)
  | ite (Γ : List Var) (x : Var) (s₁ s₂ s : Stmt LL H L) :
      x ∈ Γ → Stmt.WellScoped Γ s₁ → Stmt.WellScoped Γ s₂ → Stmt.WellScoped Γ s →
      Stmt.WellScoped Γ (.ite x s₁ s₂ s)

/-- Decision procedure for `Stmt.WellScoped`. -/
def Stmt.wellScopedB (Γ : List Var) : Stmt LL H L → Bool
  | .skip => true
  | .letE x _ e s => e.vars.all (· ∈ Γ) && s.wellScopedB (x :: Γ)
  | .input x _ _ s => s.wellScopedB (x :: Γ)
  | .output e _ s => e.vars.all (· ∈ Γ) && s.wellScopedB Γ
  | .declassify x _ y s => decide (y ∈ Γ) && s.wellScopedB (x :: Γ)
  | .endorse x _ y s => decide (y ∈ Γ) && s.wellScopedB (x :: Γ)
  | .ite x s₁ s₂ s =>
      decide (x ∈ Γ) && s₁.wellScopedB Γ && s₂.wellScopedB Γ && s.wellScopedB Γ

/-- The Boolean check `wellScopedB` decides `WellScoped`. -/
theorem Stmt.wellScopedB_iff (Γ : List Var) (s : Stmt LL H L) :
    s.wellScopedB Γ = true ↔ Stmt.WellScoped Γ s := by
  induction s generalizing Γ with
  | skip => exact ⟨fun _ => .skip Γ, fun _ => rfl⟩
  | letE x l e s ih =>
    simp only [Stmt.wellScopedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨h₁, h₂⟩ => .letE _ _ _ _ _ h₁ h₂, fun h => by cases h; constructor <;> assumption⟩
  | input x l h s ih =>
    simp only [Stmt.wellScopedB, ih]
    exact ⟨fun h₁ => .input _ _ _ _ _ h₁, fun h => by cases h; assumption⟩
  | output e h s ih =>
    simp only [Stmt.wellScopedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨h₁, h₂⟩ => .output _ _ _ _ h₁ h₂, fun h => by cases h; constructor <;> assumption⟩
  | declassify x l y s ih =>
    simp only [Stmt.wellScopedB, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨h₁, h₂⟩ => .declassify _ _ _ _ _ h₁ h₂,
      fun h => by cases h; constructor <;> assumption⟩
  | endorse x l y s ih =>
    simp only [Stmt.wellScopedB, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨h₁, h₂⟩ => .endorse _ _ _ _ _ h₁ h₂,
      fun h => by cases h; constructor <;> assumption⟩
  | ite x s₁ s₂ s ih₁ ih₂ ih =>
    simp only [Stmt.wellScopedB, Bool.and_eq_true, decide_eq_true_eq, ih₁, ih₂, ih]
    exact ⟨fun ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ => .ite _ _ _ _ _ h₀ h₁ h₂ h₃,
      fun h => by cases h; exact ⟨⟨⟨by assumption, by assumption⟩, by assumption⟩, by assumption⟩⟩

/-! ### Example: two-party comparison -/

/-- Operators of the toy local language. -/
inductive ToyOp where
  | lt

/-- A toy local language on `ℕ`: `lt` returns `1` or `0`, and a guard is true when nonzero. -/
def toyLang : LocalLang where
  Val := ℕ
  Op := ToyOp
  eval
    | .lt, [a, b] => some (if a < b then 1 else 0)
    | .lt, _ => none
  toBool n := some (n != 0)

/-- Two hosts. -/
inductive ToyHost where
  | alice
  | bob
  deriving DecidableEq

/-- Labels of the example: owned by one host, by both, or public. -/
inductive ToyLabel where
  | alice
  | bob
  | both
  | pub

/-- Alice and Bob input `a` and `b`; `c := a < b` is computed under both labels,
declassified to `d`, and output to both hosts. -/
def compareProg : Stmt toyLang ToyHost ToyLabel :=
  .input 0 .alice .alice <|
  .input 1 .bob .bob <|
  .letE 2 .both (.op ToyOp.lt [.var 0, .var 1]) <|
  .declassify 3 .pub 2 <|
  .output (.var 3) .alice <|
  .output (.var 3) .bob .skip

/-- The comparison program is well scoped. -/
theorem compareProg_wellScoped : compareProg.wellScopedB [] = true := by decide

end CatCrypt.SecureSynthesis
