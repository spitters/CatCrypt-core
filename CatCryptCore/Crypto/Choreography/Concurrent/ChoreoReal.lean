/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoIdealSync
public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoConc

/-!
# The real semantics of a Viaduct choreography

The real stepping rules of Acay, Gancher, Recto and Myers (CSF 2024, appendix figure "Real
stepping rules") with their concurrent lifting (rules S-Sequential, S-Delay and S-If-Delay), on
the ideal statements `IStmt` of `ChoreoIdeal`: one syntax with substitution semantics, two step
relations. The corruption of the paper (figure "Modeling malicious corruption") is the
parameter `mal`, as in the ideal semantics: a statement of a malicious party steps internally
and computes the unit value `u`.

* A communication steps in one step, with the sender as actor, and substitutes the value into
  the continuation. From a malicious sender to a receiver that is not malicious it is the
  reception of the receiver, which takes the first value of its queue of adversarial values.
* A conditional steps at its decider to a block `blk b s`, the selections reaching every other
  party of the branches at once.
* A declassification and an endorsement step internally and bind the value they relabel.
* Inputs and outputs of hosts step as in the ideal semantics.

The outputs are those of the concurrent choreography `choreoConcSys` (`ConcOut`): a message of
a communication or a selection read on its channel (`readOK`), its reception at a corrupt party
(`recvObs`), the input of a corrupt host, the leak of a declassification (`relabelLeak`) and the
outputs to hosts. The statements carry no labels; the label of a message of a communication is
that of its variable (`lab`), the label of a selection that of the conditionals of its decider
(`sl`).

The erasure `tr` maps a residual of the concurrent choreography with the environment of each
party to an ideal statement: each expression is closed under the environment of its party, a
message in flight is substituted into its continuation, and a block becomes its branch and its
continuation, the continuation under the saved environments. A substitution of `tr` is again
`tr` (`tr_subst`) when every party that reads the variable holds the substituted value
(`ReadsAs`).

## Main definitions

* `rval`, `commObs`, `selObs`: the values and the observations of the real steps.
* `IStmt.rstepWith cc r`: one real step of the party `r`, concurrent (`cc = true`) or
  sequential.
* `IConf.rstepWith`, `realEvStep`, `choreoRealSysOf`, `choreoRealSysWith`, `choreoRealSys`: real
  steps of configurations and the real choreography as a transparent transition system.
* `Expr.substEnv`, `eraseAll`, `tr`, `trC`, `EnvLE`, `ReadsAs`, `ReadsAsC`: the erasure of
  residuals and its conditions.

## Main results

* `IStmt.rstepWith_subst`: a real step commutes with the substitution of a value.
* `IStmt.rcstep_diamond`: real concurrent steps of distinct parties commute.
* `Expr.eval_substEnv`: an expression closed under an environment evaluates as in it.
* `tr_subst`, `trC_subst`: substitution into an erasure.
* `tr_ofC`: the erasure of a residual that has not started.
* `tr_sent`, `tr_deliverTo`, `tr_blk_enter`: the receptions of a message and of a selection
  and the deliveries of the concurrent choreography leave the erasure unchanged.
* `rstep_tr_letAt`, `rstep_tr_comm`, `rstep_tr_input`, `rstep_tr_output`, `rstep_tr_relabel`,
  `rstep_tr_ite`: at the head statement, a step of an honest party of the concurrent
  choreography is a real step of the erasure; a send and a decision add the observations of
  their messages.

## Target

The simulator `asyncSim` and `conc_realizes_real : Realizes (choreoConcSys PL A s ρ)
((asyncSim …).withSub (choreoRealSys PL A u s ρ)) 0` (Lemma "async-to-original" of the paper,
§VII): the simulator forwards each step of the concurrent choreography that is a real step,
takes an internal step on the reception of a message or a selection and on a delivery, and
outputs the corresponding observation. The simulator steps its copy on every input, so it reads
the honest inputs; the opaque variant is `asyncSimP`
(`SecureSynthesis/ChoreoRealOpaque.lean`), with the core statement
`conc_realizesSim_realP` (`SecureSynthesis/CoreSimulator.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type}

/-! ### Closed evaluation -/

mutual
/-- An expression that evaluates in the empty environment reads no variable. -/
theorem Expr.vars_nil_of_eval : (e : Expr LL) → ∀ {v : LL.Val},
    e.eval (fun _ => none) = some v → e.vars = []
  | .var _, _, h => by simp [Expr.eval] at h
  | .lit _, _, _ => by simp [Expr.vars]
  | .op _ args, _, h => by
    simp only [Expr.eval, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, -⟩ := h
    simpa [Expr.vars] using Expr.varsList_nil_of_evalList args hvs

/-- Expressions that evaluate in the empty environment read no variable. -/
theorem Expr.varsList_nil_of_evalList : (es : List (Expr LL)) → ∀ {vs : List LL.Val},
    Expr.evalList (fun _ => none) es = some vs → Expr.varsList es = []
  | [], _, _ => by simp [Expr.varsList]
  | e :: es, _, h => by
    simp only [Expr.evalList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, vs', hvs', -⟩ := h
    simp [Expr.varsList, Expr.vars_nil_of_eval e hv, Expr.varsList_nil_of_evalList es hvs']
end

/-! ### Real steps -/

section Step

variable (mal : Party H K → Bool) (u : LL.Val) (w : PartyCorruption H K) (corrupt : H → Bool)
  (pc : Party H K → Bool) (lab : Var → Label H) (sl : Party H K → Label H)

/-- The value of the expression `e` at the party `p` in a real step: as in the ideal semantics
at a malicious party (`valAt`), otherwise the value of `e` in the empty environment, none until
`e` is closed or when its evaluation fails. -/
def rval (p : Party H K) (e : Expr LL) : Option LL.Val :=
  if mal p then valAt mal u p e else e.eval fun _ => none

/-- The observations of the message `m` on the channel `(s, r)`: its read, when the adversary
may read it, and its reception at `r`, when `r` is corrupt. -/
def commObs (s r : Party H K) (m : CMsg LL H) : List (ConcOut LL H K C) :=
  (if readOK w pc s r m.1 then [.read s r m] else []) ++ recvObs pc s r m

/-- The observations of the selection of the branch `b` by `p`, of label `l`, at the targets
`ts`. -/
def selObs (p : Party H K) (l : Label H) (b : Bool) (ts : List (Party H K)) :
    List (ConcOut LL H K C) :=
  ts.flatMap fun t => commObs w pc p t (l, .inr b)

/-- The result of a real step of one party: the new statement, the party's input queue and
queue of adversarial values, and the outputs. -/
abbrev RlRes (LL : LocalLang) (H K C : Type) : Type :=
  IStmt LL H K × List LL.Val × List LL.Val × List (ConcOut LL H K C)

/-- A real step under a statement: concurrent stepping only (rule S-Delay). -/
def rdelay (cc : Bool) (f : IStmt LL H K → IStmt LL H K) (o : Option (RlRes LL H K C)) :
    Option (RlRes LL H K C) :=
  if cc then o.map fun y => (f y.1, y.2) else none

variable [DecidableEq H] [DecidableEq K]

/-- One real step of the party `r` from the statement, `r` holding the input queue `iq` and the
queue of adversarial values `aq`. Concurrent stepping (`cc = true`) passes over the statements
that do not name `r` (rules S-Delay and S-If-Delay); sequential stepping steps the head
statement only. -/
def IStmt.rstepWith (cc : Bool) (r : Party H K) (iq aq : List LL.Val) :
    IStmt LL H K → Option (RlRes LL H K C)
  | .skip => none
  | .letAt p x e s =>
      if r = p then (rval mal u p e).map fun v => (s.subst x v, iq, aq, [])
      else rdelay cc (.letAt p x e) (IStmt.rstepWith cc r iq aq s)
  | .comm p q x e s =>
      if r = commActor mal p q then
        if mal p && !mal q then
          match aq with
          | [] => none
          | v :: vs => some (s.subst x v, iq, vs, [])
        else (rval mal u p e).map fun v =>
          (s.subst x v, iq, aq, if mal p then [] else commObs w pc p q (lab x, .inl v))
      else if r = p ∨ r = q then none
      else rdelay cc (.comm p q x e) (IStmt.rstepWith cc r iq aq s)
  | .input h x s =>
      if r = .host h then
        if mal r then some (s.subst x u, iq, aq, [])
        else match iq with
          | [] => none
          | v :: vs => some (s.subst x v, vs, aq, if corrupt h then [.input h v] else [])
      else rdelay cc (.input h x) (IStmt.rstepWith cc r iq aq s)
  | .output h e s =>
      if r = .host h then
        (rval mal u r e).map fun v =>
          (s, iq, aq, if mal r then [] else [.c (choreoOutOf corrupt h v)])
      else rdelay cc (.output h e) (IStmt.rstepWith cc r iq aq s)
  | .relabel p x k b e s =>
      if r = p then
        (rval mal u p e).map fun v =>
          (s.subst x v, iq, aq, if mal p then [] else relabelLeak w k p x (lab x) v)
      else rdelay cc (.relabel p x k b e) (IStmt.rstepWith cc r iq aq s)
  | .ite p e s₁ s₂ s =>
      if r = p then
        (rval mal u p e).bind fun v =>
          (if mal p then some (guardB v) else LL.toBool v).map fun b =>
            (.blk (if b then s₁ else s₂) s, iq, aq,
              if mal p then [] else selObs w pc p (sl p) b (itargets p s₁ s₂))
      else if r ∈ s₁.parties ++ s₂.parties then none
      else rdelay cc (.ite p e s₁ s₂) (IStmt.rstepWith cc r iq aq s)
  | .blk b s =>
      if r ∈ b.parties then
        (IStmt.rstepWith cc r iq aq b).map fun y => (.blk y.1 s, y.2)
      else if cc || b.parties = [] then
        (IStmt.rstepWith cc r iq aq s).map fun y => (.blk b y.1, y.2)
      else none

end Step

/-! ### Properties of real steps -/

section StepProps

variable (mal : Party H K → Bool) (u : LL.Val) (w : PartyCorruption H K) (corrupt : H → Bool)
  (pc : Party H K → Bool) (lab : Var → Label H) (sl : Party H K → Label H)

/-- A delayed real step that yields a result comes from a result of the inner step, with the
statement rebuilt by `f`, and concurrent stepping is enabled. -/
theorem rdelay_eq_some {cc : Bool} {f : IStmt LL H K → IStmt LL H K}
    {o : Option (RlRes LL H K C)} {y : RlRes LL H K C} (h : rdelay cc f o = some y) :
    cc = true ∧ ∃ z, o = some z ∧ y = (f z.1, z.2) := by
  cases cc
  · simp [rdelay] at h
  · simp only [rdelay, ↓reduceIte] at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, z, hz, rfl⟩

/-- The value of a real step is unchanged by a substitution. -/
theorem rval_subst {p : Party H K} {e : Expr LL} {v' : LL.Val} (x : Var) (v : LL.Val)
    (h : rval mal u p e = some v') : rval mal u p (e.subst x v) = some v' := by
  unfold rval at h ⊢
  split_ifs at h ⊢
  · exact valAt_subst mal u x v h
  · rw [Expr.subst_closed (Expr.vars_nil_of_eval e h)]
    exact h

variable [DecidableEq H] [DecidableEq K]

/-- A real step commutes with the substitution of a value. -/
theorem IStmt.rstepWith_subst {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s : IStmt LL H K} {y : RlRes LL H K C} (x : Var) (v : LL.Val)
    (h : IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq s = some y) :
    IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq (s.subst x v) =
      some (y.1.subst x v, y.2) := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.rstepWith] at h
  | letAt p z e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [rval_subst mal u x v hw, IStmt.subst_binder]
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := rdelay_eq_some h
      by_cases hzx : z = x <;> simp [rdelay, hzx, hz, ih hz, IStmt.subst]
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.rstepWith, IStmt.subst, ite_eq_left hr] at h ⊢
      by_cases hm : (mal p && !mal q) = true
      · rw [ite_eq_left hm] at h ⊢
        cases aq with
        | nil => simp at h
        | cons w' ws =>
          simp only [Option.some.injEq] at h ⊢
          subst h
          simp [IStmt.subst_binder]
      · rw [ite_eq_right hm] at h ⊢
        obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [rval_subst mal u x v hw, IStmt.subst_binder]
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.rstepWith, hr, hq] at h
      · simp only [IStmt.rstepWith, IStmt.subst, hr, hq, ↓reduceIte] at h ⊢
        obtain ⟨rfl, z', hz, rfl⟩ := rdelay_eq_some h
        by_cases hzx : z = x <;> simp [rdelay, hzx, hz, ih hz, IStmt.subst]
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      by_cases hm : mal (.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        simp [IStmt.subst_binder]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases iq with
        | nil => simp at h
        | cons w' ws =>
          simp only [Option.some.injEq] at h ⊢
          subst h
          simp [IStmt.subst_binder]
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := rdelay_eq_some h
      by_cases hzx : z = x <;> simp [rdelay, hzx, hz, ih hz, IStmt.subst]
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [rval_subst mal u x v hw]
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := rdelay_eq_some h
      simp [rdelay, ih hz, IStmt.subst]
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [rval_subst mal u x v hw, IStmt.subst_binder]
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := rdelay_eq_some h
      by_cases hzx : z = x <;> simp [rdelay, hzx, hz, ih hz, IStmt.subst]
  | ite p e s₁ s₂ t ih₁ ih₂ ih =>
    by_cases hr : r = p
    · simp only [IStmt.rstepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w', hw, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h'
      simp only [rval_subst mal u x v hw, Option.bind_some, hb, Option.map_some, itargets,
        IStmt.parties_subst]
      cases b <;> rfl
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.rstepWith, hr, hm] at h
      · simp only [IStmt.rstepWith, IStmt.subst, IStmt.parties_subst, hr, hm,
          ↓reduceIte] at h ⊢
        obtain ⟨rfl, z', hz, rfl⟩ := rdelay_eq_some h
        simp [rdelay, ih hz, IStmt.subst]
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.rstepWith, IStmt.subst, IStmt.parties_subst, hb, ↓reduceIte] at h ⊢
      obtain ⟨z', hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ihb hz, IStmt.subst]
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.rstepWith, IStmt.subst, IStmt.parties_subst, hb, hc,
          ↓reduceIte] at h ⊢
        obtain ⟨z', hz, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [iht hz, IStmt.subst]
      · simp [IStmt.rstepWith, hb, hc] at h

/-- A party that steps is named by the statement. -/
theorem IStmt.mem_parties_of_rstepWith {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s : IStmt LL H K} {y : RlRes LL H K C}
    (h : IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq s = some y) :
    r ∈ s.parties := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.rstepWith] at h
  | comm p q _ _ t ih =>
    by_cases h1 : r = commActor mal p q
    · rcases commActor_mem mal p q with h2 | h2 <;> simp [IStmt.parties, h1, h2]
    · by_cases h2 : r = p ∨ r = q
      · rcases h2 with h2 | h2 <;> simp [IStmt.parties, h2]
      · simp only [IStmt.rstepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z, hz, -⟩ := rdelay_eq_some h
        simp [IStmt.parties, ih hz]
  | ite p _ s₁ s₂ t _ _ ih =>
    by_cases h1 : r = p
    · simp [IStmt.parties, h1]
    · by_cases h2 : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.rstepWith, h1, h2] at h
      · simp only [IStmt.rstepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z, hz, -⟩ := rdelay_eq_some h
        simp [IStmt.parties, ih hz]
  | blk b t _ iht =>
    by_cases hb : r ∈ b.parties
    · simp [IStmt.parties, hb]
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.rstepWith, hb, hc, ↓reduceIte] at h
        obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp h
        simp [IStmt.parties, iht hz]
      · simp [IStmt.rstepWith, hb, hc] at h
  | letAt p _ _ t ih | input p _ t ih | output p _ t ih | relabel p _ _ _ _ t ih =>
    first
      | (by_cases h1 : r = p
         · simp [IStmt.parties, h1]
         · simp only [IStmt.rstepWith, h1, ↓reduceIte] at h
           obtain ⟨-, z, hz, -⟩ := rdelay_eq_some h
           simp [IStmt.parties, ih hz])
      | (by_cases h1 : r = .host p
         · simp [IStmt.parties, h1]
         · simp only [IStmt.rstepWith, h1, ↓reduceIte] at h
           obtain ⟨-, z, hz, -⟩ := rdelay_eq_some h
           simp [IStmt.parties, ih hz])

set_option linter.unusedSimpArgs false in
/-- A real step does not add parties to the statement. -/
theorem IStmt.rstepWith_parties {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s : IStmt LL H K} {y : RlRes LL H K C}
    (h : IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq s = some y) :
    ∀ x ∈ y.1.parties, x ∈ s.parties := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.rstepWith] at h
  | comm p q z e t ih =>
    by_cases h1 : r = commActor mal p q
    · simp only [IStmt.rstepWith, ite_eq_left h1] at h
      intro x hx
      split at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq] at h
          subst h
          simp_all [IStmt.parties, IStmt.parties_subst]
      · obtain ⟨w', -, rfl⟩ := Option.map_eq_some_iff.mp h
        simp_all [IStmt.parties, IStmt.parties_subst]
    · by_cases h2 : r = p ∨ r = q
      · simp [IStmt.rstepWith, h1, h2] at h
      · simp only [IStmt.rstepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h
        intro x hx
        have := ih hz x
        simp only [IStmt.parties, List.mem_cons] at hx this ⊢
        tauto
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases h1 : r = p
    · simp only [IStmt.rstepWith, h1, ↓reduceIte] at h
      obtain ⟨w', -, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h'
      intro x hx
      simp only [IStmt.parties, List.mem_append, List.mem_cons] at hx ⊢
      split_ifs at hx <;> tauto
    · by_cases h2 : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.rstepWith, h1, h2] at h
      · simp only [IStmt.rstepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h
        intro x hx
        have := ih hz x
        simp only [IStmt.parties, List.mem_append, List.mem_cons] at hx this ⊢
        tauto
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.rstepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      have := ihb hz x
      simp only [IStmt.parties, List.mem_append] at hx this ⊢
      tauto
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.rstepWith, hb, hc, ↓reduceIte] at h
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        intro x hx
        have := iht hz x
        simp only [IStmt.parties, List.mem_append] at hx this ⊢
        tauto
      · simp [IStmt.rstepWith, hb, hc] at h
  | letAt p _ _ t ih | input p _ t ih | output p _ t ih | relabel p _ _ _ _ t ih =>
    first
      | (by_cases h1 : r = p
         · simp only [IStmt.rstepWith, ite_eq_left h1] at h
           intro x hx
           (repeat' split at h) <;>
             simp_all [IStmt.parties, IStmt.parties_subst, Option.map_eq_some_iff] <;>
             (obtain ⟨_, -, rfl⟩ := h; simp_all [IStmt.parties, IStmt.parties_subst])
         · simp only [IStmt.rstepWith, h1, ↓reduceIte] at h
           obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h
           intro x hx
           have := ih hz x
           simp only [IStmt.parties, List.mem_cons] at hx this ⊢
           tauto)
      | (by_cases h1 : r = .host p
         · simp only [IStmt.rstepWith, ite_eq_left h1] at h
           intro x hx
           (repeat' split at h) <;>
             simp_all [IStmt.parties, IStmt.parties_subst, Option.map_eq_some_iff] <;>
             (obtain ⟨_, -, rfl⟩ := h; simp_all [IStmt.parties, IStmt.parties_subst])
         · simp only [IStmt.rstepWith, h1, ↓reduceIte] at h
           obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h
           intro x hx
           have := ih hz x
           simp only [IStmt.parties, List.mem_cons] at hx this ⊢
           tauto)

/-- **Diamond for real steps.** Real concurrent steps of distinct parties, each with its own
queues, commute and keep their results. -/
theorem IStmt.rcstep_diamond {r r' : Party H K} (hne : r ≠ r') {iq aq iq' aq' : List LL.Val}
    {s : IStmt LL H K} {y y' : RlRes LL H K C}
    (h₁ : IStmt.rstepWith mal u w corrupt pc lab sl true r iq aq s = some y)
    (h₂ : IStmt.rstepWith mal u w corrupt pc lab sl true r' iq' aq' s = some y') :
    ∃ s'', IStmt.rstepWith mal u w corrupt pc lab sl true r' iq' aq' y.1 = some (s'', y'.2) ∧
      IStmt.rstepWith mal u w corrupt pc lab sl true r iq aq y'.1 = some (s'', y.2) := by
  have hne' : r' ≠ r := Ne.symm hne
  induction s generalizing iq aq iq' aq' y y' with
  | skip => simp [IStmt.rstepWith] at h₁
  | letAt p z e t ih =>
    by_cases hr : r = p
    · subst hr
      simp only [IStmt.rstepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₂
      exact ⟨z'.1.subst z v, IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz,
        by simp [IStmt.rstepWith, hv]⟩
    by_cases hr' : r' = p
    · subst hr'
      simp only [IStmt.rstepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₁
      exact ⟨z'.1.subst z v, by simp [IStmt.rstepWith, hv],
        IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz⟩
    simp only [IStmt.rstepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := rdelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := rdelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.letAt p z e s₃, by simp [IStmt.rstepWith, hr', rdelay, e₁],
      by simp [IStmt.rstepWith, hr, rdelay, e₂]⟩
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · have hra : r' ≠ commActor mal p q := hr ▸ hne'
      by_cases hq : r' = p ∨ r' = q
      · simp [IStmt.rstepWith, hra, hq] at h₂
      simp only [IStmt.rstepWith, ite_eq_left hr, hra, hq, ite_false] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₂
      by_cases hm : (mal p && !mal q) = true
      · rw [ite_eq_left hm] at h₁
        cases aq with
        | nil => simp at h₁
        | cons v vs =>
          simp only [Option.some.injEq] at h₁
          subst h₁
          exact ⟨z'.1.subst z v, IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz,
            by simp [IStmt.rstepWith, hr, hm]⟩
      · rw [ite_eq_right hm] at h₁
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₁
        exact ⟨z'.1.subst z v, IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz,
          by simp [IStmt.rstepWith, hr, hm, hv]⟩
    by_cases hr' : r' = commActor mal p q
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.rstepWith, hr, hq] at h₁
      simp only [IStmt.rstepWith, ite_eq_left hr', hr, hq, ite_false] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₁
      by_cases hm : (mal p && !mal q) = true
      · rw [ite_eq_left hm] at h₂
        cases aq' with
        | nil => simp at h₂
        | cons v vs =>
          simp only [Option.some.injEq] at h₂
          subst h₂
          exact ⟨z'.1.subst z v, by simp [IStmt.rstepWith, hr', hm],
            IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz⟩
      · rw [ite_eq_right hm] at h₂
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₂
        exact ⟨z'.1.subst z v, by simp [IStmt.rstepWith, hr', hm, hv],
          IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz⟩
    by_cases hq : r = p ∨ r = q
    · simp [IStmt.rstepWith, hr, hq] at h₁
    by_cases hq' : r' = p ∨ r' = q
    · simp [IStmt.rstepWith, hr', hq'] at h₂
    simp only [IStmt.rstepWith, hr, hr', hq, hq', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := rdelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := rdelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.comm p q z e s₃, by simp [IStmt.rstepWith, hr', hq', rdelay, e₁],
      by simp [IStmt.rstepWith, hr, hq, rdelay, e₂]⟩
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · subst hr
      simp only [IStmt.rstepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₂
      by_cases hm : mal (Party.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h₁
        subst h₁
        exact ⟨z'.1.subst z u, IStmt.rstepWith_subst mal u w corrupt pc lab sl z u hz,
          by simp [IStmt.rstepWith, hm]⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h₁
        cases iq with
        | nil => simp at h₁
        | cons v vs =>
          simp only [Option.some.injEq] at h₁
          subst h₁
          exact ⟨z'.1.subst z v, IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz,
            by simp [IStmt.rstepWith, hm]⟩
    by_cases hr' : r' = .host h₀
    · subst hr'
      simp only [IStmt.rstepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₁
      by_cases hm : mal (Party.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h₂
        subst h₂
        exact ⟨z'.1.subst z u, by simp [IStmt.rstepWith, hm],
          IStmt.rstepWith_subst mal u w corrupt pc lab sl z u hz⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h₂
        cases iq' with
        | nil => simp at h₂
        | cons v vs =>
          simp only [Option.some.injEq] at h₂
          subst h₂
          exact ⟨z'.1.subst z v, by simp [IStmt.rstepWith, hm],
            IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz⟩
    simp only [IStmt.rstepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := rdelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := rdelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.input h₀ z s₃, by simp [IStmt.rstepWith, hr', rdelay, e₁],
      by simp [IStmt.rstepWith, hr, rdelay, e₂]⟩
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · subst hr
      simp only [IStmt.rstepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₂
      exact ⟨z'.1, hz, by simp [IStmt.rstepWith, hv]⟩
    by_cases hr' : r' = .host h₀
    · subst hr'
      simp only [IStmt.rstepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₁
      exact ⟨z'.1, by simp [IStmt.rstepWith, hv], hz⟩
    simp only [IStmt.rstepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := rdelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := rdelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.output h₀ e s₃, by simp [IStmt.rstepWith, hr', rdelay, e₁],
      by simp [IStmt.rstepWith, hr, rdelay, e₂]⟩
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · subst hr
      simp only [IStmt.rstepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₂
      exact ⟨z'.1.subst z v, IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz,
        by simp [IStmt.rstepWith, hv]⟩
    by_cases hr' : r' = p
    · subst hr'
      simp only [IStmt.rstepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₁
      exact ⟨z'.1.subst z v, by simp [IStmt.rstepWith, hv],
        IStmt.rstepWith_subst mal u w corrupt pc lab sl z v hz⟩
    simp only [IStmt.rstepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := rdelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := rdelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.relabel p z k b e s₃, by simp [IStmt.rstepWith, hr', rdelay, e₁],
      by simp [IStmt.rstepWith, hr, rdelay, e₂]⟩
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases hr : r = p
    · subst hr
      by_cases hm : r' ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.rstepWith, hne', hm] at h₂
      simp only [IStmt.rstepWith, ↓reduceIte, hne', hm] at h₁ h₂
      obtain ⟨v, hv, h'⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₂
      simp only [List.mem_append, not_or] at hm
      refine ⟨.blk (if b then s₁ else s₂) z'.1, ?_, by simp [IStmt.rstepWith, hv, hb]⟩
      cases b <;> simp [IStmt.rstepWith, hm, hz]
    by_cases hr' : r' = p
    · subst hr'
      by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.rstepWith, hne, hm] at h₁
      simp only [IStmt.rstepWith, ↓reduceIte, hne, hm] at h₁ h₂
      obtain ⟨v, hv, h'⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨-, z', hz, rfl⟩ := rdelay_eq_some h₁
      simp only [List.mem_append, not_or] at hm
      refine ⟨.blk (if b then s₁ else s₂) z'.1, by simp [IStmt.rstepWith, hv, hb], ?_⟩
      cases b <;> simp [IStmt.rstepWith, hm, hz]
    by_cases hm : r ∈ s₁.parties ++ s₂.parties
    · simp [IStmt.rstepWith, hr, hm] at h₁
    by_cases hm' : r' ∈ s₁.parties ++ s₂.parties
    · simp [IStmt.rstepWith, hr', hm'] at h₂
    simp only [IStmt.rstepWith, hr, hr', hm, hm', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := rdelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := rdelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.ite p e s₁ s₂ s₃, by simp [IStmt.rstepWith, hr', hm', rdelay, e₁],
      by simp [IStmt.rstepWith, hr, hm, rdelay, e₂]⟩
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties <;> by_cases hb' : r' ∈ b.parties
    · simp only [IStmt.rstepWith, hb, hb', ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨s₃, e₁, e₂⟩ := ihb hz₁ hz₂
      have m₁ := IStmt.mem_parties_of_rstepWith mal u w corrupt pc lab sl e₁
      have m₂ := IStmt.mem_parties_of_rstepWith mal u w corrupt pc lab sl e₂
      exact ⟨.blk s₃ t, by simp [IStmt.rstepWith, m₁, e₁], by simp [IStmt.rstepWith, m₂, e₂]⟩
    · simp only [IStmt.rstepWith, hb, hb', Bool.true_or, ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have m : r' ∉ z₁.1.parties := fun hm =>
        hb' (IStmt.rstepWith_parties mal u w corrupt pc lab sl hz₁ _ hm)
      exact ⟨.blk z₁.1 z₂.1, by simp [IStmt.rstepWith, m, hz₂],
        by simp [IStmt.rstepWith, hb, hz₁]⟩
    · simp only [IStmt.rstepWith, hb, hb', Bool.true_or, ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have m : r ∉ z₂.1.parties := fun hm =>
        hb (IStmt.rstepWith_parties mal u w corrupt pc lab sl hz₂ _ hm)
      exact ⟨.blk z₂.1 z₁.1, by simp [IStmt.rstepWith, hb', hz₂],
        by simp [IStmt.rstepWith, m, hz₁]⟩
    · simp only [IStmt.rstepWith, hb, hb', Bool.true_or, ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨s₃, e₁, e₂⟩ := iht hz₁ hz₂
      exact ⟨.blk b s₃, by simp [IStmt.rstepWith, hb', e₁], by simp [IStmt.rstepWith, hb, e₂]⟩

end StepProps

/-! ### The real system -/

section Sys

variable (mal : Party H K → Bool) (u : LL.Val) (w : PartyCorruption H K) (corrupt : H → Bool)
  (pc : Party H K → Bool) (lab : Var → Label H) (sl : Party H K → Label H)
  [DecidableEq H] [DecidableEq K]

/-- A real step of the party `r` on a configuration, concurrent (`cc = true`) or sequential. -/
def IConf.rstepWith (cc : Bool) (r : Party H K) (c : IConf LL H K) :
    Option (IConf LL H K × List (ConcOut LL H K C)) :=
  (IStmt.rstepWith mal u w corrupt pc lab sl cc r (hostQ c.inq r) (c.advq r) c.term).map
    fun y => (⟨y.1, setHostQ c.inq r y.2.1, Function.update c.advq r y.2.2.1⟩, y.2.2.2)

/-- One activation of the real choreography: an input of a host or an adversarial value for a
party is queued, and `step p` runs one real concurrent step of `p`. -/
def realEvStep (c : IConf LL H K) : IEv LL H K → IConf LL H K × List (ConcOut LL H K C)
  | .inp h v => (c.addInp h v, [])
  | .adv p v => (c.addAdv p v, [])
  | .step p => (IConf.rstepWith mal u w corrupt pc lab sl true p c).getD (c, [])

/-- The real choreography from the configuration `c₀`. -/
noncomputable def choreoRealSysOf (c₀ : IConf LL H K) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (IEv LL H K)
      (List (ConcOut LL H K C)) :=
  ⟨c₀, fun c e => SPComp.pure (realEvStep mal u w corrupt pc lab sl c e)⟩

end Sys

/-! ### The erasure of residuals -/

/-- The environment `ρ` without a value for `x`. -/
def Env.erase (ρ : Env LL) (x : Var) : Env LL := fun y => if y = x then none else ρ y

/-- The environments `E` without a value for `x` at any party. -/
def envsErase (E : Party H K → Env LL) (x : Var) : Party H K → Env LL :=
  fun r => (E r).erase x

mutual
/-- The expression `e` with the values of `ρ` for the variables `ρ` binds. -/
def Expr.substEnv (ρ : Env LL) : Expr LL → Expr LL
  | .var y => match ρ y with
    | some v => .lit v
    | none => .var y
  | .lit v => .lit v
  | .op o args => .op o (Expr.substEnvList ρ args)

/-- The expressions `es` with the values of `ρ` for the variables `ρ` binds. -/
def Expr.substEnvList (ρ : Env LL) : List (Expr LL) → List (Expr LL)
  | [] => []
  | e :: es => Expr.substEnv ρ e :: Expr.substEnvList ρ es
end

mutual
/-- Instantiating with the empty environment leaves an expression unchanged. -/
theorem Expr.substEnv_none : (e : Expr LL) → e.substEnv (fun _ => none) = e
  | .var _ => rfl
  | .lit _ => rfl
  | .op o args => by
    simp only [Expr.substEnv, Expr.substEnvList_none args]

/-- `Expr.substEnv_none` for lists of expressions. -/
theorem Expr.substEnvList_none : (es : List (Expr LL)) → Expr.substEnvList (fun _ => none) es = es
  | [] => rfl
  | e :: es => by
    simp only [Expr.substEnvList, Expr.substEnv_none e, Expr.substEnvList_none es]
end

/-- The erasure of a choreography that has not started, the parties holding the environments
`E`: each expression is closed under the environment of its party, and a binding of `x` leaves
`x` free in its scope. -/
def trC : CStmt LL H K C → (Party H K → Env LL) → IStmt LL H K
  | .skip, _ => .skip
  | .letAt p x _ e s, E => .letAt p x (e.substEnv (E p)) (trC s (envsErase E x))
  | .comm x _ p q _ s, E => .comm p q x ((Expr.var x).substEnv (E p)) (trC s (envsErase E x))
  | .input x _ h s, E => .input h x (trC s (envsErase E x))
  | .output x h s, E => .output h ((Expr.var x).substEnv (E (.host h))) (trC s E)
  | .relabel p x _ k y s, E =>
      .relabel p x k false ((Expr.var y).substEnv (E p)) (trC s (envsErase E x))
  | .ite p x s₁ s₂ s, E =>
      .ite p ((Expr.var x).substEnv (E p)) (trC s₁ E) (trC s₂ E) (trC s E)

/-- The erasure of a residual of the concurrent choreography, the parties holding the
environments `E`: as `trC`, a message `v` of `x` in flight substituted into its continuation,
and a block of branch `body` its branch followed by its continuation, each party resuming
after the branch in the environment it saved on entering it. -/
def tr : RStmt LL H K C → (Party H K → Env LL) → IStmt LL H K
  | .skip, _ => .skip
  | .letAt p x _ e s, E => .letAt p x (e.substEnv (E p)) (tr s (envsErase E x))
  | .comm x _ p q _ s, E => .comm p q x ((Expr.var x).substEnv (E p)) (tr s (envsErase E x))
  | .sent x _ _ _ _ v _ s, E => (tr s (envsErase E x)).subst x v
  | .input x _ h s, E => .input h x (tr s (envsErase E x))
  | .output x h s, E => .output h ((Expr.var x).substEnv (E (.host h))) (tr s E)
  | .relabel p x _ k y s, E =>
      .relabel p x k false ((Expr.var y).substEnv (E p)) (tr s (envsErase E x))
  | .ite p x _ s₁ s₂ s, E =>
      .ite p ((Expr.var x).substEnv (E p)) (trC s₁ E) (trC s₂ E) (tr s E)
  | .blk _ _ _ _ _ _ _ sv body s, E => .blk (tr body E) (tr s fun r => (sv r).getD (E r))

/-- The erasure of a residual that has not started is that of its choreography. -/
theorem tr_ofC (s : CStmt LL H K C) (lam : Var → Label H) (E : Party H K → Env LL) :
    tr (RStmt.ofC s lam) E = trC s E := by
  induction s generalizing lam E <;> simp_all [RStmt.ofC, tr, trC]

/-! ### Evaluation and substitution under the erasure -/

mutual
/-- An expression closed under `ρ` evaluates in the empty environment as `e` does in `ρ`. -/
theorem Expr.eval_substEnv (ρ : Env LL) :
    (e : Expr LL) → (e.substEnv ρ).eval (fun _ => none) = e.eval ρ
  | .var y => by
    cases h : ρ y <;> simp [Expr.substEnv, Expr.eval, h]
  | .lit _ => rfl
  | .op o args => by
    simp only [Expr.substEnv, Expr.eval, Expr.evalList_substEnvList ρ args]

/-- Expressions closed under `ρ` evaluate in the empty environment as in `ρ`. -/
theorem Expr.evalList_substEnvList (ρ : Env LL) :
    (es : List (Expr LL)) →
      Expr.evalList (fun _ => none) (Expr.substEnvList ρ es) = Expr.evalList ρ es
  | [] => rfl
  | e :: es => by
    simp only [Expr.substEnvList, Expr.evalList, Expr.eval_substEnv ρ e,
      Expr.evalList_substEnvList ρ es]
end

mutual
/-- Closing under an environment `σ` that lacks at most the value of `x`, then substituting
the value `v` of `x`, closes under `ρ`, when `ρ` binds `x` to `v` if `e` reads it. -/
theorem Expr.substEnv_subst {x : Var} {v : LL.Val} {σ ρ : Env LL}
    (hσ : ∀ y, σ y = ρ y ∨ (y = x ∧ σ y = none)) :
    (e : Expr LL) → (x ∈ e.vars → ρ x = some v) → (e.substEnv σ).subst x v = e.substEnv ρ
  | .var y, hx => by
    rcases hσ y with h | ⟨rfl, h⟩
    · cases hρ : ρ y with
      | some w => simp [Expr.substEnv, h, hρ, Expr.subst]
      | none =>
        have hy : y ≠ x := by
          rintro rfl
          simp [hx (by simp [Expr.vars])] at hρ
        simp [Expr.substEnv, h, hρ, Expr.subst, hy]
    · simp [Expr.substEnv, h, Expr.subst, hx (by simp [Expr.vars])]
  | .lit _, _ => rfl
  | .op o args, hx => by
    simp only [Expr.substEnv, Expr.subst]
    rw [Expr.substEnvList_subst hσ args (by simpa [Expr.vars] using hx)]

/-- `Expr.substEnv_subst` for lists of expressions. -/
theorem Expr.substEnvList_subst {x : Var} {v : LL.Val} {σ ρ : Env LL}
    (hσ : ∀ y, σ y = ρ y ∨ (y = x ∧ σ y = none)) :
    (es : List (Expr LL)) → (x ∈ Expr.varsList es → ρ x = some v) →
      Expr.substList x v (Expr.substEnvList σ es) = Expr.substEnvList ρ es
  | [], _ => rfl
  | e :: es, hx => by
    simp only [Expr.substEnvList, Expr.substList, Expr.varsList, List.mem_append] at hx ⊢
    rw [Expr.substEnv_subst hσ e (fun h => hx (Or.inl h)),
      Expr.substEnvList_subst hσ es (fun h => hx (Or.inr h))]
end

/-- The environments `F` agree with `E` except that they may lack the value of `x`. -/
def EnvLE (x : Var) (F E : Party H K → Env LL) : Prop :=
  ∀ r y, F r y = E r y ∨ (y = x ∧ F r y = none)

/-- Environments with `x` erased lack at most the value of `x` compared with the original ones. -/
theorem envLE_erase (x : Var) (E : Party H K → Env LL) : EnvLE x (envsErase E x) E := by
  intro r y
  by_cases hy : y = x
  · exact Or.inr ⟨hy, by simp [envsErase, Env.erase, hy]⟩
  · exact Or.inl (by simp [envsErase, Env.erase, hy])

/-- Erasing a variable from both sides preserves `EnvLE x`. -/
theorem EnvLE.erase {x : Var} {F E : Party H K → Env LL} (h : EnvLE x F E) (y : Var) :
    EnvLE x (envsErase F y) (envsErase E y) := by
  intro r z
  by_cases hz : z = y
  · exact Or.inl (by simp [envsErase, Env.erase, hz])
  · simpa [envsErase, Env.erase, hz] using h r z

/-- If `F` agrees with `E` up to `x`, then erasing `x` from both gives equal environments. -/
theorem EnvLE.erase_self {x : Var} {F E : Party H K → Env LL} (h : EnvLE x F E) :
    envsErase F x = envsErase E x := by
  funext r z
  by_cases hz : z = x
  · simp [envsErase, Env.erase, hz]
  · simp only [envsErase, Env.erase, hz, ite_false]
    rcases h r z with h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' hz

/-- Restoring the saved environments on both sides preserves `EnvLE x`. -/
theorem EnvLE.saved {x : Var} {F E : Party H K → Env LL} (h : EnvLE x F E)
    (sv : Party H K → Option (Env LL)) :
    EnvLE x (fun r => (sv r).getD (F r)) (fun r => (sv r).getD (E r)) := by
  intro r z
  dsimp only
  cases sv r with
  | some ρ => exact Or.inl rfl
  | none => exact h r z

section ReadsAs

variable (x : Var) (v : LL.Val)

/-- Every party that reads `x` in the choreography, outside the scope of a binding of `x`,
holds the value `v` of `x` in the environments `E`. -/
def ReadsAsC : CStmt LL H K C → (Party H K → Env LL) → Prop
  | .skip, _ => True
  | .letAt p y _ e s, E => (x ∈ e.vars → E p x = some v) ∧ (y ≠ x → ReadsAsC s (envsErase E y))
  | .comm y _ p _ _ s, E => (y = x → E p x = some v) ∧ (y ≠ x → ReadsAsC s (envsErase E y))
  | .input y _ _ s, E => y ≠ x → ReadsAsC s (envsErase E y)
  | .output y h s, E => (y = x → E (.host h) x = some v) ∧ ReadsAsC s E
  | .relabel p y _ _ z s, E =>
      (z = x → E p x = some v) ∧ (y ≠ x → ReadsAsC s (envsErase E y))
  | .ite p y s₁ s₂ s, E =>
      (y = x → E p x = some v) ∧ ReadsAsC s₁ E ∧ ReadsAsC s₂ E ∧ ReadsAsC s E

/-- Every party that reads `x` in the residual, outside the scope of a binding of `x`, holds
the value `v` of `x` in the environments `E`, after a branch in the environment it saved. -/
def ReadsAs : RStmt LL H K C → (Party H K → Env LL) → Prop
  | .skip, _ => True
  | .letAt p y _ e s, E => (x ∈ e.vars → E p x = some v) ∧ (y ≠ x → ReadsAs s (envsErase E y))
  | .comm y _ p _ _ s, E => (y = x → E p x = some v) ∧ (y ≠ x → ReadsAs s (envsErase E y))
  | .sent y _ _ _ _ _ _ s, E => y ≠ x → ReadsAs s (envsErase E y)
  | .input y _ _ s, E => y ≠ x → ReadsAs s (envsErase E y)
  | .output y h s, E => (y = x → E (.host h) x = some v) ∧ ReadsAs s E
  | .relabel p y _ _ z s, E => (z = x → E p x = some v) ∧ (y ≠ x → ReadsAs s (envsErase E y))
  | .ite p y _ s₁ s₂ s, E =>
      (y = x → E p x = some v) ∧ ReadsAsC x v s₁ E ∧ ReadsAsC x v s₂ E ∧ ReadsAs s E
  | .blk _ _ _ _ _ _ _ sv body s, E =>
      ReadsAs body E ∧ ReadsAs s fun r => (sv r).getD (E r)

end ReadsAs

/-- `Expr.substEnv_subst` for a variable. -/
theorem Expr.var_substEnv_subst {x y : Var} {v : LL.Val} {σ ρ : Env LL}
    (hσ : ∀ z, σ z = ρ z ∨ (z = x ∧ σ z = none)) (hx : y = x → ρ x = some v) :
    ((Expr.var y).substEnv σ).subst x v = (Expr.var y).substEnv ρ :=
  Expr.substEnv_subst hσ _ (by simpa [Expr.vars, eq_comm] using hx)

/-- **Substitution into an erasure.** Substituting the value `v` of `x` into the erasure of a
choreography under environments that may lack the value of `x` gives its erasure under
environments in which every reader of `x` holds `v`. -/
theorem trC_subst {x : Var} {v : LL.Val} (s : CStmt LL H K C) :
    ∀ (F E : Party H K → Env LL), EnvLE x F E → ReadsAsC x v s E →
      (trC s F).subst x v = trC s E := by
  induction s with
  | skip => intros; rfl
  | letAt p y l e s ih =>
    intro F E hle hr
    simp only [trC, IStmt.subst, IStmt.letAt.injEq, true_and]
    refine ⟨Expr.substEnv_subst (hle p) e hr.1, ?_⟩
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr.2 hy)
  | comm y l p q c s ih =>
    intro F E hle hr
    simp only [trC, IStmt.subst, IStmt.comm.injEq, true_and]
    refine ⟨Expr.var_substEnv_subst (hle p) hr.1, ?_⟩
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr.2 hy)
  | input y l h s ih =>
    intro F E hle hr
    simp only [trC, IStmt.subst, IStmt.input.injEq, true_and]
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr hy)
  | output y h s ih =>
    intro F E hle hr
    simp only [trC, IStmt.subst, IStmt.output.injEq, true_and]
    exact ⟨Expr.var_substEnv_subst (hle _) hr.1, ih _ _ hle hr.2⟩
  | relabel p y l k z s ih =>
    intro F E hle hr
    simp only [trC, IStmt.subst, IStmt.relabel.injEq, true_and]
    refine ⟨Expr.var_substEnv_subst (hle p) hr.1, ?_⟩
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr.2 hy)
  | ite p y s₁ s₂ s ih₁ ih₂ ih =>
    intro F E hle hr
    simp only [trC, IStmt.subst, IStmt.ite.injEq, true_and]
    exact ⟨Expr.var_substEnv_subst (hle p) hr.1, ih₁ _ _ hle hr.2.1, ih₂ _ _ hle hr.2.2.1,
      ih _ _ hle hr.2.2.2⟩

/-- **Substitution into an erasure** of a residual (`trC_subst`); a message in flight is a
binding of its variable. -/
theorem tr_subst {x : Var} {v : LL.Val} (s : RStmt LL H K C) :
    ∀ (F E : Party H K → Env LL), EnvLE x F E → ReadsAs x v s E →
      (tr s F).subst x v = tr s E := by
  induction s with
  | skip => intros; rfl
  | letAt p y l e s ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.letAt.injEq, true_and]
    refine ⟨Expr.substEnv_subst (hle p) e hr.1, ?_⟩
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr.2 hy)
  | comm y l p q c s ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.comm.injEq, true_and]
    refine ⟨Expr.var_substEnv_subst (hle p) hr.1, ?_⟩
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr.2 hy)
  | sent y l p q c w dl s ih =>
    intro F E hle hr
    simp only [tr]
    by_cases hy : y = x
    · subst hy
      rw [IStmt.subst_subst_self, hle.erase_self]
    · rw [← IStmt.subst_comm (Ne.symm hy), ih _ _ (hle.erase y) (hr hy)]
  | input y l h s ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.input.injEq, true_and]
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr hy)
  | output y h s ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.output.injEq, true_and]
    exact ⟨Expr.var_substEnv_subst (hle _) hr.1, ih _ _ hle hr.2⟩
  | relabel p y l k z s ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.relabel.injEq, true_and]
    refine ⟨Expr.var_substEnv_subst (hle p) hr.1, ?_⟩
    split_ifs with hy
    · subst hy; rw [hle.erase_self]
    · exact ih _ _ (hle.erase y) (hr.2 hy)
  | ite p y lam s₁ s₂ s ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.ite.injEq, true_and]
    exact ⟨Expr.var_substEnv_subst (hle p) hr.1, trC_subst s₁ _ _ hle hr.2.1,
      trC_subst s₂ _ _ hle hr.2.2.1, ih _ _ hle hr.2.2.2⟩
  | blk p y b lam alt un dv sv body s ihb ih =>
    intro F E hle hr
    simp only [tr, IStmt.subst, IStmt.blk.injEq]
    exact ⟨ihb _ _ hle hr.1, ih _ _ (hle.saved sv) hr.2⟩

/-! ### Steps of the erasure -/

/-- The environments `E` with `x` bound to `v` at the party `p`. -/
def envsSet [DecidableEq H] [DecidableEq K] (E : Party H K → Env LL) (p : Party H K) (x : Var)
    (v : LL.Val) : Party H K → Env LL :=
  Function.update E p ((E p).set x v)

/-- Erasing `x` after binding `x` at a party is the same as erasing `x`. -/
theorem envsErase_envsSet [DecidableEq H] [DecidableEq K] (E : Party H K → Env LL)
    (p : Party H K) (x : Var) (v : LL.Val) : envsErase (envsSet E p x v) x = envsErase E x := by
  funext r z
  by_cases hr : r = p
  · subst hr
    by_cases hz : z = x <;> simp [envsErase, envsSet, Env.erase, Env.set, hz]
  · simp [envsErase, envsSet, hr]

/-- A substitution into an erasure under environments without `x` binds `x` at `p`. -/
theorem tr_subst_set [DecidableEq H] [DecidableEq K] {x : Var} {v : LL.Val}
    (s : RStmt LL H K C) (E : Party H K → Env LL) (p : Party H K)
    (hR : ReadsAs x v s (envsSet E p x v)) :
    (tr s (envsErase E x)).subst x v = tr s (envsSet E p x v) := by
  rw [← envsErase_envsSet E p x v]
  exact tr_subst s _ _ (envLE_erase x _) hR

/-- **Reception of a message** (internal). The erasure of a message in flight is that of its
continuation after the reception, when every reader of its variable holds its value. -/
theorem tr_sent [DecidableEq H] [DecidableEq K] {x : Var} {l : Label H} {p q : Party H K}
    {c : C} {v : LL.Val} {dl : Bool} {s : RStmt LL H K C} {E : Party H K → Env LL}
    (hR : ReadsAs x v s (envsSet E q x v)) :
    tr (.sent x l p q c v dl s) E = tr s (envsSet E q x v) :=
  tr_subst_set s E q hR

/-- **Delivery** (internal). Delivering a message leaves the erasure unchanged. -/
theorem tr_deliverTo [DecidableEq H] [DecidableEq K] {a b : Party H K} {t t' : RStmt LL H K C}
    {m : CMsg LL H} (h : t.deliverTo a b = some (t', m)) (E : Party H K → Env LL) :
    tr t' E = tr t E := by
  induction t generalizing t' m E with
  | skip => simp [RStmt.deliverTo] at h
  | sent x l p q c v dl s ih =>
    simp only [RStmt.deliverTo] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      simp [tr, ih hz]
  | blk p x bb lam alt un dv sv body s ihb ih =>
    simp only [RStmt.deliverTo] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [tr, ihb ‹_›]
      · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        simp [tr, ih hz]
  | letAt _ _ _ _ s ih | comm _ _ _ _ _ s ih | input _ _ _ s ih | output _ _ s ih
  | relabel _ _ _ _ _ s ih | ite _ _ _ _ _ s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    simp [tr, ih hz]

/-- **Reception of a selection** (internal). A target entering the branch, which saved no
environment, leaves the erasure unchanged. -/
theorem tr_blk_enter [DecidableEq H] [DecidableEq K] {p r : Party H K} {x : Var} {b : Bool}
    {lam : Var → Label H} {alt : CStmt LL H K C} {un dv dv' : List (Party H K)}
    {sv : Party H K → Option (Env LL)} {body s : RStmt LL H K C} {E : Party H K → Env LL}
    (hsv : sv r = none) :
    tr (.blk p x b lam alt un dv' (Function.update sv r (some (E r))) body s) E =
      tr (.blk p x b lam alt un dv sv body s) E := by
  simp only [tr, IStmt.blk.injEq, true_and]
  congr 1
  funext t
  by_cases ht : t = r
  · subst ht; simp [hsv]
  · simp [Function.update_of_ne ht]

section HeadSteps

variable (mal : Party H K → Bool) (u : LL.Val) (w : PartyCorruption H K) (corrupt : H → Bool)
  (pc : Party H K → Bool) (lab : Var → Label H) (sl : Party H K → Label H)
  [DecidableEq H] [DecidableEq K] (cc : Bool) (iq aq : List LL.Val)

/-- **Binding.** The real step of an honest party at a binding of the erasure. -/
theorem rstep_tr_letAt {p : Party H K} {x : Var} {l : Label H} {e : Expr LL} {v : LL.Val}
    {s : RStmt LL H K C} {E : Party H K → Env LL} (hm : mal p = false)
    (hv : e.eval (E p) = some v) (hR : ReadsAs x v s (envsSet E p x v)) :
    IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc p iq aq (tr (.letAt p x l e s) E) =
      some (tr s (envsSet E p x v), iq, aq, []) := by
  simp [tr, IStmt.rstepWith, rval, hm, Expr.eval_substEnv, hv, tr_subst_set s E p hR]

/-- **Send.** The real step of an honest sender at a communication of the erasure is the
erasure of the message in flight, with the observations of the message. -/
theorem rstep_tr_comm {p q : Party H K} {x : Var} {l : Label H} {c : C} {v : LL.Val}
    {s : RStmt LL H K C} {E : Party H K → Env LL} (dl : Bool) (hm : mal p = false)
    (hv : E p x = some v) :
    IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc p iq aq (tr (.comm x l p q c s) E) =
      some (tr (.sent x l p q c v dl s) E, iq, aq, commObs w pc p q (lab x, .inl v)) := by
  have ha : commActor mal p q = p := by simp [commActor, hm]
  simp [tr, IStmt.rstepWith, ha, hm, rval, Expr.eval_substEnv, Expr.eval, hv]

/-- **Input.** The real step of an honest host at an input of the erasure. -/
theorem rstep_tr_input {h : H} {x : Var} {l : Label H} {v : LL.Val} {vs : List LL.Val}
    {s : RStmt LL H K C} {E : Party H K → Env LL} (hm : mal (.host h) = false)
    (hR : ReadsAs x v s (envsSet E (.host h) x v)) :
    IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc (.host h) (v :: vs) aq
        (tr (.input x l h s) E) =
      some (tr s (envsSet E (.host h) x v), vs, aq,
        if corrupt h then [.input h v] else []) := by
  simp [tr, IStmt.rstepWith, hm, tr_subst_set s E _ hR]

/-- **Output.** The real step of an honest host at an output of the erasure. -/
theorem rstep_tr_output {h : H} {x : Var} {v : LL.Val} {s : RStmt LL H K C}
    {E : Party H K → Env LL} (hm : mal (.host h) = false) (hv : E (.host h) x = some v) :
    IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc (.host h) iq aq
        (tr (.output x h s) E) =
      some (tr s E, iq, aq, [.c (choreoOutOf corrupt h v)]) := by
  simp [tr, IStmt.rstepWith, hm, rval, Expr.eval_substEnv, Expr.eval, hv]

/-- **Relabelling.** The real step of an honest party at a declassification or an endorsement
of the erasure, with the leak of a declassification. -/
theorem rstep_tr_relabel {p : Party H K} {x y : Var} {l : Label H} {k : RelabelKind}
    {v : LL.Val} {s : RStmt LL H K C} {E : Party H K → Env LL} (hm : mal p = false)
    (hv : E p y = some v) (hR : ReadsAs x v s (envsSet E p x v)) :
    IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc p iq aq
        (tr (.relabel p x l k y s) E) =
      some (tr s (envsSet E p x v), iq, aq, relabelLeak w k p x (lab x) v) := by
  simp [tr, IStmt.rstepWith, hm, rval, Expr.eval_substEnv, Expr.eval, hv, tr_subst_set s E p hR]

/-- **Conditional.** The real step of an honest decider at a conditional of the erasure is the
erasure of the block of the concurrent choreography, with the observations of the
selections. -/
theorem rstep_tr_ite {p : Party H K} {x : Var} {lam : Var → Label H}
    {s₁ s₂ : CStmt LL H K C} {s : RStmt LL H K C} {E : Party H K → Env LL} {b : Bool}
    (hm : mal p = false) (hb : (E p x).bind LL.toBool = some b)
    (alt : CStmt LL H K C) (un dv : List (Party H K)) :
    IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc p iq aq
        (tr (.ite p x lam s₁ s₂ s) E) =
      some (tr (.blk p x b lam alt un dv (Function.update (fun _ => none) p (some (E p)))
          (RStmt.ofC (if b then s₁ else s₂) lam) s) E, iq, aq,
        selObs w pc p (sl p) b (itargets p (trC s₁ E) (trC s₂ E))) := by
  have hE : (fun r => (Function.update (fun _ => (none : Option (Env LL))) p (some (E p)) r).getD
      (E r)) = E := by
    funext r
    by_cases hr : r = p
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  obtain ⟨v, hv, hvb⟩ := Option.bind_eq_some_iff.mp hb
  simp only [tr, IStmt.rstepWith, ↓reduceIte, rval, hm, Bool.false_eq_true,
    Expr.eval_substEnv, Expr.eval, hv, Option.bind_some, hvb, Option.map_some, hE, tr_ofC]
  cases b <;> rfl

end HeadSteps

/-! ### The real choreography of a choreography -/

/-- The label of the first binding of `x` in the choreography, in program order. -/
def CStmt.varLab : CStmt LL H K C → Var → Option (Label H)
  | .skip, _ => none
  | .letAt _ x l _ s, y => if x = y then some l else s.varLab y
  | .comm x l _ _ _ s, y => if x = y then some l else s.varLab y
  | .input x l _ s, y => if x = y then some l else s.varLab y
  | .output _ _ s, y => s.varLab y
  | .relabel _ x l _ _ s, y => if x = y then some l else s.varLab y
  | .ite _ _ s₁ s₂ s, y => s₁.varLab y <|> s₂.varLab y <|> s.varLab y

/-- The guard of the first conditional decided by `p` in the choreography, in program
order. -/
def CStmt.guardVar [DecidableEq H] [DecidableEq K] :
    CStmt LL H K C → Party H K → Option Var
  | .skip, _ => none
  | .letAt _ _ _ _ s, p => s.guardVar p
  | .comm _ _ _ _ _ s, p => s.guardVar p
  | .input _ _ _ s, p => s.guardVar p
  | .output _ _ s, p => s.guardVar p
  | .relabel _ _ _ _ _ s, p => s.guardVar p
  | .ite q x s₁ s₂ s, p =>
      if q = p then some x else s₁.guardVar p <|> s₂.guardVar p <|> s.guardVar p

section RealSys

variable [DecidableEq H] [DecidableEq K]

/-- The real choreography `s` in the environment `ρ`, with the corruption parameters of
`IStmt.rstepWith`; it starts from the erasure of `s` with `ρ` at every party. -/
noncomputable def choreoRealSysWith (mal : Party H K → Bool) (u : LL.Val)
    (w : PartyCorruption H K) (corrupt : H → Bool) (pc : Party H K → Bool)
    (lab : Var → Label H) (sl : Party H K → Label H) (s : CStmt LL H K C) (ρ : Env LL) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (IEv LL H K)
      (List (ConcOut LL H K C)) :=
  choreoRealSysOf mal u w corrupt pc lab sl (IConf.init (trC s fun _ => ρ))

/-- The real choreography `s` in the environment `ρ` under the attack `A`, parties labelled by
`P`, with the unit value `u` for the values of malicious parties: the corruption of
`choreoConcSys` and the malicious parties of `concIdealSys`; a variable has the label of its
first binding in `s`, a selection of `p` the label of the guard of the first conditional `p`
decides, `Label.bot` when there is none. -/
noncomputable def choreoRealSys (P : PartyLabeling H K) (A : Attack H) (u : LL.Val)
    (s : CStmt LL H K C) (ρ : Env LL) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (IEv LL H K)
      (List (ConcOut LL H K C)) :=
  choreoRealSysWith (malOf P A) u (PartyCorruption.ofAttack P A)
    (fun h => decide (h ∈ A.corrupt))
    (fun p => decide (p ∈ (A.toParties P s.idealKs).corrupt))
    (fun x => (s.varLab x).getD Label.bot)
    (fun p => ((s.guardVar p).bind s.varLab).getD Label.bot) s ρ

end RealSys

end CatCrypt.SecureSynthesis
