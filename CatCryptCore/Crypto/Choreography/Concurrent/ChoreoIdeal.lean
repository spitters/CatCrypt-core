/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Sync
public import CatCryptCore.Crypto.Choreography.Concurrent.Typing
public import CatCryptCore.Crypto.UCTransparentMulti

/-!
# The ideal semantics of a Viaduct choreography and its sequentialization

The ideal stepping rules of Acay, Gancher, Recto and Myers (CSF 2024, §IV-C and the appendix
figure "Ideal stepping rules"), with their concurrent lifting (rules S-Sequential, S-Delay and
S-If-Delay), on choreographies under a static attack.

Ideal statements `IStmt` are choreographies whose reads are expressions and whose bindings are
substituted into their scope, so that a statement steps only once its expressions are closed.
Each relabelling records whether it is an external action under the attack (`ext`: a
declassification from a secret to a public label, an endorsement from an untrusted to a trusted
label). The corruption of the paper (`corrupt(P)`) is the parameter `mal` of the semantics: a
statement of a malicious party steps internally, and every value it computes is the unit value
`u`; in particular a conditional decided at a malicious party takes the branch of `u`.

* A binding, a communication and a conditional step internally at their actor. The actor of a
  communication (`commActor`) is its sender, except that a communication from a malicious
  sender to a receiver that is not malicious is a receive at the receiver, of the value `u`.
* An input of a host that is not malicious consumes the first value of its input queue; an
  endorsement that is external consumes the first value of the party's queue of adversarial
  values. Both are internal steps of the process, as in the paper's rule P-Internal.
* An output of a host that is not malicious outputs its value to the environment; a
  declassification that is external outputs its value to the adversary.

A conditional with a continuation steps at its decider to a block `blk b s`, the chosen branch
`b` followed by `s`; the variables bound in `b` are local to it.

## Main definitions

* `IStmt`, `IStmt.subst`, `IStmt.parties`, `IStmt.head`: ideal statements, substitution of a
  value, the parties named and the party of the head statement.
* `commActor`: the party at which a communication steps under a corruption.
* `IStmt.ofC`: the ideal statement of a choreography under an attack.
* `IStmt.stepWithL cc r lv`: one step of the party `r`, concurrent (`cc = true`) or
  sequential, binding the leaked value `lv` at an external declassification when it is given;
  `IStmt.stepWith cc r` is its instance without a leaked value, an irreducible definition whose
  equation lemmas are the clauses of the rules.
* `IConf`, `IConf.stepWithL`, `IConf.stepWith`, `IConf.cstep`, `IConf.sstep`: configurations
  (residual, input queues of the hosts, adversarial values of the parties), their steps, their
  concurrent steps and their sequential step.
* `IEv`, `SEv`, `IOut`: the events of the concurrent and sequential systems and their outputs.
* `concIdealSysOf`, `seqIdealSysOf`, `concIdealSys`, `seqIdealSys`: the concurrent and
  sequential ideal choreographies as transparent transition systems, from a configuration and
  for a choreography under an attack (`malOf`, `idealInit`).
* `seqSim`: the simulator, a multi-call hybrid over the sequential system. It keeps a copy of
  the concurrent configuration, forwards inputs and adversarial values, does nothing on an
  internal step, and on an output step runs the sequential system until it outputs. Its copy
  absorbs the honest inputs (`IConf.addInp`), so it reads them and is not a simulator in the
  UC sense; the opaque variant is `seqSimW` (`SecureSynthesis/SeqIdealLow.lean`).
* `Confluence.Joinable`, `Confluence.Diamond`: joinability by internal steps and the diamond
  property of a step function.
* `SeqPath`, `SeqReady`, `NoOvertake`: a sequential run of internal steps ending in an output,
  the conclusion of Matching Outputs, and its premise from synchronization.

## Main results

* `IStmt.stepWith_subst`: a step commutes with the substitution of a value.
* `IStmt.cstep_diamond`, `IConf.cstep_diamond`: concurrent steps of distinct parties commute
  (Diamond for Statements and for Processes).
* `IStmt.sstep_cstep`, `IConf.sstep_cstep`: a sequential step is a concurrent step.
* `Confluence.strip`, `Confluence.join_internal`, `Confluence.join_matching`,
  `Confluence.join_output`: Internal Action and Matching Actions for joinable configurations,
  for every step function with the diamond property.
* `seqReady_of_noOvertake`: Matching Outputs (with Step Over and Delayed Step) from
  `NoOvertake`.
* `conc_ideal_realizes_seq_of_inv`, `conc_ideal_realizes_seq_of_noOvertake`: the concurrent
  ideal choreography realizes `seqSim` over the sequential one at distance `0`, under an
  invariant of the sequential choreography that gives `NoOvertake`. This is a realization
  behind a simulator that reads the honest inputs; the realization behind the opaque
  simulator `seqSimW`, as a core `RealizesSim`, is `conc_ideal_realizesSim_seqV`
  (`SecureSynthesis/CoreSimulator.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type}

/-! ### Substitution in expressions -/

mutual
/-- The expression `e` with the value `v` for the variable `x`. -/
def Expr.subst (x : Var) (v : LL.Val) : Expr LL → Expr LL
  | .var y => if y = x then .lit v else .var y
  | .lit w => .lit w
  | .op o args => .op o (Expr.substList x v args)

/-- The expressions `es` with the value `v` for the variable `x`. -/
def Expr.substList (x : Var) (v : LL.Val) : List (Expr LL) → List (Expr LL)
  | [] => []
  | e :: es => Expr.subst x v e :: Expr.substList x v es
end

mutual
/-- Substitution leaves an expression that does not read the variable unchanged. -/
theorem Expr.subst_of_not_mem (x : Var) (v : LL.Val) :
    (e : Expr LL) → x ∉ e.vars → e.subst x v = e
  | .var y, h => by
    simp only [Expr.vars, List.mem_singleton] at h
    simp [Expr.subst, Ne.symm h]
  | .lit _, _ => by simp [Expr.subst]
  | .op _ args, h => by
    simp only [Expr.subst]
    rw [Expr.substList_of_not_mem x v args (by simpa [Expr.vars] using h)]

/-- Substitution leaves expressions that do not read the variable unchanged. -/
theorem Expr.substList_of_not_mem (x : Var) (v : LL.Val) :
    (es : List (Expr LL)) → x ∉ Expr.varsList es → Expr.substList x v es = es
  | [], _ => by simp [Expr.substList]
  | e :: es, h => by
    simp only [Expr.varsList, List.mem_append, not_or] at h
    simp only [Expr.substList]
    rw [Expr.subst_of_not_mem x v e h.1, Expr.substList_of_not_mem x v es h.2]
end

mutual
/-- The variables read after a substitution are among those read before, except the
substituted one. -/
theorem Expr.vars_subst (x : Var) (v : LL.Val) :
    (e : Expr LL) → ∀ y ∈ (e.subst x v).vars, y ∈ e.vars ∧ y ≠ x
  | .var z, y, h => by
    by_cases hz : z = x
    · simp [Expr.subst, hz, Expr.vars] at h
    · simp only [Expr.subst, hz, ite_false, Expr.vars, List.mem_singleton] at h
      subst h
      exact ⟨by simp [Expr.vars], hz⟩
  | .lit _, y, h => by simp [Expr.subst, Expr.vars] at h
  | .op _ args, y, h => by
    simp only [Expr.subst, Expr.vars] at h ⊢
    exact Expr.varsList_subst x v args y h

/-- The variables read after a substitution are among those read before, except the
substituted one. -/
theorem Expr.varsList_subst (x : Var) (v : LL.Val) :
    (es : List (Expr LL)) → ∀ y ∈ Expr.varsList (Expr.substList x v es),
      y ∈ Expr.varsList es ∧ y ≠ x
  | [], y, h => by simp [Expr.substList, Expr.varsList] at h
  | e :: es, y, h => by
    simp only [Expr.substList, Expr.varsList, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Expr.vars_subst x v e y h).imp_left Or.inl
    · exact (Expr.varsList_subst x v es y h).imp_left Or.inr
end

/-- A closed expression is unchanged by substitution. -/
theorem Expr.subst_closed {x : Var} {v : LL.Val} {e : Expr LL} (h : e.vars = []) :
    e.subst x v = e :=
  Expr.subst_of_not_mem x v e (by simp [h])

/-- Substituting twice for the same variable: the second substitution does nothing. -/
theorem Expr.subst_subst_self (x : Var) (v w : LL.Val) (e : Expr LL) :
    (e.subst x w).subst x v = e.subst x w :=
  Expr.subst_of_not_mem x v _ fun h => (Expr.vars_subst x w e x h).2 rfl

mutual
/-- Substitutions for distinct variables commute. -/
theorem Expr.subst_comm {x y : Var} (hxy : x ≠ y) (v w : LL.Val) :
    (e : Expr LL) → (e.subst x v).subst y w = (e.subst y w).subst x v
  | .var z => by
    by_cases hx : z = x
    · subst hx
      simp [Expr.subst, hxy]
    · by_cases hy : z = y
      · subst hy
        simp [Expr.subst, hx]
      · simp [Expr.subst, hx, hy]
  | .lit _ => by simp [Expr.subst]
  | .op _ args => by
    simp only [Expr.subst]
    rw [Expr.substList_comm hxy v w args]

/-- Substitutions for distinct variables commute. -/
theorem Expr.substList_comm {x y : Var} (hxy : x ≠ y) (v w : LL.Val) :
    (es : List (Expr LL)) →
      Expr.substList y w (Expr.substList x v es) = Expr.substList x v (Expr.substList y w es)
  | [] => by simp [Expr.substList]
  | e :: es => by
    simp only [Expr.substList]
    rw [Expr.subst_comm hxy v w e, Expr.substList_comm hxy v w es]
end

/-! ### Ideal statements -/

/-- Ideal statements: choreographies whose reads are expressions, with a run-time block. -/
inductive IStmt (LL : LocalLang) (H K : Type) where
  /-- The empty statement. -/
  | skip
  /-- Party `p` binds `x` to the value of `e`. -/
  | letAt (p : Party H K) (x : Var) (e : Expr LL) (s : IStmt LL H K)
  /-- Party `p` sends the value of `e` to `q`, which binds it as `x`. -/
  | comm (p q : Party H K) (x : Var) (e : Expr LL) (s : IStmt LL H K)
  /-- Host `h` inputs `x`. -/
  | input (h : H) (x : Var) (s : IStmt LL H K)
  /-- Host `h` outputs the value of `e`. -/
  | output (h : H) (e : Expr LL) (s : IStmt LL H K)
  /-- Party `p` binds `x` to the value of `e` by a declassification or an endorsement, which is
  an external action when `ext` holds. -/
  | relabel (p : Party H K) (x : Var) (k : RelabelKind) (ext : Bool) (e : Expr LL)
      (s : IStmt LL H K)
  /-- Party `p` branches on the value of `e`; `s` follows either branch. -/
  | ite (p : Party H K) (e : Expr LL) (s₁ s₂ s : IStmt LL H K)
  /-- Run-time block: the branch `b`, whose bindings are local to it, followed by `s`. -/
  | blk (b s : IStmt LL H K)

/-- The actor of a communication from `p` to `q` under the corruption `mal`: the receiver when
only the sender is malicious, otherwise the sender. -/
def commActor (mal : Party H K → Bool) (p q : Party H K) : Party H K :=
  if mal p && !mal q then q else p

/-- The actor of a communication is its sender or its receiver. -/
theorem commActor_mem (mal : Party H K → Bool) (p q : Party H K) :
    commActor mal p q = p ∨ commActor mal p q = q := by
  unfold commActor
  split_ifs <;> simp

namespace IStmt

/-- The statement `s` with the value `v` for the free occurrences of `x`. -/
def subst (x : Var) (v : LL.Val) : IStmt LL H K → IStmt LL H K
  | .skip => .skip
  | .letAt p y e s => .letAt p y (e.subst x v) (if y = x then s else s.subst x v)
  | .comm p q y e s => .comm p q y (e.subst x v) (if y = x then s else s.subst x v)
  | .input h y s => .input h y (if y = x then s else s.subst x v)
  | .output h e s => .output h (e.subst x v) (s.subst x v)
  | .relabel p y k b e s => .relabel p y k b (e.subst x v) (if y = x then s else s.subst x v)
  | .ite p e s₁ s₂ s => .ite p (e.subst x v) (s₁.subst x v) (s₂.subst x v) (s.subst x v)
  | .blk b s => .blk (b.subst x v) (s.subst x v)

/-- The parties a statement names. -/
def parties : IStmt LL H K → List (Party H K)
  | .skip => []
  | .letAt p _ _ s => p :: s.parties
  | .comm p q _ _ s => p :: q :: s.parties
  | .input h _ s => .host h :: s.parties
  | .output h _ s => .host h :: s.parties
  | .relabel p _ _ _ _ s => p :: s.parties
  | .ite p _ s₁ s₂ s => p :: s₁.parties ++ s₂.parties ++ s.parties
  | .blk b s => b.parties ++ s.parties

/-- The size of a statement; every step decreases it. -/
def size : IStmt LL H K → ℕ
  | .skip => 1
  | .letAt _ _ _ s => s.size + 1
  | .comm _ _ _ _ s => s.size + 1
  | .input _ _ s => s.size + 1
  | .output _ _ s => s.size + 1
  | .relabel _ _ _ _ _ s => s.size + 1
  | .ite _ _ s₁ s₂ s => s₁.size + s₂.size + s.size + 1
  | .blk b s => b.size + s.size + 1

/-- The party of the head statement under the corruption `mal`, which the sequential semantics
steps; for a communication, its actor. -/
def head (mal : Party H K → Bool) : IStmt LL H K → Option (Party H K)
  | .skip => none
  | .letAt p _ _ _ => some p
  | .comm p q _ _ _ => some (commActor mal p q)
  | .input h _ _ => some (.host h)
  | .output h _ _ => some (.host h)
  | .relabel p _ _ _ _ _ => some p
  | .ite p _ _ _ _ => some p
  | .blk b s => if b.parties = [] then s.head mal else b.head mal

/-- Substituting a value for a variable does not change the parties of an ideal statement. -/
theorem parties_subst (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    (s.subst x v).parties = s.parties := by
  induction s <;> simp_all [subst, parties] <;> split_ifs <;> simp_all

/-- Substituting a value for a variable does not change the size of an ideal statement. -/
theorem size_subst (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    (s.subst x v).size = s.size := by
  induction s <;> simp_all [subst, size] <;> split_ifs <;> simp_all

/-- Substituting a value for a variable does not change the party of the head statement. -/
theorem head_subst (mal : Party H K → Bool) (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    (s.subst x v).head mal = s.head mal := by
  induction s <;> simp_all [subst, head, parties_subst]

/-- Substituting twice for the same variable: the second substitution does nothing. -/
theorem subst_subst_self (x : Var) (v w : LL.Val) (s : IStmt LL H K) :
    (s.subst x w).subst x v = s.subst x w := by
  induction s <;> simp only [subst, Expr.subst_subst_self] <;> (try split_ifs) <;>
    simp_all

/-- Substitutions for distinct variables commute. -/
theorem subst_comm {x y : Var} (hxy : x ≠ y) (v w : LL.Val) (s : IStmt LL H K) :
    (s.subst x v).subst y w = (s.subst y w).subst x v := by
  induction s <;> simp only [subst, Expr.subst_comm hxy] <;> (try split_ifs) <;>
    simp_all

end IStmt

/-! ### The ideal statement of a choreography -/

/-- Whether a relabelling of a value of label `ly` to the label `l` is an external action under
the attack `A`: a declassification from a secret to a public label, or an endorsement from an
untrusted to a trusted label. -/
def relabelExt [DecidableEq H] (A : Attack H) : RelabelKind → Label H → Label H → Bool
  | .declassify, ly, l => !Label.isPublicB A ly && Label.isPublicB A l
  | .endorse, ly, l => Label.isUntrustedB A ly && !Label.isUntrustedB A l

/-- The ideal statement of a choreography under the attack `A`, the variables having the labels
`lam`: reads become expressions, a communication reads the variable at the sender, and each
relabelling records whether it is external. -/
def IStmt.ofC [DecidableEq H] (A : Attack H) : CStmt LL H K C → (Var → Label H) → IStmt LL H K
  | .skip, _ => .skip
  | .letAt p x l e s, lam => .letAt p x e (IStmt.ofC A s (Function.update lam x l))
  | .comm x l p q _ s, lam => .comm p q x (.var x) (IStmt.ofC A s (Function.update lam x l))
  | .input x l h s, lam => .input h x (IStmt.ofC A s (Function.update lam x l))
  | .output x h s, lam => .output h (.var x) (IStmt.ofC A s lam)
  | .relabel p x l k y s, lam =>
      .relabel p x k (relabelExt A k (lam y) l) (.var y)
        (IStmt.ofC A s (Function.update lam x l))
  | .ite p x s₁ s₂ s, lam =>
      .ite p (.var x) (IStmt.ofC A s₁ lam) (IStmt.ofC A s₂ lam) (IStmt.ofC A s lam)

/-! ### Steps -/

/-- The outputs of the ideal semantics: an output to the environment at a host, and the leak of
a declassified value to the adversary. -/
inductive IOut (LL : LocalLang) (H K : Type) where
  | out (h : H) (v : LL.Val)
  | leak (p : Party H K) (x : Var) (v : LL.Val)

/-- The result of a step of one party: the new statement, the party's input queue and queue of
adversarial values, and the output. -/
abbrev IRes (LL : LocalLang) (H K : Type) : Type :=
  IStmt LL H K × List LL.Val × List LL.Val × Option (IOut LL H K)

/-- A step under a statement: concurrent stepping only (rule S-Delay). -/
def idelay (cc : Bool) (f : IStmt LL H K → IStmt LL H K) (o : Option (IRes LL H K)) :
    Option (IRes LL H K) :=
  if cc then o.map fun y => (f y.1, y.2) else none

section Step

variable (mal : Party H K → Bool) (u : LL.Val)

/-- The value of the expression `e` at the party `p`: the unit value `u` at a malicious party;
at any other party none until `e` is closed, and then the value of `e`, the unit value when it
fails. -/
def valAt (p : Party H K) (e : Expr LL) : Option LL.Val :=
  if mal p then some u
  else if e.vars = [] then some ((e.eval fun _ => none).getD u) else none

/-- The branch a guard value selects: the first branch for `true`. -/
def guardB (v : LL.Val) : Bool := (LL.toBool v).getD false

variable [DecidableEq H] [DecidableEq K]

/-- One step of the party `r` from the statement, `r` holding the input queue `iq` and the queue
of adversarial values `aq`; an external declassification binds the leaked value `lv` when it is
given, and the declassified value otherwise. Concurrent stepping (`cc = true`) passes over the
statements that do not name `r` (rules S-Delay and S-If-Delay); sequential stepping steps the
head statement only. -/
def IStmt.stepWithL (cc : Bool) (r : Party H K) (lv : Option LL.Val) (iq aq : List LL.Val) :
    IStmt LL H K → Option (IRes LL H K)
  | .skip => none
  | .letAt p x e s =>
      if r = p then (valAt mal u p e).map fun v => (s.subst x v, iq, aq, none)
      else idelay cc (.letAt p x e) (IStmt.stepWithL cc r lv iq aq s)
  | .comm p q x e s =>
      if r = commActor mal p q then (valAt mal u p e).map fun v => (s.subst x v, iq, aq, none)
      else if r = p ∨ r = q then none
      else idelay cc (.comm p q x e) (IStmt.stepWithL cc r lv iq aq s)
  | .input h x s =>
      if r = .host h then
        if mal r then some (s.subst x u, iq, aq, none)
        else match iq with
          | [] => none
          | v :: vs => some (s.subst x v, vs, aq, none)
      else idelay cc (.input h x) (IStmt.stepWithL cc r lv iq aq s)
  | .output h e s =>
      if r = .host h then
        (valAt mal u r e).map fun v => (s, iq, aq, if mal r then none else some (.out h v))
      else idelay cc (.output h e) (IStmt.stepWithL cc r lv iq aq s)
  | .relabel p x k b e s =>
      if r = p then
        (valAt mal u p e).bind fun v =>
          if mal p || !b then some (s.subst x v, iq, aq, none)
          else match k with
            | .declassify => some (s.subst x (lv.getD v), iq, aq, some (.leak p x v))
            | .endorse => match aq with
              | [] => none
              | w :: ws => some (s.subst x w, iq, ws, none)
      else idelay cc (.relabel p x k b e) (IStmt.stepWithL cc r lv iq aq s)
  | .ite p e s₁ s₂ s =>
      if r = p then
        (valAt mal u p e).map fun v =>
          (.blk (if guardB v then s₁ else s₂) s, iq, aq, none)
      else if r ∈ s₁.parties ++ s₂.parties then none
      else idelay cc (.ite p e s₁ s₂) (IStmt.stepWithL cc r lv iq aq s)
  | .blk b s =>
      if r ∈ b.parties then
        (IStmt.stepWithL cc r lv iq aq b).map fun y => (.blk y.1 s, y.2)
      else if cc || b.parties = [] then
        (IStmt.stepWithL cc r lv iq aq s).map fun y => (.blk b y.1, y.2)
      else none

/-- One step of the party `r` from the statement: `stepWithL` without a leaked value, so that
an external declassification binds the declassified value. -/
def IStmt.stepWith (cc : Bool) (r : Party H K) (iq aq : List LL.Val) :
    IStmt LL H K → Option (IRes LL H K) :=
  IStmt.stepWithL mal u cc r none iq aq

/-- Equation lemma of `IStmt.stepWith` at `skip`. -/
theorem IStmt.stepWith_skip (cc : Bool) (r : Party H K) (iq aq : List LL.Val) :
    IStmt.stepWith mal u cc r iq aq .skip = none := rfl

/-- Equation lemma of `IStmt.stepWith` at `letAt`. -/
theorem IStmt.stepWith_letAt (cc : Bool) (r : Party H K) (iq aq : List LL.Val) (p : Party H K)
    (x : Var) (e : Expr LL) (s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.letAt p x e s) =
      if r = p then (valAt mal u p e).map fun v => (s.subst x v, iq, aq, none)
      else idelay cc (.letAt p x e) (IStmt.stepWith mal u cc r iq aq s) := rfl

/-- Equation lemma of `IStmt.stepWith` at `comm`. -/
theorem IStmt.stepWith_comm (cc : Bool) (r : Party H K) (iq aq : List LL.Val) (p q : Party H K)
    (x : Var) (e : Expr LL) (s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.comm p q x e s) =
      if r = commActor mal p q then (valAt mal u p e).map fun v => (s.subst x v, iq, aq, none)
      else if r = p ∨ r = q then none
      else idelay cc (.comm p q x e) (IStmt.stepWith mal u cc r iq aq s) := rfl

/-- Equation lemma of `IStmt.stepWith` at `input`. -/
theorem IStmt.stepWith_input (cc : Bool) (r : Party H K) (iq aq : List LL.Val) (h : H)
    (x : Var) (s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.input h x s) =
      if r = .host h then
        if mal r then some (s.subst x u, iq, aq, none)
        else match iq with
          | [] => none
          | v :: vs => some (s.subst x v, vs, aq, none)
      else idelay cc (.input h x) (IStmt.stepWith mal u cc r iq aq s) := rfl

/-- Equation lemma of `IStmt.stepWith` at `output`. -/
theorem IStmt.stepWith_output (cc : Bool) (r : Party H K) (iq aq : List LL.Val) (h : H)
    (e : Expr LL) (s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.output h e s) =
      if r = .host h then
        (valAt mal u r e).map fun v => (s, iq, aq, if mal r then none else some (.out h v))
      else idelay cc (.output h e) (IStmt.stepWith mal u cc r iq aq s) := rfl

/-- Equation lemma of `IStmt.stepWith` at `relabel`. -/
theorem IStmt.stepWith_relabel (cc : Bool) (r : Party H K) (iq aq : List LL.Val)
    (p : Party H K) (x : Var) (k : RelabelKind) (b : Bool) (e : Expr LL) (s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.relabel p x k b e s) =
      if r = p then
        (valAt mal u p e).bind fun v =>
          if mal p || !b then some (s.subst x v, iq, aq, none)
          else match k with
            | .declassify => some (s.subst x v, iq, aq, some (.leak p x v))
            | .endorse => match aq with
              | [] => none
              | w :: ws => some (s.subst x w, iq, ws, none)
      else idelay cc (.relabel p x k b e) (IStmt.stepWith mal u cc r iq aq s) := rfl

/-- Equation lemma of `IStmt.stepWith` at `ite`. -/
theorem IStmt.stepWith_ite (cc : Bool) (r : Party H K) (iq aq : List LL.Val) (p : Party H K)
    (e : Expr LL) (s₁ s₂ s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.ite p e s₁ s₂ s) =
      if r = p then
        (valAt mal u p e).map fun v =>
          (.blk (if guardB v then s₁ else s₂) s, iq, aq, none)
      else if r ∈ s₁.parties ++ s₂.parties then none
      else idelay cc (.ite p e s₁ s₂) (IStmt.stepWith mal u cc r iq aq s) := rfl

/-- Equation lemma of `IStmt.stepWith` at `blk`. -/
theorem IStmt.stepWith_blk (cc : Bool) (r : Party H K) (iq aq : List LL.Val)
    (b s : IStmt LL H K) :
    IStmt.stepWith mal u cc r iq aq (.blk b s) =
      if r ∈ b.parties then
        (IStmt.stepWith mal u cc r iq aq b).map fun y => (.blk y.1 s, y.2)
      else if cc || b.parties = [] then
        (IStmt.stepWith mal u cc r iq aq s).map fun y => (.blk b y.1, y.2)
      else none := rfl

/-- Unfolding lemma of `IStmt.stepWith`. -/
theorem IStmt.stepWith_def (cc : Bool) (r : Party H K) (iq aq : List LL.Val) :
    IStmt.stepWith mal u cc r iq aq = IStmt.stepWithL mal u cc r none iq aq := rfl

attribute [irreducible] IStmt.stepWith

attribute [eqns IStmt.stepWith_skip IStmt.stepWith_letAt IStmt.stepWith_comm
  IStmt.stepWith_input IStmt.stepWith_output IStmt.stepWith_relabel IStmt.stepWith_ite
  IStmt.stepWith_blk] IStmt.stepWith

end Step

section StepProps

variable (mal : Party H K → Bool) (u : LL.Val) [DecidableEq H] [DecidableEq K]

omit [DecidableEq H] [DecidableEq K] in
/-- An expression with a value at a party that is not malicious is closed. -/
theorem valAt_closed {p : Party H K} {e : Expr LL} {w : LL.Val}
    (h : valAt mal u p e = some w) (hm : mal p = false) : e.vars = [] := by
  by_contra hne
  simp [valAt, hne, hm] at h

omit [DecidableEq H] [DecidableEq K] in
/-- An expression with a value at a party keeps that value after substituting a value for a
variable. -/
theorem valAt_subst {p : Party H K} {e : Expr LL} {w : LL.Val} (x : Var) (v : LL.Val)
    (h : valAt mal u p e = some w) : valAt mal u p (e.subst x v) = some w := by
  cases hm : mal p
  · rw [Expr.subst_closed (valAt_closed mal u h hm)]
    exact h
  · simpa [valAt, hm] using h

omit [DecidableEq H] [DecidableEq K] in
/-- A delayed step that yields a result comes from a result of the inner step, with the statement
rebuilt by `f`, and concurrent stepping is enabled. -/
theorem idelay_eq_some {cc : Bool} {f : IStmt LL H K → IStmt LL H K} {o : Option (IRes LL H K)}
    {y : IRes LL H K} (h : idelay cc f o = some y) :
    cc = true ∧ ∃ z, o = some z ∧ y = (f z.1, z.2) := by
  cases cc
  · simp [idelay] at h
  · simp only [idelay, ↓reduceIte] at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, z, hz, rfl⟩

omit [DecidableEq H] [DecidableEq K] in
/-- Substituting under a binder of `y` and then for `y`: the two substitutions commute. -/
theorem IStmt.subst_binder (x y : Var) (v w : LL.Val) (t : IStmt LL H K) :
    (if y = x then t else t.subst x v).subst y w = (t.subst y w).subst x v := by
  split_ifs with h
  · subst h
    exact (IStmt.subst_subst_self y v w t).symm
  · exact IStmt.subst_comm (Ne.symm h) v w t

/-- A step commutes with the substitution of a value. -/
theorem IStmt.stepWith_subst {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s : IStmt LL H K} {y : IRes LL H K} (x : Var) (v : LL.Val)
    (h : IStmt.stepWith mal u cc r iq aq s = some y) :
    IStmt.stepWith mal u cc r iq aq (s.subst x v) = some (y.1.subst x v, y.2) := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p z e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [valAt_subst mal u x v hw, IStmt.subst_binder]
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      by_cases hzx : z = x <;> simp [idelay, hzx, hz, ih hz, IStmt.subst]
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWith, IStmt.subst, ite_eq_left hr] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [valAt_subst mal u x v hw, IStmt.subst_binder]
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.stepWith, hr, hq] at h
      · simp only [IStmt.stepWith, IStmt.subst, hr, hq, ↓reduceIte] at h ⊢
        obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
        by_cases hzx : z = x <;> simp [idelay, hzx, hz, ih hz, IStmt.subst]
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      by_cases hm : mal (.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        simp [IStmt.subst_binder]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases iq with
        | nil => simp at h
        | cons w ws =>
          simp only [Option.some.injEq] at h ⊢
          subst h
          simp [IStmt.subst_binder]
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      by_cases hzx : z = x <;> simp [idelay, hzx, hz, ih hz, IStmt.subst]
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [valAt_subst mal u x v hw]
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      simp [idelay, ih hz, IStmt.subst]
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, h'⟩ := Option.bind_eq_some_iff.mp h
      rw [valAt_subst mal u x v hw]
      simp only [Option.bind_some]
      by_cases hb : (mal p || !b) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h' ⊢
        subst h'
        simp [IStmt.subst_binder]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        cases k with
        | declassify =>
          simp only [Option.some.injEq] at h' ⊢
          subst h'
          simp [IStmt.subst_binder]
        | endorse =>
          cases aq with
          | nil => simp at h'
          | cons w ws =>
            simp only [Option.some.injEq] at h' ⊢
            subst h'
            simp [IStmt.subst_binder]
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      by_cases hzx : z = x <;> simp [idelay, hzx, hz, ih hz, IStmt.subst]
  | ite p e s₁ s₂ t ih₁ ih₂ ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, IStmt.subst, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [valAt_subst mal u x v hw, Option.map_some]
      split_ifs <;> rfl
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hm] at h
      · simp only [IStmt.stepWith, IStmt.subst, IStmt.parties_subst, hr, hm, ↓reduceIte] at h ⊢
        obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
        simp [idelay, ih hz, IStmt.subst]
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, IStmt.subst, IStmt.parties_subst, hb, ↓reduceIte] at h ⊢
      obtain ⟨z', hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ihb hz, IStmt.subst]
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.stepWith, IStmt.subst, IStmt.parties_subst, hb, hc, ↓reduceIte] at h ⊢
        obtain ⟨z', hz, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [iht hz, IStmt.subst]
      · simp [IStmt.stepWith, hb, hc] at h

/-- A party that steps is named by the statement. -/
theorem IStmt.mem_parties_of_stepWith {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s : IStmt LL H K} {y : IRes LL H K} (h : IStmt.stepWith mal u cc r iq aq s = some y) :
    r ∈ s.parties := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p _ _ t ih =>
    by_cases h1 : r = p
    · simp [IStmt.parties, h1]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z, hz, -⟩ := idelay_eq_some h
      simp [IStmt.parties, ih hz]
  | comm p q _ _ t ih =>
    by_cases h1 : r = commActor mal p q
    · rcases commActor_mem mal p q with h2 | h2 <;> simp [IStmt.parties, h1, h2]
    · by_cases h2 : r = p ∨ r = q
      · rcases h2 with h2 | h2 <;> simp [IStmt.parties, h2]
      · simp only [IStmt.stepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z, hz, -⟩ := idelay_eq_some h
        simp [IStmt.parties, ih hz]
  | input h₀ _ t ih =>
    by_cases h1 : r = .host h₀
    · simp [IStmt.parties, h1]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z, hz, -⟩ := idelay_eq_some h
      simp [IStmt.parties, ih hz]
  | output h₀ _ t ih =>
    by_cases h1 : r = .host h₀
    · simp [IStmt.parties, h1]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z, hz, -⟩ := idelay_eq_some h
      simp [IStmt.parties, ih hz]
  | relabel p _ _ _ _ t ih =>
    by_cases h1 : r = p
    · simp [IStmt.parties, h1]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z, hz, -⟩ := idelay_eq_some h
      simp [IStmt.parties, ih hz]
  | ite p _ s₁ s₂ t _ _ ih =>
    by_cases h1 : r = p
    · simp [IStmt.parties, h1]
    · by_cases h2 : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, h1, h2] at h
      · simp only [IStmt.stepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z, hz, -⟩ := idelay_eq_some h
        simp [IStmt.parties, ih hz]
  | blk b t _ iht =>
    by_cases hb : r ∈ b.parties
    · simp [IStmt.parties, hb]
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.stepWith, hb, hc, ↓reduceIte] at h
        obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp h
        simp [IStmt.parties, iht hz]
      · simp [IStmt.stepWith, hb, hc] at h

/-- A step does not add parties to the statement. -/
theorem IStmt.stepWith_parties {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s : IStmt LL H K} {y : IRes LL H K} (h : IStmt.stepWith mal u cc r iq aq s = some y) :
    ∀ x ∈ y.1.parties, x ∈ s.parties := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p z e t ih =>
    by_cases h1 : r = p
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      simp_all [IStmt.parties, IStmt.parties_subst]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      intro x hx
      simp only [IStmt.parties, List.mem_cons] at hx ⊢
      exact hx.imp_right (ih hz x)
  | comm p q z e t ih =>
    by_cases h1 : r = commActor mal p q
    · simp only [IStmt.stepWith, ite_eq_left h1] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      simp_all [IStmt.parties, IStmt.parties_subst]
    · by_cases h2 : r = p ∨ r = q
      · simp [IStmt.stepWith, h1, h2] at h
      · simp only [IStmt.stepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
        intro x hx
        simp only [IStmt.parties, List.mem_cons] at hx ⊢
        rcases hx with hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (ih hz x hx))
  | input h₀ z t ih =>
    by_cases h1 : r = .host h₀
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      intro x hx
      split_ifs at h
      · cases h
        simp_all [IStmt.parties, IStmt.parties_subst]
      · split at h
        · cases h
        · cases h
          simp_all [IStmt.parties, IStmt.parties_subst]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      intro x hx
      simp only [IStmt.parties, List.mem_cons] at hx ⊢
      exact hx.imp_right (ih hz x)
  | output h₀ e t ih =>
    by_cases h1 : r = .host h₀
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      simp_all [IStmt.parties]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      intro x hx
      simp only [IStmt.parties, List.mem_cons] at hx ⊢
      exact hx.imp_right (ih hz x)
  | relabel p z k b e t ih =>
    by_cases h1 : r = p
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      intro x hx
      have hy : y.1.parties = t.parties := by
        by_cases hb : (mal p || !b) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at h'
          subst h'
          simp [IStmt.parties_subst]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h'
          cases k with
          | declassify =>
            simp only [Option.some.injEq] at h'
            subst h'
            simp [IStmt.parties_subst]
          | endorse =>
            cases aq with
            | nil => simp at h'
            | cons w ws =>
              simp only [Option.some.injEq] at h'
              subst h'
              simp [IStmt.parties_subst]
      rw [hy] at hx
      simp [IStmt.parties, hx]
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      intro x hx
      simp only [IStmt.parties, List.mem_cons] at hx ⊢
      exact hx.imp_right (ih hz x)
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases h1 : r = p
    · simp only [IStmt.stepWith, h1, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      simp only [IStmt.parties, List.mem_append, List.mem_cons] at hx ⊢
      split_ifs at hx <;> tauto
    · by_cases h2 : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, h1, h2] at h
      · simp only [IStmt.stepWith, h1, h2, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
        intro x hx
        have := ih hz x
        simp only [IStmt.parties, List.mem_append, List.mem_cons] at hx this ⊢
        tauto
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      have := ihb hz x
      simp only [IStmt.parties, List.mem_append] at hx this ⊢
      tauto
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.stepWith, hb, hc, ↓reduceIte] at h
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        intro x hx
        have := iht hz x
        simp only [IStmt.parties, List.mem_append] at hx this ⊢
        tauto
      · simp [IStmt.stepWith, hb, hc] at h

/-- **Diamond for Statements.** Concurrent steps of distinct parties, each with its own queues,
commute and keep their results. -/
theorem IStmt.cstep_diamond {r r' : Party H K} (hne : r ≠ r') {iq aq iq' aq' : List LL.Val}
    {s : IStmt LL H K} {y y' : IRes LL H K}
    (h₁ : IStmt.stepWith mal u true r iq aq s = some y)
    (h₂ : IStmt.stepWith mal u true r' iq' aq' s = some y') :
    ∃ s'', IStmt.stepWith mal u true r' iq' aq' y.1 = some (s'', y'.2) ∧
      IStmt.stepWith mal u true r iq aq y'.1 = some (s'', y.2) := by
  have hne' : r' ≠ r := Ne.symm hne
  induction s generalizing iq aq iq' aq' y y' with
  | skip => simp [IStmt.stepWith] at h₁
  | letAt p z e t ih =>
    by_cases hr : r = p
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₂
      exact ⟨z'.1.subst z w, IStmt.stepWith_subst mal u z w hz, by simp [IStmt.stepWith, hw]⟩
    by_cases hr' : r' = p
    · subst hr'
      simp only [IStmt.stepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₁
      exact ⟨z'.1.subst z w, by simp [IStmt.stepWith, hw], IStmt.stepWith_subst mal u z w hz⟩
    simp only [IStmt.stepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := idelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := idelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.letAt p z e s₃, by simp [IStmt.stepWith, hr', idelay, e₁],
      by simp [IStmt.stepWith, hr, idelay, e₂]⟩
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · have hra : r' ≠ commActor mal p q := hr ▸ hne'
      by_cases hq : r' = p ∨ r' = q
      · simp [IStmt.stepWith, hra, hq] at h₂
      simp only [IStmt.stepWith, ite_eq_left hr, hra, hq, ite_false] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₂
      exact ⟨z'.1.subst z w, IStmt.stepWith_subst mal u z w hz, by simp [IStmt.stepWith, hr, hw]⟩
    by_cases hr' : r' = commActor mal p q
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.stepWith, hr, hq] at h₁
      simp only [IStmt.stepWith, ite_eq_left hr', hr, hq, ite_false] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₁
      exact ⟨z'.1.subst z w, by simp [IStmt.stepWith, hr', hw], IStmt.stepWith_subst mal u z w hz⟩
    by_cases hq : r = p ∨ r = q
    · simp [IStmt.stepWith, hr, hq] at h₁
    by_cases hq' : r' = p ∨ r' = q
    · simp [IStmt.stepWith, hr', hq'] at h₂
    simp only [IStmt.stepWith, hr, hr', hq, hq', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := idelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := idelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.comm p q z e s₃, by simp [IStmt.stepWith, hr', hq', idelay, e₁],
      by simp [IStmt.stepWith, hr, hq, idelay, e₂]⟩
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₂
      by_cases hm : mal (Party.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h₁
        subst h₁
        exact ⟨z'.1.subst z u, IStmt.stepWith_subst mal u z u hz, by simp [IStmt.stepWith, hm]⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h₁
        cases iq with
        | nil => simp at h₁
        | cons w ws =>
          simp only [Option.some.injEq] at h₁
          subst h₁
          exact ⟨z'.1.subst z w, IStmt.stepWith_subst mal u z w hz, by simp [IStmt.stepWith, hm]⟩
    by_cases hr' : r' = .host h₀
    · subst hr'
      simp only [IStmt.stepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₁
      by_cases hm : mal (Party.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h₂
        subst h₂
        exact ⟨z'.1.subst z u, by simp [IStmt.stepWith, hm], IStmt.stepWith_subst mal u z u hz⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h₂
        cases iq' with
        | nil => simp at h₂
        | cons w ws =>
          simp only [Option.some.injEq] at h₂
          subst h₂
          exact ⟨z'.1.subst z w, by simp [IStmt.stepWith, hm], IStmt.stepWith_subst mal u z w hz⟩
    simp only [IStmt.stepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := idelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := idelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.input h₀ z s₃, by simp [IStmt.stepWith, hr', idelay, e₁],
      by simp [IStmt.stepWith, hr, idelay, e₂]⟩
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₂
      exact ⟨z'.1, hz, by simp [IStmt.stepWith, hw]⟩
    by_cases hr' : r' = .host h₀
    · subst hr'
      simp only [IStmt.stepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₁
      exact ⟨z'.1, by simp [IStmt.stepWith, hw], hz⟩
    simp only [IStmt.stepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := idelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := idelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.output h₀ e s₃, by simp [IStmt.stepWith, hr', idelay, e₁],
      by simp [IStmt.stepWith, hr, idelay, e₂]⟩
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte, hne'] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₂
      obtain ⟨w, hw, h'⟩ := Option.bind_eq_some_iff.mp h₁
      by_cases hb : (mal r || !b) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h'
        subst h'
        exact ⟨z'.1.subst z w, IStmt.stepWith_subst mal u z w hz,
          by simp [IStmt.stepWith, hw, hb]⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h'
        cases k with
        | declassify =>
          simp only [Option.some.injEq] at h'
          subst h'
          exact ⟨z'.1.subst z w, IStmt.stepWith_subst mal u z w hz,
            by simp [IStmt.stepWith, hw, hb]⟩
        | endorse =>
          cases aq with
          | nil => simp at h'
          | cons w' ws =>
            simp only [Option.some.injEq] at h'
            subst h'
            exact ⟨z'.1.subst z w', IStmt.stepWith_subst mal u z w' hz,
              by simp [IStmt.stepWith, hw, hb]⟩
    by_cases hr' : r' = p
    · subst hr'
      simp only [IStmt.stepWith, ↓reduceIte, hne] at h₁ h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₁
      obtain ⟨w, hw, h'⟩ := Option.bind_eq_some_iff.mp h₂
      by_cases hb : (mal r' || !b) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h'
        subst h'
        exact ⟨z'.1.subst z w, by simp [IStmt.stepWith, hw, hb],
          IStmt.stepWith_subst mal u z w hz⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h'
        cases k with
        | declassify =>
          simp only [Option.some.injEq] at h'
          subst h'
          exact ⟨z'.1.subst z w, by simp [IStmt.stepWith, hw, hb],
            IStmt.stepWith_subst mal u z w hz⟩
        | endorse =>
          cases aq' with
          | nil => simp at h'
          | cons w' ws =>
            simp only [Option.some.injEq] at h'
            subst h'
            exact ⟨z'.1.subst z w', by simp [IStmt.stepWith, hw, hb],
              IStmt.stepWith_subst mal u z w' hz⟩
    simp only [IStmt.stepWith, hr, hr', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := idelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := idelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.relabel p z k b e s₃, by simp [IStmt.stepWith, hr', idelay, e₁],
      by simp [IStmt.stepWith, hr, idelay, e₂]⟩
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases hr : r = p
    · subst hr
      by_cases hm : r' ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hne', hm] at h₂
      simp only [IStmt.stepWith, ↓reduceIte, hne', hm] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₂
      simp only [List.mem_append, not_or] at hm
      refine ⟨.blk (if guardB w then s₁ else s₂) z'.1, ?_, by simp [IStmt.stepWith, hw]⟩
      split_ifs <;> simp [IStmt.stepWith, hm, hz]
    by_cases hr' : r' = p
    · subst hr'
      by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hne, hm] at h₁
      simp only [IStmt.stepWith, ↓reduceIte, hne, hm] at h₁ h₂
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h₁
      simp only [List.mem_append, not_or] at hm
      refine ⟨.blk (if guardB w then s₁ else s₂) z'.1, by simp [IStmt.stepWith, hw], ?_⟩
      split_ifs <;> simp [IStmt.stepWith, hm, hz]
    by_cases hm : r ∈ s₁.parties ++ s₂.parties
    · simp [IStmt.stepWith, hr, hm] at h₁
    by_cases hm' : r' ∈ s₁.parties ++ s₂.parties
    · simp [IStmt.stepWith, hr', hm'] at h₂
    simp only [IStmt.stepWith, hr, hr', hm, hm', ↓reduceIte] at h₁ h₂
    obtain ⟨-, z₁, hz₁, rfl⟩ := idelay_eq_some h₁
    obtain ⟨-, z₂, hz₂, rfl⟩ := idelay_eq_some h₂
    obtain ⟨s₃, e₁, e₂⟩ := ih hz₁ hz₂
    exact ⟨.ite p e s₁ s₂ s₃, by simp [IStmt.stepWith, hr', hm', idelay, e₁],
      by simp [IStmt.stepWith, hr, hm, idelay, e₂]⟩
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties <;> by_cases hb' : r' ∈ b.parties
    · simp only [IStmt.stepWith, hb, hb', ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨s₃, e₁, e₂⟩ := ihb hz₁ hz₂
      have m₁ := IStmt.mem_parties_of_stepWith mal u e₁
      have m₂ := IStmt.mem_parties_of_stepWith mal u e₂
      exact ⟨.blk s₃ t, by simp [IStmt.stepWith, m₁, e₁], by simp [IStmt.stepWith, m₂, e₂]⟩
    · simp only [IStmt.stepWith, hb, hb', Bool.true_or, ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have m : r' ∉ z₁.1.parties := fun hm => hb' (IStmt.stepWith_parties mal u hz₁ _ hm)
      exact ⟨.blk z₁.1 z₂.1, by simp [IStmt.stepWith, m, hz₂], by simp [IStmt.stepWith, hb, hz₁]⟩
    · simp only [IStmt.stepWith, hb, hb', Bool.true_or, ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have m : r ∉ z₂.1.parties := fun hm => hb (IStmt.stepWith_parties mal u hz₂ _ hm)
      exact ⟨.blk z₂.1 z₁.1, by simp [IStmt.stepWith, hb', hz₂], by simp [IStmt.stepWith, m, hz₁]⟩
    · simp only [IStmt.stepWith, hb, hb', Bool.true_or, ↓reduceIte] at h₁ h₂
      obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨z₂, hz₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨s₃, e₁, e₂⟩ := iht hz₁ hz₂
      exact ⟨.blk b s₃, by simp [IStmt.stepWith, hb', e₁], by simp [IStmt.stepWith, hb, e₂]⟩

/-- Values appended to the queues of a party do not change its step, which leaves them in the
queues. -/
theorem IStmt.stepWith_append {cc : Bool} {r : Party H K} {iq aq w₁ w₂ : List LL.Val}
    {s : IStmt LL H K} {y : IRes LL H K}
    (h : IStmt.stepWith mal u cc r iq aq s = some y) :
    IStmt.stepWith mal u cc r (iq ++ w₁) (aq ++ w₂) s =
      some (y.1, y.2.1 ++ w₁, y.2.2.1 ++ w₂, y.2.2.2) := by
  induction s generalizing y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p z e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [hw]
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      simp [idelay, ih hz]
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWith, ite_eq_left hr] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [hw]
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.stepWith, hr, hq] at h
      · simp only [IStmt.stepWith, hr, hq, ↓reduceIte] at h ⊢
        obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
        simp [idelay, ih hz]
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      by_cases hm : mal (.host h₀) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        rfl
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases iq with
        | nil => simp at h
        | cons w ws =>
          simp only [Option.some.injEq, List.cons_append] at h ⊢
          subst h
          rfl
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      simp [idelay, ih hz]
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [hw]
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      simp [idelay, ih hz]
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, h'⟩ := Option.bind_eq_some_iff.mp h
      rw [hw]
      simp only [Option.bind_some]
      by_cases hb : (mal p || !b) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h' ⊢
        subst h'
        rfl
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        cases k with
        | declassify =>
          simp only [Option.some.injEq] at h' ⊢
          subst h'
          rfl
        | endorse =>
          cases aq with
          | nil => simp at h'
          | cons w' ws =>
            simp only [Option.some.injEq, List.cons_append] at h' ⊢
            subst h'
            rfl
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
      simp [idelay, ih hz]
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [hw]
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hm] at h
      · simp only [IStmt.stepWith, hr, hm, ↓reduceIte] at h ⊢
        obtain ⟨rfl, z', hz, rfl⟩ := idelay_eq_some h
        simp [idelay, ih hz]
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h ⊢
      obtain ⟨z', hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ihb hz]
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.stepWith, hb, hc, ↓reduceIte] at h ⊢
        obtain ⟨z', hz, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [iht hz]
      · simp [IStmt.stepWith, hb, hc] at h

/-- A sequential step is a concurrent step (rule S-Sequential). -/
theorem IStmt.sstep_cstep {r : Party H K} {iq aq : List LL.Val} {s : IStmt LL H K}
    {y : IRes LL H K} (h : IStmt.stepWith mal u false r iq aq s = some y) :
    IStmt.stepWith mal u true r iq aq s = some y := by
  induction s generalizing iq aq y with
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h ⊢
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ihb hz]
    · by_cases hc : b.parties = []
      · simp only [IStmt.stepWith, hc, Bool.false_or, decide_true, ↓reduceIte] at h ⊢
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [iht hz]
      · simp [IStmt.stepWith, hb, hc] at h
  | skip => simp [IStmt.stepWith] at h
  | _ =>
    simp only [IStmt.stepWith, idelay] at h ⊢
    split_ifs at h ⊢
    all_goals first | exact h | contradiction

/-- A sequential step is a step of the head party. -/
theorem IStmt.head_of_sstep {r : Party H K} {iq aq : List LL.Val} {s : IStmt LL H K}
    {y : IRes LL H K} (h : IStmt.stepWith mal u false r iq aq s = some y) :
    s.head mal = some r := by
  induction s generalizing iq aq y with
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp h
      have hne : b.parties ≠ [] := fun h' => by simp [h'] at hb
      simp [IStmt.head, hne, ihb hz]
    · by_cases hc : b.parties = []
      · simp only [IStmt.stepWith, hc, Bool.false_or, decide_true, ↓reduceIte] at h
        obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp h
        simp [IStmt.head, hc, iht hz]
      · simp [IStmt.stepWith, hb, hc] at h
  | skip => simp [IStmt.stepWith] at h
  | _ =>
    simp only [IStmt.stepWith, idelay] at h
    split_ifs at h <;> simp_all [IStmt.head]

omit [DecidableEq H] [DecidableEq K] in
/-- Every ideal statement has positive size. -/
theorem IStmt.size_pos (s : IStmt LL H K) : 0 < s.size := by
  cases s <;> simp [IStmt.size]

/-- A step decreases the size of the statement. -/
theorem IStmt.size_lt_of_stepWith {cc : Bool} {r : Party H K} {iq aq : List LL.Val} {s : IStmt LL H K}
    {y : IRes LL H K} (h : IStmt.stepWith mal u cc r iq aq s = some y) : y.1.size < s.size := by
  induction s generalizing iq aq y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p z e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [IStmt.size, IStmt.size_subst]
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      simpa [IStmt.size] using ih hz
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWith, ite_eq_left hr] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [IStmt.size, IStmt.size_subst]
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.stepWith, hr, hq] at h
      · simp only [IStmt.stepWith, hr, hq, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
        simpa [IStmt.size] using ih hz
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      split_ifs at h
      · cases h
        simp [IStmt.size, IStmt.size_subst]
      · split at h
        · cases h
        · cases h
          simp [IStmt.size, IStmt.size_subst]
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      simpa [IStmt.size] using ih hz
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [IStmt.size]
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      simpa [IStmt.size] using ih hz
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      have hy : y.1.size = t.size := by
        by_cases hb : (mal p || !b) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at h'
          subst h'
          simp [IStmt.size_subst]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h'
          cases k with
          | declassify =>
            simp only [Option.some.injEq] at h'
            subst h'
            simp [IStmt.size_subst]
          | endorse =>
            cases aq with
            | nil => simp at h'
            | cons w ws =>
              simp only [Option.some.injEq] at h'
              subst h'
              simp [IStmt.size_subst]
      simp [hy, IStmt.size]
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      simpa [IStmt.size] using ih hz
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have h₁ := IStmt.size_pos s₁
      have h₂ := IStmt.size_pos s₂
      split_ifs <;> simp [IStmt.size] <;> omega
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hm] at h
      · simp only [IStmt.stepWith, hr, hm, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
        have := ih hz
        simp [IStmt.size]
        omega
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ihb hz
      simp [IStmt.size]
      omega
    · by_cases hc : (cc || b.parties = []) = true
      · simp only [IStmt.stepWith, hb, hc, ↓reduceIte] at h
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        have := iht hz
        simp [IStmt.size]
        omega
      · simp [IStmt.stepWith, hb, hc] at h

end StepProps

/-! ### Configurations -/

/-- A configuration of the ideal choreography: the residual statement, the input queue of each
host and the queue of adversarial values of each party. -/
structure IConf (LL : LocalLang) (H K : Type) where
  /-- The residual statement. -/
  term : IStmt LL H K
  /-- The pending inputs of each host, oldest first. -/
  inq : H → List LL.Val
  /-- The pending adversarial values of each party, oldest first. -/
  advq : Party H K → List LL.Val

/-- The input queue of a party: that of its host, empty for an idealized host. -/
def hostQ (inq : H → List LL.Val) : Party H K → List LL.Val
  | .host h => inq h
  | .ideal _ => []

/-- The input queues after the party `r` leaves the queue `q`. -/
def setHostQ [DecidableEq H] (inq : H → List LL.Val) :
    Party H K → List LL.Val → H → List LL.Val
  | .host h, q => Function.update inq h q
  | .ideal _, _ => inq

/-- Updating the input queue of a party `r` does not change the queue of a different party `r'`. -/
theorem hostQ_setHostQ_ne [DecidableEq H] (inq : H → List LL.Val) {r r' : Party H K}
    (hne : r ≠ r') (q : List LL.Val) : hostQ (setHostQ inq r q) r' = hostQ inq r' := by
  cases r <;> cases r' <;> simp_all [hostQ, setHostQ, Function.update_of_ne, eq_comm]

/-- Updates of the input queues of two different parties commute. -/
theorem setHostQ_comm [DecidableEq H] (inq : H → List LL.Val) {r r' : Party H K}
    (hne : r ≠ r') (q q' : List LL.Val) :
    setHostQ (setHostQ inq r q) r' q' = setHostQ (setHostQ inq r' q') r q := by
  cases r <;> cases r' <;> simp only [setHostQ]
  all_goals first | rfl | exact Function.update_comm (by simpa using hne) _ _ _

section Conf

variable (mal : Party H K → Bool) (u : LL.Val) [DecidableEq H] [DecidableEq K]

/-- A step of the party `r` on a configuration, concurrent (`cc = true`) or sequential, binding
the leaked value `lv` at an external declassification when it is given. -/
def IConf.stepWithL (cc : Bool) (r : Party H K) (lv : Option LL.Val) (c : IConf LL H K) :
    Option (IConf LL H K × Option (IOut LL H K)) :=
  (IStmt.stepWithL mal u cc r lv (hostQ c.inq r) (c.advq r) c.term).map fun y =>
    (⟨y.1, setHostQ c.inq r y.2.1, Function.update c.advq r y.2.2.1⟩, y.2.2.2)

/-- A step of the party `r` on a configuration: `stepWithL` without a leaked value. -/
def IConf.stepWith (cc : Bool) (r : Party H K) (c : IConf LL H K) :
    Option (IConf LL H K × Option (IOut LL H K)) :=
  IConf.stepWithL mal u cc r none c

/-- Unfolding lemma of `IConf.stepWith`. -/
theorem IConf.stepWith_def (cc : Bool) (r : Party H K) (c : IConf LL H K) :
    IConf.stepWith mal u cc r c = IConf.stepWithL mal u cc r none c := rfl

/-- Equation lemma of `IConf.stepWith`: the step of the residual statement. -/
theorem IConf.stepWith_eq_map (cc : Bool) (r : Party H K) (c : IConf LL H K) :
    IConf.stepWith mal u cc r c =
      (IStmt.stepWith mal u cc r (hostQ c.inq r) (c.advq r) c.term).map fun y =>
        (⟨y.1, setHostQ c.inq r y.2.1, Function.update c.advq r y.2.2.1⟩, y.2.2.2) := by
  rw [IConf.stepWith_def, IStmt.stepWith_def]
  rfl

attribute [irreducible] IConf.stepWith

attribute [eqns IConf.stepWith_eq_map] IConf.stepWith

/-- The concurrent step of the party `r` on a configuration (`⇒!`). -/
abbrev IConf.cstep (r : Party H K) (c : IConf LL H K) :
    Option (IConf LL H K × Option (IOut LL H K)) :=
  IConf.stepWith mal u true r c

/-- The sequential step of a configuration: the step of the party of the head statement. -/
def IConf.sstep (c : IConf LL H K) : Option (Party H K × IConf LL H K × Option (IOut LL H K)) :=
  (c.term.head mal).bind fun r => (IConf.stepWith mal u false r c).map fun y => (r, y)

/-- An input `v` for the host `h`. -/
def IConf.addInp (c : IConf LL H K) (h : H) (v : LL.Val) : IConf LL H K :=
  { c with inq := Function.update c.inq h (c.inq h ++ [v]) }

/-- An adversarial value `v` for the party `p`. -/
def IConf.addAdv (c : IConf LL H K) (p : Party H K) (v : LL.Val) : IConf LL H K :=
  { c with advq := Function.update c.advq p (c.advq p ++ [v]) }

/-- A sequential step is a concurrent step of the same party. -/
theorem IConf.sstep_cstep {c c' : IConf LL H K} {r : Party H K} {o : Option (IOut LL H K)}
    (h : IConf.sstep mal u c = some (r, c', o)) : IConf.cstep mal u r c = some (c', o) := by
  simp only [IConf.sstep, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r₀, -, y, hy, rfl, rfl⟩ := h
  simp only [IConf.cstep, IConf.stepWith, Option.map_eq_some_iff] at hy ⊢
  obtain ⟨z, hz, hz'⟩ := hy
  exact ⟨z, IStmt.sstep_cstep mal u hz, hz'⟩

/-- A sequential step decreases the size of the residual. -/
theorem IConf.size_sstep {c c' : IConf LL H K} {r : Party H K} {o : Option (IOut LL H K)}
    (h : IConf.sstep mal u c = some (r, c', o)) : c'.term.size < c.term.size := by
  simp only [IConf.sstep, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r₀, -, y, hy, rfl, rfl⟩ := h
  simp only [IConf.stepWith, Option.map_eq_some_iff, Prod.mk.injEq] at hy
  obtain ⟨z, hz, rfl, -⟩ := hy
  exact IStmt.size_lt_of_stepWith mal u hz

end Conf

/-! ### Confluence of a step function with the diamond property -/

namespace Confluence

variable {σ P O : Type} (st : P → σ → Option (σ × Option O))

/-- An internal step: a step of some party with no output. -/
def IStep (c d : σ) : Prop := ∃ p, st p c = some (d, none)

/-- Joinable configurations: both reach a common configuration by internal steps. -/
def Joinable (c₁ c₂ : σ) : Prop := Relation.Join (Relation.ReflTransGen (IStep st)) c₁ c₂

/-- The diamond property: steps of distinct parties commute and keep their outputs. -/
def Diamond : Prop :=
  ∀ {p q : P} {c c₁ c₂ : σ} {o₁ o₂ : Option O}, p ≠ q → st p c = some (c₁, o₁) →
    st q c = some (c₂, o₂) → ∃ d, st q c₁ = some (d, o₂) ∧ st p c₂ = some (d, o₁)

variable {st}

/-- **Strip lemma.** A step of `p` from `c` either survives a path of internal steps from `c`,
ending joined to that path, or is one of its internal steps. -/
theorem strip (hD : Diamond st) {p : P} {c c' e : σ} {o : Option O}
    (h : st p c = some (c', o)) (hp : Relation.ReflTransGen (IStep st) c e) :
    (∃ e', st p e = some (e', o) ∧ Relation.ReflTransGen (IStep st) c' e') ∨
      (o = none ∧ Relation.ReflTransGen (IStep st) c' e) := by
  induction hp using Relation.ReflTransGen.head_induction_on generalizing c' o with
  | refl => exact Or.inl ⟨c', h, .refl⟩
  | head hcd _ ih =>
    obtain ⟨q, hq⟩ := hcd
    by_cases hpq : p = q
    · subst hpq
      rw [hq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, ‹_›⟩
    · obtain ⟨d, hd₁, hd₂⟩ := hD hpq h hq
      rcases ih hd₂ with ⟨e', he', hp'⟩ | ⟨ho, hp'⟩
      · exact Or.inl ⟨e', he', .head ⟨q, hd₁⟩ hp'⟩
      · exact Or.inr ⟨ho, .head ⟨q, hd₁⟩ hp'⟩

/-- Joinability of configurations is symmetric. -/
theorem Joinable.symm {c₁ c₂ : σ} (h : Joinable st c₁ c₂) : Joinable st c₂ c₁ := by
  obtain ⟨c, h₁, h₂⟩ := h
  exact ⟨c, h₂, h₁⟩

/-- Every configuration is joinable with itself. -/
theorem Joinable.refl (c : σ) : Joinable st c c := ⟨c, .refl, .refl⟩

/-- **Internal Action.** Joinable configurations stay joinable after an internal step of the
first. -/
theorem join_internal (hD : Diamond st) {p : P} {c₁ c₁' c₂ : σ} (hj : Joinable st c₁ c₂)
    (h : st p c₁ = some (c₁', none)) : Joinable st c₁' c₂ := by
  obtain ⟨c, h₁, h₂⟩ := hj
  rcases strip hD h h₁ with ⟨e', he', hp'⟩ | ⟨_, hp'⟩
  · exact ⟨e', hp', h₂.tail ⟨p, he'⟩⟩
  · exact ⟨c, hp', h₂⟩

/-- **Matching Actions.** Joinable configurations stay joinable after the same step of the same
party. -/
theorem join_matching (hD : Diamond st) {p : P} {c₁ c₁' c₂ c₂' : σ} {o : Option O}
    (hj : Joinable st c₁ c₂) (h₁ : st p c₁ = some (c₁', o)) (h₂ : st p c₂ = some (c₂', o)) :
    Joinable st c₁' c₂' := by
  cases o with
  | none => exact (join_internal hD (join_internal hD hj h₁).symm h₂).symm
  | some m =>
    obtain ⟨c, hp₁, hp₂⟩ := hj
    rcases strip hD h₁ hp₁ with ⟨e₁, he₁, hq₁⟩ | ⟨h, _⟩
    · rcases strip hD h₂ hp₂ with ⟨e₂, he₂, hq₂⟩ | ⟨h, _⟩
      · rw [he₁] at he₂
        simp only [Option.some.injEq, Prod.mk.injEq] at he₂
        obtain ⟨rfl, -⟩ := he₂
        exact ⟨e₁, hq₁, hq₂⟩
      · cases h
    · cases h

/-- An output step of a configuration joinable with `c₂` is available, after internal steps of
`c₂`, from a configuration that `c₂` reaches by internal steps. -/
theorem join_output (hD : Diamond st) {p : P} {c₁ c₁' c₂ : σ} {m : O} (hj : Joinable st c₁ c₂)
    (h : st p c₁ = some (c₁', some m)) :
    ∃ d d', Relation.ReflTransGen (IStep st) c₂ d ∧ st p d = some (d', some m) := by
  obtain ⟨c, hp₁, hp₂⟩ := hj
  rcases strip hD h hp₁ with ⟨e, he, -⟩ | ⟨h, _⟩
  · exact ⟨c, e, hp₂, he⟩
  · cases h

end Confluence

section ConfDiamond

variable (mal : Party H K → Bool) (u : LL.Val) [DecidableEq H] [DecidableEq K]

/-- **Diamond for Processes.** Concurrent steps of distinct parties on a configuration commute,
each keeping its output. -/
theorem IConf.cstep_diamond : Confluence.Diamond (IConf.cstep (LL := LL) mal u) := by
  intro r r' c c₁ c₂ o₁ o₂ hne h₁ h₂
  simp only [IConf.cstep, IConf.stepWith] at h₁ h₂ ⊢
  obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨y', hy₂, hy₂'⟩ := Option.map_eq_some_iff.mp h₂
  simp only [Prod.mk.injEq] at hy' hy₂'
  obtain ⟨rfl, rfl⟩ := hy'
  obtain ⟨rfl, rfl⟩ := hy₂'
  obtain ⟨t'', e₁, e₂⟩ := IStmt.cstep_diamond mal u hne hy hy₂
  refine ⟨⟨t'', setHostQ (setHostQ c.inq r y.2.1) r' y'.2.1,
    Function.update (Function.update c.advq r y.2.2.1) r' y'.2.2.1⟩, ?_, ?_⟩
  · dsimp only
    rw [Function.update_of_ne (Ne.symm hne), hostQ_setHostQ_ne _ hne, e₁]
    rfl
  · dsimp only
    rw [Function.update_of_ne hne, hostQ_setHostQ_ne _ (Ne.symm hne), e₂]
    simp only [Option.map_some, Function.update_comm hne, setHostQ_comm _ hne]

/-- An input commutes with every step. -/
theorem IConf.stepWith_addInp {cc : Bool} {r : Party H K} {c c' : IConf LL H K}
    {o : Option (IOut LL H K)} (h₀ : H) (v : LL.Val)
    (h : IConf.stepWith mal u cc r c = some (c', o)) :
    IConf.stepWith mal u cc r (c.addInp h₀ v) = some (c'.addInp h₀ v, o) := by
  simp only [IConf.stepWith, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, rfl, rfl⟩ := h
  have hs := IStmt.stepWith_append mal u
    (w₁ := if r = .host h₀ then [v] else []) (w₂ := []) hy
  simp only [List.append_nil] at hs
  have hq : hostQ (c.addInp h₀ v).inq r = hostQ c.inq r ++ (if r = .host h₀ then [v] else []) := by
    cases r with
    | host h' =>
      by_cases hh : h' = h₀
      · subst hh
        simp [IConf.addInp, hostQ]
      · simp [IConf.addInp, hostQ, hh]
    | ideal k => simp [hostQ]
  rw [IConf.stepWith, hq]
  simp only [IConf.addInp]
  rw [hs]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, IConf.mk.injEq, true_and,
    and_true]
  funext h'
  cases r with
  | host h'' =>
    by_cases hh : h'' = h₀
    · subst hh
      by_cases e : h' = h'' <;> simp [setHostQ, Function.update_apply, e]
    · by_cases e : h' = h₀
      · subst e
        simp [setHostQ, hh, Ne.symm hh]
      · by_cases e' : h' = h'' <;> simp [setHostQ, Function.update_apply, e, e', hh]
  | ideal k => simp [setHostQ]

/-- An adversarial value commutes with every step. -/
theorem IConf.stepWith_addAdv {cc : Bool} {r : Party H K} {c c' : IConf LL H K}
    {o : Option (IOut LL H K)} (p : Party H K) (v : LL.Val)
    (h : IConf.stepWith mal u cc r c = some (c', o)) :
    IConf.stepWith mal u cc r (c.addAdv p v) = some (c'.addAdv p v, o) := by
  simp only [IConf.stepWith, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, rfl, rfl⟩ := h
  have hs := IStmt.stepWith_append mal u (w₁ := []) (w₂ := if r = p then [v] else []) hy
  simp only [List.append_nil] at hs
  have hq : (c.addAdv p v).advq r = c.advq r ++ (if r = p then [v] else []) := by
    by_cases e : r = p
    · subst e
      simp [IConf.addAdv]
    · simp [IConf.addAdv, e]
  rw [IConf.stepWith, hq]
  simp only [IConf.addAdv]
  rw [hs]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, IConf.mk.injEq, true_and,
    and_true]
  funext q
  by_cases e : r = p
  · subst e
    by_cases e' : q = r <;> simp [e']
  · by_cases e' : q = p
    · subst e'
      simp [e, Ne.symm e]
    · by_cases e'' : q = r <;> simp [Function.update_apply, e, e', e'']

end ConfDiamond

/-! ### The ideal systems -/

/-- The events of the concurrent ideal choreography: an input of the environment to a host, an
adversarial value for a party, and the scheduling of a party by the adversary. -/
inductive IEv (LL : LocalLang) (H K : Type) where
  | inp (h : H) (v : LL.Val)
  | adv (p : Party H K) (v : LL.Val)
  | step (p : Party H K)

/-- The events of the sequential ideal choreography: as for the concurrent one, with a single
`tick` that steps the head statement. -/
inductive SEv (LL : LocalLang) (H K : Type) where
  | inp (h : H) (v : LL.Val)
  | adv (p : Party H K) (v : LL.Val)
  | tick

section Sys

variable (mal : Party H K → Bool) (u : LL.Val) [DecidableEq H] [DecidableEq K]

/-- One activation of the concurrent ideal choreography. -/
def concEvStep (c : IConf LL H K) : IEv LL H K → IConf LL H K × Option (IOut LL H K)
  | .inp h v => (c.addInp h v, none)
  | .adv p v => (c.addAdv p v, none)
  | .step p => (IConf.cstep mal u p c).getD (c, none)

/-- One activation of the sequential ideal choreography. -/
def seqEvStep (c : IConf LL H K) : SEv LL H K → IConf LL H K × Option (IOut LL H K)
  | .inp h v => (c.addInp h v, none)
  | .adv p v => (c.addAdv p v, none)
  | .tick => ((IConf.sstep mal u c).map fun y => y.2).getD (c, none)

/-- The concurrent ideal choreography from the configuration `c₀`. -/
noncomputable def concIdealSysOf (c₀ : IConf LL H K) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (IEv LL H K) (Option (IOut LL H K)) :=
  ⟨c₀, fun c e => SPComp.pure (concEvStep mal u c e)⟩

/-- The sequential ideal choreography from the configuration `c₀`. -/
noncomputable def seqIdealSysOf (c₀ : IConf LL H K) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (SEv LL H K) (Option (IOut LL H K)) :=
  ⟨c₀, fun c e => SPComp.pure (seqEvStep mal u c e)⟩

/-- The decision of the simulator on an outer event: forward an input or an adversarial value
to the sequential system; on the scheduling of a party, step its view of the concurrent
configuration, and run the sequential system when that step outputs. -/
def simStart (s : IConf LL H K × Bool) :
    IEv LL H K → (IConf LL H K × Bool) × (SEv LL H K ⊕ Option (IOut LL H K))
  | .inp h v => ((s.1.addInp h v, true), .inl (.inp h v))
  | .adv p v => ((s.1.addAdv p v, true), .inl (.adv p v))
  | .step p =>
    match IConf.cstep mal u p s.1 with
    | none => ((s.1, false), .inr none)
    | some (c', none) => ((c', false), .inr none)
    | some (c', some _) => ((c', false), .inl .tick)

/-- The decision of the simulator on an answer of the sequential system: after a forwarded
event, output nothing; otherwise output the first output of the sequential system, running it
until it produces one. -/
def simResume (s : IConf LL H K × Bool) (o : Option (IOut LL H K)) :
    (IConf LL H K × Bool) × (SEv LL H K ⊕ Option (IOut LL H K)) :=
  if s.2 then ((s.1, false), .inr none)
  else match o with
    | some m => ((s.1, false), .inr (some m))
    | none => ((s.1, false), .inl .tick)

/-- The simulator: a multi-call hybrid over the sequential ideal choreography, with its view of
the concurrent configuration from `c₀` and at most `n + 1` calls per activation. Its view
absorbs each honest input (`simStart` on `.inp h v` calls `IConf.addInp h v`), so the simulator
reads honest inputs; `seqSimW` (`SecureSynthesis/SeqIdealLow.lean`) is the opaque
variant. -/
noncomputable def seqSim (c₀ : IConf LL H K) (n : ℕ) :
    CatCrypt.Crypto.UCTransparent.MultiHybrid (IConf LL H K × Bool) (IEv LL H K)
      (Option (IOut LL H K)) (SEv LL H K) (Option (IOut LL H K)) where
  init := (c₀, false)
  fuel := n
  start s e := SPComp.pure (simStart mal u s e)
  resume s o := SPComp.pure (simResume s o)
  finish s o := SPComp.pure ((s.1, false), o)
  start_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

/-- Unfolding lemma of `seqSim`: its `start`. -/
@[simp] theorem seqSim_start (c₀ : IConf LL H K) (n : ℕ) (s : IConf LL H K × Bool)
    (e : IEv LL H K) : (seqSim mal u c₀ n).start s e = SPComp.pure (simStart mal u s e) := rfl

/-- Unfolding lemma of `seqSim`: its `resume`. -/
@[simp] theorem seqSim_resume (c₀ : IConf LL H K) (n : ℕ) (s : IConf LL H K × Bool)
    (o : Option (IOut LL H K)) : (seqSim mal u c₀ n).resume s o = SPComp.pure (simResume s o) :=
  rfl

/-- Unfolding lemma of `seqSim`: its `finish`. -/
@[simp] theorem seqSim_finish (c₀ : IConf LL H K) (n : ℕ) (s : IConf LL H K × Bool)
    (o : Option (IOut LL H K)) : (seqSim mal u c₀ n).finish s o = SPComp.pure ((s.1, false), o) :=
  rfl

/-- Unfolding lemma of `seqSim`: its `fuel`. -/
@[simp] theorem seqSim_fuel (c₀ : IConf LL H K) (n : ℕ) : (seqSim mal u c₀ n).fuel = n := rfl

/-- Unfolding lemma of `seqIdealSysOf`: its step. -/
@[simp] theorem seqIdealSysOf_step (c₀ c : IConf LL H K) (e : SEv LL H K) :
    (seqIdealSysOf mal u c₀).step c e = SPComp.pure (seqEvStep mal u c e) := rfl

/-- Unfolding lemma of `concIdealSysOf`: its step. -/
@[simp] theorem concIdealSysOf_step (c₀ c : IConf LL H K) (e : IEv LL H K) :
    (concIdealSysOf mal u c₀).step c e = SPComp.pure (concEvStep mal u c e) := rfl

/-- The sequential run from `c` to `c'` of `k` internal steps followed by the output `m` of the
party `p`. -/
inductive SeqPath (p : Party H K) (m : IOut LL H K) :
    IConf LL H K → ℕ → IConf LL H K → Prop
  | last {c c' : IConf LL H K} : IConf.sstep mal u c = some (p, c', some m) → SeqPath p m c 0 c'
  | int {c c₁ c' : IConf LL H K} {r : Party H K} {k : ℕ} :
      IConf.sstep mal u c = some (r, c₁, none) → SeqPath p m c₁ k c' → SeqPath p m c (k + 1) c'

/-- Every output that a configuration reaching `c` by internal concurrent steps can perform
concurrently, `c` performs sequentially after internal steps (the conclusion of Matching
Outputs). -/
def SeqReady (c : IConf LL H K) : Prop :=
  ∀ d d' p m, Relation.ReflTransGen (Confluence.IStep (IConf.cstep mal u)) c d →
    IConf.cstep mal u p d = some (d', some m) → ∃ k c', SeqPath mal u p m c k c'

/-- No output overtakes the head statement: whenever a configuration reaching `c` by internal
concurrent steps performs an output at `p`, the sequential step of `c` exists and is internal or
a step of `p`. This is what synchronization provides in the proof of Sequential Execution. -/
def NoOvertake (c : IConf LL H K) : Prop :=
  ∀ d d' p m, Relation.ReflTransGen (Confluence.IStep (IConf.cstep mal u)) c d →
    IConf.cstep mal u p d = some (d', some m) →
    ∃ r c₁ o, IConf.sstep mal u c = some (r, c₁, o) ∧ (o = none ∨ r = p)

/-- **Matching Outputs**, from `NoOvertake` along sequential steps: Step Over and Delayed Step
by strong induction on the size of the residual. -/
theorem seqReady_of_noOvertake (G : IConf LL H K → Prop)
    (hseq : ∀ c c' r o, G c → IConf.sstep mal u c = some (r, c', o) → G c')
    (hno : ∀ c, G c → NoOvertake mal u c) : ∀ c, G c → SeqReady mal u c := by
  intro c
  obtain ⟨N, hN⟩ : ∃ N, c.term.size = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing c with
  | _ N ih =>
  intro hG d d' p m hpath hd
  obtain ⟨r, t₁, o, hs, ho⟩ := hno c hG d d' p m hpath hd
  have hlt : t₁.term.size < N := hN ▸ IConf.size_sstep mal u hs
  have hG₁ := hseq _ _ _ _ hG hs
  rcases Confluence.strip (IConf.cstep_diamond mal u) (IConf.sstep_cstep mal u hs) hpath with
    ⟨e, he, hp'⟩ | ⟨rfl, hp'⟩
  · by_cases hrp : r = p
    · subst hrp
      rw [hd] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ⟨0, t₁, .last hs⟩
    · rcases ho with rfl | ho
      · obtain ⟨x, hx, -⟩ := IConf.cstep_diamond mal u hrp he hd
        obtain ⟨k, c', hk⟩ := ih _ hlt t₁ rfl hG₁ e x p m hp' hx
        exact ⟨k + 1, c', .int hs hk⟩
      · exact absurd ho hrp
  · obtain ⟨k, c', hk⟩ := ih _ hlt t₁ rfl hG₁ d d' p m hp' hd
    exact ⟨k + 1, c', .int hs hk⟩

/-- A sequential path of `k` internal steps has `k` smaller than the size of the initial term,
and does not increase the term size. -/
theorem SeqPath.size_lt {p : Party H K} {m : IOut LL H K} {c c' : IConf LL H K} {k : ℕ}
    (h : SeqPath mal u p m c k c') : k < c.term.size ∧ c'.term.size ≤ c.term.size := by
  induction h with
  | last h => exact ⟨IStmt.size_pos _, (IConf.size_sstep mal u h).le⟩
  | int h _ ih =>
    have := IConf.size_sstep mal u h
    omega

/-- A sequential path keeps an invariant of sequential steps. -/
theorem SeqPath.inv {p : Party H K} {m : IOut LL H K} {c c' : IConf LL H K} {k : ℕ}
    (G : IConf LL H K → Prop)
    (hseq : ∀ c c' r o, G c → IConf.sstep mal u c = some (r, c', o) → G c')
    (h : SeqPath mal u p m c k c') (hc : G c) : G c' := by
  induction h with
  | last h => exact hseq _ _ _ _ hc h
  | int h _ ih => exact ih (hseq _ _ _ _ hc h)

/-- After a sequential path matching an output step of a joinable configuration, the two
results are joinable. -/
theorem SeqPath.joinable {p : Party H K} {m : IOut LL H K} {c c' d d' : IConf LL H K} {k : ℕ}
    (h : SeqPath mal u p m c k c') (hj : Confluence.Joinable (IConf.cstep mal u) d c)
    (hd : IConf.cstep mal u p d = some (d', some m)) :
    Confluence.Joinable (IConf.cstep mal u) d' c' := by
  induction h with
  | last h =>
    exact Confluence.join_matching (IConf.cstep_diamond mal u) hj hd (IConf.sstep_cstep mal u h)
  | int h _ ih =>
    exact ih ((Confluence.join_internal (IConf.cstep_diamond mal u) hj.symm
      (IConf.sstep_cstep mal u h)).symm)

/-- Inputs keep configurations joinable. -/
theorem joinable_addInp {c d : IConf LL H K} (h₀ : H) (v : LL.Val)
    (hj : Confluence.Joinable (IConf.cstep mal u) c d) :
    Confluence.Joinable (IConf.cstep mal u) (c.addInp h₀ v) (d.addInp h₀ v) := by
  have key : ∀ {a b : IConf LL H K},
      Relation.ReflTransGen (Confluence.IStep (IConf.cstep mal u)) a b →
      Relation.ReflTransGen (Confluence.IStep (IConf.cstep mal u))
        (a.addInp h₀ v) (b.addInp h₀ v) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hst ih =>
      obtain ⟨q, hq⟩ := hst
      exact ih.tail ⟨q, IConf.stepWith_addInp mal u h₀ v hq⟩
  obtain ⟨e, h₁, h₂⟩ := hj
  exact ⟨e.addInp h₀ v, key h₁, key h₂⟩

/-- Adversarial values keep configurations joinable. -/
theorem joinable_addAdv {c d : IConf LL H K} (p : Party H K) (v : LL.Val)
    (hj : Confluence.Joinable (IConf.cstep mal u) c d) :
    Confluence.Joinable (IConf.cstep mal u) (c.addAdv p v) (d.addAdv p v) := by
  have key : ∀ {a b : IConf LL H K},
      Relation.ReflTransGen (Confluence.IStep (IConf.cstep mal u)) a b →
      Relation.ReflTransGen (Confluence.IStep (IConf.cstep mal u))
        (a.addAdv p v) (b.addAdv p v) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hst ih =>
      obtain ⟨q, hq⟩ := hst
      exact ih.tail ⟨q, IConf.stepWith_addAdv mal u p v hq⟩
  obtain ⟨e, h₁, h₂⟩ := hj
  exact ⟨e.addAdv p v, key h₁, key h₂⟩

open CatCrypt.Crypto.UCTransparent in
/-- The simulator, running the sequential system along a sequential path, outputs the output
at its end. -/
theorem drive_seqPath (c₀ : IConf LL H K) (N : ℕ) {p : Party H K} {m : IOut LL H K}
    {t t' : IConf LL H K} {k : ℕ} (h : SeqPath mal u p m t k t') (c : IConf LL H K) :
    ∀ n, k ≤ n → (seqSim mal u c₀ N).drive (seqIdealSysOf mal u c₀) n (c, false) (.inl .tick) t =
      SPComp.pure ((c, false), t', some m) := by
  induction h with
  | @last a b h =>
    intro n _
    have hX : seqEvStep mal u a SEv.tick = (b, some m) := by simp [seqEvStep, h]
    cases n <;>
      simp [MultiHybrid.drive, hX, simResume, SPComp.pure_bind]
  | @int a a₁ b r k h _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hX : seqEvStep mal u a SEv.tick = (a₁, none) := by simp [seqEvStep, h]
    simp [MultiHybrid.drive, hX, simResume, SPComp.pure_bind,
      ih n (by omega)]

open CatCrypt.Crypto.UCTransparent in
/-- The simulator forwards an event the sequential system answers with no output. -/
theorem drive_forward (c₀ : IConf LL H K) (N n : ℕ) (c t t' : IConf LL H K) (g : SEv LL H K)
    (hX : seqEvStep mal u t g = (t', none)) :
    (seqSim mal u c₀ N).drive (seqIdealSysOf mal u c₀) n (c, true) (.inl g) t =
      SPComp.pure ((c, false), t', none) := by
  cases n <;> simp [MultiHybrid.drive, hX, simResume, SPComp.pure_bind]

open CatCrypt.Crypto.UCTransparent in
/-- **Sequentialization from an invariant.** Let `G` be an invariant of the sequential ideal
choreography (kept by inputs, adversarial values and sequential steps) under which every
configuration is `SeqReady`. Then the concurrent ideal choreography from `c₀` realizes the
simulator `seqSim` over the sequential one at distance `0`, for a number of calls `n` at least
the size of `c₀`. The simulator `seqSim` reads the honest inputs, so the statement is a
realization and not a UC simulation; `conc_ideal_realizesSim_seqV`
(`SecureSynthesis/CoreSimulator.lean`) states the case of a well-typed synchronized
choreography behind the opaque `seqSimW`. -/
theorem conc_ideal_realizes_seq_of_inv (c₀ : IConf LL H K) (n : ℕ) (G : IConf LL H K → Prop)
    (h0 : G c₀) (hn : c₀.term.size ≤ n)
    (hinp : ∀ c h v, G c → G (c.addInp h v)) (hadv : ∀ c p v, G c → G (c.addAdv p v))
    (hseq : ∀ c c' r o, G c → IConf.sstep mal u c = some (r, c', o) → G c')
    (hready : ∀ c, G c → SeqReady mal u c) :
    Realizes (concIdealSysOf mal u c₀)
      ((seqSim mal u c₀ n).withSub (seqIdealSysOf mal u c₀)) (fun _ _ => 0) := by
  refine realizes_zero_of_stepRel _ _
    (fun c st => st.1 = (c, false) ∧ Confluence.Joinable (IConf.cstep mal u) c st.2 ∧
      G st.2 ∧ st.2.term.size ≤ n) ⟨rfl, Confluence.Joinable.refl _, h0, hn⟩ ?_
  rintro c ⟨s, t⟩ e ⟨hs, hj, hG, hsz⟩
  dsimp only at hs hj hG hsz
  subst hs
  cases e with
  | inp h v =>
    refine ⟨c.addInp h v, ((c.addInp h v, false), t.addInp h v), none, rfl, ?_,
      rfl, joinable_addInp mal u h v hj, hinp _ _ _ hG, by simpa [IConf.addInp] using hsz⟩
    simp [MultiHybrid.withSub, simStart, SPComp.pure_bind,
      drive_forward mal u c₀ n n (c.addInp h v) t (t.addInp h v) (.inp h v) rfl]
  | adv p v =>
    refine ⟨c.addAdv p v, ((c.addAdv p v, false), t.addAdv p v), none, rfl, ?_,
      rfl, joinable_addAdv mal u p v hj, hadv _ _ _ hG, by simpa [IConf.addAdv] using hsz⟩
    simp [MultiHybrid.withSub, simStart, SPComp.pure_bind,
      drive_forward mal u c₀ n n (c.addAdv p v) t (t.addAdv p v) (.adv p v) rfl]
  | step p =>
    rcases hc : IConf.cstep mal u p c with _ | ⟨c₁, _ | m⟩
    · refine ⟨c, ((c, false), t), none, by simp [concIdealSysOf, concEvStep, hc], ?_,
        rfl, hj, hG, hsz⟩
      simp [MultiHybrid.withSub, simStart, hc, MultiHybrid.drive, SPComp.pure_bind]
    · refine ⟨c₁, ((c₁, false), t), none, by simp [concIdealSysOf, concEvStep, hc], ?_,
        rfl, Confluence.join_internal (IConf.cstep_diamond mal u) hj hc, hG, hsz⟩
      simp [MultiHybrid.withSub, simStart, hc, MultiHybrid.drive, SPComp.pure_bind]
    · obtain ⟨d, d', hpath, hd⟩ := Confluence.join_output (IConf.cstep_diamond mal u) hj hc
      obtain ⟨k, t', hp⟩ := hready t hG d d' p m hpath hd
      have hk := hp.size_lt mal u
      refine ⟨c₁, ((c₁, false), t'), some m, by simp [concIdealSysOf, concEvStep, hc], ?_,
        rfl, hp.joinable mal u hj hc, hp.inv mal u G hseq hG, le_trans hk.2 hsz⟩
      simp [MultiHybrid.withSub, simStart, hc, SPComp.pure_bind,
        drive_seqPath mal u c₀ n hp c₁ n (by omega)]

end Sys

/-! ### The ideal systems of a choreography under an attack -/

section Attack

variable [DecidableEq H] [DecidableEq K]

/-- The malicious parties under the attack `A`: those whose label's integrity the attack
compromises (the complement of `Honest P (· ∈ A.malicious)`). -/
def malOf (P : PartyLabeling H K) (A : Attack H) (p : Party H K) : Bool :=
  Label.isUntrustedB A (P.label p)

/-- The initial configuration of a statement: empty queues. -/
def IConf.init (t : IStmt LL H K) : IConf LL H K := ⟨t, fun _ => [], fun _ => []⟩

/-- The initial configuration of the ideal choreography of `s` under the attack `A`, the free
variables of `s` having the label `Label.bot`. -/
def idealInit (A : Attack H) (s : CStmt LL H K C) : IConf LL H K :=
  IConf.init (IStmt.ofC A s fun _ => Label.bot)

/-- The concurrent ideal choreography of `s` under the attack `A`, parties labelled by `P`, with
the unit value `u` for the values of malicious parties. -/
noncomputable def concIdealSys (P : PartyLabeling H K) (A : Attack H) (u : LL.Val)
    (s : CStmt LL H K C) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (IEv LL H K) (Option (IOut LL H K)) :=
  concIdealSysOf (malOf P A) u (idealInit A s)

/-- The sequential ideal choreography of `s` under the attack `A`. -/
noncomputable def seqIdealSys (P : PartyLabeling H K) (A : Attack H) (u : LL.Val)
    (s : CStmt LL H K C) :
    CatCrypt.Crypto.UCTransparent.Sys (IConf LL H K) (SEv LL H K) (Option (IOut LL H K)) :=
  seqIdealSysOf (malOf P A) u (idealInit A s)

open CatCrypt.Crypto.UCTransparent in
/-- **Sequentialization of the ideal choreography.** Let `G` be an invariant of the sequential
ideal choreography of `s` (kept by inputs, adversarial values and sequential steps) under which
no concurrent output overtakes the head statement (`NoOvertake`). Then the concurrent ideal
choreography of `s` realizes the simulator `seqSim` over the sequential ideal choreography at
distance `0`. The simulator `seqSim` reads the honest inputs, so the statement is a
realization and not a UC simulation; `conc_ideal_realizesSim_seqV`
(`SecureSynthesis/CoreSimulator.lean`) states the case of a well-typed synchronized
choreography behind the opaque `seqSimW`. -/
theorem conc_ideal_realizes_seq_of_noOvertake (P : PartyLabeling H K) (A : Attack H)
    (u : LL.Val) (s : CStmt LL H K C) (G : IConf LL H K → Prop) (h0 : G (idealInit A s))
    (hinp : ∀ c h v, G c → G (c.addInp h v)) (hadv : ∀ c p v, G c → G (c.addAdv p v))
    (hseq : ∀ c c' r o, G c → IConf.sstep (malOf P A) u c = some (r, c', o) → G c')
    (hno : ∀ c, G c → NoOvertake (malOf P A) u c) :
    Realizes (concIdealSys P A u s)
      ((seqSim (malOf P A) u (idealInit A s) (idealInit A s).term.size).withSub
        (seqIdealSys P A u s)) (fun _ _ => 0) :=
  conc_ideal_realizes_seq_of_inv (malOf P A) u (idealInit A s) _ G h0 le_rfl hinp hadv hseq
    (seqReady_of_noOvertake (malOf P A) u G hseq hno)

end Attack

end CatCrypt.SecureSynthesis
