/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoIdeal
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.StdCosts
import CatCryptCore.Tactics.DeriveCost

/-!
# Cost companions of the source and ideal statements

The cost companions of the functions on source expressions (`Concurrent.Source`), ideal
statements (`Concurrent.ChoreoIdeal`) and party formulas (`Concurrent.Label`) that several time
certificates of simulators share, declared once: `derive_timed` and `derive_reduction` look a
function's companion up before generating one, so every certificate reuses these, and two
certificates can be imported together. With them, the weight of an ideal statement, which bounds
the cost of a step of a party on it and which substitution and steps do not raise.

## Main definitions

* `Expr.evalList.timedCost`, `Expr.varsList.timedCost`, `Expr.substList.timedCost`: evaluation,
  variables and substitution of lists of expressions, with the companions of the functions on
  single expressions.
* `IStmt.subst.timedCost`, `IStmt.parties.timedCost`, `IStmt.stepWithL.timedCost`: substitution
  in, parties of and a step of a party on an ideal statement.
* `PForm.compromisedB.timedCost`: whether a party formula is compromised.
* `Expr.costWeight`, `IStmt.costWeight`: the weight of an expression and of an ideal statement.
* `IConf.CostInv`: the invariant of a costed configuration after `i` activations.

## Main results

* `IStmt.stepWithL_timedCost_le`: the weight of a statement bounds the cost of a step on it.
* `IStmt.costWeight_subst`, `IStmt.costWeight_stepWithL`, `IConf.costWeight_stepWithL`:
  substitution and steps do not raise the weight.
* `IConf.CostInv.stepWithL`: a step of a party keeps the invariant, one activation later.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

derive_cost Expr.evalList

derive_cost Expr.varsList

derive_cost Expr.substList

derive_cost IStmt.subst

derive_cost IStmt.parties

derive_cost PForm.compromisedB

derive_cost IStmt.stepWithL

variable {LL : LocalLang} {H K : Type}

/-! ### The weight of a program -/

mutual
/-- A bound on the costs of the operations on the expression `e` in a step of a party, with
the cost of an operation of the local language bounded by `te`: reading its variables,
substituting in it and evaluating it. Substitution does not raise it
(`Expr.costWeight_subst`). -/
def Expr.costWeight (te : ℕ) : Expr LL → ℕ
  | .var _ => 5
  | .lit _ => 5
  | .op _ args => 12 + te + Expr.costWeightList te args

/-- The sum of `Expr.costWeight` over a list of expressions, with the cost of appending the
variables of each. -/
def Expr.costWeightList (te : ℕ) : List (Expr LL) → ℕ
  | [] => 3
  | e :: es => 16 + Expr.costWeight te e + 2 * e.vars.length + Expr.costWeightList te es
end

mutual
/-- Substitution does not lengthen the list of variables of an expression. -/
theorem Expr.vars_length_subst (x : Var) (v : LL.Val) :
    (e : Expr LL) → (e.subst x v).vars.length ≤ e.vars.length
  | .var y => by
    simp only [Expr.subst]
    split <;> simp [Expr.vars]
  | .lit _ => by simp [Expr.subst, Expr.vars]
  | .op _ args => by
    simpa [Expr.subst, Expr.vars] using Expr.varsList_length_subst x v args

/-- Substitution does not lengthen the list of variables of a list of expressions. -/
theorem Expr.varsList_length_subst (x : Var) (v : LL.Val) :
    (es : List (Expr LL)) →
      (Expr.varsList (Expr.substList x v es)).length ≤ (Expr.varsList es).length
  | [] => by simp [Expr.substList, Expr.varsList]
  | e :: es => by
    have h1 := Expr.vars_length_subst x v e
    have h2 := Expr.varsList_length_subst x v es
    simp only [Expr.substList, Expr.varsList, List.length_append]
    omega
end

mutual
/-- Substitution does not raise the weight of an expression. -/
theorem Expr.costWeight_subst (te : ℕ) (x : Var) (v : LL.Val) :
    (e : Expr LL) → (e.subst x v).costWeight te ≤ e.costWeight te
  | .var y => by
    simp only [Expr.subst]
    split <;> simp [Expr.costWeight]
  | .lit _ => by simp [Expr.subst, Expr.costWeight]
  | .op _ args => by
    have := Expr.costWeightList_subst te x v args
    simp only [Expr.subst, Expr.costWeight]
    omega

/-- Substitution does not raise the weight of a list of expressions. -/
theorem Expr.costWeightList_subst (te : ℕ) (x : Var) (v : LL.Val) :
    (es : List (Expr LL)) →
      Expr.costWeightList te (Expr.substList x v es) ≤ Expr.costWeightList te es
  | [] => by simp [Expr.substList, Expr.costWeightList]
  | e :: es => by
    have h1 := Expr.costWeight_subst te x v e
    have h2 := Expr.costWeightList_subst te x v es
    have h3 := Expr.vars_length_subst x v e
    simp only [Expr.substList, Expr.costWeightList]
    omega
end

mutual
/-- The weight of an expression bounds reading its variables, substituting in it and evaluating
it, the evaluation without an environment. -/
theorem Expr.timedCosts_le (evalCost : LL.Op → List LL.Val → ℕ) {te : ℕ}
    (he : ∀ a b, evalCost a b ≤ te) (x : Var) (v : LL.Val) :
    (e : Expr LL) → Expr.vars.timedCost e + Expr.subst.timedCost x v e +
      Expr.eval.timedCost (fun _ => none) (fun _ => 0) e evalCost ≤ e.costWeight te
  | .var y => by
    simp [Expr.vars.timedCost, Expr.subst.timedCost, Expr.eval.timedCost, Expr.costWeight]
  | .lit _ => by
    simp [Expr.vars.timedCost, Expr.subst.timedCost, Expr.eval.timedCost, Expr.costWeight]
  | .op o args => by
    have h1 := Expr.timedCostsList_le evalCost he x v args
    simp only [Expr.vars.timedCost, Expr.subst.timedCost, Expr.eval.timedCost, Expr.costWeight]
    split
    · omega
    · have := he o ‹_›
      omega

/-- The weight of a list of expressions bounds reading its variables, substituting in it and
evaluating it. -/
theorem Expr.timedCostsList_le (evalCost : LL.Op → List LL.Val → ℕ) {te : ℕ}
    (he : ∀ a b, evalCost a b ≤ te) (x : Var) (v : LL.Val) :
    (es : List (Expr LL)) → Expr.varsList.timedCost es + Expr.substList.timedCost x v es +
      Expr.evalList.timedCost (fun _ => none) (fun _ => 0) es evalCost ≤
        Expr.costWeightList te es
  | [] => by
    simp [Expr.varsList.timedCost, Expr.substList.timedCost, Expr.evalList.timedCost,
      Expr.costWeightList]
  | e :: es => by
    have h1 := Expr.timedCosts_le evalCost he x v e
    have h2 := Expr.timedCostsList_le evalCost he x v es
    simp only [Expr.varsList.timedCost, Expr.substList.timedCost, Expr.evalList.timedCost,
      Expr.costWeightList, List.append.timedCost_eq]
    split <;> omega
end

/-- The weight of an ideal statement, with the costs of `mal` bounded by `tm`, of an operation
by `te` and of `toBool` by `tb`: a bound on the cost of a step of any party on it
(`IStmt.stepWithL_timedCost_le`) that substitution and steps do not raise
(`IStmt.costWeight_subst`, `IStmt.costWeight_stepWithL`). It is a function of the program, with
no contribution of the values in it. A test whether the stepping party is among the parties of
the branches of a conditional or of a block is charged four units per party listed
(`List.elem.timedCost_le`); a test whether an expression is closed is absorbed by the constant
of its statement. -/
noncomputable def IStmt.costWeight (tm te tb : ℕ) : IStmt LL H K → ℕ
  | .skip => 1
  | .letAt _ _ e s => 20 + tm + e.costWeight te + s.costWeight tm te tb
  | .comm _ _ _ e s => 30 + 3 * tm + e.costWeight te + s.costWeight tm te tb
  | .input _ _ s => 20 + tm + s.costWeight tm te tb
  | .output _ e s => 20 + 2 * tm + e.costWeight te + s.costWeight tm te tb
  | .relabel _ _ _ _ e s => 30 + 2 * tm + e.costWeight te + s.costWeight tm te tb
  | .ite _ e s₁ s₂ s => 60 + 2 * tm + tb + e.costWeight te + 2 * s₁.parties.length +
      4 * (s₁.parties.length + s₂.parties.length) +
      2 * IStmt.parties.timedCost s₁ + 2 * IStmt.parties.timedCost s₂ +
      s₁.costWeight tm te tb + s₂.costWeight tm te tb + s.costWeight tm te tb
  | .blk b s =>
      20 + 2 * IStmt.parties.timedCost b + 4 * b.parties.length + b.costWeight tm te tb +
        s.costWeight tm te tb

/-- Computing the parties costs the same after a substitution. -/
theorem IStmt.parties_timedCost_subst (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    IStmt.parties.timedCost (s.subst x v) = IStmt.parties.timedCost s := by
  induction s <;> simp_all [IStmt.subst, IStmt.parties.timedCost, IStmt.parties_subst] <;>
    split_ifs <;> simp_all

/-- Substitution does not raise the weight of a statement. -/
theorem IStmt.costWeight_subst (tm te tb : ℕ) (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    (s.subst x v).costWeight tm te tb ≤ s.costWeight tm te tb := by
  induction s with
  | skip => simp [IStmt.subst, IStmt.costWeight]
  | letAt p y e t ih =>
    have := Expr.costWeight_subst te x v e
    simp only [IStmt.subst, IStmt.costWeight]
    split <;> omega
  | comm p q y e t ih =>
    have := Expr.costWeight_subst te x v e
    simp only [IStmt.subst, IStmt.costWeight]
    split <;> omega
  | input h y t ih =>
    simp only [IStmt.subst, IStmt.costWeight]
    split <;> omega
  | output h e t ih =>
    have := Expr.costWeight_subst te x v e
    simp only [IStmt.subst, IStmt.costWeight]
    omega
  | relabel p y k b e t ih =>
    have := Expr.costWeight_subst te x v e
    simp only [IStmt.subst, IStmt.costWeight]
    split <;> omega
  | ite p e s₁ s₂ t ih₁ ih₂ ih =>
    have := Expr.costWeight_subst te x v e
    simp only [IStmt.subst, IStmt.costWeight, IStmt.parties_subst, IStmt.parties_timedCost_subst]
    omega
  | blk b t ihb ih =>
    simp only [IStmt.subst, IStmt.costWeight, IStmt.parties_subst, IStmt.parties_timedCost_subst]
    omega

/-- The weight of a statement bounds a substitution in it. -/
theorem IStmt.subst_timedCost_le {te : ℕ} (tm tb : ℕ) (evalCost : LL.Op → List LL.Val → ℕ)
    (he : ∀ a b, evalCost a b ≤ te) (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    IStmt.subst.timedCost x v s ≤ s.costWeight tm te tb := by
  have hx := Expr.timedCosts_le evalCost he x v
  induction s with
  | skip => simp [IStmt.subst.timedCost, IStmt.costWeight]
  | letAt _ _ e _ ih =>
    have := hx e
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    split <;> omega
  | comm _ _ _ e _ ih =>
    have := hx e
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    split <;> omega
  | input _ _ _ ih =>
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    split <;> omega
  | output _ e _ ih =>
    have := hx e
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    omega
  | relabel _ _ _ _ e _ ih =>
    have := hx e
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    split <;> omega
  | ite _ e _ _ _ ih₁ ih₂ ih =>
    have := hx e
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    omega
  | blk _ _ ihb ih =>
    simp only [IStmt.subst.timedCost, IStmt.costWeight]
    omega

/-- The invariant of a costed configuration (residual, input queues with their cost companion,
adversarial queues with theirs) after `i` activations: the weight of the residual is at most
`W`, the queues have at most `L + i` entries and their cost companions are at most `3 i`. -/
def IConf.CostInv (tm te tb W L i : ℕ)
    (c : IStmt LL H K × ((H → List LL.Val) × (H → ℕ)) ×
      (Party H K → List LL.Val) × (Party H K → ℕ)) : Prop :=
  c.1.costWeight tm te tb ≤ W ∧ (∀ h, (c.2.1.1 h).length ≤ L + i) ∧
    (∀ h, c.2.1.2 h ≤ 3 * i) ∧ (∀ p, (c.2.2.1 p).length ≤ L + i) ∧ ∀ p, c.2.2.2 p ≤ 3 * i

/-- The invariant of a costed configuration holds at every later activation count. -/
theorem IConf.CostInv.succ {tm te tb W L i : ℕ}
    {c : IStmt LL H K × ((H → List LL.Val) × (H → ℕ)) ×
      (Party H K → List LL.Val) × (Party H K → ℕ)}
    (h : IConf.CostInv tm te tb W L i c) : IConf.CostInv tm te tb W L (i + 1) c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, fun a => by have := h2 a; omega, fun a => by have := h3 a; omega,
    fun a => by have := h4 a; omega, fun a => by have := h5 a; omega⟩

section Graded

variable (mal : Party H K → Bool) (u : LL.Val) [DecidableEq H] [DecidableEq K]

/-- The weight of a statement bounds the cost of a step of any party on it, whatever the queues
and the leaked value. -/
theorem IStmt.stepWithL_timedCost_le (malCost : Party H K → ℕ)
    (evalCost : LL.Op → List LL.Val → ℕ) (toBoolCost : LL.Val → ℕ) {tm te tb : ℕ}
    (hm : ∀ a, malCost a ≤ tm) (he : ∀ a b, evalCost a b ≤ te) (hb : ∀ a, toBoolCost a ≤ tb)
    (cc : Bool) (r : Party H K) (lv : Option LL.Val) (iq aq : List LL.Val) (s : IStmt LL H K) :
    IStmt.stepWithL.timedCost mal malCost u cc r lv iq aq s evalCost toBoolCost ≤
      s.costWeight tm te tb := by
  have hs := fun (x : Var) (v : LL.Val) (t : IStmt LL H K) =>
    IStmt.subst_timedCost_le tm tb evalCost he x v t
  have hx := fun (e : Expr LL) => Expr.timedCosts_le evalCost he (0 : Var) u e
  have hbq : ∀ {α : Type} [BEq α] (l : List α), List.beq.timedCost l [] ≤ 1 := fun l => by
    cases l <;> simp [List.beq.timedCost]
  have hel : ∀ {α : Type} [BEq α] (a : α) (l : List α),
      List.elem.timedCost a l ≤ 4 * l.length + 1 := fun a l => List.elem.timedCost_le a l
  induction s generalizing iq aq with
  | skip => simp [IStmt.stepWithL.timedCost, IStmt.costWeight]
  | letAt p z e t ih =>
    have := hm p; have := hx e; have := ih iq aq
    simp only [IStmt.stepWithL.timedCost, IStmt.costWeight]
    grind
  | comm p q z e t ih =>
    have := hm p; have := hm q; have := hx e; have := ih iq aq
    simp only [IStmt.stepWithL.timedCost, IStmt.costWeight]
    grind
  | input h z t ih =>
    have := hm (.host h); have := ih iq aq
    cases iq <;> simp only [IStmt.stepWithL.timedCost, IStmt.costWeight] <;> grind
  | output h e t ih =>
    have := hm (.host h); have := hx e; have := ih iq aq
    simp only [IStmt.stepWithL.timedCost, IStmt.costWeight]
    grind
  | relabel p z k b e t ih =>
    have := hm p; have := hx e; have := ih iq aq
    cases aq <;> simp only [IStmt.stepWithL.timedCost, IStmt.costWeight] <;> grind
  | ite p e s₁ s₂ t ih₁ ih₂ ih =>
    have := hm p; have := hx e; have := ih iq aq
    simp only [IStmt.stepWithL.timedCost, IStmt.costWeight, List.append.timedCost_eq]
    grind
  | blk b t ihb ih =>
    have := ihb iq aq; have := ih iq aq
    simp only [IStmt.stepWithL.timedCost, IStmt.costWeight]
    grind

/-- A step of a party does not raise the weight of the statement, the cost and the number of its
parties, or the lengths of the queues. -/
theorem IStmt.costWeight_stepWithL (tm te tb : ℕ) {cc : Bool} {r : Party H K}
    {lv : Option LL.Val} {iq aq : List LL.Val} {s : IStmt LL H K} {y : IRes LL H K}
    (h : IStmt.stepWithL mal u cc r lv iq aq s = some y) :
    y.1.costWeight tm te tb ≤ s.costWeight tm te tb ∧
      IStmt.parties.timedCost y.1 ≤ IStmt.parties.timedCost s ∧
      y.1.parties.length ≤ s.parties.length ∧ y.2.1.length ≤ iq.length ∧
      y.2.2.1.length ≤ aq.length := by
  have hw := fun (x : Var) (v : LL.Val) (t : IStmt LL H K) =>
    IStmt.costWeight_subst tm te tb x v t
  induction s generalizing iq aq y with
  | skip => simp [IStmt.stepWithL] at h
  | letAt p z e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have := hw z w t
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, IStmt.parties_subst,
        IStmt.parties_timedCost_subst, List.length_cons]
      omega
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      have := ih hz
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, List.length_cons]
      omega
  | comm p q z e t ih =>
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWithL, ite_eq_left hr] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have := hw z w t
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, IStmt.parties_subst,
        IStmt.parties_timedCost_subst, List.length_cons]
      omega
    · by_cases hq : r = p ∨ r = q
      · simp [IStmt.stepWithL, hr, hq] at h
      · simp only [IStmt.stepWithL, hr, hq, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
        have := ih hz
        simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, List.length_cons]
        omega
  | input h₀ z t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      split_ifs at h
      · cases h
        have := hw z u t
        simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, IStmt.parties_subst,
          IStmt.parties_timedCost_subst, List.length_cons]
        omega
      · split at h
        · cases h
        · cases h
          rename_i v vs
          have := hw z v t
          simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
            IStmt.parties_subst, IStmt.parties_timedCost_subst, List.length_cons]
          omega
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      have := ih hz
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, List.length_cons]
      omega
  | output h₀ e t ih =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, List.length_cons]
      omega
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      have := ih hz
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, List.length_cons]
      omega
  | relabel p z k b e t ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      have key : ∀ v, (t.subst z v).costWeight tm te tb ≤ t.costWeight tm te tb :=
        fun v => hw z v t
      split_ifs at h'
      · cases h'
        have := key w
        simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, IStmt.parties_subst,
          IStmt.parties_timedCost_subst, List.length_cons]
        omega
      · cases k with
        | declassify =>
          cases h'
          have := key (lv.getD w)
          simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
            IStmt.parties_subst, IStmt.parties_timedCost_subst, List.length_cons]
          omega
        | endorse =>
          cases aq with
          | nil => simp at h'
          | cons a ws =>
            cases h'
            have := key a
            simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
              IStmt.parties_subst, IStmt.parties_timedCost_subst, List.length_cons]
            omega
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
      have := ih hz
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost, List.length_cons]
      omega
  | ite p e s₁ s₂ t _ _ ih =>
    by_cases hr : r = p
    · simp only [IStmt.stepWithL, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
        List.append.timedCost_eq, List.length_cons, List.length_append, List.cons_append]
      split_ifs <;> omega
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWithL, hr, hm] at h
      · simp only [IStmt.stepWithL, hr, hm, ↓reduceIte] at h
        obtain ⟨-, z', hz, rfl⟩ := idelay_eq_some h
        have := ih hz
        simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
          List.append.timedCost_eq, List.length_cons, List.length_append, List.cons_append]
        omega
  | blk b t ihb iht =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWithL, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ihb hz
      simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
        List.append.timedCost_eq, List.length_append]
      omega
    · by_cases hc : (cc || decide (b.parties = [])) = true
      · simp only [IStmt.stepWithL, hb, hc, ↓reduceIte] at h
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        have := iht hz
        simp only [IStmt.costWeight, IStmt.parties, IStmt.parties.timedCost,
          List.append.timedCost_eq, List.length_append]
        omega
      · simp [IStmt.stepWithL, hb, hc] at h

/-- A step of a configuration does not raise the weight of its residual, and keeps its queues
within any common bound of their lengths. -/
theorem IConf.costWeight_stepWithL (tm te tb : ℕ) {cc : Bool} {r : Party H K}
    {lv : Option LL.Val} {c c' : IConf LL H K} {o : Option (IOut LL H K)} {B : ℕ}
    (h : IConf.stepWithL mal u cc r lv c = some (c', o))
    (hi : ∀ a, (c.inq a).length ≤ B) (ha : ∀ a, (c.advq a).length ≤ B) :
    c'.term.costWeight tm te tb ≤ c.term.costWeight tm te tb ∧
      (∀ a, (c'.inq a).length ≤ B) ∧ ∀ a, (c'.advq a).length ≤ B := by
  simp only [IConf.stepWithL, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, rfl, -⟩ := h
  obtain ⟨h1, -, -, h4, h5⟩ := IStmt.costWeight_stepWithL mal u tm te tb hy
  refine ⟨h1, fun a => ?_, fun a => ?_⟩
  · have : (hostQ c.inq r).length ≤ B := by cases r <;> simp [hostQ, hi]
    cases r with
    | host h₀ =>
      by_cases e : a = h₀
      · subst e; simp only [setHostQ, Function.update_self]; omega
      · simp only [setHostQ, Function.update_of_ne e]; exact hi a
    | ideal _ => simpa only [setHostQ] using hi a
  · by_cases e : a = r
    · subst e; simp only [Function.update_self]; have := ha a; omega
    · simp only [Function.update_of_ne e]; exact ha a

/-- The costed configuration after a step of a party, with cost companions zero, satisfies the
invariant one activation later. -/
theorem IConf.CostInv.stepWithL {tm te tb W L i : ℕ}
    {c : IStmt LL H K × ((H → List LL.Val) × (H → ℕ)) ×
      (Party H K → List LL.Val) × (Party H K → ℕ)}
    (hs : IConf.CostInv tm te tb W L i c) {p : Party H K} {lv : Option LL.Val}
    {c' : IConf LL H K} {o : Option (IOut LL H K)}
    (h : IConf.stepWithL mal u true p lv ⟨c.1, c.2.1.1, c.2.2.1⟩ = some (c', o)) :
    IConf.CostInv tm te tb W L (i + 1)
      (c'.term, (fun a => c'.inq a, fun _ => 0), fun a => c'.advq a, fun _ => 0) := by
  obtain ⟨h1, h2, -, h4, -⟩ := hs
  obtain ⟨g1, g2, g3⟩ := IConf.costWeight_stepWithL mal u tm te tb h h2 h4
  exact ⟨g1.trans h1, fun a => by have := g2 a; dsimp only; omega, fun _ => Nat.zero_le _,
    fun a => by have := g3 a; dsimp only; omega, fun _ => Nat.zero_le _⟩

end Graded

end CatCrypt.SecureSynthesis
