/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Lean
public import CatCryptCore.Crypto.UCSimulatorCost
public import CatCryptCore.Crypto.SizeBoundedUC
public import CatCryptCore.Core.SPTreeTimedOps
import all CatCryptCore.Core.SPTreeTimed

/-!
# Bounded families of continuation times of costed trees and costed simulators

Every node `sampleDist γ μ c k` of a costed tree whose erasure samples only from finite types
(`SPTree.FinBranch`) has a family `c b + time (k b)` of finitely many values, which is bounded
(`SPTree.Timed.timeBdd_of_finBranch`). The procedure `CatCrypt.Tactics.TimeBdd.solve` proves
`TimeBdd` of a costed tree, of a costed one-call or multi-call hybrid machine and of a costed
simulator through this fact: it reads the tree node by node, unfolding definitions one step at a
time, and asks of each `sampleDist` node an instance `Finite γ`; a goal it has no rule for is
passed to a callback, which `derive_simulator` uses to state the finite branching of a costed
binder, or the `TimeBdd` of a costed machine binder, as a hypothesis of a time theorem.

## Main definitions

* `CatCrypt.Tactics.TimeBdd.solve`: the procedure.
* `time_bdd`: the tactic.

## Main results

* `SPTree.Timed.timeBdd_of_finBranch`: a costed tree whose erasure has finite branching has
  bounded families of continuation times.
* `SPTree.Timed.finBranch_erase_bind`: finite branching of the erasure is kept by the costed bind.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Core.SPTree.Timed

variable {α β : Type}

/-- A costed tree whose erasure samples only from finite types (`SPTree.FinBranch`) has bounded
families of continuation times. -/
theorem timeBdd_of_finBranch (t : SPTree.Timed α) (h : t.erase.FinBranch) : t.TimeBdd := by
  induction t with
  | ret a => trivial
  | sample γ fγ nγ c k ih => exact fun b => ih b (h b)
  | sampleDist γ μ c k ih =>
    have := h.1
    exact ⟨(Set.finite_range _).bddAbove, fun b => ih b (h.2 b)⟩
  | get l c k ih => exact fun v => ih v (h v)
  | set l v c t ih => exact ih h
  | fail => trivial
  | load h₀ c t ih => exact ih h

/-- The costed bind of trees whose erasures have finite branching has an erasure of finite
branching. -/
theorem finBranch_erase_bind {t : SPTree.Timed α} {f : α → ℕ × SPTree.Timed β}
    (ht : t.erase.FinBranch) (hf : ∀ a, (f a).2.erase.FinBranch) :
    (t.bind f).2.erase.FinBranch := by
  rw [erase_bind]
  exact SPTree.FinBranch.bind ht hf

/-- The erasure of a costed `ret` has finite branching. -/
theorem finBranch_erase_ret (a : α) : (SPTree.Timed.ret a).erase.FinBranch :=
  trivial

/-- The erasure of a costed `sample` node has finite branching if every branch has. -/
theorem finBranch_erase_sample (γ : Type) (fγ : Fintype γ) (nγ : Nonempty γ) (c : γ → ℕ)
    {k : γ → SPTree.Timed α} (h : ∀ b, (k b).erase.FinBranch) :
    (SPTree.Timed.sample γ fγ nγ c k).erase.FinBranch :=
  h

/-- The erasure of a costed `sampleDist` node over a finite type has finite branching if every
branch has. -/
theorem finBranch_erase_sampleDist (γ : Type) (μ : CatCrypt.Prob.SDistr γ) (c : γ → ℕ)
    {k : γ → SPTree.Timed α} (hγ : Finite γ) (h : ∀ b, (k b).erase.FinBranch) :
    (SPTree.Timed.sampleDist γ μ c k).erase.FinBranch :=
  ⟨hγ, h⟩

/-- The erasure of a costed `get` node has finite branching if every branch has. -/
theorem finBranch_erase_get (l : Location) (c : l.ty → ℕ) {k : l.ty → SPTree.Timed α}
    (h : ∀ v, (k v).erase.FinBranch) : (SPTree.Timed.get l c k).erase.FinBranch :=
  h

/-- The erasure of a costed `set` node has finite branching if its continuation has. -/
theorem finBranch_erase_set (l : Location) (v : l.ty) (c : ℕ) {t : SPTree.Timed α}
    (h : t.erase.FinBranch) : (SPTree.Timed.set l v c t).erase.FinBranch :=
  h

/-- The erasure of a costed `fail` has finite branching. -/
theorem finBranch_erase_fail : (SPTree.Timed.fail : SPTree.Timed α).erase.FinBranch :=
  trivial

/-- The erasure of a costed `load` node has finite branching if its continuation has. -/
theorem finBranch_erase_load (h₀ : Heap) (c : ℕ) {t : SPTree.Timed α}
    (h : t.erase.FinBranch) : (SPTree.Timed.load h₀ c t).erase.FinBranch :=
  h

end CatCrypt.Core.SPTree.Timed

meta section

namespace CatCrypt.Tactics.TimeBdd

open Lean Meta Elab Tactic
open CatCrypt.Core CatCrypt.Crypto.UCTransparent

/-- The depth bound of `solve`: the number of nodes, unfoldings and splits it performs on one
branch. -/
def maxDepth : Nat := 2048

/-- The name of `Hybrid.Timed.TimeBdd`, which a module after this one defines. -/
def hybridTimeBddName : Name := `CatCrypt.Crypto.UCTransparent.Hybrid.Timed.TimeBdd

/-- Close `g` by a local hypothesis, applied to fresh arguments. -/
def closeByHyp (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let s ← saveState
    try
      let gs ← g.apply d.toExpr
      if gs.isEmpty then return true
      s.restore
    catch _ => s.restore
  return false

/-- One step of head reduction of a tree: `whnfCore`, then the structure argument of a
projection reduced by one step, then one delta step. A projection `(t.bind f).2` of a costed
bind is not reduced. -/
partial def stepHead (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  let .const f _ := e.getAppFn | return none
  let args := e.getAppArgs
  if let some info ← getProjectionFnInfo? f then
    let i := info.numParams
    if h : i < args.size then
      let s := args[i]
      if s.getAppFn.isConstOf ``SPTree.Timed.bind then return none
      if ← isConstructorApp s then return ← unfoldDefinition? e
      if let some s' ← stepHead s then return some (mkAppN e.getAppFn (args.set! i s'))
    return none
  if f == ``SPTree.Timed.bind then return none
  unfoldDefinition? e

/-- The constructors of `SPTree.Timed`. -/
def treeCtors : Array Name :=
  #[``SPTree.Timed.ret, ``SPTree.Timed.sample, ``SPTree.Timed.sampleDist, ``SPTree.Timed.get,
    ``SPTree.Timed.set, ``SPTree.Timed.fail, ``SPTree.Timed.load]

/-- The lemma proving finite branching of the erasure of a tree with head constructor `f`. -/
def ctorLemma? (f : Name) : Option Name :=
  if f == ``SPTree.Timed.ret then some ``SPTree.Timed.finBranch_erase_ret
  else if f == ``SPTree.Timed.sample then some ``SPTree.Timed.finBranch_erase_sample
  else if f == ``SPTree.Timed.sampleDist then some ``SPTree.Timed.finBranch_erase_sampleDist
  else if f == ``SPTree.Timed.get then some ``SPTree.Timed.finBranch_erase_get
  else if f == ``SPTree.Timed.set then some ``SPTree.Timed.finBranch_erase_set
  else if f == ``SPTree.Timed.fail then some ``SPTree.Timed.finBranch_erase_fail
  else if f == ``SPTree.Timed.load then some ``SPTree.Timed.finBranch_erase_load
  else none

/-- The tree `t` of a goal `SPTree.FinBranch (SPTree.Timed.erase t)`. -/
def finBranchTree? (tgt : Expr) : Option Expr :=
  if tgt.isAppOfArity ``SPTree.FinBranch 2 then
    let e := tgt.appArg!
    if e.isAppOfArity ``SPTree.Timed.erase 2 then some e.appArg! else none
  else none

mutual

/-- Prove `TimeBdd` of a costed tree, hybrid machine or simulator, or `FinBranch` of the
erasure of a costed tree (see the module docstring). A goal is first passed to `onOpen`, which
closes it or returns `false`. -/
partial def solve (onOpen : MVarId → MetaM Bool) (g : MVarId) (fuel : Nat) : MetaM Unit :=
  g.withContext do
  if fuel == 0 then
    throwError "time_bdd: no proof within the depth bound at{indentExpr (← g.getType)}"
  let tgt ← Core.betaReduce (← whnfR (← instantiateMVars (← g.getType)))
  if tgt.isForall then
    let (_, g') ← g.intro1P
    return ← solve onOpen g' (fuel - 1)
  if tgt.isAppOfArity ``And 2 then
    for g' in ← g.apply (mkConst ``And.intro) do solve onOpen g' (fuel - 1)
    return
  if tgt.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return
  if tgt.isAppOfArity ``Finite 1 then
    g.assign (← synthInstance tgt)
    return
  if ← onOpen g then return
  if ← closeByHyp g then return
  if let some t := finBranchTree? tgt then
    return ← solveTree onOpen g tgt t fuel
  if tgt.isAppOf ``SPTree.Timed.TimeBdd then
    for g' in ← g.apply (← mkConstWithFreshMVarLevels ``SPTree.Timed.timeBdd_of_finBranch) do
      solve onOpen g' (fuel - 1)
    return
  if tgt.isAppOf ``MultiHybrid.Timed.TimeBdd then
    let X ← whnfR tgt.appArg!
    if X.isAppOf ``MultiHybrid.Timed.tensor then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``MultiHybrid.Timed.tensor_timeBdd)
      for g' in gs do
        unless ← g'.isAssigned do solve onOpen g' (fuel - 1)
      return
  if tgt.isAppOf ``Simulator.Timed.TimeBdd then
    let T ← whnfD tgt.appArg!
    let tgt' ← whnfCore (← unfoldDefinition? (mkApp tgt.appFn! T)).get!
    return ← solve onOpen (← g.replaceTargetDefEq tgt') (fuel - 1)
  if tgt.isAppOf ``MultiHybrid.Timed.TimeBdd || tgt.isAppOf hybridTimeBddName then
    let some tgt' ← unfoldDefinition? tgt | throwError "time_bdd: unfold{indentExpr tgt}"
    return ← solve onOpen (← g.replaceTargetDefEq tgt') (fuel - 1)
  throwError "time_bdd: no rule for{indentExpr tgt}"

/-- Prove `FinBranch (erase t)` at the goal `g` with target `tgt`. -/
partial def solveTree (onOpen : MVarId → MetaM Bool) (g : MVarId) (tgt t : Expr) (fuel : Nat) :
    MetaM Unit := do
  let t := t.headBeta
  if let .const f _ := t.getAppFn then
    if let some lem := ctorLemma? f then
      for g' in ← g.apply (← mkConstWithFreshMVarLevels lem) do
        unless ← g'.isAssigned do solve onOpen g' (fuel - 1)
      return
  if t.isAppOfArity ``Prod.snd 3 && t.appArg!.isAppOf ``SPTree.Timed.bind then
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``SPTree.Timed.finBranch_erase_bind)
    for g' in gs do
      unless ← g'.isAssigned do solve onOpen g' (fuel - 1)
    return
  if let some t' ← stepHead t then
    let tgt' := mkApp tgt.appFn! (mkApp tgt.appArg!.appFn! t')
    return ← solve onOpen (← g.replaceTargetDefEq tgt') (fuel - 1)
  if let some gs ← splitTarget? g then
    for g' in gs do solve onOpen g' (fuel - 1)
    return
  throwError "time_bdd: no rule for the tree{indentExpr t}"

end

/-- `time_bdd` proves `SPTree.Timed.TimeBdd t`, `MultiHybrid.Timed.TimeBdd A`,
`Hybrid.Timed.TimeBdd A` and `Simulator.Timed.TimeBdd T` of derived costed forms from finite
branching of their trees, and `SPTree.FinBranch t.erase` of a costed tree `t` (see the module
docstring). -/
syntax (name := timeBddStx) "time_bdd" : tactic

/-- Elaborate `time_bdd`. -/
@[tactic timeBddStx] def evalTimeBdd : Tactic := fun _ => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  solve (fun _ => pure false) g maxDepth
  setGoals rest

end CatCrypt.Tactics.TimeBdd

end
