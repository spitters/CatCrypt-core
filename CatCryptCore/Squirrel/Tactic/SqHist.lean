/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.HistOrder
public import CatCryptCore.Squirrel.Tactic.Engine
public meta import CatCryptCore.Squirrel.Tactic.Engine

/-!
# `sq_hist`: history reasoning over the reachable histories of a protocol with cells

The tactic for the goals that Squirrel's `depends`, `executable`, `const` and `auto` close on
timestamp constraints, stated over the reachable histories of a protocol with cells
(`SqProtoS.Reach`):

* `depends`: `∃ inp out, ⟨b, j, inp, true, out⟩ ∈ pre` at a hypothesis `P.Reach ν (x :: pre)`
  with `x` executed, or `P.Reach ν h` and `z ∈ h` (`Reach.dependsOn_mem`,
  `Reach.dependsOn_mem_histBefore`, `Reach.dependsOn_mem_of_mem`); the dependency `P.DependsOn u v`
  or `P.dep a i b j = true` by `sq_hist_dep`: one dependency, or a chain along consecutive numbers
  bounded by a hypothesis `k < len` (`DependsOn.of_chain`), each step by a hypothesis, `rfl`,
  `decide`, a hint or `simp` with the hints.
* `executable`: `y.exec = true` for an entry older than an executed entry
  (`Reach.exec_of_cons`, `Reach.exec_of_mem_histBefore`, `Reach.exec_of_histExec`).
* `auto` on `τ < τ'`: `z ∈ histBefore h x` and linear facts, by the positions of the entries
  (`mem_histBefore_iff_idxOf`) and `omega`.
* `const`: `P.storeOf ν h r = P.storeOf ν (z :: histBefore h z) r` and its `cellVal` form
  (`storeOf_eq_cons_histBefore`): a newer entry has another instance
  (`key_ne_of_mem_histBefore`), and its update of `r` is `none` by `rfl`, `simp` or a hint
  applied to the inequality of the instances.

The distinctness of the entries of a reachable history (`SqProtoS.Reach.nodup`, where it is
imported) or a hypothesis `List.Nodup` gives the positions. The hints `sq_hist [t₁, …]` are terms:
lemmas for the dependencies of the protocol and for the cells an instance does not update.

## Main results

* `sq_hist_dep [hints]` — closes a dependency goal `P.DependsOn u v` or `P.dep a i b j = true`.
* `sq_hist [hints]` — closes a history goal of the table above.
-/

public section

meta section

namespace CatCrypt.Crypto.SquirrelLogic.SqTac

open Lean Meta Elab Tactic

/-- The hypotheses of the context of `g`, newest first. -/
def histHyps (g : MVarId) : MetaM (Array LocalDecl) := g.withContext do
  let mut out : Array LocalDecl := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do out := out.push d
  return out.reverse

/-- The hypotheses of `g` whose type, after instantiation, satisfies `p`. -/
def hypsWith (g : MVarId) (p : Expr → Bool) : MetaM (Array LocalDecl) := g.withContext do
  let mut out : Array LocalDecl := #[]
  for d in ← histHyps g do
    if p (← instantiateMVars d.type) then out := out.push d
  return out

/-- A reachability hypothesis `P.Reach ν h`. -/
def isReach (t : Expr) : Bool := t.isAppOf (sl `SqProtoS.Reach)

/-- A membership hypothesis `a ∈ l`. -/
def isMem (t : Expr) : Bool := t.isAppOfArity ``Membership.mem 5

/-- A strict inequality of natural numbers. -/
def isLt (t : Expr) : Bool := t.isAppOfArity ``LT.lt 4

/-- The term syntax of a hypothesis. -/
def hypStx (d : LocalDecl) : TacticM Term := Term.exprToSyntax d.toExpr

/-- The first of the tactics that closes the main goal; the goal is unchanged when none does. -/
def firstCloses (ts : Array (TSyntax `tactic)) : TacticM Bool := do
  let g ← getMainGoal
  for t in ts do
    if ← closesBy g t then return true
  return false

/-- The hints of the syntax `[t₁, …]` at position `i` of `stx`. -/
def hintsOf (stx : Syntax) (i : Nat) : Array Term :=
  if stx[i].getNumArgs > 1 then stx[i][1].getSepArgs.map (⟨·⟩) else #[]

/-- The attempts on a single dependency `P.dep a i b j = true`: a hypothesis, `rfl`, `decide`, the
hints and `simp` with the hints and the definitions of the protocols of the goal. -/
def depFactAttempts (hints : Array Term) (g : MVarId) : TacticM (Array (TSyntax `tactic)) := do
  let names ← defsOfGoal g
  let args := simpArgsOf names (hints.map (·.raw))
  let mut out : Array (TSyntax `tactic) :=
    #[← `(tactic| assumption), ← `(tactic| rfl), ← `(tactic| decide)]
  for t in hints do
    out := out.push (← `(tactic| exact $t))
    out := out.push (← `(tactic| (apply $t <;> first | rfl | assumption | omega)))
  out := out.push (← `(tactic| (simp only [$args,*]; done)))
  out := out.push (← `(tactic| (simp [$args,*]; done)))
  return out

/-- `sq_hist_dep [hints]`: closes `P.DependsOn u v` by one dependency or by a chain of
dependencies along consecutive numbers bounded by a hypothesis `k < len`, and `P.dep a i b j =
true` directly; each dependency by `rfl`, `decide`, a hint or `simp` with the hints and the
definitions of the protocols of the goal. Fails when no attempt closes the goal. -/
syntax (name := sqHistDep) "sq_hist_dep" (" [" term,* "]")? : tactic

/-- The attempts of `sq_hist_dep` on a goal `P.DependsOn u v` whose instances are written out:
the hints, one dependency, and for each hypothesis `hk : k < len` with `k` a variable of `u`, the
chain `DependsOn.of_chain` along the function `fun k hk => u`. -/
def dependsOnAttempts (hints : Array Term) (g : MVarId) : TacticM (Array (TSyntax `tactic)) :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let u := args[args.size - 2]!
    let facts ← depFactAttempts hints g
    let mut ts : Array (TSyntax `tactic) := #[← `(tactic| assumption)]
    for t in hints do ts := ts.push (← `(tactic| exact $t))
    for f in facts do
      ts := ts.push (← `(tactic|
        (apply CatCrypt.Crypto.SquirrelLogic.SqProtoS.DependsOn.of_dep; $f)))
    for d in ← hypsWith g isLt do
      let k := (← instantiateMVars d.type).getAppArgs[2]!
      unless k.isFVar do continue
      let fn ← mkLambdaFVars #[k, d.toExpr] u
      unless fn.isLambda && fn.bindingBody!.isLambda &&
          fn.bindingBody!.bindingBody!.hasLooseBVars do
        continue
      let fs ← Term.exprToSyntax fn
      let hk ← hypStx d
      for f in facts do
        ts := ts.push (← `(tactic|
          (refine CatCrypt.Crypto.SquirrelLogic.SqProtoS.DependsOn.of_chain _ $fs $hk ?_ ?_
           all_goals first | omega | (intro _ _ _; $f))))
    return ts

@[tactic sqHistDep] def evalSqHistDep : Tactic := fun stx => withMainContext do
  let hints := hintsOf stx 1
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  if ty.isAppOf (sl `SqProtoS.DependsOn) then
    evalTactic (← `(tactic| try dsimp only [CatCrypt.Crypto.SquirrelLogic.Entry.key]))
    let ts ← withMainContext do dependsOnAttempts hints (← getMainGoal)
    if ← withMainContext (firstCloses ts) then return
    throwError "sq_hist_dep: no dependency chain closes the goal"
  else
    if ← firstCloses (← depFactAttempts hints (← getMainGoal)) then return
    throwError "sq_hist_dep: the dependency is not closed"

/-- The attempts at the distinctness of the entries of the history `h` of a hypothesis `hR`. -/
def nodupAttempts (hR : Term) : TacticM (Array Term) := do
  return #[← `(($hR).nodup.of_map _), ← `(($hR).nodup)]

/-- The attempts of `sq_hist` on the main goal. -/
def histAttempts (hints : Array Term) (g : MVarId) : TacticM (Array (TSyntax `tactic)) := do
  let reach ← hypsWith g isReach
  let mems ← hypsWith g isMem
  let dep ← if hints.isEmpty then `(tactic| sq_hist_dep) else `(tactic| sq_hist_dep [$hints,*])
  let mut ts : Array (TSyntax `tactic) := #[← `(tactic| assumption), ← `(tactic| rfl)]
  -- `depends`: an executed instance follows the instances it depends on.
  for d in reach do
    let hR ← hypStx d
    ts := ts.push (← `(tactic|
      (refine CatCrypt.Crypto.SquirrelLogic.SqProtoS.Reach.dependsOn_mem $hR
        (by first | rfl | assumption) ?_
       $dep)))
    for z in mems do
      let hz ← hypStx z
      ts := ts.push (← `(tactic|
        (refine CatCrypt.Crypto.SquirrelLogic.SqProtoS.Reach.dependsOn_mem_histBefore $hR $hz
          (by first | rfl | assumption) ?_
         $dep)))
      ts := ts.push (← `(tactic|
        (refine CatCrypt.Crypto.SquirrelLogic.SqProtoS.Reach.dependsOn_mem_of_mem $hR $hz
          (by first | rfl | assumption) ?_
         $dep)))
  -- `executable`: the entries before an executed entry are executed.
  for d in reach do
    let hR ← hypStx d
    for y in mems do
      let hy ← hypStx y
      ts := ts.push (← `(tactic|
        exact CatCrypt.Crypto.SquirrelLogic.SqProtoS.Reach.exec_of_cons $hR
          (by first | rfl | assumption) _ $hy))
      for z in mems do
        let hz ← hypStx z
        ts := ts.push (← `(tactic|
          exact CatCrypt.Crypto.SquirrelLogic.SqProtoS.Reach.exec_of_mem_histBefore $hR $hz
            (by first | rfl | assumption) _ $hy))
      ts := ts.push (← `(tactic|
        exact CatCrypt.Crypto.SquirrelLogic.SqProtoS.Reach.exec_of_histExec $hR
          (by first | rfl | assumption) _ $hy))
  -- `const`: a cell that no newer executed entry writes keeps its value.
  let mut nds : Array Term := #[]
  for d in ← hypsWith g fun t => t.isAppOfArity ``List.Nodup 2 do nds := nds.push (← hypStx d)
  for d in reach do nds := nds ++ (← nodupAttempts (← hypStx d))
  let args := simpArgsOf #[] (hints.map (·.raw))
  let mut wr : Array (TSyntax `tactic) := #[← `(tactic| rfl), ← `(tactic| (simp [$args,*]; done))]
  for t in hints do
    wr := wr.push (← `(tactic| exact $t _ _ hne))
    wr := wr.push (← `(tactic| exact $t _ _ (Ne.symm hne)))
  for d in reach do
    let hR ← hypStx d
    for w in wr do
      for lem in #[`SqProtoS.cellVal_storeOf_eq_cons_histBefore,
          `SqProtoS.storeOf_eq_cons_histBefore] do
        let l := mkCIdent (sl lem)
        ts := ts.push (← `(tactic|
          (refine $l _ _ _ (($hR).nodup.of_map _) (by assumption) ?_
           intro _ hy hzy _
           have hne := CatCrypt.Crypto.SquirrelLogic.key_ne_of_mem_histBefore ($hR).nodup hy hzy
           $w)))
  -- `auto` on order constraints: positions and `omega`.
  for nd in nds do
    ts := ts.push (← `(tactic|
      (have hnd := $nd
       simp only [CatCrypt.Crypto.SquirrelLogic.mem_histBefore_iff_idxOf hnd] at *
       (try casesm* _ ∧ _)
       first
         | omega
         | (refine ⟨?_, ?_, ?_⟩ <;> first | assumption | omega))))
  ts := ts.push (← `(tactic| omega))
  return ts

/-- `sq_hist [hints]`: closes a history goal over the reachable histories of a protocol with cells
(the table of the module docstring) after introducing the hypotheses: a dependency of an executed
entry, the execution of an older entry, the constancy of a cell between two points, an order
constraint by positions and `omega`. The hints are lemmas for the dependencies of the protocol
and for the cells an instance does not update. Fails when no attempt closes the goal. -/
syntax (name := sqHist) "sq_hist" (" [" term,* "]")? : tactic

@[tactic sqHist] def evalSqHist : Tactic := fun stx => do
  let hints := hintsOf stx 1
  evalTactic (← `(tactic| intros))
  withMainContext do
    if ← firstCloses (← histAttempts hints (← getMainGoal)) then return
    throwError "sq_hist: no history step closes the goal"

end CatCrypt.Crypto.SquirrelLogic.SqTac
