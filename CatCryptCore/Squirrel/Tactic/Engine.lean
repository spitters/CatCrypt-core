/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Lean
public meta import Lean

/-!
# The rule application behind the step tactics of SquirrelLogic

`sq_rule [r₁, …] args (using h₁, …)?` applies the first of the rules `rᵢ` whose conclusion matches
a goal of the judgements `Indist P.sys Q.sys ε`, `Indist P.sysS Q.sysS ε`, `SqHolds`,
`SqHoldsH`, `SqHoldsHS`:

* the protocols of the rule are unified with those of the goal, then `(x := e)` assigns the binder
  `x` and the positional arguments assign the explicit binders that are neither propositions nor
  protocols, in order; `_` skips one;
* the formula and the bound of the rule are unified with those of the goal; a bound of the form
  `fun ζ Z => ?ε (T ζ) (f Z)` is solved by abstracting `f Z` and `T ζ` in the bound of the goal;
* a hypothesis of the rule is filled by a term after `using` of its type, or else by `closeSide`;
* when the formula or the bound does not unify, the rule is applied through a weakening
  (`SqHoldsH.weaken` and its variants), and the implication between the formulas and the
  inequality of the bounds become goals, each tried by `using`, `closeSide` and `closeBound`.

The rules are tried in three passes: formula and bound unified, formula unified, neither. A
hypothesis that is a judgement stays as a goal, as does any side condition that the attempts of
`closeSide` do not close.

## Main results

* `sq_rule` — the tactic.
* `sq_side` — a side condition, by `rfl`, `decide`, a case split on the actions and `simp` with
  the definitions of the protocols of the goal.
* `sq_expand` — the macros of a local formula unfolded in the goal and the context.
-/

public section

meta section

namespace CatCrypt.Crypto.SquirrelLogic.SqTac

open Lean Meta Elab Tactic

/-- The name `n` in the namespace of the logic. -/
def sl (n : Name) : Name := `CatCrypt.Crypto.SquirrelLogic ++ n

/-- The judgements of the logic: `equiv` and `equivS` are `Indist` of the systems `sys` and
`sysS` of two protocols, `realizes` is `Indist` of systems given by variables (a generic law of
`Indist`, which applies to both). -/
inductive Judg where
  | equiv | equivS | realizes | holdsH | holdsHS
  deriving BEq, Inhabited

/-- A rule of kind `r` applies to a goal of kind `g`. -/
def Judg.compat (r g : Judg) : Bool :=
  r == g || (r == .realizes && (g == .equiv || g == .equivS))

/-- A judgement: its kind and its last three arguments, the systems and the bound for a
realization, the protocol, the formula and the bound for a local judgement. -/
structure View where
  /-- The kind of the judgement. -/
  j : Judg
  /-- The last three arguments. -/
  a : Expr × Expr × Expr

/-- The judgement of a term whose head is a judgement constant; `SqHolds` is unfolded to
`SqHoldsH`. -/
def view? (e : Expr) : MetaM (Option View) := do
  let e ← instantiateMVars e
  let e ← if e.isAppOf (sl `SqHolds) then pure ((← unfoldDefinition? e).getD e) else pure e
  let e := e.headBeta
  let e ← if e.isAppOf `CatCrypt.Crypto.UCTransparent.Indist then whnfR e else pure e
  let last3 (args : Array Expr) : Expr × Expr × Expr :=
    (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
  if e.isAppOfArity `CatCrypt.Crypto.UCTransparent.Realizes 7 then
    let f := e.getArg! 4 |>.getAppFn
    if f.isConstOf (sl `SqProto.sys) then return some ⟨.equiv, last3 e.getAppArgs⟩
    if f.isConstOf (sl `SqProtoS.sysS) then return some ⟨.equivS, last3 e.getAppArgs⟩
    if f.isFVar || f.isMVar then return some ⟨.realizes, last3 e.getAppArgs⟩
    return none
  if e.isAppOfArity (sl `SqHoldsH) 6 then return some ⟨.holdsH, last3 e.getAppArgs⟩
  if e.isAppOfArity (sl `SqHoldsHS) 7 then return some ⟨.holdsHS, last3 e.getAppArgs⟩
  return none

/-- The weakening theorem of a judgement. -/
def weakenRule : Judg → Name
  | .equiv | .equivS | .realizes => `CatCrypt.Crypto.UCTransparent.Realizes.mono
  | .holdsH => sl `SqHoldsH.weaken
  | .holdsHS => sl `SqHoldsHS.weaken

/-- The head constants of the types of the definitions that a side condition unfolds. -/
def unfoldedHeads : List Name :=
  [`SqProto, `SqProtoS, `NameSig, `FunSig, `ActSig, `CellSig].map sl

/-- Whether a constant belongs to the library of the logic and is not one of its examples. -/
def isLibraryConst (c : Name) : Bool :=
  (`CatCrypt.Crypto.SquirrelLogic).isPrefixOf c &&
    !(`CatCrypt.Crypto.SquirrelLogic.Examples).isPrefixOf c

/-- The definitions outside the library in the term `e` whose result is a protocol or a
signature. -/
def collectDefs (e : Expr) : MetaM (Array Name) := do
  let mut out : Array Name := #[]
  for c in e.getUsedConstants do
    if isLibraryConst c then continue
    let some ci := (← getEnv).find? c | continue
    unless ci matches .defnInfo _ do continue
    let hd ← forallTelescope ci.type fun _ r => return r.getAppFn.constName?
    if let some h := hd then
      if unfoldedHeads.contains h then out := out.push c
  return out

/-- The definitions of the protocols of a goal and its context. -/
def defsOfGoal (g : MVarId) : MetaM (Array Name) := g.withContext do
  let mut out ← collectDefs (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    unless d.isAuxDecl do
      for c in ← collectDefs (← instantiateMVars d.type) do
        unless out.contains c do out := out.push c
  return out

/-- The fixed simplification set of the side conditions. -/
def baseSimp : List Name :=
  [`SqProto.outVal, `SqProto.condVal, `SqProto.mapOut, `SqProto.withOut, `STm.eval, `STm.occurs,
    `STm.nameFree, `STm.bind].map sl

/-- Case analysis on the variables of the context that range over actions. -/
partial def casesActs (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isAuxDecl then continue
    let t ← instantiateMVars d.type
    if t.isAppOf (sl `ActSig.Act) then
      let t' ← whnfD t
      if t'.getAppFn.isConst && (← isInductive t'.getAppFn.constName!) then
        let cs ← g.cases d.fvarId
        let mut out : List MVarId := []
        for c in cs do out := out ++ (← casesActs c.mvarId)
        return out
  return [g]

/-- `sq_cases_act`: case analysis on the variables of the context that range over actions. -/
syntax (name := sqCasesAct) "sq_cases_act" : tactic

@[tactic sqCasesAct] def evalSqCasesAct : Tactic := fun _ => do
  replaceMainGoal (← casesActs (← getMainGoal))

/-- The kinds of the elements of a `simp` argument list. -/
abbrev SimpElt := TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
  `Lean.Parser.Tactic.simpLemma]

/-- The `simp` arguments of a list of constant names and of extra terms. -/
def simpArgsOf (names : Array Name) (extra : Array Syntax) : Array SimpElt := Id.run do
  let mut out : Array SimpElt := #[]
  for n in names do
    out := out.push ⟨mkNode `Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, mkCIdent n]⟩
  for t in extra do
    out := out.push ⟨mkNode `Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, t]⟩
  return out

/-- Runs the tactic `t` on the goal `g`; on success with no goal left the state stays, otherwise
it is restored. -/
def closesBy (g : MVarId) (t : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let saved ← getGoals
  try
    setGoals [g]
    evalTactic t
    if (← getGoals).isEmpty then
      setGoals saved
      return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

/-- `sq_expand [lems]`: unfolds the macros of a local formula, the semantic evaluation of terms
and the protocols of the goal in the goal and the context. -/
syntax (name := sqExpand) "sq_expand" (" [" term,* "]")? : tactic

@[tactic sqExpand] def evalSqExpand : Tactic := fun stx => withMainContext do
  let extra := if stx[1].getNumArgs > 1 then stx[1][1].getSepArgs else #[]
  let names ← defsOfGoal (← getMainGoal)
  let macros := #[`freshFml, `condAgree, `SqProto.condVal, `SqProto.outVal, `STm.eval,
    `Msg.isTrue, `Msg.fst, `Msg.snd].map sl
  let args := simpArgsOf (macros ++ names) extra
  evalTactic (← `(tactic| try simp only [$args,*] at *))

/-- The attempts on a side condition. -/
def sideAttempts (args : Array SimpElt) : MetaM (Array (TSyntax `tactic)) := do
  let a₁ ← `(tactic| rfl)
  let a₂ ← `(tactic| decide)
  let a₃ ← `(tactic| (intros; rfl))
  let a₄ ← `(tactic| (intros; sq_cases_act <;> rfl))
  let a₅ ← `(tactic| (intros; simp [$args,*]; done))
  let a₆ ← `(tactic| (intros; sq_cases_act <;> (simp [$args,*]; done)))
  let a₇ ← `(tactic| (intro _ _ h; grind))
  let a₈ ← `(tactic| (intros; sq_expand; grind))
  return #[a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈]

/-- A side condition by the attempts of `sideAttempts`; a goal that none closes is returned. A
goal with a metavariable and a judgement are returned at once. -/
def closeSide (g : MVarId) (extra : Array Syntax) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasExprMVar then return [g]
  if (← view? ty).isSome then return [g]
  let names ← defsOfGoal g
  let attempts ← sideAttempts (simpArgsOf (baseSimp.toArray ++ names) extra)
  for t in attempts do
    if ← closesBy g t then return []
  return [g]

/-- An inequality of bounds: `le_rfl`, or `simp` with the definitions of the goal. -/
def closeBound (g : MVarId) (extra : Array Syntax) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasExprMVar then return [g]
  let names ← defsOfGoal g
  let args := simpArgsOf (baseSimp.toArray ++ names) extra
  let a₁ ← `(tactic| (intros; exact le_rfl))
  let a₂ ← `(tactic| (intros; simp [$args,*]; done))
  for t in #[a₁, a₂] do
    if ← closesBy g t then return []
  return [g]

/-- `sq_side [lems]`: closes a side condition of a rule by `rfl`, `decide`, a case split on the
actions and `simp`/`grind` with the definitions of the protocols of the goal and the lemmas;
leaves the goal unchanged when this fails. -/
syntax (name := sqSide) "sq_side" (" [" term,* "]")? : tactic

@[tactic sqSide] def evalSqSide : Tactic := fun stx => do
  let extra := if stx[1].getNumArgs > 1 then stx[1][1].getSepArgs else #[]
  replaceMainGoal (← closeSide (← getMainGoal) extra)

/-- The names of the leading binders of a type. -/
partial def binderNames (e : Expr) : Array Name :=
  match e with
  | .forallE n _ b _ => #[n] ++ binderNames b
  | _ => #[]

/-- Solves a bound `fun ζ Z => ?ε A B` against the bound `bg` of a goal, by abstracting `B` and
then `A` in the body of `bg`. -/
def solveHOBound (bc bg : Expr) : MetaM Bool := do
  let bc ← instantiateMVars bc
  lambdaBoundedTelescope bg 2 fun xs bodyG => do
    unless xs.size == 2 do return false
    let bodyC := (bc.beta xs).headBeta
    let f := bodyC.getAppFn
    let args := bodyC.getAppArgs
    unless f.isMVar && args.size == 2 do return false
    let bodyG ← instantiateMVars bodyG
    let absB ← kabstract bodyG args[1]!
    let tyB ← inferType args[1]!
    let inner := Expr.lam `Z tyB absB .default
    let absA ← kabstract inner args[0]!
    let ε := Expr.lam `ζ (mkSort 1) absA .default
    if ε.containsFVar xs[0]!.fvarId! || ε.containsFVar xs[1]!.fvarId! then return false
    isDefEq f ε

/-- One attempt of the rule `rule` at the goal `g`, with pass `mode`: `0` formula and bound
unified, `1` formula unified, `2` neither. The result is the remaining goals. -/
def tryRule (g : MVarId) (rule : Name) (args : Array Syntax) (named : Array (Name × Syntax))
    (lems : Array Syntax) (mode : Nat) : TacticM (List MVarId) := g.withContext do
  let c ← mkConstWithFreshMVarLevels rule
  let cty ← inferType c
  let names := binderNames cty
  let (xs, bis, concl) ← forallMetaTelescope cty
  let some vc ← view? concl | throwError "sq_rule: the conclusion of {rule} is not a judgement"
  let gty ← instantiateMVars (← whnfR (← g.getType))
  let some vg ← view? gty | throwError "sq_rule: the goal is not a judgement"
  unless Judg.compat vc.j vg.j do throwError "sq_rule: {rule} does not apply to this judgement"
  let isEquiv := vc.j == .equiv || vc.j == .equivS || vc.j == .realizes
  for (n, s) in named do
    let some i := names.findIdx? (· == n) | throwError "sq_rule: {rule} has no binder {n}"
    let e ← elabTermEnsuringType s (← instantiateMVars (← inferType xs[i]!))
    unless ← isDefEq xs[i]! e do throwError "sq_rule: cannot assign {n}"
  discard <| isDefEq vc.a.1 vg.a.1
  if isEquiv then discard <| isDefEq vc.a.2.1 vg.a.2.1
  let namedNames := named.map (·.1)
  let mut pos := 0
  for i in [0:xs.size] do
    if bis[i]! != .default || namedNames.contains names[i]! then continue
    let ty ← instantiateMVars (← inferType xs[i]!)
    if ← isProp ty then continue
    if unfoldedHeads.contains (ty.getAppFn.constName?.getD .anonymous) then continue
    if pos ≥ args.size then break
    let s := args[pos]!
    pos := pos + 1
    unless s.isOfKind ``Lean.Parser.Term.hole do
      let e ← elabTermEnsuringType s ty
      unless ← isDefEq xs[i]! e do throwError "sq_rule: argument {pos} does not fit"
  unless pos == args.size do throwError "sq_rule: too many arguments for {rule}"
  unless ← isDefEq vc.a.1 vg.a.1 do throwError "sq_rule: the protocol does not unify"
  if isEquiv then
    unless ← isDefEq vc.a.2.1 vg.a.2.1 do throwError "sq_rule: the protocol does not unify"
  let fOk ← if isEquiv then pure true else isDefEq vc.a.2.1 vg.a.2.1
  let mut bOk ← isDefEq vc.a.2.2 vg.a.2.2
  unless bOk do bOk ← solveHOBound vc.a.2.2 vg.a.2.2
  if mode == 0 && !(fOk && bOk) then throwError "sq_rule: formula or bound does not unify"
  if mode == 1 && !fOk then throwError "sq_rule: formula does not unify"
  Lean.Elab.Tactic.classical do
    for x in xs do
      if ← x.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType x)
      if (← isClass? ty).isSome then
        if let .some inst ← trySynthInstance ty then discard <| isDefEq x inst
  -- the terms after `using`, in the order of the hypotheses
  let mut used : Array Bool := lems.map fun _ => false
  for i in [0:xs.size] do
    if ← xs[i]!.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType xs[i]!)
    unless ← isProp ty do continue
    for j in [0:lems.size] do
      if used[j]! then continue
      let s ← saveState
      try
        let e ← elabTermEnsuringType lems[j]! ty
        unless ← isDefEq xs[i]! e do throwError "no"
        used := used.set! j true
        break
      catch _ => s.restore
  let leftLems := (lems.zip used).filterMap fun (l, u) => if u then none else some l
  let t := mkAppN c xs
  let mut weak : List MVarId := []
  if fOk && bOk then
    g.assign t
  else
    let wk ← mkConstWithFreshMVarLevels (weakenRule vc.j)
    let (ys, wbis, wc) ← forallMetaTelescope (← inferType wk)
    let hIdx := (wbis.findIdx? (· == .default)).get!
    unless ← isDefEq (← inferType ys[hIdx]!) (← inferType t) do
      throwError "sq_rule: the weakening does not apply"
    ys[hIdx]!.mvarId!.assign t
    unless ← isDefEq wc (← g.getType) do throwError "sq_rule: the weakening does not apply"
    g.assign (mkAppN wk ys)
    for i in [hIdx + 1:ys.size] do
      if wbis[i]! == .default then weak := weak ++ [ys[i]!.mvarId!]
  let mut left : List MVarId := []
  for x in xs do
    let m := x.mvarId!
    if ← m.isAssigned then continue
    if ← isProp (← instantiateMVars (← m.getType)) then
      left := left ++ (← closeSide m #[])
    else
      left := left ++ [m]
  -- the goals of the weakening: for a local judgement the implication comes first
  let mut out : List MVarId := []
  let mut isImp := !isEquiv
  for m in weak do
    if ← m.isAssigned then continue
    m.headBetaType
    let tm ← instantiateMVars (← m.getType)
    if isImp then
      isImp := false
      let triv ← `(tactic| exact fun _ _ _ h => h)
      if ← closesBy m triv then continue
      let mut closed := false
      for l in leftLems do
        let s' ← saveState
        try
          let e ← elabTermEnsuringType l tm
          m.assign e
          closed := true
          break
        catch _ => s'.restore
      unless closed do out := out ++ [m]
    else
      out := out ++ (← closeBound m #[])
  return left ++ out

/-- An argument of a rule: `(x := e)` or a positional term. -/
syntax sqArg := atomic(Lean.Parser.Term.namedArgument) <|> term:max

/-- The terms that fill the hypotheses of a rule. -/
syntax sqUsing := " using " term,+

/-- `sq_rule [r₁, …] a₁ … (x := e) … using h₁, …`: applies the first rule `rᵢ` that matches the
goal, in the three passes described in the module documentation. -/
syntax (name := sqRule) "sq_rule" " [" ident,+ "]" (ppSpace colGt sqArg)* (sqUsing)? : tactic

@[tactic sqRule] def evalSqRule : Tactic := fun stx => withMainContext do
  let env ← getEnv
  let rules := (stx[2].getSepArgs.map (·.getId.eraseMacroScopes)).filter env.contains
  if rules.isEmpty then throwError "sq_rule: no rule of the list is imported"
  let goalTy ← instantiateMVars (← whnfR (← (← getMainGoal).getType))
  let some vg ← view? goalTy | throwError "sq_rule: the goal is not a judgement"
  let rules ← rules.filterM fun r => do
    let ci ← getConstInfo r
    forallTelescope ci.type fun _ body => do
      return match ← view? body with
        | some vc => Judg.compat vc.j vg.j
        | none => false
  if rules.isEmpty then throwError "sq_rule: no rule of the list concludes this judgement"
  let mut pos : Array Syntax := #[]
  let mut named : Array (Name × Syntax) := #[]
  for a in stx[4].getArgs do
    let inner := a[0]
    if inner.isOfKind ``Lean.Parser.Term.namedArgument then
      named := named.push (inner[1].getId.eraseMacroScopes, inner[3])
    else
      pos := pos.push inner
  let lems : Array Syntax := if stx[5].isNone then #[] else stx[5][0][1].getSepArgs
  let g ← getMainGoal
  let mut lastErr : Option Exception := none
  for mode in [0, 1, 2] do
    for r in rules do
      let s ← saveState
      try
        let gs ← Tactic.withoutRecover (tryRule g r pos named lems mode)
        replaceMainGoal gs
        return
      catch e =>
        lastErr := some e
        s.restore
  match lastErr with
  | some e => throw e
  | none => throwError "sq_rule: no rule"

end CatCrypt.Crypto.SquirrelLogic.SqTac
