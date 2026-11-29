/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Lean
public import CatCryptCore.Refinement.WRPGradedLevel

/-!
# The `graded_level` registry and the laws of a graded level as tactic steps

The attribute `@[graded_level]` registers a definition whose type is `GradedLevel Hom Grade` or
`GradedLevelH Hom Grade`, possibly after parameters (the dimension of a channel, a monad with its
instance). A goal is a square of a registered level when it is the square `L.Sq g top bot`
unfolded: the definition of `L` and the projections `Sq`, `comp`, `hgrade` are unfolded and the
projections of the structure reduced, so that the goal `RefinesFamilyUpTo G F ε` is the square
`spcompLevel.Sq ε F G`, the goal `GSq ε a c` the square `(channelLevel d).Sq ε a c`, and the goal
`ucSdist f g ≤ ε` the square `(ucMetricLevel T).Sq ε f g`. The parameters of the level are found
by unification with the goal at reducible transparency, and its instance parameters that the goal
does not fix by instance search.

A law of the level (`id`, `mono`, `vcomp`, `hcomp`) is applied at such a goal with its statement
unfolded in the same way: its conclusion is unified with the goal at reducible transparency, and
its hypotheses become the new goals, stated in the form of the carrier. An object of the level that
no program determines (the single object of the channel level) is the default inhabitant of the
type of objects.

## Main definitions

* `gradedLevelExt`: the registry of graded levels.
* `recognize?`: the registered level of which a goal is a square.
* `applyLaw`: a law of a level applied at a goal, with its hypotheses as new goals.
* `wrp_upto_refl`, `wrp_upto_mono`, `wrp_upto_hcomp`, `wrp_upto_vcomp M`: the laws `id`, `mono`,
  `hcomp` and `vcomp` (through the middle program `M`) at a goal of a registered level.

## Search words

graded level, registry, attribute, graded double category, approximate refinement, hybrid
argument, vertical pasting, horizontal pasting, tactic
-/

public section

meta section

namespace CatCrypt.Refinement.WRPGradedRegistry

open Lean Meta Elab Tactic

/-- The registry of graded levels: the declarations tagged `@[graded_level]`. -/
initialize gradedLevelExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

/-- Whether the type of a declaration ends in `GradedLevelH …` (`some true`) or in
`GradedLevel …` (`some false`). -/
def levelKind? (ty : Expr) : MetaM (Option Bool) :=
  forallTelescopeReducing ty fun _ c => do
    let c ← whnfR c
    if c.isAppOfArity ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH 5 then
      return some true
    if c.isAppOfArity ``CatCrypt.Refinement.WRPGradedLevel.GradedLevel 5 then
      return some false
    return none

/-- `@[graded_level]` registers a definition of type `GradedLevel Hom Grade` or
`GradedLevelH Hom Grade`, possibly after parameters, for the graded refinement tactics. -/
initialize registerBuiltinAttribute {
  name := `graded_level
  descr := "Register a graded level for the graded refinement tactics"
  add := fun decl _ kind => MetaM.run' do
    let info ← getConstInfo decl
    unless info matches .defnInfo _ do
      throwError "graded_level: `{decl}` is not a definition"
    let some _ ← levelKind? info.type |
      throwError "graded_level: the type of `{decl}` is not `GradedLevel …` or `GradedLevelH …`"
    gradedLevelExt.add decl kind
  applicationTime := .afterTypeChecking
}

/-- A registered level instantiated at fresh metavariables: the declaration, the level term, its
parameters and their binders, whether it has horizontal composition, the arguments
`Obj Hom Grade` and the two instances of its type, and the universe levels of that type. -/
structure LevelInst where
  /-- The registered declaration. -/
  decl : Name
  /-- The level: the declaration applied to its parameters. -/
  level : Expr
  /-- The parameters of the declaration. -/
  params : Array Expr
  /-- The binders of the parameters. -/
  binders : Array BinderInfo
  /-- Whether the level has horizontal composition (`GradedLevelH`). -/
  isH : Bool
  /-- The arguments `Obj Hom Grade` and the two instances of the type of the level. -/
  tyArgs : Array Expr
  /-- The universe levels of the type of the level. -/
  us : List Level

/-- The underlying `GradedLevel` of a registered level. -/
def LevelInst.base (li : LevelInst) : Expr :=
  if li.isH then
    mkAppN (mkConst ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH.toGradedLevel li.us)
      (li.tyArgs.push li.level)
  else li.level

/-- The field `n` of a registered level: a field of `GradedLevelH` applied to the level, a field of
`GradedLevel` to its underlying `GradedLevel`. -/
def LevelInst.field (li : LevelInst) (n : Name) : Expr :=
  if n.getPrefix == ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH then
    mkAppN (mkConst n li.us) (li.tyArgs.push li.level)
  else
    mkAppN (mkConst n li.us) (li.tyArgs.push li.base)

/-- The registered declaration `decl` at fresh metavariables. -/
def instLevel (decl : Name) : MetaM LevelInst := do
  let c ← mkConstWithFreshMVarLevels decl
  let (params, binders, ty) ← forallMetaTelescopeReducing (← inferType c)
  let ty ← whnfR ty
  let .const n us := ty.getAppFn |
    throwError "graded_level: the type of `{decl}` is not a graded level"
  return { decl, level := mkAppN c params, params, binders,
           isH := n == ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH,
           tyArgs := ty.getAppArgs, us }

/-- The projections of a graded level that are unfolded in a statement. -/
def levelProjs : List Name :=
  [``CatCrypt.Refinement.WRPGradedLevel.GradedLevel.Sq,
   ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH.toGradedLevel,
   ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH.comp,
   ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH.hgrade]

/-- A statement about the level `decl` in the form of its carrier: the definition `decl` and the
projections `Sq`, `toGradedLevel`, `comp`, `hgrade` are unfolded, and the projections of the
structure and the beta redexes that this creates are reduced. -/
def unfoldLevel (decl : Name) (e : Expr) : MetaM Expr := do
  let e ← deltaExpand (← instantiateMVars e) fun n => n == decl || levelProjs.contains n
  Meta.transform e (post := fun e => return .done (← whnfCore e))

/-- Assign the instance parameters of a level that unification left open by instance search. -/
def synthParams (li : LevelInst) : MetaM Unit := do
  for x in li.params, bi in li.binders do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let inst ← synthInstance (← instantiateMVars (← inferType x))
      unless ← isDefEq x inst do
        throwError "graded_level: instance parameter{indentExpr x}"

/-- Assign each open metavariable among `ms` whose type is the type of objects of the level to the
default inhabitant of that type: an object that no program determines. -/
def fillObjects (li : LevelInst) (ms : Array Expr) : MetaM Unit := do
  let obj ← instantiateMVars li.tyArgs[0]!
  for m in ms do
    if !(← m.mvarId!.isAssigned) && (← instantiateMVars (← inferType m)) == obj then
      try
        let d ← mkAppOptM ``Inhabited.default #[obj, none]
        m.mvarId!.assign d
      catch _ => pure ()

/-- The registered level of which the type `ty` is a square, the latest registration first. -/
def recognize? (ty : Expr) : MetaM (Option LevelInst) := do
  let ty ← instantiateMVars ty
  for decl in (gradedLevelExt.getState (← getEnv)).reverse do
    let s ← saveState
    try
      let li ← instLevel decl
      let sq := li.field ``CatCrypt.Refinement.WRPGradedLevel.GradedLevel.Sq
      let (ms, _, _) ← forallMetaTelescope (← inferType sq)
      let pat ← unfoldLevel decl (mkAppN sq ms)
      if ← withReducible (isDefEq pat ty) then
        synthParams li
        fillObjects li ms
        return some { li with level := ← instantiateMVars li.level }
      s.restore
    catch _ => s.restore
  return none

/-- The law `n` of the level `li` applied at the goal `g`: its conclusion, unfolded to the
carrier, is unified with the goal at reducible transparency, then `inst` assigns chosen
arguments, and the explicit hypotheses left open are the new goals, with their statements
unfolded to the carrier, in the order of the law. -/
def applyLaw (li : LevelInst) (n : Name) (g : MVarId)
    (inst : Array Expr → TacticM Unit := fun _ => pure ()) : TacticM (List MVarId) :=
  g.withContext do
    let law := li.field n
    let (ms, bis, concl) ← forallMetaTelescope (← inferType law)
    let concl ← unfoldLevel li.decl concl
    let mut hyps := #[]
    for m in ms, bi in bis do
      if bi.isExplicit then
        hyps := hyps.push (m, ← unfoldLevel li.decl (← inferType m))
    unless ← withReducible (isDefEq concl (← g.getType)) do
      throwError "the law `{n}` does not apply at{indentExpr (← g.getType)}"
    inst ms
    fillObjects li ms
    let mut gs := #[]
    for (m, t) in hyps do
      unless ← m.mvarId!.isAssigned do
        let m' ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars t) (← g.getTag)
        m.mvarId!.assign m'
        gs := gs.push m'.mvarId!
    g.assign (mkAppN law ms)
    return gs.toList

/-- Run `k` at the main goal with the registered level of which it is a square, and replace the
main goal by the goals that `k` returns. -/
def withLevel (what : String) (k : LevelInst → MVarId → TacticM (List MVarId)) :
    TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let some li ← recognize? (← g.getType) |
      throwError "{what}: the goal is not a square of a registered graded level{indentExpr
        (← g.getType)}"
    replaceMainGoal (← k li g)

/-- `wrp_upto_refl` closes a square of grade `0` (or of an open grade) with equal top and bottom by
the law `id` of its registered level. -/
syntax (name := wrpUpToRefl) "wrp_upto_refl" : tactic

/-- The elaborator of `wrp_upto_refl`. -/
@[tactic wrpUpToRefl]
def evalWrpUpToRefl : Tactic := fun _ =>
  withLevel "wrp_upto_refl" fun li g =>
    applyLaw li ``CatCrypt.Refinement.WRPGradedLevel.GradedLevel.id g

/-- `wrp_upto_mono` reduces a square of grade `ε` to the comparison `e ≤ ε` (first goal) and the
square of an open grade `e` (second goal), by the law `mono` of its registered level. -/
syntax (name := wrpUpToMono) "wrp_upto_mono" : tactic

/-- The elaborator of `wrp_upto_mono`. -/
@[tactic wrpUpToMono]
def evalWrpUpToMono : Tactic := fun _ =>
  withLevel "wrp_upto_mono" fun li g => do
    let gs ← applyLaw li ``CatCrypt.Refinement.WRPGradedLevel.GradedLevel.mono g
    return gs.reverse

/-- `wrp_upto_hcomp` splits a square whose top and bottom are composites into the squares of the
two parts, by the law `hcomp` of its registered level; the grade is the grade map of the level at
the grades of the parts. -/
syntax (name := wrpUpToHcomp) "wrp_upto_hcomp" : tactic

/-- The elaborator of `wrp_upto_hcomp`. -/
@[tactic wrpUpToHcomp]
def evalWrpUpToHcomp : Tactic := fun _ =>
  withLevel "wrp_upto_hcomp" fun li g => do
    unless li.isH do
      throwError "wrp_upto_hcomp: the level `{li.decl}` has no horizontal composition"
    applyLaw li ``CatCrypt.Refinement.WRPGradedLevel.GradedLevelH.hcomp g

/-- `wrp_upto_vcomp M` splits a square from `top` down to `bot` into the squares from `top` down
to `M` and from `M` down to `bot`, by the law `vcomp` of its registered level; the grade is the sum
of the grades of the two hops. -/
syntax (name := wrpUpToVcomp) "wrp_upto_vcomp " term : tactic

/-- The elaborator of `wrp_upto_vcomp`. The middle program is the sixth argument of the law
`vcomp` (`{a b} {g₁ g₂} {f₁ f₂ f₃}`). -/
@[tactic wrpUpToVcomp]
def evalWrpUpToVcomp : Tactic := fun stx =>
  withLevel "wrp_upto_vcomp" fun li g =>
    applyLaw li ``CatCrypt.Refinement.WRPGradedLevel.GradedLevel.vcomp g fun ms => do
      let f₂ := ms[5]!
      let t := (← instantiateMVars (← inferType f₂)).headBeta
      let m ← Tactic.elabTermEnsuringType stx[1] t
      unless ← isDefEq f₂ m do
        throwError "wrp_upto_vcomp: the middle program{indentExpr m}\nis not of type{indentExpr t}"

end CatCrypt.Refinement.WRPGradedRegistry

end

end
