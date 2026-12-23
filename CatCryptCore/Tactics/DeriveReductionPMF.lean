/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DerivePMF
public import CatCryptCore.Crypto.SPCompPMF

/-!
# `derive_reduction` on reductions that lift a sampling program

With this module imported, `derive_reduction R` also takes a reduction `R` whose result is a
distribution `PMF α` written as a sampling program, or a computation `SPComp α` whose body is
`liftPMF p` of such a program `p` (a gap Diffie–Hellman adversary
`fun O X Y => liftPMF (out O X Y B)` that runs an oracle adversary `B` against the world of the
reduction). It derives `R` by the rule of `CatCryptCore.Tactics.DerivePMF`: `R.pmfTree`,
`R.dist_pmfTree`, the costed form `R.timed` and its erasure theorem `R.erase_timed`, so that each
sample is a `rand` node at its unit and each oracle call of the adversary is answered by the costed
program of the oracle's step.

A computation `R` whose body is `liftPMF p` is moreover certified as a callee of
`derive_reduction` (`certifyLift`): its computation tree `R.tree` is the sampling program
`R.pmfTree` read as a computation tree (`OracleAdv.toSPTree`, each `rand p k` node a `sampleDist`
node sampling from `p` at one unit), with the compile equation `R.compile_tree`, the costed form
`R.tree.timed` (the costed sampling program `R.pmfTree.timed` read the same way,
`OracleAdv.Timed.toSPTreeStep`) and its erasure theorem `R.tree.erase_timed`. A call `R x` under a
bind of another reduction is then reflected as the call `R.tree x` and priced by `R.tree.timed`.

A lift `liftPMF p` written inside the body of a reduction (the head of a bind, a branch) is
reflected by `reifyLift`: the lift is abstracted over the locals it mentions into an auxiliary
computation `B.tree.pmf_i`, which is derived by `derivePMF`, certified by `certifyLift`, and
called as a certified callee. `reifyLift` has the signature of a reflection hook of
`derive_reduction` at the head `liftPMF`.

The extension of `derive_reduction` is an elaborator of its syntax, tried before the elaborator
of `CatCryptCore.Tactics.DeriveReduction`; it declines any reduction that is not valued in `PMF`
and whose body is not `liftPMF p`, which that elaborator then derives or refuses.

## Main definitions

* `OracleAdv.toSPTree`, `OracleAdv.compile_toSPTree` — a sampling program over the empty
  interface as a computation tree, which compiles to the lift of its distribution
* `OracleAdv.Timed.toSPTree`, `OracleAdv.Timed.toSPTreeStep` — the same for costed trees, with
  the step costs kept, and its erasure theorem `OracleAdv.Timed.erase_toSPTreeStep`
* `certifyLift` — the certified-callee form of a computation `liftPMF p` derived by `derivePMF`
* `reifyLift` — the tree of a lift `liftPMF p` inside a reduction, by an auxiliary certified
  computation
* `elabDeriveReductionPMF` — `derive_reduction R` for a distribution-valued `R` or a computation
  `liftPMF p`, by `derivePMF` and `certifyLift`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CatCrypt.Core CatCrypt.Prob

/-- Sampling from the sub-distribution `p.map some` is the lift of `p`. -/
theorem liftSDistr_map_some_eq_liftPMF {β : Type} (p : PMF β) :
    liftSDistr (p.map some) = liftPMF p := by
  funext h
  simp only [liftSDistr, liftPMF, SDistr.bind, SDistr.pure, PMF.bind_map]
  rfl

namespace OracleAdv

variable {α : Type}

/-- A sampling program, an oracle tree over the empty interface, as a computation tree: each
`rand p k` node is a `sampleDist` node sampling from `p`. -/
noncomputable def toSPTree : OracleAdv Empty Empty α → SPTree α
  | ret a => .ret a
  | @rand _ _ _ β p k => .sampleDist β (p.map some) fun b => toSPTree (k b)
  | query d _ => d.elim

/-- The computation tree of a sampling program compiles to the lift of its distribution. -/
theorem compile_toSPTree (t : OracleAdv Empty Empty α) :
    (toSPTree t).compile = liftPMF t.dist := by
  induction t with
  | ret a => exact liftPMF_pure a
  | rand p k ih =>
    simp only [toSPTree, SPTree.compile, ih, liftSDistr_map_some_eq_liftPMF,
      liftPMF_bind_liftPMF, dist_rand]
  | query d _ _ => exact d.elim

namespace Timed

/-- A costed sampling program as a costed computation tree: each `rand p c k` node is a
`sampleDist` node sampling from `p` at the step cost `c`. -/
noncomputable def toSPTree : Timed Empty Empty α → SPTree.Timed α
  | ret a => .ret a
  | @rand _ _ _ β p c k => .sampleDist β (p.map some) c fun b => toSPTree (k b)
  | query d _ _ => d.elim

/-- A step-prefixed costed sampling program as a step-prefixed costed computation tree. -/
noncomputable def toSPTreeStep (x : ℕ × Timed Empty Empty α) : ℕ × SPTree.Timed α :=
  (x.1, toSPTree x.2)

/-- Erasing the step costs commutes with reading a sampling program as a computation tree. -/
theorem erase_toSPTree (t : Timed Empty Empty α) :
    (toSPTree t).erase = OracleAdv.toSPTree t.erase := by
  induction t with
  | ret a => simp only [toSPTree, SPTree.Timed.erase_ret, erase, OracleAdv.toSPTree]
  | rand p c k ih =>
    simp only [toSPTree, SPTree.Timed.erase_sampleDist, erase, OracleAdv.toSPTree, ih]
  | query d _ _ _ => exact d.elim

/-- The erasure of a step-prefixed costed sampling program read as a computation tree. -/
theorem erase_toSPTreeStep (x : ℕ × Timed Empty Empty α) :
    (toSPTreeStep x).2.erase = OracleAdv.toSPTree x.2.erase :=
  erase_toSPTree x.2

end Timed

end OracleAdv

end CatCrypt.Crypto

end

public section

meta section

namespace CatCrypt.Tactics.DerivePMF

open Lean Elab Command Meta Term
open CatCrypt.Tactics.DeriveTimed (addTimedDef registerCertified)

/-- The certified-callee form of a computation `c` whose body is `liftPMF p`, after `derivePMF`
has derived `c.pmfTree`, `c.dist_pmfTree`, `c.pmfTree.timed` and its erasure theorem (named by
`suffix`): the tree `c.tree xs := OracleAdv.toSPTree (c.pmfTree xs)`, the compile equation
`c.compile_tree : (c.tree xs).compile = c xs`, the costed form
`c.tree.timed xs' := OracleAdv.Timed.toSPTreeStep (c.pmfTree.timed xs')` and its erasure theorem
`c.tree.erase_timed`, and the registration of `c` as certified. Returns `false`, adding nothing,
when `c.pmfTree` takes binders after those of `c` (a field of a structure binder run against an
oracle), which a call of `c` does not supply. -/
def certifyLift (suffix c : Name) : TermElabM Bool := do
  let env ← getEnv
  let info ← getConstInfo c
  let lps := info.levelParams
  let levels := lps.map mkLevelParam
  let eraseSfx := Name.mkSimple ("erase_" ++ suffix.toString)
  let ptree := c ++ `pmfTree
  let tree := c ++ `tree
  let thm := c ++ `compile_tree
  let ttimed := tree ++ suffix
  for n in [tree, thm, ttimed, tree ++ eraseSfx] do
    if env.contains n then failP m!"`{n}` already exists"
  let some (_, value) ← etaValue c | return false
  let nxs ← lambdaTelescope value fun xs _ => pure xs.size
  let pInfo ← getConstInfo ptree
  let nbs ← forallTelescope pInfo.type fun bs _ => pure bs.size
  unless nbs == nxs do return false
  let pt := Lean.mkConst ptree levels
  -- `c.tree xs := OracleAdv.toSPTree (c.pmfTree xs)`.
  let tValue ← forallTelescope pInfo.type fun xs _ => do
    mkLambdaFVars xs (← mkAppM ``CatCrypt.Crypto.OracleAdv.toSPTree #[mkAppN pt xs])
  addTimedDef tree lps (← inferType tValue) tValue
  -- `c.compile_tree`, from `OracleAdv.compile_toSPTree` and `c.dist_pmfTree`.
  let dInfo ← getConstInfo (c ++ `dist_pmfTree)
  let (cType, cValue) ← forallTelescope dInfo.type fun xs eq => do
    let some (_, _, rhs) := eq.eq? | failP m!"internal: `{c ++ `dist_pmfTree}`"
    let call := mkAppN (Lean.mkConst tree levels) xs
    let lhs ← mkAppM ``CatCrypt.Core.SPTree.compile #[call]
    let h₁ ← mkAppM ``CatCrypt.Crypto.OracleAdv.compile_toSPTree #[mkAppN pt xs]
    let pf ← mkEqTrans h₁ (mkAppN (Lean.mkConst (c ++ `dist_pmfTree) levels) xs)
    return (← mkForallFVars xs (← mkEq lhs rhs), ← mkLambdaFVars xs pf)
  addThm thm lps cType cValue
  -- `c.tree.timed xs' := OracleAdv.Timed.toSPTreeStep (c.pmfTree.timed xs')`.
  let ptt := Lean.mkConst (ptree ++ suffix) levels
  let ttInfo ← getConstInfo (ptree ++ suffix)
  let ttValue ← forallTelescope ttInfo.type fun bs _ => do
    mkLambdaFVars bs (← mkAppM ``CatCrypt.Crypto.OracleAdv.Timed.toSPTreeStep #[mkAppN ptt bs])
  addTimedDef ttimed lps (← inferType ttValue) ttValue
  -- The field paths of the costed tree are those of `c.pmfTree.timed`: a caller passes the same
  -- companions. The value is copied, since a caller reads the tuple of paths from the body.
  if let some (.defnInfo fpInfo) := (← getEnv).find? (ptree ++ suffix ++ `fieldPaths) then
    addTimedDef (ttimed ++ `fieldPaths) fpInfo.levelParams fpInfo.type fpInfo.value
  -- `c.tree.erase_timed`, from `OracleAdv.Timed.erase_toSPTreeStep` and the erasure theorem of
  -- `c.pmfTree.timed`.
  let peInfo ← getConstInfo (ptree ++ eraseSfx)
  let (eType, eValue) ← forallTelescope peInfo.type fun bs eq => do
    let some (_, lhs, rhs) := eq.eq? | failP m!"internal: `{ptree ++ eraseSfx}`"
    let some x := lhs.find? (·.isAppOf (ptree ++ suffix))
      | failP m!"internal: `{ptree ++ eraseSfx}` does not erase `{ptree ++ suffix}`"
    unless rhs.isAppOf ptree do failP m!"internal: `{ptree ++ eraseSfx}`"
    let x' := mkAppN (Lean.mkConst ttimed levels) x.getAppArgs
    let lhs' ← mkAppM ``CatCrypt.Core.SPTree.Timed.erase #[← mkAppM ``Prod.snd #[x']]
    let rhs' := mkAppN (Lean.mkConst tree levels) rhs.getAppArgs
    let h₁ ← mkAppM ``CatCrypt.Crypto.OracleAdv.Timed.erase_toSPTreeStep #[x]
    let toT ← withLocalDeclD `t (← inferType rhs) fun t => do
      mkLambdaFVars #[t] (← mkAppM ``CatCrypt.Crypto.OracleAdv.toSPTree #[t])
    let h₂ ← mkCongrArg toT (mkAppN (Lean.mkConst (ptree ++ eraseSfx) levels) bs)
    let pf ← mkEqTrans h₁ h₂
    return (← mkForallFVars bs (← mkEq lhs' rhs'), ← mkLambdaFVars bs pf)
  addThm (tree ++ eraseSfx) lps eType eValue
  registerCertified c suffix
  return true

/-- The auxiliary computation `base.pmf_i := value` of a lift: the first `base.pmf_i` with the
same value, or a new one, derived by `derivePMF` and certified by `certifyLift`. -/
partial def liftAux (base : Name) (lps : List Name) (type value : Expr) : TermElabM Name := do
  let rec go (i : Nat) : TermElabM Name := do
    let n := base ++ Name.mkSimple s!"pmf_{i}"
    match (← getEnv).find? n with
    | some (.defnInfo d) =>
      if d.value == value then return n
      go (i + 1)
    | some _ => go (i + 1)
    | none =>
      addTimedDef n lps type value
      derivePMF `timed n .lift
      unless ← certifyLift `timed n do
        failP m!"the lift{indentExpr value}\nruns a field of a structure binder against an \
          oracle, which a call of its auxiliary computation does not supply"
      return n
  go 1

/-- The tree of a lift `e = liftPMF p : SPComp α` reached by the reflection of `derive_reduction`:
the lift abstracted over the locals it mentions into the auxiliary computation `B.tree.pmf_i`
(`liftAux`, `B.tree` the tree being derived), called as a certified callee
(`DeriveReduction.reifyRecCall`). `none` when `e` is not a lift, and when calls of certified
computations are unfolded (`derive_reduction.certifiedCalls` off), so that the last attempts of
`derive_reduction` do not reflect the lift again. -/
def reifyLift (ctx : CatCrypt.Tactics.DeriveReduction.RCtx) (e α : Expr) :
    TermElabM (Option Expr) := do
  unless ← CatCrypt.Tactics.DeriveReduction.certifiedCalls do return none
  let e ← instantiateMVars e
  unless e.isAppOfArity ``CatCrypt.Crypto.liftPMF 2 do return none
  let e ← zetaReduce e
  let xs ← CatCrypt.Tactics.DeriveReduction.closedFVars #[e]
  let value ← mkLambdaFVars xs e
  let type ← mkForallFVars xs (← inferType e)
  let lps := (collectLevelParams (collectLevelParams {} value) type).params.toList
  let aux ← liftAux ctx.base lps type value
  let call := mkAppN (Lean.mkConst aux (lps.map mkLevelParam)) xs
  some <$> CatCrypt.Tactics.DeriveReduction.reifyRecCall ctx call aux xs α

/-- `derive_reduction R` for a distribution-valued `R` or a computation whose body is
`liftPMF p`: the derivation of `derivePMF`, and for a computation its certified-callee form
(`certifyLift`). Any other reduction is left to the elaborator of `derive_reduction` in
`CatCryptCore.Tactics.DeriveReduction`. -/
@[command_elab CatCrypt.Tactics.DeriveReduction.deriveReductionCmd]
def elabDeriveReductionPMF : CommandElab := fun stx => do
  let suffix := if stx[1].getNumArgs == 5 then stx[1][3].getId else `timed
  let done ← liftTermElabM do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[2]
    let some sh ← shape? c | return false
    derivePMF suffix c sh
    if sh == .lift then discard <| certifyLift suffix c
    return true
  unless done do throwUnsupportedSyntax

end CatCrypt.Tactics.DerivePMF

end

end

/-- `reifyLift` at the type of a reflection hook, as `register_reify_hook` requires. -/
public meta def CatCrypt.Tactics.DerivePMF.reifyLiftHook :
    CatCrypt.Tactics.DeriveReduction.ReifyHook :=
  CatCrypt.Tactics.DerivePMF.reifyLift

register_reify_hook CatCrypt.Crypto.liftPMF CatCrypt.Tactics.DerivePMF.reifyLiftHook
