/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Lean
public meta import Lean
public import CatCryptCore.Squirrel.Tactic.Deduce
public import CatCryptCore.Squirrel.CryptoRule.SideMap
public import CatCryptCore.Squirrel.Tactic.Attr
public meta import CatCryptCore.Squirrel.Tactic.Attr

/-!
# `sq_crypto`: the `crypto` rule of SquirrelLogic as a tactic

`sq_crypto` proves a goal `Indist P.sys Q.sys ε` by the `crypto` rule (`crypto_rule_le`) at a game
equivalence `E`:

* `E` is the equivalence of the bound, when `ε` is `fun _ Z => E.adv (…)`, or the argument of
  `sq_crypto E`;
* the simulator `D` is the simulator of the bound, when `ε` reads `D.oprot`, and otherwise the
  translation of the bi-term `#(P; Q)` (below);
* each goal `D.Deduces E.S P Inv` is closed by a deduction lemma given after `using` or
  registered with `@[sq_equiv]`; else, when `E.S` is the side of a slot specification
  (`EquivSide.ofTmpl`), by the procedure with a budget `SimProto.deduces_of_check_budget`, whose
  call bound `D.budget ≤ q` is closed from the context or by the budget of the raw form
  (`SimProto.budget_toRaw`); else by the procedure `SimProto.deduces_of_check` with the trivial
  invariant. The side conditions are closed by evaluation (`rfl`) after a case split on the
  actions;
* the bound `E.adv (D.oprot.reduction Z) ≤ ε ζ Z` is closed by `le_rfl` or by an advantage lemma
  registered with `@[sq_equiv]`.

Goals that these steps do not close are left to the user: typically the precondition of an
activation against a side whose oracle has a precondition (a used-offset check), which needs an
invariant of the history.

## The translation

The simulator term of the bi-term `#(u; v)` of a condition or output of `P` (on the left) and of
`Q` (on the right) is computed by structural recursion, as in the derivations of bi-deduction
(Baelde, Koutsos and Sauvage, CCS 2024, Fig. 6). At a node, for each oracle `o` of the interface
(a constructor without fields of `E.I.Orc`), the left template `E.L.tmpl o ix` is matched against
`u` and the right template `E.R.tmpl o ix` against `v`, with the offset `ix` a metavariable
(rule Oracle); on success the node is the call of `o` at `ix` on the translations of the matched
arguments, a variable bound on one side only being read from that side on both. Otherwise `u`
and `v` have the same head constructor of `STm` and equal non-term fields, and the node is that
constructor over the translations of the subterms (rules Name and FA). Terms are put in weak head
normal form at each node, so the protocol may be stated with definitions and matches on the
actions; the condition and output functions of the simulator are defined by cases on the
actions.

## Main results

* `SimProto.deduces_of_check_budget` — the deduction procedure against the side of a slot
  specification, with the call bound of the budget.
* `SimProto.deduces_of_check_budget_pre` — the same procedure against a side whose condition
  reads its cells, with the precondition at the enabled activations from the replayed state.
* `trans`, `tryOracle`, `structural` — the translation of a bi-term into a simulator term.
* `transSim` — the simulator of a bi-protocol, by cases on its actions.
* `sq_crypto` — the tactic.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.SimProto

open CatCrypt.Crypto.SquirrelLogic CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic

variable {N : NameSig} {F : FunSig N} {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ}
  {Ix : Orc → Type} [DecidableEq Orc] [∀ o, DecidableEq (Ix o)] {A : ActSig}

/-- **The deduction procedure against the side of a slot specification.** A simulator deduces
`P` against the side of the slot specification `T` when its budget is within the call bound of
every oracle, the templates of the side do not read the input, the checks `prevFreeB` and
`simNamesB` hold at every instance, its protocol terms on the side are the terms of `P`, it has
the dependencies of `P`, and the user part `SlotSpec.preU` of the precondition holds at every
call. The invariant is `budgetInv` at the reachability facts and the counters of the side. -/
theorem deduces_of_check_budget (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (D : SimProto (GameIface.raw X Orc arity Ix) A) (P : SqProto N F A)
    (hq : ∀ o, D.budget ≤ T.q o) (hS : DTm.TmplInputFree (EquivSide.ofTmpl T ρ nq hρ))
    (hfree : ∀ a i, ((D.cond a i).prevFreeB && (D.out a i).prevFreeB) = true)
    (hc : ∀ a i, (D.cond a i).proj (EquivSide.ofTmpl T ρ nq hρ) [] = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj (EquivSide.ofTmpl T ρ nq hρ) [] = P.out a i)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, ((D.cond a i).simNamesB (EquivSide.ofTmpl T ρ nq hρ).lens.owns &&
      (D.out a i).simNamesB (EquivSide.ofTmpl T ρ nq hρ).lens.owns) = true)
    (hU : ∀ k s o ix args, T.preU ρ nq k s o ix args) :
    D.Deduces (EquivSide.ofTmpl T ρ nq hρ) P
      (D.budgetInv (EquivSide.ofTmpl T ρ nq hρ) (fun ν => T.Reach ρ nq (T.lens.get ν))
        (T.cntSum ρ nq) D.budget fun _ _ => True) := by
  refine D.deduces_of_proj_budget T ρ nq hρ P _ hq hS (fun a i => ?_) hc ho hdep (fun a i => ?_)
    (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun ν h e _ _ => D.stepPreP_of_forall _ _ hU ν h e)
  · have h := hfree a i
    simp only [Bool.and_eq_true] at h
    exact ⟨DTm.prevFree_of_prevFreeB _ h.1, DTm.prevFree_of_prevFreeB _ h.2⟩
  · have h := hnames a i
    simp only [Bool.and_eq_true] at h
    exact ⟨DTm.simNames_of_simNamesB _ _ h.1, DTm.simNames_of_simNamesB _ _ h.2⟩

/-- **The deduction procedure against the side of a slot specification with game state.** As
`deduces_of_check_budget`, with the user part `SlotSpec.preU` of the precondition required only
at the calls of the enabled activations, from the replayed state (`SimProto.StepPreP`). A side
whose condition reads its cells (a used-offset flag) meets `preU` at the replayed states of the
protocol, not at every state. -/
theorem deduces_of_check_budget_pre (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (D : SimProto (GameIface.raw X Orc arity Ix) A) (P : SqProto N F A)
    (hq : ∀ o, D.budget ≤ T.q o) (hS : DTm.TmplInputFree (EquivSide.ofTmpl T ρ nq hρ))
    (hfree : ∀ a i, ((D.cond a i).prevFreeB && (D.out a i).prevFreeB) = true)
    (hc : ∀ a i, (D.cond a i).proj (EquivSide.ofTmpl T ρ nq hρ) [] = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj (EquivSide.ofTmpl T ρ nq hρ) [] = P.out a i)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, ((D.cond a i).simNamesB (EquivSide.ofTmpl T ρ nq hρ).lens.owns &&
      (D.out a i).simNamesB (EquivSide.ofTmpl T ρ nq hρ).lens.owns) = true)
    (hpre : ∀ ν h e, P.Enabled h e.act e.ix →
      D.StepPreP (EquivSide.ofTmpl T ρ nq hρ) (T.preU ρ nq) ν h e) :
    D.Deduces (EquivSide.ofTmpl T ρ nq hρ) P
      (D.budgetInv (EquivSide.ofTmpl T ρ nq hρ) (fun ν => T.Reach ρ nq (T.lens.get ν))
        (T.cntSum ρ nq) D.budget fun _ _ => True) := by
  refine D.deduces_of_proj_budget T ρ nq hρ P _ hq hS (fun a i => ?_) hc ho hdep (fun a i => ?_)
    (fun _ => trivial) (fun _ _ _ _ => trivial) (fun ν h e _ hen => hpre ν h e hen)
  · have h := hfree a i
    simp only [Bool.and_eq_true] at h
    exact ⟨DTm.prevFree_of_prevFreeB _ h.1, DTm.prevFree_of_prevFreeB _ h.2⟩
  · have h := hnames a i
    simp only [Bool.and_eq_true] at h
    exact ⟨DTm.simNames_of_simNamesB _ _ h.1, DTm.simNames_of_simNamesB _ _ h.2⟩

end CatCrypt.Crypto.SquirrelLogic.SimProto

meta section

namespace CatCrypt.Crypto.SquirrelLogic.SqCryptoTac

open Lean Meta Elab Tactic

/-- The data of a translation: the signatures, the interface, the actions, the equivalence and
the oracles of the interface. -/
structure TCtx where
  /-- The name signature. -/
  N : Expr
  /-- The function signature. -/
  F : Expr
  /-- The interface `E.I`. -/
  I : Expr
  /-- The action signature. -/
  A : Expr
  /-- The equivalence. -/
  E : Expr
  /-- The oracles of the interface. -/
  orcs : Array Expr

/-- The simulator-term constructor `c` over the fields `fs`. -/
def TCtx.dtm (c : TCtx) (ctor : Name) (fs : Array Expr) : Expr :=
  mkAppN (mkConst ctor) (#[c.N, c.F, c.I, c.A] ++ fs)

/-- Whether an expression is a term of `STm`. -/
def isSTm (e : Expr) : MetaM Bool := do
  return (← whnf (← inferType e)).isAppOf `CatCrypt.Crypto.SquirrelLogic.STm

/-- The value of a literal of `Fin n`. -/
def finVal (j : Expr) : MetaM Nat := do
  let v ← instantiateMVars (← whnf (← mkAppM ``Fin.val #[j]))
  let some k ← evalNat v | throwError "sq_crypto: the variable {j} of a template is not a literal"
  return k

/-- Match the template `pat` against the term `t`, extending the assignment `σ` of the
variables of the template; offsets in the template are metavariables assigned by unification. -/
partial def matchT (pat t : Expr) (σ : Array (Option Expr)) :
    MetaM (Option (Array (Option Expr))) := do
  let pat ← whnf pat
  if pat.isAppOf `CatCrypt.Crypto.SquirrelLogic.STm.var then
    let j ← finVal pat.appArg!
    if h : j < σ.size then
      match σ[j] with
      | none => return some (σ.set j (some t))
      | some t' => return if ← isDefEq t t' then some σ else none
    else return none
  let t ← whnf t
  let some cp := pat.getAppFn.constName? | return none
  let some ct := t.getAppFn.constName? | return none
  if cp != ct then return none
  let pa := pat.getAppArgs
  let ta := t.getAppArgs
  if pa.size != ta.size || pa.size < 3 then return none
  let mut σ := σ
  for k in [3:pa.size] do
    if ← isSTm ta[k]! then
      let some σ' ← matchT pa[k]! ta[k]! σ | return none
      σ := σ'
    else
      unless ← isDefEq pa[k]! ta[k]! do return none
  return some σ

/-- The arity of the oracle `o`. -/
def arityOf (c : TCtx) (o : Expr) : MetaM Nat := do
  let n ← instantiateMVars (← whnf (← mkAppM `CatCrypt.Crypto.SquirrelLogic.GameIface.arity
    #[c.I, o]))
  let some k ← evalNat n | throwError "sq_crypto: the arity of {o} is not a literal"
  return k

/-- The family `![a₀, …, aₙ₋₁]` of simulator terms. -/
def vecOf (c : TCtx) (as : List Expr) : MetaM Expr := do
  let ty := mkAppN (mkConst `CatCrypt.Crypto.SquirrelLogic.DTm) #[c.N, c.F, c.I, c.A]
  as.foldrM (fun a r => mkAppM ``Matrix.vecCons #[a, r])
    (← mkAppOptM ``Matrix.vecEmpty #[some ty])

/-- Assign an offset left open by the templates when its type has one element. -/
def closeOffset (ix : Expr) : MetaM Bool := do
  let ix ← instantiateMVars ix
  unless ix.hasExprMVar do return true
  let ty ← whnf (← inferType ix)
  if ty.isAppOf ``PUnit then
    return ← isDefEq ix (mkConst ``PUnit.unit ty.getAppFn.constLevels!)
  return false

mutual

/-- The simulator term of the bi-term `#(u; v)`. -/
partial def trans (c : TCtx) (u v : Expr) : MetaM Expr := do
  for o in c.orcs do
    if let some d ← tryOracle c o u v then return d
  structural c u v

/-- The call of the oracle `o` whose templates match `u` on the left and `v` on the right. -/
partial def tryOracle (c : TCtx) (o u v : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let n ← arityOf c o
    let ix ← mkFreshExprMVar (← mkAppM `CatCrypt.Crypto.SquirrelLogic.GameIface.Ix #[c.I, o])
    let L ← mkAppM `CatCrypt.Crypto.SquirrelLogic.GameEquiv.L #[c.E]
    let R ← mkAppM `CatCrypt.Crypto.SquirrelLogic.GameEquiv.R #[c.E]
    let tL ← mkAppM `CatCrypt.Crypto.SquirrelLogic.EquivSide.tmpl #[L, o, ix]
    let tR ← mkAppM `CatCrypt.Crypto.SquirrelLogic.EquivSide.tmpl #[R, o, ix]
    let none0 : Array (Option Expr) := Array.replicate n none
    let some σL ← matchT tL u none0 | s.restore; return none
    let some σR ← matchT tR v none0 | s.restore; return none
    unless ← closeOffset ix do s.restore; return none
    let ix ← instantiateMVars ix
    let mut args : List Expr := []
    for j in (List.range n).reverse do
      let a ← match σL[j]!, σR[j]! with
        | some a, some b => trans c a b
        | some a, none => trans c a a
        | none, some b => trans c b b
        | none, none => pure (c.dtm `CatCrypt.Crypto.SquirrelLogic.DTm.bool #[mkConst ``false])
      args := a :: args
    let fam ← vecOf c args
    return some (c.dtm `CatCrypt.Crypto.SquirrelLogic.DTm.call #[o, ix, fam])
  catch _ =>
    s.restore
    return none

/-- The simulator term of `#(u; v)` when no oracle matches: the common head constructor over
the simulator terms of the subterms. -/
partial def structural (c : TCtx) (u v : Expr) : MetaM Expr := do
  let u ← whnf u
  let v ← whnf v
  let some cu := u.getAppFn.constName?
    | throwError "sq_crypto: the term{indentExpr u}\nis not in constructor form"
  let some cv := v.getAppFn.constName?
    | throwError "sq_crypto: the term{indentExpr v}\nis not in constructor form"
  unless cu == cv && cu.getPrefix == `CatCrypt.Crypto.SquirrelLogic.STm &&
      cu != `CatCrypt.Crypto.SquirrelLogic.STm.var do
    throwError "sq_crypto: no oracle template matches the bi-term and its sides differ:\
      {indentExpr u}\nand{indentExpr v}"
  let ua := u.getAppArgs
  let va := v.getAppArgs
  let mut fs : Array Expr := #[]
  for k in [3:ua.size] do
    if ← isSTm ua[k]! then
      fs := fs.push (← trans c ua[k]! va[k]!)
    else
      unless ← isDefEq ua[k]! va[k]! do
        throwError "sq_crypto: the sides differ outside the oracle templates:{indentExpr u}\n\
          and{indentExpr v}"
      fs := fs.push ua[k]!
  let dc := `CatCrypt.Crypto.SquirrelLogic.DTm ++ (cu.componentsRev.head!)
  return c.dtm dc fs

end

/-- The oracles of the interface: the constructors without fields of `I.Orc`. -/
def oraclesOf (I : Expr) : MetaM (Array Expr) := do
  let ty ← whnf (← mkAppM `CatCrypt.Crypto.SquirrelLogic.GameIface.Orc #[I])
  let .const tn lvls := ty.getAppFn
    | throwError "sq_crypto: the oracles {ty} are not an inductive"
  let .inductInfo iv ← getConstInfo tn
    | throwError "sq_crypto: the oracles {ty} are not an inductive"
  let mut os := #[]
  for ctor in iv.ctors do
    let .ctorInfo ci ← getConstInfo ctor | continue
    if ci.numFields == 0 then
      os := os.push (mkAppN (mkConst ctor lvls) ty.getAppArgs)
  return os

/-- The function `(a : A.Act) → A.Ix a → DTm I A` whose value at an instance is the translation
of `#(f P a i; f Q a i)`, by cases on the action when the actions are an inductive type. -/
def transFun (c : TCtx) (proj : Name) (P Q : Expr) : MetaM Expr := do
  let dTy := mkAppN (mkConst `CatCrypt.Crypto.SquirrelLogic.DTm) #[c.N, c.F, c.I, c.A]
  let actTy ← mkAppM `CatCrypt.Crypto.SquirrelLogic.ActSig.Act #[c.A]
  let fTy ← withLocalDeclD `a actTy fun a => do
    let ixTy ← mkAppM `CatCrypt.Crypto.SquirrelLogic.ActSig.Ix #[c.A, a]
    mkForallFVars #[a] (← mkArrow ixTy dTy)
  let g ← mkFreshExprSyntheticOpaqueMVar fTy
  let (a, g1) ← g.mvarId!.intro1
  let subs ← try
      let cs ← g1.cases a
      pure (cs.map fun s => (s.mvarId, s.subst.apply (mkFVar a)))
    catch _ => pure #[(g1, mkFVar a)]
  for (sg, aE) in subs do
    let (i, sg') ← sg.intro1
    sg'.withContext do
      let u ← mkAppM proj #[P, aE, mkFVar i]
      let v ← mkAppM proj #[Q, aE, mkFVar i]
      let d ← trans c u v
      sg'.assign d
  instantiateMVars g

/-- The simulator of the bi-protocol `#(P; Q)` against the interface of `E`, stated over the
interface `I?` when it is given (an interface definitionally equal to that of `E`, such as the
interface of the simulator of the bound when `E` reads the simulator). -/
def transSim (N F A E P Q : Expr) (I? : Option Expr := none) : MetaM Expr := do
  let I ← match I? with
    | some I => pure I
    | none => mkAppM `CatCrypt.Crypto.SquirrelLogic.GameEquiv.I #[E]
  let c : TCtx := { N, F, I, A, E, orcs := ← oraclesOf I }
  let cond ← transFun c `CatCrypt.Crypto.SquirrelLogic.SqProto.cond P Q
  let out ← transFun c `CatCrypt.Crypto.SquirrelLogic.SqProto.out P Q
  let dep ← mkAppM `CatCrypt.Crypto.SquirrelLogic.SqProto.dep #[P]
  let D := mkAppN (mkConst `CatCrypt.Crypto.SquirrelLogic.SimProto.mk)
    #[N, F, I, A, cond, out, dep]
  check D
  return D

/-- Run `tac` on the goal `g` under its own heartbeat budget; keep the result only when it closes
`g` without logging an error. A failure, including a heartbeat timeout of `tac`, restores the
state and the message log and fails `tac` alone. -/
def tryClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let msgs := (← getThe Core.State).messages
  let hadErr := msgs.hasErrors
  let fail : TacticM Bool := do
    s.restore
    modifyThe Core.State fun st => { st with messages := msgs }
    return false
  tryCatchRuntimeEx
    (withCurrHeartbeats do
      setGoals [g]
      Term.withoutErrToSorry (evalTactic tac)
      if (← getGoals).isEmpty && !(← instantiateMVars (mkMVar g)).hasSyntheticSorry &&
          (hadErr || !(← getThe Core.State).messages.hasErrors) then
        return true
      fail)
    fun _ => fail

/-- Close a goal by the first tactic of `tacs` that closes it. -/
def closeBy (g : MVarId) (tacs : List (TSyntax `tactic)) : TacticM Bool := do
  for t in tacs do
    if ← tryClose g t then return true
  return false

/-- Apply the lemma `lem` to `g` and close every resulting goal from the context or by
evaluation. -/
def applyClosing (g : MVarId) (lem : Expr) : TacticM Bool := do
  let s ← saveState
  try
    let gs ← g.apply lem
    for g' in gs do
      unless ← g'.isAssigned do
        unless ← closeBy g' [← `(tactic| assumption), ← `(tactic| rfl),
            ← `(tactic| trivial), ← `(tactic| decide)] do
          s.restore
          return false
    return true
  catch _ =>
    s.restore
    return false

/-- The closing tactics of an instance check, after a case split on the actions. -/
def instTacs : TacticM (List (TSyntax `tactic)) := do
  return [← `(tactic| (intro a i; rfl)),
    ← `(tactic| (intro a i; cases a <;> rfl)),
    ← `(tactic| (intro a i; cases a <;> decide))]

/-- The closing tactics of the call-bound and precondition goals of the budget path: the call
bound `∀ o, D.budget ≤ T.q o` from the context or the budget of the raw form, the parameters
of the slots, and the user part of the precondition when the arguments are admitted and the
condition of every slot is `true`. -/
def budgetTacs : TacticM (List (TSyntax `tactic)) := do
  let br := mkIdent `CatCrypt.Crypto.SquirrelLogic.SimProto.budget_toRaw
  return [← `(tactic| exact fun _ => le_rfl),
    ← `(tactic| (intro o; rw [$br:ident])),
    ← `(tactic| (intro o; rw [$br:ident]; assumption)),
    ← `(tactic| (intro o; assumption)),
    ← `(tactic| exact fun _ _ _ _ _ => ⟨trivial, rfl⟩)]

/-- The definitions of the workspace in `e` that `simp` may unfold: the lens of a list of names
and the conjunction over `Fin n`, and the constants of `e`, and the constants of their values,
that are definitions under `CatCrypt` other than instances and auxiliary matchers. -/
def unfoldConsts (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let ok (n : Name) : MetaM Bool := do
    unless n.getRoot == `CatCrypt do return false
    if n.isInternal then return false
    if isInstanceCore env n then return false
    if (← isMatcher n) then return false
    match env.find? n with
    | some (.defnInfo _) => return true
    | _ => return false
  let mut out : Array Name := #[`CatCrypt.Crypto.SquirrelLogic.nameLens,
    `CatCrypt.Crypto.SquirrelLogic.DTm.allFin]
  for n in e.getUsedConstants do
    if (← ok n) && !out.contains n then
      out := out.push n
  for n in out do
    let some (.defnInfo v) := env.find? n | continue
    for n' in v.value.getUsedConstants do
      if (← ok n') && !out.contains n' then
        out := out.push n'
  return out

/-- The closing tactics of the name checks `simNamesB` against the side of a slot
specification, after a case split on the actions: first `simp` with the definitions of the goal,
the lens of a list of names, the conjunction over `Fin n` (`DTm.allFin`, which the name check of
an oracle call unfolds to), the lens of a slot specification, the raw form of a term and the names
of a symbol
(`prfNames`, when it is in the environment); then `simp` with the definitions of the goal and of
their values. The owned names of the side are a membership in its list of names, which
evaluation does not decide at an index variable. -/
def namesTacs (t : Expr) : TacticM (List (TSyntax `tactic)) := do
  let env ← getEnv
  let mut few : Array Name := #[`CatCrypt.Crypto.SquirrelLogic.nameLens,
    `CatCrypt.Crypto.SquirrelLogic.DTm.allFin, `CatCrypt.Crypto.SquirrelLogic.SlotSpec.lens,
    `CatCrypt.Crypto.SquirrelLogic.DTm.toRaw, `CatCrypt.Crypto.SquirrelLogic.prfNames]
  for n in t.getUsedConstants do
    if n.getRoot == `CatCrypt && !n.isInternal && !isInstanceCore env n &&
        !(← isMatcher n) && !few.contains n then
      if let some (.defnInfo _) := env.find? n then few := few.push n
  few := few.filter fun n => env.contains n
  let cheap ← few.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let lems ← (← unfoldConsts t).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  return [← `(tactic| (intro a i; cases a <;> simp [$cheap,*])),
    ← `(tactic| (intro a i; cases a <;> simp [$lems,*])),
    ← `(tactic| (intro a i; simp [$lems,*]))]

/-- Whether the conclusion of the goal `g`, under its binders, is an application of `n`. -/
def bodyIsApp (g : MVarId) (n : Name) : MetaM Bool := do
  let t ← instantiateMVars (← g.getType)
  forallTelescopeReducing t fun _ b => return b.isAppOf n

/-- Close a goal `∀ ν h e, P.Enabled h e.act e.ix → D.StepPreP S p ν h e` by a step-precondition
lemma registered with `@[sq_equiv]` at the head constant of the simulator `D`. -/
def closeStepPre (g : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    let (_, g1) ← g.intros
    let t ← whnfR (← instantiateMVars (← g1.getType))
    let args := t.getAppArgs
    if h : 5 < args.size then
      if let some hd ← simHead? args[5] then
        for n in ← sqEntries .stepPre hd do
          if ← applyClosing g1 (← mkConstWithFreshMVarLevels n) then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

/-- Apply the budget lemma `lem` to `g` and close its goals by evaluation, the call bound and the
precondition tactics; a goal of the precondition at the activations (`SimProto.StepPreP`) is
closed by a registered step-precondition lemma (`closeStepPre`) or left to the user. With `pre`,
the goal of the user part `SlotSpec.preU` of the precondition is tried first, by the instance
and precondition tactics without the `simp` closers; when they leave it open, return `none`
before any other goal is tried. Return the goals left. -/
def budgetPath (g : MVarId) (lem : Name) (pre : Bool := false) :
    TacticM (Option (List MVarId)) := do
  let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
  if pre then
    for g' in gs do
      if ← bodyIsApp g' `CatCrypt.Crypto.SquirrelLogic.SlotSpec.preU then
        unless ← closeBy g' ((← instTacs) ++ (← budgetTacs)) do return none
  let le ← `(tactic| exact fun _ => le_rfl)
  let mut rest := []
  for g' in gs do
    if ← g'.isAssigned then continue
    unless ← tryClose g' le do rest := rest ++ [g']
  let mut left := []
  for g' in rest do
    if ← g'.isAssigned then continue
    if ← bodyIsApp g' `CatCrypt.Crypto.SquirrelLogic.SimProto.StepPreP then
      unless ← closeStepPre g' do left := left ++ [g']
      continue
    let t ← instantiateMVars (← g'.getType)
    let closed ←
      if t.isAppOf `CatCrypt.Crypto.SquirrelLogic.DTm.TmplInputFree then
        closeBy g' [← `(tactic| (intro o ix ν inp ρ; rfl)),
          ← `(tactic| (intro o ix ν inp ρ; cases o <;> rfl))]
      else if t.isAppOfArity ``Eq 3 then
        closeBy g' [← `(tactic| rfl)]
      else if ← closeBy g' ((← instTacs) ++ (← budgetTacs)) then pure true
      else closeBy g' (← namesTacs t)
    unless closed do left := left ++ [g']
  return some left

/-- The budget path of `closeDeduces`: when the side of `g` is the side of a slot
specification, apply `SimProto.deduces_of_check_budget` and close its goals by evaluation, the
call bound and the precondition tactics. When the user part `SlotSpec.preU` of the precondition
is left open by the precondition tactics (a side whose condition reads its cells), which is
checked before the other goals, apply `SimProto.deduces_of_check_budget_pre` instead, which leaves
the precondition at the enabled activations from the replayed state. Return the goals left, or
`none` when the lemma does not apply. -/
def closeDeducesBudget (g : MVarId) : TacticM (Option (List MVarId)) := do
  let s ← saveState
  try
    if let some left ← budgetPath g
        `CatCrypt.Crypto.SquirrelLogic.SimProto.deduces_of_check_budget (pre := true) then
      return some left
    s.restore
    budgetPath g `CatCrypt.Crypto.SquirrelLogic.SimProto.deduces_of_check_budget_pre
  catch _ =>
    s.restore
    return none

/-- Close a goal `D.Deduces S P Inv`: by a lemma of `lems` or a registered deduction lemma of
the head of `D`, else, against the side of a slot specification, by
`SimProto.deduces_of_check_budget`, else by `SimProto.deduces_of_check`; return the goals
left. -/
def closeDeduces (g : MVarId) (lems : Array Expr) : TacticM (List MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  let args := ty.getAppArgs
  let mut cands := lems
  if h : 5 < args.size then
    if let some hd ← headConst? args[5] then
      for n in ← sqEntries .deduces hd do
        cands := cands.push (← mkConstWithFreshMVarLevels n)
  for lem in cands do
    if ← applyClosing g lem then return []
  if let some left ← closeDeducesBudget g then return left
  let gs ← g.apply (← mkConstWithFreshMVarLevels
    `CatCrypt.Crypto.SquirrelLogic.SimProto.deduces_of_check)
  let mut left := []
  for g' in gs do
    if ← g'.isAssigned then continue
    let t ← instantiateMVars (← g'.getType)
    let closed ←
      if t.isAppOf `CatCrypt.Crypto.SquirrelLogic.DTm.TmplInputFree then
        closeBy g' [← `(tactic| (intro o ix ν inp ρ; rfl)),
          ← `(tactic| (intro o ix ν inp ρ; cases o <;> rfl)),
          ← `(tactic| (intro o ix ν inp ρ; cases o <;>
              simp [CatCrypt.Crypto.SquirrelLogic.STm.eval]))]
      else if t.isAppOfArity ``Eq 3 then
        closeBy g' [← `(tactic| rfl)]
      else
        closeBy g' ((← instTacs) ++ [← `(tactic| exact fun ν h e _ =>
          CatCrypt.Crypto.SquirrelLogic.SimProto.stepPre_of_forall _
            (fun _ _ _ _ _ => trivial) _ ν h e)])
    unless closed do left := left ++ [g']
  return left

/-- Close the bound `∀ ζ Z, E.adv (D.oprot.reduction Z) ≤ ε ζ Z` by `le_rfl`, by one of the
lemmas `extra`, or by a registered advantage lemma of the head of `E`. -/
def closeBound (g : MVarId) (E : Expr) (extra : Array Name) : TacticM (List MVarId) := do
  if ← closeBy g [← `(tactic| exact fun _ _ => le_rfl)] then return []
  let reg ← match ← headConst? E with
    | some hd => sqEntries .adv hd
    | none => pure #[]
  for n in extra ++ reg do
    let lem := mkIdent n
    if ← closeBy g [← `(tactic| exact fun _ _ => le_of_eq ($lem ..)),
        ← `(tactic| exact fun _ _ => ($lem ..))] then
      return []
  return [g]

/-- The equivalence and the simulator read in the bound `fun _ Z => … E.adv (… D.oprot …)`. -/
def readBound (ε : Expr) : MetaM (Option Expr × Option Expr) := do
  lambdaTelescope ε fun xs body => do
    let body ← instantiateMVars body
    let free (e : Expr) : Bool := !xs.any fun x => e.containsFVar x.fvarId!
    let E := (body.find? fun e => e.isAppOf `CatCrypt.Crypto.SquirrelLogic.GameEquiv.adv).bind
      fun e => let a := e.getAppArgs; if a.size > 2 && free a[2]! then some a[2]! else none
    let D := (body.find? fun e => e.isAppOf `CatCrypt.Crypto.SquirrelLogic.SimProto.oprot).bind
      fun e => let a := e.getAppArgs; if a.size > 4 && free a[4]! then some a[4]! else none
    return (E, D)

/-- `sq_crypto [E] [using h₁, …]`: prove `Indist P.sys Q.sys ε` by the `crypto` rule at the
equivalence `E` (read in the bound when omitted), with the simulator of the bound or the
translation of `#(P; Q)`, closing the deduction goals by the lemmas `hᵢ`, the registered
deduction lemmas or the deduction procedure, and the bound by `le_rfl`, an advantage lemma
among the `hᵢ` or a registered one. Goals left open are returned to the user. -/
syntax (name := sqCrypto) "sq_crypto" (ppSpace colGt term)? (" using " term,+)? : tactic

@[tactic sqCrypto] def evalSqCrypto : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← whnfR (← g.getType))
  unless ty.isAppOfArity `CatCrypt.Crypto.UCTransparent.Realizes 7 do
    throwError "sq_crypto: the goal is not `Indist P.sys Q.sys ε`"
  let a := ty.getAppArgs
  let (R, I, ε) := (a[4]!, a[5]!, a[6]!)
  unless R.isAppOfArity `CatCrypt.Crypto.SquirrelLogic.SqProto.sys 4 &&
      I.isAppOfArity `CatCrypt.Crypto.SquirrelLogic.SqProto.sys 4 do
    throwError "sq_crypto: the goal is not `Indist P.sys Q.sys ε`"
  let (N, F, A, P, Q) := (R.getArg! 0, R.getArg! 1, R.getArg! 2, R.getArg! 3, I.getArg! 3)
  let (Eb, Db) ← readBound ε
  let E ← match stx[1].getOptional? with
    | some e =>
      let ety ← mkAppOptM `CatCrypt.Crypto.SquirrelLogic.GameEquiv #[some N, some F]
      let e ← elabTermEnsuringType e ety
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    | none => match Eb with
      | some e => pure e
      | none => throwError
          "sq_crypto: the bound names no equivalence `E.adv`; write `sq_crypto E`"
  let lemStx : Array Syntax := if stx[2].getNumArgs < 2 then #[] else stx[2][1].getSepArgs
  let lems ← lemStx.mapM fun t => do
    if t.isIdent then
      mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo t)
    else elabTerm t none
  let lemNames ← lemStx.filterMapM fun t => do
    if t.isIdent then return some (← realizeGlobalConstNoOverload t) else return none
  let D ← match Db with
    | some d =>
      let d ← instantiateMVars d
      if d.isMVar then
        let dTy ← whnfR (← instantiateMVars (← inferType d))
        let I? := if dTy.isAppOfArity `CatCrypt.Crypto.SquirrelLogic.SimProto 4 then
          some (dTy.getArg! 2) else none
        let D ← transSim N F A E P Q I?
        unless ← isDefEq d D do throwError "sq_crypto: cannot assign the simulator of the bound"
        pure (← instantiateMVars D)
      else pure d
    | none => transSim N F A E P Q
  let rule ← mkAppOptM `CatCrypt.Crypto.SquirrelLogic.crypto_rule_le
    #[some N, some F, some A, some E, some P, some Q, some D]
  let gs ← g.apply rule
  let mut left : List MVarId := []
  for g' in gs do
    if ← g'.isAssigned then continue
    let t ← instantiateMVars (← g'.getType)
    if t.isAppOf `CatCrypt.Crypto.SquirrelLogic.SimProto.Deduces then
      left := left ++ (← closeDeduces g' lems)
    else if t.isForall then
      left := left ++ (← closeBound g' E lemNames)
    else
      left := left ++ [g']
  setGoals left

end CatCrypt.Crypto.SquirrelLogic.SqCryptoTac
