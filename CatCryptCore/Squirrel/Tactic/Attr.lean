/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Lean

/-!
# The `sq_equiv` registry

The attribute `@[sq_equiv]` registers the lemmas of a game equivalence of the `crypto` rule of
SquirrelLogic for the tactic `sq_crypto` (`CatCrypt.Crypto.SquirrelLogic.Tactic.SqCrypto`). It
accepts two kinds of declaration:

* a deduction lemma, whose conclusion is `SimProto.Deduces S D P Inv`: `sq_crypto` applies it to
  a `Deduces` goal whose simulator has the head constant of `D`; it is the form for a simulator
  defined by recursion on the terms of an arbitrary protocol (`SqProto.ddhSim`,
  `SqProto.ccaSim`) or one whose precondition needs an invariant of the history;
* an advantage lemma, whose conclusion is `GameEquiv.adv E B = b` or `GameEquiv.adv E B ≤ b`:
  `sq_crypto` uses it to bound the advantage of the reduction by `b` when the equivalence has
  the head constant of `E`;
* a step-precondition lemma, whose conclusion is `SimProto.StepPreP S D p ν h e`: `sq_crypto`
  applies it to the precondition goal of an enabled activation that the deduction procedure
  against the side of a slot specification with game state leaves
  (`SimProto.deduces_of_check_budget_pre`), when the simulator has the head constant of `D`,
  read through its raw form `SimProto.toRaw`.

The module imports only `Lean`, so that a module registering its lemmas imports nothing else
of the tactic.

## Main results

* `SqKind`, `SqEntry`, `sqEquivExt` — the kinds of registered lemma and the environment extension.
* `simHead?` — the head constant of a simulator, through its raw form.
* `classifySq` — the kind and the indexing head constant of a declaration.
* `sqEntries` — the registered lemmas of a kind at a head constant.
-/

public section

meta section

namespace CatCrypt.Crypto.SquirrelLogic.SqCryptoTac

open Lean Meta

/-- The role of a declaration registered with `@[sq_equiv]`. -/
inductive SqKind where
  /-- A deduction lemma `SimProto.Deduces S D P Inv`. -/
  | deduces
  /-- An advantage lemma `GameEquiv.adv E B = b` or `GameEquiv.adv E B ≤ b`. -/
  | adv
  /-- A step-precondition lemma `SimProto.StepPreP S D p ν h e`. -/
  | stepPre
  deriving Inhabited, BEq

/-- A registered declaration: the head constant it is indexed by (the simulator of a deduction
lemma, the equivalence of an advantage lemma), its role and its name. -/
structure SqEntry where
  /-- The head constant of the simulator or of the equivalence. -/
  head : Name
  /-- The role of the declaration. -/
  kind : SqKind
  /-- The registered declaration. -/
  decl : Name
  deriving Inhabited

/-- The registry of `@[sq_equiv]` declarations. -/
initialize sqEquivExt : SimpleScopedEnvExtension SqEntry (Array SqEntry) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

/-- The head constant of a term, after unfolding reducible heads. -/
def headConst? (e : Expr) : MetaM (Option Name) := do
  return (← whnfR e).getAppFn.constName?

/-- The head constant of a simulator: the head constant of `D` for its raw form
`SimProto.toRaw X D`, the head constant of the term otherwise. -/
partial def simHead? (e : Expr) : MetaM (Option Name) := do
  let e ← whnfR e
  if e.isAppOf `CatCrypt.Crypto.SquirrelLogic.SimProto.toRaw && e.getAppNumArgs > 0 then
    return ← simHead? e.appArg!
  return e.getAppFn.constName?

/-- Classify a declaration for `@[sq_equiv]`, or fail with the accepted shapes. -/
def classifySq (decl : Name) : MetaM SqEntry := do
  let info ← getConstInfo decl
  forallTelescopeReducing info.type fun _ concl => do
    let concl ← whnfR concl
    if concl.isAppOf `CatCrypt.Crypto.SquirrelLogic.SimProto.StepPreP then
      let args := concl.getAppArgs
      -- `@SimProto.StepPreP N F I A S D p ν h e`
      if h : 5 < args.size then
        if let some hd ← simHead? args[5] then
          return { head := hd, kind := .stepPre, decl }
    if concl.isAppOf `CatCrypt.Crypto.SquirrelLogic.SimProto.Deduces then
      let args := concl.getAppArgs
      -- `@SimProto.Deduces N F I A S D P Inv`
      if h : 5 < args.size then
        if let some hd ← headConst? args[5] then
          return { head := hd, kind := .deduces, decl }
    if concl.isAppOfArity ``Eq 3 || concl.isAppOfArity ``LE.le 4 then
      let lhs := if concl.isAppOfArity ``Eq 3 then concl.appFn!.appArg! else
        concl.appFn!.appArg!
      if lhs.isAppOf `CatCrypt.Crypto.SquirrelLogic.GameEquiv.adv then
        let args := lhs.getAppArgs
        -- `@GameEquiv.adv N F E B`
        if h : 2 < args.size then
          if let some hd ← headConst? args[2] then
            return { head := hd, kind := .adv, decl }
    throwError "sq_equiv: `{decl}` is not a deduction lemma `SimProto.Deduces S D P Inv`, \
      an advantage lemma `GameEquiv.adv E B = b` / `GameEquiv.adv E B ≤ b` or a \
      step-precondition lemma `SimProto.StepPreP S D p ν h e` whose simulator or equivalence \
      is an application of a constant"

/-- `@[sq_equiv]` registers a deduction lemma or an advantage lemma of a game equivalence for
`sq_crypto`. -/
initialize registerBuiltinAttribute {
  name := `sq_equiv
  descr := "Register a deduction lemma or an advantage lemma of a game equivalence for \
    `sq_crypto`"
  add := fun decl _ kind => MetaM.run' do
    sqEquivExt.add (← classifySq decl) kind
  applicationTime := .afterTypeChecking
}

/-- The registered entries of a role whose head is `head`. -/
def sqEntries (kind : SqKind) (head : Name) : MetaM (Array Name) := do
  let st := sqEquivExt.getState (← getEnv)
  return (st.filter fun e => e.kind == kind && e.head == head).map (·.decl)

end CatCrypt.Crypto.SquirrelLogic.SqCryptoTac
