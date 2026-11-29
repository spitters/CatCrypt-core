/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Hax.HaxTransfer

/-!
# Descent rules for extracted case analysis and runtime helpers

Leaf rules of `transfer_guard_leaf`, so that `param_guard` descends through the `match`es and
the runtime helpers of code extracted by hax.

* Case analysis: a `match` with one discriminant `d` on the extracted side, on an `Option`, an
  `Except` or a pair (the destructuring `let (a, b) := e`), is related to a model value `T` by
  a case analysis on a model value `m` with `Related encD m d`: for each constructor `c`, the
  model value at `m := c` is related to the extracted `match` at `d := encD c`, both reduced.
  The model value `m` is the discriminant of a model `match`, or a subterm of `T` of the same
  type former as `d`, and the encoding `encD` is found by instance resolution from the
  registered squares. A pair `match` with no related model value is reduced by structure eta,
  to the alternative applied to the projections of `d`.
* Identity helpers: `Hax.clone`, `Hax.deref` and `Hax.to_vec` are the identity.
* Boolean and comparison helpers: `Hax.band`, `Hax.bor`, `Hax.bnot` along the identity of
  `Bool`, and `Hax.lt`, `Hax.le`, `Hax.gt`, `Hax.ge` against `decide` of the model comparison,
  along the identity and along `Int.ofNat`.

Each leaf rule checks the head of the extracted side before it applies and ends in a guard
goal.

## Main results

* `rcongrCases`: a value defined by case analysis on `m` is related to an extracted value
  defined by case analysis on a related `d`, from the related branches.
* `rcongrClone`, `rcongrDeref`, `rcongrToVec`: the identity helpers.
* `bandRelatedFun2`, `borRelatedFun2`, `bnotRelatedFun`: the Boolean helpers.
* `rcongrLt`, `rcongrLe`, `rcongrGt`, `rcongrGe` and their `Int.ofNat` forms: the comparisons.

## Tactics

* `hax_match_leaf`: the case-analysis rule as a leaf of `transfer_guard_leaf`.
* `transfer_extracted_head c`: fails unless the goal is `Related enc t x` with `x` an
  application of the constant `c`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.HaxTransfer

open Transfer Hax

universe u v w

/-! ## Case analysis -/

/-- **Case analysis.** A model value `M m` is related to an extracted value `E d` when the
    discriminants are related along `encD` and `M z` is related to `E (encD z)` for every `z`. -/
theorem rcongrCases {D δ : Type u} {B β : Type v} {encD : D → δ} {enc : B → β}
    (M : D → B) (E : δ → β) {m : D} {d : δ} (hd : Related encD m d)
    (h : ∀ z, Related enc (M z) (E (encD z))) : Related enc (M m) (E d) where
  rel := by rw [← hd.rel]; exact (h m).rel

/-- The result encoding of a registered square of the unary functions `f` and `g`. -/
class SquareEnc {A α : Type u} {B β : Type v} (f : A → B) (g : α → β) where
  /-- The result encoding of the square. -/
  enc : B → β

/-- The result encoding of a registered square of the binary functions `f` and `g`. -/
class SquareEnc2 {A α : Type u} {B β : Type v} {C γ : Type w} (f : A → B → C)
    (g : α → β → γ) where
  /-- The result encoding of the square. -/
  enc : C → γ

/-- An encoding `enc` with a registered or derivable `Related enc m d`. -/
class RelatedEnc {D δ : Type u} (m : D) (d : δ) where
  /-- The encoding. -/
  enc : D → δ

set_option synthInstance.checkSynthOrder false in
/-- The result encoding of a guarded unary square. -/
instance squareEncOfOn {A α : Type u} {B β : Type v} {encA : A → α} {encB : B → β}
    {P : A → Prop} {f : A → B} {g : α → β} [RelatedFunOn encA encB P f g] : SquareEnc f g :=
  ⟨encB⟩

set_option synthInstance.checkSynthOrder false in
/-- The result encoding of a guarded binary square. -/
instance squareEnc2OfOn {A α : Type u} {B β : Type v} {C γ : Type w} {encA : A → α}
    {encB : B → β} {encC : C → γ} {P : A → B → Prop} {f : A → B → C} {g : α → β → γ}
    [RelatedFun2On encA encB encC P f g] : SquareEnc2 f g :=
  ⟨encC⟩

set_option synthInstance.checkSynthOrder false in
/-- The encoding of a registered `Related enc m d`. -/
instance relatedEncOf {D δ : Type u} {enc : D → δ} {m : D} {d : δ} [Related enc m d] :
    RelatedEnc m d :=
  ⟨enc⟩

open Lean Elab Tactic Meta

/-- The discriminant of a `match` with one discriminant, and the `match` as a function of its
    discriminant. -/
meta def haxMatchDiscr? (e : Expr) : MetaM (Option (Expr × (Expr → Expr))) := do
  let some app ← matchMatcherApp? e | return none
  unless app.discrs.size == 1 do return none
  return some (app.discrs[0]!, fun z => { app with discrs := #[z] }.toExpr)

/-- One step of `match` reduction at default transparency; `e` itself when it does not
    reduce. -/
meta def haxReduceMatch (e : Expr) : MetaM Expr := do
  unless (← matchMatcherApp? e).isSome do return e
  match ← withTransparency .default (reduceMatcher? e) with
  | .reduced r => return r.headBeta
  | _ => return e

/-- The model values that may be the counterpart of an extracted discriminant of type
    former `head`: the discriminant of a model `match` first, then the subterms of `t` without
    loose bound variables whose type has the head `head`, outermost first, constructor
    applications excluded. -/
meta def haxModelDiscrs (t : Expr) (head : Name) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  if let some (m, _) ← haxMatchDiscr? t then out := out.push m
  let mut todo : Array Expr := #[t]
  let mut seen : Std.HashSet Expr := {}
  while h : 0 < todo.size do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if out.size ≥ 16 then break
    unless e.hasLooseBVars || e.hasMVar do
      let env ← getEnv
      let ok ← try
          let ty ← whnfR (← inferType e)
          let isCtor := match e.getAppFn with
            | .const n _ => env.isConstructor n
            | _ => false
          pure (ty.getAppFn.constName? == some head && !isCtor)
        catch _ => pure false
      if ok && !out.contains e then out := out.push e
    match e with
    | .app .. =>
        let args := e.getAppArgs
        for a in args.reverse do todo := todo.push a
    | .lam _ _ b _ | .forallE _ _ b _ => todo := todo.push b
    | .letE _ _ v b _ => todo := (todo.push b).push v
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- Candidate encodings `encD` with `Related encD m d`: a registered relation, the result
    encoding of a registered square of the heads of `m` and `d`, and the function applied
    to `m` in `d`. Constant encodings are excluded. -/
meta def haxDiscrEncs (m d : Expr) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  let mTy ← inferType m
  let dTy ← inferType d
  let encTy ← mkArrow mTy dTy
  let nonConst (e : Expr) : Bool := !(e.isLambda && !e.bindingBody!.hasLooseBVars)
  -- a registered or derivable relation
  try
    let cls ← mkAppM ``RelatedEnc #[m, d]
    if let some inst ← synthInstance? cls then
      let e ← instantiateMVars (← mkAppOptM ``RelatedEnc.enc #[none, none, m, d, inst])
      let e ← withReducibleAndInstances (whnf e)
      if nonConst e then out := out.push e
  catch _ => pure ()
  -- a registered square of the heads, unary and binary
  let ma := m.getAppArgs
  let da := d.getAppArgs
  for (n, cls, fld) in [(1, ``SquareEnc, ``SquareEnc.enc), (2, ``SquareEnc2, ``SquareEnc2.enc)] do
    if ma.size ≥ n && da.size ≥ n then
      try
        let f := mkAppN m.getAppFn (ma.extract 0 (ma.size - n))
        let g := mkAppN d.getAppFn (da.extract 0 (da.size - n))
        let c ← mkAppM cls #[f, g]
        if (← synthInstance? c).isSome then
          let e ← instantiateMVars (← mkAppM fld #[f, g])
          let e ← withReducibleAndInstances (whnf e)
          if nonConst e && (← isDefEq (← inferType e) encTy) then out := out.push e
      catch _ => pure ()
  -- the function applied to `m` in `d`
  if d.isApp then
    if ← isDefEq d.appArg! m then
      let e := d.appFn!
      if ← isDefEq (← inferType e) encTy then out := out.push e
  return out

/-- Fold the guards `gs` into one goal: `True` when there are none, else their conjunction,
    whose projections are assigned to the `gs`. -/
meta def haxFoldGuards (gs : List MVarId) : MetaM MVarId := do
  match gs with
  | [] => return (← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)).mvarId!
  | [g] => return g
  | g :: rest =>
      let r ← haxFoldGuards rest
      let conj ← mkAppM ``_root_.And #[← g.getType, ← r.getType]
      let G ← mkFreshExprSyntheticOpaqueMVar conj
      g.assign (← mkAppM ``_root_.And.left #[G])
      r.assign (← mkAppM ``_root_.And.right #[G])
      return G.mvarId!

/-- The case-analysis rule at the goal `g`, with model discriminant `m` and encoding `encD`.
    Returns the branch goals and the guard, or throws. -/
meta def haxCasesWith (g : MVarId) (enc T m encD : Expr) (mkX : Expr → Expr) (d : Expr) :
    TacticM (List MVarId) := g.withContext do
  -- the relation of the discriminants
  let hdTy ← mkAppM ``Related #[encD, m, d]
  let hd ← mkFreshExprSyntheticOpaqueMVar hdTy
  let left ← paramGuardCore (← `(tactic| transfer_guard_disch)) hd.mvarId!
  let guard ← haxFoldGuards left
  let mTy ← inferType m
  let dTy ← inferType d
  let Tabs ← kabstract T m
  let M := mkLambda `z .default mTy Tabs
  let E ← withLocalDeclD `w dTy fun w => mkLambdaFVars #[w] (mkX w)
  let hTy ← withLocalDeclD `z mTy fun z => do
    let rel ← mkAppM ``Related #[enc, Tabs.instantiate1 z, mkX (mkApp encD z)]
    mkForallFVars #[z] rel
  let h ← mkFreshExprSyntheticOpaqueMVar hTy
  let (z, g1) ← h.mvarId!.intro1P
  let subs ← g1.cases z
  let mut branches : List MVarId := []
  for s in subs do
    let bg := s.mvarId
    let bg ← bg.withContext do
      let tgt ← instantiateMVars (← bg.getType)
      let args := tgt.getAppArgs
      let Mc ← haxReduceMatch args[3]!.headBeta
      let Xc ← haxReduceMatch args[4]!.headBeta
      bg.replaceTargetDefEq (mkAppN tgt.getAppFn (args.set! 3 Mc |>.set! 4 Xc))
    let bg ← (do
        let r ← evalTacticAt (← `(tactic| dsimp only [Option.map_some, Option.map_none,
          Option.bind_some, Option.bind_none, Option.elim_some, Option.elim_none,
          Option.isSome_some, Option.isSome_none, Except.map, Except.mapError, Except.bind,
          Prod.map])) bg
        pure (r.headD bg)) <|> pure bg
    branches := branches ++ [bg]
  let pf ← mkAppM ``rcongrCases #[M, E, hd, h]
  unless ← isDefEq (← inferType pf) (← g.getType) do
    throwError "hax_match_leaf: the rule does not match the goal"
  g.assign pf
  return branches ++ [guard]

/-- `hax_match_leaf` closes a goal `Related enc T X`, with `X` a `match` with one discriminant
    `d` of an inductive type, up to its branch goals and a guard: it finds a model value `m`
    and an encoding `encD` with `Related encD m d` (descended by `param_guard`), splits on the
    constructors of `m`, and reduces both sides at each constructor. The guard is `True`, or
    the conjunction of the guards left by the descent of `Related encD m d`. On a pair `match`
    with no such model value, it reduces `X` by structure eta. -/
elab "hax_match_leaf" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let (``Related, args) := tgt.getAppFnArgs
    | throwError "hax_match_leaf: not a Related goal"
  let enc := args[2]!
  let T := args[3]!
  let X := args[4]!.cleanupAnnotations
  let some (d, mkX) ← haxMatchDiscr? X | throwError "hax_match_leaf: no match"
  let dTy ← whnfR (← inferType d)
  let some head := dTy.getAppFn.constName? | throwError "hax_match_leaf: discriminant type"
  for m in ← haxModelDiscrs T head do
    for encD in ← haxDiscrEncs m d do
      let s ← saveState
      try
        let gs ← haxCasesWith g enc T m encD mkX d
        replaceMainGoal gs
        return
      catch _ => s.restore
  -- structure eta for a pair `match`
  unless head == ``Prod do throwError "hax_match_leaf: no related model discriminant"
  let X' ← haxReduceMatch X
  if X' == X then throwError "hax_match_leaf: the pair match does not reduce"
  let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.set! 4 X'))
  let guard ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  -- `Related enc T X'` and the trailing guard
  replaceMainGoal [g', guard.mvarId!]

/-- Leaf rule: case analysis on an extracted `match`. -/
macro_rules
  | `(tactic| transfer_guard_leaf) => `(tactic| hax_match_leaf)

/-- `transfer_extracted_head c` fails unless the goal is `Related enc t x` with `x` an
    application of the constant `c`. -/
elab "transfer_extracted_head " c:ident : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let (``Related, args) := tgt.getAppFnArgs | throwError "not a Related goal"
  unless args[4]!.cleanupAnnotations.isAppOf n do
    throwError "the extracted side is not an application of {n}"

/-! ## Identity helpers -/

section Identity

variable {A α : Type} {enc : A → α} {a : A} {x : α}

/-- `Hax.clone` is the identity. -/
theorem rcongrClone (h : Related enc a x) (_ : True) : Related enc a (Hax.clone x) := h

/-- `Hax.deref` is the identity. -/
theorem rcongrDeref (h : Related enc a x) (_ : True) : Related enc a (Hax.deref x) := h

/-- `Hax.to_vec` is the identity. -/
theorem rcongrToVec (h : Related enc a x) (_ : True) : Related enc a (Hax.to_vec x) := h

end Identity

/-- Leaf rule: `Hax.clone`. -/
macro_rules
  | `(tactic| transfer_guard_leaf) =>
    `(tactic| (transfer_extracted_head Hax.clone; refine rcongrClone ?_ ?_))

/-- Leaf rule: `Hax.deref`. -/
macro_rules
  | `(tactic| transfer_guard_leaf) =>
    `(tactic| (transfer_extracted_head Hax.deref; refine rcongrDeref ?_ ?_))

/-- Leaf rule: `Hax.to_vec`. -/
macro_rules
  | `(tactic| transfer_guard_leaf) =>
    `(tactic| (transfer_extracted_head Hax.to_vec; refine rcongrToVec ?_ ?_))

/-! ## Boolean helpers -/

/-- `Hax.band` is `&&`. -/
instance bandRelatedFun2 : RelatedFun2 (id : Bool → Bool) id id and Hax.band where
  comm _ _ := rfl

/-- `Hax.bor` is `||`. -/
instance borRelatedFun2 : RelatedFun2 (id : Bool → Bool) id id or Hax.bor where
  comm _ _ := rfl

/-- `Hax.bnot` is `!`. -/
instance bnotRelatedFun : RelatedFun (id : Bool → Bool) id not Hax.bnot where
  comm _ := rfl

/-! ## Comparisons -/

section Compare

variable {α : Type} {a b x y : α}

/-- `Hax.lt` along the identity. -/
theorem rcongrLt [LT α] [DecidableRel (α := α) (· < ·)] {p : Decidable (a < b)}
    (ha : Related id a x) (hb : Related id b y) (_ : True) :
    Related id (@decide (a < b) p) (Hax.lt x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp only [id, Hax.lt]
    exact decide_eq_decide.mpr Iff.rfl

/-- `Hax.le` along the identity. -/
theorem rcongrLe [LE α] [DecidableRel (α := α) (· ≤ ·)] {p : Decidable (a ≤ b)}
    (ha : Related id a x) (hb : Related id b y) (_ : True) :
    Related id (@decide (a ≤ b) p) (Hax.le x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp only [id, Hax.le]
    exact decide_eq_decide.mpr Iff.rfl

/-- `Hax.gt` along the identity: `Hax.gt x y` is `y < x`. -/
theorem rcongrGt [LT α] [DecidableRel (α := α) (· < ·)] {p : Decidable (b < a)}
    (ha : Related id a x) (hb : Related id b y) (_ : True) :
    Related id (@decide (b < a) p) (Hax.gt x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp only [id, Hax.gt]
    exact decide_eq_decide.mpr Iff.rfl

/-- `Hax.ge` along the identity: `Hax.ge x y` is `y ≤ x`. -/
theorem rcongrGe [LE α] [DecidableRel (α := α) (· ≤ ·)] {p : Decidable (b ≤ a)}
    (ha : Related id a x) (hb : Related id b y) (_ : True) :
    Related id (@decide (b ≤ a) p) (Hax.ge x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp only [id, Hax.ge]
    exact decide_eq_decide.mpr Iff.rfl

end Compare

section CompareNat

variable {a b : ℕ} {x y : ℤ}

/-- `Hax.lt` along `Int.ofNat`. -/
theorem rcongrLtNat {p : Decidable (a < b)} (ha : Related Int.ofNat a x)
    (hb : Related Int.ofNat b y) (_ : True) : Related id (@decide (a < b) p) (Hax.lt x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp [Hax.lt]

/-- `Hax.le` along `Int.ofNat`. -/
theorem rcongrLeNat {p : Decidable (a ≤ b)} (ha : Related Int.ofNat a x)
    (hb : Related Int.ofNat b y) (_ : True) : Related id (@decide (a ≤ b) p) (Hax.le x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp [Hax.le]

/-- `Hax.gt` along `Int.ofNat`. -/
theorem rcongrGtNat {p : Decidable (b < a)} (ha : Related Int.ofNat a x)
    (hb : Related Int.ofNat b y) (_ : True) : Related id (@decide (b < a) p) (Hax.gt x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp [Hax.gt]

/-- `Hax.ge` along `Int.ofNat`. -/
theorem rcongrGeNat {p : Decidable (b ≤ a)} (ha : Related Int.ofNat a x)
    (hb : Related Int.ofNat b y) (_ : True) : Related id (@decide (b ≤ a) p) (Hax.ge x y) where
  rel := by
    have h1 := ha.rel; have h2 := hb.rel
    subst h1 h2
    simp [Hax.ge]

end CompareNat

/-- Leaf rule: the comparisons `Hax.lt`, `Hax.le`, `Hax.gt`, `Hax.ge`. -/
macro_rules
  | `(tactic| transfer_guard_leaf) => `(tactic| first
      | (transfer_extracted_head Hax.lt;
          first | refine rcongrLt ?_ ?_ ?_ | refine rcongrLtNat ?_ ?_ ?_)
      | (transfer_extracted_head Hax.le;
          first | refine rcongrLe ?_ ?_ ?_ | refine rcongrLeNat ?_ ?_ ?_)
      | (transfer_extracted_head Hax.gt;
          first | refine rcongrGt ?_ ?_ ?_ | refine rcongrGtNat ?_ ?_ ?_)
      | (transfer_extracted_head Hax.ge;
          first | refine rcongrGe ?_ ?_ ?_ | refine rcongrGeNat ?_ ?_ ?_))

end CatCrypt.HaxTransfer
