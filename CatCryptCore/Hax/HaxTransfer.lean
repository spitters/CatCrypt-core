/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.WhileFoldIterate
public import Transfer.Base.RelatedFun
public import Transfer.Congruence.ParamGuard

/-!
# Transfer squares for extracted code

Squares that relate code extracted by hax to a model along encodings, in the form of the
carrier-changing squares `Transfer.RelatedFun` of ParamTransfer, so that the guarded descent
`param_guard` closes equations `enc (model x) = extracted (enc x)`.

* Control flow: `cfMap encB encA` encodes a `ControlFlow` value by `encB` on `Break` and `encA`
  on `Continue`; `Break`, `Continue` and `ControlFlow.merge` are squares along it.
* Loops: the model step of a loop is `stepCF guard step`, which continues with `step x` while
  `guard x` holds and breaks with `x` otherwise. A body square from `stepCF guard step` to the
  extracted body `f` gives a square from the model loop `Hax.iterWhile guard step` to
  `Hax.whileFold _ (fun _ => true) f`, by `Hax.whileFold_related_iterate`.
* Hom records: a hypothesis whose type is a structure with fields
  `g (e₁ x₁) … (eₙ xₙ) = enc (f x₁ … xₙ)`, possibly under hypotheses on the `xᵢ`, gives one
  square `RelatedFun{,2,3}{,On} … f g` per such field.

## Main definitions

* `cfMap`: the encoding of `ControlFlow` along a break and a continue encoding.
* `stepCF`: the model step of a loop with a guard.

## Main results

* `whileFold_relatedFunOn`: the loop rule as a square: a body square gives the square of the
  while-fold, under the invariant and a decreasing measure.
* `rcongrWhileFold`, `rcongrWhileFoldMerge`: the loop rule as descent rules with a registered
  body square; both are alternatives of `transfer_guard_leaf`.
* `rcongrWhileFoldOf`, `rcongrWhileFoldMergeOf`: the loop rule with the body square as a goal
  and the model value given by an equation; the rules of `hax_loop`.

## Tactics

* `hax_loop (step := s) (guard := g) (measure := μ) (inv := P) (enc := e)`: closes a goal
  relating a model value to a constant-true `Hax.whileFold` (or its `merge`), with the body
  square proved by `param_guard` and the side conditions left as goals. The invariant defaults
  to `True`, the continue encoding at a `merge` to the result encoding.
* `hom_squares h₁, …, hₙ`: adds the squares of the fields of the hom records `hᵢ` as local
  instances.
* `hax_transfer [h₁, …, hₙ] unfolding f g`: runs `hom_squares`, unfolds `f` and `g`,
  zeta-reduces, and runs `param_guard`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.HaxTransfer

open Transfer Hax

/-! ## Control flow -/

/-- The encoding of `ControlFlow`: `encB` on the break value, `encA` on the continue value. -/
def cfMap {B β A α : Type} (encB : B → β) (encA : A → α) : ControlFlow B A → ControlFlow β α
  | .Break b => .Break (encB b)
  | .Continue a => .Continue (encA a)

@[simp]
theorem cfMap_break {B β A α : Type} (encB : B → β) (encA : A → α) (b : B) :
    cfMap encB encA (.Break b) = .Break (encB b) := rfl

@[simp]
theorem cfMap_continue {B β A α : Type} (encB : B → β) (encA : A → α) (a : A) :
    cfMap encB encA (.Continue a) = .Continue (encA a) := rfl

/-- `Break` along `cfMap encB encA`. -/
instance cfBreakRelatedFun {B β A α : Type} (encB : B → β) (encA : A → α) :
    RelatedFun encB (cfMap encB encA) (ControlFlow.Break (C := A)) ControlFlow.Break where
  comm _ := rfl

/-- `Continue` along `cfMap encB encA`. -/
instance cfContinueRelatedFun {B β A α : Type} (encB : B → β) (encA : A → α) :
    RelatedFun encA (cfMap encB encA) (ControlFlow.Continue (B := B)) ControlFlow.Continue where
  comm _ := rfl

/-- `ControlFlow.merge` along `cfMap enc enc` and `enc`. -/
instance cfMergeRelatedFun {A α : Type} (enc : A → α) :
    RelatedFun (cfMap enc enc) enc ControlFlow.merge ControlFlow.merge where
  comm c := by cases c <;> rfl

/-- Equality of Boolean conditions along the identity encoding, the relation square of the
    conditions of extracted `if`s. -/
instance boolEqRelatedRelOn :
    RelatedRelOn (id : Bool → Bool) (fun _ _ => True) (· = ·) (· = ·) where
  iff _ _ _ := Iff.rfl

/-! ## Loops -/

/-- The model step of a loop: continue with `step x` while `guard x` holds, otherwise break
    with `x`. -/
def stepCF {σ : Type} (guard : σ → Bool) (step : σ → σ) (x : σ) : ControlFlow σ σ :=
  if guard x then .Continue (step x) else .Break x

section Loop

variable {σ α β : Type} {guard : σ → Bool} {step : σ → σ} {enc : σ → α} {encB : σ → β}
  {f : α → ControlFlow β α}

/-- The loop equation from a pointwise body square under an invariant `P` preserved by each
    continuing step, with a measure `μ` that decreases along it. -/
theorem whileFold_cfMap_iterWhile (μ : σ → ℕ) {P : σ → Prop}
    (hbody : ∀ y, P y → cfMap encB enc (stepCF guard step y) = f (enc y))
    (hdec : ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y) (x : σ) (hx : P x) :
    cfMap encB enc (.Break (iterWhile guard step (μ x + 1) x)) =
      whileFold (enc x) (fun _ => true) f := by
  refine (whileFold_related_iterate guard step enc encB P μ f ?_ ?_ x hx).symm
  · intro y hy hg
    have h := hbody y hy
    simp only [stepCF, hg, ite_true, cfMap_continue] at h
    exact ⟨h.symm, hdec y hy hg⟩
  · intro y hy hg
    have h := hbody y hy
    simp only [stepCF, hg, Bool.false_eq_true, ite_false, cfMap_break] at h
    exact h.symm

/-- **Loop square.** A body square from `stepCF guard step` to `f` under the invariant `P`
    gives the square from the model loop to the constant-true while-fold of `f`, under the
    guard that `P` holds at the start and is preserved by each continuing step with a
    decreasing measure `μ`. -/
theorem whileFold_relatedFunOn (μ : σ → ℕ) {P : σ → Prop}
    [hbody : RelatedFunOn enc (cfMap encB enc) P (stepCF guard step) f] :
    RelatedFunOn enc (cfMap encB enc)
      (fun x => P x ∧ ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y)
      (fun x => ControlFlow.Break (iterWhile guard step (μ x + 1) x))
      (fun a => whileFold a (fun _ => true) f) where
  comm x h := whileFold_cfMap_iterWhile μ (fun y hy => hbody.comm y hy) h.2 x h.1

/-- The loop rule for the descent: with a registered body square, a model loop is related to
    the while-fold of the extracted body on a related start state. The guard is the last
    hypothesis. -/
theorem rcongrWhileFold (μ : σ → ℕ) {P : σ → Prop} {x : σ} {a : α}
    [hbody : RelatedFunOn enc (cfMap encB enc) P (stepCF guard step) f]
    (hx : Related enc x a)
    (hg : P x ∧ ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y) :
    Related (cfMap encB enc) (.Break (iterWhile guard step (μ x + 1) x))
      (whileFold a (fun _ => true) f) where
  rel := by
    rw [← hx.rel]
    exact whileFold_cfMap_iterWhile μ (fun y hy => hbody.comm y hy) hg.2 x hg.1

/-- The loop rule for the descent at a `merge` of the while-fold, with one encoding of the
    state on both exits: the merged value is the encoding of the model loop. -/
theorem rcongrWhileFoldMerge {f : α → ControlFlow α α} (μ : σ → ℕ)
    {P : σ → Prop} {x : σ} {a : α}
    [hbody : RelatedFunOn enc (cfMap enc enc) P (stepCF guard step) f]
    (hx : Related enc x a)
    (hg : P x ∧ ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y) :
    Related enc (iterWhile guard step (μ x + 1) x)
      (whileFold a (fun _ => true) f).merge where
  rel := by
    rw [← (rcongrWhileFold (hbody := hbody) μ hx hg).rel]
    rfl

/-- The loop rule with the body square as a goal: a model value `t` equal to the break of the
    model loop is related to the while-fold. -/
theorem rcongrWhileFoldOf {μ : σ → ℕ} {P : σ → Prop} {x : σ} {a : α} {t : ControlFlow σ σ}
    (hx : Related enc x a)
    (hbody : ∀ y, P y → Related (cfMap encB enc) (stepCF guard step y) (f (enc y)))
    (hdec : ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y) (hP : P x)
    (ht : t = .Break (iterWhile guard step (μ x + 1) x)) :
    Related (cfMap encB enc) t (whileFold a (fun _ => true) f) where
  rel := by
    rw [ht, ← hx.rel]
    exact whileFold_cfMap_iterWhile μ (fun y hy => (hbody y hy).rel) hdec x hP

/-- The loop rule at a `merge` with the body square as a goal: a model value `t` equal to the
    model loop is related to the merged while-fold. -/
theorem rcongrWhileFoldMergeOf {encB : σ → α} {f : α → ControlFlow α α} {μ : σ → ℕ}
    {P : σ → Prop} {x : σ} {a : α} {t : σ}
    (hx : Related enc x a)
    (hbody : ∀ y, P y → Related (cfMap encB enc) (stepCF guard step y) (f (enc y)))
    (hdec : ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y) (hP : P x)
    (ht : t = iterWhile guard step (μ x + 1) x) :
    Related encB t (whileFold a (fun _ => true) f).merge where
  rel := by
    rw [← (rcongrWhileFoldOf hx hbody hdec hP (congrArg ControlFlow.Break ht)).rel]
    rfl

/-- `rcongrWhileFoldMergeOf` with one encoding of the state on both exits, which the goal
    then determines. -/
theorem rcongrWhileFoldMergeSameOf {f : α → ControlFlow α α} {μ : σ → ℕ}
    {P : σ → Prop} {x : σ} {a : α} {t : σ}
    (hx : Related enc x a)
    (hbody : ∀ y, P y → Related (cfMap enc enc) (stepCF guard step y) (f (enc y)))
    (hdec : ∀ y, P y → guard y = true → P (step y) ∧ μ (step y) < μ y) (hP : P x)
    (ht : t = iterWhile guard step (μ x + 1) x) :
    Related enc t (whileFold a (fun _ => true) f).merge :=
  rcongrWhileFoldMergeOf hx hbody hdec hP ht

end Loop

/-- Leaf rule: the loop rule `rcongrWhileFold` with a registered body square. -/
macro_rules
  | `(tactic| transfer_guard_leaf) => `(tactic| refine rcongrWhileFold _ ?_ ?_)

/-- Leaf rule: the loop rule `rcongrWhileFoldMerge` with a registered body square. -/
macro_rules
  | `(tactic| transfer_guard_leaf) => `(tactic| refine rcongrWhileFoldMerge _ ?_ ?_)

open Lean Elab Tactic Meta

/-- `hax_reshape` turns an equation `enc t = t'` across carriers into `Related enc t t'`, as
    `param_guard` does; on another goal it does nothing. -/
elab "hax_reshape" : tactic => do
  let g ← getMainGoal
  unless (← instantiateMVars (← g.getType)).cleanupAnnotations.eq?.isSome do return
  let s ← saveState
  try
    let g' ← paramGuardReshape g
    replaceMainGoal [g']
  catch _ => s.restore

/-- `hax_loop (step := s) (guard := g) (measure := μ) (inv := P) (enc := e)` closes a goal
    `Related encB t (whileFold a (fun _ => true) f).merge`, or
    `Related (cfMap encB enc) t (whileFold a (fun _ => true) f)`, or the equation forms of
    these, by the loop rule with model step `s`, guard `g`, measure `μ`, invariant `P`
    (default `True`) and, at a `merge`, continue encoding `e` (default `encB`). The start
    state `x` is read from the equation of `t` with the model loop, closed by `rfl`; the body
    square is descended with `param_guard`. Goals it does not close are left: the start
    relation, the guards of the body, the decrease
    `∀ y, P y → g y = true → P (s y) ∧ μ (s y) < μ y`, and `P x`. -/
syntax (name := haxLoop) "hax_loop" " (" &"step" " := " term ")" " (" &"guard" " := " term ")"
  " (" &"measure" " := " term ")" (" (" &"inv" " := " term ")")?
  (" (" &"enc" " := " term ")")? : tactic

macro_rules
  | `(tactic| hax_loop (step := $s) (guard := $g) (measure := $m) $[(inv := $p)]?
      $[(enc := $e)]?) => do
    let p ← match p with
      | some p => pure p
      | none => `(fun _ => True)
    let merge ← match e with
      | some e => `(tactic| refine rcongrWhileFoldMergeOf (guard := $g) (step := $s) (μ := $m)
            (P := $p) (enc := $e) (x := ?init) ?hx ?body ?dec ?inv ?model)
      | none => `(tactic| refine rcongrWhileFoldMergeSameOf (guard := $g) (step := $s)
            (μ := $m) (P := $p) (x := ?init) ?hx ?body ?dec ?inv ?model)
    `(tactic| (
      hax_reshape
      first
        | $merge:tactic
        | refine rcongrWhileFoldOf (guard := $g) (step := $s) (μ := $m) (P := $p)
            (x := ?init) ?hx ?body ?dec ?inv ?model
      try (case model => rfl)
      try (case hx => first | exact ⟨rfl⟩ | param_guard)
      try (case' body => intro y hy; simp only [stepCF]; param_guard)
      try (case inv => transfer_guard_disch)))

/-! ## Hom records -/

/-- Split the trailing arguments of `e` against the variables `xs`: `e` is `h y₁ … yₙ` with
    `yᵢ = xᵢ`, and `h` mentions none of `xs`. Returns `h`. -/
meta def homSplitApp (e : Expr) (xs : Array Expr) : Option Expr := Id.run do
  let args := e.getAppArgs
  let n := xs.size
  if args.size < n then return none
  for i in [0:n] do
    unless args[args.size - n + i]! == xs[i]! do return none
  let h := mkAppN e.getAppFn (args.extract 0 (args.size - n))
  if xs.any (fun x => h.containsFVar x.fvarId!) then return none
  return some h

/-- Read the encoded side `g (e₁ x₁) … (eₙ xₙ)` of a hom field: returns `g` and the argument
    encodings `eᵢ`, the identity where the argument is `xᵢ` itself. -/
meta def homSplitEncoded (e : Expr) (xs : Array Expr) : MetaM (Option (Expr × Array Expr)) := do
  let args := e.getAppArgs
  let n := xs.size
  if args.size < n then return none
  let mut encs := #[]
  for i in [0:n] do
    let arg := args[args.size - n + i]!
    let x := xs[i]!
    if arg == x then
      encs := encs.push (← mkAppOptM ``id #[some (← inferType x)])
    else if arg.isApp && arg.appArg! == x &&
        !xs.any (fun y => arg.appFn!.containsFVar y.fvarId!) then
      encs := encs.push arg.appFn!
    else return none
  let g := mkAppN e.getAppFn (args.extract 0 (args.size - n))
  if xs.any (fun x => g.containsFVar x.fvarId!) then return none
  return some (g, encs)

/-- The square of one hom-record field `pf`, of type
    `∀ x₁ … xₙ, H₁ → … → Hₖ → g (e₁ x₁) … (eₙ xₙ) = enc (f x₁ … xₙ)` (or the equation in the
    other orientation) with `1 ≤ n ≤ 3`: a proof of `RelatedFun{,2,3} … f g` when `k = 0`, and
    of `RelatedFun{,2,3}On … P f g` with `P` the conjunction of the `Hᵢ` otherwise. Returns
    `none` on a field of another form. -/
meta def homFieldSquare (pf : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType pf)
  forallTelescopeReducing ty fun xs body => do
    let some (_, lhs, rhs) := body.eq? | return none
    let mut data := #[]
    let mut hyps := #[]
    for x in xs do
      if ← isProp (← inferType x) then
        hyps := hyps.push x
      else
        unless hyps.isEmpty do return none
        data := data.push x
    let n := data.size
    unless 1 ≤ n ∧ n ≤ 3 do return none
    for h in hyps do
      let hTy ← inferType h
      if hyps.any (fun h' => hTy.containsFVar h'.fvarId!) then return none
    -- `res` is the side `enc (f x…)`, `encd` the side `g (e x…)`; `flip` when `res` is the
    -- left-hand side.
    let attempt (res encd : Expr) (flip : Bool) : MetaM (Option Expr) := do
      unless res.isApp do return none
      let encR := res.appFn!
      if xs.any (fun x => encR.containsFVar x.fvarId!) then return none
      let some f := homSplitApp res.appArg! data | return none
      let some (g, encs) ← homSplitEncoded encd data | return none
      -- the commuting equation `encR (f x…) = g (e x…)` under the hypotheses
      let eqPf (hs : Array Expr) : MetaM Expr := do
        let p := mkAppN pf (data ++ hs)
        if flip then pure p else mkEqSymm p
      -- the implicit carrier arguments of the constructor, two per argument and two for the
      -- result
      let nones : Array (Option Expr) := Array.replicate (2 * n + 2) none
      let encArgs := encs.map some
      if hyps.isEmpty then
        let comm ← mkLambdaFVars data (← eqPf #[])
        let cls := if n == 1 then ``RelatedFun.mk else if n == 2 then ``RelatedFun2.mk
          else ``RelatedFun3.mk
        return some (← mkAppOptM cls
          (nones ++ encArgs ++ #[some encR, some f, some g, some comm]))
      let hTys ← hyps.mapM inferType
      let conj := hTys.pop.foldr mkAnd hTys.back!
      let P ← mkLambdaFVars data conj
      let comm ← withLocalDeclD `hg conj fun hg => do
        -- the components of the right-nested conjunction `hg`
        let mut comps := #[]
        let mut cur := hg
        for _ in [0:hyps.size - 1] do
          comps := comps.push (← mkAppM ``And.left #[cur])
          cur ← mkAppM ``And.right #[cur]
        comps := comps.push cur
        mkLambdaFVars (data.push hg) (← eqPf comps)
      let cls := if n == 1 then ``RelatedFunOn.mk else if n == 2 then ``RelatedFun2On.mk
        else ``RelatedFun3On.mk
      return some (← mkAppOptM cls
        (nones ++ encArgs ++ #[some encR, some P, some f, some g, some comm]))
    let s ← saveState
    try
      if let some r ← attempt rhs lhs false then return some r
    catch _ => s.restore
    try
      attempt lhs rhs true
    catch _ =>
      s.restore
      return none

/-- Add the squares of the fields of the hom record `h` as local instances of the main
    goal. -/
meta def homSquaresCore (h : Expr) : TacticM Unit := do
  let ty ← whnf (← instantiateMVars (← inferType h))
  let .const sn _ := ty.getAppFn
    | throwError "hom_squares: the type of the hypothesis is not a structure{indentExpr ty}"
  let env ← getEnv
  unless isStructure env sn do
    throwError "hom_squares: {sn} is not a structure"
  for fld in getStructureFieldsFlattened env sn (includeSubobjectFields := false) do
    let pf ← try mkProjection h fld catch _ => continue
    let some inst ← homFieldSquare pf | continue
    let instTy ← inferType inst
    liftMetaTactic fun g => do
      let g ← g.assert (Name.mkSimple s!"sq_{fld}") instTy inst
      let (_, g) ← g.intro1P
      return [g]

/-- `hom_squares h₁, …, hₙ` adds, for each field of the hom records `hᵢ` of the form
    `g (e₁ x₁) … (eₙ xₙ) = enc (f x₁ … xₙ)` under binders (`n ≤ 3`, possibly under hypotheses
    on the `xᵢ`), the square `RelatedFun{,2,3}{,On} … f g` as a local instance named
    `sq_<field>`. Fields of another form stay available through the `hᵢ`. -/
elab "hom_squares " hs:term,+ : tactic => do
  for h in hs.getElems do
    let e ← elabTerm h none
    homSquaresCore e

/-- `hax_transfer [h₁, …, hₙ] unfolding f g` adds the squares of the hom records `hᵢ`
    (`hom_squares`), unfolds `f` and `g` one level, zeta-reduces, and closes the goal by the
    guarded descent `param_guard`, leaving the guards it does not discharge. -/
syntax (name := haxTransfer) "hax_transfer" " [" term,* "]" (" unfolding" (ppSpace ident)+)? :
  tactic

macro_rules
  | `(tactic| hax_transfer [$hs,*] $[unfolding $fs*]?) => do
    let sq ← if hs.getElems.isEmpty then `(tactic| skip) else `(tactic| hom_squares $hs,*)
    let unf ← match fs with
      | some fs => `(tactic| unfold $fs*)
      | none => `(tactic| skip)
    `(tactic| ($sq; $unf; (try simp only []); all_goals param_guard))

end CatCrypt.HaxTransfer
