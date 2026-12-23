/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.XDijkstra.XMvcgen
public import Lean
public meta import Lean

/-!
# Loop invariants for xmvcgen

The clause `xmvcgen [lemmas] invariants I` of the verification-condition generator applies a
loop rule to the invariant term `I` and simplifies the conditions it leaves. A loop rule is a
theorem whose first explicit argument is the invariant (for an annotated transformer, the list of
invariants), whose remaining hypotheses are the loop conditions, and whose conclusion is the goal
(a triple, or an inequality against the transformer of a loop). The rules are the theorems with
the label attribute `xloop`; the clause tries them in turn and keeps the first that applies.
The conditions are then simplified with the simp set `xinv` (the equations of annotated
transformers and their loop conditions), the list equations that select an invariant from a list,
and the lemmas given in brackets. The simp set `xspec` is not used: its Löwner rewriting would
remove the inequalities the loop rules are stated with.

`xmvcgen [lemmas] invariants I using r₁, …, rₖ` tries the rules `r₁, …, rₖ` before the rules of
the attribute.

An attribute created by `register_label_attr` or `register_simp_attr` is live only in modules
that import the module declaring it. In this module the clause therefore finds no rule with the
attribute and no simp set `xinv`, and the test at the end passes its toy loop rule with `using`.

## Main definitions

* `xloop`: the label attribute of loop rules;
* `xinv`: the simp set of the equations of annotated transformers;
* `xmvcgen [lemmas] invariants I`: the clause of the generator at a loop.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.XDijkstra

public meta section

/-- Loop rules of the verification-condition generator: a theorem whose first explicit argument
is the invariant, whose remaining hypotheses are the loop conditions, and whose conclusion is the
goal. -/
register_label_attr xloop

end

/-- Equations that unfold annotated transformers and their loop conditions. -/
register_simp_attr xinv

end CatCrypt.XDijkstra

/-- The rules listed after `using` in the clause `xmvcgen … invariants I using r₁, …, rₖ`. -/
syntax xinvUsing := " using " ident,+

open Lean Parser.Tactic in
/-- `xmvcgen [lemmas] invariants I` applies a loop rule of the attribute `xloop` (after the
rules listed with `using`) to the invariant `I` and simplifies the remaining conditions with
the simp set `xinv`, the list equations of invariant selection and the lemmas given. -/
syntax (name := xmvcgenInvTac)
  "xmvcgen" (" [" simpLemma,* "]")? " invariants " term (xinvUsing)? : tactic

namespace CatCrypt.XDijkstra

open Lean Meta Elab Tactic

/-- The rules with the attribute `xloop`; none in a module where the attribute is not live. -/
meta def xloopRules : CoreM (Array Name) := do
  try labelled `xloop catch _ => return #[]

/-- The simp lemmas of the clause: the set `xinv` where it is live, the list equations of
invariant selection and the lemmas given. -/
meta def xinvSimpLemmas (xs : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  let base : Array Name := #[`List.headD_cons, `List.tail_cons, `List.drop_zero,
    `List.drop_succ_cons, `and_true, `true_and]
  let mut out : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  if (← getSimpExtension? `xinv).isSome then
    out := out.push (← `(Lean.Parser.Tactic.simpLemma| xinv))
  for n in base do
    out := out.push (← `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):term))
  return out ++ xs

/-- Applies the rule `r` to the invariant `I` and simplifies the conditions. The
conclusion of `r I` is matched against the goal after its hypotheses are instantiated with
metavariables, without unfolding the conclusion: a rule whose conclusion is a definition that
unfolds to a universal statement (a triple) is applied at that definition. The hypotheses that
the match leaves open, in their order, are the new goals; open instance arguments are
synthesized. -/
meta def xloopApply (r I : Term) (lems : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := do
  withMainContext do
    let g ← getMainGoal
    let e ← elabTerm (← `($r $I)) none true
    let (ms, bis, concl) ← forallMetaTelescope (← inferType e)
    unless ← isDefEq concl (← g.getType) do
      throwError "the conclusion of the rule does not match the goal"
    for m in ms, bi in bis do
      if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
        m.mvarId!.assign (← synthInstance (← inferType m))
    Term.synthesizeSyntheticMVarsNoPostponing
    g.assign (mkAppN e ms)
    let gs ← ms.toList.filterMapM fun m => do
      if ← m.mvarId!.isAssigned then return none else return some m.mvarId!
    let rest ← (← getMVarsNoDelayed e).toList.filterM fun m => do
      return !(← m.isAssigned) && !gs.contains m
    replaceMainGoal (gs ++ rest)
  evalTactic (← `(tactic| all_goals try simp only [$lems,*]))

elab_rules : tactic
  | `(tactic| xmvcgen $[ [$xs,*]]? invariants $I $[$u:xinvUsing]?) => do
    let lems ← xinvSimpLemmas ((xs.map (·.getElems)).getD #[])
    let rs : Array Ident ← match u with
      | some u => match u with
        | `(xinvUsing| using $rs,*) => pure rs.getElems
        | _ => throwUnsupportedSyntax
      | none => pure #[]
    let explicit : Array Term := rs.map fun r => ⟨r.raw⟩
    let labelled : Array Term := (← xloopRules).map fun n => ⟨(mkCIdent n).raw⟩
    let mut errs : MessageData := m!""
    for r in explicit ++ labelled do
      let s ← saveState
      try
        xloopApply r I lems
        return
      catch e =>
        errs := errs ++ m!"\n{r}: {e.toMessageData}"
        s.restore
    throwError "xmvcgen: no loop rule applies with this invariant{errs}"

end CatCrypt.XDijkstra

/-! ## Test -/

namespace CatCrypt.XDijkstra.XInvariantsTest

/-- A toy triple of functions on `ℕ`: `P x` implies `Q (g x)`. -/
def ToyTriple (P : ℕ → Prop) (g : ℕ → ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ x, P x → Q (g x)

/-- A toy loop rule: an invariant that holds initially, is preserved by the step `f` and
implies the postcondition gives the triple of `k` iterations of `f`. -/
theorem toy_loop_rule (I : ℕ → Prop) {P Q : ℕ → Prop} {f : ℕ → ℕ} {k : ℕ}
    (hinit : ∀ x, P x → I x) (hstep : ∀ x, I x → I (f x)) (hexit : ∀ x, I x → Q x) :
    ToyTriple P (f^[k]) Q := by
  intro x hx
  refine hexit _ ?_
  induction k generalizing x with
  | zero => exact hinit x hx
  | succ k ih => exact Function.iterate_succ_apply' f k x ▸ hstep _ (ih x hx)

/-- The clause applies the toy rule with the invariant "even"; the three conditions remain. -/
example (k : ℕ) :
    ToyTriple (fun x => x % 2 = 0) ((fun y => y + 2)^[k]) (fun x => x % 2 = 0) := by
  xmvcgen [Nat.add_zero] invariants (fun x => x % 2 = 0) using toy_loop_rule
  · exact fun _ h => h
  · intro x h
    omega
  · exact fun _ h => h

end CatCrypt.XDijkstra.XInvariantsTest
