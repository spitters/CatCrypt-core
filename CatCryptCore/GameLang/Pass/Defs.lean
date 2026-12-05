/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Simplify

/-!
# Defining equations of function symbols

A compound function symbol is unfolded by its defining equation `f(x₁[], …, xₙ[]) = M`, a rewrite
rule of `simplify` without premises (`Rule.ofDef`), proved once from the interpretation of the
signature. The defining equations of a signature are kept beside it (`SigDefs`), since a rule
depends on the signature; unfolding is `simplify` with their rule set, and its soundness is
`simplify_sound`.

## Main results

* `Rule.ofDef` — a defining equation as a rewrite rule.
* `SigDefs`, `SigDefs.ruleSet` — the defining equations of a signature and their rule set.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

variable {S : CvSig}

/-- The defining equation `f(x₁[], …, xₙ[]) = rhs` of a function symbol as a rewrite rule without
premises, from its validity at every environment. Its metavariables are `x₁, …, xₙ`. -/
def Rule.ofDef (f : S.Fn) (xs : List Var) (rhs : Exp S)
    (h : ∀ e : ExpEnv S, (Exp.app f (xs.map (.var · []))).eval e = rhs.eval e) : Rule S where
  lhs := .app f (xs.map (.var · []))
  rhs := rhs
  prem := []
  sound e _ := h e

/-- The defining equations of the function symbols of a signature, kept beside it. -/
abbrev SigDefs (S : CvSig) := List (Rule S)

/-- The rule set of defining equations, with no Boolean terms of known value. -/
def SigDefs.ruleSet (D : SigDefs S) : RuleSet S where
  rules := D
  known := []
  known_sound _ h := by cases h

end CatCrypt.GameLang
