/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SimplifyOver

/-!
# The replacement of a term by an equal one

CryptoVerif's `replace occ "M"`: a term is replaced by a term that CryptoVerif proves equal to it
from the equations of the model and the facts at its occurrence. In the game language the
replacement is a rewrite rule `t → M` with premises `prem` (core `GameLang/Pass/Simplify.lean`),
run by `simplify` with that rule alone: every instance of `t` at a point whose facts give the
premises their truth values is replaced by the instance of `M`.

The soundness of the rule is checked, not assumed: the rewrites of `t` and of `M` by a rule set
`R` (the equations of the model) to depth `n`, under the premises as facts, are equal
(`Rule.valid_of_rw_eq`). At every environment where the premises hold, rewriting keeps values
(`Exp.eval_rw`), so `t` and `M` have equal values there: the rule is valid in the sense of
`Rule.Valid`, and soundness is that of `simplify`, for games and over every keyed game of the
imports.

## Main definitions

* `Rule.ofRwEq` — the rule `t → M` under premises, valid by equal normal forms.
* `RuleSet.single` — the rule set of one rule, without known terms.
* `replace` — the pass.

## Main results

* `Rule.valid_of_rw_eq` — terms with equal normal forms under the premises have equal values
  wherever the premises hold.
* `replace_sound`, `replace_sound_over` — soundness at bound `0`, for games and over imports.

## References

* Blanchet, *A computationally sound mechanized prover for security protocols*, IEEE TDSC 2008
  (the `replace` transformation of the CryptoVerif manual).

Search words: replace, term replacement, equal terms, path facts, rewrite rule with premises,
normal form, simplify.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The rule of a replacement -/

/-- **Equal normal forms give a valid rule.** Terms whose rewrites by the rule set `R` to depth
`n`, under the premises as facts, are equal have equal values at every environment where the
premises hold. -/
theorem Rule.valid_of_rw_eq {R : RuleSet S} {n : ℕ} {t M : Exp S} {prem : PathFacts S}
    (h : Exp.rw R prem n t = Exp.rw R prem n M) : Rule.Valid t M prem := fun _ hp => by
  rw [← Exp.eval_rw hp n t, h, Exp.eval_rw hp n M]

/-- The rule `t → M` under the premises `prem`, valid by equal normal forms under `R`. -/
def Rule.ofRwEq (R : RuleSet S) (n : ℕ) (t M : Exp S) (prem : PathFacts S)
    (h : Exp.rw R prem n t = Exp.rw R prem n M) : Rule S where
  lhs := t
  rhs := M
  prem := prem
  sound := Rule.valid_of_rw_eq h

/-- The rule set of the rule `r`, without known terms. -/
def RuleSet.single {Sd : Exp S → Exp S → PathFacts S → Prop} (r : Rule S Sd) : RuleSet S Sd where
  rules := [r]
  known := []
  known_sound _ h := by cases h

/-! ## The pass -/

/-- **CryptoVerif's `replace`.** Every instance of `t` at a point whose facts give the premises
`prem` their truth values replaced by the instance of `M`, when the rewrites of `t` and `M` by
the rule set `R` to depth `n` under the premises are equal; the terms are rewritten to the depth
of the hints `h`. `none` when the normal forms differ or when nothing changes. -/
def replace (R : RuleSet S) (n : ℕ) (t M : Exp S) (prem : PathFacts S) (h : SimpHints)
    (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if hr : Exp.rw R prem n t = Exp.rw R prem n M then
    simplify (RuleSet.single (Rule.ofRwEq R n t M prem hr)) h P
  else none

/-- The package `replace` returns is the package `simplify` returns at the rule of the
replacement. -/
theorem replace_eq_simplify {R : RuleSet S} {n : ℕ} {t M : Exp S} {prem : PathFacts S}
    {h : SimpHints} {P P' : Pkg S Imp I} (hs : replace R n t M prem h P = some P') :
    ∃ hr : Exp.rw R prem n t = Exp.rw R prem n M,
      simplify (RuleSet.single (Rule.ofRwEq R n t M prem hr)) h P = some P' := by
  unfold replace at hs
  split_ifs at hs with hr
  exact ⟨hr, hs⟩

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `replace` for games.** A game and the game `replace R n t M prem h` returns
are indistinguishable with bound `0`. -/
theorem replace_sound {R : RuleSet S} {n : ℕ} {t M : Exp S} {prem : PathFacts S} {h : SimpHints}
    {G G' : Game S I} (hs : replace R n t M prem h G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨hr, hs⟩ := replace_eq_simplify hs
  exact simplify_sound ρ _ enc h hs

/-- **Soundness of `replace` over imports.** A package and the package `replace R n t M prem h`
returns realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem replace_sound_over {R : RuleSet S} {n : ℕ} {t M : Exp S} {prem : PathFacts S}
    {h : SimpHints} {P P' : Pkg S Imp I} (hs : replace R n t M prem h P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  obtain ⟨hr, hs⟩ := replace_eq_simplify hs
  exact simplify_sound_over ρ _ enc h hs K

end Sound

end CatCrypt.GameLang
