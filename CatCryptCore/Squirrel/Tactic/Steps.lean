/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.Engine
public meta import CatCryptCore.Squirrel.Tactic.Engine
public import CatCryptCore.Squirrel.Tactic.Rules
public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Squirrel.EUFSig
public import CatCryptCore.Squirrel.CR
public import CatCryptCore.Squirrel.IntCtxt
public import CatCryptCore.Squirrel.PRF
public import CatCryptCore.Squirrel.PRFNames
public import CatCryptCore.Squirrel.PRFPairs
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Squirrel.State.Fresh
public import CatCryptCore.Squirrel.State.CR
public import CatCryptCore.Squirrel.State.Euf
public import CatCryptCore.Squirrel.State.CryptoS
public import CatCryptCore.Squirrel.State.RFBirthday
public import CatCryptCore.Squirrel.State.NameGuess

/-!
# The step tactics of SquirrelLogic

One tactic per proof step of the Squirrel prover, each over the rule theorem of its step and of
the protocols with cells where the rule exists. A tactic takes the data that the Squirrel step
takes, as positional arguments or `(x := e)`, and hypotheses after `using`; the engine
(`CatCrypt.Crypto.SquirrelLogic.Tactic.Engine`) unifies the rest with the goal. Side conditions
that the engine does not close stay as goals. A bound that does not unify with the bound of the
rule gives a goal `∀ ζ Z, rule ≤ goal`, closed when `simp` proves it; a formula that does not
unify gives the implication between the formulas as a goal (the local reasoning of Squirrel's
`euf` and `fresh`).

## Main results

* Equivalence steps: `sq_refl`, `sq_sym`, `sq_trans`, `sq_induction`, `sq_fa`, `sq_deduce`,
  `sq_enrich`, `sq_rewrite_cond`, `sq_prf`, `sq_ddh`, `sq_cca1`, `sq_crypto_cells`, `sq_name_guess`.
* Local steps: `sq_fresh` (also on equivalences), `sq_euf`, `sq_collision`, `sq_intctxt`,
  `sq_birthday`, `sq_lazy_answers`, `sq_no_hit`, `sq_invariant`, `sq_weaken`, `sq_forall`.
-/

public section

namespace CatCrypt.Crypto.SquirrelLogic.SqTac

open Lean

/-- `sq_refl`: closes `Indist P.sys P.sys ε` (or `Indist P.sysS P.sysS ε`), by reflexivity at
bound `0`; a bound `ε` other than `0` leaves the goal `∀ ζ Z, 0 ≤ ε ζ Z`, closed by `zero_le`. -/
macro "sq_refl" : tactic =>
  `(tactic| first
    | exact fun _ => CatCrypt.Crypto.UCConcrete.DistC.refl _
    | (refine CatCrypt.Crypto.UCTransparent.Realizes.mono
        (fun _ => CatCrypt.Crypto.UCConcrete.DistC.refl _) ?_; intros; exact zero_le ..))

/-- `sq_sym`: turns `Indist P.sys Q.sys ε` into `Indist Q.sys P.sys ε` (Squirrel's `sym`). -/
macro "sq_sym" : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.UCCoupling.realizes_symm])

/-- `sq_trans R`: splits `Indist P.sys Q.sys ε` into `Indist P.sys R.sys ε₁` and
`Indist R.sys Q.sys ε₂` (`sysS` for protocols with cells). When `ε` is a sum the two summands
are `ε₁`, `ε₂`; otherwise they stay as metavariables and the goal
`∀ ζ Z, ε₁ ζ Z + ε₂ ζ Z ≤ ε ζ Z` comes last (Squirrel's `trans`). -/
macro "sq_trans" R:term:max u:(sqUsing)? : tactic =>
  `(tactic| first
    | sq_rule [CatCrypt.Crypto.UCTransparent.Realizes.trans] (I := ($R).sys) $[$u]?
    | sq_rule [CatCrypt.Crypto.UCTransparent.Realizes.trans] (I := ($R).sysS) $[$u]?)

/-- `sq_induction H b c`: induction over the rounds of the environment, from the hybrids `H`, the
bounds `b` of the steps and the end bound `c` (Squirrel's `induction` on an equivalence goal). -/
macro "sq_induction" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProto.indist_induction_rounds]
    $[$a]* $[$u]?)

/-- `sq_fa C`: on `Indist (P.mapOut C).sys (Q.mapOut C).sys ε`, removes the name-free context `C`
of the outputs, giving `Indist P.sys Q.sys ε'` with `ε'` read from `ε`; `C` is read from the
goal when omitted (Squirrel's `fa`). -/
macro "sq_fa" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProto.indist_fa] $[$a]* $[$u]?)

/-- `sq_deduce C (P := P₀) (Q := Q₀)`: the outputs of the goal's protocols are those of `P₀` and
`Q₀` in the name-free context `C`; the goal becomes `Indist P₀.sys Q₀.sys ε'` (Squirrel's
`deduce`). -/
macro "sq_deduce" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProto.indist_deduce] $[$a]* $[$u]?)

/-- `sq_enrich t`: adds the term `t` to every output of the goal's protocols (Squirrel's
`enrich`). -/
macro "sq_enrich" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProto.indist_enrich] $[$a]* $[$u]?)

/-- `sq_rewrite_cond`: on `Indist P.sys Q.sys δ` with `P` and `Q` differing only in their
conditions, leaves the local goal that the conditions agree (Squirrel's `rewrite` of a condition,
`equivalent` at a condition). -/
macro "sq_rewrite_cond" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProto.indist_rewrite_cond,
    CatCrypt.Crypto.SquirrelLogic.SqProtoS.indist_rewrite_cond] $[$a]* $[$u]?)

/-- `sq_fresh`: `fresh` on a local goal (`sq_fresh s y t` for `fresh_local`, `fresh_localS`) or on
an equivalence (`sq_fresh a s g π` for `fresh_global`, `fresh_globalS`). -/
macro "sq_fresh" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.fresh_local,
    CatCrypt.Crypto.SquirrelLogic.fresh_localS, CatCrypt.Crypto.SquirrelLogic.fresh_global,
    CatCrypt.Crypto.SquirrelLogic.fresh_globalS] $[$a]* $[$u]?)

/-- `sq_prf d enc G`: `prf` at the name-point spot `d` (`prf_names`) or the pair spot `d`
(`prf_pairs`), or `sq_prf k h₀ enc G` on both sides (`prf_rule_both`). -/
macro "sq_prf" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.prf_names,
    CatCrypt.Crypto.SquirrelLogic.prf_pairs,
    CatCrypt.Crypto.SquirrelLogic.prf_rule_both] $[$a]* $[$u]?)

/-- `sq_ddh d femb c ic ι priv pub ecdh ea eb ec`: Squirrel's `ddh` (`ddh_rule`). -/
macro "sq_ddh" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.ddh_rule] $[$a]* $[$u]?)

/-- `sq_cca1 d a₀ i₀ m m' S kg pkMsg decMsg q`: Squirrel's `cca1` (`cca1_rule`). -/
macro "sq_cca1" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.cca1_rule] $[$a]* $[$u]?)

/-- `sq_crypto_cells E D`: the `crypto` rule on `Indist P.sysS Q.sysS` (`crypto_ruleS`) at the
equivalence `E` and the simulator `D`, with the deduction goals left or given after `using`. -/
macro "sq_crypto_cells" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.crypto_ruleS] $[$a]* $[$u]?)

/-- `sq_name_guess tbl a₀ i₀ kt s y`: a name read only at a table point can be replaced by a fresh
answer (`nameGuess_ruleS`). -/
macro "sq_name_guess" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.nameGuess_ruleS] $[$a]* $[$u]?)

/-- `sq_euf k h₀ enc G c`: `euf` on a local goal in the PRF or the guessing form (read from the
bound), over protocols with or without cells, or `sq_euf d` for signatures (`euf_sig_rule`). -/
macro "sq_euf" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.euf_rule_prf,
    CatCrypt.Crypto.SquirrelLogic.euf_rule,
    CatCrypt.Crypto.SquirrelLogic.euf_ruleS_prf,
    CatCrypt.Crypto.SquirrelLogic.euf_ruleS,
    CatCrypt.Crypto.SquirrelLogic.euf_sig_rule] $[$a]* $[$u]?)

/-- `sq_collision hs k i₀ e enc u v`: Squirrel's `collision` (`collision_rule`,
`collision_ruleS`). -/
macro "sq_collision" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.collision_rule,
    CatCrypt.Crypto.SquirrelLogic.collision_ruleS] $[$a]* $[$u]?)

/-- `sq_intctxt d`: Squirrel's `intctxt` on a local goal (`intctxt_ruleS`). -/
macro "sq_intctxt" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.intctxt_ruleS] $[$a]* $[$u]?)

/-- `sq_birthday tbl`: the values of a lazily sampled table are distinct
(`rfBirthday_ruleS`). -/
macro "sq_birthday" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProtoS.rfBirthday_ruleS] $[$a]* $[$u]?)

/-- `sq_lazy_answers avoid c`: lazily sampled answers are distinct (`lazyAnswers_ruleS`). -/
macro "sq_lazy_answers" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProtoS.lazyAnswers_ruleS] $[$a]* $[$u]?)

/-- `sq_no_hit tbl a₀ i₀ kt`: a name read only at a table point does not hit the table
(`noHit_ruleS`). -/
macro "sq_no_hit" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqProtoS.noHit_ruleS] $[$a]* $[$u]?)

/-- `sq_invariant`: a local formula holds with error `0` from an invariant of the run of a
protocol with cells (`SqHoldsHS.of_inv`). -/
macro "sq_invariant" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqHoldsHS.of_inv] $[$a]* $[$u]?)

/-- `sq_weaken (φ := φ₀)`: replaces the formula of a local goal by the stronger `φ₀`, the
implication as a further goal (Squirrel's `have` of a local fact). -/
macro "sq_weaken" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqHoldsH.mono,
    CatCrypt.Crypto.SquirrelLogic.SqHolds.mono,
    CatCrypt.Crypto.SquirrelLogic.SqHoldsHS.weaken] $[$a]* $[$u]?)

/-- `sq_forall J`: the union bound of a local formula quantified over a finite set
(`SqHoldsH.forall`, `SqHolds.forall`). -/
macro "sq_forall" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.SqHoldsH.forall,
    CatCrypt.Crypto.SquirrelLogic.SqHolds.forall] $[$a]* $[$u]?)

end CatCrypt.Crypto.SquirrelLogic.SqTac
