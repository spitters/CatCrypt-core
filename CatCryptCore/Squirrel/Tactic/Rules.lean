/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Squirrel.State.Fresh
public import CatCryptCore.Crypto.UCPullbackMetric

/-!
# Weakening and the structural rules used by the step tactics of SquirrelLogic

The rules that the step tactics (`CatCrypt.Crypto.SquirrelLogic.Tactic.Steps`) need beyond the
rule files: weakening of the bound and of the formula of a judgement, and `enrich`.

## Main results

* `SqHoldsH.weaken`, `SqHoldsHS.weaken` — a local formula holds at a weaker formula and a larger
  bound.
* `SqProto.indist_enrich` — Squirrel's `enrich`: an equivalence with a term added to every
  output gives the equivalence without it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- Weakening of a local formula over the history and of its error. -/
theorem SqHoldsH.weaken {P : SqProto N F A}
    {φ ψ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ δ' : SqBound F A}
    (h : SqHoldsH P φ δ) (hφ : ∀ ν pre x, φ ν pre x = true → ψ ν pre x = true)
    (hδ : ∀ ζ Z, δ ζ Z ≤ δ' ζ Z) : SqHoldsH P ψ δ' :=
  fun ζ Z => (SqHoldsH.mono hφ h ζ Z).trans (hδ ζ Z)

/-- Weakening of a local formula over the history and of its error, for protocols with cells. -/
theorem SqHoldsHS.weaken {C : CellSig} {P : SqProtoS N F A C}
    {φ ψ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ δ' : SqBound F A}
    (h : SqHoldsHS P φ δ) (hφ : ∀ ν pre x, φ ν pre x = true → ψ ν pre x = true)
    (hδ : ∀ ζ Z, δ ζ Z ≤ δ' ζ Z) : SqHoldsHS P ψ δ' := by
  intro ζ Z
  refine le_trans (prBad_mono _ (fun c hs => ?_) Z) ((h ζ Z).trans (hδ ζ Z))
  beta_reduce at hs ⊢
  generalize ((P.absS c).1, (P.absS c).2.1) = s at hs ⊢
  rcases s with ⟨_ | ν, hs'⟩
  · simp [locBadH] at hs
  · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hs ⊢
    obtain ⟨x, hx, hψ⟩ := hs
    refine ⟨x, hx, ?_⟩
    cases hφx : φ ν (histBefore hs' x) x
    · rfl
    · simp [hφ ν _ x hφx] at hψ

/-- **Enrichment (`enrich`).** If `P` and `Q` are equivalent with the term `t` paired to each
output (`t` may read names and the output itself), they are equivalent as they stand, with the
bound of `fa` at the projection. -/
theorem SqProto.indist_enrich {P Q : SqProto N F A} {ε : SqBound F A} (t : STm N F Unit)
    (h : Indist (P.mapOut (.pair (.var ()) t)).sys (Q.mapOut (.pair (.var ()) t)).sys ε) :
    Indist P.sys Q.sys fun ζ Z => ε (ζ × SqMsg F) (ctxEnv (.fst (.var ())) Z) :=
  SqProto.indist_deduce (P := P.mapOut (.pair (.var ()) t)) (Q := Q.mapOut (.pair (.var ()) t))
    (P' := P) (Q' := Q) (.fst (.var ())) rfl (fun _ _ _ _ => rfl)
    (fun ν a i inp => by simp [SqProto.outVal, SqProto.mapOut, STm.eval_bind, STm.eval, Msg.fst])
    rfl (fun _ _ _ _ => rfl)
    (fun ν a i inp => by simp [SqProto.outVal, SqProto.mapOut, STm.eval_bind, STm.eval, Msg.fst])
    rfl h

end CatCrypt.Crypto.SquirrelLogic
