/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Hop

/-!
# Argument bounds along a game sequence

The passes `simplify`, `insertAssign`, `inlineLocal`, `useVar`, `liftIf`, `dropDead` and
`insertTest` keep the oracle and the argument list of every declaration of a package, so an
encoding with argument bounds at a game (`ExportEnc.ArgsSized`) has them at the game each of
these steps returns. The hypothesis of each of these steps is the argument bound at its first
game or `True`, so the hypotheses of a sequence of such steps follow from the argument bound at
the first game of the sequence.

## Main definitions

* `Step.keepsSized` — the steps `simplify`, `insertAssign`, `inlineLocal`, `useVar`, `liftIf`,
  `dropDead` and `insertTest`.

## Main results

* `ExportEnc.argsSized_mapGuard` — guards do not change the argument bounds.
* `Step.argsSized_run` — a step of `Step.keepsSized` keeps the argument bounds.
* `Step.hyp_of_sized` — the hypothesis of such a step follows from the argument bound.
* `Seq.hyp_of_sized` — the hypotheses of a sequence of such steps follow from the argument bound
  at its first game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The declarations of an oracle set with its guards mapped are those of the oracle set. -/
theorem OSet.decls_mapGuard (T : List (Exp S) → List (Exp S)) :
    ∀ Q : OSet S Imp I, (Q.mapGuard T).decls = Q.decls
  | .nil => rfl
  | .decl .. => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapGuard, OSet.decls, OSet.decls_mapGuard T Q₁, OSet.decls_mapGuard T Q₂]
  | .repl _ _ Q => by simp only [OSet.mapGuard, OSet.decls, OSet.decls_mapGuard T Q]

/-- The declarations of a package with its guards mapped are those of the package. -/
theorem Pkg.decls_mapGuard (T : List (Exp S) → List (Exp S)) (P : Pkg S Imp I) :
    (P.mapGuard T).decls = P.decls := by
  simp [Pkg.decls, Pkg.mapGuard, OSet.decls_mapGuard, List.flatMap_map]

/-- Encodings sized for a package are sized for the package with its guards mapped. -/
theorem ExportEnc.argsSized_mapGuard {enc : ExportEnc S I} {P : Pkg S Imp I}
    (T : List (Exp S) → List (Exp S)) (h : enc.ArgsSized P) : enc.ArgsSized (P.mapGuard T) := by
  intro o xs b hd
  rw [Pkg.decls_mapGuard] at hd
  exact h o xs b hd

/-- **A step that keeps the argument lists**: `simplify`, `insertAssign`, `inlineLocal`,
`useVar`, `liftIf`, `dropDead` and `insertTest`. -/
def Step.keepsSized : Step S I → Bool
  | .simplify _ _ | .insertAssign .. | .inlineLocal _ | .useVar _ _ | .liftIf _ _ | .dropDead _
  | .insertTest .. => true
  | _ => false

/-- The pass of a step of `Step.keepsSized` keeps the argument bounds of an encoding. -/
theorem Step.argsSized_pass {enc : ExportEnc S I} :
    ∀ {st : Step S I}, st.keepsSized = true → ∀ {G G' : Game S I}, enc.ArgsSized G →
      st.pass G = some G' → enc.ArgsSized G'
  | .simplify R hs, _, G, G', hS, h => by
    simp only [Step.pass, GameLang.simplify] at h
    split_ifs at h
    cases h
    exact ExportEnc.argsSized_mapGuard _ (ExportEnc.argsSized_mapBody _ hS)
  | .insertAssign s p x M, _, G, G', hS, h => by
    simp only [Step.pass, GameLang.insertAssign] at h
    split at h
    · cases h
    · split_ifs at h with hd
      cases h
      exact ExportEnc.argsSized_of_mapBody (Body.dropD [x]) (dropDead_eq hd ▸ hS)
  | .inlineLocal x, _, G, G', hS, h => by
    obtain ⟨M, rfl⟩ := inlineLocal_eq (by simpa only [Step.pass] using h)
    exact ExportEnc.argsSized_mapBody _ hS
  | .useVar x M, _, G, G', hS, h => by
    simp only [Step.pass, GameLang.useVar] at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hc
    obtain ⟨⟨H, hH⟩, heq⟩ := hc
    rw [hH] at heq
    obtain ⟨M₁, rfl⟩ := inlineLocal_eq hH
    obtain ⟨M₂, hM₂⟩ := inlineLocal_eq heq
    exact ExportEnc.argsSized_of_mapBody (Body.rmA x M₂)
      (hM₂ ▸ ExportEnc.argsSized_mapBody _ hS)
  | .liftIf F p, _, G, G', hS, h => by
    simp only [Step.pass, GameLang.liftIf] at h
    split_ifs at h
    cases h
    exact ExportEnc.argsSized_mapBody _ hS
  | .dropDead xs, _, G, G', hS, h => by
    have hd : GameLang.dropDead xs G = some G' := h
    rw [dropDead_eq hd]
    exact ExportEnc.argsSized_mapBody _ hS
  | .insertTest s p c, _, G, G', hS, h => by
    simp only [Step.pass, GameLang.insertTest] at h
    split at h
    · cases h
    · split_ifs at h with hd
      cases h
      exact ExportEnc.argsSized_of_mapBody _ (hd ▸ hS)

/-- **A step of `Step.keepsSized` keeps the argument bounds**: an encoding with argument bounds
at a game has them at the game the step returns. -/
theorem Step.argsSized_run {enc : ExportEnc S I} {st : Step S I} (hk : st.keepsSized = true)
    {G G' : Game S I} (hS : enc.ArgsSized G) (h : st.run G = some G') : enc.ArgsSized G' :=
  Step.argsSized_pass hk hS (Step.run_eq_some h).1

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The hypothesis of a step of `Step.keepsSized` at a game follows from the argument bound of
the encoding at the game. -/
theorem Step.hyp_of_sized {st : Step S I} (hk : st.keepsSized = true) {G : Game S I}
    (hS : enc.ArgsSized G) : st.Hyp ρ enc G := by
  cases st <;> simp only [Step.keepsSized, Bool.false_eq_true] at hk <;> first | exact hS | trivial

/-- **Hypotheses of a sized sequence.** The hypotheses of a sequence of steps of
`Step.keepsSized` follow from the argument bound of the encoding at its first game. -/
theorem Seq.hyp_of_sized {ss : List (Step S I)} (h : ∀ st ∈ ss, st.keepsSized = true)
    {G : Game S I} (hS : enc.ArgsSized G) : Seq.Hyp ρ enc ss G := by
  induction ss generalizing G with
  | nil => trivial
  | cons st ss ih =>
    exact ⟨Step.hyp_of_sized ρ enc (h st (by simp)) hS,
      fun G' hr => ih (fun st' hm => h st' (by simp [hm]))
        (Step.argsSized_run (h st (by simp)) hS hr)⟩

end CatCrypt.GameLang
