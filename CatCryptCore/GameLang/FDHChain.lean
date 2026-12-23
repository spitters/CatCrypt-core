/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHFindCond
public import CatCryptCore.GameLang.FDHInjF
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Steps

/-!
# FDH: the transitions from game 2 to game 8 at every instance

The checker accepts CryptoVerif's `expand` from game 2 to game 3 at the closed instance
(`fdhCvSteps₂_run`, evaluated by the kernel); its step `simplify` gives game 3 at every instance of
the primitives and every number of queries (`fdhCvG₂_simplify`), so games 2 and 3 realize each
other there (`fdhCvG₂_indist_G₃`). With the transitions proved outside the checker, 3 to 4
(`GameLang/FDHFindCond.lean`), 4 to 5 (`GameLang/FDHDefShrink.lean`), 5 to 6
(`GameLang/FDHMove.lean`), 6 to 7 (`GameLang/FDHMerge.lean`) and 7 to 8
(`GameLang/FDHRemoveAssign.lean`), games 2 and 8 realize each other with bound `0`
(`fdhCvG₂_indist_G₈`).

## Main results

* `fdhCvG₂_simplify`, `fdhCvG₂_indist_G₃` — `expand` at every instance.
* `fdhCvG₂_indist_G₈` — games 2 and 8 realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- **`simplify` gives game 3 from game 2 at every instance.** -/
theorem fdhCvG₂_simplify (qH qS : ℕ) :
    simplify (fdhCvRules P) {} (fdhCvG₂ P qH qS) = some (fdhCvG₃ P qH qS) := by
  have h : (fdhCvG₂ P qH qS).simplified (fdhCvRules P) {} = fdhCvG₃ P qH qS := rfl
  unfold simplify
  rw [h]
  split_ifs with hc
  · simp only [fdhCvG₂, fdhCvG₃, Pkg.mk.injEq] at hc
    simp at hc
    cases hc
  · rfl

/-- **Games 2 and 3 of the FDH trace realize each other with bound `0`** at every instance:
CryptoVerif's `expand`, the step `simplify` of the checker. -/
theorem fdhCvG₂_indist_G₃ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 :=
  simplify_sound ρ (fdhCvRules P) (fdhCvEnc P qH qS) {} (fdhCvG₂_simplify P qH qS)

/-- **Games 2 and 8 of the FDH trace realize each other with bound `0`** at every instance, through
the transitions 2 to 3 (`fdhCvG₂_indist_G₃`), 3 to 4 (`fdhCvG₃_indist_G₄`), 4 to 5
(`fdhCvG₄_indist_G₅`), 5 to 6 (`fdhCvG₅_indist_G₆`), 6 to 7 (`fdhCvG₆_indist_G₇`) and 7 to 8
(`fdhCvG₇_indist_G₈`). -/
theorem fdhCvG₂_indist_G₈ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := (((((fdhCvG₂_indist_G₃ P qH qS ρ).trans (fdhCvG₃_indist_G₄ P qH qS ρ)).trans
    (fdhCvG₄_indist_G₅ P qH qS ρ)).trans (fdhCvG₅_indist_G₆ P qH qS ρ)).trans
    (fdhCvG₆_indist_G₇ P qH qS ρ)).trans (fdhCvG₇_indist_G₈ P qH qS ρ)
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
