/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PassSquare
public import CatCryptCore.GameLang.Hop
public import CatCryptCore.GameLang.Pass.SwapTest
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of the passes of the game language as squares

Certified passes chained by the generic graded tactics over `gameIndistLevel`
(`CatCrypt.GameLang.PassSquare`).

## Main results

* `PassSquareExamples.passCert_chain_two`: two certified passes chained by `wrp_hybrid_upto`.
* `PassSquareExamples.fdh_lazify_moveUp_chain`, `PassSquareExamples.fdh_swap_removeAssign_chain`:
  the chains `lazify 9; moveUp 9` and `swap []; removeAssign 4` of the FDH fixture of the
  game-language tests, chained by `wrp_hybrid_upto`.
-/

set_option autoImplicit false
/-! ## Examples -/

@[expose] public section

namespace CatCrypt.GameLang.PassSquareExamples

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- One hop given as a hypothesis, at a larger bound. -/
example (G G' : Game S I) (b b' : CvBound I) (hb : b ≤ b')
    (h : Indist (G.game ρ enc).sys (G'.game ρ enc).sys b) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys b' := by
  wrp_steps_upto
  exact hb

/-- **Two certified passes chained**: the first game realizes the game the second pass returns
at the sum of the bounds of the two passes. -/
theorem passCert_chain_two (c₁ c₂ : PassCert S I) {G G₁ G₂ : Game S I} (hG : G.WF)
    (hG₁ : G₁.WF) (hH₁ : c₁.Hyp ρ enc G) (hH₂ : c₂.Hyp ρ enc G₁)
    (hp₁ : c₁.pass G = some G₁) (hp₂ : c₂.pass G₁ = some G₂) :
    Indist (G.game ρ enc).sys (G₂.game ρ enc).sys
      (c₁.bound ρ enc G + c₂.bound ρ enc G₁) := by
  have h₁ := c₁.sound ρ enc hG hH₁ hp₁
  have h₂ := c₂.sound ρ enc hG₁ hH₂ hp₂
  wrp_hybrid_upto [G₁]

/-- Three hops of bound `0` chained at bound `0`, the sum compared pointwise. -/
example (G G₁ G₂ G₃ : Game S I)
    (h₁ : Indist (G.game ρ enc).sys (G₁.game ρ enc).sys fun _ _ => 0)
    (h₂ : Indist (G₁.game ρ enc).sys (G₂.game ρ enc).sys fun _ _ => 0)
    (h₃ : Indist (G₂.game ρ enc).sys (G₃.game ρ enc).sys fun _ _ => 0) :
    Indist (G.game ρ enc).sys (G₃.game ρ enc).sys fun _ _ => 0 := by
  wrp_hybrid_upto [G₁, G₂]

end CatCrypt.GameLang.PassSquareExamples

/-! ## Chains of the game-language tests replayed by the generic tactics -/

namespace CatCrypt.GameLang.PassSquareExamples

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.SwapTest CatCrypt.GameLang.ExactTest
open CatCrypt.Crypto.UCTransparent

variable (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)

/-- `lazify 9; moveUp 9` with bound `0`: each hop by an exact pass found by the kernel
(`hopFree_sound`), the chain by `wrp_hybrid_upto` through the lazy game. -/
theorem fdh_lazify_moveUp_chain :
    Indist ((fdhGameG fdhOgenEager).game ρ enc).sys
      ((fdhGameG fdhOgenEager).game ρ enc).sys fun _ _ => 0 := by
  have h₁ : Indist ((fdhGameG fdhOgenEager).game ρ enc).sys
      ((fdhGameG fdhOgenLazy).game ρ enc).sys fun _ _ => 0 := by
    with_reducible refine hopFree_sound _ _ _ _ ?_
    decide +kernel
  have h₂ : Indist ((fdhGameG fdhOgenLazy).game ρ enc).sys
      ((fdhGameG fdhOgenEager).game ρ enc).sys fun _ _ => 0 := by
    with_reducible refine hopFree_sound _ _ _ _ ?_
    decide +kernel
  wrp_hybrid_upto [fdhGameG fdhOgenLazy]

/-- `swap []; removeAssign 4` under the argument bound of the intermediate game: the first hop
by `hopFree_sound`, the second by `Step.sound_to`, the chain by `wrp_hybrid_upto`. -/
theorem fdh_swap_removeAssign_chain (h : enc.ArgsSized (fdhGameG fdhOgenSw)) :
    Indist (fdhGame.game ρ enc).sys (fdhGameNoSk.game ρ enc).sys fun _ _ => 0 := by
  have h₁ : Indist (fdhGame.game ρ enc).sys ((fdhGameG fdhOgenSw).game ρ enc).sys
      fun _ _ => 0 := by
    with_reducible refine hopFree_sound _ _ _ _ ?_
    decide +kernel
  have h₂ := Step.sound_to ρ enc (.removeAssign 4) (G := fdhGameG fdhOgenSw)
    (G' := fdhGameNoSk) (by decide +kernel)
    ⟨h, Pkg.denArrKept_of_arrNil _ _ (Pkg.wfB_sound _ (by decide +kernel)) h
      (by decide +kernel)⟩ (by decide +kernel)
  wrp_hybrid_upto [fdhGameG fdhOgenSw]

end CatCrypt.GameLang.PassSquareExamples
