/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Check
public import CatCryptCore.GameLang.CodeTest
public meta import CatCryptCore.GameLang.Check
public meta import CatCryptCore.GameLang.CodeTest
public import CatCryptCore.GameLang.FDHMerge
public import CatCryptCore.GameLang.Pass.InsertFindTest
public import CatCryptCore.GameLang.Pass.ReplaceTest
public import CatCryptCore.GameLang.Pass.StepCert
public import CatCryptCore.GameLang.Pass.EraseTest

/-!
# Tests of the checker on codes: the games of the imported FDH trace

The check of step lists on the codes of the games of the imported FDH trace at the closed
instance of the primitives, evaluated by the kernel (`decide +kernel`).

## Main results

* `t_check_exact` — the exact hop from game 1 to itself is accepted on its code.
* `t_check_refuse` — removing the assignment of `4` in game 1 is refused on its code.
* `t_check_two`, `t_check_run` — a list of two steps accepted on the code, and the game it
  reaches, from the soundness of the check.
* `t_check_dropBranch`, `t_run_dropBranch`, `t_sound_dropBranch` — CryptoVerif's `merge branches`
  from game 6 to game 7 as the step `dropBranch`: accepted on the code of game 6, reaching game 7,
  sound at bound `0` from the simulation of the bodies of `OT` (`fdhCvOT_sim`).
* `t_run_insertFind`, `t_run_insertLet`, `t_run_replace`, `t_run_mergeArrays` — the steps
  `insertFind`, `insertLet`, `replace` and `mergeArrays` of the certified passes on the FDH
  fixture of core `GameLang/SyntaxTest.lean`, and refusals.
* `t_sound_insertFind`, `t_sound_replace`, `t_sound_mergeArrays` — their soundness through
  `Seq.sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CheckTest

open CatCrypt.Crypto.CryptoVerifLogic.Import.FDH CatCrypt.GameLang.CodeTest
open CatCrypt.Crypto.UCTransparent

/-- The coding of the FDH trace at the closed instance. -/
abbrev K₀ := fdhCoding fdhCvPrims₀ 0 0

/-- Game 1 at the closed instance. -/
abbrev G₁ := fdhCvG₁ fdhCvPrims₀ 0 0

/-- **The exact hop from game 1 to itself is accepted on its code.** -/
theorem t_check_exact : Seq.check K₀ [.exactHop G₁] (K₀.enc G₁) = true := by
  decide +kernel

/-- The checker is computable: the exact hop of `t_check_exact` is accepted by compiled code. -/
example : Seq.check K₀ [.exactHop G₁] (K₀.enc G₁) = true := by
  native_decide

/-- **Removing the assignment of `4` in game 1 is refused on its code**: its term reads the draw
`1`, which is not an initial draw. -/
theorem t_check_refuse : Seq.check K₀ [.removeAssign 4] (K₀.enc G₁) = false := by
  decide +kernel

/-- **Two steps on the code of game 1**: the exact hop to game 1, twice. -/
theorem t_check_two : Seq.check K₀ [.exactHop G₁, .exactHop G₁] (K₀.enc G₁) = true := by
  decide +kernel

/-- **The game the checked list reaches**, from the soundness of the check on codes. -/
theorem t_check_run :
    ∃ G', Seq.run (Sd := Rule.Valid) [.exactHop G₁, .exactHop G₁] G₁ = some G' ∧
    Seq.runCode K₀ [.exactHop G₁, .exactHop G₁] (K₀.enc G₁) = some (K₀.enc G') :=
  Seq.check_sound K₀ t_check_two

/-! ## The steps of the certified passes -/

/-- Game 6 at the closed instance. -/
noncomputable abbrev G₆ := fdhCvG₆ fdhCvPrims₀ 0 0

/-- Game 7 at the closed instance. -/
noncomputable abbrev G₇ := fdhCvG₇ fdhCvPrims₀ 0 0

/-- The encoding of the FDH trace at the closed instance. -/
noncomputable abbrev E₀ := fdhCvEnc fdhCvPrims₀ 0 0

/-- The step `merge branches` from game 6 to game 7: the second branch of the `find` of `OT`
dropped, compared through the games erasing `fdhCvMergeX`. -/
noncomputable abbrev stDrop : Step (fdhCvSig fdhCvPrims₀) (fdhCvIface fdhCvPrims₀ 0 0) :=
  .dropBranch fdhCvMergeX (fdhCvOT₆ fdhCvPrims₀) 1

/-- **`merge branches` is accepted on the code of game 6.** -/
theorem t_check_dropBranch : Seq.check K₀ [stDrop] (K₀.enc G₆) = true := by
  decide +kernel

/-- **`merge branches` reaches game 7.** -/
theorem t_run_dropBranch : Seq.run [stDrop] G₆ = some G₇ := by
  decide +kernel

/-- Dropping a branch past the end of the `find` of `OT` is refused on the code of game 6. -/
theorem t_check_dropBranch_refuse :
    Seq.check K₀ [.dropBranch fdhCvMergeX (fdhCvOT₆ fdhCvPrims₀) 2] (K₀.enc G₆) =
      false := by
  decide +kernel

/-- **Soundness of `merge branches`.** Games 6 and 7 are indistinguishable with the bound of the
step, `0`, under the argument bound of the encoding and the simulation of the bodies of `OT`. -/
theorem t_sound_dropBranch (ρ : ParamVal) :
    Indist (G₆.game ρ E₀).sys (G₇.game ρ E₀).sys (Seq.bound ρ E₀ [stDrop] G₆) := by
  refine Seq.sound ρ _ [stDrop] (Pkg.wfB_sound _ (fdhCvG₆_wfB fdhCvPrims₀ 0 0))
    ⟨⟨fdhCvG₆_argsSized fdhCvPrims₀ 0 0, fun b₁ hb₁ _ _ _ ι _ _ s hs => ?_⟩,
      fun _ _ => trivial⟩ t_run_dropBranch
  have hb : b₁ = fdhCvOT₇ fdhCvPrims₀ := by
    have h7 : (fdhCvOT₆ fdhCvPrims₀).dropBranch? 1 = some (fdhCvOT₇ fdhCvPrims₀) := by
      decide +kernel
    rw [h7] at hb₁
    exact (Option.some.inj hb₁).symm
  subst hb
  exact fdhCvOT_sim ρ ι s fun x hx w hw => hs x hx w (Or.inl hw)

section Fixture

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.GameLang.InsertFindTest
open CatCrypt.GameLang.ReplaceTest CatCrypt.GameLang.SimplifyTest CatCrypt.GameLang.EraseTest

/-- **The step `insertFind`** inserts the `find` over the signed messages before the forgery
test. -/
theorem t_run_insertFind :
    Seq.run (Sd := Rule.Valid) [.insertFind (some 1) [1] qSigned] (fdhGameT fdhOT) =
      some (fdhGameT (insFind qSigned fdhOT)) := by
  decide

/-- **The step `insertLet`** inserts the pattern match `let x = m'` before the forgery test. -/
theorem t_run_insertLet :
    Seq.run (Sd := Rule.Valid) [.insertLet (some 1) [1] (.var 9 FdhTy.dom) (.var 6 [])]
      (fdhGameT fdhOT) = some (fdhGameT (insLet (.var 9 FdhTy.dom) (.var 6 []) fdhOT)) := by
  decide

/-- The step `insertFind` refuses an index variable the game already uses. -/
example : Seq.run (Sd := Rule.Valid)
    [.insertFind (some 1) [1]
      [([(8, 1)], [(5, [.var 8 []])], .app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])]]
    (fdhGameT fdhOT) = none := by
  decide

/-- **The step `replace`** turns the forgery test of game 10 into that of game 11. -/
theorem t_run_replace :
    Seq.run (Sd := Rule.Valid) [.replace fdhRules 2 tRepl mRepl premRepl { fuel := 2 }]
      (fdhGameT fdhOT10) = some (fdhGameT fdhOT11) := by
  decide

/-- The step `replace` refuses the replacement without its premise. -/
example : Seq.run (Sd := Rule.Valid) [.replace fdhRules 2 tRepl mRepl [] { fuel := 2 }]
    (fdhGameT fdhOT10) = none := by
  decide

/-- **The step `mergeArrays`** merges the array `10`, defined in the else branch of the test, into
the array `9` of the then branch: the inverse of `saRename 9 [([1], 10)]`. -/
theorem t_run_mergeArrays :
    Seq.run (Sd := Rule.Valid) [.mergeArrays 9 [10]] (fdhGameT fdhOTX'') =
      some (fdhGameT fdhOTX') := by
  decide

/-- The step `mergeArrays` refuses a merge that `saRename` does not map back: merging `9` into
`10` in the game with the single array `9`, where nothing is renamed. -/
example : Seq.run (Sd := Rule.Valid) [.mergeArrays 10 [9]] (fdhGameT fdhOTX') = none := by
  decide

/-- **Soundness of the step `insertFind`** through `Seq.sound`. -/
theorem t_sound_insertFind (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Indist ((fdhGameT fdhOT).game ρ enc).sys ((fdhGameT (insFind qSigned fdhOT)).game ρ enc).sys
      (Seq.bound (Sd := Rule.Valid) ρ enc [.insertFind (some 1) [1] qSigned]
        (fdhGameT fdhOT)) :=
  Seq.sound ρ enc _ (Pkg.wfB_sound _ (by decide)) ⟨trivial, fun _ _ => trivial⟩
    t_run_insertFind

/-- **Soundness of the step `replace`** through `Seq.sound`. -/
theorem t_sound_replace (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Indist ((fdhGameT fdhOT10).game ρ enc).sys ((fdhGameT fdhOT11).game ρ enc).sys
      (Seq.bound (Sd := Rule.Valid) ρ enc [.replace fdhRules 2 tRepl mRepl premRepl { fuel := 2 }]
        (fdhGameT fdhOT10)) :=
  Seq.sound ρ enc _ (Pkg.wfB_sound _ (by decide)) ⟨trivial, fun _ _ => trivial⟩ t_run_replace

/-- **Soundness of the step `mergeArrays`** through `Seq.sound`, under the argument bound of the
encoding. -/
theorem t_sound_mergeArrays (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (henc : enc.ArgsSized (fdhGameT fdhOTX'')) :
    Indist ((fdhGameT fdhOTX'').game ρ enc).sys ((fdhGameT fdhOTX').game ρ enc).sys
      (Seq.bound (Sd := Rule.Valid) ρ enc [.mergeArrays 9 [10]] (fdhGameT fdhOTX'')) :=
  Seq.sound ρ enc _ (Pkg.wfB_sound _ (by decide)) ⟨henc, fun _ _ => trivial⟩ t_run_mergeArrays

end Fixture

end CatCrypt.GameLang.CheckTest
