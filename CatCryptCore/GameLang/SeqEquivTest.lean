/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SeqEquiv
public import CatCryptCore.GameLang.SeqTest

/-!
# Test of an equivalence query on the FDH fixture

From the game with the binder `X <- hash(hk, m')` before the forgery test, `use_variable X`
reaches the game whose test reads `X`; from the other end, the game without the binder, `insert`
of the binder and then `use_variable X` reach the same game. The two games are therefore
indistinguishable at the sum of the bounds of the two sequences (`Seq.queryEquiv`).

## Main results

* `fdhLeft_run`, `fdhRight_run` — the two sequences return the same game; `fdhInsert_run` — the
  first step of the right sequence.
* `t_fdh_queryEquiv` — the game with the binder realizes the game without it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SeqEquivTest

open CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.GameLang.LocalTest

/-- The binder `X <- hash(hk, m')` that the right end inserts before the forgery test. -/
noncomputable def fdhBinder : Exp fdhSig := .app FdhFn.hash [.var 0 [], .var 6 []]

/-- The sequence from the left end: `use_variable X` in the game with the binder. -/
noncomputable def fdhLeft : List (Step fdhSig fdhIface) := [.useVar 9 fdhBinder]

/-- The sequence from the right end: `insert` of the binder, then `use_variable X`, in the game
without the binder. -/
noncomputable def fdhRight : List (Step fdhSig fdhIface) :=
  [.insertAssign (some 1) [1] 9 fdhBinder, .useVar 9 fdhBinder]

/-- The left sequence returns the game whose forgery test reads `X`. -/
theorem fdhLeft_run : Seq.run fdhLeft (fdhGameT fdhOTX) = some (fdhGameT fdhOTU) := by
  decide

/-- The right sequence returns the same game. -/
theorem fdhRight_run : Seq.run fdhRight (fdhGameT fdhOT) = some (fdhGameT fdhOTU) := by
  decide

/-- The insertion of the binder returns the game with the binder. -/
theorem fdhInsert_run : (Step.insertAssign (Sd := Rule.Valid) (some 1) [1] 9 fdhBinder).run
    (fdhGameT fdhOT) = some (fdhGameT fdhOTX) := by
  decide

/-- **The equivalence query on the FDH fixture.** Under the argument bounds of the encoding at the
games the steps start from, the game with the binder `X` realizes the game without it at the sum
of the bounds of the two sequences. -/
theorem t_fdh_queryEquiv (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (hX : enc.ArgsSized (fdhGameT fdhOTX)) (h : enc.ArgsSized (fdhGameT fdhOT)) :
    Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOT).game ρ enc).sys fun ζ Z =>
      Seq.bound ρ enc fdhLeft (fdhGameT fdhOTX) ζ Z +
        Seq.bound ρ enc fdhRight (fdhGameT fdhOT) ζ Z :=
  Seq.queryEquiv ρ enc fdhLeft fdhRight (Pkg.wfB_sound _ (by decide))
    (Pkg.wfB_sound _ (by decide)) ⟨hX, fun _ _ => trivial⟩
    ⟨h, fun G hG => ⟨Option.some.inj (fdhInsert_run.symm.trans hG) ▸ hX, fun _ _ => trivial⟩⟩
    fdhLeft_run fdhRight_run

end CatCrypt.GameLang.SeqEquivTest
