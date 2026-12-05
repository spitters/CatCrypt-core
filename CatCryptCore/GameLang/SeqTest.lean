/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.Pass.ExactTest
public import CatCryptCore.GameLang.Pass.LocalTest
public import CatCryptCore.GameLang.Pass.LiftIfTest
public import CatCryptCore.GameLang.CryptoLocTest

/-!
# Tests of the checker of a game sequence on the FDH fixture

The sequence `remove_assign binder sk; move binder X` from the FDH game with the binder
`X <- hash(hk, m')` before the forgery test: the checker returns the game without `sk` and with
`X` moved into both branches of the test, and the first and the last game are indistinguishable
with the bound of the sequence. A sequence whose second step is refused returns `none`. The steps
of the local passes, `liftIf`, `insertTest` and `cryptoLoc` are run on their fixtures. A
certified pass (`PassCert`), here `insertTest` with its soundness, runs as the step `cert`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SeqTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.Crypto.UCTransparent

/-- The FDH game with the binder `X` before the forgery test. -/
noncomputable def fdhStart : Game fdhSig fdhIface := fdhGameT fdhOTX

/-- The FDH game without `sk` and with the binder `X` in both branches of the forgery test. -/
noncomputable def fdhEnd : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen')
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS'))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOTX'))]

/-- The sequence `remove_assign binder sk; move binder X`. -/
noncomputable def fdhSteps : List (Step fdhSig fdhIface) := [.removeAssign 4, .moveDown [9]]

/-- The checker runs the sequence to the game without `sk` and with `X` moved. -/
theorem fdhSteps_run : Seq.run fdhSteps fdhStart = some fdhEnd := by
  decide

/-- The sequence with a second `move binder X`, which no binder of `X` before an `if` admits, is
refused. -/
example : Seq.run (fdhSteps ++ [.moveDown [9]]) fdhStart = none := by
  decide

/-- **Soundness of the sequence.** Under the argument bound of the encoding, the first and the last
game are indistinguishable with the bound of the sequence. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (henc : enc.ArgsSized fdhStart) :
    Realizes (fdhStart.game ρ enc).sys (fdhEnd.game ρ enc).sys
      (Seq.bound ρ enc fdhSteps fdhStart) :=
  Seq.sound ρ enc fdhSteps (Pkg.wfB_sound _ (by decide))
    ⟨⟨henc, Pkg.denArrKept_of_arrNil ρ enc (Pkg.wfB_sound _ (by decide)) henc (by decide)⟩,
      fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩ fdhSteps_run

/-- The step `insertAssign` places `X <- hash(hk, m')` before the forgery test. -/
example : Seq.run (Sd := Rule.Valid)
    [.insertAssign (some 1) [1] 9 (.app FdhFn.hash [.var 0 [], .var 6 []])]
    (fdhGameT fdhOT) = some (fdhGameT fdhOTX) := by
  decide

open CatCrypt.GameLang.LocalTest in
/-- The step `useVar` replaces `hash(hk, m')` in the condition of the forgery test by `X`. -/
example : Seq.run (Sd := Rule.Valid) [.useVar 9 (.app FdhFn.hash [.var 0 [], .var 6 []])]
    (fdhGameT fdhOTX) = some (fdhGameT fdhOTU) := by
  decide

open CatCrypt.GameLang.LocalTest in
/-- The step `inlineLocal` replaces the read of `X` by its definition and removes the
definition. -/
example : Seq.run (Sd := Rule.Valid) [.inlineLocal 9] (fdhGameT fdhOTU) =
    some (fdhGameT fdhOT) := by
  decide

open CatCrypt.GameLang.LiftIfTest in
/-- The step `liftIf` lifts the conditional out of the assignment of the oracle. -/
example : Seq.run (Sd := Rule.Valid) [.liftIf iIf []] iGame = some iGame' := by
  decide

/-- The forgery test with the test `m' = s` on its two arguments before its `find`, the `find` in
both branches. -/
noncomputable def fdhOTI : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.ite (.app FdhFn.eq [.var 6 [], .var 7 []])
      (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil) (.abort FdhEvName.forge))
      (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil) (.abort FdhEvName.forge)))
    .yield

/-- The step `insertTest` places the test `m' = s` before the `find` of the forgery test, with
the `find` in both branches. -/
example : Seq.run (Sd := Rule.Valid)
    [.insertTest (some 1) [1, 0] (.app FdhFn.eq [.var 6 [], .var 7 []])]
    (fdhGameT fdhOT) = some (fdhGameT fdhOTI) := by
  decide

open CatCrypt.GameLang.CryptoTest CatCrypt.GameLang.CryptoLocTest in
/-- The step `cryptoLoc` accepts the game of `CryptoLocTest` that draws the key of the left side at
the head of its oracle, and returns the game with the right side. -/
theorem cryptoLoc_run :
    Step.run (Sd := Rule.Valid) (.cryptoLoc tEquiv tCtx tLoc) tGameLazy = some tGame' := by
  decide

open CatCrypt.GameLang.CryptoTest CatCrypt.GameLang.CryptoLocTest in
/-- **Soundness of the `cryptoLoc` step**: the lazy game and the game with the right side are
indistinguishable with the bound of the `crypto` step. -/
example (ρ : ParamVal) :
    Realizes (tGameLazy.game ρ tEnc).sys (tGame'.game ρ tEnc).sys
      ((Step.cryptoLoc (Sd := Rule.Valid) tEquiv tCtx tLoc).bound ρ tEnc tGameLazy) :=
  Step.sound ρ tEnc _ (Pkg.wfB_sound _ (by decide)) (fun _ _ _ _ _ => rfl) cryptoLoc_run

open CatCrypt.GameLang.CryptoTest CatCrypt.GameLang.CryptoLocTest in
/-- The step `cryptoLoc` refuses the game whose drawn key is also the argument of its oracle. -/
example : Step.run (Sd := Rule.Valid) (.cryptoLoc tEquiv tCtx tLoc) tGameArg = none := by
  decide

/-- The pass `insertTest s p c` as a certified pass, with hypothesis `True` and bound `0`. -/
noncomputable def insertTestCert (s : Option Site) (p : Path) (c : Exp fdhSig) :
    PassCert fdhSig fdhIface where
  pass := insertTest s p c
  Hyp _ _ _ := True
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ _ h := insertTest_sound ρ enc s p c h

/-- The step `cert` of the certified `insertTest` runs as the step `insertTest`. -/
theorem cert_run : Seq.run (Sd := Rule.Valid)
    [.cert (insertTestCert (some 1) [1, 0] (.app FdhFn.eq [.var 6 [], .var 7 []]))]
    (fdhGameT fdhOT) = some (fdhGameT fdhOTI) := by
  decide

/-- The step `cert` refuses where its pass refuses: the test inserted at a path with no body. -/
example : Seq.run (Sd := Rule.Valid)
    [.cert (insertTestCert (some 1) [7, 7] (.app FdhFn.eq [.var 6 [], .var 7 []]))]
    (fdhGameT fdhOT) = none := by
  decide

/-- **Soundness of the `cert` step**: the games are indistinguishable with the bound of the
certified pass. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Realizes ((fdhGameT fdhOT).game ρ enc).sys ((fdhGameT fdhOTI).game ρ enc).sys
      (Seq.bound ρ enc [Step.cert (Sd := Rule.Valid)
        (insertTestCert (some 1) [1, 0] (.app FdhFn.eq [.var 6 [], .var 7 []]))]
        (fdhGameT fdhOT)) :=
  Seq.sound ρ enc _ (Pkg.wfB_sound _ (by decide)) ⟨trivial, fun _ _ => trivial⟩ cert_run

end CatCrypt.GameLang.SeqTest
