/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.KeySecrecy
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of key secrecy on the FDH fixture

The test oracle of the FDH fixture replaced by a key test. The real game draws the key `k` in the
oracle and returns it, `k <-R dom; return(k)`; the random game returns a fresh draw,
`y <-R dom; return(y)`, both at a return site of their own. The renaming `saRename k ↦ y` of the definition of the key takes the real
game to the random game, so the key is secret at bound `0`.

## Main results

* `realTest`, `randTest` — the bodies of the two tests.
* `t_run_real` — the renaming takes the real game to the random game.
* `t_secretKey` — secrecy of the key with one test session.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.KeySecrecyTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The real test: `k <-R dom; return(k)`, with `k = 9`. -/
noncomputable def realTest : Body fdhSig (ImpSig.empty fdhSig) :=
  .sample 9 FdhTy.dom (keyTestReal 9 [] 3)

/-- The random test: `y <-R dom; return(y)`, with `y = 10`. -/
noncomputable def randTest : Body fdhSig (ImpSig.empty fdhSig) := keyTestRand 10 FdhTy.dom [] 3

/-- **Test of the sequence of the real game.** The renaming of the key takes the real game to
the random game. -/
theorem t_run_real :
    Seq.run (Sd := Rule.Valid) [.saRename 9 [([], 10)]]
      ((fdhGameT fdhOT).keyTest (some 1) [1] realTest randTest false) =
      some ((fdhGameT fdhOT).keyTest (some 1) [1] realTest randTest true) := by
  decide

/-- **Test of `Seq.secretKey`.** The key of the test oracle is secret at the bound of the
renaming, `0`, for encodings whose arguments are sized. -/
theorem t_secretKey (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (henc : enc.ArgsSized ((fdhGameT fdhOT).keyTest (some 1) [1] realTest randTest false)) :
    CvSecretBit (fun b => ((fdhGameT fdhOT).keyTest (some 1) [1] realTest randTest b).game ρ enc)
      fun ζ Z =>
        Seq.bound ρ enc ([.saRename 9 [([], 10)]] : List (Step fdhSig fdhIface))
            ((fdhGameT fdhOT).keyTest (some 1) [1] realTest randTest false) ζ Z +
          Seq.bound ρ enc ([] : List (Step fdhSig fdhIface)) ((fdhGameT fdhOT).keyTest (some 1) [1] realTest randTest true) ζ Z :=
  Seq.secretKey ρ enc (fdhGameT fdhOT) (some 1) [1] realTest randTest ([.saRename 9 [([], 10)]] : List (Step fdhSig fdhIface)) ([] : List (Step fdhSig fdhIface))
    (Pkg.wfB_sound _ (by decide)) (Pkg.wfB_sound _ (by decide))
    ⟨henc, fun _ _ => trivial⟩ trivial t_run_real rfl

end CatCrypt.GameLang.KeySecrecyTest
