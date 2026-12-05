/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Normalize
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of `normalize` and `exactHop` on the FDH fixture

Two FDH games that differ by the inlined assignment `sk <- skgen(r)` and by the order of two
independent draws in the forgery test have the same normal form, and `exactHop` relates them with
bound `0`. The initial FDH game has a different normal form.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.NormalizeTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest
open CatCrypt.Crypto.UCTransparent

/-- The FDH game with the key generation body `g`, the signing body `s` and the forgery test
`t`. -/
noncomputable def fdhGameN (g s t : Body fdhSig (ImpSig.empty fdhSig)) : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] g)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] s))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] t))]

/-- The FDH game with `sk`, whose forgery test first draws `10`, then `9`. -/
noncomputable def fdhGameA : Game fdhSig fdhIface :=
  fdhGameN fdhOgen fdhOS (.sample 10 FdhTy.dom <| .sample 9 FdhTy.dom fdhOT)

/-- The FDH game with `sk` inlined, whose forgery test first draws `9`, then `10`. -/
noncomputable def fdhGameB : Game fdhSig fdhIface :=
  fdhGameN fdhOgen' fdhOS' (.sample 9 FdhTy.dom <| .sample 10 FdhTy.dom fdhOT)

/-- Both games pass the check of packages. -/
example : fdhGameA.wfB = true ∧ fdhGameB.wfB = true := by decide

/-- The two games have the same normal form. -/
example : normalize fdhGameA = normalize fdhGameB := by decide

/-- The initial FDH game has another normal form. -/
example : normalize fdhGame ≠ normalize fdhGameA := by decide

/-- **An exact hop.** Under the argument bounds of the encoding, the two games are
indistinguishable with bound `0`. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (hA : enc.ArgsSized fdhGameA)
    (hB : enc.ArgsSized fdhGameB) :
    Realizes (fdhGameA.game ρ enc).sys (fdhGameB.game ρ enc).sys fun _ _ => 0 :=
  exactHop ρ enc (by decide) (by decide) hA hB (by decide)

end CatCrypt.GameLang.NormalizeTest
