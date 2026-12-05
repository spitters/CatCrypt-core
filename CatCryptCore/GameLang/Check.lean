/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Code
public import CatCryptCore.GameLang.Seq

/-!
# The checker of game sequences on codes

The checker of a game sequence (`Seq.run`, core `GameLang/Seq.lean`) runs on a game. On a code of a
game (`Pkg.Code`, `GameLang/Code.lean`) it runs on the game the code decodes to: `Seq.runCode`
returns the code of the game the steps reach, and `Seq.check` whether the steps are accepted. On the
code of a game the checker is the checker of the game (`Seq.runCode_enc`), so a check that accepts
the code of a game gives the game the sequence reaches (`Seq.check_sound`); both are proved once,
for every coding and every step list. At a closed instance of a signature the kernel evaluates the
check (`decide +kernel`).

## Main results

* `Seq.runCode`, `Seq.check` — the checker of a step list on a code.
* `Seq.runCode_enc` — on the code of a game, the code of the game the checker reaches.
* `Seq.check_sound` — a check accepting the code of a game gives the game the sequence reaches.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {I : CvIface} (K : GameCoding S I)

/-- **The checker of a step list on a code**: the code of the game the steps reach from the game of
the code, `none` when a step is refused. -/
def Seq.runCode (sts : List (Step S I)) (c : Pkg.Code K.tab) :
    Option (Pkg.Code K.tab) :=
  (Seq.run sts (K.dec c)).map K.enc

/-- **The check of a step list on a code**: whether every step is accepted. -/
def Seq.check (sts : List (Step S I)) (c : Pkg.Code K.tab) : Bool :=
  (Seq.runCode K sts c).isSome

/-- **The checker on the code of a game** is the checker of the game, with the result encoded. -/
theorem Seq.runCode_enc (sts : List (Step S I)) (G : Game S I) :
    Seq.runCode K sts (K.enc G) = (Seq.run sts G).map K.enc := by
  rw [Seq.runCode, K.dec_enc]

/-- **Soundness of the check on codes.** A check accepting the code of a game gives the game the
sequence reaches from it, whose code is the code the checker returns. -/
theorem Seq.check_sound {sts : List (Step S I)} {G : Game S I}
    (h : Seq.check K sts (K.enc G) = true) :
    ∃ G', Seq.run sts G = some G' ∧ Seq.runCode K sts (K.enc G) = some (K.enc G') := by
  rw [Seq.check, Seq.runCode_enc, Option.isSome_map] at h
  obtain ⟨G', hG'⟩ := Option.isSome_iff_exists.mp h
  exact ⟨G', hG', by rw [Seq.runCode_enc, hG', Option.map_some]⟩

end CatCrypt.GameLang
