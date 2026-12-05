/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq

/-!
# Equivalence queries along two game sequences

CryptoVerif proves an equivalence query `query_equiv(L, R)` by transforming the game of `L`
forward and, after `start_from_other_end`, the game of `R` forward, until both reach the same
game. In the game language the two transformations are two game sequences checked by `Seq.run`:
one from the left game `G₀` and one from the right game `G₁`, both returning the game `H`. The
soundness of the checker (`Seq.sound`) gives `G₀` realizing `H` and `G₁` realizing `H`, and the
second is read backwards, so that the two are joined by `Realizes.trans` into `G₀` realizing `G₁`
with the sum of the bounds of the two sequences (`Seq.queryEquiv`). Its converse direction, `G₁`
realizing `G₀` at the same sum, is `Seq.queryEquiv_symm`.

The example on the FDH fixture is in `SeqEquivTest`.

## Main results

* `Seq.queryEquiv` — two sequences from the two games of an equivalence query that return the
  same game give the realization of the right game by the left one, at the sum of their bounds.
* `Seq.queryEquiv_symm` — the same in the other direction.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface}

namespace Seq

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **An equivalence query along two game sequences.** If a sequence `ss` from the left game
`G₀` and a sequence `ss'` from the right game `G₁` return the same game, under the hypotheses of
their steps, the left game realizes the right one at the sum of the bounds of the two sequences:
the first sequence read forward, the second backward, joined by `Realizes.trans`. -/
theorem queryEquiv (ss ss' : List (Step S I)) {G₀ G₁ H : Game S I} (h₀ : G₀.WF) (h₁ : G₁.WF)
    (hH₀ : Hyp ρ enc ss G₀) (hH₁ : Hyp ρ enc ss' G₁) (hr₀ : run ss G₀ = some H)
    (hr₁ : run ss' G₁ = some H) :
    Realizes (G₀.game ρ enc).sys (G₁.game ρ enc).sys fun ζ Z =>
      bound ρ enc ss G₀ ζ Z + bound ρ enc ss' G₁ ζ Z :=
  (sound ρ enc ss h₀ hH₀ hr₀).trans fun ζ => (sound ρ enc ss' h₁ hH₁ hr₁ ζ).symm

/-- **An equivalence query along two game sequences, the other direction**: the right game
realizes the left one at the same sum of bounds. -/
theorem queryEquiv_symm (ss ss' : List (Step S I)) {G₀ G₁ H : Game S I} (h₀ : G₀.WF)
    (h₁ : G₁.WF) (hH₀ : Hyp ρ enc ss G₀) (hH₁ : Hyp ρ enc ss' G₁) (hr₀ : run ss G₀ = some H)
    (hr₁ : run ss' G₁ = some H) :
    Realizes (G₁.game ρ enc).sys (G₀.game ρ enc).sys fun ζ Z =>
      bound ρ enc ss G₀ ζ Z + bound ρ enc ss' G₁ ζ Z := fun ζ =>
  (queryEquiv ρ enc ss ss' h₀ h₁ hH₀ hH₁ hr₀ hr₁ ζ).symm

end Seq

end CatCrypt.GameLang
