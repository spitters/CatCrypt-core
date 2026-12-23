/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostCoreD
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The sized time class of D as a cost grading

The sized time admissibility `SizedTimeAdm O n s` of the deep language D, a realizer at time
`n` by a closed term of size at most `s`, grades the arrows of `DKleisli` by the monoid
`ℕ × ℕ` of pairs (time, size) with the product order: identities at `(1, 2)`
(`sizedTimeAdm_pure`), composites at the sum of the grades plus `(3, 10)`
(`sizedTimeAdm_bind`), coproducts at `(max n m + 2, s + s' + 9)` (`sizedTimeAdm_mapSum`).
The coproduct grade adds the sizes, so it is not the join of the product order, and it is stated
as a lemma rather than as a `MonoidalCostGrading`.

## Main definitions

* `CatCrypt.Crypto.sizedTimeAdmGrading`: the grading of `DKleisli` by `SizedTimeAdm`, unit
  `(1, 2)`, overhead `(3, 10)`.

## Main results

* `CatCrypt.Crypto.sizedTimeAdmGrading_costed_iff`: the costed arrows at `(n, s)` are the
  arrows with `SizedTimeAdm O n s`.
* `CatCrypt.Crypto.sizedTimeAdmGrading_mapSum`: the coproduct of costed arrows is costed at
  `(max n m + 2, s + s' + 9)`.
* `CatCrypt.Crypto.sizedTimeAdmGrading_precomp`: precomposition with a pure arrow.
* `CatCrypt.Crypto.sizedTimeAdmGrading_costed_timeAdm`: forgetting the size gives the grading
  `timeAdmGrading`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CategoryTheory CatCrypt.Core CatCrypt.Complexity.D UCMonad

/-- The grading of `DKleisli` by the sized time admissibility at the oracle `O`: an arrow has
grade `(n, s)` when a closed term of size at most `s` realizes it at time `n`; identities at
`(1, 2)`, composites at the sum of the grades plus `(3, 10)`. -/
def sizedTimeAdmGrading (O : CTree.Oracle) : CostGrading DKleisli (ℕ × ℕ) where
  Costed f g := SizedTimeAdm O g.1 g.2 f.hom
  unit := (1, 2)
  overhead := (3, 10)
  mono h hle := h.mono hle.1 hle.2
  id_mem X := sizedTimeAdm_pure O X.2
  comp_mem hf hg := sizedTimeAdm_bind hf hg

/-- The arrows costed at `(n, s)` by `sizedTimeAdmGrading` are those realized at time `n` by
a term of size at most `s`; the unfolding lemma of `sizedTimeAdmGrading`. -/
theorem sizedTimeAdmGrading_costed_iff (O : CTree.Oracle) {X Y : DKleisli} (f : X ⟶ Y)
    (n s : ℕ) : (sizedTimeAdmGrading O).Costed f (n, s) ↔ SizedTimeAdm O n s f.hom :=
  Iff.rfl

/-- Forgetting the size: an arrow costed at `(n, s)` by `sizedTimeAdmGrading` is costed at
`n` by `timeAdmGrading`. -/
theorem sizedTimeAdmGrading_costed_timeAdm (O : CTree.Oracle) {X Y : DKleisli} {f : X ⟶ Y}
    {g : ℕ × ℕ} (h : (sizedTimeAdmGrading O).Costed f g) :
    (timeAdmGrading O).Costed f g.1 :=
  SizedTimeAdm.timeAdm h

/-- The costed arrows of `sizedTimeAdmGrading` are costed arrows of `timeAdmGrading`. -/
theorem sizedTimeAdmGrading_wide_le (O : CTree.Oracle) :
    (sizedTimeAdmGrading O).wide ≤ (timeAdmGrading O).wide :=
  fun _ _ _ ⟨g, h⟩ => ⟨g.1, sizedTimeAdmGrading_costed_timeAdm O h⟩

/-- Precomposition with a pure arrow: the grades add, plus `(3, 10)`. -/
theorem sizedTimeAdmGrading_precomp (O : CTree.Oracle) {X Y Z : DKleisli}
    {φ : Val X.1 → Val Y.1} {g : Y ⟶ Z} {p n s s' : ℕ}
    (hφ : SizedTimeAdm O p s (fun x => SPComp.pure (φ x)))
    (hg : (sizedTimeAdmGrading O).Costed g (n, s')) :
    (sizedTimeAdmGrading O).Costed (X := X) (Y := Z) (InducedCategory.homMk (g.hom ∘ φ))
      (p + n + 3, s + s' + 10) :=
  sizedTimeAdm_precomp (φ := φ) hφ hg

/-- The coproduct of costed arrows is costed at the maximum of the times plus `2` and the sum of
the sizes plus `9`. -/
theorem sizedTimeAdmGrading_mapSum (O : CTree.Oracle) {X Y Z W : DKleisli} {f : X ⟶ Y}
    {g : Z ⟶ W} {n m s s' : ℕ} (hf : (sizedTimeAdmGrading O).Costed f (n, s))
    (hg : (sizedTimeAdmGrading O).Costed g (m, s')) :
    (sizedTimeAdmGrading O).Costed
      (X := (⟨.sum X.1 Z.1, X.2, Z.2⟩ : FOTy)) (Y := (⟨.sum Y.1 W.1, Y.2, W.2⟩ : FOTy))
      (InducedCategory.homMk (mapSum f.hom g.hom)) (max n m + 2, s + s' + 9) :=
  sizedTimeAdm_mapSum hf hg

end CatCrypt.Crypto
