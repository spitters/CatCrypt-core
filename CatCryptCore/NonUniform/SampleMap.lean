/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.NonUniform.Sample

/-!
# Images of a total distribution as binds

The total distribution `ofPMF` of an image of a mass function is the draw followed by the point
mass of the image (`ofPMF_map_eq_bind_pure`).
-/

@[expose] public section

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Unary CatCrypt.NonUniform
open scoped ENNReal

/-- The total distribution of an image is the draw followed by the point mass of the image. -/
theorem ofPMF_map_eq_bind_pure {α β : Type} (p : PMF α) (f : α → β) :
    ofPMF (p.map f) = (ofPMF p).bind fun a => SDistr.pure (f a) := by
  unfold ofPMF SDistr.bind
  rw [PMF.map_comp, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  rfl

end CatCrypt.GameLang
