/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SPCompPMF
public import CatCryptCore.NonUniform.Sample

/-!
# Sampling from a total distribution is its lift

`sampleFrom (ofPMF p)` is the computation `liftPMF p`, and a lifted image followed by a
continuation is the lift followed by the composite continuation.

## Main results

* `sampleFrom_ofPMF_eq_liftPMF` — `sampleFrom (ofPMF p) = liftPMF p`
* `liftPMF_map_bind` — `bind (liftPMF (p.map g)) f = bind (liftPMF p) (f ∘ g)`
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform

namespace CatCrypt.Crypto

/-- Sampling from a total distribution is its lift. -/
theorem sampleFrom_ofPMF_eq_liftPMF {α : Type} (p : PMF α) :
    sampleFrom (ofPMF p) = liftPMF p := by
  funext h
  simpa [sampleFrom_apply, ofPMF, liftPMF, Function.comp_def, SDistr.pure] using
    (sdistr_bind_map_some p id fun a => SDistr.pure (a, h)).trans (PMF.bind_pure_comp _ _)

/-- A lifted image followed by a continuation is the lift followed by the composite. -/
theorem liftPMF_map_bind {α β γ : Type} (p : PMF α) (g : α → β) (f : β → SPComp γ) :
    SPComp.bind (liftPMF (p.map g)) f = SPComp.bind (liftPMF p) (fun a => f (g a)) := by
  funext h
  rw [liftPMF_bind_apply, liftPMF_bind_apply, PMF.bind_map]
  rfl

end CatCrypt.Crypto
