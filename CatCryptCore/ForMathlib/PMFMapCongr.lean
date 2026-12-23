/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.PMFSupport

/-!
# `PMF.map` depends only on the function on the support

Mathlib candidate about `PMF.map` and `PMF.support`.

## Main results

* `PMF.map_congr_support` — two functions that agree on the support of `p` give the same image
  distribution; it belongs in `Mathlib/Probability/ProbabilityMassFunction/Monad.lean`, beside
  `PMF.bind_congr_support` of `CatCryptCore.ForMathlib.PMFSupport`.
-/

@[expose] public section

set_option autoImplicit false

namespace PMF

/-- Two functions that agree on the support of `p` give the same image distribution. -/
theorem map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  bind_congr_support p (pure ∘ f) (pure ∘ g) fun a ha => by simp [h a ha]

end PMF

end
