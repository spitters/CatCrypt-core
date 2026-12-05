/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.PMFUniform

/-!
# A uniform function on `Fin (m + 1)` as a uniform function on `Fin m` and a last value

## Main results

* `PMF.uniform_snoc` — a bind over a uniform function on `Fin (m + 1)` is a bind over a uniform
  function on `Fin m` and a uniform last value.
-/

@[expose] public section

set_option autoImplicit false

namespace PMF

/-- A uniform function on `Fin (m + 1)` is a uniform function on `Fin m` and a uniform last
value. -/
theorem uniform_snoc {α γ : Type} [Fintype α] [Nonempty α] (m : ℕ)
    (F : (Fin (m + 1) → α) → PMF γ) :
    (PMF.uniformFintype (Fin (m + 1) → α)).bind F =
      (PMF.uniformFintype (Fin m → α)).bind fun f =>
        (PMF.uniformFintype α).bind fun a => F (Fin.snoc f a) := by
  set e := Fin.snocEquiv (fun _ : Fin (m + 1) => α)
  have hU : PMF.uniformFintype (Fin (m + 1) → α) =
      (PMF.uniformFintype (α × (Fin m → α))).map e :=
    (PMF.uniformFintype_map_equiv e).symm
  have hP : ∀ G : α × (Fin m → α) → PMF γ, (PMF.uniformFintype (α × (Fin m → α))).bind G =
      (PMF.uniformFintype α).bind fun a => (PMF.uniformFintype (Fin m → α)).bind fun b =>
        G (a, b) := by
    intro G
    rw [PMF.uniform_prod_eq_bind, PMF.bind_bind]
    simp only [PMF.bind_map]
    rfl
  rw [hU, PMF.bind_map, hP, PMF.bind_comm]
  rfl

end PMF
