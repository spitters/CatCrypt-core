/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCStandard

/-!
# Realization behind a simulator for every corruption of a class

`UCRealizesCorr 𝒞 VH ρ F S hS b` states `UCRealizes` at every corruption of the class `𝒞`, where
the ports, the systems, the simulator and the bound depend on the corruption. This is the
quantifier over corruption sets of Definition 3 of D. Unruh, *Universally Composable Quantum
Multi-Party Computation* (EUROCRYPT 2010), for static corruption. The family is arbitrary: the
definition does not say that the systems at two corruptions come from one protocol.

## Main definitions

* `UCRealizesCorr`: realization for every corruption of a class.

## Main results

* `UCRealizesCorr.mono`: realization for a class holds for every smaller class.
* `ucRealizesCorr_singleton`: at a class with one corruption the statement is `UCRealizes`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {C : Type} {σ τρ τF EH OH EA OA EA' OA' : C → Type}

/-- Realization behind a simulator on the adversary port for every corruption `c` of the class
`𝒞`: the ports, the systems, the simulator and the bound depend on the corruption. -/
def UCRealizesCorr (𝒞 : Set C) (VH : ∀ c, PubView (EH c) (OH c)) {VA : ∀ c, PubView (EA c) (OA c)}
    {WA : ∀ c, PubView (EA' c) (OA' c)}
    (ρ : ∀ c, Sys (τρ c) (EH c ⊕ EA c) (OH c ⊕ OA c))
    (F : ∀ c, Sys (τF c) (EH c ⊕ EA' c) (OH c ⊕ OA' c))
    (S : ∀ c, MultiHybrid (σ c) (EA c) (OA c) (EA' c) (OA' c))
    (hS : ∀ c, (S c).Opaque (VA c) (WA c))
    (b : ∀ c, (ζ : Type) → Env (Strat ζ (EH c ⊕ EA c) (OH c ⊕ OA c)) ζ → ℝ≥0∞) : Prop :=
  ∀ c ∈ 𝒞, UCRealizes (VH c) (ρ c) (F c) (S c) (hS c) (b c)

variable {VH : ∀ c, PubView (EH c) (OH c)} {VA : ∀ c, PubView (EA c) (OA c)}
  {WA : ∀ c, PubView (EA' c) (OA' c)} {ρ : ∀ c, Sys (τρ c) (EH c ⊕ EA c) (OH c ⊕ OA c)}
  {F : ∀ c, Sys (τF c) (EH c ⊕ EA' c) (OH c ⊕ OA' c)}
  {S : ∀ c, MultiHybrid (σ c) (EA c) (OA c) (EA' c) (OA' c)}
  {hS : ∀ c, (S c).Opaque (VA c) (WA c)}
  {b : ∀ c, (ζ : Type) → Env (Strat ζ (EH c ⊕ EA c) (OH c ⊕ OA c)) ζ → ℝ≥0∞}

/-- Realization for a class of corruptions holds for every smaller class. -/
theorem UCRealizesCorr.mono {𝒞 𝒟 : Set C} (hsub : 𝒟 ⊆ 𝒞)
    (h : UCRealizesCorr 𝒞 VH ρ F S hS b) : UCRealizesCorr 𝒟 VH ρ F S hS b :=
  fun c hc => h c (hsub hc)

/-- At a class with one corruption the statement is `UCRealizes` at that corruption. -/
theorem ucRealizesCorr_singleton (c : C) :
    UCRealizesCorr {c} VH ρ F S hS b ↔ UCRealizes (VH c) (ρ c) (F c) (S c) (hS c) (b c) := by
  simp [UCRealizesCorr]

end CatCrypt.Crypto.UCTransparent
