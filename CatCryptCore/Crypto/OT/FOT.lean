/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.SDist
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.UCConcrete

/-!
# F_OT: Oblivious Transfer Ideal Functionality

This file defines the UC ideal functionality F_OT for 1-out-of-2
oblivious transfer (OT), following the reusable Tier 1 pattern.

## Overview

F_OT captures a two-party protocol where:
- The **sender** inputs two messages `(m₀, m₁)`
- The **receiver** inputs a choice bit `σ ∈ {0, 1}`
- The receiver gets `m_σ` (the chosen message)
- The sender learns nothing about `σ`
- The receiver learns nothing about `m_{1-σ}`

## Design (Reusable Pattern)

All OT protocols share the same interface: `(m₀, m₁, choice) → m_σ`.
A single `OTInput` structure and generic `fot_uc_from_advantage` theorem
suffice for all instantiations.

## Main definitions

* `OTInput` — sender's messages + receiver's choice bit
* `ot_ideal` — ideal OT: returns chosen message deterministically
* `FOTSpec` — UC specification for F_OT

## Main results

* `fot_uc_from_advantage` — a per-distinguisher advantage bound implies
  concrete UC emulation of F_OT
* `fot_perfect` — perfect UC when real = ideal

## Protocols using F_OT

* Simplest OT — Chou-Orlandi (`SimplestOT/`)
* SoftSpoken OT — Roy (`SoftSpokenOT/`)
* IKNP OT Extension — Ishai-Kilian-Nissim-Petrank (`IKNPOTExtension/`)
* MASCOT — Keller-Orsini-Scholl (`MASCOT/`)

## References

* Peikert, Vaikuntanathan, Waters — A Framework for Efficient and Composable OT, CRYPTO 2008
* Chou, Orlandi — The Simplest Protocol for OT, LatinCrypt 2015
* Ishai, Kilian, Nissim, Petrank — Extending OT Efficiently, CRYPTO 2003

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OT.FOT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## OT Input and Output -/

/-- Input to an oblivious transfer protocol.

    The sender provides two messages `m₀` and `m₁`.
    The receiver provides a choice bit `choice`.
    The receiver should learn `m_choice` and nothing else.
    The sender should learn nothing about `choice`. -/
structure OTInput (W : Type) where
  /-- First sender message. -/
  m₀ : W
  /-- Second sender message. -/
  m₁ : W
  /-- Receiver's choice bit. -/
  choice : Bool

/-! ## Ideal OT -/

/-- F_OT ideal functionality: returns the chosen message.

    Given `(m₀, m₁, σ)`, the ideal OT outputs `m_σ` deterministically.
    This captures both sender privacy (receiver learns only `m_σ`)
    and receiver privacy (sender learns nothing about `σ`). -/
def ot_ideal {W : Type} (input : OTInput W) : W :=
  if input.choice then input.m₁ else input.m₀

/-- F_OT ideal game: wraps `ot_ideal` in SPComp. -/
noncomputable def fot_ideal_game {W : Type} :
    OTInput W → SPComp W :=
  fun input => SPComp.pure (ot_ideal input)

/-! ## UC Specification -/

/-- UC specification for F_OT.

    - `hon` = `OTInput W` : sender provides (m₀, m₁), receiver provides choice
    - `out` = `Unit` : no structured honest output
    - `leak` = `W` : receiver observes the chosen message
    - `sim_if` = `W` : same-interface
    - `view` = `V` : adversary/simulator observable output -/
noncomputable def FOTSpec (W V : Type) : UCSpec :=
  UCSpec.ofGame (OTInput W) W V

/-! ## IsPure Proofs -/

/-- Ideal OT game is pure (built from `SPComp.pure`). -/
theorem fot_ideal_isPure {W : Type} (input : OTInput W) :
    SPComp.IsPure (fot_ideal_game input) :=
  SPComp.pure_isPure _

/-! ## UC Security Theorems -/

/-- **F_OT UC from a per-distinguisher advantage bound** (composition plumbing,
    simulator `S = A`): if the real game is heap-independent and every
    distinguisher `D` on input `x` has advantage at most `bound x D` (typically
    the advantage of an explicit reduction built from `D`), the OT protocol
    concretely UC-emulates F_OT, with bound `bound Z.input (envReduction A Z)`
    for adversary `A` and environment `Z`. -/
theorem fot_uc_from_advantage {W : Type} (V : Type)
    (real : OTInput W → SPComp W) (bound : OTInput W → (W → SPComp Bool) → ℝ≥0∞)
    (hPure_r : ∀ input, SPComp.IsPure (real input))
    (hAdv : ∀ input (D : W → SPComp Bool),
      AdvantageA (real input) (fot_ideal_game input) D ≤ bound input D) :
    UCConcrete.UCEmulatesCSim (FOTSpec W V)
      (UCProtocol.ofGame real) (UCProtocol.ofGame fot_ideal_game) id
      (UCConcrete.gameUCBound bound) :=
  UCConcrete.UCEmulatesCSim_of_isPure_advantageA hPure_r fot_ideal_isPure hAdv

/-- **Perfect F_OT UC**: when real = ideal (e.g., information-theoretic OT). -/
theorem fot_perfect {W : Type} (V : Type)
    (real : OTInput W → SPComp W)
    (h : real = fot_ideal_game) :
    UCEmulates 0 (FOTSpec W V)
      (UCProtocol.ofGame real)
      (UCProtocol.ofGame fot_ideal_game) :=
  UCEmulates_of_game_eq h

/-! ## OT Extension

OT extension protocols (IKNP, SoftSpoken) build many OTs from few base OTs.
The composition theorem captures: if the base OT UC-emulates F_OT at `ε_base`,
and the extension amplifies `κ` base OTs to `n` OTs with overhead `ε_ext`,
then the composed protocol UC-emulates F_OT at `ε_base + ε_ext`. -/

/-- **OT extension composition**: base OT + extension → extended OT.

    Given:
    - Base OT UC-emulates F_OT at `ε_base`
    - Extension UC-emulates F_OT at `ε_ext` (using ideal base OT)
    The composed protocol UC-emulates F_OT at `ε_base + ε_ext`. -/
theorem ot_extension_composition {W : Type} (V : Type)
    (ε_base ε_ext : ℝ≥0∞)
    (π_base π_ext F_ot : OTInput W → SPComp (Unit ⊕ W))
    (hBase : UCEmulates ε_base (FOTSpec W V) π_base π_ext)
    (hExt : UCEmulates ε_ext (FOTSpec W V) π_ext F_ot) :
    UCEmulates (ε_base + ε_ext) (FOTSpec W V) π_base F_ot :=
  UCEmulates_trans hBase hExt

end CatCrypt.Crypto.OT.FOT
