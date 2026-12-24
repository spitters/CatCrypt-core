/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Crypto.CryptoWord
public import CatCryptCore.Crypto.UCConcrete

/-!
# F_KE: Ideal Functionality for Key Exchange

The Canetti-style ideal functionality for authenticated key exchange (AKE),
following Canetti and Krawczyk (Eurocrypt 2002).

## Overview

F_KE is a trusted third party that captures the ideal key exchange guarantee:
the established session key is **uniformly random** and **independent** of
the adversary's view. Concretely:

1. Two parties initiate a session
2. F_KE samples a uniformly random key and delivers it to both parties
3. The adversary sees only a **transcript** (public protocol messages)
4. The key is information-theoretically independent of the transcript

This is the standard AKE ideal functionality used as a building block in:
- TLS 1.3 (key schedule → record layer composition)
- SSH (Diffie-Hellman key exchange → transport)
- EDHOC (ECDH + signatures → OSCORE channel)
- WireGuard (Noise IK → tunnel)
- OEKE (encrypted key exchange via ideal cipher + DDH)

## Encoding

F_KE is parameterized by `KEParams` (key type, transcript type) and
encoded at two levels:

- **L1 (SPComp)**: `ke_ideal` samples a uniform random key — the core ideal
  computation capturing that the key is independent of everything.
- **L2 (Game-based UC)**: `keSpec` / `ke_ideal_game` wrap the SPComp core
  into the `UCSpec.ofGame` / `UCProtocol.ofGame` framework.

## Relationship to Other Functionalities

- **F_SC** (Secure Channel): F_KE + F_AEAD → F_SC via composition
  (Canetti-Krawczyk 2002). See `KEtoSC.lean`.
- **F_PAKE** (Password-Authenticated KE): F_PAKE additionally models
  dictionary attacks. F_KE ≤ F_PAKE in the sense that F_PAKE subsumes
  the key exchange guarantee.
- **F_AUTH** (Authenticated Channel): F_KE provides key agreement;
  F_AUTH provides message integrity. F_KE + F_AUTH → F_SC.

## References

- Canetti, Krawczyk — *Universally Composable Notions of Key Exchange and
  Secure Channels*. Eurocrypt 2002.
- Canetti — *Universally Composable Security*. FOCS 2001.
- Dowling, Fischlin, Günther, Stebila — *A Cryptographic Analysis of the
  TLS 1.3 Handshake Protocol*. JCryptol 2021.

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeyExchange.FKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## Section 1: Parameters and Types -/

/-- Parameters for the key exchange ideal functionality.

    - `KeyType`: the type of session keys (uniformly sampled in the ideal world)
    - `TranscriptType`: the type of public protocol messages visible to the
      adversary (e.g., DH shares, nonces, certificates) -/
structure KEParams where
  /-- Session key type -/
  KeyType : Type
  /-- Transcript type (adversary-visible protocol messages) -/
  TranscriptType : Type
  /-- Keys must be sampleable (for uniform ideal key generation). -/
  [inst_key : SampleableType KeyType]

attribute [instance] KEParams.inst_key

/-! ## Section 2: Leak Type -/

/-- Leak record for F_KE: what the adversary/simulator can observe.

    The adversary sees the transcript (public protocol messages such as
    DH shares, nonces, and certificates) and session metadata, but
    **not** the session key itself. -/
structure KE_Leak (p : KEParams) where
  /-- Session identifier -/
  sid : Nat
  /-- The public transcript of the key exchange -/
  transcript : p.TranscriptType

/-! ## Section 3: F_KE Core (SPComp Level) -/

/-- F_KE ideal: sample a uniformly random session key.

    This is the core ideal computation. In the ideal world, the session
    key is a fresh uniform sample, independent of the adversary's view.
    Any real protocol that UC-emulates F_KE has the property that its
    session keys are computationally indistinguishable from uniform. -/
noncomputable def ke_ideal (p : KEParams) : SPComp p.KeyType :=
  SPComp.sample p.KeyType

/-! ## Section 4: IsPure Proof -/

/-- `ke_ideal` is pure: it uses only `SPComp.sample`, no heap operations. -/
theorem ke_ideal_isPure (p : KEParams) :
    SPComp.IsPure (ke_ideal p) :=
  SPComp.sample_isPure _

/-! ## Section 5: UC Security Specification -/

/-- UC specification for key exchange (game-based).

    - `hon` = `Unit` : session initiation (no structured honest input)
    - `leak` = `KeyType` : the ideal key output (for sdist comparison)
    - `V` : adversary/simulator observable output type -/
noncomputable def keSpec (p : KEParams) (V : Type) : UCSpec :=
  UCSpec.ofGame Unit p.KeyType V

/-- F_KE ideal wrapped for the UC game framework.

    Lifts `ke_ideal` through `UCProtocol.ofGame`. The honest input
    is `Unit` (session initiation), and the game output is the
    sampled key. -/
noncomputable def ke_ideal_game (p : KEParams) :
    Unit → SPComp (Unit ⊕ p.KeyType) :=
  UCProtocol.ofGame (fun () => ke_ideal p)

/-! ## Section 6: UC Security from Advantage Bound -/

/-- **F_KE UC security from a per-distinguisher bound** (composition plumbing,
    simulator `S = A`).

    If every distinguisher `D` has advantage at most `bound u D` between the
    heap-independent real key exchange game and the ideal (uniform key)
    functionality, then the real protocol concretely UC-emulates F_KE, with
    adversary `A` and environment `Z` charged `bound Z.input (envReduction A Z)`.
    In an instantiation `bound u D` is the advantage of explicit reductions
    built from `D` (TLS 1.3: DDH and PRF reductions; WireGuard: a DDH
    reduction). -/
theorem ke_uc_from_advantage (p : KEParams) (V : Type)
    (real : Unit → SPComp p.KeyType)
    (bound : Unit → (p.KeyType → SPComp Bool) → ℝ≥0∞)
    (hPure_r : ∀ u, SPComp.IsPure (real u))
    (hAdv : ∀ u (D : p.KeyType → SPComp Bool),
      AdvantageA (real u) (ke_ideal p) D ≤ bound u D) :
    UCConcrete.UCEmulatesCSim (keSpec p V)
      (UCProtocol.ofGame real)
      (ke_ideal_game p) id (UCConcrete.gameUCBound bound) :=
  UCConcrete.UCEmulatesCSim_of_isPure_advantageA (G_ideal := fun _ => ke_ideal p)
    hPure_r (fun _ => ke_ideal_isPure p) hAdv

/-- **F_KE UC security from a per-environment distance** (composition
    plumbing, simulator `S = A`).

    If every environment `Z` distinguishes the real key distribution from the
    ideal (uniform key) one with gap at most `b Z`, then the real protocol
    concretely UC-emulates F_KE: adversary `A` and environment `Z` are charged
    `b` at the environment that runs `A` on the key and passes its view to
    `Z.dist` on the adversary channel. -/
theorem ke_uc_from_distC (p : KEParams) (V : Type)
    (real : Unit → SPComp p.KeyType)
    (b : UCConcrete.Env Unit p.KeyType → ℝ≥0∞)
    (h : UCConcrete.DistC real (fun () => ke_ideal p) b) :
    UCConcrete.UCEmulatesCSim (keSpec p V)
      (UCProtocol.ofGame real)
      (ke_ideal_game p) id
      (fun A Z => b ⟨Z.input, Z.heap, fun k => SPComp.bind (A k) (fun v => Z.dist (.inr v))⟩) := by
  intro A Z
  show absDiff
      (prTrue (SPComp.bind (SPComp.bind (UCProtocol.ofGame real Z.input)
        (mapSum SPComp.pure A)) Z.dist) Z.heap)
      (prTrue (SPComp.bind (SPComp.bind (UCProtocol.ofGame (fun () => ke_ideal p) Z.input)
        (mapSum SPComp.pure A)) Z.dist) Z.heap) ≤ _
  erw [UCConcrete.ofGame_run_eq, UCConcrete.ofGame_run_eq]
  exact h ⟨Z.input, Z.heap, fun k => SPComp.bind (A k) (fun v => Z.dist (.inr v))⟩

/-- **Perfect F_KE UC**: when the real protocol samples a uniform key
    (i.e., real = ideal), UC emulation holds at ε = 0. -/
theorem ke_perfect (p : KEParams) (V : Type)
    (real : Unit → SPComp p.KeyType)
    (h : real = fun () => ke_ideal p) :
    UCEmulates 0 (keSpec p V)
      (UCProtocol.ofGame real)
      (ke_ideal_game p) :=
  UCEmulates_of_game_eq h

/-! ## Section 7: Connections to Concrete Protocols

TLS 1.3 (RFC 8446) establishes a shared key by an ECDHE exchange authenticated by signatures or a
PSK, with session keys derived by HKDF; its realization of `F_KE` is
`CatCrypt.Crypto.KeyExchange.TLSBridge.tls_realizes_fke`. -/

/-! ## Section 8: Composition with AEAD -/

/-- **F_KE + F_AEAD → F_SC composition**.

    The canonical Canetti-Krawczyk (2002) result: a key exchange protocol
    composed with AEAD yields a secure channel. The bound is additive:
    the KE bound of each adversary and environment plus the AEAD bound at the
    simulator produced by the KE step.

    This follows from concrete UC transitivity (`UCEmulatesCSim.trans`):
    1. Real KE + Real AEAD → Ideal KE + Real AEAD  (cost: `b_ke A Z`)
    2. Ideal KE + Real AEAD → Ideal KE + Ideal AEAD (cost: `b_aead (sim_ke A) Z`)
    3. Ideal KE + Ideal AEAD = F_SC (by definition)

    The detailed proof is in the key-exchange-to-secure-channel module.
    This theorem provides the generic statement from the F_KE perspective. -/
theorem ke_then_aead {hon leak : Type} (V : Type)
    (π_composed π_hybrid F_sc : hon → SPComp (Unit ⊕ leak))
    {sim_ke sim_aead : (leak → SPComp V) → (leak → SPComp V)}
    {b_ke b_aead : (leak → SPComp V) → UCConcrete.Env hon (Unit ⊕ V) → ℝ≥0∞}
    (hKE : UCConcrete.UCEmulatesCSim ⟨hon, Unit, leak, leak, V⟩ π_composed π_hybrid
      sim_ke b_ke)
    (hAEAD : UCConcrete.UCEmulatesCSim ⟨hon, Unit, leak, leak, V⟩ π_hybrid F_sc
      sim_aead b_aead) :
    UCConcrete.UCEmulatesCSim ⟨hon, Unit, leak, leak, V⟩ π_composed F_sc
      (sim_aead ∘ sim_ke) (fun A Z => b_ke A Z + b_aead (sim_ke A) Z) :=
  UCConcrete.UCEmulatesCSim.trans hKE hAEAD

end CatCrypt.Crypto.KeyExchange.FKE
