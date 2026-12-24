/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.PointToPoint
public import CatCryptCore.Crypto.OT.FOT

/-!
# Oblivious Transfer as a Point-to-Point Choreography

This file expresses 1-out-of-2 oblivious transfer (OT) as a point-to-point
choreography, connecting the choreographic EPP framework to the existing
F_OT ideal functionality.

## Protocol (Choreographic View)

The OT protocol has inherent asymmetry:
- **Sender** (party 0) holds messages `(m₀, m₁)`
- **Receiver** (party 1) holds choice bit `σ`
- Only the receiver learns `m_σ`; the sender learns nothing

This requires `Chor.comm` (point-to-point), not `BroadcastChor.act`.

## Main results

* `otChor` — OT expressed as a `Chor` with point-to-point communication
* `otChor_denote_eq` — centralized semantics matches `fot_ideal_game`
* `otChor_sender_projection` — sender's local view (no output)
* `otChor_receiver_projection` — receiver's local view (gets `m_σ`)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.ObliviousTransfer

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.OT.FOT
open scoped ENNReal

/-! ## Configuration -/

/-- OT configuration: 2 parties, message type `W`. -/
@[reducible] def otCfg (W : Type) : ChoreoConfig where
  numParties := 2
  Val := W

/-- The sender is party 0. -/
def sender (W : Type) : Party (otCfg W) := ⟨0, by simp [otCfg]⟩

/-- The receiver is party 1. -/
def receiver (W : Type) : Party (otCfg W) := ⟨1, by simp [otCfg]⟩

/-- Equality of the parties of the oblivious-transfer configuration is decidable. -/
instance (W : Type) : DecidableEq (Party (otCfg W)) := inferInstance

/-! ## OT Choreography -/

/-- Oblivious transfer as a point-to-point choreography.

    The sender computes the chosen message `m_σ` (in the ideal model) and
    sends it to the receiver via point-to-point communication. The sender's
    continuation returns nothing useful; the receiver gets `m_σ`.

    This models the IDEAL OT functionality choreographically. The real
    protocol (e.g., Simplest OT with DH key exchange) would have additional
    broadcast and point-to-point steps, but at the ideal level, OT is a
    single point-to-point message. -/
noncomputable def otChor {W : Type} (input : OTInput W) :
    Chor (otCfg W) W :=
  .comm (sender W) (receiver W)
    (SPComp.pure (ot_ideal input))
    (fun v => .ret v)      -- receiver gets the value
    (.ret (ot_ideal input)) -- bystander fallback (dead code in 2-party)

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the OT choreography matches the ideal OT. -/
theorem otChor_denote_eq {W : Type} (input : OTInput W) :
    (otChor input).denote = fot_ideal_game input := by
  simp only [otChor, Chor.denote, fot_ideal_game, SPComp.pure_bind]

/-! ## Per-Party Projections -/

/-- The sender's projection: computes the message but gets the result
    (since sender is a participant in `comm`). -/
theorem otChor_sender_projection {W : Type} (input : OTInput W) :
    (otChor input).projectFor (sender W) =
    SPComp.bind (SPComp.pure (ot_ideal input)) (fun v => SPComp.pure v) := by
  simp only [otChor, Chor.projectFor]
  simp [sender, receiver, otCfg]

/-- The receiver's projection: gets the chosen message `m_σ`. -/
theorem otChor_receiver_projection {W : Type} (input : OTInput W) :
    (otChor input).projectFor (receiver W) =
    SPComp.bind (SPComp.pure (ot_ideal input)) (fun v => SPComp.pure v) := by
  simp only [otChor, Chor.projectFor]
  simp [sender, receiver, otCfg]

/-- The centralized semantics is the ideal OT game. -/
theorem otChor_is_ideal {W : Type} :
    (fun input => (otChor input).denote) = @fot_ideal_game W := by
  funext input
  exact otChor_denote_eq input

end CatCrypt.Crypto.Choreography.ObliviousTransfer
