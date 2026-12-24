/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.QOTPChoreo
public import CatCryptCore.Quantum.QOTPInsecure

/-!
# Quantum UC security of the projected quantum one-time pad choreography

The quantum one-time pad over an insecure channel, written as quantum choreographies of the
honest parties Alice and Bob and executed by the networks of their projections, realizes the
confidential quantum channel with Pauli tampering behind the EPR simulator at distance `0`
(quantum UC, statistical security, no computational hypothesis).

* Ideal functionality: `QOTPInsecure.confIdeal 1`, the confidential quantum channel with Pauli
  tampering: on `send` it moves the message qubit into its buffer and leaks the length to the
  adversary; on `deliver j` it applies the Pauli error `P_j` and hands the qubit to the
  receiver.
* Real protocol: `QOTP.qotpNet σs₀`, a quantum reactive system with two activations. The
  qubit message from Alice to the insecure channel is the external port: the `send` activation
  runs the projected network of the sending choreography `QOTP.sendC` (Alice draws the key on
  her buffer and encrypts the message qubit with `P_k`), after which the ciphertext is in the
  interface register, held by the environment acting as Eve; the `deliver` activation runs the
  projected network of the delivering choreography `QOTP.deliverC` (Alice sends the key to Bob
  over a private classical channel, Bob decrypts with `P_kᴴ`). The classical state between the
  activations is Alice's key.
* Simulator: `QOTPInsecure.eprSim 1`, which answers the leak with half of an EPR pair and the
  delivery with a Bell measurement whose outcome is the Pauli error.

The system `qotpNet σs₀` is the hand-written real world `QOTPInsecure.insReal 1` (`qotpNet_eq`),
so the security theorem `QOTPInsecure.qotpInsecure_realizesSimQ` transports along the equality.
The single-activation choreography `QOTP.qotp W`, with the adversary operation `W` inside, is
the composite of the two activations around `W` (`qotp_run_eq_net`).

Search words: quantum one-time pad, quantum UC, choreography, endpoint projection, transport.

## Main definitions

* `QOTP.sendC`, `QOTP.deliverC`: the choreographies of the two activations.
* `QOTP.qotpNet`: the two-activation system of the projected networks.

## Main results

* `QOTP.sendC_wellOwned`, `QOTP.deliverC_wellOwned`: linear ownership.
* `QOTP.qotpNet_eq`: the system of the projected networks is `insReal 1`.
* `QOTP.qotp_run_eq_net`: the run of `qotp W` is the `send` activation, `W`, and the `deliver`
  activation.
* `QOTP.qotpNet_realizesSimQ`: quantum UC security of the projected networks.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC Matrix

namespace QOTP

open CatCrypt.Quantum.QOTPReactive (Reg Key keyH keyOp)
open CatCrypt.Quantum.QOTPInsecure CatCrypt.Quantum.PauliTwirl
open Teleport (code decode decode_code)

/-- The choreography of the `send` activation: Alice draws the key on her buffer and encrypts
the message qubit; the ciphertext then leaves through the external port. -/
noncomputable def sendC : QChoreo Party Qubit Var :=
  [.op .alice {.buf} (fun _ => keyGen) .key,
   .op .alice {.msg} (fun σ => enc (σ .key)) .aux]

/-- The choreography of the `deliver` activation: Alice sends the key to Bob over a private
classical channel and Bob decrypts the qubit delivered through the external port. -/
noncomputable def deliverC : QChoreo Party Qubit Var :=
  [.comm .alice .bob .key .key,
   .op .bob {.msg} (fun σ => dec (σ .key)) .aux]

/-- The sending choreography is well owned when Alice owns both qubits. -/
theorem sendC_wellOwned : WellOwned (fun _ => Party.alice) sendC :=
  checkOwn_sound rfl

/-- The ownership after the external port: Bob owns the delivered message qubit and Alice her
buffer. -/
def ownDeliver : Qubit → Party
  | .msg => .bob
  | .buf => .alice

/-- The delivering choreography is well owned. -/
theorem deliverC_wellOwned : WellOwned ownDeliver deliverC :=
  checkOwn_sound rfl

/-- The stores at the start of the `deliver` activation: Alice's key variable holds the code of
the key `k`. -/
def keyStores (σs₀ : Party → Var → ℕ) (k : Key 1) : Party → Var → ℕ :=
  Function.update σs₀ .alice (Function.update (σs₀ .alice) .key (code k))

/-- One activation of the projected networks on the register of `insReal 1`: `send` runs the
projected network of `sendC` and keeps the key, `deliver` runs the projected network of
`deliverC` from the kept key. -/
noncomputable def netStep (σs₀ : Party → Var → ℕ) :
    Phase 1 → Event → SubInstrument (Reg 1 × Reg 1) (Reg 1 × Reg 1)
      (Phase 1 × _root_.CatCrypt.Quantum.QOTPInsecure.Out)
  | .idle, .send =>
      (relabel regEquiv ((projNet sendC σs₀ .alice).step (initProg sendC σs₀ .alice) ())).bind
        fun r => SubInstrument.pure (.sent (decode (r.2 .key)), .sent)
  | .idle, .deliver => SubInstrument.pure (.idle, .ignored)
  | .sent k, .send => SubInstrument.pure (.sent k, .ignored)
  | .sent k, .deliver =>
      (relabel regEquiv ((projNet deliverC (keyStores σs₀ k) .alice).step
          (initProg deliverC (keyStores σs₀ k) .alice) ())).bind
        fun _ => SubInstrument.pure (.done, .received)
  | .done, _ => SubInstrument.pure (.done, .ignored)

/-- **The projected quantum one-time pad.** The quantum reactive system whose activations are
the projected networks of `sendC` and `deliverC`, with the message qubit as interface register
and the buffer as private register. -/
noncomputable def qotpNet (σs₀ : Party → Var → ℕ) :
    QSys (Reg 1) (Phase 1) Event _root_.CatCrypt.Quantum.QOTPInsecure.Out (2 ^ 1) where
  init := .idle
  initReg := ⟨0, Nat.two_pow_pos 1⟩
  step := netStep σs₀

/-- The `send` activation of the projected network is the real world's `send` step. -/
theorem netStep_idle_send (σs₀ : Party → Var → ℕ) :
    netStep σs₀ .idle .send = realStep 1 .idle .send := by
  simp only [netStep, projNet_step_init, sendC, run, relabel_bind, relabel_pure,
    SubInstrument.bind_assoc, SubInstrument.pure_bind, Function.update_self, keyGen, enc,
    relabel_placeOn_buf, relabel_placeOn_msg, realStep]
  simp only [SubInstrument.bind_assoc, SubInstrument.map_eq_bind_pure, SubInstrument.pure_bind,
    CatCrypt.Quantum.OpenSystem.frameLeft_bind, CatCrypt.Quantum.OpenSystem.frameLeft_pure,
    SubInstrument.frame_bind, SubInstrument.frame_pure, decode_code, Function.update_apply,
    reduceCtorEq, ↓reduceIte]

/-- The `deliver` activation of the projected network is the real world's `deliver` step. -/
theorem netStep_sent_deliver (σs₀ : Party → Var → ℕ) (k : Key 1) :
    netStep σs₀ (.sent k) .deliver = realStep 1 (.sent k) .deliver := by
  simp only [netStep, projNet_step_init, deliverC, run, relabel_bind, relabel_pure,
    SubInstrument.bind_assoc, SubInstrument.pure_bind, Function.update_self, keyStores, dec,
    relabel_placeOn_msg, realStep]
  simp only [SubInstrument.bind_assoc, SubInstrument.map_eq_bind_pure, SubInstrument.pure_bind,
    SubInstrument.frame_bind, SubInstrument.frame_pure, decode_code]

/-- The activations of the projected network are the steps of the real world. -/
theorem netStep_eq (σs₀ : Party → Var → ℕ) : netStep σs₀ = realStep 1 := by
  funext ph e
  cases ph <;> cases e
  · exact netStep_idle_send σs₀
  · rfl
  · rfl
  · exact netStep_sent_deliver σs₀ _
  · rfl
  · rfl

/-- **The system of the projected networks is the hand-written real world.** -/
theorem qotpNet_eq (σs₀ : Party → Var → ℕ) : qotpNet σs₀ = insReal 1 := by
  simp only [qotpNet, insReal, netStep_eq]

/-- **The choreography with the adversary inside is the composite of the two activations.** On
the register of `insReal 1`, the run of `qotp W` with Eve's recorded outcome as outcome is the
`send` activation of the projected network, then `W` on the interface register, then the
`deliver` activation. -/
theorem qotp_run_eq_net (W : SubInstrument (Reg 1) (Reg 1) ℕ) (σs σs₀ : Party → Var → ℕ)
    (ctl : Party) :
    relabel regEquiv ((run (qotp W) σs ctl).map fun r => r.1 .eve .obs) =
      (netStep σs₀ .idle .send).bind fun p =>
        (W.frame (Reg 1)).bind fun o =>
          (netStep σs₀ p.1 .deliver).bind fun _ => SubInstrument.pure o := by
  rw [netStep_eq]
  exact qotp_run_eq W σs ctl

/-- **Quantum UC security of the projected quantum one-time pad.** The system of the projected
networks of `sendC` and `deliverC` realizes the confidential quantum channel with Pauli
tampering `confIdeal 1` behind the EPR simulator `eprSim 1` at distance `0`, against every
environment with every memory register. -/
theorem qotpNet_realizesSimQ (σs₀ : Party → Var → ℕ) :
    QRealizesSimQ (qotpNet σs₀) (confIdeal 1) (eprSim 1) 0 := by
  rw [qotpNet_eq]
  exact qotpInsecure_realizesSimQ

end QOTP

end CatCrypt.Crypto.Choreography.Quantum
