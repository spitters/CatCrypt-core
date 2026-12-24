/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.TeleportCorrect

/-!
# The quantum one-time pad over an insecure channel as a quantum choreography

The quantum one-time pad written as a quantum choreography over Alice, Eve (the insecure
channel) and Bob. Alice draws the key with the key functionality `keyH` of the hand-written
world on her buffer qubit `buf` and sends its code to Bob over a private classical channel; she
encrypts the message qubit `msg` with the Pauli operator `P_k` and sends it to Eve (qubit
communication), who applies her operation `W` to it, records the outcome, and forwards it to
Bob, who decrypts with `P_kᴴ`. The choreography is well owned, its projection at Eve is
computed, and the projection theorem and its quantum UC form are instantiated.

## Relation to the hand-written quantum one-time pad

On the register of the hand-written real world `QOTPInsecure.insReal 1` (the interface register
is `msg`, the buffer is `buf`, `regEquiv`), the centralised run of the choreography, with Eve's
outcome as outcome, is the real world's `send` step, then `W` on the interface register, then
the real world's `deliver` step (`QOTP.qotp_run_eq`). This is the run of `insReal 1` against
the environment that sends `send`, applies `W` and sends `deliver`. The security theorem
`QOTPInsecure.qotpInsecure_realizesSimQ` quantifies over all environments `QStratQ` with a
memory register, through their view `qviewQ`; the step from `qotp_run_eq` to the view
`qviewQ (insReal 1) Z_W` of that environment (preparation and discarding of the buffer, the
placement `envPlace` of `W` with a memory register) is not formalized here. The centralised
system `centralSys` of a choreography has one activation, whereas `insReal 1` has two with the
environment acting between them, so the projected parties are not step-equivalent to
`insReal 1`.

## Main definitions

* `QOTP.qotp W`: the choreography with adversary operation `W`.
* `QOTP.regEquiv`: the register of the choreography as the register of `insReal 1`.

## Main results

* `QOTP.qotp_wellOwned`: linear ownership.
* `QOTP.qotp_proj_eve`: Eve's projection.
* `QOTP.qotp_stepEq`, `QOTP.qotp_emulatesΩ`: the projection theorem and its quantum UC form.
* `QOTP.qotp_run_eq`: the centralised run is the hand-written real world's `send`, the
  adversary operation, and `deliver`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC Matrix
open scoped Kronecker

namespace QOTP

open CatCrypt.Quantum.QOTPReactive CatCrypt.Quantum.QOTPInsecure CatCrypt.Quantum.PauliTwirl
open Teleport (code decode decode_code)

/-- The parties of the quantum one-time pad over an insecure channel. -/
inductive Party where
  /-- The sender. -/
  | alice
  /-- The adversary on the insecure channel. -/
  | eve
  /-- The receiver. -/
  | bob
  deriving DecidableEq

/-- The qubits: the message, sent as the ciphertext, and Alice's buffer, on which the key is
drawn. -/
inductive Qubit where
  /-- The message qubit. -/
  | msg
  /-- The buffer. -/
  | buf
  deriving DecidableEq

/-- The two qubits form a finite type. -/
instance : Fintype Qubit :=
  ⟨{.msg, .buf}, fun x => by cases x <;> simp⟩

/-- The variables of the stores. -/
inductive Var where
  /-- The code of the key. -/
  | key
  /-- The outcome of an encryption or decryption. -/
  | aux
  /-- The adversary's observation. -/
  | obs
  deriving DecidableEq

/-- The register of the two qubits as the interface register and the buffer of the
hand-written world `insReal 1`. -/
def regEquiv : QReg Qubit ≃ Reg 1 × Reg 1 where
  toFun x := (x .msg, x .buf)
  invFun p
    | .msg => p.1
    | .buf => p.2
  left_inv x := by funext q; cases q <;> rfl
  right_inv _ := rfl

/-- The register of the message qubit as the interface register. -/
def msgEquiv : FReg ({.msg} : Finset Qubit) ≃ Reg 1 := oneEquiv Qubit.msg

/-- The register of the buffer as the buffer register. -/
def bufEquiv : FReg ({.buf} : Finset Qubit) ≃ Reg 1 := oneEquiv Qubit.buf

/-- Key generation: the key functionality `keyH` of the hand-written world on the buffer, with
the code of the key as outcome. -/
noncomputable def keyGen : SubInstrument (FReg ({.buf} : Finset Qubit))
    (FReg ({.buf} : Finset Qubit)) ℕ :=
  relabel bufEquiv.symm ((keyH (n := 1)).map code)

/-- Encryption of the message qubit under the key with code `k`: the Pauli operator `P_k`. -/
noncomputable def enc (k : ℕ) : SubInstrument (FReg ({.msg} : Finset Qubit))
    (FReg ({.msg} : Finset Qubit)) ℕ :=
  relabel msgEquiv.symm
    ((unitaryOp (pauliFin (decode k)) (conjTranspose_mul_pauliFin _)).map fun _ => 0)

/-- Decryption of the message qubit under the key with code `k`: the operator `P_kᴴ`. -/
noncomputable def dec (k : ℕ) : SubInstrument (FReg ({.msg} : Finset Qubit))
    (FReg ({.msg} : Finset Qubit)) ℕ :=
  relabel msgEquiv.symm
    ((unitaryOp (pauliFin (decode k))ᴴ (by simpa using pauliFin_mul_conjTranspose (decode k))).map
      fun _ => 0)

/-- The adversary's operation `W` on the ciphertext qubit. -/
noncomputable def adv (W : SubInstrument (Reg 1) (Reg 1) ℕ) :
    SubInstrument (FReg ({.msg} : Finset Qubit)) (FReg ({.msg} : Finset Qubit)) ℕ :=
  relabel msgEquiv.symm W

/-- **The quantum one-time pad over an insecure channel as a quantum choreography.** Alice draws
the key and sends it to Bob over a private classical channel; she encrypts the message qubit
and sends it to Eve, the insecure channel, who applies her operation `W` to it, records the
outcome, and forwards the qubit to Bob, who decrypts it. -/
noncomputable def qotp (W : SubInstrument (Reg 1) (Reg 1) ℕ) : QChoreo Party Qubit Var :=
  [.op .alice {.buf} (fun _ => keyGen) .key,
   .comm .alice .bob .key .key,
   .op .alice {.msg} (fun σ => enc (σ .key)) .aux,
   .qcomm .alice .eve {.msg},
   .op .eve {.msg} (fun _ => adv W) .obs,
   .qcomm .eve .bob {.msg},
   .op .bob {.msg} (fun σ => dec (σ .key)) .aux]

/-- The choreography is well owned when Alice owns both qubits at the start. -/
theorem qotp_wellOwned (W : SubInstrument (Reg 1) (Reg 1) ℕ) :
    WellOwned (fun _ => Party.alice) (qotp W) :=
  checkOwn_sound rfl

/-- The register of the qubits other than the message is the buffer. -/
def complMsg : ({q // q ∉ ({.msg} : Finset Qubit)} → Fin 2) ≃ Reg 1 where
  toFun g := g ⟨.buf, by decide⟩
  invFun b _ := b
  left_inv g := by
    funext ⟨q, hq⟩
    cases q
    · simp at hq
    · rfl
  right_inv _ := rfl

/-- The register of the qubits other than the buffer is the message. -/
def complBuf : ({q // q ∉ ({.buf} : Finset Qubit)} → Fin 2) ≃ Reg 1 where
  toFun g := g ⟨.msg, by decide⟩
  invFun b _ := b
  left_inv g := by
    funext ⟨q, hq⟩
    cases q
    · rfl
    · simp at hq
  right_inv _ := rfl

/-- An operation on the message qubit is the operation on the interface register, framed by
the buffer. -/
theorem relabel_placeOn_msg (q : SubInstrument (Reg 1) (Reg 1) ℕ) :
    relabel regEquiv (placeOn {.msg} (relabel msgEquiv.symm q)) =
      q.frame (Reg 1) := by
  rw [placeOn, relabel_relabel, frame_relabel, relabel_relabel,
    relabel_frame_eq q _ (Equiv.refl _) complMsg, relabel_refl]
  intro a r
  rfl

/-- An operation on the buffer is the operation on the right factor. -/
theorem relabel_placeOn_buf (q : SubInstrument (Reg 1) (Reg 1) ℕ) :
    relabel regEquiv (placeOn {.buf} (relabel bufEquiv.symm q)) =
      CatCrypt.Quantum.OpenSystem.frameLeft q (Reg 1) := by
  have hL : CatCrypt.Quantum.OpenSystem.frameLeft q (Reg 1) =
      relabel (Equiv.prodComm _ _) (q.frame (Reg 1)) :=
    DSubInstrument.ext <| funext fun _ => LinearMap.ext fun _ => rfl
  rw [hL, placeOn, relabel_relabel, frame_relabel, relabel_relabel,
    relabel_frame_eq q _ (Equiv.prodComm _ _) complBuf]
  intro a r
  rfl

/-- **The choreography is the hand-written real world under a one-shot adversary.** On the
register of `insReal 1` (interface register and buffer), the centralised run of the quantum
one-time pad choreography, with Eve's recorded outcome as outcome, is the real world's `send`
step, followed by the adversary's operation `W` on the interface register, followed by the real
world's `deliver` step. -/
theorem qotp_run_eq (W : SubInstrument (Reg 1) (Reg 1) ℕ) (σs : Party → Var → ℕ)
    (ctl : Party) :
    relabel regEquiv ((run (qotp W) σs ctl).map fun r => r.1 .eve .obs) =
      (CatCrypt.Quantum.QOTPInsecure.realStep 1 .idle .send).bind fun p =>
        (W.frame (Reg 1)).bind fun o =>
          (CatCrypt.Quantum.QOTPInsecure.realStep 1 p.1 .deliver).bind fun _ =>
            SubInstrument.pure o := by
  rw [SubInstrument.map_eq_bind_pure]
  simp only [qotp, run, SubInstrument.bind_assoc,
    SubInstrument.pure_bind, relabel_bind, relabel_pure, Function.update_apply, reduceCtorEq,
    ↓reduceIte, keyGen, enc, dec, adv, relabel_placeOn_buf, relabel_placeOn_msg]
  simp only [CatCrypt.Quantum.QOTPInsecure.realStep, SubInstrument.bind_assoc,
    SubInstrument.map_eq_bind_pure, SubInstrument.pure_bind,
    CatCrypt.Quantum.OpenSystem.frameLeft_bind, CatCrypt.Quantum.OpenSystem.frameLeft_pure,
    SubInstrument.frame_bind, SubInstrument.frame_pure, decode_code]

/-- **The projection theorem for the quantum one-time pad.** The network of the projections of
Alice, Eve and Bob is step-equivalent to the centralised choreography. -/
theorem qotp_stepEq (W : SubInstrument (Reg 1) (Reg 1) ℕ) (σs₀ : Party → Var → ℕ) :
    QRSys.StepEq (⟨_, centralSys (qotp W) σs₀ .alice⟩ : QRSys.Obj (QReg Qubit) Unit (Var → ℕ))
      ⟨_, projNet (qotp W) σs₀ .alice⟩ :=
  projNet_stepEq (qotp W) σs₀ .alice

open QOpenTheory Interaction Interaction.Open in
/-- **Quantum UC form for the quantum one-time pad.** The projected network emulates the
centralised choreography at distance `0` against every quantum test. -/
theorem qotp_emulatesΩ (W : SubInstrument (Reg 1) (Reg 1) ℕ) (σs₀ : Party → Var → ℕ)
    {Δ : PortBoundary} (eout : (Var → ℕ) → Interaction.Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, projNet (qotp W) σs₀ .alice⟩ :
        QRSys.Obj (QReg Qubit) Unit (Var → ℕ)).mapPorts (fun _ => ()) eout))
      (qOpenOfSys ((⟨_, centralSys (qotp W) σs₀ .alice⟩ :
        QRSys.Obj (QReg Qubit) Unit (Var → ℕ)).mapPorts (fun _ => ()) eout)) :=
  projNet_emulatesΩ (qotp W) σs₀ .alice eout

/-- Eve's projection: she receives the ciphertext, applies her operation, records the outcome
and forwards the qubit to Bob. -/
theorem qotp_proj_eve (W : SubInstrument (Reg 1) (Reg 1) ℕ) (σ : Var → ℕ) :
    proj .eve (qotp W) σ .alice =
      recvQ (.opN (placeOn {.msg} (adv W)) fun _ =>
        sendQ .bob {.msg} (.ret ())) := by
  simp [qotp, proj_cons, proj_nil, transfer, Instr.passTok, projAct, QAct.actor, recvQ, sendQ]

end QOTP

end CatCrypt.Crypto.Choreography.Quantum
