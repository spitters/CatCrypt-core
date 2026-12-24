/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.QProject
public import CatCryptCore.Quantum.QOTPInsecure

/-!
# Teleportation as a quantum choreography

Quantum teleportation written as a quantum choreography over Alice and Bob: Alice prepares the
entangled pair `|Φ⁺⟩` on the qubits `ea`, `eb` and sends `eb` to Bob (qubit communication, the
ownership of `eb` moves to Bob); she measures her input qubit `psi` and `ea` in the Bell basis
(`QOTPInsecure.bellOp`) and sends the two bits of the outcome to Bob, who applies the Pauli
operator they index to `eb`. The choreography is well owned (linear ownership, checked by
`checkOwn`), its projection at Bob is computed, and the projection theorem and its quantum UC
form are instantiated.

## Main definitions

* `pairEquiv`, `oneEquiv`: the registers of two and of one named qubit.
* `Teleport.teleport`: the teleportation choreography.

## Main results

* `Teleport.teleport_wellOwned`: linear ownership from Alice owning every qubit.
* `Teleport.teleport_proj_bob`: Bob's projection.
* `Teleport.teleport_stepEq`: the projected network is step-equivalent to the centralised
  choreography.
* `Teleport.teleport_emulatesΩ`: the quantum UC form, emulation at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

section Registers

variable {Q : Type} [DecidableEq Q]

/-- The register of two named qubits `a ≠ b` as a pair of qubits. -/
def pairEquiv (a b : Q) (hab : a ≠ b) : FReg ({a, b} : Finset Q) ≃ Fin 2 × Fin 2 where
  toFun f := (f ⟨a, by simp⟩, f ⟨b, by simp⟩)
  invFun x q := if q.1 = a then x.1 else x.2
  left_inv f := by
    funext ⟨q, hq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [Ne.symm hab]
  right_inv x := by simp [Ne.symm hab]

/-- The register of one named qubit as a qubit. -/
def oneEquiv (a : Q) : FReg ({a} : Finset Q) ≃ Fin 2 where
  toFun f := f ⟨a, by simp⟩
  invFun x _ := x
  left_inv f := by
    funext ⟨q, hq⟩
    simp only [Finset.mem_singleton] at hq
    subst hq
    rfl
  right_inv _ := rfl

end Registers

namespace Teleport

open CatCrypt.Quantum.QOTPReactive CatCrypt.Quantum.QOTPInsecure CatCrypt.Quantum.PauliTwirl

/-- The parties of teleportation. -/
inductive Party where
  /-- The sender. -/
  | alice
  /-- The receiver. -/
  | bob
  deriving DecidableEq

/-- The qubits of teleportation: the input and the two halves of the entangled pair. -/
inductive Qubit where
  /-- The input qubit of Alice. -/
  | psi
  /-- Alice's half of the entangled pair. -/
  | ea
  /-- Bob's half of the entangled pair. -/
  | eb
  deriving DecidableEq

/-- The three qubits of teleportation form a finite type. -/
instance : Fintype Qubit :=
  ⟨{.psi, .ea, .eb}, fun q => by cases q <;> simp⟩

/-- The variables of the stores: the two-bit outcome of the Bell measurement. -/
inductive Var where
  /-- The outcome. -/
  | m
  deriving DecidableEq

/-- The code in `ℕ` of the two bits of a one-qubit Pauli index. -/
def code (j : Key 1) : ℕ := 2 * (j 0).1.val + (j 0).2.val

/-- The one-qubit Pauli index of a code. -/
def decode (k : ℕ) : Key 1 := fun _ => (Fin.ofNat 2 (k / 2), Fin.ofNat 2 k)

/-- Preparation of the entangled pair `|Φ⁺⟩` on the qubits `ea`, `eb`. -/
noncomputable def epr : SubInstrument (FReg ({.ea, .eb} : Finset Qubit))
    (FReg ({.ea, .eb} : Finset Qubit)) ℕ :=
  CatCrypt.Quantum.ReactiveUC.relabel (pairEquiv Qubit.ea Qubit.eb (by decide)).symm
    ((eprOp 1).map fun _ => 0)

/-- The Bell measurement of the qubits `psi`, `ea`, with the code of the outcome. -/
noncomputable def bell : SubInstrument (FReg ({.psi, .ea} : Finset Qubit))
    (FReg ({.psi, .ea} : Finset Qubit)) ℕ :=
  CatCrypt.Quantum.ReactiveUC.relabel (pairEquiv Qubit.psi Qubit.ea (by decide)).symm
    ((bellOp 1).map code)

/-- The Pauli operator on the qubit `eb` indexed by the code `k`. -/
noncomputable def corr (k : ℕ) : SubInstrument (FReg ({.eb} : Finset Qubit))
    (FReg ({.eb} : Finset Qubit)) ℕ :=
  CatCrypt.Quantum.ReactiveUC.relabel (oneEquiv Qubit.eb).symm
    ((unitaryOp (pauliFin (decode k)) (conjTranspose_mul_pauliFin _)).map fun _ => 0)

/-- **Teleportation as a quantum choreography.** Alice prepares the entangled pair on `ea`, `eb`
and sends `eb` to Bob; she measures `psi`, `ea` in the Bell basis and sends the two bits of the
outcome to Bob, who applies the Pauli operator they index to `eb`. -/
noncomputable def teleport : QChoreo Party Qubit Var :=
  [.op .alice {.ea, .eb} (fun _ => epr) .m,
   .qcomm .alice .bob {.eb},
   .op .alice {.psi, .ea} (fun _ => bell) .m,
   .comm .alice .bob .m .m,
   .op .bob {.eb} (fun σ => corr (σ .m)) .m]

/-- Teleportation is well owned when Alice owns every qubit at the start. -/
theorem teleport_wellOwned : WellOwned (fun _ => Party.alice) teleport :=
  checkOwn_sound (by decide)

/-- Bob's projection: he receives `eb`, hands control back to Alice, receives the two bits and
applies the correction, then emits his store. -/
theorem teleport_proj_bob (σ : Var → ℕ) :
    proj .bob teleport σ .alice =
      recvQ (.send (.inr (.alice, .tok)) (.recv fun pay =>
        .opN (placeOn {.eb} (corr (Function.update σ .m pay.valOf .m))) fun n =>
          .send (.inl (Function.update (Function.update σ .m pay.valOf) .m n)) (.ret ()))) := by
  simp [teleport, proj_cons, proj_nil, transfer, Instr.passTok, projAct, QAct.actor, recvQ]

/-- **The projection theorem for teleportation.** The network of the projections of Alice and
Bob is step-equivalent to the centralised teleportation choreography. -/
theorem teleport_stepEq (σs₀ : Party → Var → ℕ) :
    QRSys.StepEq (⟨_, centralSys teleport σs₀ .alice⟩ : QRSys.Obj (QReg Qubit) Unit (Var → ℕ))
      ⟨_, projNet teleport σs₀ .alice⟩ :=
  projNet_stepEq teleport σs₀ .alice

open QOpenTheory Interaction Interaction.Open in
/-- **Quantum UC form for teleportation.** The projected network emulates the centralised
teleportation choreography at distance `0` against every quantum test. -/
theorem teleport_emulatesΩ (σs₀ : Party → Var → ℕ) {Δ : PortBoundary}
    (eout : (Var → ℕ) → Interaction.Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, projNet teleport σs₀ .alice⟩ :
        QRSys.Obj (QReg Qubit) Unit (Var → ℕ)).mapPorts (fun _ => ()) eout))
      (qOpenOfSys ((⟨_, centralSys teleport σs₀ .alice⟩ :
        QRSys.Obj (QReg Qubit) Unit (Var → ℕ)).mapPorts (fun _ => ()) eout)) :=
  projNet_emulatesΩ teleport σs₀ .alice eout

end Teleport

end CatCrypt.Crypto.Choreography.Quantum
