/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.QProg
public import CatCryptCore.Quantum.QSysCatTensor

/-!
# Quantum choreographies with linear qubit ownership

A quantum choreography is a global program over parties `P` that share a register of qubits
named by `Q` (the register `QReg Q = Q → Fin 2`) and keep classical stores `V → ℕ`. Following
Qoreo (Paykin, Baldasty, Near, Skalka) and the quantum multiparty session types of Lanese,
Dal Lago and Choudhury, it has three kinds of actions:

* `QAct.op p s f x`: party `p` applies the subinstrument `f σ` on the qubits `s`, where `σ` is
  its store, and records the outcome in its variable `x` (unitary gates, preparations and
  measurements are subinstruments);
* `QAct.comm p r x y`: classical communication of the value of `x` at `p` to the variable `y`
  at `r`;
* `QAct.qcomm p r qs`: qubit communication, the ownership of the qubits `qs` moves from `p`
  to `r` (`sendQ` at `p`, `recvQ` at `r` in the projection, `QProject`).

An operation on the qubits `s` is placed on the register by framing: `placeOn s q` is the
subinstrument `q` on the factor `FReg s` of `QReg Q ≃ FReg s × FReg sᶜ`, framed by the identity
on the other qubits (`SubInstrument.frame`, relabelled along `Equiv.piEquivPiSubtypeProd`).

## Linear ownership

An ownership map `own : Q → P` assigns each qubit to exactly one party. A choreography is well
owned from `own` (`WellOwned own c`) when every operation of a party acts only on qubits that
party owns at that point and every qubit communication sends only qubits the sender owns; a
qubit communication moves the ownership of the sent qubits to the receiver
(`QAct.transfer`). The Boolean checker `checkOwn` decides it (`checkOwn_iff`).

## Centralised semantics

`run c σs ctl` runs the actions in order as one subinstrument on the register, with the stores
of all parties and the current controller as outcome. `centralSys c σs₀ p₀` is the quantum
reactive system (`ReactiveUC.QRSys`) whose first activation runs the choreography and outputs the
store of the party that acts last; later activations fail.

## Main definitions

* `QReg`, `FReg`, `placeOn`: the qubit register, the register of a set of qubits, and framing.
* `QAct`, `QChoreo`: quantum choreographies; `QAct.actor`, `QAct.next`.
* `QAct.Respects`, `QAct.transfer`, `WellOwned`, `checkOwn`: linear ownership.
* `run`, `centralSys`: the centralised semantics.

## Main results

* `checkOwn_iff`, `checkOwn_sound`: the checker decides linear ownership.
* `WellOwned.footprint`: in a well-owned choreography each operation acts on qubits its party
  owns.
* `run_cons_ctl`: the run of a non-empty choreography does not depend on the controller.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

/-- The register of the qubits named by `Q`: a basis state assigns a bit to each qubit. -/
abbrev QReg (Q : Type) : Type := Q → Fin 2

/-- The register of the qubits in `s`. -/
abbrev FReg {Q : Type} (s : Finset Q) : Type := {q // q ∈ s} → Fin 2

variable {P Q V : Type} [Fintype Q] [DecidableEq Q]

/-- The subinstrument `q` on the qubits `s`, placed on the whole register: framed by the identity
on the qubits outside `s`. -/
noncomputable def placeOn (s : Finset Q) (q : SubInstrument (FReg s) (FReg s) ℕ) :
    SubInstrument (QReg Q) (QReg Q) ℕ :=
  CatCrypt.Quantum.ReactiveUC.relabel
    (Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ => Fin 2).symm (q.frame _)

variable (P Q V) in
/-- An action of a quantum choreography. -/
inductive QAct : Type where
  /-- Party `p` applies `f σ` on the qubits `s`, `σ` its store, and stores the outcome in
  `x`. -/
  | op (p : P) (s : Finset Q) (f : (V → ℕ) → SubInstrument (FReg s) (FReg s) ℕ) (x : V)
  /-- Party `p` sends the value of its variable `x` to the variable `y` of party `r`. -/
  | comm (p r : P) (x y : V)
  /-- Party `p` sends the qubits `qs` to party `r`: their ownership moves to `r`. -/
  | qcomm (p r : P) (qs : Finset Q)

variable (P Q V) in
/-- A quantum choreography: a sequence of actions. -/
abbrev QChoreo : Type := List (QAct P Q V)

namespace QAct

/-- The party that performs the action. -/
def actor : QAct P Q V → P
  | op p .. => p
  | comm p .. => p
  | qcomm p .. => p

/-- The party in control after the action: the receiver of a communication. -/
def next : QAct P Q V → P
  | op p .. => p
  | comm _ r .. => r
  | qcomm _ r _ => r

/-! ### Linear ownership -/

/-- The action respects the ownership map `own`: an operation acts only on qubits of its party,
and a qubit communication sends only qubits of the sender. -/
def Respects (own : Q → P) : QAct P Q V → Prop
  | op p s _ _ => ∀ q ∈ s, own q = p
  | comm .. => True
  | qcomm p _ qs => ∀ q ∈ qs, own q = p

/-- The ownership map after the action: the qubits of a qubit communication pass to the
receiver. -/
def transfer (own : Q → P) : QAct P Q V → Q → P
  | qcomm _ r qs => fun q => if q ∈ qs then r else own q
  | _ => own

variable [DecidableEq P]

/-- The Boolean check of `Respects`. -/
def respectsB (own : Q → P) : QAct P Q V → Bool
  | op p s _ _ => decide (∀ q ∈ s, own q = p)
  | comm .. => true
  | qcomm p _ qs => decide (∀ q ∈ qs, own q = p)

/-- The Boolean check decides `Respects`. -/
theorem respectsB_iff (own : Q → P) (a : QAct P Q V) :
    a.respectsB own = true ↔ a.Respects own := by
  cases a <;> simp [respectsB, Respects]

end QAct

/-- The choreography `c` is well owned from the ownership map `own`: each action respects the
ownership map in force at its point. -/
inductive WellOwned : (Q → P) → QChoreo P Q V → Prop
  /-- The empty choreography. -/
  | nil (own : Q → P) : WellOwned own []
  /-- An action that respects `own`, followed by a choreography well owned after it. -/
  | cons (own : Q → P) (a : QAct P Q V) (l : QChoreo P Q V) :
      a.Respects own → WellOwned (a.transfer own) l → WellOwned own (a :: l)

variable [DecidableEq P]

/-- The linear ownership checker. -/
def checkOwn : (Q → P) → QChoreo P Q V → Bool
  | _, [] => true
  | own, a :: l => a.respectsB own && checkOwn (a.transfer own) l

/-- **The ownership checker decides linear ownership.** -/
theorem checkOwn_iff (own : Q → P) (c : QChoreo P Q V) :
    checkOwn own c = true ↔ WellOwned own c := by
  induction c generalizing own with
  | nil => exact ⟨fun _ => .nil own, fun _ => rfl⟩
  | cons a l ih =>
    simp only [checkOwn, Bool.and_eq_true, QAct.respectsB_iff, ih]
    exact ⟨fun h => .cons own a l h.1 h.2,
      fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩

/-- **Soundness of the ownership checker.** -/
theorem checkOwn_sound {own : Q → P} {c : QChoreo P Q V} (h : checkOwn own c = true) :
    WellOwned own c :=
  (checkOwn_iff own c).1 h

omit [Fintype Q] [DecidableEq P] in
/-- In a well-owned choreography each operation acts on qubits that its party owns. -/
theorem WellOwned.footprint {own : Q → P} {p : P} {s : Finset Q}
    {f : (V → ℕ) → SubInstrument (FReg s) (FReg s) ℕ} {x : V} {l : QChoreo P Q V}
    (h : WellOwned own (.op p s f x :: l)) : ∀ q ∈ s, own q = p := by
  cases h with
  | cons _ _ _ ha _ => exact ha

/-! ## Centralised semantics -/

variable [DecidableEq V]

/-- The centralised run of a choreography from the stores `σs` with controller `ctl`: the
actions in order, as one subinstrument on the register, with the final stores and the final
controller as outcome. -/
noncomputable def run : QChoreo P Q V → (P → V → ℕ) → P →
    SubInstrument (QReg Q) (QReg Q) ((P → V → ℕ) × P)
  | [], σs, ctl => SubInstrument.pure (σs, ctl)
  | .op p s f x :: l, σs, _ => (placeOn s (f (σs p))).bind fun n =>
      run l (Function.update σs p (Function.update (σs p) x n)) p
  | .comm p r x y :: l, σs, _ =>
      run l (Function.update σs r (Function.update (σs r) y (σs p x))) r
  | .qcomm _ r _ :: l, σs, _ => run l σs r

/-- The run of a non-empty choreography does not depend on the controller. -/
theorem run_cons_ctl (a : QAct P Q V) (l : QChoreo P Q V) (σs : P → V → ℕ) (c d : P) :
    run (a :: l) σs c = run (a :: l) σs d := by
  cases a <;> rfl

/-- The centralised choreography as a quantum reactive system: its first activation runs the
choreography from the stores `σs₀` with controller `p₀` and outputs the store of the final
controller; later activations fail. -/
noncomputable def centralSys (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    QRSys (QReg Q) Bool Unit (V → ℕ) where
  init := false
  step b _ := match b with
    | false => (run c σs₀ p₀).bind fun r => SubInstrument.pure (true, r.1 r.2)
    | true => SubInstrument.fail

end CatCrypt.Crypto.Choreography.Quantum
