/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.QChoreo
public import CatCryptCore.Quantum.OpenSystem
public import CatCryptCore.Quantum.QRealizesMem

/-!
# Placed operations on disjoint sets of qubits commute

An operation placed on the qubits `s` of the register `QReg Q` (`placeOn s a`) acts as the
identity on the other qubits. For disjoint `s` and `t` the register splits three ways, into
the qubits of `s`, the qubits of `t` and the rest, so `placeOn t b` is an operation on the
right factor of `QReg Q ≃ FReg s × ({q // q ∉ s} → Fin 2)` and commutes with `placeOn s a`, an
operation on the left factor (`OpenSystem.frame_bind_frameLeft_comm`). This is the locality of
operations of Qoreo (Paykin, Baldasty, Near, Skalka): parties that own disjoint qubits act
independently. In the terms of Kock's commutative monads, the placed operations on disjoint
footprints commute pairwise in the monad of subinstruments on the register.

## Main definitions

* `splitEquiv`: the register of the qubits satisfying `u` is the product of the registers of
  two disjoint predicates `p` and `r` that cover `u`.
* `placeCompl`: an operation on the qubits `t`, placed on the register of the qubits outside a
  set `s` disjoint from `t`.

## Main results

* `placeOn_eq_frameLeft`: for disjoint `s` and `t`, `placeOn t b` is `placeCompl` of `b` on the
  right factor of the split of the register at `s`.
* `placeOn_bind_comm`: placed operations on disjoint sets of qubits commute, with the pair of
  outcomes as result.
* `placeOn_comm`: the same statement in the monad of subinstruments on the register, in the
  form of a commutation law of an instrument signature.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC CatCrypt.Quantum.OpenSystem

variable {Q : Type}

/-- The register of the qubits satisfying `u` is the product of the registers of the qubits
satisfying `p` and of those satisfying `r`, when `p` and `r` are disjoint and cover `u`. -/
def splitEquiv (p r u : Q → Prop) [DecidablePred p] (hu : ∀ q, u q ↔ p q ∨ r q)
    (hd : ∀ q, p q → ¬ r q) :
    (({q // p q} → Fin 2) × ({q // r q} → Fin 2)) ≃ ({q // u q} → Fin 2) where
  toFun x q := if h : p q.1 then x.1 ⟨q.1, h⟩
    else x.2 ⟨q.1, ((hu q.1).1 q.2).resolve_left h⟩
  invFun c := (fun q => c ⟨q.1, (hu q.1).2 (Or.inl q.2)⟩,
    fun q => c ⟨q.1, (hu q.1).2 (Or.inr q.2)⟩)
  left_inv x := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · simp only [q.2, ↓reduceDIte]
    · have hq : ¬ p q.1 := fun hp => hd q.1 hp q.2
      simp only [hq, ↓reduceDIte]
  right_inv c := by
    funext q
    by_cases hp : p q.1 <;> simp only [hp, ↓reduceDIte]

variable [Fintype Q] [DecidableEq Q]

/-- The split of the register outside `s` into the qubits of `t` and the rest, for `t` disjoint
from `s`. -/
def complSplit {s t : Finset Q} (h : Disjoint s t) :
    (FReg t × ({q // q ∉ s ∧ q ∉ t} → Fin 2)) ≃ ({q // q ∉ s} → Fin 2) :=
  splitEquiv (· ∈ t) (fun q => q ∉ s ∧ q ∉ t) (· ∉ s)
    (fun q => by grind [Finset.disjoint_left]) (fun q => by grind)

/-- The split of the register outside `t` into the qubits outside `s` and `t` and the qubits of
`s`, for `s` disjoint from `t`. -/
def restSplit {s t : Finset Q} (h : Disjoint s t) :
    (({q // q ∉ s ∧ q ∉ t} → Fin 2) × FReg s) ≃ ({q // q ∉ t} → Fin 2) :=
  splitEquiv (fun q => q ∉ s ∧ q ∉ t) (· ∈ s) (· ∉ t)
    (fun q => by grind [Finset.disjoint_left]) (fun q => by grind)

/-- The subinstrument `b` on the qubits `t`, placed on the register of the qubits outside `s`,
for `t` disjoint from `s`: framed by the identity on the qubits outside `s` and `t`. -/
noncomputable def placeCompl {s t : Finset Q} (h : Disjoint s t)
    (b : SubInstrument (FReg t) (FReg t) ℕ) :
    SubInstrument ({q // q ∉ s} → Fin 2) ({q // q ∉ s} → Fin 2) ℕ :=
  relabel (complSplit h) (b.frame _)

/-- An operation on the right factor is the framed operation, relabelled along the swap of the
factors. -/
theorem frameLeft_eq_relabel_frame {M N β : Type} [Fintype M] [Fintype N]
    (q : SubInstrument N N β) :
    frameLeft q M = relabel (Equiv.prodComm N M) (q.frame M) :=
  DSubInstrument.ext <| funext fun _ => LinearMap.ext fun _ => rfl

/-- For `t` disjoint from `s`, an operation placed on `t` is an operation on the right factor of
the split of the register at `s`. -/
theorem placeOn_eq_frameLeft {s t : Finset Q} (h : Disjoint s t)
    (b : SubInstrument (FReg t) (FReg t) ℕ) :
    placeOn t b =
      relabel (Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ => Fin 2).symm
        (frameLeft (placeCompl h b) (FReg s)) := by
  rw [frameLeft_eq_relabel_frame, placeCompl, frame_relabel, frame_frame, relabel_relabel,
    relabel_relabel, relabel_relabel, placeOn]
  refine relabel_frame_eq b _ _ (restSplit h).symm fun x c => ?_
  funext q
  simp only [Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap,
    Equiv.piEquivPiSubtypeProd_symm_apply, restSplit, complSplit, splitEquiv,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  grind

/-- **Placed operations on disjoint sets of qubits commute.** -/
theorem placeOn_bind_comm (s t : Finset Q) (a : SubInstrument (FReg s) (FReg s) ℕ)
    (b : SubInstrument (FReg t) (FReg t) ℕ) (h : Disjoint s t) :
    (placeOn s a).bind (fun x => (placeOn t b).bind fun y => SubInstrument.pure (x, y)) =
      (placeOn t b).bind (fun y => (placeOn s a).bind fun x => SubInstrument.pure (x, y)) := by
  rw [placeOn_eq_frameLeft h b, placeOn]
  simp only [← relabel_pure (Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ => Fin 2).symm,
    ← relabel_bind]
  rw [frame_bind_frameLeft_comm]

/-- Placed operations on disjoint sets of qubits commute in the monad of subinstruments on the
register: the commutation law of the instrument signature of the qubit register. -/
theorem placeOn_comm (s t : Finset Q) (a : SubInstrument (FReg s) (FReg s) ℕ)
    (b : SubInstrument (FReg t) (FReg t) ℕ) (h : Disjoint s t) :
    (do let x ← placeOn s a; let y ← placeOn t b; pure (x, y)) =
      (do let y ← placeOn t b; let x ← placeOn s a; pure (x, y)) :=
  placeOn_bind_comm s t a b h

end CatCrypt.Crypto.Choreography.Quantum
