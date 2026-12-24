/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcInst

/-!
# Concurrent projection of quantum choreographies: ownership and the quantum UC form

The quantum instance of the ownership results of
`CatCrypt.Crypto.Choreography.InstrChoreoConc`. A quantum choreography (`Quantum.QChoreo`)
is a concurrent choreography over the signature `qSig` of the qubit register (`ofQC`). Linear
qubit ownership `qOwn` satisfies the frame law of a handover: a handover to `r` gives no
ownership to a party other than `r`. The residual of a well-owned quantum choreography is
well owned, so the next actions of distinct parties are on disjoint sets of qubits, and every
step of the concurrent system preserves ownership of the residual. The projected network
emulates the concurrent choreography at distance `0` on every boundary.

## Main definitions

* `ofQC`: a quantum choreography as a concurrent choreography over `qSig`.
* `handoverEx`: a two-party choreography with one handover.

## Main results

* `qOwn_gain`: the frame law of a handover for `qOwn`.
* `ownedR_ofQC`: the residual of a well-owned quantum choreography is well owned.
* `toI_ofQC_run`: the centralised run of the translation is the centralised run of the
  quantum choreography.
* `qNextFoot_disj`, `qNextFoot_disj_init`: the next actions of distinct parties are on
  disjoint sets of qubits.
* `qOwnedR_step`: a step of the concurrent system preserves ownership of the residual.
* `qDistSys_emulatesΩ`, `qDistSys_ofQC_emulatesΩ`: the quantum UC form of the concurrent
  projection theorem.

## References

* C. Acay, J. Gancher, R. Recto, A. Myers, *Secure synthesis of distributed cryptographic
  applications*, CSF 2024, Thm VII.1.
* J. Paykin, Baldasty, J. Near, C. Skalka, Qoreo: linear ownership of qubits.
* D. Unruh, *Universally composable quantum multi-party computation*, EUROCRYPT 2010: perfect
  emulation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Crypto.Choreography.Quantum (QReg FReg QAct QChoreo WellOwned qOpenOfSys
  qOpenOfSys_eq_of_stepEq)

variable {P Q V : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P] [DecidableEq V]

/-! ## The translation -/

/-- A quantum action as a statement of a concurrent choreography over `qSig`. -/
noncomputable def ofQA : QAct P Q V → CAct (qSig Q) P V
  | .op p s f x => .op p s f x
  | .comm p r x y => .tell p r (fun σ => σ x) y
  | .qcomm p r qs => .xfer p r qs

/-- A quantum choreography as a concurrent choreography over `qSig`. -/
noncomputable def ofQC (c : QChoreo P Q V) : List (CAct (qSig Q) P V) :=
  c.map ofQA

/-- The centralised run of the translation is the centralised run of the quantum
choreography, with the stores of all parties as outcome. -/
theorem toI_ofQC_run (c : QChoreo P Q V) (σs : P → V → ℕ) (ctl : P) :
    (toI (ofQC c) σs).run =
      (Quantum.run c σs ctl).bind fun r => SubInstrument.pure r.1 := by
  induction c generalizing σs ctl with
  | nil => simp [ofQC, toI, IChor.run, Quantum.run]
  | cons a l ih =>
    simp only [ofQC] at ih
    cases a with
    | op p s f x =>
      simp only [ofQC, List.map_cons, ofQA, toI, IChor.run, Quantum.run, ih _ p, bindAt,
        SubInstrument.bind_assoc]
      rfl
    | comm p r x y =>
      simp only [ofQC, List.map_cons, ofQA, toI, IChor.run, Quantum.run, ih _ r, bindAt]
    | qcomm p r qs =>
      simp only [ofQC, List.map_cons, ofQA, toI, IChor.run, Quantum.run, ih _ r]

/-! ## Ownership -/

omit [DecidableEq P] in
/-- **The frame law of a handover for linear qubit ownership**: a handover to `r` gives no
ownership to a party other than `r`. -/
theorem qOwn_gain (st : (qOwn P Q).St) (r : P) (s : (qSig Q).Foot) (q : P) (t : (qSig Q).Foot)
    (hqr : q ≠ r) (h : (qOwn P Q).owns ((qOwn P Q).move st r s) q t) :
    (qOwn P Q).owns st q t := by
  intro x hx
  have h1 := h x hx
  simp only [qOwn] at h1
  grind

omit [DecidableEq P] [DecidableEq V] in
/-- The residual of a well-owned quantum choreography is well owned in `qOwn`. -/
theorem ownedR_ofQC (own : Q → P) (c : QChoreo P Q V) (h : WellOwned own c) :
    OwnedR (qOwn P Q) own ((ofQC c).map RItem.act) := by
  induction h with
  | nil own => trivial
  | cons own a l ha _ ih =>
    cases a with
    | op p s f x => exact ⟨ha, ih⟩
    | comm p r x y => exact ⟨trivial, ih⟩
    | qcomm p r qs => exact ⟨ha, ih⟩

omit [DecidableEq V] in
/-- **Ownership gives disjointness at the quantum instance**: in a residual well owned in
`qOwn` without received handovers, the next actions of distinct parties are on disjoint sets
of qubits. -/
theorem qNextFoot_disj (own : Q → P) (c : CSt (qSig Q) P V)
    (h : OwnedR (qOwn P Q) own c.term)
    (hrecv : ∀ g q' r s' y, RItem.msg g q' r (.res s') y ∈ c.term → g ≠ .done)
    {p q : P} (hpq : p ≠ q) (s t : Finset Q) (hs : c.nextFoot p = some s)
    (ht : c.nextFoot q = some t) : Disjoint s t :=
  CSt.nextFoot_disj (qOwn P Q) qOwn_gain own c h hrecv hpq s t hs ht

/-- In the initial state of the concurrent system of a well-owned quantum choreography, the
next actions of distinct parties are on disjoint sets of qubits. -/
theorem qNextFoot_disj_init (cap : Caps P) (own : Q → P) (c : QChoreo P Q V)
    (h : WellOwned own c) (σ : P → V → ℕ) {p q : P} (hpq : p ≠ q) (s t : Finset Q)
    (hs : (concSys cap (ofQC c) σ).init.nextFoot p = some s)
    (ht : (concSys cap (ofQC c) σ).init.nextFoot q = some t) : Disjoint s t :=
  qNextFoot_disj own _ (ownedR_ofQC own c h) (by simp [concSys]) hpq s t hs ht

/-- A step of the concurrent system preserves ownership of the residual in `qOwn`, with the
same ownership map, when no communication of the residual has a malicious sender. -/
theorem qOwnedR_step (cap : Caps P) (own : Q → P) (c : CSt (qSig Q) P V)
    (h : OwnedR (qOwn P Q) own c.term)
    (hsend : ∀ a q r x, RItem.act a ∈ c.term → a.ends = some (q, r, x) → cap.mal q = false)
    (e : CEv (qSig Q) P) :
    ∃ (ι : Type) (m : SubInstrument (QReg Q) (QReg Q) ι) (o : ι → List (Obs (qSig Q) P))
      (c' : ι → CSt (qSig Q) P V),
      (CSt.step cap e).run c = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, OwnedR (qOwn P Q) own (c' i).term :=
  ownedR_step cap (qOwn P Q) own c h hsend e

/-! ## Quantum UC form -/

section UC

open QOpenTheory Interaction Interaction.Open

/-- **The concurrent projection in quantum UC form.** On any boundary `Δ` whose input packets
are read as events through `ein` and whose output packets carry the observations through
`eout`, the quantum open system of the distributed system of the projections emulates that of
the concurrent choreography at distance `0` (`EmulatesΩ`), for every capability of the
adversary. -/
theorem qDistSys_emulatesΩ (cap : Caps P) (c : List (CAct (qSig Q) P V)) (hc : NoSelf c)
    (σ : P → V → ℕ) {Δ : PortBoundary} (ein : Interface.Packet Δ.In → CEv (qSig Q) P)
    (eout : List (Obs (qSig Q) P) → Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, (distSys cap c σ).toQRSys⟩ :
        QRSys.Obj (QReg Q) (CEv (qSig Q) P) (List (Obs (qSig Q) P))).mapPorts ein eout))
      (qOpenOfSys ((⟨_, (concSys cap c σ).toQRSys⟩ :
        QRSys.Obj (QReg Q) (CEv (qSig Q) P) (List (Obs (qSig Q) P))).mapPorts ein eout)) := by
  rw [qOpenOfSys_eq_of_stepEq (QRSys.StepEq.mapPorts (qDistSys_stepEq_conc cap c hc σ) ein eout)]
  exact EmulatesΩ.refl _

/-- No communication of the quantum choreography has equal endpoints. -/
def QNoSelf (c : QChoreo P Q V) : Prop :=
  ∀ a ∈ c, a.actor ≠ a.next ∨ ∃ p s f x, a = .op p s f x

omit [DecidableEq P] [DecidableEq V] in
/-- The translation of a quantum choreography without communications from a party to itself
has none. -/
theorem noSelf_ofQC (c : QChoreo P Q V) (h : QNoSelf c) : NoSelf (ofQC c) := by
  intro a ha q r x he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  rcases h b hb with h1 | ⟨p, s, f, y, rfl⟩
  · cases b <;> grind [ofQA, CAct.ends, QAct.actor, QAct.next]
  · simp [ofQA, CAct.ends] at he

/-- **The concurrent projection of a quantum choreography in quantum UC form**: the
distributed system of the projections of a quantum choreography emulates its concurrent
system at distance `0` on every boundary. -/
theorem qDistSys_ofQC_emulatesΩ (cap : Caps P) (c : QChoreo P Q V) (hc : QNoSelf c)
    (σ : P → V → ℕ) {Δ : PortBoundary} (ein : Interface.Packet Δ.In → CEv (qSig Q) P)
    (eout : List (Obs (qSig Q) P) → Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, (distSys cap (ofQC c) σ).toQRSys⟩ :
        QRSys.Obj (QReg Q) (CEv (qSig Q) P) (List (Obs (qSig Q) P))).mapPorts ein eout))
      (qOpenOfSys ((⟨_, (concSys cap (ofQC c) σ).toQRSys⟩ :
        QRSys.Obj (QReg Q) (CEv (qSig Q) P) (List (Obs (qSig Q) P))).mapPorts ein eout)) :=
  qDistSys_emulatesΩ cap (ofQC c) (noSelf_ofQC c hc) σ ein eout

end UC

/-! ## A two-party choreography with one handover -/

section Example

open QOpenTheory Interaction Interaction.Open

/-- A two-party choreography on one qubit: party `false` hands the qubit to party `true`,
which then acts on it. -/
noncomputable def handoverEx : QChoreo Bool Unit Unit :=
  [.qcomm false true {()}, .op true {()} (fun _ => SubInstrument.pure 0) ()]

/-- The example is well owned from the ownership map that gives the qubit to `false`. -/
theorem handoverEx_wellOwned : WellOwned (fun _ => false) handoverEx := by
  refine .cons _ _ _ (by simp [QAct.Respects]) (.cons _ _ _ ?_ (.nil _))
  simp [QAct.Respects, QAct.transfer]

/-- The example has no communication from a party to itself. -/
theorem handoverEx_noSelf : QNoSelf handoverEx := by
  intro a ha
  simp only [handoverEx, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · left; simp [QAct.actor, QAct.next]
  · right; exact ⟨_, _, _, _, rfl⟩

/-- The residual of the example is well owned in `qOwn`. -/
theorem handoverEx_ownedR :
    OwnedR (qOwn Bool Unit) (fun _ => false) ((ofQC handoverEx).map RItem.act) :=
  ownedR_ofQC _ _ handoverEx_wellOwned

/-- The projected network of the example emulates its concurrent system on every boundary. -/
theorem handoverEx_emulatesΩ (cap : Caps Bool) (σ : Bool → Unit → ℕ)
    {Δ : PortBoundary} (ein : Interface.Packet Δ.In → CEv (qSig Unit) Bool)
    (eout : List (Obs (qSig Unit) Bool) → Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, (distSys cap (ofQC handoverEx) σ).toQRSys⟩ :
        QRSys.Obj (QReg Unit) (CEv (qSig Unit) Bool) (List (Obs (qSig Unit) Bool))).mapPorts
          ein eout))
      (qOpenOfSys ((⟨_, (concSys cap (ofQC handoverEx) σ).toQRSys⟩ :
        QRSys.Obj (QReg Unit) (CEv (qSig Unit) Bool) (List (Obs (qSig Unit) Bool))).mapPorts
          ein eout)) :=
  qDistSys_ofQC_emulatesΩ cap handoverEx handoverEx_noSelf σ ein eout

end Example

end CatCrypt.Crypto.Choreography.Instr.Conc
