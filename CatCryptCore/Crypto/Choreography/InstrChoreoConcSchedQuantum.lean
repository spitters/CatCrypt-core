/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcSched
public import CatCryptCore.Crypto.Choreography.InstrChoreoConcQuantum

/-!
# Qubit ownership on every reachable state of a concurrent quantum choreography

Linear qubit ownership `qOwn` is a linear ownership discipline (`LinOwn`), so the ownership
invariant `WO` of the concurrent choreography gives disjointness of the next quantum actions of
distinct parties on every reachable state, also after received handovers of qubits.

## Main results

* `qOwn_lin`: linear qubit ownership is a linear ownership discipline.
* `wo_ofQC`: the residual of a well-owned quantum choreography without malicious senders
  satisfies the ownership invariant.
* `qWO_step`: every event preserves the ownership invariant.
* `qNextFoot_disj_wo`: the next actions of distinct parties are on disjoint sets of qubits on
  every state of the invariant.

## References

* J. Paykin, Baldasty, J. Near, C. Skalka, Qoreo: ownership of qubits.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open CatCrypt.Crypto.Choreography.Quantum (QChoreo WellOwned)

variable {P Q V : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P] [DecidableEq V]

omit [DecidableEq P] in
/-- **Linear qubit ownership is a linear ownership discipline**: after a handover, the qubits of
the receiver are the qubits handed over and the qubits it owned before. -/
theorem qOwn_lin : LinOwn (qOwn P Q) where
  gain := qOwn_gain
  movedL := by
    intro st r (s : Finset Q) (t : Finset Q) (u : Finset Q) h hus hold
    refine Finset.disjoint_left.2 fun x hxu hxt => ?_
    by_cases hxs : x ∈ s
    · exact Finset.disjoint_left.1 hus hxu hxs
    · have h1 := h x hxt
      simp only [qOwn, hxs, ite_false] at h1
      have h2 := hold ({x} : Finset Q) (fun y hy => by
        have : y = x := by simpa using hy
        subst this
        exact h1)
      exact Finset.disjoint_left.1 h2 hxu (by simp)
  movedR := by
    intro st r (s : Finset Q) (t : Finset Q) (u : Finset Q) h hsu hold
    refine Finset.disjoint_left.2 fun x hxt hxu => ?_
    by_cases hxs : x ∈ s
    · exact Finset.disjoint_left.1 hsu hxs hxu
    · have h1 := h x hxt
      simp only [qOwn, hxs, ite_false] at h1
      have h2 := hold ({x} : Finset Q) (fun y hy => by
        have : y = x := by simpa using hy
        subst this
        exact h1)
      exact Finset.disjoint_left.1 h2 (by simp) hxu

omit [DecidableEq V] in
/-- The residual of a well-owned quantum choreography without malicious senders satisfies the
ownership invariant in `qOwn`. -/
theorem wo_ofQC (cap : Caps P) (own : Q → P) (c : QChoreo P Q V) (h : WellOwned own c)
    (hh : ∀ a ∈ ofQC c, ∀ q r x, a.ends = some (q, r, x) → cap.mal q = false) :
    WO cap (qOwn P Q) own (fun _ => False) ((ofQC c).map RItem.act) :=
  wo_of_ownedR_act cap (qOwn P Q) (ofQC c) hh own _ (ownedR_ofQC own c h)

omit [DecidableEq V] in
/-- **Disjointness of the next quantum actions on every reachable state**: on a state of the
ownership invariant in `qOwn`, the next actions of distinct parties are on disjoint sets of
qubits, also after received handovers. -/
theorem qNextFoot_disj_wo (cap : Caps P) (own : Q → P) (c : CSt (qSig Q) P V)
    (h : WO cap (qOwn P Q) own (fun _ => False) c.term) {p q : P} (hpq : p ≠ q)
    (s t : Finset Q) (hs : c.nextFoot p = some s) (ht : c.nextFoot q = some t) :
    Disjoint s t :=
  CSt.nextFoot_disj_wo cap (qOwn P Q) qOwn_lin own c h hpq s t hs ht

/-- **Every event preserves the ownership invariant in `qOwn`**, in every outcome. -/
theorem qWO_step (cap : Caps P) (own : Q → P) :
    Sched.Pres (CSt.step (S := qSig Q) (V := V) cap)
      (fun c => WO cap (qOwn P Q) own (fun _ => False) c.term) :=
  wo_step cap (qOwn P Q) own

end CatCrypt.Crypto.Choreography.Instr.Conc
