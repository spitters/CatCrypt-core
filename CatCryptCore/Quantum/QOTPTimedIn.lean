/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QInstrBasis
public import CatCryptCore.Quantum.QOTPReactiveTimed
public import CatCryptCore.Crypto.Party.Protocols.QOTPTimed

/-!
# Running time of the quantum one-time pad simulators over an instrument basis

The costed simulators of the reactive quantum one-time pad, `QOTPReactive.qotpSim.timed` and the
costed simulator program `QOTP.Reactive.simP.timed`, apply one quantum operation: the twirl of the
interface register, coded as `QOTPReactive.twirlCode n`. Over an instrument basis of the interface
register that contains the coded twirl, the steps are bounded over the basis, with the weight of
the twirl in the basis in place of the unit weight of the bounds `qotpSim.timeBound_timed` and
`simP.timeBound_timed`. No module imports this file.

Search words: quantum one-time pad, simulator, time certificate, instrument basis, cost of a
twirl.

## Main definitions

* `QOTPReactive.twirlCode` — the coded twirl of the interface register

## Main results

* `QOTPReactive.qotpSim.timeBoundIn_timed` — a `pre` step costs `0`, a `post` step at most
  `twirlCost n` plus the weight of the twirl
* `QOTP.Reactive.simBody_boundIn` — an iteration of the simulator body costs at most `2` plus the
  weight of the twirl
* `QOTP.Reactive.simP.timeBoundIn_timed` — each step of the costed simulator program is bounded
  over the basis by `2 * (twirlCost n + (2 + w))`
-/

@[expose] public section

set_option autoImplicit false

/-! ## The quantum one-time pad simulators over a basis -/

namespace CatCrypt.Quantum.QOTPReactive

open _root_.Quantum CatCrypt.Crypto.Party CatCrypt.Quantum.ReactiveUC

/-- The coded twirl of the interface register: the subinstrument with which the costed operation
`QTreeT.opE (twirlOp n)` applies the twirl. -/
noncomputable def twirlCode (n : ℕ) : SubInstrument (Reg n) (Reg n) ℕ :=
  letI := Encodable.ofCountable Unit
  (twirlOp n).map Encodable.encode

/-- **Running time of the costed simulator over a basis.** Over a basis `B` of the interface
register that contains the coded twirl, a `pre` step costs `0` and a `post` step at most
`twirlCost n` plus the weight of the twirl in `B`. -/
theorem qotpSim.timeBoundIn_timed (twirlCost : ℕ → ℕ) (n : ℕ) (B : InstrBasis (Reg n))
    (hB : B.mem (twirlCode n)) :
    (qotpSim.timed twirlCost n).TimeBoundIn B (fun _ => True) 0
      (twirlCost n + B.weight (twirlCode n)) := by
  refine ⟨trivial, fun _ _ _ => QTreeT.boundIn_ret B trivial, fun _ o _ => ?_⟩
  cases o with
  | aborted =>
    have h := QTreeT.boundIn_tick (twirlCost n) (QTreeT.BoundIn.bind (u := 0)
      ((QTreeT.boundIn_opE (B := B) (twirlOp n) hB).mono le_rfl fun _ _ =>
        QTreeT.boundIn_ret B (a := ((), Out.aborted)) (P := fun _ => True) trivial))
    exact h.mono (by simp [twirlCode]) fun _ _ => trivial
  | _ => exact ⟨trivial, trivial⟩

end CatCrypt.Quantum.QOTPReactive

namespace CatCrypt.Crypto.Party.Protocols.QOTP.Reactive

open CatCrypt.Core _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.QOTPReactive (twirlCode Reg)

/-- An iteration of the simulator body applies only the coded twirl, and over a basis that
contains it costs at most `2` plus the weight of the twirl: a receive, the twirl, a send. -/
theorem simBody_boundIn (n : ℕ) (B : InstrBasis (Reg n)) (hB : B.mem (twirlCode n)) (s : Unit) :
    ProgE.OpsIn B.mem (simBody n s) ∧
      ProgE.Bound B.weight (simBody n s) (2 + B.weight (twirlCode n)) fun _ => True := by
  refine ⟨fun e => ?_, ⟨by omega, fun e => ?_⟩⟩
  · rcases e with e | (_ | _ | _ | _)
    all_goals simp only [ProgE.bind, QPartyProg.opE, QPartyProg.op, ProgE.sendE, ProgE.bind_eq,
      ProgE.OpsIn]
    exact ⟨hB, fun _ => by split <;> trivial⟩
  · rcases e with e | (_ | _ | _ | _)
    all_goals simp only [ProgE.bind, QPartyProg.opE, QPartyProg.op, ProgE.sendE, ProgE.bind_eq,
      twirlCode, ProgE.Bound, and_true]
    all_goals try omega
    refine ⟨by omega, fun m => ?_⟩
    split
    · simp only [ProgE.bind, ProgE.Bound, and_true]
      omega
    · trivial

/-- **Running time of the costed simulator program over a basis.** Over a basis `B` of the
interface register that contains the coded twirl, each step is bounded over `B` by
`2 * (twirlCost n + (2 + w))`, where `w` is the weight of the twirl in `B`. -/
theorem simP.timeBoundIn_timed (twirlCost : ℕ → ℕ) (n : ℕ) (B : InstrBasis (Reg n))
    (hB : B.mem (twirlCode n)) :
    (simP.timed twirlCost n).TimeBoundIn B
      (fun p => ProgE.OpsIn B.cmem p ∧
        ProgE.Bound B.cweight p (twirlCost n + (2 + B.weight (twirlCode n))) fun _ => True)
      (2 * (twirlCost n + (2 + B.weight (twirlCode n))))
      (2 * (twirlCost n + (2 + B.weight (twirlCode n)))) :=
  QPartyProg.loopQSim.timeBoundIn_timed trivial fun s _ => by
    have h := simBody_boundIn n B hB s
    refine ⟨⟨trivial, fun _ => (ProgE.opsIn_mapOp _ _ _).2 h.1⟩,
      ⟨Nat.le_add_right _ _, fun _ => ?_⟩⟩
    change ProgE.Bound B.cweight (ProgE.costed (simBody n s))
      (twirlCost n + (2 + B.weight (twirlCode n)) - twirlCost n) fun _ => True
    rw [Nat.add_sub_cancel_left]
    exact (ProgE.bound_mapOp _ _ _ _ _).2 h.2

end CatCrypt.Crypto.Party.Protocols.QOTP.Reactive
