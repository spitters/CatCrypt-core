/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowState
public import CatCryptCore.Squirrel.FlowTable
public import CatCryptCore.Squirrel.FlowPhaseIndist
public import CatCryptCore.Squirrel.FlowParty

/-!
# The computational readings of a flow description are indistinguishable

A flow description with cells, tables and phases `P : FlowDescP N F A` has six computational
readings as systems over the events `SqEv F A` and the outputs `SqOut F`: the protocol with
cells, tables and phases `P.toSqSP`, the protocol with cells and tables `P.T.toSqST`, the
protocol with cells `P.T.D.toSqS`, the embedding `P.T.D.toSq.toS` of the Squirrel protocol into
the protocols with cells, the Squirrel protocol `P.T.D.toSq` and the system of the role session
programs `P.T.D.partySys`. The five edge theorems relate neighbouring readings at distance `0`,
each under its own condition. Under the conjunction of the five conditions every reading is trace
equivalent to the Squirrel protocol, and so every two readings realize each other at distance `0`.

## Main definitions

* `FlowReading` — the names of the six computational readings.
* `FlowDescP.reading` — the reading of a description of each name, as a system with its state
  type.

## Main results

* `FlowDescP.traceEq_readings_toSq` — under the five conditions every reading is trace
  equivalent to the Squirrel protocol `P.T.D.toSq.sys`.
* `FlowDescP.indist_readings` — **the hub**: under the five conditions every two readings
  realize each other at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- The names of the six computational readings of a flow description with cells, tables and
phases. -/
inductive FlowReading
  /-- The protocol with cells, tables and phases `FlowDescP.toSqSP`. -/
  | sqSP
  /-- The protocol with cells and tables `FlowDescT.toSqST` of the table part. -/
  | sqST
  /-- The protocol with cells `FlowDesc.toSqS` of the flow. -/
  | sqS
  /-- The embedding `(FlowDesc.toSq D).toS` of the Squirrel protocol into protocols with cells. -/
  | toS
  /-- The Squirrel protocol `FlowDesc.toSq` of the flow. -/
  | sq
  /-- The system of the role session programs `FlowDesc.partySys` of the flow. -/
  | party
  deriving DecidableEq

namespace FlowDescP

variable (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)]

/-- The six computational readings of a flow description with cells, tables and phases, each with
its state type: `toSqSP`, `toSqST` of the table part, `toSqS` of the flow, the embedding
`toSq.toS`, the Squirrel protocol `toSq` and the party system `partySys`. -/
noncomputable def reading : FlowReading → Σ τ : Type, Sys τ (SqEv F A) (SqOut F)
  | .sqSP => ⟨_, P.toSqSP.sysS⟩
  | .sqST => ⟨_, P.T.toSqST.sysS⟩
  | .sqS => ⟨_, P.T.D.toSqS.sysS⟩
  | .toS => ⟨_, P.T.D.toSq.toS.sysS⟩
  | .sq => ⟨_, P.T.D.toSq.sys⟩
  | .party => ⟨_, P.T.D.partySys⟩

variable {P}

/-- Under the conditions of the five edges, every reading of a description is trace equivalent to
its Squirrel protocol `P.T.D.toSq.sys`. -/
theorem traceEq_readings_toSq (hP : P.Phase0Only) (hT : P.T.NoTbl) (hK : P.T.NoKeep)
    (hD : P.T.D.SqOK) (hS : P.T.D.SuccBij) :
    ∀ r, Sys.TraceEq (P.reading r).2 P.T.D.toSq.sys := by
  have e₁ := Sys.traceEq_iff_realizes_zero.mpr (P.indist_toSqSP_toSqST hP).1
  have e₂ := Sys.traceEq_iff_realizes_zero.mpr (P.T.indist_toSqST_toSqS hT hK).1
  have e₃ := Sys.traceEq_iff_realizes_zero.mpr (P.T.D.indist_toSqS hD).1
  have e₄ := Sys.traceEq_iff_realizes_zero.mpr (P.T.D.indist_toS_toSqS hD).1
  have e₆ := P.T.D.partySys_traceEq hS
  intro r
  cases r
  · exact e₁.trans (e₂.trans e₃)
  · exact e₂.trans e₃
  · exact e₃
  · exact e₄.trans e₃
  · exact Sys.TraceEq.refl _
  · exact e₆

/-- **The hub of the computational readings.** On a description whose blocks all have phase 0
and none of which is a switch block, with no `insert`, no `get` and no recorded term, which reads
no earlier input and whose every block of every session has exactly one success action instance,
every two of the readings `toSqSP`, `toSqST`, `toSqS`, `toSq.toS`, `toSq` and `partySys`
realize each other at distance `0`. -/
theorem indist_readings (hP : P.Phase0Only) (hT : P.T.NoTbl) (hK : P.T.NoKeep)
    (hD : P.T.D.SqOK) (hS : P.T.D.SuccBij) :
    ∀ r s, Indist (P.reading r).2 (P.reading s).2 (fun _ _ => 0) := fun r s =>
  Sys.traceEq_iff_realizes_zero.mp
    ((traceEq_readings_toSq hP hT hK hD hS r).trans (traceEq_readings_toSq hP hT hK hD hS s).symm)

example (hP : P.Phase0Only) (hT : P.T.NoTbl) (hK : P.T.NoKeep) (hD : P.T.D.SqOK)
    (hS : P.T.D.SuccBij) : Indist P.toSqSP.sysS P.T.D.partySys (fun _ _ => 0) :=
  indist_readings hP hT hK hD hS .sqSP .party

end FlowDescP

end CatCrypt.Crypto.SquirrelLogic
