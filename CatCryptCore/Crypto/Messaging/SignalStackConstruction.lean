/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackUC
public import CatCryptCore.Crypto.AKE.X3DHConstruction
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# The Signal stack as a construction

The statement of `SignalStackUC.signal_stack_realizes_FSC` in the form of
`CatCryptCore.Crypto.UCConstruction`: X3DH followed by the double ratchet layer constructs the
transcript functionality `F_SC` behind the simulator `scSim`. Its assumptions are gap
Diffie–Hellman and the secure-messaging advantage of the ratchet. The demand has the gap
Diffie–Hellman reductions of the X3DH square at the environment reduced through the ratchet layer,
and, for each key of the run of the environment reduced through the simulator, one reduction to
the secure-messaging game and the statistical term of the probability that the key is read twice.

## Main definitions

* `SignalHard`, `signalAssumption`: the two assumptions of the stack.
* `signalDemand`: the demand of the stack.
* `signal_stack_construction`: the stack constructs `F_SC` behind `scSim`.

## Main results

* `signalDemand_bound`: the bound of the demand is `signalBound`.

Search words: Signal, X3DH, double ratchet, construction, demand, gap Diffie–Hellman, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackConstruction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.PAKE.DHExtract
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)
variable {Sc Msg Key Sa M Ct : Type} [SampleableType M] [SampleableType Ct]

/-- The names of the assumptions of the Signal stack. -/
inductive SignalHard where
  /-- Gap Diffie–Hellman in the group of X3DH. -/
  | gapDH
  /-- The secure-messaging advantage of the double ratchet. -/
  | sm

/-- The assumptions of the Signal stack: gap Diffie–Hellman in the group `G`, and the
secure-messaging advantage of the double ratchet of the CKA `C`, the root generator `R`, the
chain generator `Gp` and the AEAD `D` on the messages `msgs`. -/
noncomputable def signalAssumption (C : CKADef Sc Msg Key) (R : PRGDef (K × Key) (K × Sa))
    (Gp : PRGDef Sa (M × Sa)) (D : AEADDef M Ct) (msgs : List (List (M × M))) :
    SignalHard → Assumption
  | .gapDH => ⟨GapDH_Adversary W, GapDH_Advantage (gapDHDef G)⟩
  | .sm => ⟨SMView Msg Ct → SPComp Bool, SM_Advantage C R Gp D msgs⟩

open Classical in
/-- **The demand of the Signal stack** for the finite set of parties `P`. At the environment
reduced through the ratchet layer, whose oracle reduction is `B`: the gap Diffie–Hellman
reduction `gdhRed G a b B` for each pair `(a, b)` of `P` when `B` names only parties of `P`, and
the statistical term `∞` otherwise. At the environment `Z'` reduced through the simulator, for
each key `i` below the number of activations of `Z'`: the secure-messaging reduction
`hopRed i Z'` and the statistical term of the probability that the key `i` is read twice. -/
noncomputable def signalDemand (P : Finset PartyId) (C : CKADef Sc Msg Key)
    (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa)) (D : AEADDef M Ct)
    (msgs : List (List (M × M))) (hC : CKAPureNF C) :
    Demand (signalAssumption G C R Gp D msgs) (OEv W) (HOut (SMView Msg Ct) ⊕ ROut S W K) :=
  fun c =>
  let B := (OProt.oracle (Q := OEv W) (A := OOut S W K)).reduction
      ((Hybrid.seqCtxR (E := OEv W) (smLayer (smRealAt C R Gp D msgs))
        (smLayer_noFail fun k => (smRealAt_pureNF hC R Gp D msgs k).2)).reduceEnv c.2)
  let Z' := (simSC (V := SMView Msg Ct) G).reduceEnv (.inr .idle) c.2
  (if NamesIn P B then (P ×ˢ P).val.map fun ab => .prim .gapDH (gdhRed G ab.1 ab.2 B)
    else {.stat ⊤}) +
  (Multiset.range Z'.input.rounds).map
    (fun i => .prim .sm (hopRed (smRealAt C R Gp D msgs) (sm_ideal C msgs) i Z')) +
  (Multiset.range Z'.input.rounds).map
    (fun i => .stat (prBad (hyb (smRealAt C R Gp D msgs) (sm_ideal C msgs) i) (reuse i) Z'))

/-- The bound of the demand of the Signal stack is `signalBound`. -/
theorem signalDemand_bound (P : Finset PartyId) (C : CKADef Sc Msg Key)
    (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa)) (D : AEADDef M Ct)
    (msgs : List (List (M × M))) (hC : CKAPureNF C) (ζ : Type)
    (Z : Env (Strat ζ (OEv W) (HOut (SMView Msg Ct) ⊕ ROut S W K)) ζ) :
    (signalDemand G P C R Gp D msgs hC).bound ζ Z = signalBound G P C R Gp D msgs hC ζ Z := by
  simp only [Demand.bound, signalDemand, signalBound, gdhBound, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Finset.sum_add_distrib, add_assoc]
  congr 1
  · split
    · rw [Multiset.map_map, ← Finset.sum_product']
      rfl
    · simp

omit [Fintype K] [Nonempty K] in
/-- **The Signal stack constructs the transcript functionality `F_SC`**, for a CKA
that neither touches the heap nor fails. Ideal functionality:
`F_SC (smRealAt C R Gp D msgs) (sm_ideal C msgs)`. Real world: the X3DH protocol `x3dhReal G`
followed by the double ratchet layer `smLayer (smRealAt C R Gp D msgs)`. Simulator: `scSim G`.
Demand: `signalDemand G P C R Gp D msgs hC`, for every finite set of parties `P`. -/
construction signal_stack_construction (P : Finset PartyId) {C : CKADef Sc Msg Key}
    (hC : CKAPureNF C) (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa))
    (D : AEADDef M Ct) (msgs : List (List (M × M))) :
    (x3dhReal (K := K) G).seq (smLayer (smRealAt C R Gp D msgs)) realizes
    F_SC (smRealAt C R Gp D msgs) (sm_ideal C msgs) behind scSim G
    under signalAssumption G C R Gp D msgs demands signalDemand G P C R Gp D msgs hC :=
  (funext₂ (signalDemand_bound G P C R Gp D msgs hC)).symm ▸
    signal_stack_realizes_FSC G P hC R Gp D msgs

/-! ## The demand -/

/--
info: demand of signal_stack_construction at the environment Z:
assumptions:
  signalAssumption G C R Gp D msgs SignalHard.gapDH
    reduction: gdhRed G ab.1 ab.2
  (OProt.oracle.reduction ((Hybrid.seqCtxR (smLayer (smRealAt C R Gp D msgs)) ⋯).reduceEnv Z))
    if: NamesIn P (OProt.oracle.reduction ((Hybrid.seqCtxR (smLayer (smRealAt C R Gp D msgs)) ⋯).reduceEnv Z))
    for each: ab ∈ (P ×ˢ P).val
  signalAssumption G C R Gp D msgs SignalHard.sm
    reduction: hopRed (smRealAt C R Gp D msgs) (sm_ideal C msgs) i ((simSC G).reduceEnv (Sum.inr AEv.idle) Z)
    for each: i ∈ Multiset.range ((simSC G).reduceEnv (Sum.inr AEv.idle) Z).input.rounds
statistical terms:
  ∞
    unless: NamesIn P (OProt.oracle.reduction ((Hybrid.seqCtxR (smLayer (smRealAt C R Gp D msgs)) ⋯).reduceEnv Z))
  prBad (hyb (smRealAt C R Gp D msgs) (sm_ideal C msgs) i) (reuse i) ((simSC G).reduceEnv (Sum.inr AEv.idle) Z)
    for each: i ∈ Multiset.range ((simSC G).reduceEnv (Sum.inr AEv.idle) Z).input.rounds
-/
#guard_msgs in
#demands signal_stack_construction

end CatCrypt.Crypto.Messaging.SignalStackConstruction
