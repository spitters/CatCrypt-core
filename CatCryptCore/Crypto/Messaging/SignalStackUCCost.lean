/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCCostSys
public import CatCryptCore.Crypto.Messaging.SignalStackUCTimed
public import CatCryptCore.Crypto.Messaging.SignalStackPQXDHTimed

/-!
# The Signal stack realizes `F_SC` behind a costed simulator

The realization `signal_stack_realizes_FSC` of `SignalStackUC.lean` together with the graded
time `scSim.timeBoundGraded_timed` of `SignalStackUCTimed.lean` is an instance of
`RealizesSimC` of `UCCostSys.lean`: the costed simulator `scSim.timed` at the costed X3DH
simulator erases to `scSim G`, and its graded time bound is a potential time bound with the
import `1` of every message, the constants of the graded bound, and no import created.

## Main results

* `signal_stack_realizesC`: the Signal stack realizes `F_SC` behind `scSim G` with the bound
  `signalBound` and a costed simulator whose `i`-th activation costs at most
  `200 + 20 tc + 20 te + 20 tf + 4 + tr + tp + 40 i`.
* `pqxdh_stack_realizesC`: the PQXDH Signal stack realizes `F_SC` behind
  `chanSim (simProt P G) pqFwd` with the bound `pqxdhStackBound` and a costed simulator whose
  `i`-th activation costs at most `100 + 20 tc + 8 te + 3 tf + tk + tec + tenc + tdc + 4 + tr + tp
  + 40 i`.

Each statement keeps as a hypothesis `hb` the bounded families of continuation times
(`TimeBdd`) of the costed simulator. Nothing imports this module.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackUC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.PAKE.DHExtract
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.Assumptions CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent.FAKE CatCrypt.Crypto.AKE.X3DHSquareGDH

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)
variable {Sc Msg Key Sa M Ct : Type} [SampleableType M] [SampleableType Ct]

/-- **The Signal stack realizes `F_SC` behind a costed simulator.** The realization of
`signal_stack_realizes_FSC` with the bound `signalBound`, and the costed form of `scSim G` at
the costed X3DH simulator, with the costs of `coe`, of the exponentiation and of `toFun` at
most `tc`, `te`, `tf` and the costs of the reset and the phase at most `tr`, `tp`: a
potential time bound with the import `1` of every message, the constants
`200 + 20 tc + 20 te + 20 tf + 4 + tr + tp` and `40`, and no import created. The hypothesis
`hb` states that the step trees of the costed simulator have bounded families of continuation
times. -/
theorem signal_stack_realizesC (P : Finset PartyId) {C : CKADef Sc Msg Key}
    (hC : CKAPureNF C) (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa))
    (D : AEADDef M Ct) (msgs : List (List (M × M)))
    (coeCost : S ≃ W → S → ℕ) (expCost : W → S → ℕ) (toFunCost : S → ℕ) {tc te tf : ℕ}
    (hc : ∀ a b, coeCost a b ≤ tc) (he : ∀ a b, expCost a b ≤ te)
    (hf : ∀ a, toFunCost a ≤ tf) (resetCost phaseCost : SimSt S W K → ℕ) {tr tp : ℕ}
    (hr : ∀ s, resetCost s ≤ tr) (hp : ∀ s, phaseCost s ≤ tp)
    (hb : (scSim.timed (V := SMView Msg Ct) G resetCost phaseCost
        (simProt.timed (K := K) G DFunLike.coe coeCost expCost toFunCost).start
        (simProt.timed G DFunLike.coe coeCost expCost toFunCost).startCost).TimeBdd) :
    RealizesSimC ((x3dhReal (K := K) G).seq (smLayer (smRealAt C R Gp D msgs)))
      (F_SC (smRealAt C R Gp D msgs) (sm_ideal C msgs)) (scSim G)
      (signalBound G P C R Gp D msgs hC) 1 1 0 0
      (200 + 20 * tc + 20 * te + 20 * tf + 4 + tr + tp) 40 0 := by
  refine ⟨signal_stack_realizes_FSC G P hC R Gp D msgs, _,
    scSim.erase_timed G resetCost phaseCost
      (simProt.timed (K := K) G DFunLike.coe coeCost expCost toFunCost).start
      (simProt.timed G DFunLike.coe coeCost expCost toFunCost).startCost ?_, ?_⟩
  · obtain ⟨_, _, _, h⟩ := simProt.erase_timed (K := K) G coeCost expCost toFunCost
    intro s e
    rw [h]
  · exact (scSim.timeBoundGraded_timed G coeCost expCost toFunCost hc he hf resetCost phaseCost
    hr hp hb).timeBoundPot

end CatCrypt.Crypto.Messaging.SignalStackUC

namespace CatCrypt.Crypto.Messaging.SignalStackPQXDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.AKE.PQXDHSquare
open CatCrypt.Crypto.KEM.Games (Scheme)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

variable {S W K PK SK SS C V : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- **The PQXDH Signal stack realizes `F_SC` behind a costed simulator.** The realization of
`pqxdh_stack_realizes_FSC` with the bound `pqxdhStackBound`, and the costed form of
`chanSim (simProt P G) pqFwd` at the costed PQXDH simulator over the operations `kemOps P`,
whose costed key generation and encapsulation erase to those of `P`: with the costs of `coe`,
of the exponentiation, of `toFun`, of key generation, of encapsulation (tree and companion) and of
decapsulation at most `tc`, `te`, `tf`, `tk`, `tenc`, `tec`, `tdc`, and the costs of the
reset and the phase at most `tr`, `tp`, a potential time bound with the import `1` of every
message, the constants `100 + 20 tc + 8 te + 3 tf + tk + tec + tenc + tdc + 4 + tr + tp` and
`40`, and no import created. The hypothesis `hb` states that the step trees of the costed
simulator have bounded families of continuation times. -/
theorem pqxdh_stack_realizesC (N : Finset PartyId) (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV)
    (coeCost : S ≃ W → S → ℕ) (decapsCost : SK → C → ℕ) (keygen : SPTree.Timed (PK × SK))
    (encaps : PK → SPTree.Timed (SS × C)) (encapsCost : PK → ℕ) (expCost : W → S → ℕ)
    (toFunCost : S → ℕ) (hkgE : keygen.erase.compile = (kemOps P).keygen)
    (hencE : ∀ pk, (encaps pk).erase.compile = (kemOps P).encaps pk)
    {tc te tf tk tenc tec tdc : ℕ} (hc : ∀ a b, coeCost a b ≤ tc)
    (he : ∀ a b, expCost a b ≤ te) (hf : ∀ a, toFunCost a ≤ tf) (hkg : keygen.time ≤ tk)
    (henc : ∀ pk, (encaps pk).time ≤ tenc) (hec : ∀ pk, encapsCost pk ≤ tec)
    (hdc : ∀ a b, decapsCost a b ≤ tdc)
    (resetCost phaseCost : SimSt S W K PK SK SS C → ℕ) {tr tp : ℕ} (hr : ∀ s, resetCost s ≤ tr)
    (hp : ∀ s, phaseCost s ≤ tp)
    (hb : (chanSim.timed (V := V) (simProtK (K := K) (kemOps P) G) pqFwd resetCost phaseCost
        (simProtK.timed (kemOps P) G DFunLike.coe coeCost (kemOps P).decaps decapsCost keygen
          encaps encapsCost expCost toFunCost).start
        (simProtK.timed (kemOps P) G DFunLike.coe coeCost (kemOps P).decaps decapsCost keygen
          encaps encapsCost expCost toFunCost).startCost).TimeBdd) :
    RealizesSimC ((pqxdhReal (K := K) P G).seq (keyLayer realV)) (F_SC realV idealV)
      (chanSim (simProt P G) pqFwd) (pqxdhStackBound P G N realV idealV hR) 1 1 0 0
      (100 + 20 * tc + 8 * te + 3 * tf + tk + tec + tenc + tdc + 4 + tr + tp) 40 0 := by
  refine ⟨pqxdh_stack_realizes_FSC P G N realV idealV hR hI, _,
    chanSim.erase_timed (simProtK (K := K) (kemOps P) G) pqFwd resetCost phaseCost
      (simProtK.timed (kemOps P) G DFunLike.coe coeCost (kemOps P).decaps decapsCost keygen
        encaps encapsCost expCost toFunCost).start
      (simProtK.timed (kemOps P) G DFunLike.coe coeCost (kemOps P).decaps decapsCost keygen
        encaps encapsCost expCost toFunCost).startCost ?_, ?_⟩
  · obtain ⟨_, _, _, h⟩ := simProtK.erase_timed (K := K) (kemOps P) G coeCost decapsCost keygen
      encaps encapsCost expCost toFunCost hkgE hencE
    intro s e
    rw [h]
  · exact (pqChanSim.timeBoundGraded_timed (kemOps P) G DFunLike.coe coeCost (kemOps P).decaps
      decapsCost keygen encaps encapsCost expCost toFunCost hc he hf hkg henc hec hdc resetCost
      phaseCost hr hp hb).timeBoundPot

end CatCrypt.Crypto.Messaging.SignalStackPQXDH
