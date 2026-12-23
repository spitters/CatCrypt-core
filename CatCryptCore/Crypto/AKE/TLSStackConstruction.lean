/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSStack
public import CatCryptCore.Crypto.AKE.TLSConstruction
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# TLS 1.3 with the record layer as a construction

The statement of `TLSStack.tls_stack_realizes_FSC` in the form of
`CatCryptCore.Crypto.UCConstruction`: the TLS 1.3 handshake followed by the record layer
constructs the unilaterally authenticated secure channel `F_SCImp` behind the simulator
`tlsChanSim`. Its assumptions are unforgeability of the server signatures, gap Diffie–Hellman,
pseudorandomness of the traffic-key derivation and CCA security of the record AEAD. The demand
has the reductions of the handshake at the environment reduced through the record layer, as in
`TLSConstruction.tlsDemand`, and, for each key below the number of activations of the
environment reduced through the simulator, the PRG reduction, the two AEAD reductions and the
probability that the key is read twice.

## Main definitions

* `TLSStackHard`, `tlsStackAssumption`: the four assumptions of the stack.
* `tlsStackDemand`: the demand of the stack.
* `tls_stack_construction`: the stack constructs `F_SCImp` behind `tlsChanSim`.

## Main results

* `tlsStackDemand_bound`: the bound of the demand is `tlsStackBound`.

Search words: TLS 1.3, record layer, secure channel, construction, demand, EUF-CMA, gap
Diffie–Hellman, PRG, AEAD, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSStackConstruction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareSigned (tlsSigBound)
open CatCrypt.Crypto.AKE.TLSSquareGDH
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef)
open CatCrypt.Crypto.AKE.TLSStack CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- The names of the assumptions of TLS 1.3 with the record layer. -/
inductive TLSStackHard where
  /-- Unforgeability of the server signatures. -/
  | eufcma
  /-- Gap Diffie–Hellman in the group of the key shares. -/
  | gapDH
  /-- Pseudorandomness of the derivation of the write keys and IVs. -/
  | prg
  /-- CCA security of the record AEAD. -/
  | aead

/-- The assumptions of TLS 1.3 with the record layer: EUF-CMA of the signature scheme `Sg`, gap
Diffie–Hellman in `G`, the PRG property of the traffic-key derivation `tkPRG tk`, and CCA
security of the AEAD `D`; the adversaries other than the forgers are lifted to the universe of
the forgers. -/
noncomputable def tlsStackAssumption (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) :
    TLSStackHard → Assumption.{1}
  | .eufcma => ⟨EUFCMAAdversary Tr VK SK Sig, eufcmaAdvantage Sg.toSigScheme⟩
  | .gapDH => ⟨ULift.{1} (GapDH_Adversary W), fun B => GapDH_Advantage (gapDHDef G) B.down⟩
  | .prg => ⟨ULift.{1} (PRG_Adversary ((Kt × N) × (Kt × N))),
      fun B => PRG_Advantage (tkPRG tk) B.down⟩
  | .aead => ⟨ULift.{1} (AEAD_CCA_Adversary Pt Ct (N × Hd)),
      fun B => AEAD_CCA_Advantage D B.down⟩

/-- The environment of the handshake: the environment `Z` of the stack reduced through the
record layer. -/
noncomputable def stackEnvK (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) :=
  (Hybrid.seqCtxR (E := TOEv W Tr Sig Sec) (keyLayer (recRealView D tk nce hd L Sch))
    (keyLayer_noFail fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2)).reduceEnv Z

/-- The environment of the key hybrid: the environment `Z` of the stack reduced through the
simulator `tlsSimProt` over the channel. -/
noncomputable def stackEnvS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) :=
  (simSCOver (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd).reduceEnv (.inr .idle) Z

open Classical in
/-- **The demand of TLS 1.3 with the record layer** for the finite set of servers `P` at the
environment `Z`. At the environment `Zk` reduced through the record layer, the challenges of
`TLSConstruction.tlsDemand`: one forger for each server of `P` (the statistical term `∞` when
the oracle reduction names a server outside `P`), one gap Diffie–Hellman reduction for each
activation and the collision term. At the environment `Zs` reduced through the simulator, for
each key `i` below its number of activations: the PRG reduction and the two AEAD reductions of
the record hop at the single-stage distinguisher of `hopRedImp i Zs`, and the probability that
the key `i` is read twice. -/
noncomputable def tlsStackDemand (P : Finset PartyId) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    Demand (tlsStackAssumption G Sg D tk) (TOEv W Tr Sig Sec)
      (HOut V ⊕ TOut W VK SK Sig Sec) := fun c =>
  let realV := recRealView D tk nce hd L Sch
  let idealV := recIdealView (Pt := Pt) (Ct := Ct) L Sch
  let Zk := stackEnvK D tk nce hd L Sch c.2
  let Zs := stackEnvS G Sg trs c.2
  let B := (OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk
  (if TLSSquareSigned.SrvNamesIn P B then
      P.val.map fun p =>
        .prim .eufcma (toEUFAdversary (TLSSquareSigned.tlsForgeRed (tlsDHAlg G Sg trs) p B))
    else {.stat ⊤}) +
  (Multiset.range Zk.input.rounds).map (fun i => .prim .gapDH ⟨tlsGdhRed G Sg trs i B⟩) +
  {.stat (tlsCollBound S Zk.input.rounds)} +
  (Multiset.range Zs.input.rounds).bind fun i =>
    let Adist := cdUnitDist
      (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i Zs)
    {.prim .prg ⟨recPrgRed D nce hd L Sch Adist⟩,
      .prim .aead ⟨recAeadRed D nce hd L Sch .c2s Adist⟩,
      .prim .aead ⟨recAeadRed D nce hd L Sch .s2c Adist⟩,
      .stat (prBad (hybImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i)
        (reuse i) Zs)}

/-- The bound of the demand of the stack is the bound `tlsStackBound` of
`tls_stack_realizes_FSC`. -/
theorem tlsStackDemand_bound (P : Finset PartyId) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) :
    (tlsStackDemand G Sg trs P D tk nce hd L Sch).bound ζ Z =
      tlsStackBound G Sg trs P D tk nce hd L Sch ζ Z := by
  delta Demand.bound tlsStackDemand stackEnvK stackEnvS
  simp only [tlsStackBound, tlsSigBound, tlsGdhBound, recBound,
    Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Challenge.err_stat, Multiset.map_bind, Multiset.sum_bind, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons]
  congr 2
  · congr 1
    · split
      · rw [Multiset.map_map]
        rfl
      · simp
    · rw [Multiset.map_map]
      rfl
  · simp only [add_assoc]
    rfl

/-- **TLS 1.3 followed by the record layer constructs the unilaterally authenticated secure
channel** (UC). Ideal functionality: `F_SCImp srvImp (recRealView D tk nce hd L Sch)
(recIdealView L Sch)`. Real world: the handshake `tlsRealOf (tlsDHAlg G Sg trs)` followed by
the record layer, for injective transcript operations and a nonce function injective below `L`
at every IV. Simulator: `tlsChanSim (tlsDHAlg G Sg trs)`. Demand:
`tlsStackDemand G Sg trs P D tk nce hd L Sch`, for every finite set of servers `P`. -/
construction tls_stack_construction (hT : TrInj trs) (P : Finset PartyId)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    (tlsRealOf (tlsDHAlg G Sg trs)).seq (keyLayer (recRealView D tk nce hd L Sch)) realizes
    F_SCImp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch)
    behind tlsChanSim (tlsDHAlg G Sg trs)
    under tlsStackAssumption G Sg D tk demands tlsStackDemand G Sg trs P D tk nce hd L Sch :=
  (funext₂ (tlsStackDemand_bound G Sg trs P D tk nce hd L Sch)).symm ▸
    tls_stack_realizes_FSC G Sg trs hT P D tk nce hd L hn Sch

/-! ## The demand -/

/--
info: demand of tls_stack_construction at the environment Z:
assumptions:
  tlsStackAssumption G Sg D tk TLSStackHard.eufcma
    reduction: toEUFAdversary
  (TLSSquareSigned.tlsForgeRed (tlsDHAlg G Sg trs) p (OProt.oracle.reduction (stackEnvK D tk nce hd L Sch Z)))
    if: TLSSquareSigned.SrvNamesIn P (OProt.oracle.reduction (stackEnvK D tk nce hd L Sch Z))
    for each: p ∈ P.val
  tlsStackAssumption G Sg D tk TLSStackHard.gapDH
    reduction: { down := tlsGdhRed G Sg trs i (OProt.oracle.reduction (stackEnvK D tk nce hd L Sch Z)) }
    for each: i ∈ Multiset.range (stackEnvK D tk nce hd L Sch Z).input.rounds
  tlsStackAssumption G Sg D tk TLSStackHard.prg
    reduction: {
  down :=
    recPrgRed D nce hd L Sch
      (cdUnitDist
        (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp (recRealView D tk nce hd L Sch) (fun x ↦ recIdealView L Sch) i
          (stackEnvS G Sg trs Z))) }
    for each: i ∈ Multiset.range (stackEnvS G Sg trs Z).input.rounds
  tlsStackAssumption G Sg D tk TLSStackHard.aead
    reduction: {
  down :=
    recAeadRed D nce hd L Sch Dir.c2s
      (cdUnitDist
        (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp (recRealView D tk nce hd L Sch) (fun x ↦ recIdealView L Sch) i
          (stackEnvS G Sg trs Z))) }
    for each: i ∈ Multiset.range (stackEnvS G Sg trs Z).input.rounds
  tlsStackAssumption G Sg D tk TLSStackHard.aead
    reduction: {
  down :=
    recAeadRed D nce hd L Sch Dir.s2c
      (cdUnitDist
        (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp (recRealView D tk nce hd L Sch) (fun x ↦ recIdealView L Sch) i
          (stackEnvS G Sg trs Z))) }
    for each: i ∈ Multiset.range (stackEnvS G Sg trs Z).input.rounds
statistical terms:
  ∞
    unless: TLSSquareSigned.SrvNamesIn P (OProt.oracle.reduction (stackEnvK D tk nce hd L Sch Z))
  tlsCollBound S (stackEnvK D tk nce hd L Sch Z).input.rounds
  prBad (hybImp (KeySplit.trivial (TKey Sec)) srvImp (recRealView D tk nce hd L Sch) (fun x ↦ recIdealView L Sch) i)
  (reuse i) (stackEnvS G Sg trs Z)
    for each: i ∈ Multiset.range (stackEnvS G Sg trs Z).input.rounds
-/
#guard_msgs in
#demands tls_stack_construction

end CatCrypt.Crypto.AKE.TLSStackConstruction
