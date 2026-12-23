/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.AKE.RecordView
public import CatCryptCore.Crypto.UCSimulatorCostGraded
public import CatCryptCore.Crypto.Messaging.SignalStackUCTimed
import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveSimulator

/-!
# TLS 1.3 with the record layer realizes the unilaterally authenticated secure channel

The real world is the TLS 1.3 handshake over a prime-order group (`tlsRealOf (tlsDHAlg G Sg
trs)`, signed ephemeral Diffie–Hellman with key confirmation) followed by the record layer
`keyLayer (recRealView D tk nce hd L Sch)`, which runs the record schedule `Sch` under the
traffic keys derived from the session key of every `getKey` answer. The ideal functionality is
`F_SCImp srvImp realV idealV`: the secure channel whose completed sessions show the ideal record
view `recIdealView L Sch` (uniform ciphertexts) and on which the adversary may impersonate the
unauthenticated client to a server session. The simulator `tlsChanSim` is the TLS simulator
`tlsSimProt` with its decisions read over the channel (`chanSim`).

The bound `tlsStackBound` is a sum of advantages of named reductions: the EUF-CMA bound of the
handshake signatures, the gap Diffie–Hellman bound and the share-collision bound of the
handshake, and, for every key the run creates, the PRG and AEAD advantages of the record
reductions at the single-stage distinguisher of the hybrid reduction `hopRedImp`, plus the
probability that the key is read twice.

## Main results

* `tlsStackBound`: the bound.
* `tls_stack_realizes_FSC`: the realization.
* `cdAdvantage_unit_eq`: the two-stage advantage at the trivial datum is a single-stage
  advantage.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSStack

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
open CatCrypt.Crypto.AKE.X3DHSquare (FEv)
open CatCrypt.Crypto.PAKE.CPaceSquare (pureNF_sample)
open PubView (eqView)
open scoped ENNReal

/-! ## The two-stage game at the trivial datum -/

section CD

variable {σ V : Type}

/-- **The single-stage distinguisher of a two-stage adversary at the trivial datum**: on the
view `v`, it runs the first stage of `A` and guesses from its state and `v`. -/
noncomputable def cdUnitDist (A : CDAdv σ Unit V) (v : V) : SPComp Bool :=
  SPComp.bind A.pre fun p => A.guess p.1 v

/-- For views that do not touch the heap, the two-stage advantage of `A` at the trivial datum is
the advantage of its single-stage distinguisher `cdUnitDist A`. -/
theorem cdAdvantage_unit_eq (A : CDAdv σ Unit V) (real ideal : Unit → SPComp V)
    (hr : SPComp.IsPure (real ())) (hi : SPComp.IsPure (ideal ())) :
    A.advantage real ideal = AdvantageA (real ()) (ideal ()) (cdUnitDist A) := by
  unfold CDAdv.advantage CDAdv.game AdvantageA cdUnitDist
  advantage_eq_nf

end CD

/-! ## The stack -/

section Stack

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- **The TLS simulator over the secure channel**: the TLS simulator `tlsSimProt A` with its
decisions read over the channel (`chanSim` at the data `tlsFwd`); it forwards the output of
the channel on its honest port when `tlsSimProt A` forwards that of `F_AKEImp`. -/
noncomputable def tlsChanSim (A : TLSAlg S W Tr VK SK Sig Sec) :
    Simulator (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec) (FEv (TKey Sec))
      (HOut V ⊕ AOut) ((scHonView (V := V)).sum (eqView (E := TEv W Tr Sig Sec)
        (O := TOut W VK SK Sig Sec))) scSubView :=
  chanSim (tlsSimProt A) tlsFwd

variable (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **The bound of the TLS stack** at an environment `Z`: at the environment `Zk` reduced
through the record layer, the EUF-CMA bound `tlsSigBound`, the gap Diffie–Hellman bound
`tlsGdhBound` and the collision bound `tlsCollBound` of the handshake; at the environment `Zs`
reduced through the simulator, over the keys `i` below the number of activations of `Zs`, the
record bound `recBound` (PRG and AEAD advantages of the record reductions) at the single-stage
distinguisher of the hybrid reduction `hopRedImp i Zs`, plus the probability that the key `i` is
read twice. -/
noncomputable def tlsStackBound (P : Finset PartyId) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  let realV := recRealView D tk nce hd L Sch
  let idealV := recIdealView (Pt := Pt) (Ct := Ct) L Sch
  let Zk := (Hybrid.seqCtxR (E := TOEv W Tr Sig Sec) (keyLayer realV)
    (keyLayer_noFail fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2)).reduceEnv Z
  let Zs := (simSCOver (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd).reduceEnv
    (.inr .idle) Z
  tlsSigBound (tlsDHAlg G Sg trs) P
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk) +
    tlsGdhBound G Sg trs Zk.input.rounds
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk) +
    tlsCollBound S Zk.input.rounds +
    ∑ i ∈ Finset.range Zs.input.rounds,
      (recBound D tk nce hd L Sch (cdUnitDist
          (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i Zs)) +
        prBad (hybImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i)
          (reuse i) Zs)

/-- **TLS 1.3 followed by the record layer realizes the unilaterally authenticated secure
channel** (UC).

*Ideal functionality.* `F_SCImp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch)`:
the multi-session secure channel with the adversary port of `F_AKEImp … srvImp` with unlinked
delivery, on which `impersonate` compromises a fresh server session (the client is
unauthenticated); its honest port opens sessions and, on `getKey`, outputs the ideal record view
(uniform ciphertexts, a reader accepting exactly the ciphertext sent at its position) for a
completed session and the real record view under the adversary key for an exposed or
impersonated session.

*Real world.* The TLS 1.3 handshake `tlsRealOf (tlsDHAlg G Sg trs)` over the group `G` with the
signature scheme `Sg`, followed by the record layer, which runs the schedule `Sch` under the
write keys and IVs `tk` of the application traffic secrets of every session key.

*Simulator.* `tlsChanSim`: the TLS simulator `tlsSimProt`, which keeps a copy of the real state
and calls `newKey` or `impersonate` on the functionality, with its decisions read over the
channel.

*Bound.* For injective transcript operations, a nonce function injective below `L` at every IV,
every finite set of servers `P` and every environment `Z`, the distance is at most
`tlsStackBound`: the EUF-CMA, gap Diffie–Hellman and collision bounds of the handshake and, per
key of the run, the PRG and AEAD advantages of the record reductions and the probability that
the key is read twice.

*One transcript per context.* `UCChanSMTLS.tls_stack_realizes_FSC₁` of
`CatCryptCore.Crypto.AKE.TLSStackShared` is the realization behind the sharing layer, which reads
one transcript per session context and session key. -/
theorem tls_stack_realizes_FSC (hT : TrInj trs) (P : Finset PartyId)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    RealizesSim ((tlsRealOf (tlsDHAlg G Sg trs)).seq (keyLayer (recRealView D tk nce hd L Sch)))
      (F_SCImp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsChanSim (tlsDHAlg G Sg trs))
      (tlsStackBound G Sg trs P D tk nce hd L Sch) := by
  have hR := (recViews_pureNF D tk nce hd L Sch).1
  have hI := (recViews_pureNF (Pt := Pt) (Ct := Ct) D tk nce hd L Sch).2
  have hfresh : (KeySplit.trivial (TKey Sec)).fresh = fun _ => SPComp.sample (TKey Sec) := by
    funext p
    simp [KeySplit.fresh, KeySplit.trivial, SPComp.map, SPComp.bind_pure]
  have hXL := realizes_seq_left (keyLayer (recRealView D tk nce hd L Sch))
    (keyLayer_noFail fun k => (hR k).2) (tls_realizesSim_gapDH G Sg trs hT P)
  have h := stack_realizes_FSCImp_of _ (tlsSimProt (tlsDHAlg G Sg trs))
    (tlsSimProt_opaque _) tlsFwd (tlsSimProt_isFwd _) srvImp (KeySplit.trivial (TKey Sec))
    (recRealView D tk nce hd L Sch) (fun _ => recIdealView L Sch) hR (fun _ => hI)
    (by rw [hfresh]; exact hXL)
  intro ζ Z
  refine (h ζ Z).trans ?_
  simp only [tlsStackBound, scBoundImp]
  gcongr with i hi
  rw [cdAdvantage_unit_eq _ _ _ (SPComp.bind_isPure (pureNF_sample _).1 fun k => (hR k).1) hI.1]
  exact advantageA_rec_le D tk nce hd L Sch hn _

end Stack

/-! ## Time certificate of the simulator -/

time_cert_try derive_simulator tlsChanSim

end CatCrypt.Crypto.AKE.TLSStack
