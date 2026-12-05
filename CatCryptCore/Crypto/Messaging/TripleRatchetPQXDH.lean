/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.TripleRatchetCorrupt
public import CatCryptCore.Crypto.Messaging.SignalStackPQXDH

/-!
# PQXDH followed by the triple ratchet realizes secure messaging with corruption

The ratchet of this module is the root-mixed product ratchet (the Diffie–Hellman and KEM CKAs
combined in one root step through a dual PRF), called the triple ratchet below. The Triple
Ratchet of Dodis, Jost, Katsumata, Prest and Schmidt (ePrint 2025/078) and deployed Signal
(Double Ratchet plus SPQR) keep two root chains and mix the two message keys per message
(`mk = KDF_HYBRID(ec_mk, pq_mk)`), so the theorems here are about the root-mixed variant and
not about the deployed protocol.

The post-quantum Signal stack runs the PQXDH key exchange and keys the triple ratchet
`acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D` with the session key of PQXDH as the first root
key. This module proves that the stack realizes the secure-messaging functionality `F_SM` of
`CatCryptCore.Crypto.Messaging.SignalStackSM` over the triple ratchet, behind the PQXDH channel
simulator `chanSim (simProt P G) pqFwd`.

**The composition over a forwarding simulator.** `stack_realizes_FSM_of` is the
secure-messaging form of `stack_realizes_FSC_of`: a key exchange `X` that realizes `F_AKE`
behind a forwarding simulator `π` with the bound `ε`, followed by the ratchet layer
`smCorruptLayer M ini Sch t n ΔFS ΔPCS`, realizes `F_SM M ini Sch t n ΔFS ΔPCS` behind
`chanSim π F` with the bound `fsmBoundOf ε π F`: `ε` at the environment reduced through the
ratchet layer, and per key of the run the corruption advantages of the reductions `smHopRed` and
the probability that the key is read twice. The last term is `1` when both partners of an
unexposed session always read their key, and the bound is then at least `1`: each `getKey` runs
a session of its own, and the partners share no channel.

**The PQXDH instance.** `pqxdh_realizes_FSM` is that composition at the PQXDH square
`pqxdh_realizesSim_gapDH` with the forwarding data `pqFwd` of `SignalStackPQXDH`, and
`pqxdh_tripleRatchet_realizes_FSM₁` is the instance of its one-transcript form at the triple
ratchet.

**One transcript per context.** `stack_realizes_FSM_of₁` is the form of the composition with the
sharing layer `smCorruptLayer₁` and the ideal functionality `F_SM₁`, for a forwarding simulator
with a static forwarding invariant (`shareStack_realizes_FSC₁_of`); its bound `fsmBoundOf₁` has no
term for a second read of a key. `pqxdh_realizes_FSM₁` and `pqxdh_tripleRatchet_realizes_FSM₁` are
its instances at the PQXDH square, with the invariant `pqInv` of `SignalStackPQXDH`.

**Bounds in the primitives.** `pqxdh_tripleRatchet_realizes_FSM_prim₁` is the triple-ratchet
statement at the delays `ΔFS = ΔPCS = 2` with `tripleRatchet_corruptAdvantage_le` composed.

## Main definitions

* `fsmBoundOf`, `fsmBoundOf₁`: the bounds of a key exchange followed by the ratchet layer.
* `pqxdhFsmBound`, `pqxdhFsmBound₁`: those bounds at the PQXDH square.
* `pqxdhTrFsmBound`, `pqxdhTrFsmBound₁`: those bounds at the triple ratchet in the primitives.

## Main results

* `stack_realizes_FSM_of`, `stack_realizes_FSM_of₁`: a key exchange behind a forwarding
  simulator followed by the ratchet layer realizes `F_SM`, resp. `F_SM₁`.
* `pqxdh_realizes_FSM`, `pqxdh_realizes_FSM₁`: PQXDH followed by the ratchet layer realizes
  `F_SM`, resp. `F_SM₁`.
* `pqxdh_tripleRatchet_realizes_FSM₁`: PQXDH followed by the triple ratchet realizes `F_SM₁`.
* `pqxdh_tripleRatchet_realizes_FSM_prim₁`: the same at `ΔFS = ΔPCS = 2` with the bound in the
  primitives.

## References

* E. Kret, R. Schmidt, *The PQXDH Key Agreement Protocol*, Signal specification, 2023
* Y. Dodis, D. Jost, S. Katsumata, T. Prest, R. Schmidt, *Triple Ratchet: A Bandwidth
  Efficient Hybrid-Secure Signal Protocol*, ePrint 2025/078
* R. Canetti, P. Jain, M. Swanberg, M. Varia, *Universally composable end-to-end secure
  messaging*, CRYPTO 2022
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
  CatCrypt.Crypto.PRPPRF CatCryptCore.Examples.CyclicGroupDDH CatCrypt.Examples.KEMDEM
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackSM
  CatCrypt.Crypto.Messaging.SignalStack
open CatCrypt.Crypto.Messaging.SignalStackPQXDH (pqFwd)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut subView)
open CatCrypt.Crypto.AKE.PQXDHSquare (pqxdhReal simProt simProt_opaque OEv POut PAEv)
open CatCrypt.Crypto.AKE.PQXDHSquareGDH (gdhBoundP pqxdh_realizesSim_gapDH)
open CatCrypt.Crypto.KEM.Games (Scheme)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open PubView (eqView)
open scoped ENNReal

/-! ## The composition over a forwarding simulator -/

section Of

variable {K Sst Pub Rand Wd Ct Leak V τ σ AE R : Type} [Fintype Rand] [Nonempty Rand]
  [Fintype K] [Nonempty K] [Inhabited K]

/-- **The bound of a key exchange followed by the ratchet layer** at an environment `Z`: the
bound `ε` of the key exchange at the environment reduced through the ratchet layer, and, at the
environment `Z'` reduced through the channel simulator `simSCOver π F`, over the keys `i` below
the number of activations of `Z'`, the corruption advantages of the reductions
`smHopRed i j Z'` over the `n` challenges `j` and the probability that the key `i` is read
twice. -/
noncomputable def fsmBoundOf (ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞)
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (M : SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → SPComp (Pub × Sst × Sst))
    (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (ζ : Type) (Z : Env (Strat ζ (HEv ⊕ AE) (HOut V ⊕ R)) ζ) : ℝ≥0∞ :=
  ε (ζ × Unit) ((Hybrid.seqCtxR (E := HEv ⊕ AE) (smCorruptLayer M ini Sch t n ΔFS ΔPCS)
      (keyLayer_noFail fun k => (smSessView_pureNF hini Sch t n ΔFS ΔPCS _ k).2)).reduceEnv Z) +
    ∑ i ∈ Finset.range ((simSCOver (V := V) π F).reduceEnv (.inr .idle) Z).input.rounds,
      ((∑ j ∈ Finset.range n, M.corruptAdvantage ΔFS ΔPCS
          (smHopRed M ini Sch t n ΔFS ΔPCS i j ((simSCOver π F).reduceEnv (.inr .idle) Z))) +
        prBad (hyb (smRealView M ini Sch t n ΔFS ΔPCS) (smIdealView M ini Sch t n ΔFS ΔPCS) i)
          (reuse i) ((simSCOver π F).reduceEnv (.inr .idle) Z))

/-- **A key exchange followed by the ratchet layer realizes secure messaging with corruption**
(genuine UC).

*Ideal functionality.* `F_SM M ini Sch t n ΔFS ΔPCS`: the multi-session functionality over
`F_AKE` with unlinked delivery whose completed sessions have the ideal view of the schedule
`Sch` and whose exposed sessions have the real view under the adversary key.

*Real world.* A key exchange `X` followed by the ratchet layer
`smCorruptLayer M ini Sch t n ΔFS ΔPCS`, which runs the schedule against the oracles of `M`
keyed by the session key of every `getKey` answer.

*Simulator.* `chanSim π F`: the simulator `π` of the key exchange, a forwarding simulator for
the data `F`, with its decisions read over `F_SC`.

*Bound.* For a key exchange that realizes `F_AKE` behind `π` with the bound `ε`, and a scheme
whose initialisation is `ini` at a uniform key with `ini k` neither touching the heap nor
failing, the distance is at most `fsmBoundOf ε π F`: `ε` at the environment reduced through the
ratchet layer, and per key of the run the corruption advantages of the explicit reductions
`smHopRed i j` over the challenges `j < n` and the probability that the key is read twice. -/
theorem stack_realizes_FSM_of (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKE (SPComp.sample K) true) (Simulator.ofMultiHybrid π hπ) ε)
    (M : SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → SPComp (Pub × Sst × Sst)) (hM : M.init = SPComp.bind (SPComp.sample K) ini)
    (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    RealizesSim (X.seq (smCorruptLayer M ini Sch t n ΔFS ΔPCS)) (F_SM M ini Sch t n ΔFS ΔPCS)
      (chanSim π F) (fsmBoundOf ε π F M ini hini Sch t n ΔFS ΔPCS) := by
  have hR : ∀ k, SPComp.IsPure (smRealView M ini Sch t n ΔFS ΔPCS k) ∧
      SPComp.NoFail (smRealView M ini Sch t n ΔFS ΔPCS k) := fun k =>
    smSessView_pureNF hini Sch t n ΔFS ΔPCS _ k
  have h := stack_realizes_FSC_of X π hπ F hF hX (smRealView M ini Sch t n ΔFS ΔPCS)
    (smIdealView M ini Sch t n ΔFS ΔPCS) hR (smIdealView_pureNF hini Sch t n ΔFS ΔPCS)
  intro ζ Z
  refine (h ζ Z).trans ?_
  simp only [fsmBoundOf, scBound]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    add_le_add_left (advantageA_hopRed_le M ini hM Sch t n ΔFS ΔPCS i _) _)

end Of

/-! ## The PQXDH stack -/

section PQXDH

variable {S W RK PKp SKp SSp Cp Sst Pub Rand Wd Ct Leak V : Type} [Field S] [Fintype S]
  [SampleableType W] [Fintype RK] [Nonempty RK] [Inhabited RK] [DecidableEq SSp]
  [Fintype Rand] [Nonempty Rand]

/-- **The bound of PQXDH followed by the ratchet layer**: `fsmBoundOf` at the gap
Diffie–Hellman bound `gdhBoundP` of the PQXDH square and the PQXDH simulator with the
forwarding data `pqFwd`. -/
noncomputable def pqxdhFsmBound (KP : Scheme PKp SKp SSp Cp) (G : DHGroup S W)
    (N : Finset PartyId) (M : SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : RK → SPComp (Pub × Sst × Sst)) (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (ζ : Type) (Z : Env (Strat ζ (OEv W SSp Cp) (HOut V ⊕ POut S W RK PKp Cp)) ζ) : ℝ≥0∞ :=
  fsmBoundOf (fun _ Z => gdhBoundP KP G N (OProt.oracle.reduction Z))
    (simProt (K := RK) KP G) pqFwd M ini hini Sch t n ΔFS ΔPCS ζ Z

/-- **PQXDH followed by the ratchet layer realizes secure messaging with corruption** (genuine
UC).

*Ideal functionality.* `F_SM M ini Sch t n ΔFS ΔPCS`, as in `F_SM`.

*Real world.* The real PQXDH protocol `pqxdhReal KP G` followed by the ratchet layer
`smCorruptLayer M ini Sch t n ΔFS ΔPCS`.

*Simulator.* `chanSim (simProt KP G) pqFwd`, the PQXDH simulator over `F_SC`: it keeps a copy
of the real state, draws the long-term, session and KEM secrets, forwards the honest events,
corrupts under the static rule and delivers keys through `newKey` or `newKeyUnlinked`.

*Bound.* For a scheme whose initialisation is `ini` at a uniform key with `ini k` neither
touching the heap nor failing, for every finite set of parties `N` and every environment `Z`,
the distance is at most `pqxdhFsmBound`: the gap Diffie–Hellman bound of the PQXDH square, and
per key of the run the corruption advantages of the explicit reductions `smHopRed i j` over the
challenges `j < n` and the probability that the key is read twice. -/
theorem pqxdh_realizes_FSM (KP : Scheme PKp SKp SSp Cp) (G : DHGroup S W)
    (N : Finset PartyId) (M : SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : RK → SPComp (Pub × Sst × Sst)) (hM : M.init = SPComp.bind (SPComp.sample RK) ini)
    (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    RealizesSim ((pqxdhReal (K := RK) KP G).seq (smCorruptLayer M ini Sch t n ΔFS ΔPCS))
      (F_SM M ini Sch t n ΔFS ΔPCS) (chanSim (simProt KP G) pqFwd)
      (pqxdhFsmBound KP G N M ini hini Sch t n ΔFS ΔPCS) :=
  stack_realizes_FSM_of (pqxdhReal (K := RK) KP G) (simProt KP G) (simProt_opaque KP G) pqFwd
    (SignalStackPQXDH.simProt_isFwd G KP) (pqxdh_realizesSim_gapDH KP G N) M ini hM hini Sch t n
    ΔFS ΔPCS

end PQXDH

/-! ## PQXDH followed by the triple ratchet -/

section Triple

variable {S W : Type} [Field S] [Fintype S] [SampleableType W] (G : DHGroup S W)
  (Gc : Type) [CyclicGroup Gc] {PKp SKp SSp Cp PK SK K E Rk RK Sa Wd Ct V : Type}
  [DecidableEq SSp] [Inhabited K] [Fintype Rk] [Nonempty Rk] [SampleableType Wd]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited RK]

end Triple

/-! ## One transcript per context -/

section Of₁

open CatCrypt.Crypto.Messaging.SignalStackShared (ShareSt linkMemo memoBound StaticFwd
  shareStack_realizes_FSC₁_of)

variable {K Sst Pub Rand Wd Ct Leak V τ σ AE R : Type} [Fintype Rand] [Nonempty Rand]
  [Fintype K] [Nonempty K] [Inhabited K]

/-- **The bound of a key exchange behind the ratchet layer with one transcript per context** at
an environment `Z`: the bound `ε` of the key exchange at the environment reduced through the
ratchet layer `smCorruptLayer₁`, `rounds / |K|` for the collisions of fresh keys, and, at the
environment `Z₁` reduced through the channel simulator `simSCOver π F` and the memo `linkMemo`,
over the keys `i` below the number of activations of `Z₁`, the corruption advantages of the
reductions `smHopRed i j Z₁` over the `n` challenges `j`. -/
noncomputable def fsmBoundOf₁ (ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞)
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (M : SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → SPComp (Pub × Sst × Sst))
    (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (ζ : Type) (Z : Env (Strat ζ (HEv ⊕ AE) (HOut V ⊕ R)) ζ) : ℝ≥0∞ :=
  ε (ζ × ShareSt K V)
      ((smCorruptLayer₁ (AE := AE) (R := R) M ini hini Sch t n ΔFS ΔPCS).reduceEnv Z) +
    Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
    ∑ i ∈ Finset.range ((linkMemo (K := K) (V := V)).reduceEnv
        ((simSCOver (V := V) π F).reduceEnv (.inr .idle) Z)).input.rounds,
      ∑ j ∈ Finset.range n, M.corruptAdvantage ΔFS ΔPCS
        (smHopRed M ini Sch t n ΔFS ΔPCS i j ((linkMemo (K := K) (V := V)).reduceEnv
          ((simSCOver (V := V) π F).reduceEnv (.inr .idle) Z)))

/-- **A key exchange behind the ratchet layer with one transcript per context realizes secure
messaging with corruption** (genuine UC).

*Ideal functionality.* `F_SM₁ M ini Sch t n ΔFS ΔPCS`: the transcript functionality `F_SC₁`,
whose partners of a session completed without exposure read one ideal view of the schedule
`Sch` and whose exposed sessions read the real view under the adversary key once per context and
key.

*Real world.* A key exchange `X` behind the ratchet layer `smCorruptLayer₁`, which runs the
schedule against the oracles of `M` once per context `(sid, initiator, responder)` and session
key.

*Simulator.* `chanSim π F`: the simulator `π` of the key exchange, a forwarding simulator for
the data `F` with a static forwarding invariant, with its decisions read over `F_SC`.

*Bound.* For a key exchange that realizes `F_AKE` behind `π` with the bound `ε`, and a scheme
whose initialisation is `ini` at a uniform key with `ini k` neither touching the heap nor
failing, the distance is at most `fsmBoundOf₁ ε π F`: `ε` at the environment reduced through the
ratchet layer, `rounds / |K|`, and per key of the run the corruption advantages of the explicit
reductions `smHopRed i j` over the challenges `j < n`. It has no term for a second read of a
key. -/
theorem stack_realizes_FSM_of₁ (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F) {Inv : σ → St K → Prop} (hS : StaticFwd π F Inv)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKE (SPComp.sample K) true) (Simulator.ofMultiHybrid π hπ) ε)
    (M : SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → SPComp (Pub × Sst × Sst)) (hM : M.init = SPComp.bind (SPComp.sample K) ini)
    (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := AE) (R := R) M ini hini Sch t n ΔFS ΔPCS).withSub X)
      (F_SM₁ M ini Sch t n ΔFS ΔPCS) (chanSim π F)
      (fsmBoundOf₁ ε π F M ini hini Sch t n ΔFS ΔPCS) := by
  have hR : ∀ k, SPComp.IsPure (smRealView M ini Sch t n ΔFS ΔPCS k) ∧
      SPComp.NoFail (smRealView M ini Sch t n ΔFS ΔPCS k) := fun k =>
    smSessView_pureNF hini Sch t n ΔFS ΔPCS _ k
  have h := shareStack_realizes_FSC₁_of X π hπ F hF hS hX (smRealView M ini Sch t n ΔFS ΔPCS)
    (smIdealView M ini Sch t n ΔFS ΔPCS) hR (smIdealView_pureNF hini Sch t n ΔFS ΔPCS)
  intro ζ Z
  refine (h ζ Z).trans ?_
  unfold fsmBoundOf₁ memoBound
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    advantageA_hopRed_le M ini hM Sch t n ΔFS ΔPCS i _)

end Of₁

section PQXDH₁

variable {S W RK PKp SKp SSp Cp Sst Pub Rand Wd Ct Leak V : Type} [Field S] [Fintype S]
  [SampleableType W] [Fintype RK] [Nonempty RK] [Inhabited RK] [DecidableEq SSp]
  [Fintype Rand] [Nonempty Rand]

/-- **The bound of PQXDH behind the ratchet layer with one transcript per context**:
`fsmBoundOf₁` at the gap Diffie–Hellman bound `gdhBoundP` of the PQXDH square and the PQXDH
simulator with the forwarding data `pqFwd`. -/
noncomputable def pqxdhFsmBound₁ (KP : Scheme PKp SKp SSp Cp) (G : DHGroup S W)
    (N : Finset PartyId) (M : SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : RK → SPComp (Pub × Sst × Sst)) (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (ζ : Type) (Z : Env (Strat ζ (OEv W SSp Cp) (HOut V ⊕ POut S W RK PKp Cp)) ζ) : ℝ≥0∞ :=
  fsmBoundOf₁ (fun _ Z => gdhBoundP KP G N (OProt.oracle.reduction Z))
    (simProt (K := RK) KP G) pqFwd M ini hini Sch t n ΔFS ΔPCS ζ Z

/-- **PQXDH behind the ratchet layer with one transcript per context realizes secure messaging
with corruption** (genuine UC).

*Ideal functionality.* `F_SM₁ M ini Sch t n ΔFS ΔPCS`, as in `signal_stack_realizes_FSM₁`.

*Real world.* The real PQXDH protocol `pqxdhReal KP G` behind the ratchet layer
`smCorruptLayer₁ M ini hini Sch t n ΔFS ΔPCS`.

*Simulator.* `chanSim (simProt KP G) pqFwd`, the PQXDH simulator over `F_SC`, with the static
forwarding invariant `pqInv`.

*Bound.* For a scheme whose initialisation is `ini` at a uniform key with `ini k` neither
touching the heap nor failing, for every finite set of parties `N` and every environment `Z`,
the distance is at most `pqxdhFsmBound₁`: the gap Diffie–Hellman bound of the PQXDH square,
`rounds / |RK|`, and per key of the run the corruption advantages of the explicit reductions
`smHopRed i j` over the challenges `j < n`. It has no term for a second read of a key. -/
theorem pqxdh_realizes_FSM₁ (KP : Scheme PKp SKp SSp Cp) (G : DHGroup S W)
    (N : Finset PartyId) (M : SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : RK → SPComp (Pub × Sst × Sst)) (hM : M.init = SPComp.bind (SPComp.sample RK) ini)
    (hini : ∀ k, PureNF (ini k))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := PAEv W SSp Cp) (R := POut S W RK PKp Cp) M ini hini Sch
        t n ΔFS ΔPCS).withSub (pqxdhReal (K := RK) KP G))
      (F_SM₁ M ini Sch t n ΔFS ΔPCS) (chanSim (simProt KP G) pqFwd)
      (pqxdhFsmBound₁ KP G N M ini hini Sch t n ΔFS ΔPCS) :=
  stack_realizes_FSM_of₁ (pqxdhReal (K := RK) KP G) (simProt KP G) (simProt_opaque KP G) pqFwd
    (SignalStackPQXDH.simProt_isFwd G KP) (SignalStackPQXDH.pqSimProt_staticFwd G KP)
    (pqxdh_realizesSim_gapDH KP G N) M ini hM hini Sch t n ΔFS ΔPCS

end PQXDH₁

section Triple₁

variable {S W : Type} [Field S] [Fintype S] [SampleableType W] (G : DHGroup S W)
  (Gc : Type) [CyclicGroup Gc] {PKp SKp SSp Cp PK SK K E Rk RK Sa Wd Ct V : Type}
  [DecidableEq SSp] [Inhabited K] [Fintype Rk] [Nonempty Rk] [SampleableType Wd]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited RK]

/-- **PQXDH behind the triple ratchet with one transcript per context realizes secure messaging
with corruption** (genuine UC): `pqxdh_realizes_FSM₁` at the triple ratchet
`acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D` keyed through `acdIni`, for a ratchet KEM whose
key generation and encapsulation neither touch the heap nor fail. The ideal functionality is
`F_SM₁` over that scheme, the real world is PQXDH behind `smCorruptLayer₁` over that scheme with
the PQXDH session key as the first root key, the simulator is `chanSim (simProt KP G) pqFwd`,
and the bound is `pqxdhFsmBound₁`, which has no term for a second read of a key. -/
theorem pqxdh_tripleRatchet_realizes_FSM₁ (KP : Scheme PKp SKp SSp Cp) (N : Finset PartyId)
    (KEM : KEMScheme PK SK K E) [CKACoins (kemCKA KEM) Rk] (hk : PureNF KEM.kgen)
    (he : ∀ pk, PureNF (KEM.encap pk))
    (R : PRGDef (RK × (Gc × K)) (RK × Sa)) (Ch : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : (Gc × (Option E × PK)) → OracleAdv (SMQuery Wd)
      (SMSchemeAns (Gc × (Option E × PK)) Ct
        (SMPartySt ((Gc × CyclicGroup.Exp Gc) × (PK × SK)) RK Sa)) V)
    (t n ΔFS ΔPCS : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := PAEv W SSp Cp) (R := POut S W RK PKp Cp)
        (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
        (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM)))
        (acdIni_pureNF (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1) Sch t n
        ΔFS ΔPCS).withSub (pqxdhReal (K := RK) KP G))
      (F_SM₁ (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
        (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n ΔFS ΔPCS)
      (chanSim (simProt KP G) pqFwd)
      (pqxdhFsmBound₁ KP G N (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
        (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM)))
        (acdIni_pureNF (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1) Sch t n
        ΔFS ΔPCS) :=
  pqxdh_realizes_FSM₁ KP G N (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
    (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM)))
    (acdSM_init_eq _ R Ch D (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1.1)
    (acdIni_pureNF (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1) Sch t n
    ΔFS ΔPCS

end Triple₁

/-! ## PQXDH followed by the triple ratchet, bounded by the primitives -/

section TriplePrim

open CatCrypt.Crypto.Messaging.SignalStackShared (linkMemo)

variable {S W : Type} [Field S] [Fintype S] [SampleableType W] (G : DHGroup S W)
  (Gc : Type) [CyclicGroup Gc] [DecidableEq Gc] {PKp SKp SSp Cp PK SK K E Rk RK Sa Wd Ct V : Type}
  [DecidableEq SSp] [Fintype K] [Nonempty K] [Inhabited K] [DecidableEq K] [Fintype Rk]
  [Nonempty Rk] [SampleableType Wd] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited RK]
  [DecidableEq RK] [Fintype Sa] [Nonempty Sa]

/-- **The bound of PQXDH followed by the triple ratchet in the primitives** at an environment
`Z`: `pqxdhFsmBound` over `acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D` at the delays
`ΔFS = ΔPCS = 2`, with each corruption advantage of a reduction `smHopRed i j` replaced by
`trCorruptBound` at that reduction. -/
noncomputable def pqxdhTrFsmBound (KP : Scheme PKp SKp SSp Cp) (N : Finset PartyId)
    (KEM : KEMScheme PK SK K E) [CKACoins (kemCKA KEM) Rk] (hk : PureNF KEM.kgen)
    (he : ∀ pk, PureNF (KEM.encap pk))
    (initP : PMF ((Option E × PK) × (PK × SK) × (PK × SK)))
    (R : PRGDef (RK × (Gc × K)) (RK × Sa)) (Ch : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : (Gc × (Option E × PK)) → OracleAdv (SMQuery Wd)
      (SMSchemeAns (Gc × (Option E × PK)) Ct
        (SMPartySt ((Gc × CyclicGroup.Exp Gc) × (PK × SK)) RK Sa)) V)
    (t n : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv W SSp Cp) (HOut V ⊕ POut S W RK PKp Cp)) ζ) :
    ℝ≥0∞ :=
  gdhBoundP KP G N (OProt.oracle.reduction
      ((Hybrid.seqCtxR (E := OEv W SSp Cp)
        (smCorruptLayer (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
          (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n 2 2)
        (keyLayer_noFail fun k => (smSessView_pureNF
          (acdIni_pureNF (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1)
          Sch t n 2 2 _ k).2)).reduceEnv Z)) +
    ∑ i ∈ Finset.range ((simSCOver (V := V) (simProt (K := RK) KP G) pqFwd).reduceEnv
        (.inr .idle) Z).input.rounds,
      ((∑ j ∈ Finset.range n, trCorruptBound Gc KEM initP R Ch D
          (smHopRed (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
            (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n 2 2 i j
            ((simSCOver (V := V) (simProt (K := RK) KP G) pqFwd).reduceEnv (.inr .idle) Z))) +
        prBad (hyb (smRealView (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
            (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n 2 2)
          (smIdealView (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
            (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n 2 2) i)
          (reuse i) ((simSCOver (V := V) (simProt (K := RK) KP G) pqFwd).reduceEnv (.inr .idle) Z))

/-- **The bound of PQXDH behind the triple ratchet with one transcript per context in the
primitives** at an environment `Z`: `pqxdhFsmBound₁` over
`acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D` at the delays `ΔFS = ΔPCS = 2`, with each
corruption advantage of a reduction `smHopRed i j` replaced by `trCorruptBound` at that
reduction. -/
noncomputable def pqxdhTrFsmBound₁ (KP : Scheme PKp SKp SSp Cp) (N : Finset PartyId)
    (KEM : KEMScheme PK SK K E) [CKACoins (kemCKA KEM) Rk] (hk : PureNF KEM.kgen)
    (he : ∀ pk, PureNF (KEM.encap pk))
    (initP : PMF ((Option E × PK) × (PK × SK) × (PK × SK)))
    (R : PRGDef (RK × (Gc × K)) (RK × Sa)) (Ch : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : (Gc × (Option E × PK)) → OracleAdv (SMQuery Wd)
      (SMSchemeAns (Gc × (Option E × PK)) Ct
        (SMPartySt ((Gc × CyclicGroup.Exp Gc) × (PK × SK)) RK Sa)) V)
    (t n : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv W SSp Cp) (HOut V ⊕ POut S W RK PKp Cp)) ζ) :
    ℝ≥0∞ :=
  gdhBoundP KP G N (OProt.oracle.reduction
      ((smCorruptLayer₁ (AE := PAEv W SSp Cp) (R := POut S W RK PKp Cp)
        (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
        (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM)))
        (acdIni_pureNF (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1) Sch t n
        2 2).reduceEnv Z)) +
    Z.input.rounds * (Fintype.card RK : ℝ≥0∞)⁻¹ +
    ∑ i ∈ Finset.range ((linkMemo (K := RK) (V := V)).reduceEnv
        ((simSCOver (V := V) (simProt (K := RK) KP G) pqFwd).reduceEnv (.inr .idle)
          Z)).input.rounds,
      ∑ j ∈ Finset.range n, trCorruptBound Gc KEM initP R Ch D
        (smHopRed (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
          (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n 2 2 i j
          ((linkMemo (K := RK) (V := V)).reduceEnv
            ((simSCOver (V := V) (simProt (K := RK) KP G) pqFwd).reduceEnv (.inr .idle) Z)))

/-- **PQXDH behind the triple ratchet with one transcript per context realizes secure messaging
with corruption, with the bound in the primitives** (genuine UC):
`pqxdh_tripleRatchet_realizes_FSM₁` at the delays `ΔFS = ΔPCS = 2` with
`tripleRatchet_corruptAdvantage_le` composed. The ideal functionality `F_SM₁`, the real world and
the simulator are those of `pqxdh_tripleRatchet_realizes_FSM₁`. For a ratchet KEM whose key
generation and encapsulation neither touch the heap nor fail, whose CKA has a sound
explicit-randomness sending algorithm, is correct along `J` and has an initialisation that is the
lift of `initP` with related initial states, the bound is `pqxdhTrFsmBound₁`: the gap
Diffie–Hellman bound of the PQXDH square, `rounds / |RK|`, and, per key of the run and
challenge, the DDH, KEM-CKA, PRF-PRNG and FS-AEAD advantages of explicit reductions. It has no
term for a second read of a key. -/
theorem pqxdh_tripleRatchet_realizes_FSM_prim₁ (KP : Scheme PKp SKp SSp Cp) (N : Finset PartyId)
    (KEM : KEMScheme PK SK K E) [CKACoins (kemCKA KEM) Rk] (hk : PureNF KEM.kgen)
    (he : ∀ pk, PureNF (KEM.encap pk)) (hS : CKACoins.Sound (kemCKA KEM))
    {J : PK × SK → PK × SK → Prop} (hJ : CKACorrect (kemCKA KEM) J)
    (initP : PMF ((Option E × PK) × (PK × SK) × (PK × SK)))
    (hinit : (kemCKA KEM).init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (R : PRGDef (RK × (Gc × K)) (RK × Sa)) (Ch : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : (Gc × (Option E × PK)) → OracleAdv (SMQuery Wd)
      (SMSchemeAns (Gc × (Option E × PK)) Ct
        (SMPartySt ((Gc × CyclicGroup.Exp Gc) × (PK × SK)) RK Sa)) V)
    (t n : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := PAEv W SSp Cp) (R := POut S W RK PKp Cp)
        (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
        (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM)))
        (acdIni_pureNF (prodCKA_pureNF (dhCKA_pureNF Gc) (kemCKA_pureNF KEM hk he)).1) Sch t n
        2 2).withSub (pqxdhReal (K := RK) KP G))
      (F_SM₁ (acdSM (prodCKA (dhCKA Gc) (kemCKA KEM)) R Ch D)
        (acdIni (prodCKA (dhCKA Gc) (kemCKA KEM))) Sch t n 2 2)
      (chanSim (simProt KP G) pqFwd)
      (pqxdhTrFsmBound₁ G Gc KP N KEM hk he initP R Ch D Sch t n) := by
  intro ζ Z
  refine (pqxdh_tripleRatchet_realizes_FSM₁ G Gc KP N KEM hk he R Ch D Sch t n 2 2 ζ Z).trans ?_
  simp only [pqxdhFsmBound₁, fsmBoundOf₁, pqxdhTrFsmBound₁]
  gcongr with i _ j _
  exact tripleRatchet_corruptAdvantage_le Gc KEM hS hJ initP hinit hJi R Ch D _

end TriplePrim

end CatCrypt.Crypto.Messaging
