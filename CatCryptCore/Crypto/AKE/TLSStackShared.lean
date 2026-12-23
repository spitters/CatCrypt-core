/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.Channel.ShareImp
public import CatCryptCore.Crypto.Messaging.UCChanSM
public import CatCryptCore.Crypto.UCTLSDefer

/-!
# TLS 1.3 with the record layer realizes the transcript functionality

The TLS stack of `AKE.TLSStack` runs the record layer under the traffic keys of every `getKey`
answer. Behind the sharing layer it reads one transcript per session context and session key, and
realizes the transcript functionality `F_SC₁Imp srvImp` under impersonation of the unauthenticated
client at the bound `tlsBound₁`. The simulator is the TLS simulator `tlsSimProt` with its
decisions read over the channel, as in `tls_stack_realizes_FSC`; the hypothesis of
`shareStackImp_realizes_FSC₁_of` that it forwards the honest port is `tlsSimProt_fwdHon`.

## Main definitions

- `memoAdvImp`, `F_SCN₁ImpK`, `F_SCN₁Imp`: the adversary half of the memo and the transcript
  functionality with a notice log under an impersonation predicate.
- `tlsBound₁`: the bound of the TLS stack with one transcript per context.

## Main results

- `simSCOver_memoImp_deferrableR`: the channel simulator defers over the memo under `imp`.
- `tlsSimProt_fwdHon`: the TLS simulator forwards the honest port.
- `tls_stack_realizes_FSC₁`: TLS 1.3 behind the sharing layer realizes `F_SC₁Imp srvImp`.
- `tls_stack_ucRealizes_FSCN₁`: the TLS stack realizes `F_SCN₁Imp srvImp` behind the TLS
  simulator on the adversary port.

References: R. Canetti, P. Jain, M. Swanberg, M. Varia, *Universally composable end-to-end secure
messaging*, CRYPTO 2022, Figures 3 and 4; R. Canetti, H. Krawczyk, *Universally composable
notions of key exchange and secure channels*, Eurocrypt 2002, Section 2.5.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCChanSMTLS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Relational
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.UCChanStack CatCrypt.Crypto.UCChanSM
open CatCrypt.Crypto.UCCoupling
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map PureNF.bind withSub_pureNF
  pureNF_sample)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut subView)
open PubView (eqView)
open scoped ENNReal

/-! ## 4. The port halves and the deferral under `imp` -/

section Ports

variable {K V Ks D : Type} [Inhabited K] [Inhabited Ks]

/-- The memo after an adversary event under `imp`: the shadow advances by `wNextImp imp sp` with
the stand-in of the proposal of the event. -/
def memoAdvStImp (imp : Rec K → Bool) (sp : KeySplit K Ks D) (m : MemoSt K V) (a : AEv K) :
    MemoSt K V :=
  { m with sh := wNextImp imp sp m.sh (.inr a) (sp.ph (propOf (.inr a))) }

/-- **The adversary half of the memo under `imp`** over an adversary port `FA`: the step of
`FA`, with the shadow of the memo advanced. -/
noncomputable def memoAdvImp (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    (FA : Sys (St K) (AEv K) AOut) : Sys (MemoSt K V × St K) (AEv K) AOut where
  init := (MemoSt.init, FA.init)
  step p a := SPComp.map (fun q => ((memoAdvStImp imp sp p.1 a, q.1), q.2)) (FA.step p.2 a)

/-- A step of the memo under `imp` over a system of two ports is the step of the system of the
honest half `memoHon sp FH` and the adversary half `memoAdvImp imp sp FA`. -/
theorem linkMemoImp_withSub_ofPorts_step (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    (FH : Sys (St K) HEv (HOut V)) (FA : Sys (St K) (AEv K) AOut)
    (hidle : ∀ t, FA.step t .idle = SPComp.pure (t, .ack))
    (p : MemoSt K V × St K) (e : HEv ⊕ AEv K) :
    ((linkMemoImp (K := K) (V := V) imp sp).withSub (Sys.ofPorts FH FA)).step p e =
      (Sys.ofPorts (memoHon sp FH) (memoAdvImp imp sp FA)).step p e := by
  rcases e with e | a
  · have h := linkMemoK_withSub_ofPorts_step sp FH FA hidle p (.inl e)
    rw [Sys.ofPorts_step_inl] at h ⊢
    rw [← h]
    simp only [Hybrid.withSub, linkMemoImp, linkMemoK, memoPreImp_inl]
  · obtain ⟨m, t⟩ := p
    simp [Hybrid.withSub, linkMemoImp, memoPreImp, memoPost, memoAdvImp, memoAdvStImp,
      SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- **The port equation of the memo under `imp`.** -/
theorem linkMemoImp_withSub_ofPorts (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    (FH : Sys (St K) HEv (HOut V)) (FA : Sys (St K) (AEv K) AOut)
    (hidle : ∀ t, FA.step t .idle = SPComp.pure (t, .ack)) :
    (linkMemoImp (K := K) (V := V) imp sp).withSub (Sys.ofPorts FH FA) =
      Sys.ofPorts (memoHon sp FH) (memoAdvImp imp sp FA) := by
  have h := funext fun p => funext fun e =>
    linkMemoImp_withSub_ofPorts_step imp sp FH FA hidle p e
  change Sys.mk _ _ = Sys.mk _ _
  congr 1

/-- The adversary half of the memo under `imp` neither touches the heap nor fails when the port
below does not. -/
theorem memoAdvImp_pureNF (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    {FA : Sys (St K) (AEv K) AOut} (hFA : ∀ t g, PureNF (FA.step t g)) (p : MemoSt K V × St K)
    (a : AEv K) : PureNF ((memoAdvImp (V := V) imp sp FA).step p a) := by
  exact PureNF.map (fun q : St K × AOut => ((memoAdvStImp (V := V) imp sp p.1 a, q.1), q.2))
    (hFA p.2 a)

/-- **The transcript functionality with a datum, an impersonation predicate and a notice log**
`F_SCN₁ImpK`: the two port halves of `F_SC₁ImpK imp sp realV idealD` with the log port of
`F_AKEN`. -/
noncomputable def F_SCN₁ImpK (imp : Rec K → Bool) (sp : KeySplit K Ks D) (realV : K → SPComp V)
    (idealD : D → SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  Sys.withLog (memoHon sp (chanHon (scViewK sp realV idealD)))
    (memoAdvImp imp sp (advSysImp imp true fun p => SPComp.pure (sp.ph p)))
    (fun p => p.2.notices)

/-- **The transcript functionality with an impersonation predicate and a notice log**
`F_SCN₁Imp`: `F_SCN₁ImpK` at the split without a datum. -/
noncomputable def F_SCN₁Imp (imp : Rec K → Bool) (realV : K → SPComp V) (idealV : SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  F_SCN₁ImpK imp (KeySplit.trivial K) realV fun _ => idealV

/-- `F_SC₁ImpK` is the system of the two port halves of the memo over the ports of
`F_SCImpK`. -/
theorem F_SC₁ImpK_eq_ofPorts (imp : Rec K → Bool) (sp : KeySplit K Ks D) (realV : K → SPComp V)
    (idealD : D → SPComp V) :
    F_SC₁ImpK imp sp realV idealD =
      Sys.ofPorts (memoHon sp (chanHon (scViewK sp realV idealD)))
        (memoAdvImp imp sp (advSysImp imp true fun p => SPComp.pure (sp.ph p))) := by
  unfold F_SC₁ImpK F_SCImpK
  exact linkMemoImp_withSub_ofPorts imp sp _ _ fun _ => rfl

end Ports

section Transfer

variable {K V Ks D AE R σ : Type} [Inhabited K] [Inhabited Ks]

/-- The outcomes of a multi-call hybrid over the adversary half of the memo under `imp` project
to its outcomes over the adversary port. -/
theorem withSub_memoAdvImp_outcome {E O : Type} (A : MultiHybrid σ E O (AEv K) AOut)
    (imp : Rec K → Bool) (sp : KeySplit K Ks D) (FA : Sys (St K) (AEv K) AOut) (s : σ)
    (m : MemoSt K V) (t : St K) (a : E) (q : (σ × (MemoSt K V × St K)) × O)
    (hq : IsOutcome ((A.withSub (memoAdvImp imp sp FA)).step (s, (m, t)) a) q) :
    IsOutcome ((A.withSub FA).step (s, t) a) ((q.1.1, q.1.2.2), q.2) := by
  have hstep : ∀ (p : MemoSt K V × St K) (g : AEv K),
      SPComp.map (fun q => (q.1.2, q.2)) ((memoAdvImp imp sp FA).step p g) = FA.step p.2 g := by
    intro p g
    simp only [memoAdvImp, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    exact SPComp.bind_pure _
  have h := MultiHybrid.withSub_stepMap A (fun p : MemoSt K V × St K => p.2) hstep (s, (m, t)) a
  rw [← h]
  exact isOutcome_map _ hq

/-- **The channel simulator defers over the memo under `imp`** with a notice log, when the
simulator of the key exchange defers over the adversary port `FA` and its adversary step is that
of its adversary half over every adversary port. -/
theorem simSCOver_memoImp_deferrableR
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (hF : IsFwd π F) {upd : σ → HEv → SPComp σ} {fwd : σ → σ}
    {A : MultiHybrid σ AE R (AEv K) AOut} {FA : Sys (St K) (AEv K) AOut}
    {nupd : σ → Notice → SPComp σ} {Agree : σ → St K → Prop}
    (hD : MultiHybrid.Deferrable π upd fwd A honSys FA nupd St.notices Agree)
    (hstep : ∀ (FHK : Sys (MemoSt K V × St K) HEv (HOut K))
      (FA' : Sys (MemoSt K V × St K) (AEv K) AOut) s t a,
      (π.withSub (Sys.ofPorts FHK FA')).step (fwd s, t) (.inr a) =
        SPComp.map (fun q => ((fwd q.1.1, q.1.2), .inr q.2)) ((A.withSub FA').step (s, t) a))
    (hreset : ∀ s, F.reset (fwd s) = fwd s) (hphase : ∀ s, F.phase (fwd s) = none)
    (imp : Rec K → Bool) (sp : KeySplit K Ks D) (f : Rec K → K → SPComp V)
    (hf : ∀ r k, PureNF (f r k))
    (hadv : ∀ s a q, IsOutcome (π.start (fwd s) (.inr a)) q → ∀ e, q.2 ≠ .inl (.inl e)) :
    DeferrableR (simSCOver (V := V) π F) upd fwd A (memoHon sp (chanHon f))
      (memoAdvImp imp sp FA) nupd
      (fun p : MemoSt K V × St K => p.2.notices) (fun s p => Agree s p.2) where
  relays := simSCOver_relaysHonest π F hD.relays hreset hphase
  adv_step s t a := by
    rw [simSCOver_withSub_step_inr_any π F hF _ nullHon _ (fwd s) t a (hadv s a), hstep]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  adv_inv s p a q hag hq := by
    obtain ⟨m, t⟩ := p
    exact hD.adv_inv s t a _ hag (withSub_memoAdvImp_outcome A imp sp FA s m t a q hq)
  hon_pure p e := memoHon_pureNF sp (chanHon_pureNF f hf) p e
  hon_new p e := by
    obtain ⟨m, t⟩ := p
    obtain ⟨t', o, new, hH, hlog, hrest⟩ := hD.hon_step t e
    have ht' : t' = (honStep t e).1 := by
      have h0 : IsOutcome (honSys.step t e) (honStep t e) := isOutcome_pure_iff.mpr rfl
      rw [hH, isOutcome_pure_iff] at h0
      rw [← h0]
    refine ⟨new, fun q hq => ?_, fun s hs => (hrest s hs).1⟩
    have h2 := memoHon_chanHon_outcome sp f m t e q hq
    dsimp only
    rw [h2, ← ht']
    exact ⟨hlog, fun s hs => (hrest s hs).2⟩
  init_fwd := hD.init_fwd
  init_log := hD.init_log
  init_agree := hD.init_agree

end Transfer

/-! ## 5. The TLS stack -/

section TLS

open CatCrypt.Crypto.AKE.TLSSquare CatCrypt.Crypto.AKE.TLSSquareGDH CatCrypt.Crypto.AKE.TLSStack
open CatCrypt.Crypto.AKE.TLSSquareSigned (tlsSigBound)
open CatCrypt.Crypto.AKE.RecordView CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.AKE.X3DHSquarePrekey (mem_support_of_isOutcome_liftPMF')

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- **The TLS simulator forwards the honest port.** -/
theorem tlsSimProt_fwdHon (A : TLSAlg S W Tr VK SK Sig Sec) :
    FwdHon (tlsSimProt A) tlsFwd where
  honest p h q hq := by
    change IsOutcome (simStart A p (.inl h)) q at hq
    obtain ⟨a, ha, rfl⟩ := isOutcome_map_iff.mp hq
    obtain ⟨r, -, rfl⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp (mem_support_of_isOutcome_liftPMF' ha)
    exact ⟨rfl, rfl⟩
  advDec p a q h hq := by
    rw [simStart_inr] at hq
    obtain ⟨r, -, rfl⟩ := isOutcome_map_iff.mp hq
    rcases r with ⟨_, _ | _⟩ <;> simp

/-- An adversary step of the TLS simulator over any two ports on a common state is the step of
its adversary half over the adversary port. -/
theorem tlsSimProt_adv_step_any (A : TLSAlg S W Tr VK SK Sig Sec) {τ : Type}
    (FHK : Sys τ HEv (HOut (TKey Sec))) (FA : Sys τ (AEv (TKey Sec)) AOut)
    (s : TSimSt S W Tr VK SK Sig Sec) (t : τ) (a : TEv W Tr Sig Sec) :
    ((tlsSimProt A).withSub (Sys.ofPorts FHK FA)).step (simReset s, t) (.inr a) =
      SPComp.map (fun q => ((simReset q.1.1, q.1.2), .inr q.2))
        (((simProtA A).withSub FA).step (s, t) a) := by
  rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
    MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStart_inr]
  have hA : simActA A (simReset s) a = simActA A s a := rfl
  simp only [hA, simProtA, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨s', g | o⟩ := r
  · cases hp : s'.2.2 <;>
      simp [tlsSimProt, fwdOut, simReset, AKE.TLSSquare.advOut, hp, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind]
  · simp [simReset, SPComp.pure_bind]

/-- The TLS simulator over the channel, running with the two port halves of the memo under
`srvImp`, neither touches the heap nor fails. -/
theorem tlsSC_memo_world_pureNF (A : TLSAlg S W Tr VK SK Sig Sec)
    (realV : TKey Sec → SPComp V) (idealV : SPComp V) (hR : ∀ k, PureNF (realV k))
    (hI : PureNF idealV) :
    ∀ u e, PureNF (((simSCOver (V := V) (tlsSimProt A) tlsFwd).withSub
      (Sys.ofPorts (memoHon (KeySplit.trivial (TKey Sec))
          (chanHon (scViewK (KeySplit.trivial (TKey Sec)) realV fun _ => idealV)))
        (memoAdvImp srvImp (KeySplit.trivial (TKey Sec)) (advSysImp srvImp true fun p =>
          SPComp.pure ((KeySplit.trivial (TKey Sec)).ph p))))).step u e) := by
  refine withSub_pureNF _ _ (fun t g => ?_) (fun s e => ?_) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _)
  · rcases g with h | a
    · rw [Sys.ofPorts_step_inl]
      refine PureNF.map _ (memoHon_pureNF _ (chanHon_pureNF _ (fun r k => ?_)) t h)
      unfold scViewK
      split
      · exact hI
      · exact hR k
    · rw [Sys.ofPorts_step_inr]
      exact PureNF.map _ (memoAdvImp_pureNF _ _ (advSysImp_pureNF_of _ _ _
        (fun _ => pureNF_pure _)) t a)
  · unfold simSCOver
    dsimp only
    exact PureNF.map _ (simStart_pureNF A s e)

variable (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **The bound of the TLS stack with one transcript per context** at an environment `Z`: at
the environment `Zk` reduced through the sharing layer, the EUF-CMA bound, the gap
Diffie–Hellman bound and the collision bound of the handshake; `rounds / |TKey Sec|` for the
collisions of fresh keys; the probability that the run of the sharing layer over the TLS
simulator over `F_AKEImp … srvImp` reaches a mixed context; and, at the environment `Z₁` reduced
through the simulator and the memo, over the keys `i` below the number of activations of `Z₁`,
the record bound `recBound` at the single-stage distinguisher of the reduction
`hopRedImp i Z₁`. -/
noncomputable def tlsBound₁ (P : Finset PartyId) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  let realV := recRealView D tk nce hd L Sch
  let idealV := recIdealView (Pt := Pt) (Ct := Ct) L Sch
  let Zk := (shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec) realV
    fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).reduceEnv Z
  let Z₁ := (linkMemoImp (K := TKey Sec) (V := V) srvImp (KeySplit.trivial (TKey Sec))).reduceEnv
    ((simSCOver (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd).reduceEnv (.inr .idle) Z)
  tlsSigBound (tlsDHAlg G Sg trs) P
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk) +
    tlsGdhBound G Sg trs Zk.input.rounds
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk) +
    tlsCollBound S Zk.input.rounds +
    (Z.input.rounds * (Fintype.card (TKey Sec) : ℝ≥0∞)⁻¹ +
      prBad ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec) realV
          fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        ((tlsSimProt (tlsDHAlg G Sg trs)).withSub
          (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)))
        (fun u => mixedB u.2.2) Z) +
    ∑ i ∈ Finset.range Z₁.input.rounds,
      recBound D tk nce hd L Sch (cdUnitDist
        (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i Z₁))

/-- **TLS 1.3 behind the sharing layer realizes the transcript functionality with the
impersonation predicate `srvImp`.**

*Ideal functionality.* `F_SC₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch)`:
the view functionality `F_SCImp srvImp` behind the memo under `srvImp`. The two partners of a
completed session read one ideal record view; a session exposed by corruption or compromised by
`impersonate` reads the real record view of its context and adversary key, once per context and
key.

*Real world.* The TLS 1.3 handshake `tlsRealOf (tlsDHAlg G Sg trs)` behind the sharing layer,
which runs the record layer once per context and session key.

*Simulator.* `tlsChanSim`.

*Bound.* `tlsBound₁`. -/
theorem tls_stack_realizes_FSC₁ (hT : TrInj trs) (P : Finset PartyId)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    RealizesSim ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealOf (tlsDHAlg G Sg trs)))
      (F_SC₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsChanSim (tlsDHAlg G Sg trs))
      (tlsBound₁ G Sg trs P D tk nce hd L Sch) := by
  have hR := (recViews_pureNF D tk nce hd L Sch).1
  have hI := (recViews_pureNF (Pt := Pt) (Ct := Ct) D tk nce hd L Sch).2
  have hfresh : (KeySplit.trivial (TKey Sec)).fresh = fun _ => SPComp.sample (TKey Sec) := by
    funext p
    simp [KeySplit.fresh, KeySplit.trivial, SPComp.map, SPComp.bind_pure]
  have hG := simSCOver_memoImp_indist (KeySplit.trivial (TKey Sec))
    (recRealView D tk nce hd L Sch) (fun _ => recIdealView L Sch)
    (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd srvImp hR (fun _ => hI)
  rw [hfresh] at hG
  have h := shareStackImp_realizes_of_memo srvImp (KeySplit.trivial (TKey Sec))
    (fun _ => SPComp.sample (TKey Sec)) (fun _ _ _ => rfl) (fun _ => (pureNF_sample _).2)
    avoids_sample (tlsRealOf (tlsDHAlg G Sg trs)) (tlsSimProt (tlsDHAlg G Sg trs))
    (tlsSimProt_opaque _) tlsFwd (tlsSimProt_isFwd _) (tlsSimProt_fwdHon _)
    (tls_realizesSim_gapDH G Sg trs hT P) (recRealView D tk nce hd L Sch) hR
    (F_SC₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch)) hG
  intro ζ Z
  refine (h ζ Z).trans ?_
  simp only [tlsBound₁, memoBoundImp]
  gcongr with i hi
  rw [cdAdvantage_unit_eq _ _ _ (SPComp.bind_isPure (pureNF_sample _).1 fun k => (hR k).1) hI.1]
  exact advantageA_rec_le D tk nce hd L Sch hn _

/-- **The TLS stack with one transcript per context realizes the transcript functionality with
a notice log behind the TLS simulator on the adversary port** (genuine UC), with the bound of
`tls_stack_realizes_FSC₁`. -/
theorem tls_stack_ucRealizes_FSCN₁ (hT : TrInj trs) (P : Finset PartyId)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    UCRealizes scHonView
      ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealOf (tlsDHAlg G Sg trs)))
      (F_SCN₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsSimA (tlsDHAlg G Sg trs)) (tlsSimA (tlsDHAlg G Sg trs)).opaque_eqView
      (tlsBound₁ G Sg trs P D tk nce hd L Sch) := by
  have hR := (recViews_pureNF D tk nce hd L Sch).1
  have hI := (recViews_pureNF (Pt := Pt) (Ct := Ct) D tk nce hd L Sch).2
  have hD := simSCOver_memoImp_deferrableR (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd
    (tlsSimProt_isFwd _)
    (tlsSimProt_deferrable_at _ fun p => SPComp.pure ((KeySplit.trivial (TKey Sec)).ph p))
    (fun FHK FA' s t a => tlsSimProt_adv_step_any _ FHK FA' s t a)
    (fun _ => rfl) (fun _ => rfl) srvImp (KeySplit.trivial (TKey Sec))
    (scViewK (KeySplit.trivial (TKey Sec)) (recRealView D tk nce hd L Sch)
      fun _ => recIdealView L Sch) (fun r k => by
      unfold scViewK
      split
      · exact hI
      · exact hR k)
    (fun s a q hq e => by
      rw [simStart_inr] at hq
      obtain ⟨r, -, rfl⟩ := isOutcome_map_iff.mp hq
      rcases r with ⟨_, _ | _⟩ <;> simp)
  have hreal : Realizes
      ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealOf (tlsDHAlg G Sg trs)))
      ((simSCOver (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd).withSub
        (Sys.ofPorts (memoHon (KeySplit.trivial (TKey Sec))
            (chanHon (scViewK (KeySplit.trivial (TKey Sec)) (recRealView D tk nce hd L Sch)
              fun _ => recIdealView L Sch)))
          (memoAdvImp srvImp (KeySplit.trivial (TKey Sec)) (advSysImp srvImp true fun p =>
            SPComp.pure ((KeySplit.trivial (TKey Sec)).ph p)))))
      (tlsBound₁ G Sg trs P D tk nce hd L Sch) := by
    have h := tls_stack_realizes_FSC₁ G Sg trs hT P D tk nce hd L hn Sch
    unfold F_SC₁Imp at h
    rw [F_SC₁ImpK_eq_ofPorts] at h
    exact h
  exact hD.ucRealizes noticeUpd_pureNF
    (memoAdvImp_pureNF _ _ (advSysImp_pureNF_of _ _ _ fun _ => pureNF_pure _))
    (simProtA_start_pureNF _) (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)
    (tlsSC_memo_world_pureNF _ _ _ hR hI) .ack scHonView hreal

end TLS

end CatCrypt.Crypto.UCChanSMTLS
