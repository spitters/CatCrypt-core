/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCChanStack
public import CatCryptCore.Crypto.UCX3DHDefer
public import CatCryptCore.Crypto.Messaging.SignalStackShared

/-!
# `UCRealizes` for the Signal stack with the transcript functionality `F_SC₁`

`F_SC₁K sp realV idealD = (linkMemoK sp).withSub (F_SCK sp realV idealD)` is a memo over the view
functionality: a `getKey` of a session with a stored transcript answers the transcript and calls
the adversary idle event below; every other event passes, and the shadow of the memo advances.
The deferral `DeferrableR` of `UCChanStack` is stated over `Sys.ofPorts FH FA`, so the memo is
split into two port halves over the state `MemoSt K V × St K`: `memoHon sp FH` and
`memoAdv sp FA`, with `linkMemoK_withSub_ofPorts`. The log is the notice list of the second
component, and the agreement is that of the key exchange on the second component.

The simulator on the adversary port is `x3dhSimA G`, and the bound is `signalBound₁` of
`signal_stack_realizes_FSC₁`.

## Main results

- `linkMemoK_withSub_ofPorts`: the memo over a system of two ports is the system of its two
  port halves.
- `simSCOver_memo_deferrableR`: the channel simulator defers over the memo with a notice log.
- `signal_stack_ucRealizes_FSCN₁`: the Signal stack realizes `F_SCN₁` behind the X3DH simulator.

References: R. Canetti, P. Jain, M. Swanberg, M. Varia, *Universally composable end-to-end secure
messaging*, CRYPTO 2022, Figures 3 and 4 (`F_SM`); R. Canetti, H. Krawczyk, *Universally
composable notions of key exchange and secure channels*, Eurocrypt 2002, Section 2.5.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCChanSM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.UCChanStack
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map PureNF.bind withSub_pureNF)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut)
open PubView (eqView)
open scoped ENNReal

/-! ## 1. The port halves of the memo -/

section Ports

variable {K V Ks D : Type} [Inhabited K] [Inhabited Ks]

/-- The honest output of an output of the memo; an adversary output reads as `ok`. -/
def honOut : HOut V ⊕ AOut → HOut V
  | .inl o => o
  | .inr _ => .ok

/-- **The honest half of the memo** over an honest port `FH`: `memoPreK sp` at the honest event,
then the step of `FH` when the memo passes the event, and no step below when the memo answers a
stored transcript; `memoPost` at the answer. -/
noncomputable def memoHon (sp : KeySplit K Ks D) (FH : Sys (St K) HEv (HOut V)) :
    Sys (MemoSt K V × St K) HEv (HOut V) where
  init := (MemoSt.init, FH.init)
  step p e :=
    match (memoPreK sp p.1 (.inl e)).2 with
    | .inl e' => SPComp.bind (FH.step p.2 e') fun q =>
        SPComp.pure (((memoPost (memoPreK sp p.1 (.inl e)).1 (.inl q.2)).1, q.1),
          honOut (memoPost (memoPreK sp p.1 (.inl e)).1 (.inl q.2)).2)
    | .inr _ =>
        SPComp.pure (((memoPost (memoPreK sp p.1 (.inl e)).1 (.inr .ack)).1, p.2),
          honOut (memoPost (memoPreK sp p.1 (.inl e)).1 (.inr .ack)).2)

/-- The memo after an adversary event: the shadow advances by `wNextK sp` with the stand-in of
the proposal of the event. -/
def memoAdvSt (sp : KeySplit K Ks D) (m : MemoSt K V) (a : AEv K) : MemoSt K V :=
  { m with sh := wNextK sp m.sh (.inr a) (sp.ph (propOf (.inr a))) }

/-- **The adversary half of the memo** over an adversary port `FA`: the step of `FA`, with the
shadow of the memo advanced. -/
noncomputable def memoAdv (sp : KeySplit K Ks D) (FA : Sys (St K) (AEv K) AOut) :
    Sys (MemoSt K V × St K) (AEv K) AOut where
  init := (MemoSt.init, FA.init)
  step p a := SPComp.map (fun q => ((memoAdvSt sp p.1 a, q.1), q.2)) (FA.step p.2 a)

/-- One-session run, a read with a stored transcript: the honest half answers the transcript and
changes neither the memo nor the state below. -/
theorem memoHon_getKey_hit (sp : KeySplit K Ks D) (FH : Sys (St K) HEv (HOut V))
    (m : MemoSt K V) (t : St K) (sid : SessionId) (pid : PartyId) (v : V)
    (h : m.look (sid, pid) = some v) :
    (memoHon sp FH).step (m, t) (.getKey sid pid) = SPComp.pure ((m, t), .key (some v)) := by
  simp [memoHon, memoPreK, memoPost, honOut, h]

/-- One-session run, the first read of a completed session with the key index `j`: the honest
half stores the transcript that the port below answers. -/
theorem memoHon_getKey_link (sp : KeySplit K Ks D) (FH : Sys (St K) HEv (HOut V))
    (m : MemoSt K V) (t : St K) (sid : SessionId) (pid : PartyId) (v : V) (j : ℕ)
    (h : m.look (sid, pid) = none) (hj : m.pendOf (sid, pid) = .link j)
    (hF : FH.step t (.getKey sid pid) = SPComp.pure (t, .key (some v))) :
    SPComp.map (fun q => (q.1.1.tl j, q.1.2, q.2)) ((memoHon sp FH).step (m, t) (.getKey sid pid)) =
      SPComp.pure (some v, t, .key (some v)) := by
  simp [memoHon, memoPreK, memoPost, honOut, h, hj, hF, SPComp.map, SPComp.pure_bind]

/-- One-session run, the start of a session: the state below is that of the honest port of the
channel, so the notice log grows as in `F_SCN`. -/
theorem memoHon_newSession (sp : KeySplit K Ks D) (f : Rec K → K → SPComp V)
    (m : MemoSt K V) (t : St K) (sid : SessionId) (pid peer : PartyId) (role : Role) :
    SPComp.map (fun q => (q.1.2, q.2))
        ((memoHon sp (chanHon f)).step (m, t) (.newSession sid pid peer role)) =
      SPComp.pure (addSession t (sid, pid) peer role, .ok) := by
  simp [memoHon, memoPreK, memoPost, honOut, chanHon, SPComp.map, SPComp.pure_bind]

omit [Inhabited K] in
/-- The memo keeps an honest output honest: `honOut` of its answer at an honest output is that
answer. -/
theorem memoPost_inl_honOut (m : MemoSt K V) (h : HOut V) :
    Sum.inl (honOut (memoPost m (.inl h)).2) = (memoPost m (.inl h)).2 := by
  unfold memoPost
  split
  · rfl
  · split
    · rfl
    · rfl
    · split <;> rfl
    · split <;> rfl

/-- A step of the memo over a system of two ports is the step of the system of the two halves.
The push of `memoPreK` and the pop of `memoPost` cancel at every memo state. -/
theorem linkMemoK_withSub_ofPorts_step (sp : KeySplit K Ks D) (FH : Sys (St K) HEv (HOut V))
    (FA : Sys (St K) (AEv K) AOut) (hidle : ∀ t, FA.step t .idle = SPComp.pure (t, .ack))
    (p : MemoSt K V × St K) (e : HEv ⊕ AEv K) :
    ((linkMemoK (K := K) (V := V) sp).withSub (Sys.ofPorts FH FA)).step p e =
      (Sys.ofPorts (memoHon sp FH) (memoAdv sp FA)).step p e := by
  obtain ⟨m, t⟩ := p
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) | a
  · -- library: `Hybrid.withSub`, `Sys.ofPorts_step_inl`; CJSV22 Fig. 3 (session start passes)
    simp [Hybrid.withSub, linkMemoK, memoPreK, memoPost, memoHon, honOut, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
  · -- library: `F_SC₁K_getKey_hit` pattern, `hidle`; CJSV22 Fig. 3 (a stored transcript is
    -- returned, a new one is recorded)
    cases hl : m.look (sid, pid) with
    | some v =>
      simp [Hybrid.withSub, linkMemoK, memoPreK, memoPost, memoHon, honOut, hl, hidle, SPComp.map,
        SPComp.pure_bind]
    | none =>
      simp only [Hybrid.withSub, linkMemoK, memoHon, Sys.ofPorts_step_inl, memoPreK, hl, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind, memoPost_inl_honOut]
  · -- library: `Sys.ofPorts_step_inr`, structure eta of `MemoSt`
    simp [Hybrid.withSub, linkMemoK, memoPreK, memoPost, memoAdv, memoAdvSt, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]

/-- **The port equation of the memo**: the memo over a system of two ports is the system of the
two halves, when the adversary port is idle at the idle event. -/
theorem linkMemoK_withSub_ofPorts (sp : KeySplit K Ks D) (FH : Sys (St K) HEv (HOut V))
    (FA : Sys (St K) (AEv K) AOut) (hidle : ∀ t, FA.step t .idle = SPComp.pure (t, .ack)) :
    (linkMemoK (K := K) (V := V) sp).withSub (Sys.ofPorts FH FA) =
      Sys.ofPorts (memoHon sp FH) (memoAdv sp FA) := by
  have h := funext fun p => funext fun e => linkMemoK_withSub_ofPorts_step sp FH FA hidle p e
  change Sys.mk _ _ = Sys.mk _ _
  congr 1

/-- The adversary half of the memo neither touches the heap nor fails when the port below does
not. -/
theorem memoAdv_pureNF (sp : KeySplit K Ks D) {FA : Sys (St K) (AEv K) AOut}
    (hFA : ∀ t g, PureNF (FA.step t g)) (p : MemoSt K V × St K) (a : AEv K) :
    PureNF ((memoAdv (V := V) sp FA).step p a) := by
  exact PureNF.map (fun q : St K × AOut => ((memoAdvSt (V := V) sp p.1 a, q.1), q.2))
    (hFA p.2 a)

/-- The honest half of the memo neither touches the heap nor fails when the port below does
not. -/
theorem memoHon_pureNF (sp : KeySplit K Ks D) {FH : Sys (St K) HEv (HOut V)}
    (hFH : ∀ t e, PureNF (FH.step t e)) (p : MemoSt K V × St K) (e : HEv) :
    PureNF ((memoHon sp FH).step p e) := by
  unfold memoHon
  dsimp only
  split
  · exact (hFH _ _).bind fun _ => pureNF_pure _
  · exact pureNF_pure _

/-- The outcomes of the honest half of the memo over the honest port of the channel have, below,
the state of the honest port of `F_AKE`. -/
theorem memoHon_chanHon_outcome (sp : KeySplit K Ks D) (f : Rec K → K → SPComp V)
    (m : MemoSt K V) (t : St K) (e : HEv) (q : (MemoSt K V × St K) × HOut V)
    (hq : IsOutcome ((memoHon sp (chanHon f)).step (m, t) e) q) : q.1.2 = (honStep t e).1 := by
  unfold memoHon at hq
  dsimp only at hq
  split at hq
  · rename_i e' he
    obtain ⟨q', hq', hq2⟩ := isOutcome_bind hq
    rw [isOutcome_pure_iff] at hq2
    subst hq2
    have hee : e' = e := by
      cases e <;> grind [memoPreK]
    subst hee
    exact chanHon_outcome_fst f t e' q' hq'
  · rw [isOutcome_pure_iff] at hq
    subst hq
    cases e <;> grind [memoPreK, honStep]

end Ports

/-! ## 2. The channel simulator defers over the memo -/

section Transfer

variable {K V Ks D AE R σ : Type} [Inhabited K] [Inhabited Ks]

/-- The outcomes of a multi-call hybrid over the adversary half of the memo project to its
outcomes over the adversary port. -/
theorem withSub_memoAdv_outcome {E O : Type} (A : MultiHybrid σ E O (AEv K) AOut)
    (sp : KeySplit K Ks D) (FA : Sys (St K) (AEv K) AOut) (s : σ) (m : MemoSt K V) (t : St K)
    (a : E) (q : (σ × (MemoSt K V × St K)) × O)
    (hq : IsOutcome ((A.withSub (memoAdv sp FA)).step (s, (m, t)) a) q) :
    IsOutcome ((A.withSub FA).step (s, t) a) ((q.1.1, q.1.2.2), q.2) := by
  have hstep : ∀ (p : MemoSt K V × St K) (g : AEv K),
      SPComp.map (fun q => (q.1.2, q.2)) ((memoAdv sp FA).step p g) = FA.step p.2 g := by
    intro p g
    simp only [memoAdv, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    exact SPComp.bind_pure _
  have h := MultiHybrid.withSub_stepMap A (fun p : MemoSt K V × St K => p.2) hstep (s, (m, t)) a
  rw [← h]
  exact isOutcome_map _ hq

omit [Inhabited K] in
/-- An adversary step of the channel simulator over any two ports on a common state is the
adversary step of the key-exchange simulator over the adversary port and any honest port, with
its output read by `outSC`. -/
theorem simSCOver_withSub_step_inr_any {τ : Type}
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (hF : IsFwd π F) (FH : Sys τ HEv (HOut V)) (FHK : Sys τ HEv (HOut K))
    (FA : Sys τ (AEv K) AOut) (s : σ) (t : τ) (a : AE)
    (hadv : ∀ q, IsOutcome (π.start s (.inr a)) q → ∀ e, q.2 ≠ .inl (.inl e)) :
    ((simSCOver (V := V) π F).withSub (Sys.ofPorts FH FA)).step (s, t) (.inr a) =
      SPComp.map (fun x => (x.1, outSC x.2))
        ((π.withSub (Sys.ofPorts FHK FA)).step (s, t) (.inr a)) := by
  rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
    MultiHybrid.withSub_step_of_fuel_eq_zero _ _ hF.fuel_eq]
  simp only [simSCOver, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  refine bind_congr_isOutcome fun r hr => ?_
  obtain ⟨s', (e | g) | o⟩ := r
  · exact absurd rfl (hadv _ hr e)
  · simp only [decK, Sum.elim_inl, Sys.ofPorts_step_inr, hF.finish_eq, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    refine bind_congr_isOutcome fun q _ => ?_
    cases F.phase s' <;> rfl
  · rcases o with o | o <;> simp only [decK, outSC, Sum.elim_inr, SPComp.pure_bind]

/-- An honest port with key outputs that is never called on an adversary event. -/
noncomputable def nullHon : Sys (MemoSt K V × St K) HEv (HOut K) where
  init := (MemoSt.init, initSt)
  step p _ := SPComp.pure (p, .ok)

omit [Inhabited K] in
/-- The honest port of a channel neither touches the heap nor fails when its views do not. -/
theorem chanHon_pureNF (f : Rec K → K → SPComp V) (hf : ∀ r k, PureNF (f r k)) (t : St K)
    (e : HEv) : PureNF ((chanHon f).step t e) := by
  cases e with
  | newSession sid pid peer role => exact pureNF_pure _
  | getKey sid pid =>
    exact PureNF.map _ (Messaging.SignalStackUC.chanOut_pureNF (fun r k => hf r k) t _)

/-- **The channel simulator defers over the memo** with a notice log, when the simulator of the
key exchange defers over `F_AKE` with the adversary port `FA` and its adversary step is that of
its adversary half over every adversary port. The log is the notice list of the state below the
memo, and the agreement is that of the key exchange on that state. -/
theorem simSCOver_memo_deferrableR (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (hF : IsFwd π F) {upd : σ → HEv → SPComp σ} {fwd : σ → σ}
    {A : MultiHybrid σ AE R (AEv K) AOut} {FA : Sys (St K) (AEv K) AOut}
    {nupd : σ → Notice → SPComp σ} {Agree : σ → St K → Prop}
    (hD : MultiHybrid.Deferrable π upd fwd A honSys FA nupd St.notices Agree)
    (hstep : ∀ (FHK : Sys (MemoSt K V × St K) HEv (HOut K))
      (FA' : Sys (MemoSt K V × St K) (AEv K) AOut) s t a,
      (π.withSub (Sys.ofPorts FHK FA')).step (fwd s, t) (.inr a) =
        SPComp.map (fun q => ((fwd q.1.1, q.1.2), .inr q.2)) ((A.withSub FA').step (s, t) a))
    (hreset : ∀ s, F.reset (fwd s) = fwd s) (hphase : ∀ s, F.phase (fwd s) = none)
    (sp : KeySplit K Ks D) (f : Rec K → K → SPComp V) (hf : ∀ r k, PureNF (f r k))
    (hadv : ∀ s a q, IsOutcome (π.start (fwd s) (.inr a)) q → ∀ e, q.2 ≠ .inl (.inl e)) :
    DeferrableR (simSCOver (V := V) π F) upd fwd A (memoHon sp (chanHon f)) (memoAdv sp FA) nupd
      (fun p : MemoSt K V × St K => p.2.notices) (fun s p => Agree s p.2) where
  relays := simSCOver_relaysHonest π F hD.relays hreset hphase
  adv_step s t a := by
    rw [simSCOver_withSub_step_inr_any π F hF _ nullHon _ (fwd s) t a (hadv s a), hstep]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  adv_inv s p a q hag hq := by
    obtain ⟨m, t⟩ := p
    exact hD.adv_inv s t a _ hag (withSub_memoAdv_outcome A sp FA s m t a q hq)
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

/-! ## 3. The transcript functionality with a notice log -/

section Func

variable {K V Ks D : Type} [Inhabited K] [Inhabited Ks]

/-- **The transcript functionality with a datum and a notice log** `F_SCN₁K`: the two port halves
of `F_SC₁K sp realV idealD` with the log port of `F_AKEN`, on which the adversary reads the
notices of all sessions started so far. -/
noncomputable def F_SCN₁K (sp : KeySplit K Ks D) (realV : K → SPComp V) (idealD : D → SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  Sys.withLog (memoHon sp (chanHon (scViewK sp realV idealD)))
    (memoAdv sp (advSysImp (fun _ => false) true fun p => SPComp.pure (sp.ph p)))
    (fun p => p.2.notices)

/-- **The transcript functionality with a notice log** `F_SCN₁`: `F_SCN₁K` at the split without a
datum. -/
noncomputable def F_SCN₁ (realV : K → SPComp V) (idealV : SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  F_SCN₁K (KeySplit.trivial K) realV fun _ => idealV

/-- `F_SC₁K` is the system of the two port halves of the memo over the ports of `F_SCK`. -/
theorem F_SC₁K_eq_ofPorts (sp : KeySplit K Ks D) (realV : K → SPComp V)
    (idealD : D → SPComp V) :
    F_SC₁K sp realV idealD =
      Sys.ofPorts (memoHon sp (chanHon (scViewK sp realV idealD)))
        (memoAdv sp (advSysImp (fun _ => false) true fun p => SPComp.pure (sp.ph p))) := by
  unfold F_SC₁K F_SCK F_SCImpK
  exact linkMemoK_withSub_ofPorts sp _ _ fun _ => rfl

/-- The log port of `F_SCN₁` returns the notices of the state below the memo. -/
theorem F_SCN₁_step_notices (realV : K → SPComp V) (idealV : SPComp V)
    (p : MemoSt K V × St K) :
    (F_SCN₁ realV idealV).step p (.inr (.inr ())) = SPComp.pure (p, .inr (.inr p.2.notices)) :=
  Sys.withLog_step_log _ _ _ p

end Func

/-! ## 4. The Signal stack -/

section X3DH

open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Messaging CatCrypt.Crypto.Messaging.SignalStack
open CatCrypt.Crypto.Assumptions

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- An adversary step of the X3DH simulator over any two ports on a common state is the step of
its adversary half over the adversary port. -/
theorem simProt_adv_step_any {τ : Type} (FHK : Sys τ HEv (HOut K)) (FA : Sys τ (AEv K) AOut)
    (s : SimSt S W K) (t : τ) (a : RAEv W) :
    ((simProt (K := K) G).withSub (Sys.ofPorts FHK FA)).step (simFwd s, t) (.inr a) =
      SPComp.map (fun q => ((simFwd q.1.1, q.1.2), .inr q.2))
        (((simProtA G).withSub FA).step (s, t) a) := by
  rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
    MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStart_inr]
  have hA : simActA G (simFwd s) a = simActA G s a := rfl
  simp only [hA, simProtA, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨s', g | o⟩ := r
  · cases hp : s'.2.2 <;>
      simp [simProt, simOut, simFwd, AKE.X3DHSquare.advOut, hp, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind]
  · simp [simFwd, SPComp.pure_bind]

/-- The X3DH simulator over the channel, running with the two port halves of the memo, neither
touches the heap nor fails. -/
theorem simSC_memo_world_pureNF {V : Type} (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, PureNF (realV k)) (hI : PureNF idealV) :
    ∀ u e, PureNF (((simSC (V := V) G).withSub
      (Sys.ofPorts (memoHon (KeySplit.trivial K)
          (chanHon (scViewK (KeySplit.trivial K) realV fun _ => idealV)))
        (memoAdv (KeySplit.trivial K) (advSysImp (fun _ => false) true fun p =>
          SPComp.pure ((KeySplit.trivial K).ph p))))).step u e) := by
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
      exact PureNF.map _ (memoAdv_pureNF _ (advSysImp_pureNF_of _ _ _
        (fun _ => pureNF_pure _)) t a)
  · unfold simSC simSCOver
    dsimp only
    exact PureNF.map _ (simStart_pureNF (K := K) G s e)

variable {Sc Msg Key Sa M Ct : Type} [SampleableType M] [SampleableType Ct]

/-- **The Signal stack with one transcript per context realizes the transcript functionality with
a notice log behind the X3DH simulator on the adversary port** (genuine UC), with the bound of
`signal_stack_realizes_FSC₁`. -/
theorem signal_stack_ucRealizes_FSCN₁ (P : Finset PartyId) {C : CKADef Sc Msg Key}
    (hC : CKAPureNF C) (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa))
    (D : AEADDef M Ct) (msgs : List (List (M × M))) :
    UCRealizes scHonView
      ((shareLayer (AE := RAEv W) (R := ROut S W K) (smRealAt C R Gp D msgs)
        fun k => (smRealAt_pureNF hC R Gp D msgs k).2).withSub (x3dhReal (K := K) G))
      (F_SCN₁ (smRealAt C R Gp D msgs) (sm_ideal C msgs)) (x3dhSimA G)
      (x3dhSimA (K := K) G).opaque_eqView (signalBound₁ G P C R Gp D msgs hC) := by
  have hR := fun k => smRealAt_pureNF hC R Gp D msgs k
  have hD := simSCOver_memo_deferrableR (V := SMView Msg Ct) (simProt G) x3dhFwd (simProt_isFwd G)
    (simProt_deferrable_at G fun p => SPComp.pure ((KeySplit.trivial K).ph p))
    (fun FHK FA' s t a => simProt_adv_step_any G FHK FA' s t a)
    (fun _ => rfl) (fun _ => rfl) (KeySplit.trivial K)
    (scViewK (KeySplit.trivial K) (smRealAt C R Gp D msgs) fun _ => sm_ideal C msgs) (fun r k => by
      unfold scViewK
      split
      · exact sm_ideal_pureNF hC msgs
      · exact hR k)
    (fun s a q hq e => by
      rw [simStart_inr] at hq
      obtain ⟨r, -, rfl⟩ := isOutcome_map_iff.mp hq
      rcases r with ⟨_, _ | _⟩ <;> simp)
  have hreal : Realizes
      ((shareLayer (AE := RAEv W) (R := ROut S W K) (smRealAt C R Gp D msgs)
        fun k => (smRealAt_pureNF hC R Gp D msgs k).2).withSub (x3dhReal (K := K) G))
      ((simSC (V := SMView Msg Ct) G).withSub
        (Sys.ofPorts (memoHon (KeySplit.trivial K)
            (chanHon (scViewK (KeySplit.trivial K) (smRealAt C R Gp D msgs)
              fun _ => sm_ideal C msgs)))
          (memoAdv (KeySplit.trivial K) (advSysImp (fun _ => false) true fun p =>
            SPComp.pure ((KeySplit.trivial K).ph p)))))
      (signalBound₁ G P C R Gp D msgs hC) := by
    have h := signal_stack_realizes_FSC₁ G P hC R Gp D msgs
    unfold F_SC₁ at h
    rw [F_SC₁K_eq_ofPorts] at h
    exact h
  exact hD.ucRealizes noticeUpd_pureNF
    (memoAdv_pureNF _ (advSysImp_pureNF_of _ _ _ fun _ => pureNF_pure _))
    (simProtA_start_pureNF G) (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)
    (simSC_memo_world_pureNF G _ _ hR (sm_ideal_pureNF hC msgs)) .ack scHonView hreal

end X3DH

end CatCrypt.Crypto.UCChanSM
