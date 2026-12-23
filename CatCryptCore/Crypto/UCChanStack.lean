/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCX3DHDefer
public import CatCryptCore.Crypto.UCTLSDefer
public import CatCryptCore.Crypto.AKE.TLSStack

/-!
# The secure channel with a notice log, and `UCRealizes` for the Signal and TLS stacks

`F_SCN` is the view functionality `F_SC` with the log port of `F_AKEN`: the adversary reads the
notices of all sessions started so far. The honest port of `F_SC` samples the view of a session
on `getKey`, so the deferral `MultiHybrid.Deferrable`, whose honest port is deterministic, does
not apply; `DeferrableR` asks only that the honest step is pure, that its outcomes extend the log
by notices fixed by the state and the event, and that they keep the agreement.

The channel simulator `simSCOver π F` relays the honest port when `π` does, and its adversary
half is the adversary half of `π`. So the simulators on the adversary port are the committed
`x3dhSimA G` and `tlsSimA A`, and the bounds are those of `signal_stack_realizes_FSC` and
`tls_stack_realizes_FSC`.

## Main results

* `DeferrableR`: the data of a deferral over an honest port with random outputs.
* `simSCOver_deferrableR`: the channel simulator over a deferrable key-exchange simulator is
  `DeferrableR`.
* `signal_stack_ucRealizes_FSCN`: the Signal stack realizes the secure channel with a notice log.
* `tls_stack_ucRealizes_FSCN`: the TLS stack realizes the secure channel with a notice log.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCChanStack

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map PureNF.bind withSub_pureNF)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut)
open PubView (eqView)
open scoped ENNReal

/-! ## 1. Deferral over an honest port with random outputs -/

section DeferR

variable {σ τ EH OH EA OA EA' N : Type} {OA' : Type}

/-- **The data of a deferral over an honest port with random outputs.** As
`MultiHybrid.Deferrable`, except that a step of the honest port `FH` neither touches the heap
nor fails, and each of its outcomes extends the log by the same notices `new` and keeps the
agreement after the catch-up on `new`. -/
structure DeferrableR (S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA'))
    (upd : σ → EH → SPComp σ) (fwd : σ → σ) (A : MultiHybrid σ EA OA EA' OA')
    (FH : Sys τ EH OH) (FA : Sys τ EA' OA') (nupd : σ → N → SPComp σ) (log : τ → List N)
    (Agree : σ → τ → Prop) : Prop where
  /-- `S` relays the honest port unchanged, with the update `upd`. -/
  relays : S.RelaysHonest id upd fwd
  /-- On an adversary event, `S` from a forwarding state steps as `A` over the adversary
  port. -/
  adv_step : ∀ s t a, (S.withSub (Sys.ofPorts FH FA)).step (fwd s, t) (.inr a) =
    SPComp.map (fun q => ((fwd q.1.1, q.1.2), .inr q.2)) ((A.withSub FA).step (s, t) a)
  /-- A step of `A` over the adversary port keeps the agreement and the log. -/
  adv_inv : ∀ s t a q, Agree s t → IsOutcome ((A.withSub FA).step (s, t) a) q →
    Agree q.1.1 q.1.2 ∧ log q.1.2 = log t
  /-- A step of the honest port neither touches the heap nor fails. -/
  hon_pure : ∀ t e, PureNF (FH.step t e)
  /-- A step of the honest port appends the notices `new` at each outcome; from agreeing
  states, the update of `S` is the catch-up on `new`, which keeps the agreement. -/
  hon_new : ∀ t e, ∃ new : List N,
    (∀ q, IsOutcome (FH.step t e) q → log q.1 = log t ++ new ∧
      ∀ s, Agree s t → ∀ s', IsOutcome (MultiHybrid.catchUp nupd s new) s' → Agree s' q.1) ∧
    ∀ s, Agree s t →
      SPComp.map fwd (upd (fwd s) e) = SPComp.map fwd (MultiHybrid.catchUp nupd s new)
  /-- The initial state of `A` is the initial state of `S`, up to `fwd`. -/
  init_fwd : fwd A.init = S.init
  /-- The log is empty initially. -/
  init_log : log FH.init = []
  /-- The initial states agree. -/
  init_agree : Agree A.init FH.init

variable {S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA')}
  {upd : σ → EH → SPComp σ} {fwd : σ → σ} {A : MultiHybrid σ EA OA EA' OA'}
  {FH : Sys τ EH OH} {FA : Sys τ EA' OA'} {nupd : σ → N → SPComp σ} {log : τ → List N}
  {Agree : σ → τ → Prop}

/-- A deferral over a deterministic honest port is a deferral over an honest port with random
outputs. -/
theorem DeferrableR.of_deferrable (h : MultiHybrid.Deferrable S upd fwd A FH FA nupd log Agree) :
    DeferrableR S upd fwd A FH FA nupd log Agree where
  relays := h.relays
  adv_step := h.adv_step
  adv_inv := h.adv_inv
  hon_pure t e := by
    obtain ⟨t', o, new, hF, -⟩ := h.hon_step t e
    rw [hF]; exact pureNF_pure _
  hon_new t e := by
    obtain ⟨t', o, new, hF, hlog, hrest⟩ := h.hon_step t e
    refine ⟨new, fun q hq => ?_, fun s hs => (hrest s hs).1⟩
    rw [hF] at hq
    obtain rfl := isOutcome_pure hq
    exact ⟨hlog, fun s hs => (hrest s hs).2⟩
  init_fwd := h.init_fwd
  init_log := h.init_log
  init_agree := h.init_agree

/-- **The step condition of the kernel of the deferral** over an honest port with random
outputs. -/
theorem DeferrableR.kernel_step (h : DeferrableR S upd fwd A FH FA nupd log Agree)
    (hnupd : ∀ s n, PureNF (nupd s n)) (o₀ : OA)
    (p : (Unit × (σ × ℕ × Option EA)) × τ) (e : EH ⊕ EA)
    (hp : MultiHybrid.DeferInv nupd log Agree p) :
    SPComp.bind (MultiHybrid.deferKernel fwd nupd log p) (fun u =>
        (S.withSub (Sys.ofPorts FH FA)).step u e) =
      SPComp.bind ((((MultiHybrid.idSim EH OH).tensor
        (A.defer nupd (fun s n => (hnupd s n).2) o₀)).withSub
        (Sys.withLog FH FA log)).step p e) fun x =>
          SPComp.map (fun u => (u, x.2)) (MultiHybrid.deferKernel fwd nupd log x.1) := by
  obtain ⟨⟨u, s, m, pa⟩, t⟩ := p
  obtain ⟨hm, hag⟩ := hp
  dsimp only at hm hag
  rcases e with e | a
  · obtain ⟨new, hnew, hupd⟩ := h.hon_new t e
    have hL : ∀ s', IsOutcome (MultiHybrid.catchUp nupd s ((log t).drop m)) s' →
        (S.withSub (Sys.ofPorts FH FA)).step (fwd s', t) (.inl e) =
          SPComp.bind (MultiHybrid.catchUp nupd s' new) fun s₂ =>
            SPComp.map (fun q => ((fwd s₂, q.1), (Sum.inl q.2 : OH ⊕ OA))) (FH.step t e) := by
      intro s' hs'
      rw [h.relays.withSub_step_inl _ FH (fun _ _ => rfl), id]
      have h1 := congrArg (fun c => SPComp.bind c fun x =>
        SPComp.map (fun q => ((x, q.1), (Sum.inl q.2 : OH ⊕ OA))) (FH.step t e))
        (hupd s' (hag s' hs'))
      simpa only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] using h1
    have hR : ∀ q, IsOutcome (FH.step t e) q →
        MultiHybrid.catchUp nupd s ((log q.1).drop m) =
          SPComp.bind (MultiHybrid.catchUp nupd s ((log t).drop m)) fun s' =>
            MultiHybrid.catchUp nupd s' new := by
      intro q hq
      rw [(hnew q hq).1, List.drop_append_of_le_length hm, MultiHybrid.catchUp_append]
    simp only [MultiHybrid.deferKernel, MultiHybrid.deferWorld_step_inl, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    rw [bind_congr_isOutcome hL]
    rw [bind_congr_isOutcome (c := FH.step t e) fun q hq => by rw [hR q hq]]
    simp only [SPComp.map, SPComp.bind_assoc]
    have hFH := (h.hon_pure t e).1
    refine Eq.trans ?_ (SPComp.isPure_bind_comm_left (FH.step t e)
      (MultiHybrid.catchUp nupd s ((log t).drop m)) (fun q a =>
        SPComp.bind (MultiHybrid.catchUp nupd a new) fun a' =>
          SPComp.pure ((fwd a', q.1), (Sum.inl q.2 : OH ⊕ OA))) hFH).symm
    refine bind_congr_isOutcome fun a _ => ?_
    exact (SPComp.isPure_bind_comm_left (FH.step t e) (MultiHybrid.catchUp nupd a new)
      (fun q a' => SPComp.pure ((fwd a', q.1), (Sum.inl q.2 : OH ⊕ OA))) hFH).symm
  · rw [MultiHybrid.deferWorld_step_inr]
    simp only [MultiHybrid.deferKernel, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine bind_congr_isOutcome fun s' hs' => ?_
    rw [h.adv_step]
    simp only [SPComp.map]
    refine bind_congr_isOutcome fun q hq => ?_
    obtain ⟨-, hl⟩ := h.adv_inv s' t a q (hag s' hs') hq
    simp [hl, MultiHybrid.catchUp, SPComp.pure_bind]

/-- The steps of the forwarded honest port beside the deferred simulator keep the invariant of
the deferral, over an honest port with random outputs. -/
theorem DeferrableR.inv_step (h : DeferrableR S upd fwd A FH FA nupd log Agree)
    (hnupd : ∀ s n, PureNF (nupd s n)) (o₀ : OA)
    (p : (Unit × (σ × ℕ × Option EA)) × τ) (e : EH ⊕ EA)
    (hp : MultiHybrid.DeferInv nupd log Agree p)
    (x : ((Unit × (σ × ℕ × Option EA)) × τ) × (OH ⊕ OA))
    (hx : IsOutcome ((((MultiHybrid.idSim EH OH).tensor
      (A.defer nupd (fun s n => (hnupd s n).2) o₀)).withSub
      (Sys.withLog FH FA log)).step p e) x) : MultiHybrid.DeferInv nupd log Agree x.1 := by
  obtain ⟨⟨u, s, m, pa⟩, t⟩ := p
  obtain ⟨hm, hag⟩ := hp
  dsimp only at hm hag
  rcases e with e | a
  · obtain ⟨new, hnew, -⟩ := h.hon_new t e
    rw [MultiHybrid.deferWorld_step_inl] at hx
    obtain ⟨y, hy, rfl⟩ := isOutcome_map_iff.mp hx
    obtain ⟨hlog, hag'⟩ := hnew y hy
    refine ⟨?_, fun s' hs' => ?_⟩
    · change m ≤ (log y.1).length
      rw [hlog, List.length_append]
      omega
    · change IsOutcome (MultiHybrid.catchUp nupd s ((log y.1).drop m)) s' at hs'
      rw [hlog, List.drop_append_of_le_length hm, MultiHybrid.catchUp_append] at hs'
      obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
      exact hag' s₁ (hag s₁ h₁) s' h₂
  · rw [MultiHybrid.deferWorld_step_inr] at hx
    obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hx
    obtain ⟨q, hq, rfl⟩ := isOutcome_map_iff.mp h₂
    obtain ⟨hA, hl⟩ := h.adv_inv s₁ t a q (hag s₁ h₁) hq
    refine ⟨?_, fun s' hs' => ?_⟩
    · change (log t).length ≤ (log q.1.2).length
      rw [hl]
    · change IsOutcome (MultiHybrid.catchUp nupd q.1.1
        ((log q.1.2).drop (log t).length)) s' at hs'
      rw [hl, List.drop_length] at hs'
      obtain rfl := isOutcome_pure hs'
      exact hA

/-- **The deferral over an honest port with random outputs**: the two worlds are at
distance `0`. -/
theorem DeferrableR.realizes (h : DeferrableR S upd fwd A FH FA nupd log Agree)
    (hnupd : ∀ s n, PureNF (nupd s n)) (hFA : ∀ t g, PureNF (FA.step t g))
    (hAs : ∀ s a, PureNF (A.start s a)) (hAr : ∀ s o, PureNF (A.resume s o))
    (hAf : ∀ s o, PureNF (A.finish s o))
    (hS : ∀ u e, PureNF ((S.withSub (Sys.ofPorts FH FA)).step u e)) (o₀ : OA) :
    Realizes (S.withSub (Sys.ofPorts FH FA))
      (((MultiHybrid.idSim EH OH).tensor
        (A.defer nupd (fun s n => (hnupd s n).2) o₀)).withSub
        (Sys.withLog FH FA log)) (fun _ _ => 0) := by
  refine fun ζ => (realizes_zero_of_kernel _ _ (MultiHybrid.deferKernel fwd nupd log)
    (MultiHybrid.DeferInv nupd log Agree)
    (fun p => (MultiHybrid.catchUp_pureNF hnupd _ _).map _) ?_ hS ?_ ?_
    (h.kernel_step hnupd o₀) (h.inv_step hnupd o₀) ζ).symm
  · rintro ⟨⟨u, s, m, pa⟩, t⟩ (e | a)
    · rw [MultiHybrid.deferWorld_step_inl]
      exact (h.hon_pure t e).map _
    · rw [MultiHybrid.deferWorld_step_inr]
      exact (MultiHybrid.catchUp_pureNF hnupd _ _).bind fun s' =>
        (withSub_pureNF A FA hFA hAs hAr hAf _ _).map _
  · change SPComp.map (fun s' => (fwd s', FH.init))
      (MultiHybrid.catchUp nupd A.init ((log FH.init).drop 0)) = SPComp.pure (S.init, FH.init)
    rw [h.init_log]
    simp [MultiHybrid.catchUp, SPComp.map, SPComp.pure_bind, h.init_fwd]
  · refine ⟨Nat.zero_le _, fun s' hs' => ?_⟩
    change IsOutcome (MultiHybrid.catchUp nupd A.init ((log FH.init).drop 0)) s' at hs'
    rw [h.init_log] at hs'
    obtain rfl := isOutcome_pure hs'
    exact h.init_agree

/-- **A realization behind a relaying simulator is a `UCRealizes` statement for the system with
a log port** (composition lemma), over an honest port with random outputs, with the same
bound. -/
theorem DeferrableR.ucRealizes (h : DeferrableR S upd fwd A FH FA nupd log Agree)
    (hnupd : ∀ s n, PureNF (nupd s n)) (hFA : ∀ t g, PureNF (FA.step t g))
    (hAs : ∀ s a, PureNF (A.start s a)) (hAr : ∀ s o, PureNF (A.resume s o))
    (hAf : ∀ s o, PureNF (A.finish s o))
    (hS : ∀ u e, PureNF ((S.withSub (Sys.ofPorts FH FA)).step u e)) (o₀ : OA)
    (VH : PubView EH OH) {υ : Type} {R : Sys υ (EH ⊕ EA) (OH ⊕ OA)}
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (hR : Realizes R (S.withSub (Sys.ofPorts FH FA)) b) :
    UCRealizes VH R (Sys.withLog FH FA log) (A.defer nupd (fun s n => (hnupd s n).2) o₀)
      (A.defer nupd (fun s n => (hnupd s n).2) o₀).opaque_eqView b :=
  ⟨Sys.withLog_isPure log (fun t e => (h.hon_pure t e).1) (fun t e => (hFA t e).1), fun ζ =>
    ((hR ζ).triangle (h.realizes hnupd hFA hAs hAr hAf hS o₀ ζ)).mono fun _ => by simp⟩

end DeferR

/-! ## 2. The secure channel with a notice log -/

section Func

variable {K V Ks D : Type} [Inhabited K]

/-- **The view functionality with a notice log**: `F_SCImpK imp sp realV idealV` with the log
port of `F_AKEN`, on which the adversary reads the notices of all sessions started so far. -/
noncomputable def F_SCNImpK [Inhabited Ks] (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    (realV : K → SPComp V) (idealV : D → SPComp V) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  Sys.withLog (chanHon (scViewK sp realV idealV))
    (advSysImp imp true fun p => SPComp.pure (sp.ph p)) St.notices

/-- `F_SCNImpK` at the split without a datum. -/
noncomputable def F_SCNImp (imp : Rec K → Bool) (realV : K → SPComp V) (idealV : SPComp V) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  F_SCNImpK imp (KeySplit.trivial K) realV fun _ => idealV

/-- **The secure channel with a notice log** `F_SCN`: `F_SCNImp` with the impersonation
predicate that holds nowhere. -/
noncomputable def F_SCN (realV : K → SPComp V) (idealV : SPComp V) :
    Sys (St K) (HEv ⊕ (AEv K ⊕ Unit)) (HOut V ⊕ (AOut ⊕ List Notice)) :=
  F_SCNImp (fun _ => false) realV idealV

/-- A step of `F_SCN` on the honest port is the step of `F_SC`. -/
theorem F_SCN_step_inl (realV : K → SPComp V) (idealV : SPComp V)
    (t : St K) (e : HEv) :
    (F_SCN realV idealV).step t (.inl e) =
      SPComp.map (fun q => (q.1, Sum.map id Sum.inl q.2))
        ((F_SC realV idealV).step t (.inl e)) := by
  simp [F_SCN, F_SCNImp, F_SCNImpK, Sys.withLog, F_SC, F_SCK, F_SCImpK, Sys.ofPorts, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]

/-- A step of `F_SCN` on an adversary event of `F_SC` is the step of `F_SC`. -/
theorem F_SCN_step_adv (realV : K → SPComp V) (idealV : SPComp V)
    (t : St K) (a : AEv K) :
    (F_SCN realV idealV).step t (.inr (.inl a)) =
      SPComp.map (fun q => (q.1, Sum.map id Sum.inl q.2))
        ((F_SC realV idealV).step t (.inr a)) := by
  simp [F_SCN, F_SCNImp, F_SCNImpK, Sys.withLog, F_SC, F_SCK, F_SCImpK, Sys.ofPorts, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]

/-- The log port of `F_SCN` returns the notices and keeps the state. -/
theorem F_SCN_step_notices (realV : K → SPComp V) (idealV : SPComp V) (t : St K) :
    (F_SCN realV idealV).step t (.inr (.inr ())) = SPComp.pure (t, .inr (.inr t.notices)) :=
  Sys.withLog_step_log _ _ _ t

/-- Toy state: the start of a session from the initial state adds its notice to the log. -/
theorem F_SCN_newSession_notices (realV : K → SPComp V) (idealV : SPComp V) :
    (F_SCN realV idealV).step initSt (.inl (.newSession 0 0 1 .initiator)) =
      SPComp.pure (addSession initSt (0, 0) 1 .initiator, .inl .ok) ∧
    (addSession (K := K) initSt (0, 0) 1 .initiator).notices = [⟨0, 0, 1, .initiator⟩] := by
  constructor
  · simp [F_SCN, F_SCNImp, F_SCNImpK, Sys.withLog, Sys.ofPorts, chanHon, SPComp.map,
      SPComp.pure_bind]
  · simp [addSession, initSt]

/-- Toy state: `getKey` at a session that completed with a key of the functionality outputs
the ideal view, and the log does not change. -/
theorem F_SCN_getKey_completed (realV : K → SPComp V) (idealV : SPComp V) (t : St K)
    (sid : SessionId) (pid : PartyId) (r : Rec K) (k : K) (hr : t.recs (sid, pid) = some r)
    (hk : r.key = some k) (hc : r.status = .completed) :
    (F_SCN realV idealV).step t (.inl (.getKey sid pid)) =
      SPComp.map (fun v => (t, .inl (.key (some v)))) idealV := by
  simp [F_SCN, F_SCNImp, F_SCNImpK, Sys.withLog, Sys.ofPorts, chanHon,
    Messaging.SignalStackUC.chanOut, scViewK, hr, hk, hc, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

end Func

/-! ## 3. The channel simulator defers when the simulator of the key exchange does -/

section Transfer

variable {K V AE R σ : Type}

/-- The answer of a forwarding simulator to an adversary answer is an adversary output. -/
theorem fwdOut_inr (ack : R) (ph : Option R) (a : AOut) :
    ∃ r, fwdOut (V := V) ack ph (.inr a) = .inr r := by
  cases ph <;> exact ⟨_, rfl⟩

/-- **The channel simulator relays the honest port** when the simulator of the key exchange
does, with the forwarding state as the state after an answer. -/
theorem simSCOver_relaysHonest (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) {upd : σ → HEv → SPComp σ} {fwd : σ → σ}
    (hπ : π.RelaysHonest id upd fwd) (hreset : ∀ s, F.reset (fwd s) = fwd s)
    (hphase : ∀ s, F.phase (fwd s) = none) :
    (simSCOver (V := V) π F).RelaysHonest id upd fwd where
  start_inl s e := by
    simp [simSCOver, hπ.start_inl, decK, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  resume_inl s o := by simp [simSCOver, hreset, hphase, fwdOut]
  finish_inl s o := by simp [simSCOver, hreset, hphase, fwdOut]
  start_inr s a := by
    obtain ⟨c, hc⟩ := hπ.start_inr s a
    refine ⟨c, ?_⟩
    simp only [simSCOver, hc, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    grind [decK]
  resume_inr s o := by
    obtain ⟨r, hr⟩ := fwdOut_inr (V := V) F.ack (F.phase s) o
    exact ⟨SPComp.pure (F.reset s, .inr r), by simp [simSCOver, hr, SPComp.map, SPComp.pure_bind]⟩
  finish_inr s o := by
    obtain ⟨r, hr⟩ := fwdOut_inr (V := V) F.ack (F.phase s) o
    exact ⟨SPComp.pure (F.reset s, r), by simp [simSCOver, hr, SPComp.map, SPComp.pure_bind]⟩

/-- The outcomes of the honest port of the channel have the state of the honest port of
`F_AKE`. -/
theorem chanHon_outcome_fst (f : Rec K → K → SPComp V) (t : St K) (e : HEv)
    (q : St K × HOut V) (hq : IsOutcome ((chanHon f).step t e) q) : q.1 = (honStep t e).1 := by
  cases e with
  | newSession sid pid peer role => obtain rfl := isOutcome_pure hq; rfl
  | getKey sid pid =>
    obtain ⟨o, -, rfl⟩ := isOutcome_map_iff.mp hq
    rfl

/-- An output of a simulator over `F_AKE` read as an output over `F_SC`: an honest output is
an acknowledgement, and an adversary output passes. -/
def outSC {R : Type} : HOut K ⊕ R → HOut V ⊕ R
  | .inl _ => .inl .ok
  | .inr r => .inr r

/-- **An adversary step of the channel simulator** over the channel is the adversary step of the
key-exchange simulator over `F_AKE`, with its output read by `outSC`, when the start of the
key-exchange simulator on the adversary event calls no honest event. -/
theorem simSCOver_withSub_step_inr (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (hF : IsFwd π F) (f : Rec K → K → SPComp V)
    (FA : Sys (St K) (AEv K) AOut) (s : σ) (t : St K) (a : AE)
    (hadv : ∀ q, IsOutcome (π.start s (.inr a)) q → ∀ e, q.2 ≠ .inl (.inl e)) :
    ((simSCOver (V := V) π F).withSub (Sys.ofPorts (chanHon f) FA)).step (s, t) (.inr a) =
      SPComp.map (fun x => (x.1, outSC x.2))
        ((π.withSub (Sys.ofPorts honSys FA)).step (s, t) (.inr a)) := by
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

/-- **The channel simulator defers** over the channel with a notice log, when the simulator of
the key exchange defers over `F_AKE` with the same adversary port `FA`; the adversary half and
the update on a notice are those of the key exchange. -/
theorem simSCOver_deferrableR (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (hF : IsFwd π F) {upd : σ → HEv → SPComp σ} {fwd : σ → σ}
    {A : MultiHybrid σ AE R (AEv K) AOut} {FA : Sys (St K) (AEv K) AOut}
    {nupd : σ → Notice → SPComp σ} {Agree : σ → St K → Prop}
    (hD : MultiHybrid.Deferrable π upd fwd A honSys FA nupd St.notices Agree)
    (hreset : ∀ s, F.reset (fwd s) = fwd s) (hphase : ∀ s, F.phase (fwd s) = none)
    (f : Rec K → K → SPComp V) (hf : ∀ r k, PureNF (f r k))
    (hadv : ∀ s a q, IsOutcome (π.start (fwd s) (.inr a)) q → ∀ e, q.2 ≠ .inl (.inl e)) :
    DeferrableR (simSCOver (V := V) π F) upd fwd A (chanHon f) FA nupd St.notices Agree where
  relays := simSCOver_relaysHonest π F hD.relays hreset hphase
  adv_step s t a := by
    rw [simSCOver_withSub_step_inr π F hF f FA (fwd s) t a (hadv s a), hD.adv_step]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  adv_inv := hD.adv_inv
  hon_pure t e := by
    cases e with
    | newSession sid pid peer role => exact pureNF_pure _
    | getKey sid pid =>
      exact PureNF.map _ (Messaging.SignalStackUC.chanOut_pureNF (fun r k => hf r k) t _)
  hon_new t e := by
    obtain ⟨t', o, new, hH, hlog, hrest⟩ := hD.hon_step t e
    have ht' : t' = (honStep t e).1 := by
      have h0 : IsOutcome (honSys.step t e) (honStep t e) := isOutcome_pure_iff.mpr rfl
      rw [hH, isOutcome_pure_iff] at h0
      rw [← h0]
    refine ⟨new, fun q hq => ?_, fun s hs => (hrest s hs).1⟩
    rw [chanHon_outcome_fst f t e q hq, ← ht']
    exact ⟨hlog, fun s hs => (hrest s hs).2⟩
  init_fwd := hD.init_fwd
  init_log := hD.init_log
  init_agree := hD.init_agree

end Transfer

/-! ## 4. The stacks -/

section X3DH

open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Messaging CatCrypt.Crypto.Messaging.SignalStack
open CatCrypt.Crypto.Assumptions

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The adversary port of `F_AKE` with a fresh-key kernel that neither touches the heap nor
fails. -/
theorem advSysImp_pureNF_of {K' : Type} (imp : Rec K' → Bool) (unlinked : Bool)
    (fresh : K' → SPComp K') (hfresh : ∀ k, PureNF (fresh k)) (t : St K') (a : AEv K') :
    PureNF ((advSysImp imp unlinked fresh).step t a) := by
  simp only [advSysImp]
  cases a <;> first
    | exact pureNF_pure _
    | exact (hfresh _).map _

/-- The steps of the view functionality `F_SCImpK` with views that neither touch the heap nor fail
neither touch the heap nor fail. -/
theorem F_SCImpK_pureNF {K' V' Ks D : Type} [Inhabited Ks] (imp : Rec K' → Bool)
    (sp : KeySplit K' Ks D) (realV : K' → SPComp V') (idealV : D → SPComp V')
    (hR : ∀ k, PureNF (realV k)) (hI : ∀ d, PureNF (idealV d)) (t : St K')
    (e : HEv ⊕ AEv K') : PureNF ((F_SCImpK imp sp realV idealV).step t e) := by
  rcases e with e | a
  · simp only [F_SCImpK, Sys.ofPorts_step_inl]
    refine PureNF.map _ ?_
    cases e with
    | newSession sid pid peer role => exact pureNF_pure _
    | getKey sid pid =>
      refine PureNF.map _ (Messaging.SignalStackUC.chanOut_pureNF (fun r k => ?_) t _)
      unfold scViewK
      split
      · exact hI _
      · exact hR k
  · simp only [F_SCImpK, Sys.ofPorts_step_inr]
    exact PureNF.map _ (advSysImp_pureNF_of _ _ _ (fun _ => pureNF_pure _) t a)

/-- The X3DH simulator over the channel, running with the channel, neither touches the heap nor
fails. -/
theorem simSC_world_pureNF {V : Type} (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, PureNF (realV k)) (hI : PureNF idealV) :
    ∀ u e, PureNF (((simSC (V := V) G).withSub (F_SC realV idealV)).step u e) := by
  refine withSub_pureNF _ _ (fun t g => ?_) (fun s e => ?_) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _)
  · unfold F_SC F_SCK
    exact F_SCImpK_pureNF (fun _ => false) (KeySplit.trivial K) realV (fun _ => idealV) hR
      (fun _ => hI) t g
  · unfold simSC simSCOver
    dsimp only
    have h := simStart_pureNF (K := K) G s e
    exact PureNF.map _ h

variable {Sc Msg Key Sa M Ct : Type} [SampleableType M] [SampleableType Ct]

/-- **The Signal stack realizes the secure channel with a notice log behind the X3DH simulator
on the adversary port** (genuine UC), with the bound of `signal_stack_realizes_FSC`. -/
theorem signal_stack_ucRealizes_FSCN (P : Finset PartyId) {C : CKADef Sc Msg Key}
    (hC : CKAPureNF C) (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa))
    (D : AEADDef M Ct) (msgs : List (List (M × M))) :
    UCRealizes scHonView ((x3dhReal (K := K) G).seq (smLayer (smRealAt C R Gp D msgs)))
      (F_SCN (smRealAt C R Gp D msgs) (sm_ideal C msgs)) (x3dhSimA G)
      (x3dhSimA (K := K) G).opaque_eqView (signalBound G P C R Gp D msgs hC) := by
  have hR := fun k => smRealAt_pureNF hC R Gp D msgs k
  have hD := simSCOver_deferrableR (V := SMView Msg Ct) (simProt G) x3dhFwd (simProt_isFwd G)
    (simProt_deferrable_at G fun p => SPComp.pure ((KeySplit.trivial K).ph p))
    (fun _ => rfl) (fun _ => rfl)
    (scViewK (KeySplit.trivial K) (smRealAt C R Gp D msgs) fun _ => sm_ideal C msgs) (fun r k => by
      unfold scViewK
      split
      · exact sm_ideal_pureNF hC msgs
      · exact hR k)
    (fun s a q hq e => by
      rw [simStart_inr] at hq
      obtain ⟨r, -, rfl⟩ := isOutcome_map_iff.mp hq
      rcases r with ⟨_, _ | _⟩ <;> simp)
  exact hD.ucRealizes noticeUpd_pureNF
    (advSysImp_pureNF_of _ _ _ fun _ => pureNF_pure _) (simProtA_start_pureNF G)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)
    (simSC_world_pureNF G _ _ hR (sm_ideal_pureNF hC msgs)) .ack scHonView
    (signal_stack_realizes_FSC G P hC R Gp D msgs)

end X3DH

section TLS

open CatCrypt.Crypto.AKE.TLSSquare CatCrypt.Crypto.AKE.TLSSquareGDH CatCrypt.Crypto.AKE.TLSStack
open CatCrypt.Crypto.AKE.TLSSquareSigned (tlsSigBound)
open CatCrypt.Crypto.AKE.RecordView CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- The TLS simulator over the channel, running with the channel, neither touches the heap nor
fails. -/
theorem tlsSC_world_pureNF (A : TLSAlg S W Tr VK SK Sig Sec) (realV : TKey Sec → SPComp V)
    (idealV : SPComp V) (hR : ∀ k, PureNF (realV k)) (hI : PureNF idealV) :
    ∀ u e, PureNF (((simSCOver (V := V) (tlsSimProt A) tlsFwd).withSub
      (F_SCImp srvImp realV idealV)).step u e) := by
  refine withSub_pureNF _ _ (fun t g => ?_) (fun s e => ?_) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _)
  · unfold F_SCImp
    exact F_SCImpK_pureNF srvImp (KeySplit.trivial (TKey Sec)) realV (fun _ => idealV) hR
      (fun _ => hI) t g
  · unfold simSCOver
    dsimp only
    have h := simStart_pureNF A s e
    exact PureNF.map _ h

/-- **The TLS stack realizes the secure channel with a notice log behind the TLS simulator on
the adversary port** (genuine UC), with the bound of `tls_stack_realizes_FSC`. -/
theorem tls_stack_ucRealizes_FSCN (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig)
    (trs : TrOps Tr W VK Sig Sec) (hT : TrInj trs) (P : Finset PartyId)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    UCRealizes scHonView
      ((tlsRealOf (tlsDHAlg G Sg trs)).seq (keyLayer (recRealView D tk nce hd L Sch)))
      (F_SCNImp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsSimA (tlsDHAlg G Sg trs)) (tlsSimA (tlsDHAlg G Sg trs)).opaque_eqView
      (tlsStackBound G Sg trs P D tk nce hd L Sch) := by
  have hR := (recViews_pureNF D tk nce hd L Sch).1
  have hI := (recViews_pureNF (Pt := Pt) (Ct := Ct) D tk nce hd L Sch).2
  have hD := simSCOver_deferrableR (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd
    (tlsSimProt_isFwd _)
    (tlsSimProt_deferrable_at _ fun p => SPComp.pure ((KeySplit.trivial (TKey Sec)).ph p))
    (fun _ => rfl) (fun _ => rfl)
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
  exact hD.ucRealizes noticeUpd_pureNF
    (advSysImp_pureNF_of _ _ _ fun _ => pureNF_pure _) (simProtA_start_pureNF _)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)
    (tlsSC_world_pureNF _ _ _ hR hI) .ack scHonView
    (tls_stack_realizes_FSC G Sg trs hT P D tk nce hd L hn Sch)

end TLS

end CatCrypt.Crypto.UCChanStack
