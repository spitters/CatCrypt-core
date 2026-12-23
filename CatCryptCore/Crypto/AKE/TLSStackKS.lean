/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSStackShared
public import CatCryptCore.Crypto.AKE.TLSSquareKSCouple

/-!
# The TLS key-schedule simulator on the adversary port, and the TLS stack over corner A

The simulator \`tlsSimKSProt A π\` of the handshake over the key schedule relays the honest port
and records a new session in its copy of the handshake state at the honest event
(\`honUpdKS\`). Its deferred form \`tlsSimAKS A π\` on the adversary port of
\`F_AKENImpK … srvImp true\`, the unilaterally authenticated key exchange with a notice log, reads
the log and records the sessions it has not seen. The agreement of the deferral is
\`CopyCovers\`: every session that the functionality records is recorded in the copy. The adversary
steps of the handshake keep every record of the copy (\`kAdv_recMono\`), and the adversary port
of the functionality adds no record, so the agreement holds along every run.

Behind the sharing layer, the handshake \`tlsRealKS A (sodhOf G π0)\` over the real key schedule
(corner A of the square) realizes the transcript functionality \`F_SC₁Imp srvImp\` at the bound
\`tlsKSBound₁\`, whose handshake term is the bound of \`tlsKS_realizesSim_sodh\` at the
environment reduced through the sharing layer.

## Main definitions

* \`honUpdKS\`, \`simActAKS\`, \`simProtAKS\`, \`noticeUpdKS\`, \`tlsSimAKS\`: the update on an
  honest event, the start on an adversary event, the adversary half of the simulator, its update
  on a notice, and the simulator on the adversary port.
* \`CopyCovers\`: the agreement of the deferral.
* \`tlsChanSimKS\`, \`tlsKSBound₁\`: the channel simulator and the bound of the stack.

## Main results

* \`kAdv_recMono\` and the handler forms: every adversary step keeps the records of its start state.
* \`simCoreKS_inr_spec\`, \`simStartKS_inr\`, \`tlsSimKSProt_relaysHonest\`: the simulator relays
  the honest port.
* \`tlsSimKSProt_deferrable_at\`: the simulator defers, for every fresh-key kernel.
* \`ucRealizes_of_realizesSimKS\`, \`tlsKS_ucRealizes_sodh\`: every realization behind \`tlsSimKS\`
  is a \`UCRealizes\` statement behind \`tlsSimAKS\` with the same bound; TLS 1.3 over the
  Diffie-Hellman key schedule realizes the key exchange with a notice log.
* \`tlsSimKSProt_fwdHon\`, \`tlsSimKSProt_adv_step_any\`, \`tlsKSSC_memo_world_pureNF\`: the
  facts of the simulator that the stack uses.
* \`tls_stack_realizes_FSC₁_KS\`, \`tls_stack_ucRealizes_FSCN₁_KS\`: the TLS stack over corner A
  realizes \`F_SC₁Imp srvImp\` behind \`tlsChanSimKS\`, and \`F_SCN₁Imp srvImp\` behind
  \`tlsSimAKS\`, at \`tlsKSBound₁\`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSStackKS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Par KSName)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut subView)
open CatCrypt.Crypto.AKE.X3DHSquarePrekey (mem_support_of_isOutcome_liftPMF')
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.Crypto.AKE.TLSSquareKSSigned
open CatCrypt.Crypto.AKE.TLSSquareKSVert
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

/-! ## Records kept by the adversary steps of the handshake -/

section Keep

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem recMono_refl (s : KRSt W Tr VK SK Sec) : RecMono s s :=
  fun _ r h => ⟨r, h, rfl, rfl⟩

theorem recMono_trans {s₁ s₂ s₃ : KRSt W Tr VK SK Sec} (h₁ : RecMono s₁ s₂)
    (h₂ : RecMono s₂ s₃) : RecMono s₁ s₃ := by
  intro y r hr
  obtain ⟨r₂, hr₂, hp₂, hro₂⟩ := h₁ y r hr
  obtain ⟨r₃, hr₃, hp₃, hro₃⟩ := h₂ y r₂ hr₂
  exact ⟨r₃, hr₃, hp₃.trans hp₂, hro₃.trans hro₂⟩

theorem recMono_isSome {s s' : KRSt W Tr VK SK Sec} (h : RecMono s s') (y : Inst)
    (hy : (s.st.recs y).isSome) : (s'.st.recs y).isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hy
  obtain ⟨r', hr', -, -⟩ := h y r hr
  simp [hr']

theorem kSrvRecv_recMono (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    AllRet (fun r => RecMono s r.1) (kSrvRecv (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact recMono_refl s
  · simp only
    split_ifs with hg
    · refine allOK_ltProg _ _ s x.2 fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      have h₁ : RecMono s s₁ := recMono_of_recs (by rw [hst])
      refine allOK_askShare _ _ h₁ fun Y => ⟨trivial, fun sg => ?_⟩
      refine allOK_hsSecrets _ _ _ _ _ (recMono_trans h₁ (recMono_of_recs rfl)) fun hk => ?_
      intro sf cf
      exact recMono_trans h₁ (recMono_of_recs rfl)
    · exact recMono_refl s

theorem kCliRecv_recMono (f : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig)
    (sf : Sec) :
    AllRet (fun r => RecMono s r.1) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact recMono_refl s
  rcases he : s.eph x with _ | pe
  · exact recMono_refl s
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s r.peer fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    have h₁ : RecMono s s₁ := recMono_of_recs (by rw [hst])
    refine allOK_hsSecrets _ _ _ _ _ h₁ fun hk => ?_
    intro sv
    beta_reduce
    split_ifs
    · intro cf
      refine allOK_appKeys _ _ _ _ _ _ h₁ fun k => ?_
      exact recMono_trans h₁ (kSetKey_recMono _ _ _ _ _)
    · exact h₁
  · exact recMono_refl s

theorem kSrvFin_recMono (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    AllRet (fun r => RecMono s r.1) (kSrvFin (Hs := Hs) A a0 s x cfin) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact recMono_refl s
  rcases hs : s.srv x with _ | q
  · exact recMono_refl s
  simp only
  split_ifs
  · exact allOK_appKeys _ _ _ _ _ _ (recMono_refl s) fun k => kSetKey_recMono _ _ _ _ _
  · exact recMono_refl s

theorem kHello_recMono (s : KRSt W Tr VK SK Sec) (x : Inst) :
    AllRet (fun r => RecMono s r.1) (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact recMono_refl s
  simp only
  split_ifs
  · rcases he : s.eph x with _ | e
    · exact allOK_askShare _ _ (recMono_refl s) fun X => recMono_of_recs rfl
    · exact recMono_refl s
  · exact recMono_refl s

/-- **Every adversary step of the handshake keeps the records** of its start state, with their
peer and role. -/
theorem kAdv_recMono (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    AllRet (fun r => RecMono s r.1) (kAdv (Hs := Hs) A a0 f s e) := by
  cases e with
  | idle => exact recMono_refl s
  | poll => exact recMono_of_recs (by unfold pollStep; split <;> rfl)
  | kdf z => exact recMono_refl s
  | pub q =>
    simp only [kAdv]
    refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    exact recMono_of_recs (by rw [hst])
  | corrupt q =>
    simp only [kAdv]
    split_ifs
    · exact recMono_refl s
    · refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      exact recMono_of_recs (by simp [corruptStep, hst])
  | hello sid pid => exact kHello_recMono (Hs := Hs) (Sig := Sig) s (sid, pid)
  | srvRecv sid pid X => exact kSrvRecv_recMono A a0 s (sid, pid) X
  | cliRecv sid pid Y sg sf => exact kCliRecv_recMono A a0 f s (sid, pid) Y sg sf
  | srvFin sid pid cfin => exact kSrvFin_recMono A a0 s (sid, pid) cfin

theorem kHon_newSession_isSome (s : KRSt W Tr VK SK Sec) (sid : SessionId) (pid peer : PartyId)
    (role : Role) (y : Inst) :
    ((kHon s (.newSession sid pid peer role)).2.st.recs y).isSome =
      ((s.st.recs y).isSome || decide (y = (sid, pid))) := by
  simp only [kHon]
  split_ifs with hc
  · exact addSession_recs_isSome _ _ _ _ _
  · by_cases hy : y = (sid, pid)
    · subst hy; simpa [Option.isSome_iff_ne_none] using hc
    · simp [hy]

end Keep

/-! ## The deferral of the simulator -/

section Defer

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The update of the simulator on an honest event: the step of the honest port of the
handshake on its copy, which records a new session. -/
noncomputable def honUpdKS (s : KSimSt π VK SK Sig) (e : HEv) : SPComp (KSimSt π VK SK Sig) :=
  liftPMF (PMF.pure ((kHon s.1 e).2, s.2.1, none))

/-- The start of the simulator on an adversary event, with its decision on the adversary
ports. -/
noncomputable def simActAKS (s : KSimSt π VK SK Sig) (a : TEv W Tr Sig Sec) :
    SPComp (KSimSt π VK SK Sig × (AEv (TKey Sec) ⊕ TOut W VK SK Sig Sec)) :=
  liftPMF ((simCoreKS A π s (.inr a)).map fun q => (q.1, advDec q.2))

theorem simDeliver_ne_hon (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec)
    (h : HEv) : (simDeliver s₀ s₁ x o).2 ≠ .inl (.inl h) := by
  unfold simDeliver
  split
  · split_ifs <;> simp
  · simp

/-- **The simulator on an adversary event** does not call the honest port of the
functionality, stores no output when it answers without a call, and keeps every record of its
copy. -/
theorem simCoreKS_inr_spec (s : KSimSt π VK SK Sig) (a : TEv W Tr Sig Sec)
    (q : KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
    (hq : q ∈ (simCoreKS A π s (.inr a)).support) :
    (∀ h, q.2 ≠ .inl (.inl h)) ∧ (∀ o, q.2 = .inr o → q.1.2.2 = none) ∧
      ∀ y, (s.1.st.recs y).isSome → (q.1.1.st.recs y).isSome := by
  have hR : ∀ {β : Type} (P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β)),
      AllRet (fun r => RecMono s.1 r.1) P →
      ∀ p ∈ (runKS π s.2.1 (P.toAdv A)).support, RecMono s.1 p.1.1 :=
    fun P hP p hp => runKS_support_allRet A π _ s.2.1 P hP p hp
  cases a with
  | corrupt pid =>
    simp only [simCoreKS] at hq
    split at hq
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
      exact ⟨by simp, by simp, fun y hy => hy⟩
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      exact ⟨by simp, by simp, fun y hy =>
        recMono_isSome (hR _ (kAdv_recMono A π.F.a0 true s.1 _) p hp) y hy⟩
  | srvRecv sid pid X =>
    simp only [simCoreKS] at hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have hm := hR _ (kSrvRecv_recMono A π.F.a0 s.1 (sid, pid) X) p hp
    split
    · exact ⟨by simp, by simp, fun y hy =>
        recMono_isSome (recMono_trans hm (impStepOf_recMono _ _ _)) y hy⟩
    · exact ⟨by simp, by simp, fun y hy => recMono_isSome hm y hy⟩
  | cliRecv sid pid Y sg sf =>
    simp only [simCoreKS] at hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have hm := hR _ (kCliRecv_recMono A π.F.a0 true s.1 (sid, pid) Y sg sf) p hp
    refine ⟨fun h => simDeliver_ne_hon _ _ _ _ h, fun o ho => simDeliver_inr_none _ _ _ _ _ ho,
      fun y hy => ?_⟩
    simp only [simDeliver_fst]
    exact recMono_isSome hm y hy
  | srvFin sid pid cfin =>
    simp only [simCoreKS] at hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have hm := hR _ (kSrvFin_recMono A π.F.a0 s.1 (sid, pid) cfin) p hp
    refine ⟨fun h => simDeliver_ne_hon _ _ _ _ h, fun o ho => simDeliver_inr_none _ _ _ _ _ ho,
      fun y hy => ?_⟩
    simp only [simDeliver_fst]
    exact recMono_isSome hm y hy
  | _ =>
    simp only [simCoreKS] at hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact ⟨by simp, by simp, fun y hy =>
      recMono_isSome (hR _ (kAdv_recMono A π.F.a0 true s.1 _) p hp) y hy⟩

theorem simStartKS_inr (s : KSimSt π VK SK Sig) (a : TEv W Tr Sig Sec) :
    (tlsSimKSProt A π).start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => simResetKS π r.1) r.2, Sum.map Sum.inr Sum.inr r.2))
      (simActAKS A π s a) := by
  simp only [tlsSimKSProt, simStartKS, simActAKS, ← map_liftPMF, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]
  refine bind_congr_isOutcome fun q hq => ?_
  obtain ⟨h1, h2, -⟩ := simCoreKS_inr_spec A π s a q (mem_support_of_isOutcome_liftPMF' hq)
  obtain ⟨s', (h | g) | o⟩ := q
  · exact absurd rfl (h1 h)
  · rfl
  · have h := h2 o rfl
    simp only [liftDec, advDec, Sum.elim_inr, Sum.map_inr, simResetKS]
    congr 2
    exact Prod.ext rfl (Prod.ext rfl h)

/-- **The simulator relays the honest port**: an honest event goes to the functionality
unchanged, the copy is updated by \`honUpdKS\`, and the answer of the functionality on its honest
port is the honest output. -/
theorem tlsSimKSProt_relaysHonest :
    (tlsSimKSProt A π).RelaysHonest id (honUpdKS π) (simResetKS π) where
  start_inl s e := by
    simp [tlsSimKSProt, simStartKS, simCoreKS, honUpdKS, simResetKS, liftDec, ← map_liftPMF,
      ← liftPMF_pure, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  resume_inl s o := by simp [tlsSimKSProt, simResetKS, fwdOut]
  finish_inl s o := by simp [tlsSimKSProt, simResetKS, fwdOut]
  start_inr s a := ⟨SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simResetKS π r.1) r.2, r.2)) (simActAKS A π s a), by
    rw [simStartKS_inr]; simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  resume_inr s o := ⟨SPComp.pure (simResetKS π s, .inr (advOut s.2.2)), by
    cases hp : s.2.2 <;> simp [tlsSimKSProt, fwdOut, simResetKS, advOut, hp, SPComp.map]⟩
  finish_inr s o := ⟨SPComp.pure (simResetKS π s, advOut s.2.2), by
    cases hp : s.2.2 <;> simp [tlsSimKSProt, fwdOut, simResetKS, advOut, hp, SPComp.map]⟩

/-- The simulator on adversary events, as a hybrid on the adversary port of the
functionality. -/
noncomputable def simProtAKS :
    MultiHybrid (KSimSt π VK SK Sig) (TEv W Tr Sig Sec) (TOut W VK SK Sig Sec)
      (AEv (TKey Sec)) AOut where
  init := (tlsSimKSProt A π).init
  fuel := 0
  start s a := SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simResetKS π r.1) r.2, r.2)) (simActAKS A π s a)
  resume s _ := SPComp.pure (simResetKS π s, .inr (advOut s.2.2))
  finish s _ := SPComp.pure (simResetKS π s, advOut s.2.2)
  start_noFail _ _ := (PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩).2
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The update of the copy on the notice of a new session. -/
noncomputable def noticeUpdKS (s : KSimSt π VK SK Sig) (n : Notice) : SPComp (KSimSt π VK SK Sig) :=
  honUpdKS π s (.newSession n.sid n.pid n.peer n.role)

theorem noticeUpdKS_pureNF (s : KSimSt π VK SK Sig) (n : Notice) :
    PureNF (noticeUpdKS π s n) :=
  ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- **The simulator of the handshake over the key schedule on the adversary port** of the
functionality with a notice log. -/
noncomputable def tlsSimAKS :
    MultiHybrid (KSimSt π VK SK Sig × ℕ × Option (TEv W Tr Sig Sec))
      (TEv W Tr Sig Sec) (TOut W VK SK Sig Sec) (AEv (TKey Sec) ⊕ Unit) (AOut ⊕ List Notice) :=
  (simProtAKS A π).defer (noticeUpdKS π) (fun s n => (noticeUpdKS_pureNF π s n).2) .ack

/-- Every session that the functionality records is recorded in the copy of the simulator. -/
def CopyCovers (s : KSimSt π VK SK Sig) (t : St (TKey Sec)) : Prop :=
  ∀ x, (t.recs x).isSome → (s.1.st.recs x).isSome

theorem simProtAKS_start_pureNF (s : KSimSt π VK SK Sig) (a : TEv W Tr Sig Sec) :
    PureNF ((simProtAKS A π).start s a) := by
  simp only [simProtAKS, simActAKS]
  exact PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- **The simulator defers over the adversary port with any fresh-key kernel \`fresh\`.** -/
theorem tlsSimKSProt_deferrable_at (fresh : TKey Sec → SPComp (TKey Sec)) :
    (tlsSimKSProt A π).Deferrable (honUpdKS π) (simResetKS π) (simProtAKS A π) honSys
      (advSysImp srvImp true fresh) (noticeUpdKS π) St.notices (CopyCovers π) where
  relays := tlsSimKSProt_relaysHonest A π
  adv_step s t a := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
      MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStartKS_inr]
    have hA : simActAKS A π (simResetKS π s) a = simActAKS A π s a := rfl
    simp only [hA, simProtAKS, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨s', g | o⟩ := r
    · cases hp : s'.2.2 <;>
        simp [tlsSimKSProt, fwdOut, simResetKS, advOut, hp, SPComp.map, SPComp.bind_assoc,
          SPComp.pure_bind]
    · simp [simResetKS, SPComp.pure_bind]
  adv_inv s t a q hst hq := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl] at hq
    obtain ⟨r, hr, h2⟩ := isOutcome_bind hq
    simp only [simProtAKS, simActAKS] at hr h2
    obtain ⟨r₁, hr₁, rfl⟩ := isOutcome_map_iff.mp hr
    obtain ⟨⟨s₀, d⟩, hr₀, rfl⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp (mem_support_of_isOutcome_liftPMF' hr₁)
    have hrec := (simCoreKS_inr_spec A π s a _ hr₀).2.2
    rcases hd : advDec d with g | o
    · simp only [hd, Sum.elim_inl] at h2
      obtain ⟨q', hq', h3⟩ := isOutcome_bind h2
      obtain ⟨r₂, hr₂, rfl⟩ := isOutcome_map_iff.mp h3
      obtain rfl := isOutcome_pure hr₂
      obtain ⟨hn, hx⟩ := advSysImp_outcome _ _ _ t g q' hq'
      exact ⟨fun x hx' => hrec x (hst x (by rw [← hx x]; exact hx')), hn⟩
    · simp only [hd, Sum.elim_inr] at h2
      obtain rfl := isOutcome_pure h2
      exact ⟨fun x hx' => hrec x (hst x hx'), rfl⟩
  hon_step t e := by
    cases e with
    | newSession sid pid peer role =>
      by_cases hx : (t.recs (sid, pid)).isSome
      · refine ⟨addSession t (sid, pid) peer role, .ok, [], rfl, by simp [addSession, hx],
          fun s hs => ⟨?_, ?_⟩⟩
        · have hc : (s.1.st.recs (sid, pid)).isNone = false := by
            have := hs (sid, pid) hx; simp_all
          simp [honUpdKS, kHon, simResetKS, hc, MultiHybrid.catchUp, ← liftPMF_pure, SPComp.map,
            SPComp.pure_bind]
        · intro s' hs'
          obtain rfl := isOutcome_pure hs'
          intro y hy
          simp only [addSession, hx, ↓reduceIte] at hy
          exact hs y hy
      · refine ⟨addSession t (sid, pid) peer role, .ok, [⟨sid, pid, peer, role⟩], rfl,
          by simp [addSession, hx], fun s hs => ⟨?_, ?_⟩⟩
        · simp [honUpdKS, noticeUpdKS, simResetKS, MultiHybrid.catchUp, SPComp.map]
        · intro s' hs'
          simp only [MultiHybrid.catchUp, noticeUpdKS] at hs'
          obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
          obtain rfl := isOutcome_pure h₂
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp (mem_support_of_isOutcome_liftPMF' h₁)
          intro y hy
          rw [addSession_recs_isSome] at hy
          change ((kHon s.1 (.newSession sid pid peer role)).2.st.recs y).isSome = true
          rw [kHon_newSession_isSome]
          rcases Bool.or_eq_true_iff.mp hy with h | h
          · simp [hs y h]
          · simp [h]
    | getKey sid pid =>
      refine ⟨t, .key (keyOf t (sid, pid)), [], rfl, by simp, fun s hs => ⟨?_, ?_⟩⟩
      · simp [honUpdKS, kHon, simResetKS, MultiHybrid.catchUp, ← liftPMF_pure, SPComp.map,
          SPComp.pure_bind]
      · intro s' hs'
        obtain rfl := isOutcome_pure hs'
        exact hs
  init_fwd := rfl
  init_log := rfl
  init_agree := fun _ h => h

/-- **A realization behind the simulator of the handshake over the key schedule is a
realization of the functionality with a notice log behind \`tlsSimAKS\`**, with the same bound. -/
theorem ucRealizes_of_realizesSimKS {υ : Type}
    {R : Sys υ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)}
    {b : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℝ≥0∞}
    (hR : RealizesSim R (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true) (tlsSimKS A π) b) :
    UCRealizes keHonView R (F_AKENImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimAKS A π) (tlsSimAKS A π).opaque_eqView b :=
  (tlsSimKSProt_deferrable_at A π fun _ => SPComp.sample (TKey Sec)).ucRealizes
    (noticeUpdKS_pureNF π) (advSysImp_pureNF _ _) (simProtAKS_start_pureNF A π)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _) (simWorldKS_pureNF A π) .ack keHonView hR

end Defer

section DeferSodh

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : CatCrypt.Crypto.PAKE.DHExtract.DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **TLS 1.3 over the Diffie-Hellman key schedule realizes the unilaterally authenticated key
exchange with a notice log behind a simulator on the adversary port**, with the bound of
\`tlsKS_realizesSim_sodh\`. -/
theorem tlsKS_ucRealizes_sodh (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), (sodhOf G π0).O n = true) :
    UCRealizes keHonView (tlsRealKS A (sodhOf G π0))
      (F_AKENImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimAKS A (sodhOf G π0)) (tlsSimAKS A (sodhOf G π0)).opaque_eqView
      (fun _ Z => ksBound (tlsInst (sodhOf G π0))
          ((hsKS (Hs := Hs) A (sodhOf G π0).F.a0 false).reduction Z) +
        (sigGapKS A (sodhOf G π0) Z + tlsKSVertBound2 A (sodhOf G π0) Sc Z)) :=
  ucRealizes_of_realizesSimKS A (sodhOf G π0) (tlsKS_realizesSim_sodh A G π0 hT hu hO)

end DeferSodh

/-! ## The TLS stack over the handshake over the key schedule -/

section Stack

open CatCrypt.Crypto.UCChanSMTLS CatCrypt.Crypto.UCChanStack CatCrypt.Crypto.UCChanSM
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.UCCoupling
open CatCrypt.Crypto.AKE.RecordView CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.CPaceSquare (withSub_pureNF pureNF_sample)
open CatCrypt.Crypto.AKE.TLSStack (cdUnitDist cdAdvantage_unit_eq)
open PubView (eqView)

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- **The simulator of the handshake over the key schedule forwards the honest port.** -/
theorem tlsSimKSProt_fwdHon : FwdHon (tlsSimKSProt A π) (tlsFwdKS π) where
  honest p h q hq := by
    change IsOutcome (simStartKS A π p (.inl h)) q at hq
    obtain ⟨a, ha, rfl⟩ := isOutcome_map_iff.mp hq
    have h' := mem_support_of_isOutcome_liftPMF' ha
    simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at h'
    subst h'
    exact ⟨rfl, rfl⟩
  advDec p a q h hq := by
    rw [simStartKS_inr] at hq
    obtain ⟨r, -, rfl⟩ := isOutcome_map_iff.mp hq
    rcases r with ⟨_, _ | _⟩ <;> simp

/-- An adversary step of the simulator over any two ports on a common state is the step of its
adversary half over the adversary port. -/
theorem tlsSimKSProt_adv_step_any {τ : Type}
    (FHK : Sys τ HEv (HOut (TKey Sec))) (FA : Sys τ (AEv (TKey Sec)) AOut)
    (s : KSimSt π VK SK Sig) (t : τ) (a : TEv W Tr Sig Sec) :
    ((tlsSimKSProt A π).withSub (Sys.ofPorts FHK FA)).step (simResetKS π s, t) (.inr a) =
      SPComp.map (fun q => ((simResetKS π q.1.1, q.1.2), .inr q.2))
        (((simProtAKS A π).withSub FA).step (s, t) a) := by
  rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
    MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStartKS_inr]
  have hA : simActAKS A π (simResetKS π s) a = simActAKS A π s a := rfl
  simp only [hA, simProtAKS, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨s', g | o⟩ := r
  · cases hp : s'.2.2 <;>
      simp [tlsSimKSProt, fwdOut, simResetKS, AKE.TLSSquare.advOut, hp, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind]
  · simp [simResetKS, SPComp.pure_bind]

/-- The simulator over the channel, running with the two port halves of the memo under
\`srvImp\`, neither touches the heap nor fails. -/
theorem tlsKSSC_memo_world_pureNF (realV : TKey Sec → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, PureNF (realV k)) (hI : PureNF idealV) :
    ∀ u e, PureNF (((simSCOver (V := V) (tlsSimKSProt A π) (tlsFwdKS π)).withSub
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
    exact PureNF.map _ (simStartKS_pureNF A π s e)

/-- **The channel simulator of the handshake over the key schedule**: \`tlsSimKSProt\` with its
decisions read over the channel. -/
noncomputable def tlsChanSimKS :
    Simulator (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec) (FEv (TKey Sec))
      (HOut V ⊕ AOut) ((scHonView (V := V)).sum (eqView (E := TEv W Tr Sig Sec)
        (O := TOut W VK SK Sig Sec))) scSubView :=
  chanSim (tlsSimKSProt A π) (tlsFwdKS π)

end Stack

section StackSodh

open CatCrypt.Crypto.UCChanSMTLS CatCrypt.Crypto.UCChanStack CatCrypt.Crypto.UCChanSM
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.UCCoupling
open CatCrypt.Crypto.AKE.RecordView CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.CPaceSquare (withSub_pureNF pureNF_sample)
open CatCrypt.Crypto.AKE.TLSStack (cdUnitDist cdAdvantage_unit_eq)
open PubView (eqView)

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : CatCrypt.Crypto.PAKE.DHExtract.DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- **The bound of the TLS stack over the handshake over the Diffie-Hellman key schedule, with
one transcript per context**, at an environment \`Z\`: at the environment \`Zk\` reduced through
the sharing layer, the bound of \`tlsKS_realizesSim_sodh\`; \`rounds / |TKey Sec|\` for the
collisions of fresh keys; the probability that the run of the sharing layer over the simulator
over \`F_AKEImp … srvImp\` reaches a mixed context; and, at the environment \`Z₁\` reduced through
the simulator and the memo, over the keys \`i\` below the number of activations of \`Z₁\`, the
record bound \`recBound\` at the single-stage distinguisher of the reduction \`hopRedImp i Z₁\`. -/
noncomputable def tlsKSBound₁ (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  let realV := recRealView D tk nce hd L Sch
  let idealV := recIdealView (Pt := Pt) (Ct := Ct) L Sch
  let Zk := (shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec) realV
    fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).reduceEnv Z
  let Z₁ := (linkMemoImp (K := TKey Sec) (V := V) srvImp (KeySplit.trivial (TKey Sec))).reduceEnv
    ((simSCOver (V := V) (tlsSimKSProt A (sodhOf G π0)) (tlsFwdKS (sodhOf G π0))).reduceEnv
      (.inr .idle) Z)
  (ksBound (tlsInst (sodhOf G π0)) ((hsKS (Hs := Hs) A (sodhOf G π0).F.a0 false).reduction Zk) +
      (sigGapKS A (sodhOf G π0) Zk + tlsKSVertBound2 A (sodhOf G π0) Sc Zk)) +
    (Z.input.rounds * (Fintype.card (TKey Sec) : ℝ≥0∞)⁻¹ +
      prBad ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec) realV
          fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        ((tlsSimKSProt A (sodhOf G π0)).withSub
          (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)))
        (fun u => mixedB u.2.2) Z) +
    ∑ i ∈ Finset.range Z₁.input.rounds,
      recBound D tk nce hd L Sch (cdUnitDist
        (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i Z₁))

/-- **TLS 1.3 over the Diffie-Hellman key schedule behind the sharing layer realizes the
transcript functionality with the impersonation predicate \`srvImp\`.** Ideal functionality:
\`F_SC₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch)\`. Real world: the
handshake \`tlsRealKS A (sodhOf G π0)\` over the real key schedule (corner A of the square) behind
the sharing layer. Simulator: \`tlsChanSimKS\`. Bound: \`tlsKSBound₁\`. -/
theorem tls_stack_realizes_FSC₁_KS (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), (sodhOf G π0).O n = true)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    RealizesSim ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealKS A (sodhOf G π0)))
      (F_SC₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsChanSimKS A (sodhOf G π0))
      (tlsKSBound₁ A G π0 D tk nce hd L Sch) := by
  have hR := (recViews_pureNF D tk nce hd L Sch).1
  have hI := (recViews_pureNF (Pt := Pt) (Ct := Ct) D tk nce hd L Sch).2
  have hfresh : (KeySplit.trivial (TKey Sec)).fresh = fun _ => SPComp.sample (TKey Sec) := by
    funext p
    simp [KeySplit.fresh, KeySplit.trivial, SPComp.map, SPComp.bind_pure]
  have hG := simSCOver_memoImp_indist (KeySplit.trivial (TKey Sec))
    (recRealView D tk nce hd L Sch) (fun _ => recIdealView L Sch)
    (tlsSimKSProt A (sodhOf G π0)) (tlsFwdKS (sodhOf G π0)) srvImp hR (fun _ => hI)
  rw [hfresh] at hG
  have h := shareStackImp_realizes_of_memo srvImp (KeySplit.trivial (TKey Sec))
    (fun _ => SPComp.sample (TKey Sec)) (fun _ _ _ => rfl) (fun _ => (pureNF_sample _).2)
    avoids_sample (tlsRealKS A (sodhOf G π0)) (tlsSimKSProt A (sodhOf G π0))
    (tlsSimKSProt_opaque _ _) (tlsFwdKS _) (tlsSimKSProt_isFwd _ _) (tlsSimKSProt_fwdHon _ _)
    (tlsKS_realizesSim_sodh A G π0 hT hu hO) (recRealView D tk nce hd L Sch) hR
    (F_SC₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch)) hG
  intro ζ Z
  refine (h ζ Z).trans ?_
  simp only [tlsKSBound₁, memoBoundImp]
  gcongr with i hi
  rw [cdAdvantage_unit_eq _ _ _ (SPComp.bind_isPure (pureNF_sample _).1 fun k => (hR k).1) hI.1]
  exact advantageA_rec_le D tk nce hd L Sch hn _

/-- **The TLS stack over the Diffie-Hellman key schedule with one transcript per context
realizes the transcript functionality with a notice log behind \`tlsSimAKS\` on the adversary
port**, with the bound of \`tls_stack_realizes_FSC₁_KS\`. -/
theorem tls_stack_ucRealizes_FSCN₁_KS (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), (sodhOf G π0).O n = true)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    UCRealizes scHonView
      ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealKS A (sodhOf G π0)))
      (F_SCN₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsSimAKS A (sodhOf G π0)) (tlsSimAKS A (sodhOf G π0)).opaque_eqView
      (tlsKSBound₁ A G π0 D tk nce hd L Sch) := by
  have hR := (recViews_pureNF D tk nce hd L Sch).1
  have hI := (recViews_pureNF (Pt := Pt) (Ct := Ct) D tk nce hd L Sch).2
  have hD := simSCOver_memoImp_deferrableR (V := V) (tlsSimKSProt A (sodhOf G π0))
    (tlsFwdKS (sodhOf G π0)) (tlsSimKSProt_isFwd _ _)
    (tlsSimKSProt_deferrable_at _ _ fun p => SPComp.pure ((KeySplit.trivial (TKey Sec)).ph p))
    (fun FHK FA' s t a => tlsSimKSProt_adv_step_any _ _ FHK FA' s t a)
    (fun _ => rfl) (fun _ => rfl) srvImp (KeySplit.trivial (TKey Sec))
    (scViewK (KeySplit.trivial (TKey Sec)) (recRealView D tk nce hd L Sch)
      fun _ => recIdealView L Sch) (fun r k => by
      unfold scViewK
      split
      · exact hI
      · exact hR k)
    (fun s a q hq e => by
      rw [simStartKS_inr] at hq
      obtain ⟨r, -, rfl⟩ := isOutcome_map_iff.mp hq
      rcases r with ⟨_, _ | _⟩ <;> simp)
  have hreal : Realizes
      ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealKS A (sodhOf G π0)))
      ((simSCOver (V := V) (tlsSimKSProt A (sodhOf G π0)) (tlsFwdKS (sodhOf G π0))).withSub
        (Sys.ofPorts (memoHon (KeySplit.trivial (TKey Sec))
            (chanHon (scViewK (KeySplit.trivial (TKey Sec)) (recRealView D tk nce hd L Sch)
              fun _ => recIdealView L Sch)))
          (memoAdvImp srvImp (KeySplit.trivial (TKey Sec)) (advSysImp srvImp true fun p =>
            SPComp.pure ((KeySplit.trivial (TKey Sec)).ph p)))))
      (tlsKSBound₁ A G π0 D tk nce hd L Sch) := by
    have h := tls_stack_realizes_FSC₁_KS A G π0 hT hu hO D tk nce hd L hn Sch
    unfold F_SC₁Imp at h
    rw [F_SC₁ImpK_eq_ofPorts] at h
    exact h
  exact hD.ucRealizes (noticeUpdKS_pureNF _)
    (memoAdvImp_pureNF _ _ (advSysImp_pureNF_of _ _ _ fun _ => pureNF_pure _))
    (simProtAKS_start_pureNF _ _) (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)
    (tlsKSSC_memo_world_pureNF _ _ _ _ hR hI) .ack scHonView hreal

end StackSodh

end CatCrypt.Crypto.AKE.TLSStackKS
