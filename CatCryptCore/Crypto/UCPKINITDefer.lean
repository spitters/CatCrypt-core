/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDefer
public import CatCryptCore.Crypto.UCFAKENotice
public import CatCryptCore.Crypto.PKINIT.SquareFinal
public import CatCryptCore.Crypto.AKE.X3DHSquarePrekey

/-!
# PKINIT realizes the authenticated key exchange with a notice log, simulator on the adversary port

The PKINIT simulator `pkinitSimProt A` relays the honest port and records a new session in its
copy of the filtered state at the honest event (`pkinitHonUpd`). Its deferred form
`pkinitSimA A` on the adversary port of `F_AKEN (SPComp.sample Sec) true`, the authenticated key
exchange with a notice log, reads the log and records the sessions it has not seen. The instance
of `MultiHybrid.Deferrable` gives the `UCRealizes` statements with the bounds of
`pkinit_filt_realizesSim_gapDH` and `pkinit_realizesSim_gapDH`, under the hypotheses of those
theorems.

## Main results

* `pkinitHonUpd`, `pkinitAdvDec`, `pkinitSimActA`, `pkinitAdvOut`: the update on an honest
  event, and the decision and the output of the simulator on the adversary ports.
* `realAdvK_recs_isSome`: a step of the adversary port of the filtered protocol keeps the
  sessions that have a record.
* `pkinitSimCore_inr_spec`: on an adversary event the simulator does not call the honest port,
  stores no output when it answers without a call, and keeps the sessions that have a record.
* `pkinitSimProt_relaysHonest`: the simulator relays the honest port with the update
  `pkinitHonUpd`.
* `pkinitSimProtA`, `pkinitNoticeUpd`, `pkinitSimA`: the adversary half of the simulator, its
  update on a notice, and the simulator on the adversary port.
* `pkinitSimProt_deferrable`: the PKINIT simulator defers, with the agreement
  `PkinitSameSessions`.
* `pkinit_ucRealizes_of_realizesSim`: every realization behind `pkinitSim A` is a `UCRealizes`
  statement for the functionality with a notice log behind `pkinitSimA A`, with the same bound.
* `pkinit_filt_ucRealizes_gapDH`, `pkinit_ucRealizes_gapDH`: the filtered protocol and PKINIT
  realize the functionality with a notice log behind `pkinitSimA`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.AKE.X3DHSquarePrekey (mem_support_of_isOutcome_liftPMF')
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open scoped ENNReal

/-! ## The simulator on an adversary event -/

section

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The update of the PKINIT simulator on an honest event: the step of the honest port of the
protocol on its copy of the filtered state, which records a new session. -/
noncomputable def pkinitHonUpd (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (e : HEv) :
    SPComp (PSimSt S W N Tm M VK SK Sig Sec Ct) :=
  liftPMF ((realHonK lazyKDF s.1 e).map fun p => (p.2, none))

/-- The decision of the simulator on an adversary event: a call of the adversary port of the
functionality or an output on the adversary port. -/
def pkinitAdvDec : FEv Sec ⊕ POut W N VK SK Sig Sec Ct → AEv Sec ⊕ POut W N VK SK Sig Sec Ct
  | .inl (.inr g) => .inl g
  | .inr o => .inr o
  | .inl (.inl _) => .inr .ack

/-- The start of the simulator on an adversary event, with its decision on the adversary
ports. -/
noncomputable def pkinitSimActA (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (a : PEv W N Tm M Sig Ct) :
    SPComp (PSimSt S W N Tm M VK SK Sig Sec Ct × (AEv Sec ⊕ POut W N VK SK Sig Sec Ct)) :=
  liftPMF ((pkinitSimCore A s (.inr a)).map fun q => (q.1, pkinitAdvDec q.2))

/-- The output of the simulator on an answer of the adversary port of the functionality. -/
def pkinitAdvOut : Option (POut W N VK SK Sig Sec Ct) → POut W N VK SK Sig Sec Ct
  | none => .ack
  | some r => r

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- `completeP` calls the adversary port or outputs with no stored output, and its copy of the
state is the state after the step. -/
theorem completeP_spec (s s' : PRSt S W N Tm M VK SK Sec) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) :
    (∀ h, (completeP s s' x o).2 ≠ .inl (.inl h)) ∧
      (∀ o', (completeP s s' x o).2 = .inr o' → (completeP s s' x o).1.2 = none) ∧
      (completeP s s' x o).1.1 = s' := by
  unfold completeP deliverP
  repeat' split
  all_goals simp

omit [DecidableEq Sec] in
/-- **A step of the adversary port of the filtered protocol keeps the sessions that have a
record.** -/
theorem realAdvK_recs_isSome (s : PRSt S W N Tm M VK SK Sec) (a : PEv W N Tm M Sig Ct)
    (p : POut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hp : p ∈ (realAdvK lazyKDF A true s a).support) (y : Inst) :
    (p.2.st.recs y).isSome = (s.st.recs y).isSome := by
  have hb : Grows s p.2 := by
    rcases filtO_support A s (.inr a) (.inr p.1, p.2)
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩) with h | ⟨_, _, _, _, h, -⟩
    · exact h
    · cases h
  have hf : ∀ r, s.st.recs y = some r → ∃ r', p.2.st.recs y = some r' := by
    have hst : p.2.st = s.st → ∀ r, s.st.recs y = some r → ∃ r', p.2.st.recs y = some r' :=
      fun h r hr => ⟨r, by rw [h]; exact hr⟩
    have hg : Grow s p.2 → ∀ r, s.st.recs y = some r → ∃ r', p.2.st.recs y = some r' :=
      fun h r hr => let ⟨r', hr', _⟩ := h.2.1 y r hr; ⟨r', hr'⟩
    cases a with
    | idle => obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp; exact hst rfl
    | poll =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
      intro r hr
      refine ⟨r, ?_⟩
      change (pollStep s.st).1.recs y = some r
      unfold pollStep
      split <;> exact hr
    | pubC q =>
      obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact hst (ltCAt_frame A s q l hl).1
    | pubK q =>
      obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact hst (ltKAt_frame A s q l hl).1
    | corrupt pid => exact hg (corruptK_frame A s pid p hp).1
    | asReq sid pid t => exact hst (asReqStep_frame A s (sid, pid) t p hp).1
    | kdcRecv sid pid t n1 n2 X σ =>
      exact hg (kdcRecvK_grow A lazyKDF true s (sid, pid) t n1 n2 X σ p hp).1
    | cliRecv sid pid Y σ ct =>
      exact hg (cliRecvK_grow A lazyKDF true s (sid, pid) Y σ ct p hp).1
    | kdf i =>
      obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact hst rfl
  rw [Bool.eq_iff_iff]
  simp only [Option.isSome_iff_exists]
  exact ⟨fun ⟨r', h⟩ => let ⟨r, hr, _⟩ := hb.1 y r' h; ⟨r, hr⟩, fun ⟨r, h⟩ => hf r h⟩

/-- **The simulator on an adversary event** does not call the honest port of the functionality,
stores no output when it answers without a call, and keeps the sessions of its copy that have a
record. -/
theorem pkinitSimCore_inr_spec (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (a : PEv W N Tm M Sig Ct)
    (q : PSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct))
    (hq : q ∈ (pkinitSimCore A s (.inr a)).support) :
    (∀ h, q.2 ≠ .inl (.inl h)) ∧ (∀ o, q.2 = .inr o → q.1.2 = none) ∧
      ∀ y, (q.1.1.st.recs y).isSome = (s.1.st.recs y).isSome := by
  have hgen : ∀ e : PEv W N Tm M Sig Ct,
      q ∈ ((realAdvK lazyKDF A true s.1 e).map fun p => ((p.2, none), .inr p.1)).support →
        (∀ h, q.2 ≠ .inl (.inl h)) ∧ (∀ o, q.2 = .inr o → q.1.2 = none) ∧
          ∀ y, (q.1.1.st.recs y).isSome = (s.1.st.recs y).isSome := by
    intro e h
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨by simp, by simp, realAdvK_recs_isSome A s.1 e p hp⟩
  cases a with
  | corrupt pid =>
    change q ∈ (if Pending s.1 pid then PMF.pure ((s.1, none), .inr .ack) else
      (corruptK A s.1 pid).map fun p =>
        ((p.2, some p.1), .inl (.inr (.corrupt pid)))).support at hq
    split at hq
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
      exact ⟨by simp, by simp, fun _ => rfl⟩
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      exact ⟨by simp, by simp, realAdvK_recs_isSome A s.1 (.corrupt pid) p hp⟩
  | kdcRecv sid pid t n1 n2 X σ =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    obtain ⟨h1, h2, h3⟩ := completeP_spec s.1 p.2 (sid, pid) p.1
    exact ⟨h1, h2, fun y => by
      rw [h3]; exact realAdvK_recs_isSome A s.1 (.kdcRecv sid pid t n1 n2 X σ) p hp y⟩
  | cliRecv sid pid Y σ ct =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    obtain ⟨h1, h2, h3⟩ := completeP_spec s.1 p.2 (sid, pid) p.1
    exact ⟨h1, h2, fun y => by
      rw [h3]; exact realAdvK_recs_isSome A s.1 (.cliRecv sid pid Y σ ct) p hp y⟩
  | idle => exact hgen _ hq
  | poll => exact hgen _ hq
  | pubC q => exact hgen _ hq
  | pubK q => exact hgen _ hq
  | asReq sid pid t => exact hgen _ hq
  | kdf i => exact hgen _ hq

/-- On an adversary event the simulator decides on the adversary ports, and a decision that is
an output leaves no stored output. -/
theorem pkinitSimStart_inr (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (a : PEv W N Tm M Sig Ct) :
    (pkinitSimProt A).start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => pkinitSimReset r.1) r.2, Sum.map Sum.inr Sum.inr r.2))
      (pkinitSimActA A s a) := by
  simp only [pkinitSimProt, pkinitSimStart, pkinitSimActA, ← map_liftPMF, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]
  refine bind_congr_isOutcome fun q hq => ?_
  obtain ⟨h1, h2, -⟩ := pkinitSimCore_inr_spec A s a q (mem_support_of_isOutcome_liftPMF' hq)
  obtain ⟨s', (h | g) | o⟩ := q
  · exact absurd rfl (h1 h)
  · rfl
  · have h := h2 o rfl
    simp only [liftPDec, pkinitAdvDec, Sum.elim_inr, Sum.map_inr, pkinitSimReset]
    congr 2
    exact Prod.ext rfl h

/-- **The PKINIT simulator relays the honest port**: an honest event goes to the functionality
unchanged, the copy of the filtered state is updated by `pkinitHonUpd`, and the answer of the
functionality on its honest port is the honest output. -/
theorem pkinitSimProt_relaysHonest :
    (pkinitSimProt A).RelaysHonest id pkinitHonUpd pkinitSimReset where
  start_inl s e := by
    simp [pkinitSimProt, pkinitSimStart, pkinitSimCore, pkinitHonUpd, pkinitSimReset, liftPDec,
      ← map_liftPMF, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  resume_inl s o := by simp [pkinitSimProt, pkinitSimReset, fwdOut]
  finish_inl s o := by simp [pkinitSimProt, pkinitSimReset, fwdOut]
  start_inr s a := ⟨SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => pkinitSimReset r.1) r.2, r.2)) (pkinitSimActA A s a), by
    rw [pkinitSimStart_inr]; simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  resume_inr s o := ⟨SPComp.pure (pkinitSimReset s, .inr (pkinitAdvOut s.2)), by
    cases hp : s.2 <;>
      simp [pkinitSimProt, fwdOut, pkinitSimReset, pkinitAdvOut, hp, SPComp.map]⟩
  finish_inr s o := ⟨SPComp.pure (pkinitSimReset s, pkinitAdvOut s.2), by
    cases hp : s.2 <;>
      simp [pkinitSimProt, fwdOut, pkinitSimReset, pkinitAdvOut, hp, SPComp.map]⟩

/-! ## The deferral -/

/-- The PKINIT simulator on adversary events, as a hybrid on the adversary port of the
functionality: `pkinitSimActA` at the start, and the stored output on the answer. -/
noncomputable def pkinitSimProtA :
    MultiHybrid (PSimSt S W N Tm M VK SK Sig Sec Ct) (PEv W N Tm M Sig Ct)
      (POut W N VK SK Sig Sec Ct) (AEv Sec) AOut where
  init := (pkinitSimProt A).init
  fuel := 0
  start s a := SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => pkinitSimReset r.1) r.2, r.2)) (pkinitSimActA A s a)
  resume s _ := SPComp.pure (pkinitSimReset s, .inr (pkinitAdvOut s.2))
  finish s _ := SPComp.pure (pkinitSimReset s, pkinitAdvOut s.2)
  start_noFail _ _ := (PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩).2
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The update of the simulator's copy on the notice of a new session: `pkinitHonUpd` at the
event of the notice. -/
noncomputable def pkinitNoticeUpd (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (n : Notice) :
    SPComp (PSimSt S W N Tm M VK SK Sig Sec Ct) :=
  pkinitHonUpd s (.newSession n.sid n.pid n.peer n.role)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq Sec] in
/-- The update on a notice neither touches the heap nor fails. -/
theorem pkinitNoticeUpd_pureNF (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (n : Notice) :
    PureNF (pkinitNoticeUpd s n) :=
  ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- **The PKINIT simulator on the adversary port** of the functionality with a notice log: it
reads the log, records each session it has not seen, and continues as `pkinitSimProtA`. -/
noncomputable def pkinitSimA :
    MultiHybrid (PSimSt S W N Tm M VK SK Sig Sec Ct × ℕ × Option (PEv W N Tm M Sig Ct))
      (PEv W N Tm M Sig Ct) (POut W N VK SK Sig Sec Ct) (AEv Sec ⊕ Unit) (AOut ⊕ List Notice) :=
  (pkinitSimProtA A).defer pkinitNoticeUpd (fun s n => (pkinitNoticeUpd_pureNF s n).2) .ack

/-- The copy of the simulator and the state of the functionality have records for the same
sessions. -/
def PkinitSameSessions (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (t : St Sec) : Prop :=
  ∀ x, (s.1.st.recs x).isSome = (t.recs x).isSome

/-- The start of `pkinitSimProtA` neither touches the heap nor fails. -/
theorem pkinitSimProtA_start_pureNF (s : PSimSt S W N Tm M VK SK Sig Sec Ct)
    (a : PEv W N Tm M Sig Ct) :
    PureNF ((pkinitSimProtA A).start s a) := by
  simp only [pkinitSimProtA, pkinitSimActA]
  exact PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq Sec] in
/-- An outcome of the update on a new session has the session records of `addSession`. -/
theorem pkinitHonUpd_newSession_st (s s' : PSimSt S W N Tm M VK SK Sig Sec Ct) (sid : SessionId)
    (pid peer : PartyId) (role : Role)
    (hs' : IsOutcome (pkinitHonUpd s (.newSession sid pid peer role)) s') :
    s'.1.st = addSession s.1.st (sid, pid) peer role := by
  obtain ⟨p, hp, rfl⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp (mem_support_of_isOutcome_liftPMF' hs')
  simp only [realHonK] at hp
  split at hp
  · obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp; rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    have hc : (s.1.st.recs (sid, pid)).isSome = true := by
      grind [Option.isSome_iff_ne_none]
    simp [addSession, hc]

/-- **The PKINIT simulator defers**: its adversary half is `pkinitSimProtA`, the update on a
notice is `pkinitNoticeUpd`, and the agreement is `PkinitSameSessions`. -/
theorem pkinitSimProt_deferrable :
    (pkinitSimProt A).Deferrable pkinitHonUpd pkinitSimReset (pkinitSimProtA A) honSys
      (advSysImp (fun _ => false) true fun _ => SPComp.sample Sec) pkinitNoticeUpd St.notices
      PkinitSameSessions where
  relays := pkinitSimProt_relaysHonest A
  adv_step s t a := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
      MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, pkinitSimStart_inr]
    have hA : pkinitSimActA A (pkinitSimReset s) a = pkinitSimActA A s a := rfl
    simp only [hA, pkinitSimProtA, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨s', g | o⟩ := r
    · cases hp : s'.2 <;>
        simp [pkinitSimProt, fwdOut, pkinitSimReset, pkinitAdvOut, hp, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
    · simp [pkinitSimReset, SPComp.pure_bind]
  adv_inv s t a q hst hq := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl] at hq
    obtain ⟨r, hr, h2⟩ := isOutcome_bind hq
    simp only [pkinitSimProtA, pkinitSimActA] at hr h2
    obtain ⟨r₁, hr₁, rfl⟩ := isOutcome_map_iff.mp hr
    obtain ⟨⟨s₀, d⟩, hr₀, rfl⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp (mem_support_of_isOutcome_liftPMF' hr₁)
    have hrec := (pkinitSimCore_inr_spec A s a _ hr₀).2.2
    rcases hd : pkinitAdvDec d with g | o
    · simp only [hd, Sum.elim_inl] at h2
      obtain ⟨q', hq', h3⟩ := isOutcome_bind h2
      obtain ⟨r₂, hr₂, rfl⟩ := isOutcome_map_iff.mp h3
      obtain rfl := isOutcome_pure hr₂
      obtain ⟨hn, hx⟩ := advSysImp_outcome _ _ _ t g q' hq'
      exact ⟨fun x => (hrec x).trans ((hst x).trans (hx x).symm), hn⟩
    · simp only [hd, Sum.elim_inr] at h2
      obtain rfl := isOutcome_pure h2
      exact ⟨fun x => (hrec x).trans (hst x), rfl⟩
  hon_step t e := by
    cases e with
    | newSession sid pid peer role =>
      by_cases hx : (t.recs (sid, pid)).isSome
      · refine ⟨addSession t (sid, pid) peer role, .ok, [], rfl, by simp [addSession, hx],
          fun s hs => ⟨?_, ?_⟩⟩
        · have hc : (s.1.st.recs (sid, pid)).isNone = false := by
            have := hs (sid, pid); simp_all
          simp [pkinitHonUpd, realHonK, pkinitSimReset, hc, MultiHybrid.catchUp, PMF.pure_map,
            ← liftPMF_pure, SPComp.map, SPComp.pure_bind]
        · intro s' hs'
          obtain rfl := isOutcome_pure hs'
          intro y; simp [addSession, hx, hs y]
      · refine ⟨addSession t (sid, pid) peer role, .ok, [⟨sid, pid, peer, role⟩], rfl,
          by simp [addSession, hx], fun s hs => ⟨?_, ?_⟩⟩
        · simp [pkinitHonUpd, pkinitNoticeUpd, pkinitSimReset, MultiHybrid.catchUp, SPComp.map]
        · intro s' hs'
          simp only [MultiHybrid.catchUp, pkinitNoticeUpd] at hs'
          obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
          obtain rfl := isOutcome_pure h₂
          have hst := pkinitHonUpd_newSession_st s s₁ sid pid peer role h₁
          intro y
          rw [hst, addSession_recs_isSome, addSession_recs_isSome, hs y]
    | getKey sid pid =>
      refine ⟨t, .key (keyOf t (sid, pid)), [], rfl, by simp, fun s hs => ⟨?_, ?_⟩⟩
      · simp [pkinitHonUpd, realHonK, pkinitSimReset, MultiHybrid.catchUp, PMF.pure_map,
          ← liftPMF_pure, SPComp.map, SPComp.pure_bind]
      · intro s' hs'
        obtain rfl := isOutcome_pure hs'
        exact hs
  init_fwd := rfl
  init_log := rfl
  init_agree := fun _ => rfl

/-- **A realization behind the PKINIT simulator is a realization of the functionality with a
notice log behind the simulator on the adversary port** (composition lemma), with the same
bound. -/
theorem pkinit_ucRealizes_of_realizesSim {υ : Type}
    {R : Sys υ (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct)}
    {b : (ζ : Type) →
      Env (Strat ζ (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct)) ζ → ℝ≥0∞}
    (hR : RealizesSim R (F_AKE (SPComp.sample Sec) true) (pkinitSim A) b) :
    UCRealizes keHonView R (F_AKEN (SPComp.sample Sec) true)
      (pkinitSimA A) (pkinitSimA A).opaque_eqView b :=
  (pkinitSimProt_deferrable A).ucRealizes pkinitNoticeUpd_pureNF (advSysImp_pureNF _ _)
    (pkinitSimProtA_start_pureNF A) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _) (pkinitSimWorld_pureNF A) .ack keHonView hR

end

/-! ## The statements under gap Diffie–Hellman -/

section Final

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]
  (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The filtered PKINIT protocol realizes the authenticated key exchange with a notice log
behind a simulator on the adversary port, under gap Diffie–Hellman** (genuine UC), with the
bound of `pkinit_filt_realizesSim_gapDH`. -/
theorem pkinit_filt_ucRealizes_gapDH (hR : ReqInj (pkinitDHAlg G A₀))
    (hM : A₀.mode = .rfc8636) (hS : ShareInj (pkinitDHAlg G A₀))
    (henc : ∀ k cf p, A₀.decPart k (A₀.encPart k cf p) = some p) :
    UCRealizes keHonView
      (pkinitFiltOfK (lazyKDF (D := KInp W M) (K := Sec)) (pkinitDHAlg G A₀))
      (F_AKEN (SPComp.sample Sec) true)
      (pkinitSimA (pkinitDHAlg G A₀)) (pkinitSimA (pkinitDHAlg G A₀)).opaque_eqView
      (fun _ Z =>
        pkinitGdhBound G A₀ Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitSlotDistBound (pkinitDHAlg G A₀) Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z)
          (OProt.isQueryBound_oracle_reduction Z)) :=
  pkinit_ucRealizes_of_realizesSim _ (pkinit_filt_realizesSim_gapDH G A₀ hR hM hS henc)

/-- **PKINIT in DH mode with the key derivation of RFC 8636 realizes the authenticated key
exchange with a notice log behind a simulator on the adversary port** (genuine UC), with the
bound of `pkinit_realizesSim_gapDH`: the EUF-CMA bound `pkinitSigBound`, the gap Diffie–Hellman
bound `pkinitGdhBound` and the reply-key bound `pkinitSlotDistBound`. -/
theorem pkinit_ucRealizes_gapDH (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀))
    (henc : ∀ k cf p, A₀.decPart k (A₀.encPart k cf p) = some p)
    (P : Finset PartyId) :
    UCRealizes keHonView (pkinitRealOf (pkinitDHAlg G A₀)) (F_AKEN (SPComp.sample Sec) true)
      (pkinitSimA (pkinitDHAlg G A₀)) (pkinitSimA (pkinitDHAlg G A₀)).opaque_eqView
      (fun _ Z =>
        pkinitSigBound (pkinitDHAlg G A₀) P
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitGdhBound G A₀ Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitSlotDistBound (pkinitDHAlg G A₀) Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z)
          (OProt.isQueryBound_oracle_reduction Z)) :=
  pkinit_ucRealizes_of_realizesSim _ (pkinit_realizesSim_gapDH G A₀ hR hM hS henc P)

end Final

end CatCrypt.Crypto.PKINIT
