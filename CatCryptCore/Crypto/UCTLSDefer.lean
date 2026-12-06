/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDefer
public import CatCryptCore.Crypto.UCFAKENotice
public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.AKE.X3DHSquarePrekey

/-!
# TLS 1.3 realizes the unilateral key exchange with a notice log, simulator on the adversary port

The TLS simulator `tlsSimProt A` relays the honest port and records a new session in its copy
of the filtered state at the honest event (`honUpd`). Its deferred form `tlsSimA A` on the
adversary port of `F_AKENImpK … srvImp true`, the unilaterally authenticated key exchange with
a notice log, reads the log and records the sessions it has not seen. The instance of
`MultiHybrid.Deferrable` gives the `UCRealizes` statements with the bounds of
`tls_filt_realizesSim_gapDH` and `tls_realizesSim_gapDH`.

## Main results

* `honUpd`, `advDec`, `simActA`, `advOut`: the update on an honest event, and the decision and
  the output of the simulator on the adversary ports.
* `simCore_inr_spec`: on an adversary event the simulator does not call the honest port, stores
  no output when it answers without a call, and keeps the sessions that have a record.
* `tlsSimProt_relaysHonest`: the simulator relays the honest port with the update `honUpd`.
* `simProtA`, `noticeUpd`, `tlsSimA`: the adversary half of the simulator, its update on a
  notice, and the simulator on the adversary port.
* `tlsSimProt_deferrable`: the TLS simulator defers, with the agreement `SameSessions`.
* `ucRealizes_of_realizesSim`: every realization behind `tlsSim A` is a `UCRealizes` statement
  for the functionality with a notice log behind `tlsSimA A`, with the same bound.
* `tls_filt_ucRealizes_gapDH`, `tls_ucRealizes_gapDH`: the filtered protocol and TLS 1.3
  realize the functionality with a notice log behind `tlsSimA`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquare

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.AKE.X3DHSquarePrekey (mem_support_of_isOutcome_liftPMF')
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map)
open scoped ENNReal

/-! ## Session records under the steps of the protocol -/

section Recs

variable {S W Tr VK SK Sig Sec T : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  (κ : KDFOp T (TInp Tr W) Sec) (A : TLSAlg S W Tr VK SK Sig Sec)

/-- `setRec` at a session with a record keeps the sessions that have a record. -/
theorem setRec_recs_isSome {K : Type} (t : St K) (x : Inst) (r : Rec K)
    (hx : (t.recs x).isSome) (y : Inst) :
    ((setRec t x r).recs y).isSome = (t.recs y).isSome := by
  by_cases hy : y = x
  · subst hy; simp [setRec, hx]
  · simp [setRec, Function.update_of_ne hy]

/-- `impStepOf` keeps the sessions that have a record. -/
theorem impStepOf_recs_isSome {K : Type} (imp : Rec K → Bool) (t : St K) (x y : Inst) :
    ((impStepOf imp t x).recs y).isSome = (t.recs y).isSome := by
  unfold impStepOf impStep
  repeat' split
  all_goals first
    | rfl
    | exact setRec_recs_isSome _ _ _ (by simp [*]) _

omit [Fintype S] [Nonempty S] [DecidableEq W] in
/-- `setKey` keeps the sessions that have a record. -/
theorem setKey_recs_isSome (s : TRStT S W Tr VK SK Sec T) (x : Inst) (k : TKey Sec) (ro : T)
    (y : Inst) : (((setKey s x k ro).st).recs y).isSome = (s.st.recs y).isSome := by
  unfold setKey
  split
  · exact setRec_recs_isSome _ _ _ (by simp [*]) _
  · rfl

omit [Fintype S] [Nonempty S] [DecidableEq W] in
/-- `ltAt` keeps the session records. -/
theorem ltAt_st (s : TRStT S W Tr VK SK Sec T) (pid : PartyId)
    (p : (VK × SK) × TRStT S W Tr VK SK Sec T) (hp : p ∈ (ltAt A s pid).support) :
    p.2.st = s.st := by
  unfold ltAt at hp
  split at hp
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp; rfl
  · obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp; rfl

omit [DecidableEq W] in
/-- `helloStep` keeps the session records. -/
theorem helloStep_st (s : TRStT S W Tr VK SK Sec T) (x : Inst)
    (p : TOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T)
    (hp : p ∈ (helloStep A s x).support) : p.2.st = s.st := by
  unfold helloStep at hp
  repeat' split at hp
  all_goals first
    | (obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp; rfl)
    | (obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp; rfl)

omit [DecidableEq W] in
/-- `srvRecvK` keeps the session records. -/
theorem srvRecvK_st (s : TRStT S W Tr VK SK Sec T) (x : Inst) (X : W)
    (p : TOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T)
    (hp : p ∈ (srvRecvK κ A s x X).support) : p.2.st = s.st := by
  unfold srvRecvK at hp
  repeat' split at hp
  all_goals first
    | (obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp; rfl)
    | (obtain ⟨l, hl, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
       obtain ⟨y, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
       obtain ⟨σ, -, h4⟩ := (PMF.mem_support_bind_iff _ _ _).mp h3
       obtain ⟨sf, -, h5⟩ := (PMF.mem_support_bind_iff _ _ _).mp h4
       obtain ⟨cf, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h5
       exact ltAt_st A _ _ _ hl)

omit [Fintype S] [Nonempty S] [DecidableEq W] in
/-- `cliCheckK` keeps the session records. -/
theorem cliCheckK_st [DecidableEq Tr] [DecidableEq Sec] (filt : Bool)
    (s : TRStT S W Tr VK SK Sec T) (x : Inst) (Y : W) (σ : Sig) (sf : Sec)
    (p : Option (Tr × W × Sec) × TRStT S W Tr VK SK Sec T)
    (hp : p ∈ (cliCheckK κ A filt s x Y σ sf).support) : p.2.st = s.st := by
  unfold cliCheckK at hp
  repeat' split at hp
  all_goals first
    | (obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp; rfl)
    | (obtain ⟨l, hl, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
       obtain ⟨sv, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
       split at h3
       · obtain ⟨cf, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h3
         exact ltAt_st A _ _ _ hl
       · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h3
         exact ltAt_st A _ _ _ hl)

omit [Fintype S] [Nonempty S] [DecidableEq W] in
/-- `corruptK` keeps the sessions that have a record. -/
theorem corruptK_recs (s : TRStT S W Tr VK SK Sec T) (pid : PartyId)
    (p : TOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T)
    (hp : p ∈ (corruptK A s pid).support) : p.2.st.recs = s.st.recs := by
  unfold corruptK at hp
  split at hp
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp; rfl
  · obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    change (corruptStep l.2.st pid).recs = _
    rw [corruptStep, ltAt_st A _ _ _ hl]

end Recs

/-! ## The simulator relays the honest port -/

section

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The update of the TLS simulator on an honest event: the step of the honest port of the
protocol on its copy of the filtered state, which records a new session. -/
noncomputable def honUpd (s : TSimSt S W Tr VK SK Sig Sec) (e : HEv) :
    SPComp (TSimSt S W Tr VK SK Sig Sec) :=
  liftPMF ((realHonK lazyKDF s.1 e).map fun p => (p.2, s.2.1, none))

/-- The decision of the simulator on an adversary event: a call of the adversary port of the
functionality or an output on the adversary port. -/
def advDec : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec → AEv (TKey Sec) ⊕ TOut W VK SK Sig Sec
  | .inl (.inr g) => .inl g
  | .inr o => .inr o
  | .inl (.inl _) => .inr .ack

/-- The start of the simulator on an adversary event, with its decision on the adversary
ports. -/
noncomputable def simActA (s : TSimSt S W Tr VK SK Sig Sec) (a : TEv W Tr Sig Sec) :
    SPComp (TSimSt S W Tr VK SK Sig Sec × (AEv (TKey Sec) ⊕ TOut W VK SK Sig Sec)) :=
  liftPMF ((simCore A s (.inr a)).map fun q => (q.1, advDec q.2))

/-- The output of the simulator on an answer of the adversary port of the functionality. -/
def advOut : Option (TOut W VK SK Sig Sec) → TOut W VK SK Sig Sec
  | none => .ack
  | some r => r

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- `deliver` calls the adversary port or outputs with no stored output, and keeps the sessions
that have a record. -/
theorem deliver_spec (rs : TRSt S W Tr VK SK Sec) (inp : Inst → Option (TInp Tr W)) (x : Inst)
    (tSF : Tr) (Z : W) (cf : Sec) (o : TOut W VK SK Sig Sec)
    (q : TSimSt S W Tr VK SK Sig Sec × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
    (hq : q ∈ (deliver A rs inp x tSF Z cf o).support) :
    (∀ h, q.2 ≠ .inl (.inl h)) ∧ (∀ o', q.2 = .inr o' → q.1.2.2 = none) ∧
      ∀ y, (q.1.1.st.recs y).isSome = (rs.st.recs y).isSome := by
  unfold deliver at hq
  split at hq
  · split at hq
    · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      exact ⟨by simp, by simp, setKey_recs_isSome _ _ _ _⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
      exact ⟨by simp, by simp, setKey_recs_isSome _ _ _ _⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
    exact ⟨by simp, by simp, fun _ => rfl⟩

/-- **The simulator on an adversary event** does not call the honest port of the functionality,
stores no output when it answers without a call, and keeps the sessions of its copy that have a
record. -/
theorem simCore_inr_spec (s : TSimSt S W Tr VK SK Sig Sec) (a : TEv W Tr Sig Sec)
    (q : TSimSt S W Tr VK SK Sig Sec × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
    (hq : q ∈ (simCore A s (.inr a)).support) :
    (∀ h, q.2 ≠ .inl (.inl h)) ∧ (∀ o, q.2 = .inr o → q.1.2.2 = none) ∧
      ∀ y, (q.1.1.st.recs y).isSome = (s.1.st.recs y).isSome := by
  cases a with
  | idle =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    exact ⟨by simp, by simp, fun _ => rfl⟩
  | poll =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    refine ⟨by simp, by simp, fun y => ?_⟩
    change (((pollStep s.1.st).1).recs y).isSome = _
    unfold pollStep; split <;> rfl
  | pub pid =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact ⟨by simp, by simp, fun y => by rw [ltAt_st A _ _ _ hl]⟩
  | corrupt pid =>
    simp only [simCore] at hq
    split at hq
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
      exact ⟨by simp, by simp, fun _ => rfl⟩
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      exact ⟨by simp, by simp, fun y => by rw [corruptK_recs A _ _ _ hp]⟩
  | hello sid pid =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact ⟨by simp, by simp, fun y => by rw [helloStep_st A _ _ _ hp]⟩
  | srvRecv sid pid X =>
    simp only [simCore, simSrvRecv] at hq
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have hst := srvRecvK_st lazyKDF A _ _ _ _ hp
    split
    · exact ⟨by simp, by simp, fun y => by
        rw [impStepOf_recs_isSome, hst]⟩
    · exact ⟨by simp, by simp, fun y => by rw [hst]⟩
  | cliRecv sid pid Y σ sf =>
    simp only [simCore] at hq
    obtain ⟨c, hc, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
    have hst := cliCheckK_st lazyKDF A _ _ _ _ _ _ _ hc
    split at h2
    · obtain ⟨h1, h2', h3⟩ := deliver_spec A _ _ _ _ _ _ _ _ h2
      exact ⟨h1, h2', fun y => by rw [h3, hst]⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h2
      exact ⟨by simp, by simp, fun y => by rw [hst]⟩
  | srvFin sid pid cfin =>
    simp only [simCore] at hq
    split at hq
    · exact deliver_spec A _ _ _ _ _ _ _ _ hq
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hq
      exact ⟨by simp, by simp, fun _ => rfl⟩
  | kdf x =>
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact ⟨by simp, by simp, fun _ => rfl⟩

/-- On an adversary event the simulator decides on the adversary ports, and a decision that is
an output leaves no stored output. -/
theorem simStart_inr (s : TSimSt S W Tr VK SK Sig Sec) (a : TEv W Tr Sig Sec) :
    (tlsSimProt A).start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => simReset r.1) r.2, Sum.map Sum.inr Sum.inr r.2))
      (simActA A s a) := by
  simp only [tlsSimProt, simStart, simActA, ← map_liftPMF, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]
  refine bind_congr_isOutcome fun q hq => ?_
  obtain ⟨h1, h2, -⟩ := simCore_inr_spec A s a q (mem_support_of_isOutcome_liftPMF' hq)
  obtain ⟨s', (h | g) | o⟩ := q
  · exact absurd rfl (h1 h)
  · rfl
  · have h := h2 o rfl
    simp only [liftDec, advDec, Sum.elim_inr, Sum.map_inr, simReset]
    congr 2
    exact Prod.ext rfl (Prod.ext rfl h)

/-- **The TLS simulator relays the honest port**: an honest event goes to the functionality
unchanged, the copy of the filtered state is updated by `honUpd`, and the answer of the
functionality on its honest port is the honest output. -/
theorem tlsSimProt_relaysHonest : (tlsSimProt A).RelaysHonest id honUpd simReset where
  start_inl s e := by
    simp [tlsSimProt, simStart, simCore, honUpd, simReset, liftDec, ← map_liftPMF, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
  resume_inl s o := by simp [tlsSimProt, simReset, fwdOut]
  finish_inl s o := by simp [tlsSimProt, simReset, fwdOut]
  start_inr s a := ⟨SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simReset r.1) r.2, r.2)) (simActA A s a), by
    rw [simStart_inr]; simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  resume_inr s o := ⟨SPComp.pure (simReset s, .inr (advOut s.2.2)), by
    cases hp : s.2.2 <;> simp [tlsSimProt, fwdOut, simReset, advOut, hp, SPComp.map]⟩
  finish_inr s o := ⟨SPComp.pure (simReset s, advOut s.2.2), by
    cases hp : s.2.2 <;> simp [tlsSimProt, fwdOut, simReset, advOut, hp, SPComp.map]⟩

end

/-! ## The deferral -/

section

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The TLS simulator on adversary events, as a hybrid on the adversary port of the
functionality: `simActA` at the start, and the stored output on the answer. -/
noncomputable def simProtA :
    MultiHybrid (TSimSt S W Tr VK SK Sig Sec) (TEv W Tr Sig Sec) (TOut W VK SK Sig Sec)
      (AEv (TKey Sec)) AOut where
  init := (tlsSimProt A).init
  fuel := 0
  start s a := SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simReset r.1) r.2, r.2)) (simActA A s a)
  resume s _ := SPComp.pure (simReset s, .inr (advOut s.2.2))
  finish s _ := SPComp.pure (simReset s, advOut s.2.2)
  start_noFail _ _ := (PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩).2
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The update of the simulator's copy on the notice of a new session: `honUpd` at the event
of the notice. -/
noncomputable def noticeUpd (s : TSimSt S W Tr VK SK Sig Sec) (n : Notice) :
    SPComp (TSimSt S W Tr VK SK Sig Sec) :=
  honUpd s (.newSession n.sid n.pid n.peer n.role)

omit [Fintype S] [Nonempty S] [DecidableEq Sec] [Inhabited Sec] in
/-- The update on a notice neither touches the heap nor fails. -/
theorem noticeUpd_pureNF (s : TSimSt S W Tr VK SK Sig Sec) (n : Notice) :
    PureNF (noticeUpd s n) :=
  ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- **The TLS simulator on the adversary port** of the functionality with a notice log: it reads
the log, records each session it has not seen, and continues as `simProtA`. -/
noncomputable def tlsSimA :
    MultiHybrid (TSimSt S W Tr VK SK Sig Sec × ℕ × Option (TEv W Tr Sig Sec))
      (TEv W Tr Sig Sec) (TOut W VK SK Sig Sec) (AEv (TKey Sec) ⊕ Unit) (AOut ⊕ List Notice) :=
  (simProtA A).defer noticeUpd (fun s n => (noticeUpd_pureNF s n).2) .ack

/-- The copy of the simulator and the state of the functionality have records for the same
sessions. -/
def SameSessions (s : TSimSt S W Tr VK SK Sig Sec) (t : St (TKey Sec)) : Prop :=
  ∀ x, (s.1.st.recs x).isSome = (t.recs x).isSome

/-- The start of `simProtA` neither touches the heap nor fails. -/
theorem simProtA_start_pureNF (s : TSimSt S W Tr VK SK Sig Sec) (a : TEv W Tr Sig Sec) :
    PureNF ((simProtA A).start s a) := by
  simp only [simProtA, simActA]
  exact PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩

omit [Fintype S] [Nonempty S] [DecidableEq Sec] [Inhabited Sec] in
/-- An outcome of the update on a new session has the session records of `addSession`. -/
theorem honUpd_newSession_st (s s' : TSimSt S W Tr VK SK Sig Sec) (sid : SessionId)
    (pid peer : PartyId) (role : Role)
    (hs' : IsOutcome (honUpd s (.newSession sid pid peer role)) s') :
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

/-- **The TLS simulator defers over the adversary port of `F_AKE` with any fresh-key kernel
`fresh`**: its adversary half is `simProtA`, the update on a notice is `noticeUpd`, and the
agreement is `SameSessions`. -/
theorem tlsSimProt_deferrable_at (fresh : TKey Sec → SPComp (TKey Sec)) :
    (tlsSimProt A).Deferrable honUpd simReset (simProtA A) honSys
      (advSysImp srvImp true fresh) noticeUpd St.notices SameSessions where
  relays := tlsSimProt_relaysHonest A
  adv_step s t a := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
      MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStart_inr]
    have hA : simActA A (simReset s) a = simActA A s a := rfl
    simp only [hA, simProtA, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨s', g | o⟩ := r
    · cases hp : s'.2.2 <;>
        simp [tlsSimProt, fwdOut, simReset, advOut, hp, SPComp.map, SPComp.bind_assoc,
          SPComp.pure_bind]
    · simp [simReset, SPComp.pure_bind]
  adv_inv s t a q hst hq := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl] at hq
    obtain ⟨r, hr, h2⟩ := isOutcome_bind hq
    simp only [simProtA, simActA] at hr h2
    obtain ⟨r₁, hr₁, rfl⟩ := isOutcome_map_iff.mp hr
    obtain ⟨⟨s₀, d⟩, hr₀, rfl⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp (mem_support_of_isOutcome_liftPMF' hr₁)
    have hrec := (simCore_inr_spec A s a _ hr₀).2.2
    rcases hd : advDec d with g | o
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
          simp [honUpd, realHonK, simReset, hc, MultiHybrid.catchUp, PMF.pure_map,
            ← liftPMF_pure, SPComp.map, SPComp.pure_bind]
        · intro s' hs'
          obtain rfl := isOutcome_pure hs'
          intro y; simp [addSession, hx, hs y]
      · refine ⟨addSession t (sid, pid) peer role, .ok, [⟨sid, pid, peer, role⟩], rfl,
          by simp [addSession, hx], fun s hs => ⟨?_, ?_⟩⟩
        · simp [honUpd, noticeUpd, simReset, MultiHybrid.catchUp, SPComp.map]
        · intro s' hs'
          simp only [MultiHybrid.catchUp, noticeUpd] at hs'
          obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
          obtain rfl := isOutcome_pure h₂
          have hst := honUpd_newSession_st s s₁ sid pid peer role h₁
          intro y
          rw [hst, addSession_recs_isSome, addSession_recs_isSome, hs y]
    | getKey sid pid =>
      refine ⟨t, .key (keyOf t (sid, pid)), [], rfl, by simp, fun s hs => ⟨?_, ?_⟩⟩
      · simp [honUpd, realHonK, simReset, MultiHybrid.catchUp, PMF.pure_map, ← liftPMF_pure,
          SPComp.map, SPComp.pure_bind]
      · intro s' hs'
        obtain rfl := isOutcome_pure hs'
        exact hs
  init_fwd := rfl
  init_log := rfl
  init_agree := fun _ => rfl

/-- **The TLS simulator defers**: `tlsSimProt_deferrable_at` with the kernel of uniform keys. -/
theorem tlsSimProt_deferrable :
    (tlsSimProt A).Deferrable honUpd simReset (simProtA A) honSys
      (advSysImp srvImp true fun _ => SPComp.sample (TKey Sec)) noticeUpd St.notices
      SameSessions :=
  tlsSimProt_deferrable_at A _

/-- **A realization behind the TLS simulator is a realization of the functionality with a
notice log behind the simulator on the adversary port** (composition lemma), with the same
bound. -/
theorem ucRealizes_of_realizesSim {υ : Type}
    {R : Sys υ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)}
    {b : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℝ≥0∞}
    (hR : RealizesSim R (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true) (tlsSim A) b) :
    UCRealizes keHonView R (F_AKENImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimA A) (tlsSimA A).opaque_eqView b :=
  (tlsSimProt_deferrable A).ucRealizes noticeUpd_pureNF (advSysImp_pureNF _ _)
    (simProtA_start_pureNF A) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _) (simWorld_pureNF A) .ack keHonView hR

end

/-! ## The statements under gap Diffie–Hellman -/

section

open CatCrypt.Crypto.AKE.TLSSquareGDH
open CatCrypt.Crypto.AKE.TLSSquareSigned (tlsSigBound)

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **The filtered TLS protocol realizes the unilateral key exchange with a notice log behind a
simulator on the adversary port, under gap Diffie–Hellman** (genuine UC), with the bound of
`tls_filt_realizesSim_gapDH`. -/
theorem tls_filt_ucRealizes_gapDH (hT : TrInj trs) :
    UCRealizes keHonView
      (tlsFiltOfK (lazyKDF (D := TInp Tr W) (K := Sec)) (tlsDHAlg G Sg trs))
      (F_AKENImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimA (tlsDHAlg G Sg trs)) (tlsSimA (tlsDHAlg G Sg trs)).opaque_eqView
      (fun _ Z => tlsGdhBound G Sg trs Z.input.rounds
          ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z) +
        tlsCollBound S Z.input.rounds) :=
  ucRealizes_of_realizesSim _ (tls_filt_realizesSim_gapDH G Sg trs hT)

/-- **TLS 1.3 realizes the unilaterally authenticated key exchange with a notice log behind a
simulator on the adversary port** (genuine UC), with the bound of `tls_realizesSim_gapDH`: the
EUF-CMA bound, the gap Diffie–Hellman bound and the collision bound. -/
theorem tls_ucRealizes_gapDH (hT : TrInj trs) (P : Finset PartyId) :
    UCRealizes keHonView (tlsRealOf (tlsDHAlg G Sg trs))
      (F_AKENImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimA (tlsDHAlg G Sg trs)) (tlsSimA (tlsDHAlg G Sg trs)).opaque_eqView
      (fun _ Z =>
        tlsSigBound (tlsDHAlg G Sg trs) P
          ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z) +
        tlsGdhBound G Sg trs Z.input.rounds
          ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z) +
        tlsCollBound S Z.input.rounds) :=
  ucRealizes_of_realizesSim _ (tls_realizesSim_gapDH G Sg trs hT P)

end

end CatCrypt.Crypto.AKE.TLSSquare
