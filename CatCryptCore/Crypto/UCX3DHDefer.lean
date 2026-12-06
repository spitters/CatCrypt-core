/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDefer
public import CatCryptCore.Crypto.UCFAKENotice
public import CatCryptCore.Crypto.AKE.X3DHSquareGDH

/-!
# X3DH realizes `F_AKEN` behind a simulator on the adversary port

The X3DH simulator `simProt G` relays the honest port and draws the ephemeral secret of a new
session at the honest event. Its deferred form `x3dhSimA G` on the adversary port of `F_AKEN`
reads the notice log and draws the secrets of the sessions it has not seen. The instance of
`MultiHybrid.Deferrable` gives the `UCRealizes` statement with the bound of
`x3dh_realizesSim_gapDH`.

## Main results

* `simProtA`, `noticeUpd`, `x3dhSimA`: the adversary half of the simulator, its update on a
  notice, and the simulator on the adversary port.
* `simProt_deferrable`: the X3DH simulator defers, with the agreement `SameSessions`.
* `simWorld_defer`: the simulator on both ports over `F_AKE` and the forwarded honest port
  beside `x3dhSimA` over `F_AKEN` are at distance `0`.
* `ucRealizes_of_realizesSim`: every realization behind `x3dhSim G` is a `UCRealizes`
  statement for `F_AKEN` behind `x3dhSimA G`, with the same bound.
* `x3dh_ucRealizes_gapDH`: X3DH realizes `F_AKEN` behind `x3dhSimA G` under the gap
  Diffie–Hellman assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.X3DHSquare

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquareGDH CatCrypt.Crypto.PAKE.CPaceSquare
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open scoped ENNReal

section

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The X3DH simulator on adversary events, as a hybrid on the adversary port of `F_AKE`:
`simActA` at the start, and the stored output on the answer. -/
noncomputable def simProtA : MultiHybrid (SimSt S W K) (RAEv W) (ROut S W K) (AEv K) AOut where
  init := (simProt (K := K) G).init
  fuel := 0
  start s a := SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simFwd r.1) r.2, r.2)) (simActA G s a)
  resume s _ := SPComp.pure (simFwd s, .inr (advOut s.2.2))
  finish s _ := SPComp.pure (simFwd s, advOut s.2.2)
  start_noFail s a := (((simStart_pureNF G s (.inr a)).map _).map _).2
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The update of the simulator's copy on the notice of a new session: `honUpd` at the event
of the notice. -/
noncomputable def noticeUpd (s : SimSt S W K) (n : Notice) : SPComp (SimSt S W K) :=
  honUpd s (.newSession n.sid n.pid n.peer n.role)

omit [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The update on a notice neither touches the heap nor fails. -/
theorem noticeUpd_pureNF (s : SimSt S W K) (n : Notice) : PureNF (noticeUpd s n) := by
  simp only [noticeUpd, honUpd]
  split
  · exact (pureNF_sample S).map _
  · exact pureNF_pure _

omit [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The update on a notice never fails. -/
theorem noticeUpd_noFail (s : SimSt S W K) (n : Notice) : SPComp.NoFail (noticeUpd s n) :=
  (noticeUpd_pureNF s n).2

/-- **The X3DH simulator on the adversary port** of `F_AKEN`: it reads the notice log, draws the
ephemeral secret of each session it has not seen, and continues as `simProtA`. -/
noncomputable def x3dhSimA :
    MultiHybrid (SimSt S W K × ℕ × Option (RAEv W)) (RAEv W) (ROut S W K) (AEv K ⊕ Unit)
      (AOut ⊕ List Notice) :=
  (simProtA (K := K) G).defer noticeUpd noticeUpd_noFail .ack

/-- The copy of the simulator and the state of the functionality have records for the same
sessions. -/
def SameSessions (s : SimSt S W K) (t : St K) : Prop :=
  ∀ x, (s.1.st.recs x).isSome = (t.recs x).isSome

/-- The start of `simProtA` neither touches the heap nor fails. -/
theorem simProtA_start_pureNF (s : SimSt S W K) (a : RAEv W) :
    PureNF ((simProtA (K := K) G).start s a) := by
  simp only [simProtA, simActA]
  exact ((simStart_pureNF G s (.inr a)).map _).map _

omit [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K] in
/-- `ltStep` keeps the session records. -/
theorem ltStep_st (s : RSt S W K) (pid : PartyId) (l : (S × S) × RSt S W K)
    (hl : IsOutcome (ltStep s pid) l) : l.2.st = s.st := by
  unfold ltStep at hl
  split at hl
  · obtain rfl := isOutcome_pure hl; rfl
  · obtain ⟨y, -, rfl⟩ := isOutcome_map_iff.mp hl; rfl

omit [Field S] [Fintype S] in
/-- `deliver` at a session with a record keeps the sessions that have a record. -/
theorem deliver_recs (rs : RSt S W K) (inp : Inst → Option (Inp W)) (x : Inst) (r : Rec K)
    (ip : Inp W) (hx : (rs.st.recs x).isSome) (q : SimSt S W K × Dec S W K)
    (hq : IsOutcome (deliver rs inp x r ip) q) (y : Inst) :
    (q.1.1.st.recs y).isSome = (rs.st.recs y).isSome := by
  have hk : ∀ (k : K) (ro : List (Inp W × K)),
      ((keyed rs x r k ro).st.recs y).isSome = (rs.st.recs y).isSome := by
    intro k ro
    by_cases hy : y = x
    · subst hy; simp [keyed, setRec, hx]
    · simp [keyed, setRec, Function.update_of_ne hy]
  unfold deliver at hq
  split at hq
  · obtain ⟨p, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact hk _ _
  · obtain rfl := isOutcome_pure hq
    exact hk _ _

/-- The start of the simulator on an adversary event keeps the sessions of its copy that have a
record. -/
theorem simStart_inr_recs (s : SimSt S W K) (a : RAEv W) (q : SimSt S W K × Dec S W K)
    (hq : IsOutcome (simStart G s (.inr a)) q) (y : Inst) :
    (q.1.1.st.recs y).isSome = (s.1.st.recs y).isSome := by
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e⟩ | x
  · obtain rfl := isOutcome_pure hq; rfl
  · obtain rfl := isOutcome_pure hq
    change (((pollStep s.1.st).1).recs y).isSome = _
    unfold pollStep; split <;> rfl
  · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
    change (l.2.st.recs y).isSome = _
    rw [ltStep_st _ _ _ hl]
  · obtain rfl := isOutcome_pure hq; rfl
  · simp only [simStart, simCorrupt] at hq
    split at hq
    · obtain rfl := isOutcome_pure hq; rfl
    · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
      change ((corruptStep l.2.st pid).recs y).isSome = _
      rw [corruptStep, ltStep_st _ _ _ hl]
  · simp only [simStart, simComplete] at hq
    repeat' split at hq
    all_goals first
      | (obtain rfl := isOutcome_pure hq; rfl)
      | (obtain ⟨la, hla, h2⟩ := isOutcome_bind hq
         obtain ⟨lb, hlb, h3⟩ := isOutcome_bind h2
         have hst : lb.2.st = s.1.st := (ltStep_st _ _ _ hlb).trans (ltStep_st _ _ _ hla)
         rw [deliver_recs _ _ _ _ _ (by rw [hst]; simp [*]) _ h3, hst])
  · simp only [simStart, simSend] at hq
    repeat' split at hq
    all_goals first
      | (obtain rfl := isOutcome_pure hq; rfl)
      | (obtain ⟨la, hla, h2⟩ := isOutcome_bind hq
         obtain ⟨lb, hlb, h3⟩ := isOutcome_bind h2
         have hst : lb.2.st = s.1.st := (ltStep_st _ _ _ hlb).trans (ltStep_st _ _ _ hla)
         rw [deliver_recs _ _ _ _ _ (by rw [hst]; simp [*]) _ h3, hst])
  · obtain ⟨p, -, rfl⟩ := isOutcome_map_iff.mp hq; rfl

/-- **The X3DH simulator defers over the adversary port of `F_AKE` with any fresh-key kernel
`fresh`**: its adversary half is `simProtA`, the update on a notice is `noticeUpd`, and the
agreement is `SameSessions`. -/
theorem simProt_deferrable_at (fresh : K → SPComp K) :
    (simProt (K := K) G).Deferrable honUpd simFwd (simProtA G) honSys
      (advSysImp (fun _ => false) true fresh) noticeUpd St.notices SameSessions where
  relays := simProt_relaysHonest G
  adv_step s t a := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
      MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStart_inr]
    have hA : simActA G (simFwd s) a = simActA G s a := rfl
    simp only [hA, simProtA, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨s', g | o⟩ := r
    · cases hp : s'.2.2 <;>
        simp [simProt, simOut, simFwd, advOut, hp, SPComp.map, SPComp.bind_assoc,
          SPComp.pure_bind]
    · simp [simFwd, SPComp.pure_bind]
  adv_inv s t a q hst hq := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl] at hq
    obtain ⟨r, hr, h2⟩ := isOutcome_bind hq
    simp only [simProtA, simActA] at hr h2
    obtain ⟨r₁, hr₁, rfl⟩ := isOutcome_map_iff.mp hr
    obtain ⟨⟨s₀, d⟩, hr₀, rfl⟩ := isOutcome_map_iff.mp hr₁
    have hrec := simStart_inr_recs G s a _ hr₀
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
          simp [honUpd, simFwd, hc, MultiHybrid.catchUp, SPComp.map, SPComp.pure_bind]
        · intro s' hs'
          obtain rfl := isOutcome_pure hs'
          intro y; simp [addSession, hx, hs y]
      · refine ⟨addSession t (sid, pid) peer role, .ok, [⟨sid, pid, peer, role⟩], rfl,
          by simp [addSession, hx], fun s hs => ⟨?_, ?_⟩⟩
        · have hc : (s.1.st.recs (sid, pid)).isNone = true := by
            have := hs (sid, pid); simp_all
          simp [honUpd, noticeUpd, simFwd, hc, MultiHybrid.catchUp, SPComp.map,
            SPComp.bind_assoc, SPComp.pure_bind]
        · intro s' hs'
          have hc : (s.1.st.recs (sid, pid)).isNone = true := by
            have := hs (sid, pid); simp_all
          simp only [MultiHybrid.catchUp, noticeUpd, honUpd, hc, ite_true] at hs'
          obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
          obtain rfl := isOutcome_pure h₂
          obtain ⟨y₀, -, rfl⟩ := isOutcome_map_iff.mp h₁
          intro y
          change ((addSession s.1.st (sid, pid) peer role).recs y).isSome =
            ((addSession t (sid, pid) peer role).recs y).isSome
          rw [addSession_recs_isSome, addSession_recs_isSome, hs y]
    | getKey sid pid =>
      refine ⟨t, .key (keyOf t (sid, pid)), [], rfl, by simp, fun s hs => ⟨?_, ?_⟩⟩
      · simp [honUpd, simFwd, MultiHybrid.catchUp, SPComp.map, SPComp.pure_bind]
      · intro s' hs'
        obtain rfl := isOutcome_pure hs'
        exact hs
  init_fwd := rfl
  init_log := rfl
  init_agree := fun _ => rfl

/-- **The X3DH simulator defers**: `simProt_deferrable_at` with the kernel of uniform keys. -/
theorem simProt_deferrable :
    (simProt (K := K) G).Deferrable honUpd simFwd (simProtA G) honSys
      (advSysImp (fun _ => false) true fun _ => SPComp.sample K) noticeUpd St.notices
      SameSessions :=
  simProt_deferrable_at G _

/-- **The deferral for X3DH.** The simulator on both ports over `F_AKE` and the forwarded
honest port beside `x3dhSimA` over `F_AKEN` are at distance `0`: the draw of the ephemeral
secret of a session moves from the honest activation that starts it to the next adversary
activation. -/
theorem simWorld_defer :
    Realizes ((simProt (K := K) G).withSub (F_AKE (SPComp.sample K) true))
      (((MultiHybrid.idSim HEv (HOut K)).tensor (x3dhSimA G)).withSub
        (F_AKEN (SPComp.sample K) true)) (fun _ _ => 0) :=
  (simProt_deferrable G).realizes noticeUpd_pureNF (advSysImp_pureNF _ _)
    (simProtA_start_pureNF G) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _) (simWorld_pureNF G) .ack

/-- **A realization behind the X3DH simulator is a realization of `F_AKEN` behind the simulator
on the adversary port** (composition lemma), with the same bound. -/
theorem ucRealizes_of_realizesSim {υ : Type} {R : Sys υ (OEv W) (OOut S W K)}
    {b : (ζ : Type) → Env (Strat ζ (OEv W) (OOut S W K)) ζ → ℝ≥0∞}
    (hR : RealizesSim R (F_AKE (SPComp.sample K) true) (x3dhSim G) b) :
    UCRealizes keHonView R (F_AKEN (SPComp.sample K) true)
      (x3dhSimA G) (x3dhSimA (K := K) G).opaque_eqView b :=
  (simProt_deferrable G).ucRealizes noticeUpd_pureNF (advSysImp_pureNF _ _)
    (simProtA_start_pureNF G) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _) (simWorld_pureNF G) .ack keHonView hR

/-- **X3DH realizes `F_AKEN` behind a simulator on the adversary port, under the gap
Diffie–Hellman assumption** (genuine UC), with the bound of `x3dh_realizesSim_gapDH`. -/
theorem x3dh_ucRealizes_gapDH (P : Finset PartyId) :
    UCRealizes keHonView (x3dhRealOf (K := K) (x3dhAlg G)) (F_AKEN (SPComp.sample K) true)
      (x3dhSimA G) (x3dhSimA (K := K) G).opaque_eqView
      (fun _ Z => gdhBound G P ((OProt.oracle (Q := OEv W) (A := OOut S W K)).reduction Z)) :=
  ucRealizes_of_realizesSim G (x3dh_realizesSim_gapDH G P)

end

end CatCrypt.Crypto.AKE.X3DHSquare
