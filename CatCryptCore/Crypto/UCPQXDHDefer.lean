/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCX3DHDefer
public import CatCryptCore.Crypto.AKE.PQXDHSquareKEM

/-!
# PQXDH realizes `F_AKEN` behind a simulator on the adversary port

The PQXDH simulator `simProtK O G` relays the honest port and draws the Diffie–Hellman secret
of a new session, and the KEM key pair of a new responder session, at the honest event. Its
deferred form `pqxdhSimAK O G` on the adversary port of `F_AKEN` reads the notice log and
draws the secrets of the sessions it has not seen; a notice carries the role of its session. The
instance of `MultiHybrid.Deferrable` gives the `UCRealizes` statements with the bounds of
`pqxdh_realizesSim_gapDH` and `pqxdh_realizesSim_min`.

## Main results

* `simFwd`, `honUpd`, `advDec`, `simActA`, `advOut`: the forwarding state, the update on an
  honest event, and the decision and the output of the simulator on the adversary ports.
* `simProtK_relaysHonest`: the simulator relays the honest port with the update `honUpd`.
* `simProtA`, `noticeUpd`, `pqxdhSimAK`, `pqxdhSimA`: the adversary half of the simulator, its
  update on a notice, and the simulator on the adversary port.
* `simProtK_deferrable`: the PQXDH simulator defers, with the agreement `SameSessions`.
* `ucRealizes_of_realizesSim`: every realization behind `pqxdhSim P G` is a `UCRealizes`
  statement for `F_AKEN` behind `pqxdhSimA P G`, with the same bound.
* `pqxdh_ucRealizes_gapDH`: PQXDH realizes `F_AKEN` behind `pqxdhSimA P G` under the gap
  Diffie–Hellman assumption.
* `pqxdh_ucRealizes_min`: the same with the bound of gap Diffie–Hellman plus the minimum of
  gap Diffie–Hellman and the KEM route.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.PQXDHSquare

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure pureNF_sample PureNF.map PureNF.bind
  withSub_pureNF)
open CatCrypt.Crypto.AKE.X3DHSquare (RSt ltStep ltStep_st keyed F_AKE_pureNF)
open CatCrypt.Crypto.KEM.Games (Scheme)
open scoped ENNReal

section

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (O : KemOps PK SK SS C) (G : DHGroup S W)

/-! ## The simulator relays the honest port -/

/-- The state of the PQXDH simulator in the phase that forwards the answer on the honest
port. -/
def simFwd (s : SimSt S W K PK SK SS C) : SimSt S W K PK SK SS C := (s.1, s.2.1, .fwd)

/-- The update of the PQXDH simulator on an honest event: a new session is recorded in its copy
of the real state with a uniform Diffie–Hellman secret, and a new responder session with a KEM
key pair of `O.keygen`; every other event changes nothing. -/
noncomputable def honUpd (s : SimSt S W K PK SK SS C) : HEv → SPComp (SimSt S W K PK SK SS C)
  | .newSession sid pid peer role =>
    if (s.1.x.st.recs (sid, pid)).isNone then
      SPComp.bind (SPComp.sample S) fun y =>
        if role = .responder then
          SPComp.map (fun kp =>
            ({ s.1 with
                x := { s.1.x with st := addSession s.1.x.st (sid, pid) peer role,
                                  eph := Function.update s.1.x.eph (sid, pid) (some y) },
                kem := Function.update s.1.kem (sid, pid) (some kp) }, s.2.1, .fwd)) O.keygen
        else
          SPComp.pure
            ({ s.1 with
                x := { s.1.x with st := addSession s.1.x.st (sid, pid) peer role,
                                  eph := Function.update s.1.x.eph (sid, pid) (some y) } },
              s.2.1, .fwd)
    else SPComp.pure s
  | .getKey _ _ => SPComp.pure s

/-- The decision of the simulator on an adversary event: a call of the adversary port of
`F_AKE` or an output on the adversary port. -/
def advDec : Dec S W K PK C → AEv K ⊕ POut S W K PK C
  | .inl (.inr g) => .inl g
  | .inr (.inr o) => .inr o
  | _ => .inr (.inl .ack)

/-- The start of the simulator on an adversary event, with its decision on the adversary
ports. -/
noncomputable def simActA (s : SimSt S W K PK SK SS C) (a : PAEv W SS C) :
    SPComp (SimSt S W K PK SK SS C × (AEv K ⊕ POut S W K PK C)) :=
  SPComp.map (fun r => (r.1, advDec r.2)) (simStart O G s (.inr a))

/-- The output of the simulator on an answer of the adversary port of `F_AKE`. -/
def advOut : Phase S W K PK C → POut S W K PK C
  | .fwd => .inl .ack
  | .out r => r

/-- On an adversary event the simulator decides on the adversary ports, and a decision that is
an output leaves the simulator in the forwarding phase. -/
theorem simStart_inr (s : SimSt S W K PK SK SS C) (a : PAEv W SS C) :
    (simProtK (K := K) O G).start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => simFwd r.1) r.2, Sum.map Sum.inr Sum.inr r.2))
      (simActA O G s a) := by
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e, c⟩ | x
  all_goals simp only [simProtK, simActA, simStart, simCorrupt, simComplete, simSend, deliver]
  all_goals repeat' split
  all_goals try (simp [advDec, simFwd, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]; done)
  all_goals
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext la; congr 1; funext lb
    split <;> simp [advDec, simFwd, SPComp.bind_assoc, SPComp.pure_bind]

/-- **The PQXDH simulator relays the honest port**: an honest event goes to `F_AKE` unchanged,
the copy of the real state is updated by `honUpd`, and the answer of `F_AKE` on its honest
port is the honest output. -/
theorem simProtK_relaysHonest :
    (simProtK (K := K) O G).RelaysHonest id (honUpd O) simFwd where
  start_inl s e := by
    rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
    · simp only [simProtK, simStart, honUpd, id]
      split
      · simp only [SPComp.map, SPComp.bind_assoc]
        congr 1; funext y
        split <;> simp [simFwd, SPComp.bind_assoc, SPComp.pure_bind]
      · simp [simFwd, SPComp.map, SPComp.pure_bind]
    · simp [simProtK, simStart, honUpd, simFwd, SPComp.map, SPComp.pure_bind]
  resume_inl s o := by simp [simProtK, simFwd, simOut]
  finish_inl s o := by simp [simProtK, simFwd, simOut]
  start_inr s a := ⟨SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simFwd r.1) r.2, r.2)) (simActA O G s a), by
    rw [simStart_inr]; simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  resume_inr s o := ⟨SPComp.pure (simFwd s, .inr (advOut s.2.2)), by
    cases hp : s.2.2 <;> simp [simProtK, simOut, simFwd, advOut, hp, SPComp.map]⟩
  finish_inr s o := ⟨SPComp.pure (simFwd s, advOut s.2.2), by
    cases hp : s.2.2 <;> simp [simProtK, simOut, simFwd, advOut, hp, SPComp.map]⟩

/-! ## The deferral -/

/-- The PQXDH simulator on adversary events, as a hybrid on the adversary port of `F_AKE`:
`simActA` at the start, and the stored output on the answer. -/
noncomputable def simProtA :
    MultiHybrid (SimSt S W K PK SK SS C) (PAEv W SS C) (POut S W K PK C) (AEv K) AOut where
  init := (simProtK (K := K) O G).init
  fuel := 0
  start s a := SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simFwd r.1) r.2, r.2)) (simActA O G s a)
  resume s _ := SPComp.pure (simFwd s, .inr (advOut s.2.2))
  finish s _ := SPComp.pure (simFwd s, advOut s.2.2)
  start_noFail s a := (((simStart_pureNF O G s (.inr a)).map _).map _).2
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The update of the simulator's copy on the notice of a new session: `honUpd` at the event
of the notice. -/
noncomputable def noticeUpd (s : SimSt S W K PK SK SS C) (n : Notice) :
    SPComp (SimSt S W K PK SK SS C) :=
  honUpd O s (.newSession n.sid n.pid n.peer n.role)

omit [DecidableEq W] [Fintype K] [Nonempty K] [Inhabited K] [DecidableEq SS] in
/-- The update on a notice neither touches the heap nor fails. -/
theorem noticeUpd_pureNF (s : SimSt S W K PK SK SS C) (n : Notice) :
    PureNF (noticeUpd O s n) := by
  simp only [noticeUpd, honUpd]
  split
  · refine (pureNF_sample S).bind fun y => ?_
    split
    · exact O.keygen_pureNF.map _
    · exact pureNF_pure _
  · exact pureNF_pure _

/-- **The PQXDH simulator on the adversary port** of `F_AKEN`, over the KEM operations `O`: it
reads the notice log, draws the secrets of each session it has not seen, and continues as
`simProtA`. -/
noncomputable def pqxdhSimAK :
    MultiHybrid (SimSt S W K PK SK SS C × ℕ × Option (PAEv W SS C)) (PAEv W SS C)
      (POut S W K PK C) (AEv K ⊕ Unit) (AOut ⊕ List Notice) :=
  (simProtA (K := K) O G).defer (noticeUpd O) (fun s n => (noticeUpd_pureNF O s n).2)
    (.inl .ack)

/-- The copy of the simulator and the state of the functionality have records for the same
sessions. -/
def SameSessions (s : SimSt S W K PK SK SS C) (t : St K) : Prop :=
  ∀ x, (s.1.x.st.recs x).isSome = (t.recs x).isSome

/-- The start of `simProtA` neither touches the heap nor fails. -/
theorem simProtA_start_pureNF (s : SimSt S W K PK SK SS C) (a : PAEv W SS C) :
    PureNF ((simProtA (K := K) O G).start s a) := by
  simp only [simProtA, simActA]
  exact ((simStart_pureNF O G s (.inr a)).map _).map _

omit [DecidableEq W] [Fintype K] [Nonempty K] [Inhabited K] [DecidableEq SS] in
/-- An outcome of the update on a new session has the session records of `addSession`. -/
theorem honUpd_newSession_st (s s' : SimSt S W K PK SK SS C) (sid : SessionId)
    (pid peer : PartyId) (role : Role)
    (hs' : IsOutcome (honUpd O s (.newSession sid pid peer role)) s') :
    s'.1.x.st = addSession s.1.x.st (sid, pid) peer role := by
  simp only [honUpd] at hs'
  split at hs'
  · obtain ⟨y, -, h2⟩ := isOutcome_bind hs'
    split at h2
    · obtain ⟨kp, -, rfl⟩ := isOutcome_map_iff.mp h2; rfl
    · obtain rfl := isOutcome_pure h2; rfl
  · obtain rfl := isOutcome_pure hs'
    have hc : (s.1.x.st.recs (sid, pid)).isSome = true := by
      grind [Option.isSome_iff_ne_none]
    simp [addSession, hc]

omit [Field S] [Fintype S] in
/-- `deliver` at a session with a record keeps the sessions that have a record. -/
theorem deliver_recs (rs : PSt S W K PK SK SS C) (inp : Inst → Option (PInp W SS)) (x : Inst)
    (r : Rec K) (ip : PInp W SS) (hx : (rs.x.st.recs x).isSome)
    (q : SimSt S W K PK SK SS C × Dec S W K PK C)
    (hq : IsOutcome (deliver rs inp x r ip) q) (y : Inst) :
    (q.1.1.x.st.recs y).isSome = (rs.x.st.recs y).isSome := by
  have hk : ∀ (k : K) (ro : List (PInp W SS × K)),
      ((pKeyed rs x r k ro).x.st.recs y).isSome = (rs.x.st.recs y).isSome := by
    intro k ro
    by_cases hy : y = x
    · subst hy; simp [pKeyed, keyed, setRec, hx]
    · simp [pKeyed, keyed, setRec, Function.update_of_ne hy]
  unfold deliver at hq
  split at hq
  · obtain ⟨p, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact hk _ _
  · obtain rfl := isOutcome_pure hq
    exact hk _ _

/-- The start of the simulator on an adversary event keeps the sessions of its copy that have a
record. -/
theorem simStart_inr_recs (s : SimSt S W K PK SK SS C) (a : PAEv W SS C)
    (q : SimSt S W K PK SK SS C × Dec S W K PK C)
    (hq : IsOutcome (simStart O G s (.inr a)) q) (y : Inst) :
    (q.1.1.x.st.recs y).isSome = (s.1.x.st.recs y).isSome := by
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e, c⟩ | x
  · obtain rfl := isOutcome_pure hq; rfl
  · obtain rfl := isOutcome_pure hq
    change (((pollStep s.1.x.st).1).recs y).isSome = _
    unfold pollStep; split <;> rfl
  · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
    change (l.2.st.recs y).isSome = _
    rw [ltStep_st _ _ _ hl]
  · obtain rfl := isOutcome_pure hq; rfl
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
         obtain ⟨kc, -, h4⟩ := isOutcome_bind h3
         have hst : lb.2.st = s.1.x.st := (ltStep_st _ _ _ hlb).trans (ltStep_st _ _ _ hla)
         rw [deliver_recs _ _ _ _ _ (by rw [hst]; simp [*]) _ h4, hst])
  · simp only [simStart, simSend] at hq
    repeat' split at hq
    all_goals first
      | (obtain rfl := isOutcome_pure hq; rfl)
      | (obtain ⟨la, hla, h2⟩ := isOutcome_bind hq
         obtain ⟨lb, hlb, h3⟩ := isOutcome_bind h2
         have hst : lb.2.st = s.1.x.st := (ltStep_st _ _ _ hlb).trans (ltStep_st _ _ _ hla)
         rw [deliver_recs _ _ _ _ _ (by rw [hst]; simp [*]) _ h3, hst])
  · obtain ⟨p, -, rfl⟩ := isOutcome_map_iff.mp hq; rfl

/-- **The PQXDH simulator defers**: its adversary half is `simProtA`, the update on a notice
is `noticeUpd`, and the agreement is `SameSessions`. -/
theorem simProtK_deferrable :
    (simProtK (K := K) O G).Deferrable (honUpd O) simFwd (simProtA O G) honSys
      (advSysImp (fun _ => false) true fun _ => SPComp.sample K) (noticeUpd O) St.notices
      SameSessions where
  relays := simProtK_relaysHonest O G
  adv_step s t a := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl,
      MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl, simStart_inr]
    have hA : simActA O G (simFwd s) a = simActA O G s a := rfl
    simp only [hA, simProtA, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨s', g | o⟩ := r
    · cases hp : s'.2.2 <;>
        simp [simProtK, simOut, simFwd, advOut, hp, SPComp.map, SPComp.bind_assoc,
          SPComp.pure_bind]
    · simp [simFwd, SPComp.pure_bind]
  adv_inv s t a q hst hq := by
    rw [MultiHybrid.withSub_step_of_fuel_eq_zero _ _ rfl] at hq
    obtain ⟨r, hr, h2⟩ := isOutcome_bind hq
    simp only [simProtA, simActA] at hr h2
    obtain ⟨r₁, hr₁, rfl⟩ := isOutcome_map_iff.mp hr
    obtain ⟨⟨s₀, d⟩, hr₀, rfl⟩ := isOutcome_map_iff.mp hr₁
    have hrec := simStart_inr_recs O G s a _ hr₀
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
        · have hc : (s.1.x.st.recs (sid, pid)).isNone = false := by
            have := hs (sid, pid); simp_all
          simp [honUpd, simFwd, hc, MultiHybrid.catchUp, SPComp.map, SPComp.pure_bind]
        · intro s' hs'
          obtain rfl := isOutcome_pure hs'
          intro y; simp [addSession, hx, hs y]
      · refine ⟨addSession t (sid, pid) peer role, .ok, [⟨sid, pid, peer, role⟩], rfl,
          by simp [addSession, hx], fun s hs => ⟨?_, ?_⟩⟩
        · have hc : (s.1.x.st.recs (sid, pid)).isNone = true := by
            have := hs (sid, pid); simp_all
          simp only [honUpd, noticeUpd, simFwd, hc, MultiHybrid.catchUp, SPComp.map,
            SPComp.bind_assoc, SPComp.pure_bind, ite_true]
        · intro s' hs'
          simp only [MultiHybrid.catchUp, noticeUpd] at hs'
          obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
          obtain rfl := isOutcome_pure h₂
          have hst := honUpd_newSession_st O s s₁ sid pid peer role h₁
          intro y
          rw [hst, addSession_recs_isSome, addSession_recs_isSome, hs y]
    | getKey sid pid =>
      refine ⟨t, .key (keyOf t (sid, pid)), [], rfl, by simp, fun s hs => ⟨?_, ?_⟩⟩
      · simp [honUpd, simFwd, MultiHybrid.catchUp, SPComp.map, SPComp.pure_bind]
      · intro s' hs'
        obtain rfl := isOutcome_pure hs'
        exact hs
  init_fwd := rfl
  init_log := rfl
  init_agree := fun _ => rfl

end

section

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- **The PQXDH simulator on the adversary port** of `F_AKEN` for the KEM `P`: `pqxdhSimAK`
at the operations `kemOps P`. -/
noncomputable def pqxdhSimA :
    MultiHybrid (SimSt S W K PK SK SS C × ℕ × Option (PAEv W SS C)) (PAEv W SS C)
      (POut S W K PK C) (AEv K ⊕ Unit) (AOut ⊕ List Notice) :=
  pqxdhSimAK (kemOps P) G

/-- **A realization behind the PQXDH simulator is a realization of `F_AKEN` behind the
simulator on the adversary port** (composition lemma), with the same bound. -/
theorem ucRealizes_of_realizesSim {υ : Type} {R : Sys υ (OEv W SS C) (OOut S W K PK C)}
    {b : (ζ : Type) → Env (Strat ζ (OEv W SS C) (OOut S W K PK C)) ζ → ℝ≥0∞}
    (hR : RealizesSim R (F_AKE (SPComp.sample K) true) (pqxdhSim P G) b) :
    UCRealizes keHonView R (F_AKEN (SPComp.sample K) true)
      (pqxdhSimA P G) (pqxdhSimA (K := K) P G).opaque_eqView b :=
  (simProtK_deferrable (kemOps P) G).ucRealizes (noticeUpd_pureNF _) (advSysImp_pureNF _ _)
    (simProtA_start_pureNF _ G) (fun _ _ => pureNF_pure _)
    (fun _ _ => pureNF_pure _) (simWorld_pureNF P G) (.inl .ack) keHonView hR

end

section

open CatCrypt.Crypto.AKE.PQXDHSquareGDH CatCrypt.Crypto.AKE.PQXDHSquareKEM

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- **PQXDH realizes `F_AKEN` behind a simulator on the adversary port, under the gap
Diffie–Hellman assumption** (genuine UC), with the bound of `pqxdh_realizesSim_gapDH`. -/
theorem pqxdh_ucRealizes_gapDH (N : Finset PartyId) :
    UCRealizes keHonView (pqxdhReal (K := K) P G) (F_AKEN (SPComp.sample K) true)
      (pqxdhSimA P G) (pqxdhSimA (K := K) P G).opaque_eqView
      (fun _ Z => gdhBoundP P G N
        ((OProt.oracle (Q := OEv W SS C) (A := OOut S W K PK C)).reduction Z)) :=
  ucRealizes_of_realizesSim P G (pqxdh_realizesSim_gapDH P G N)

/-- **PQXDH realizes `F_AKEN` behind a simulator on the adversary port, with gap
Diffie–Hellman plus the minimum of gap Diffie–Hellman and the KEM route** (genuine UC), with
the bound of `pqxdh_realizesSim_min`. -/
theorem pqxdh_ucRealizes_min [Fintype SS] [Nonempty SS] [DecidableEq C] [DecidableEq PK]
    (I : Finset SessionId) (N : Finset PartyId) (q : ℕ) :
    UCRealizes keHonView (pqxdhReal (K := K) P G) (F_AKEN (SPComp.sample K) true)
      (pqxdhSimA P G) (pqxdhSimA (K := K) P G).opaque_eqView
      (fun _ Z => minBoundP P G I N q
        ((OProt.oracle (Q := OEv W SS C) (A := OOut S W K PK C)).reduction Z)) :=
  ucRealizes_of_realizesSim P G (pqxdh_realizesSim_min P G I N q)

end

end CatCrypt.Crypto.AKE.PQXDHSquare
