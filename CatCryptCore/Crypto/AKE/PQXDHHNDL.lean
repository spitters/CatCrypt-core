/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.PQXDHSquareKEM
public import CatCryptCore.GameLang.Link

/-!
# PQXDH against harvest-now-decrypt-later adversaries

The PQXDH specification (Kret and Schmidt, §4.7 "Passive quantum adversaries") requires that an
adversary that records the public messages of a session and later computes discrete logarithms
does not learn its key; Bhargavan, Jacomme, Kiefer and Schmidt (USENIX Security 2024, design goal
1) state it as security against passive attackers that compute discrete logarithms. This module
proves that form of PQXDH with a bound by the IND-CCA security of the KEM and statistical terms,
with no Diffie–Hellman assumption.

**The adversary class.** A two-phase adversary `A` with queries `HEvQ` against the interface
`hndlProt L`. It sends every event of the PQXDH square (new sessions, key requests, corruption,
completion, delivery, queries of the key derivation); it starts the second phase with `quantum`,
after which `dlog Y` is answered with `L Y` (with `L = G.dlog`, the discrete logarithm). The
interface makes `A` passive on the encapsulations delivered to responder sessions between
uncorrupt parties: `send sid b e c` to a responder `(sid, b)` with peer `a`, neither `a` nor `b`
corrupt, is delivered only when `(sid, a)` is an initiator with peer `b` whose encapsulation is
`c`, and is otherwise answered with an acknowledgement. The ephemeral key `e` is not checked, and
every other event is delivered as sent: `A` is active on the Diffie–Hellman part of every session
and on every session with a corrupt party.

**Real world and ideal functionality.** The real world `hndlReal` is the real PQXDH game
`realGame` seen through the interface; the ideal world `hndlIdeal` is the simulated game
`simGame`, the simulator `pqxdhSim` running with the functionality `F_AKE` (uniform keys at the
sessions between uncorrupt parties), seen through the same interface (`KeyedGame.over`).

**The bound.** `pqxdh_hndl_le`: for an adversary that starts sessions only with identifiers of
`I` between parties of `N` and asks at most `q` queries, the advantage between the two worlds is
at most the sum over the guesses `g ∈ I × N × N` of the IND-CCA advantage of the reduction
`hndlKemRed`, the correctness error of the KEM and `2q / |SS|`. The adversary of the square is
`hndlRed L A`, the run of `A` through the interface (`OProt.simRed`), with at most two queries per
query of `A`. The proof is the chain of the square (`pqxdh_advantage_le_badGame`,
`badGame_le_splitM`, `partBad_kem_le`) with the Diffie–Hellman part of the bad event at zero for
`hndlRed L A` (`partBad_dhM_hndl`): along every run through the interface, every responder
between uncorrupt parties that received an encapsulation received the encapsulation of its
partner initiator (`HInv`).

**UC form.** `pqxdh_hndl_realizes`: the square seen through the interface, as the protocol
`OProt.oracle.link (hndlProt L)` over `realGame`, realizes it over `simGame` with the bound at the
oracle reduction of the environment (`OProt.realizes_link`).

The adversary is a classical oracle adversary, unbounded, and the key derivation a classically
queried random oracle; quantum queries are not modelled.

## Main definitions

* `HEvQ`, `HOutQ`, `HSt`, `hndlProt`: the events and outputs of the two-phase adversary and the
  interface.
* `hndlReal`, `hndlIdeal`, `hndlRed`, `hndlKemRed`, `HSessIn`: the two games, the adversary of
  the square, the IND-CCA reduction at a guess, and the finite-session predicate.
* `HInv`: the invariant of the interface and the simulated world.

## Main results

* `partBad_dhM_hndl`: the Diffie–Hellman part of the bad event is `0` for `hndlRed L A`.
* `pqxdh_hndl_le`: the bound of PQXDH against harvest-now-decrypt-later adversaries.
* `pqxdh_hndl_realizes`: its UC form.

## References

* E. Kret, R. Schmidt, *The PQXDH Key Agreement Protocol*, Signal specification, revision 3.
* K. Bhargavan, C. Jacomme, F. Kiefer, R. Schmidt, *Formal verification of the PQXDH
  post-quantum key agreement protocol for end-to-end secure messaging*, USENIX Security 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.PQXDHHNDL

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquare (Named keyed)
open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto.AKE.PQXDHSquare
open CatCrypt.Crypto.AKE.PQXDHSquareHops
open CatCrypt.Crypto.AKE.PQXDHSquareGDH
open CatCrypt.Crypto.AKE.PQXDHSquareKEM
open CatCrypt.Crypto.KEM.Games (Scheme)
open scoped ENNReal

/-! ## The interface -/

section Interface

variable {S W K PK SS C : Type}

/-- Events of the two-phase adversary: an event of the square, the start of the second phase,
and a discrete-logarithm query. -/
inductive HEvQ (W SS C : Type) where
  /-- An event of the PQXDH square. -/
  | sq (e : OEv W SS C)
  /-- The start of the second phase. -/
  | quantum
  /-- A discrete-logarithm query. -/
  | dlog (Y : W)

/-- Outputs of the interface: an output of the square, the answer to a discrete-logarithm query
(`none` in the first phase), an acknowledgement. -/
inductive HOutQ (S W K PK C : Type) where
  /-- An output of the PQXDH square. -/
  | sq (o : OOut S W K PK C)
  /-- The answer to a discrete-logarithm query. -/
  | dlog (x : Option S)
  /-- Acknowledgement. -/
  | ack

/-- The state of the interface: the phase, a mirror of the peer and role of the session records,
the parties named by a session, and the parties whose corruption the world carried out. -/
structure HSt where
  /-- Whether the second phase started. -/
  phase2 : Bool
  /-- The peer and role of each session. -/
  sess : Inst → Option (PartyId × Role)
  /-- The parties named by a started session. -/
  named : PartyId → Bool
  /-- The corrupt parties. -/
  corr : PartyId → Bool

/-- The initial state of the interface. -/
def hInit : HSt := ⟨false, fun _ => none, fun _ => false, fun _ => false⟩

/-- The update of the interface state after an event of the square: a new session is mirrored
when the session has no record, and its parties are named; a corruption of a party that no
session names is recorded. -/
def hUpd (u : HSt) : OEv W SS C → HSt
  | .inl (.newSession sid pid peer role) =>
    { u with
      sess := if (u.sess (sid, pid)).isNone then
          Function.update u.sess (sid, pid) (some (peer, role)) else u.sess
      named := fun p => u.named p || p == pid || p == peer }
  | .inr (.corrupt pid) =>
    if u.named pid then u else { u with corr := Function.update u.corr pid true }
  | _ => u

/-- The encapsulation in an output of `pqPub`. -/
def ctOut : OOut S W K PK C → Option C
  | .inr (.inr (_, c)) => c
  | _ => none

/-- Forward the event `e` to the square and update the interface state. -/
def fwd (u : HSt) (e : OEv W SS C) :
    OracleAdv (OEv W SS C) (OOut S W K PK C) (HSt × HOutQ S W K PK C) :=
  .query e fun o => .ret (hUpd u e, .sq o)

/-- Answer with an acknowledgement, without a query. -/
def drop (u : HSt) : OracleAdv (OEv W SS C) (OOut S W K PK C) (HSt × HOutQ S W K PK C) :=
  .ret (u, .sq (.inr (.inl .ack)))

variable [DecidableEq C]

/-- The delivery `send sid b e c`: forwarded to a session that is an initiator, or has a corrupt
party; to a responder between uncorrupt parties, forwarded only when its partner `(sid, a)` is an
initiator with peer `b` whose encapsulation, read with `pqPub sid a`, is `c`; dropped otherwise
and at a session without a record. -/
def sendStep (u : HSt) (sid : SessionId) (b : PartyId) (e : W) (c : C) :
    OracleAdv (OEv W SS C) (OOut S W K PK C) (HSt × HOutQ S W K PK C) :=
  match u.sess (sid, b) with
  | none => drop u
  | some (a, ρ) =>
    if ρ = .initiator ∨ u.corr a = true ∨ u.corr b = true then fwd u (.inr (.send sid b e c))
    else if u.sess (sid, a) = some (b, .initiator) then
      .query (.inr (.pqPub sid a)) fun o =>
        if ctOut o = some c then fwd u (.inr (.send sid b e c)) else drop u
    else drop u

/-- **The HNDL interface.** Every event of the square is forwarded, except a delivery to a
responder between uncorrupt parties, forwarded only with the encapsulation of its partner
(`sendStep`). `quantum` starts the second phase; `dlog Y` is answered with `L Y` in the second
phase, without a query. -/
def hndlProt (L : W → S) :
    OProt HSt (HEvQ W SS C) (HOutQ S W K PK C) (OEv W SS C) (OOut S W K PK C) where
  init := hInit
  step u
    | .quantum => .ret ({ u with phase2 := true }, .ack)
    | .dlog Y => .ret (u, .dlog (if u.phase2 then some (L Y) else none))
    | .sq (.inr (.send sid b e c)) => sendStep u sid b e c
    | .sq e => fwd u e

/-- The adversary of the square built from `A`: `A` run through the interface. -/
def hndlRed (L : W → S) (A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool) :
    OracleAdv (OEv W SS C) (OOut S W K PK C) Bool :=
  (hndlProt L).simRed A

/-- `A` starts sessions only with identifiers of `I` between parties of `N`. -/
def HSessIn (I : Finset SessionId) (N : Finset PartyId)
    (A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool) : Prop :=
  AllQ (fun | .sq e => EvInK I N e | _ => True) A

end Interface

/-! ## Queries of the adversary of the square -/

section Queries

variable {S W K PK SS C : Type} [DecidableEq C]

/-- An activation of the interface asks at most two queries. -/
theorem hndlProt_step_isQueryBound (L : W → S) (u : HSt) (d : HEvQ W SS C) :
    ((hndlProt (K := K) (PK := PK) L).step u d).IsQueryBound 2 := by
  have hf : ∀ (u : HSt) (e : OEv W SS C), (fwd (S := S) (K := K) (PK := PK) u e).IsQueryBound 2 :=
    fun _ _ _ => trivial
  cases d with
  | quantum => trivial
  | dlog Y => trivial
  | sq e =>
    rcases e with (h | a)
    · cases h <;> exact hf _ _
    · cases a with
      | send sid b e c =>
        simp only [hndlProt, sendStep]
        split
        · trivial
        · split
          · exact hf _ _
          · split
            · intro o
              beta_reduce
              split
              · exact fun _ => trivial
              · trivial
            · trivial
      | _ => exact hf _ _

/-- At most two queries of the square per query of `A`. -/
theorem hndlRed_isQueryBound (L : W → S) {A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool}
    {q : ℕ} (hA : A.IsQueryBound q) : (hndlRed L A).IsQueryBound (2 * q) := by
  have himpl : ∀ u d, ((hndlProt (K := K) (PK := PK) L).impl u d).IsQueryBound 2 := fun u d =>
    OracleAdv.isQueryBound_bind (n := 0)
      (f := fun p : HSt × HOutQ S W K PK C =>
        (OracleAdv.ret (p.2, p.1) : OracleAdv (OEv W SS C) (OOut S W K PK C) _))
      (hndlProt_step_isQueryBound L u d) (fun _ => trivial)
  have h := OracleAdv.isQueryBound_bind (n := 0)
    (f := fun x : Bool × HSt => (OracleAdv.ret x.1 : OracleAdv (OEv W SS C) (OOut S W K PK C) Bool))
    (OracleAdv.isQueryBound_simulate_mul himpl hA
      (hndlProt (K := K) (PK := PK) (SS := SS) (C := C) L).init)
    (fun _ => trivial)
  rw [Nat.add_zero, Nat.mul_comm] at h
  exact h

/-- The adversary of the square starts sessions only where `A` does. -/
theorem sessInK_hndlRed (I : Finset SessionId) (N : Finset PartyId) (L : W → S)
    {A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool} (hS : HSessIn I N A) :
    SessInK I N (hndlRed L A) := by
  have hf : ∀ (u : HSt) (e : OEv W SS C), EvInK I N e →
      AllQ (EvInK I N) (fwd (S := S) (K := K) (PK := PK) u e) :=
    fun _ _ he => ⟨he, fun _ => trivial⟩
  have hstep : ∀ (u : HSt) (d : HEvQ W SS C), (match d with | .sq e => EvInK I N e | _ => True) →
      AllQ (EvInK I N) ((hndlProt (K := K) (PK := PK) L).step u d) := by
    intro u d hd
    cases d with
    | quantum => trivial
    | dlog Y => trivial
    | sq e =>
      rcases e with (h | a)
      · cases h <;> exact hf _ _ hd
      · cases a with
        | send sid b e c =>
          simp only [hndlProt, sendStep]
          split
          · trivial
          · split
            · exact hf _ _ trivial
            · split
              · refine ⟨trivial, fun o => ?_⟩
                beta_reduce
                split
                · exact hf _ _ trivial
                · trivial
              · trivial
        | _ => exact hf _ _ trivial
  refine AllQ.bind (AllQ.simulate (fun u d hd => ?_) hS _) fun _ => trivial
  unfold OProt.impl
  exact AllQ.bind (hstep u d hd) fun _ => trivial

end Queries

/-! ## The invariant of the interface and the simulated world -/

section Inv

variable {S W K PK SK SS C : Type}

/-- **The invariant of the interface** at the state `u`, the simulator's copy `s` of the real
state and the record `dlv` of delivered encapsulations: the interface mirrors the peer and role
of every session, names every party named by a session, and records only carried-out
corruptions; a session without a record received no encapsulation; a completed encapsulation
belongs to a session with a key; and every responder between uncorrupt parties that received an
encapsulation received that of its partner, an initiator with the responder's party as peer. -/
structure HInv (u : HSt) (s : PSt S W K PK SK SS C) (dlv : Inst → Option C) : Prop where
  sess : ∀ x, u.sess x = (s.x.st.recs x).map fun r => (r.peer, r.role)
  named : ∀ p, Named s.x.st p = true → u.named p = true
  corr : ∀ p, u.corr p = true → s.x.st.corrupt p = true
  dlvNone : ∀ y, s.x.st.recs y = none → dlv y = none
  ctKey : ∀ z c, s.ct z = some c → ∃ r, s.x.st.recs z = some r ∧ r.key.isSome = true
  pass : ∀ y r c, s.x.st.recs y = some r → r.role = .responder → s.x.st.corrupt y.2 = false →
    s.x.st.corrupt r.peer = false → dlv y = some c →
    ∃ ri, s.x.st.recs (y.1, r.peer) = some ri ∧ ri.role = .initiator ∧ ri.peer = y.2 ∧
      s.ct (y.1, r.peer) = some c

/-- The condition under which the interface forwards an event: a delivery goes to a session
with a record that is an initiator, has a corrupt party, or whose partner is an initiator with
the session's party as peer and the delivered encapsulation. -/
def SendOK (s : PSt S W K PK SK SS C) : OEv W SS C → Prop
  | .inr (.send sid b _ c) => ∃ r, s.x.st.recs (sid, b) = some r ∧
      (r.role = .initiator ∨ s.x.st.corrupt b = true ∨ s.x.st.corrupt r.peer = true ∨
        ((∃ ri, s.x.st.recs (sid, r.peer) = some ri ∧ ri.role = .initiator ∧ ri.peer = b) ∧
          s.ct (sid, r.peer) = some c))
  | _ => True

theorem hInv_init : HInv (S := S) (W := W) (K := K) (PK := PK) (SK := SK) (SS := SS) (C := C)
    hInit pInit (fun _ => none) :=
  ⟨fun _ => rfl, fun _ h => by simp [Named, pInit, X3DHSquare.rInit, initSt] at h,
    fun _ h => by simp [hInit] at h, fun _ _ => rfl, fun _ _ h => by simp [pInit] at h,
    fun _ _ _ _ _ _ _ h => nomatch h⟩

variable [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K]
  [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

omit [Fintype S] [Fintype K] [Nonempty K] [Inhabited K] in
/-- On the invariant, the Diffie–Hellman part of the bad event at unmatched sessions does not
hold. -/
theorem not_pqHitDhM {u : HSt} {t : SimSt S W K PK SK SS C} {dlv : Inst → Option C}
    (h : HInv u t.1 dlv) : ¬ PQHitDhM P G t dlv := by
  rintro ⟨y, r, ip, v, h₁, -, -, h₄, h₅, -, -, h₈, h₉⟩
  apply h₉
  rcases h₈ with ⟨hi, -⟩ | ⟨hr, c, pk, sk, hd, -⟩
  · exact ⟨Or.inl hi, Or.inl hi⟩
  · obtain ⟨ri, hri, hro, hrp, hct⟩ := h.pass y r c h₁ hr h₄ h₅ hd
    exact ⟨Or.inr ⟨hr, hd.trans hct.symm⟩, Or.inr ⟨ri, hri, hro, hrp⟩⟩

omit [Field S] [Fintype S] [Fintype K] [Nonempty K] in
/-- The delivery of a key keeps the notices and the encapsulations, and gives the session a key. -/
theorem deliverD_facts (s : PSt S W K PK SK SS C) (inp : Inst → Option (PInp W SS)) (x : Inst)
    (r : Rec K) (ip : PInp W SS) (k : K) :
    (deliverD s inp x r ip k).1.1.x.st.notices = s.x.st.notices ∧
      (deliverD s inp x r ip k).1.1.ct = s.ct ∧
      ∃ r', (deliverD s inp x r ip k).1.1.x.st.recs x = some r' ∧ r'.key.isSome = true := by
  unfold deliverD
  split <;> simp [pKeyed, keyed, setRec]

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- A step of the simulator appends a notice only at a new session. -/
theorem simStartD_notices (t : SimSt S W K PK SK SS C) (e : OEv W SS C)
    (d : PDraw S K PK SK SS C) :
    (simStartD P G t e d).1.1.x.st.notices = t.1.x.st.notices ∨
      ∃ sid pid peer role, e = .inl (.newSession sid pid peer role) ∧
        (simStartD P G t e d).1.1.x.st.notices = t.1.x.st.notices ++ [⟨sid, pid, peer, role⟩] := by
  have hp : (pollStep t.1.x.st).1.notices = t.1.x.st.notices := by
    unfold pollStep
    split <;> rfl
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) | (_ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid⟩ |
    pid | ⟨sid, pid⟩ | ⟨sid, pid, e, c⟩ | q) <;>
    simp only [simStartD, simCompleteD, simSendD] <;> (repeat' split) <;>
    simp_all [deliverD_facts, addSession, corruptStep]

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- A step of the simulator changes the encapsulation of a session only when it gives a key to
a session without one. -/
theorem simStartD_ct (t : SimSt S W K PK SK SS C) (e : OEv W SS C) (d : PDraw S K PK SK SS C)
    (z : Inst) :
    (simStartD P G t e d).1.1.ct z = t.1.ct z ∨
      ((∃ r, t.1.x.st.recs z = some r ∧ r.key = none) ∧
        ∃ r', (simStartD P G t e d).1.1.x.st.recs z = some r' ∧ r'.key.isSome = true) := by
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) | (_ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid⟩ |
    pid | ⟨sid, pid⟩ | ⟨sid, pid, e, c⟩ | q) <;>
    simp only [simStartD, simCompleteD, simSendD] <;> (repeat' split)
  all_goals try (simp_all [deliverD_facts]; done)
  rw [(deliverD_facts _ _ _ _ _ _).2.1]
  by_cases hz : z = (sid, pid)
  · subst hz
    exact Or.inr ⟨⟨_, by assumption, Option.isNone_iff_eq_none.mp (‹_ ∧ _›).2⟩,
      (deliverD_facts _ _ _ _ _ _).2.2⟩
  · exact Or.inl (Function.update_of_ne hz _ _)

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- A new session at a session without a record adds its record. -/
theorem simStartD_newSession (t : SimSt S W K PK SK SS C) (sid : SessionId)
    (pid peer : PartyId) (role : Role) (d : PDraw S K PK SK SS C)
    (h : t.1.x.st.recs (sid, pid) = none) :
    (simStartD P G t (.inl (.newSession sid pid peer role)) d).1.1.x.st.recs (sid, pid) =
      some ⟨peer, role, .fresh, none⟩ := by
  simp only [simStartD, h, Option.isNone_none, ↓reduceIte]
  split <;> simp [addSession, h]

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- A corruption of a party that no session names corrupts it. -/
theorem simStartD_corrupt (t : SimSt S W K PK SK SS C) (pid : PartyId)
    (d : PDraw S K PK SK SS C) (h : Named t.1.x.st pid = false) :
    (simStartD P G t (.inr (.corrupt pid)) d).1.1.x.st.corrupt pid = true := by
  simp [simStartD, h, corruptStep]

omit [Fintype S] [Fintype K] [Nonempty K] in
/-- **A step of the simulator preserves the invariant** for a forwarded event, with the
interface state updated by the event. -/
theorem hInv_simStartD {u : HSt} {t : SimSt S W K PK SK SS C} {dlv : Inst → Option C}
    (h : HInv u t.1 dlv) (e : OEv W SS C) (he : SendOK t.1 e) (d : PDraw S K PK SK SS C) :
    HInv (hUpd u e) (simStartD P G t e d).1.1 (dlvStep t e dlv) := by
  obtain ⟨hF1, hF2, hF3⟩ := simStartD_frame P G t e d
  -- records of the step
  have hrec : ∀ z r, t.1.x.st.recs z = some r → ∃ r',
      (simStartD P G t e d).1.1.x.st.recs z = some r' ∧ r'.peer = r.peer ∧ r'.role = r.role :=
    fun z r hz => by
      obtain ⟨r', h1, h2, h3, -⟩ := hF1 z r hz
      exact ⟨r', h1, h2, h3⟩
  -- corruption is never cleared
  have hcor : ∀ p, (simStartD P G t e d).1.1.x.st.corrupt p = false → t.1.x.st.corrupt p = false :=
    fun p hp => by
      cases hc : t.1.x.st.corrupt p
      · rfl
      · rw [hF3 p hc] at hp
        exact hp
  -- encapsulations of the sessions with a key are kept
  have hct : ∀ z c, t.1.ct z = some c → (simStartD P G t e d).1.1.ct z = some c := by
    intro z c hz
    rcases simStartD_ct P G t e d z with h1 | ⟨⟨r, hr, hk⟩, -⟩
    · rw [h1, hz]
    · obtain ⟨r₀, hr₀, hk₀⟩ := h.ctKey z c hz
      rw [hr] at hr₀
      cases hr₀
      simp [hk] at hk₀
  -- a delivery changes the record of its session only
  have hdlv : ∀ y, dlvStep t e dlv y = dlv y ∨
      ∃ e' c, e = .inr (.send y.1 y.2 e' c) ∧ dlvStep t e dlv y = some c := by
    intro y
    unfold dlvStep
    split
    · rename_i sid pid e' c
      split
      · by_cases hy : y = (sid, pid)
        · subst hy
          exact Or.inr ⟨e', c, rfl, by simp⟩
        · exact Or.inl (Function.update_of_ne hy _ _)
      · exact Or.inl rfl
    · exact Or.inl rfl
  -- a forwarded delivery goes to a session with a record
  have hsend : ∀ y e' c, e = .inr (.send y.1 y.2 e' c) → ∃ r, t.1.x.st.recs y = some r ∧
      (r.role = .initiator ∨ t.1.x.st.corrupt y.2 = true ∨ t.1.x.st.corrupt r.peer = true ∨
        ((∃ ri, t.1.x.st.recs (y.1, r.peer) = some ri ∧ ri.role = .initiator ∧ ri.peer = y.2) ∧
          t.1.ct (y.1, r.peer) = some c)) := by
    rintro y e' c rfl
    exact he
  -- a partner and its encapsulation are kept
  have hpart : ∀ (y : Inst) (r : PartyId) (c : C), (∃ ri, t.1.x.st.recs (y.1, r) = some ri ∧
      ri.role = .initiator ∧ ri.peer = y.2) → t.1.ct (y.1, r) = some c →
      ∃ ri, (simStartD P G t e d).1.1.x.st.recs (y.1, r) = some ri ∧ ri.role = .initiator ∧
        ri.peer = y.2 ∧ (simStartD P G t e d).1.1.ct (y.1, r) = some c := by
    rintro y r c ⟨ri, hri, hro, hrp⟩ hc
    obtain ⟨ri', h1, h2, h3⟩ := hrec _ ri hri
    exact ⟨ri', h1, h3.trans hro, h2.trans hrp, hct _ _ hc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the mirror of the records
    have hkeep : ∀ x, (∀ r', (simStartD P G t e d).1.1.x.st.recs x = some r' →
        t.1.x.st.recs x = none → False) →
        (t.1.x.st.recs x).map (fun r => (r.peer, r.role)) =
          ((simStartD P G t e d).1.1.x.st.recs x).map (fun r => (r.peer, r.role)) := by
      intro x hx
      cases hx0 : t.1.x.st.recs x with
      | none =>
        cases hx1 : (simStartD P G t e d).1.1.x.st.recs x with
        | none => rfl
        | some r' => exact (hx r' hx1 hx0).elim
      | some r =>
        obtain ⟨r', h1, h2, h3⟩ := hrec x r hx0
        rw [h1]
        simp [h2, h3]
    intro x
    by_cases hne : ∃ sid pid peer role, e = .inl (.newSession sid pid peer role)
    · obtain ⟨sid, pid, peer, role, rfl⟩ := hne
      have hnx : x ≠ (sid, pid) → ∀ r',
          (simStartD P G t (.inl (.newSession sid pid peer role)) d).1.1.x.st.recs x = some r' →
          t.1.x.st.recs x = none → False := by
        intro hx r' h1 h2
        obtain ⟨he', -⟩ := hF2 x r' h1 h2
        simp only [Sum.inl.injEq, HEv.newSession.injEq] at he'
        exact hx (Prod.ext he'.1.symm he'.2.1.symm)
      simp only [hUpd]
      cases h0 : t.1.x.st.recs (sid, pid) with
      | none =>
        have hs0 : (u.sess (sid, pid)).isNone = true := by rw [h.sess, h0]; rfl
        simp only [hs0, ↓reduceIte]
        by_cases hx : x = (sid, pid)
        · subst hx
          rw [Function.update_self, simStartD_newSession P G t _ _ _ _ d h0]
          rfl
        · rw [Function.update_of_ne hx, h.sess]
          exact hkeep x (hnx hx)
      | some r0 =>
        have hs0 : (u.sess (sid, pid)).isNone = false := by rw [h.sess, h0]; rfl
        simp only [hs0, Bool.false_eq_true, ↓reduceIte]
        rw [h.sess]
        refine hkeep x fun r' h1 h2 => ?_
        by_cases hx : x = (sid, pid)
        · rw [hx, h0] at h2
          cases h2
        · exact hnx hx r' h1 h2
    · have hs : (hUpd u e).sess = u.sess := by
        rcases e with ((⟨sid, pid, peer, role⟩ | _) | (_ | _ | _ | _ | _ | pid | _ | _ | _))
        · exact absurd ⟨sid, pid, peer, role, rfl⟩ hne
        all_goals ((simp only [hUpd]; try split) <;> rfl)
      rw [hs, h.sess]
      refine hkeep x fun r' h1 h2 => ?_
      exact hne ⟨_, _, _, _, (hF2 x r' h1 h2).1⟩
  · -- named parties
    intro p hp
    rcases simStartD_notices P G t e d with hn | ⟨sid, pid, peer, role, rfl, hn⟩
    · have hp' : Named t.1.x.st p = true := by
        simpa [Named, hn] using hp
      have := h.named p hp'
      unfold hUpd
      split <;> (try split) <;> simp_all
    · simp only [Named, hn, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq] at hp
      simp only [hUpd, Bool.or_eq_true, beq_iff_eq]
      rcases hp with hp | hp
      · exact Or.inl (Or.inl (h.named p (by simpa [Named] using hp)))
      · rcases hp with hp | hp
        · exact Or.inl (Or.inr hp.symm)
        · exact Or.inr hp.symm
  · -- corrupt parties
    intro p hp
    by_cases hu : u.corr p = true
    · exact hF3 p (h.corr p hu)
    · rcases e with ((_ | _) | (_ | _ | _ | _ | _ | pid | _ | _ | _)) <;>
        simp only [hUpd] at hp <;> try exact absurd hp hu
      split at hp
      · exact absurd hp hu
      · rename_i hn
        by_cases hpp : p = pid
        · subst hpp
          apply simStartD_corrupt
          cases hN : Named t.1.x.st p
          · rfl
          · exact absurd (h.named p hN) hn
        · change Function.update u.corr pid true p = true at hp
          rw [Function.update_of_ne hpp] at hp
          exact absurd hp hu
  · -- sessions without a record
    intro y hy
    cases hy₀ : t.1.x.st.recs y with
    | some r =>
      obtain ⟨r', h1, -⟩ := hrec y r hy₀
      rw [hy] at h1
      cases h1
    | none =>
      rcases hdlv y with h1 | ⟨e', c, he', -⟩
      · rw [h1]
        exact h.dlvNone y hy₀
      · obtain ⟨r, hr, -⟩ := hsend y e' c he'
        rw [hy₀] at hr
        cases hr
  · -- encapsulations belong to sessions with a key
    intro z c hz
    rcases simStartD_ct P G t e d z with h1 | ⟨-, h2⟩
    · rw [h1] at hz
      obtain ⟨r, hr, hk⟩ := h.ctKey z c hz
      obtain ⟨r', h1', -, -, -, h5⟩ := hF1 z r hr
      exact ⟨r', h1', by rw [h5 hk]; exact hk⟩
    · exact h2
  · -- passivity
    intro y r' c hy hr' hc₁ hc₂ hd
    cases hy₀ : t.1.x.st.recs y with
    | none =>
      rcases hdlv y with h1 | ⟨e', c', he', -⟩
      · rw [h1, h.dlvNone y hy₀] at hd
        cases hd
      · obtain ⟨r, hr, -⟩ := hsend y e' c' he'
        rw [hy₀] at hr
        cases hr
    | some r =>
      obtain ⟨r₁, h1, hp, hro⟩ := hrec y r hy₀
      rw [hy] at h1
      cases h1
      rw [hp] at hc₂ ⊢
      rcases hdlv y with h1 | ⟨e', c', he', hc'⟩
      · rw [h1] at hd
        obtain ⟨ri, hri, hro', hrp, hct'⟩ := h.pass y r c hy₀ (hro ▸ hr') (hcor _ hc₁)
          (hcor _ hc₂) hd
        exact hpart y r.peer c ⟨ri, hri, hro', hrp⟩ hct'
      · rw [hc'] at hd
        cases hd
        obtain ⟨r₂, hr₂, hor⟩ := hsend y e' c he'
        rw [hy₀] at hr₂
        cases hr₂
        rcases hor with hi | hb | ha | ⟨hpt, hct'⟩
        · rw [← hro, hr'] at hi
          cases hi
        · rw [hcor _ hc₁] at hb
          cases hb
        · rw [hcor _ hc₂] at ha
          cases ha
        · exact hpart y r.peer c hpt hct'

/-- A step of the world with the record of delivered encapsulations preserves the invariant. -/
theorem hInv_wO {u : HSt} {w : WSt S W K PK SK SS C} (h : HInv u w.1.1.1 w.2) (e : OEv W SS C)
    (he : SendOK w.1.1.1 e) : ∀ x ∈ (wO P G w e).support, HInv (hUpd u e) x.2.1.1.1 x.2.2 := by
  intro x hx
  simp only [wO, PMF.support_map, Set.mem_image] at hx
  obtain ⟨r, -, rfl⟩ := hx
  simp only [wStep]
  rw [simWorldD_fst]
  exact hInv_simStartD P G h e he r.1

/-- `pqPub` answers with the encapsulation of the session and keeps the simulator's copy. -/
theorem wO_pqPub (w : WSt S W K PK SK SS C) (sid : SessionId) (a : PartyId) :
    ∀ x ∈ (wO P G w (.inr (.pqPub sid a))).support,
      ctOut x.1 = w.1.1.1.ct (sid, a) ∧ x.2.1.1.1 = w.1.1.1 ∧ x.2.2 = w.2 := by
  intro x hx
  simp only [wO, PMF.support_map, Set.mem_image] at hx
  obtain ⟨r, -, rfl⟩ := hx
  simp [wStep, simWorldD, simStartD, X3DHSquareHops.drive0D, dlvStep, ctOut]

end Inv

/-! ## The Diffie–Hellman part of the bad event vanishes -/

section Zero

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] [DecidableEq C] (P : Scheme PK SK SS C)
  (G : DHGroup S W)

open Classical in
/-- The world with the record of delivered encapsulations, flagged by the Diffie–Hellman part of
the bad event. -/
noncomputable abbrev dhO : WSt S W K PK SK SS C × Bool → OEv W SS C →
    PMF (OOut S W K PK C × (WSt S W K PK SK SS C × Bool)) :=
  OracleAdv.flagWhen (fun _ _ x => PQHitDhM P G x.2.1.1 x.2.2) (wO P G)

omit [DecidableEq C] in
/-- A forwarded event from an unflagged state on the invariant keeps the flag down and the
invariant. -/
theorem dhO_fwd {u : HSt} {w : WSt S W K PK SK SS C} (h : HInv u w.1.1.1 w.2) (e : OEv W SS C)
    (he : SendOK w.1.1.1 e) :
    ∀ y ∈ (OracleAdv.run (dhO P G) (fwd (K := K) (PK := PK) u e) (w, false)).support,
      y.2.2 = false ∧ HInv y.1.1 y.2.1.1.1.1 y.2.1.2 := by
  intro y hy
  simp only [dhO, fwd, OracleAdv.run_query, OracleAdv.run_ret, OracleAdv.flagWhen, PMF.bind_map,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, Function.comp_apply] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hI := hInv_wO P G h e he x hx
  exact ⟨by simpa using not_pqHitDhM P G hI, hI⟩

/-- An activation of the interface from an unflagged state on the invariant keeps the flag down
and the invariant. -/
theorem dhO_step (L : W → S) {u : HSt} {w : WSt S W K PK SK SS C} (h : HInv u w.1.1.1 w.2)
    (d : HEvQ W SS C) :
    ∀ y ∈ (OracleAdv.run (dhO P G) ((hndlProt (K := K) (PK := PK) L).step u d)
      (w, false)).support, y.2.2 = false ∧ HInv y.1.1 y.2.1.1.1.1 y.2.1.2 := by
  have hdrop' : ∀ w' : WSt S W K PK SK SS C, HInv u w'.1.1.1 w'.2 →
      ∀ y ∈ (OracleAdv.run (dhO P G) (drop (S := S) (K := K) (PK := PK) (SS := SS) u)
      (w', false)).support, y.2.2 = false ∧ HInv y.1.1 y.2.1.1.1.1 y.2.1.2 := by
    intro w' h' y hy
    simp only [drop, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, h'⟩
  have hdrop := hdrop' w h
  cases d with
  | quantum =>
    intro y hy
    simp only [hndlProt, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, ⟨h.sess, h.named, h.corr, h.dlvNone, h.ctKey, h.pass⟩⟩
  | dlog Y =>
    intro y hy
    simp only [hndlProt, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, h⟩
  | sq e =>
    rcases e with (hv | a)
    · cases hv <;> exact dhO_fwd P G h _ trivial
    · cases a with
      | send sid b e c =>
        simp only [hndlProt, sendStep]
        split
        · exact hdrop
        · rename_i a ρ hs
          obtain ⟨r, hr, hra, hrr⟩ : ∃ r, w.1.1.1.x.st.recs (sid, b) = some r ∧ r.peer = a ∧
              r.role = ρ := by
            rw [h.sess] at hs
            cases hrec : w.1.1.1.x.st.recs (sid, b) with
            | none => simp [hrec] at hs
            | some r => simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                        exact ⟨r, rfl, hs.1, hs.2⟩
          split
          · rename_i hc
            refine dhO_fwd P G h _ ⟨r, hr, ?_⟩
            rcases hc with hc | hc | hc
            · exact Or.inl (hrr.trans hc)
            · exact Or.inr (Or.inr (Or.inl (hra ▸ h.corr _ hc)))
            · exact Or.inr (Or.inl (h.corr _ hc))
          · split
            · rename_i hi
              intro y hy
              simp only [OracleAdv.run_query, dhO, OracleAdv.flagWhen, PMF.bind_map,
                PMF.mem_support_bind_iff, Function.comp_apply] at hy
              obtain ⟨x, hx, hy⟩ := hy
              obtain ⟨hct, hw, hd⟩ := wO_pqPub P G w sid a x hx
              have hI : HInv u x.2.1.1.1 x.2.2 :=
                hInv_wO P G h (.inr (.pqPub sid a)) trivial x hx
              simp only [Bool.false_or,
                @decide_eq_false _ (Classical.propDecidable _) (not_pqHitDhM P G hI)] at hy
              revert hy
              split
              · rename_i hc
                refine dhO_fwd P G hI (.inr (.send sid b e c))
                  ⟨r, hw ▸ hr, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩ y
                · rw [h.sess] at hi
                  cases hrec : w.1.1.1.x.st.recs (sid, a) with
                  | none => simp [hrec] at hi
                  | some ri =>
                    simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
                    exact ⟨ri, hw ▸ hra ▸ hrec, hi.2, hi.1⟩
                · rw [hw, hra, ← hct, hc]
              · exact hdrop' x.2 hI y
            · exact hdrop
      | _ => exact dhO_fwd P G h _ trivial

/-- **The Diffie–Hellman part of the bad event is zero through the interface.** -/
theorem partBad_dhM_hndl (L : W → S) (A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool) :
    partBad P G (PQHitDhM P G) (hndlRed L A) = 0 := by
  have hO : ∀ (s : HSt × (WSt S W K PK SK SS C × Bool)) (d : HEvQ W SS C) x,
      (s.2.2 = false ∧ HInv s.1 s.2.1.1.1.1 s.2.1.2) →
      x ∈ (OracleAdv.simOracle (hndlProt (K := K) (PK := PK) L).impl (dhO P G) s d).support →
      x.2.2.2 = false ∧ HInv x.2.1 x.2.2.1.1.1.1 x.2.2.1.2 := by
    rintro ⟨u, w, f⟩ d x ⟨hf, hI⟩ hx
    simp only at hf
    subst hf
    simp only [OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind, OracleAdv.run_ret,
      PMF.support_map, Set.mem_image, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨z, ⟨p, hp, rfl⟩, rfl⟩ := hx
    exact dhO_step P G L hI d p hp
  rw [partBad_eq_w]
  change (OracleAdv.run (dhO P G) _ _).toOuterMeasure _ = 0
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro y hy hflag
  simp only [hndlRed, OProt.simRed, OracleAdv.run_bind, OracleAdv.run_simulate, OracleAdv.run_ret,
    PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image, PMF.support_pure,
    Set.mem_singleton_iff] at hy
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
  have h := OracleAdv.run_support_inv _ _ hO A _ ⟨rfl, hInv_init⟩ z hz
  simp only [Set.mem_ofPred_eq] at hflag
  rw [h.1] at hflag
  exact Bool.false_ne_true hflag

end Zero

/-! ## The bound -/

section Main

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] [Fintype SS] [Nonempty SS] [DecidableEq C]
  [DecidableEq PK] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- The real HNDL game: the real PQXDH game seen through the interface. -/
noncomputable def hndlReal (L : W → S) : KeyedGame (HEvQ W SS C) (HOutQ S W K PK C) :=
  (realGame P G).over (hndlProt L)

/-- The ideal HNDL game: the simulator running with `F_AKE` seen through the interface. -/
noncomputable def hndlIdeal (L : W → S) : KeyedGame (HEvQ W SS C) (HOutQ S W K PK C) :=
  (simGame P G).over (hndlProt L)

/-- **The IND-CCA reduction at the guess `g`**: the reduction of the KEM route of the square at
the adversary `hndlRed L A`. -/
noncomputable def hndlKemRed (L : W → S) (g : Guess)
    (A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool) {q : ℕ} (hA : A.IsQueryBound q) :
    KEM.Games.INDCCAAdversary PK SS C (2 * q) :=
  kemRed P G g (hndlRed L A) (hndlRed_isQueryBound L hA)

/-- **PQXDH against harvest-now-decrypt-later adversaries.** For a two-phase adversary `A` with
the discrete-logarithm oracle `L` in its second phase, passive on the encapsulations delivered to
responders between uncorrupt parties, starting sessions only in `I × N × N`, with at most `q`
queries: its advantage between the real and the ideal HNDL game is at most the sum over the
guesses of the IND-CCA advantage of `hndlKemRed`, the correctness error of the KEM and
`2q / |SS|`. No Diffie–Hellman term. -/
theorem pqxdh_hndl_le (L : W → S) (I : Finset SessionId) (N : Finset PartyId)
    (A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool) (hS : HSessIn I N A)
    {q : ℕ} (hA : A.IsQueryBound q) :
    KeyedGame.advantage (hndlReal P G L) (hndlIdeal P G L) A ≤
      ∑ g ∈ I ×ˢ N ×ˢ N, (KEM.Games.indccaAdvantage P (hndlKemRed P G L g A hA) +
        P.corrErr + ((2 * q : ℕ) : ℝ≥0∞) / (Fintype.card SS : ℝ≥0∞)) := by
  rw [hndlReal, hndlIdeal, KeyedGame.advantage_over]
  refine (pqxdh_advantage_le_badGame P G _).trans ((badGame_le_splitM P G _).trans ?_)
  have h0 := partBad_dhM_hndl P G L A
  unfold hndlRed at h0
  rw [h0, add_zero]
  exact partBad_kem_le P G I N _ (sessInK_hndlRed I N L hS) (hndlRed_isQueryBound L hA)

open Classical in
/-- The bound of `pqxdh_hndl_le` at the adversary `A`, when `A` starts sessions only in
`I × N × N` and asks at most `q` queries, and `⊤` otherwise. -/
noncomputable def hndlBound (L : W → S) (I : Finset SessionId) (N : Finset PartyId) (q : ℕ)
    (A : OracleAdv (HEvQ W SS C) (HOutQ S W K PK C) Bool) : ℝ≥0∞ :=
  if h : HSessIn I N A ∧ A.IsQueryBound q then
    ∑ g ∈ I ×ˢ N ×ˢ N, (KEM.Games.indccaAdvantage P (hndlKemRed P G L g A h.2) +
      P.corrErr + ((2 * q : ℕ) : ℝ≥0∞) / (Fintype.card SS : ℝ≥0∞))
  else ⊤

/-- **The UC form.** The PQXDH square seen through the HNDL interface, as the link of the oracle
protocol with `hndlProt L`, over the real PQXDH game realizes it over the simulator running with
`F_AKE`, with the bound `hndlBound` at the oracle reduction of the environment. -/
theorem pqxdh_hndl_realizes (L : W → S) (I : Finset SessionId) (N : Finset PartyId) (q : ℕ) :
    Realizes (((OProt.oracle (Q := HEvQ W SS C) (A := HOutQ S W K PK C)).link
        (hndlProt L)).sys (realGame P G))
      (((OProt.oracle (Q := HEvQ W SS C) (A := HOutQ S W K PK C)).link
        (hndlProt L)).sys (simGame P G))
      (fun _ Z => hndlBound P G L I N q
        ((OProt.oracle (Q := HEvQ W SS C) (A := HOutQ S W K PK C)).reduction Z)) := by
  refine Realizes.mono (OProt.realizes_link OProt.oracle (hndlProt L)
    (ε := KeyedGame.advantage (realGame P G) (simGame P G)) fun _ => le_rfl) fun _ Z => ?_
  rw [← KeyedGame.advantage_over]
  unfold hndlBound
  split
  · rename_i h
    exact pqxdh_hndl_le P G L I N _ h.1 h.2
  · exact le_top

end Main

end CatCrypt.Crypto.AKE.PQXDHHNDL
