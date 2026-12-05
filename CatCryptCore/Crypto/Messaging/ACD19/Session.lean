/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ACD19.Definitions
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# The privacy game of Alwen, Coretti and Dodis for one messaging session

A session scheme has partial operations with explicit coins on byte strings, and the privacy
game of §3.3 of Alwen, Coretti and Dodis is stated for it with the changes L1 to L9 below. The
state of the game, its bookkeeping (`record`, `delete`, `epMgmt`, `safeCh`, `safeInj`,
`injectReq`), the loss on a leak (`loseIfLeak`) and the outcome (`gameOutcome`, `indAdvantage`)
are those of `ACD19.Definitions`, with the repairs R1 to R9 there; only the changed clauses are
defined here.

## Changes to the privacy game

* L1 (Definition 7 (A), the rollback of Figure 8): a rejected delivery or injection answers
  `none` and changes nothing, scheme state included.
* L2 (deferred randomness, Figure 9): the coins of `Rcv` are drawn at each receipt; the coins of
  `Send` may be chosen by the attacker, and `ep-mgmt` runs with `flag = good`.
* L3: `Send` is partial; a failed `Send` undoes the call.
* L4 (epoch indexing): a ciphertext corresponds to a compromised record of the peer when their
  headers `hdr` are equal; `(t, i)` is read from the record.
* L5 (eviction): `corr-P` is refused only while a challenge to `P` is held, `t_P < t + E`.
* L6 (evicted chains): delivery and injection at a record whose chain the receiver has evicted
  are refused.
* L7 (initial key agreement): a failing initialisation loses.
* L8: both challenge plaintexts have the public length `ptLen`.
* L9: messages and ciphertexts are byte strings.

## Main definitions

* `SessionScheme`: initialisations, `send`, `rcv` with explicit coins, and the header `hdr`
* `sessOracle`, `sessWinsOf`, `sessionPrivAdvantage`: the oracles of the game, the winning
  event and the advantage at an announced pair `(t*_L, t*)`
* `SessPrivAdversary`, `sessAnnouncedAdvantage`: an attacker that draws `(t*_L, t*)`, and its
  advantage
* `SessionScheme.Sim`: a simulation of one session scheme by another along a map of states
* `sessOracleStrict`, `sessionPrivAdvantageStrict`: the game with the printed `req` of `corr-P`
* `selfRefuse`, `trackerUpdate`: an attacker that refuses its own corruptions

## Main results

* `SessionScheme.Sim.privAdvantage_eq`: a simulation transfers the advantage to the attacker
  with encoded answers, for attackers within the range of the simulation
* `sessAnnouncedAdvantage_le_tsum`: the advantage of an attacker that draws `(t*_L, t*)` is at
  most the average of the advantages at the announced pairs
* `sessionPrivAdvantageStrict_eq`, `strictTracker_isQueryBound`: the game with the printed
  `req` of `corr-P` is the game with L5 played by an attacker that refuses its own corruptions,
  with the same number of queries

## References

* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019; authors' copy of 27 March 2019,
  <https://cims.nyu.edu/~dodis/ps/signal.pdf>
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging.ACD19.Session

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Messaging.ACD19
open scoped ENNReal

/-! ## Runs of adversaries -/

namespace OracleAdvRun

variable {S S' T D R R' α : Type}

/-- **Runs related by a state map below a level, with relabelled answers.** Let `L c` be state
predicates such that every call of `O` from `L c`, `c < N`, leads to `L (c + 1)`, and let `f`
carry each call of `O` from `L c` with `c < N`, its answer relabelled by `e`, to the call of
`O'`. A run of
an attacker with at most `m` queries from `L c`, `c + m ≤ N`, is carried to the run against
`O'`. -/
theorem run_map_mapQueryAnswer_of_level (O : S → D → PMF (R × S))
    (O' : S' → D → PMF (R' × S')) (e : R → R') (f : S → S') (L : ℕ → S → Prop) (N : ℕ)
    (hL : ∀ c s d, c < N → L c s → ∀ x ∈ (O s d).support, L (c + 1) x.2)
    (hO : ∀ c s d, c < N → L c s → (O s d).map (fun x => (e x.1, f x.2)) = O' (f s) d)
    {A : OracleAdv D R' α} {m : ℕ} (hA : A.IsQueryBound m) (c : ℕ) (s : S) (hs : L c s)
    (hcm : c + m ≤ N) :
    (OracleAdv.run O (A.mapQueryAnswer id e) s).map (fun x => (x.1, f x.2)) =
      OracleAdv.run O' A (f s) := by
  induction A generalizing m c s with
  | ret a => simp [OracleAdv.mapQueryAnswer, PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.mapQueryAnswer, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hA b) c s hs hcm)
  | query d k ih =>
    cases m with
    | zero => exact hA.elim
    | succ m =>
      simp only [OracleAdv.mapQueryAnswer, OracleAdv.run_query, PMF.map_bind, id_eq]
      rw [← hO c s d (by omega) hs, PMF.bind_map]
      refine PMF.bind_congr_support _ _ _ fun x hx => ?_
      exact ih (e x.1) (hA (e x.1)) (c + 1) x.2 (hL c s d (by omega) hs x hx) (by omega)

/-- The attacker `A` that refuses its own queries: it keeps a tracker `τ`, and at a query `d`
with `Ref τ d` it reads the answer `r₀` without asking the oracle; otherwise it asks `d` and
updates the tracker by `U τ d r` at the answer `r`. -/
def selfRefuse (Ref : T → D → Bool) (U : T → D → R → T) (r₀ : R) :
    OracleAdv D R α → T → OracleAdv D R α
  | .ret a, _ => .ret a
  | .rand p k, τ => .rand p fun b => selfRefuse Ref U r₀ (k b) τ
  | .query d k, τ =>
    if Ref τ d then selfRefuse Ref U r₀ (k r₀) τ
    else .query d fun r => selfRefuse Ref U r₀ (k r) (U τ d r)

/-- Refusing its own queries keeps the query bound. -/
theorem isQueryBound_selfRefuse (Ref : T → D → Bool) (U : T → D → R → T) (r₀ : R)
    {A : OracleAdv D R α} {q : ℕ} (hA : A.IsQueryBound q) (τ : T) :
    (selfRefuse Ref U r₀ A τ).IsQueryBound q := by
  induction A generalizing q τ with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b (hA b) τ
  | query d k ih =>
    cases q with
    | zero => exact hA.elim
    | succ q =>
      simp only [selfRefuse]
      split
      · exact (ih r₀ (hA r₀) τ).mono (Nat.le_succ q)
      · exact fun r => ih r (hA r) _

/-- **An oracle with refusals is the oracle against an attacker that refuses itself.** Let the
oracle `O₂` answer `r₀` and keep its state at the queries of `Ref`, and be `O` elsewhere. Let a
relation `Rel` between trackers and states be kept by every call of `O` under the update `U`,
and let `Ref` agree with the refusal `Ref'` of the tracker at related states, except where `O`
itself answers `r₀` and keeps the state. Then the run against `O₂` is the run of
`selfRefuse Ref' U r₀ A` against `O`. -/
theorem run_selfRefuse (O : S → D → PMF (R × S)) (Ref : S → D → Bool) (Ref' : T → D → Bool)
    (U : T → D → R → T) (r₀ : R) (Rel : T → S → Prop)
    (hagree : ∀ τ s d, Rel τ s → Ref s d = Ref' τ d ∨ O s d = PMF.pure (r₀, s))
    (hstep : ∀ τ s d, Rel τ s → ∀ x ∈ (O s d).support, Rel (U τ d x.1) x.2)
    (A : OracleAdv D R α) (τ : T) (s : S) (h : Rel τ s) :
    OracleAdv.run (fun s d => if Ref s d then PMF.pure (r₀, s) else O s d) A s =
      OracleAdv.run O (selfRefuse Ref' U r₀ A τ) s := by
  induction A generalizing τ s with
  | ret a => rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand, selfRefuse]
    exact congrArg _ (funext fun b => ih b τ s h)
  | query d k ih =>
    simp only [OracleAdv.run_query, selfRefuse]
    cases hR : Ref s d <;> cases hR' : Ref' τ d
    · simp only [Bool.false_eq_true, ite_false, OracleAdv.run_query]
      exact PMF.bind_congr_support _ _ _ fun x hx => ih x.1 _ x.2 (hstep τ s d h x hx)
    · have hO : O s d = PMF.pure (r₀, s) := by
        rcases hagree τ s d h with h' | h'
        · grind
        · exact h'
      simp only [Bool.false_eq_true, ite_false, ite_true, hO, PMF.pure_bind]
      exact ih r₀ τ s h
    · have hO : O s d = PMF.pure (r₀, s) := by
        rcases hagree τ s d h with h' | h'
        · grind
        · exact h'
      simp only [Bool.false_eq_true, ite_false, ite_true, OracleAdv.run_query, hO, PMF.pure_bind]
      exact ih r₀ _ s (hstep τ s d h (r₀, s) (by simp [hO]))
    · simp only [ite_true, PMF.pure_bind]
      exact ih r₀ τ s h

end OracleAdvRun

open OracleAdvRun

/-! ## Relabelling the variables of the game -/

section Relabel

variable {S S' M M' C : Type}

/-- A record with its message relabelled by `fm`. -/
def relabelRec (fm : M → M') (x : SMRecord M C) : SMRecord M' C :=
  ⟨x.P, x.t, x.i, fm x.m, x.c⟩

/-- The variables of the game with the scheme states relabelled by `fs`, the messages of the
records by `fm` and the secret bit by `fb`. -/
def relabelState (fs : S → S') (fm : M → M') (fb : Bool → Bool) (st : SMState S M C) :
    SMState S' M' C where
  s P := fs (st.s P)
  t := st.t
  i := st.i
  tL := st.tL
  trans := st.trans.map (relabelRec fm)
  chall := st.chall.map (relabelRec fm)
  comp := st.comp.map (relabelRec fm)
  sent := st.sent
  b := fb st.b
  status := st.status

variable (fs : S → S') (fm : M → M') (fb : Bool → Bool)

/-- Unfolding lemma of `relabelState`: the epoch counters are kept. -/
@[simp] theorem relabelState_t (st : SMState S M C) : (relabelState fs fm fb st).t = st.t := rfl

/-- Unfolding lemma of `relabelState` at `safeCh`, which reads `t_P` and `t_L` only. -/
@[simp] theorem safeCh_relabel (ΔSM : ℕ) (st : SMState S M C) (P : Party) :
    safeCh ΔSM (relabelState fs fm fb st) P = safeCh ΔSM st P := rfl

/-- Unfolding lemma of `relabelState` at `safeInj`, which reads `t_A`, `t_B` and `t_L` only. -/
@[simp] theorem safeInj_relabel (ΔSM : ℕ) (st : SMState S M C) :
    safeInj ΔSM (relabelState fs fm fb st) = safeInj ΔSM st := rfl

/-- `ep-mgmt` commutes with relabelling. -/
theorem epMgmt_relabel (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) :
    epMgmt ΔSM P flag (relabelState fs fm fb st) =
      relabelState fs fm fb (epMgmt ΔSM P flag st) := by
  unfold epMgmt
  rw [relabelState_t, safeCh_relabel]
  split_ifs <;> rfl

/-- `record` commutes with relabelling. -/
theorem record_relabel (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M) (c : C)
    (st : SMState S M C) :
    record ΔSM P flag (fm m) c (relabelState fs fm fb st) =
      relabelState fs fm fb (record ΔSM P flag m c st) := by
  unfold record
  rw [safeCh_relabel]
  split_ifs <;> simp [relabelState, relabelRec]

/-- `delete` commutes with relabelling. -/
theorem delete_relabel (t i : ℕ) (st : SMState S M C) :
    delete t i (relabelState fs fm fb st) = relabelState fs fm fb (delete t i st) := by
  simp only [delete, relabelState, List.filter_map, Function.comp_def]
  rfl

end Relabel

/-! ## Session schemes -/

/-- Byte strings, the messages and ciphertexts of a session (L9). -/
abbrev Bytes := Array UInt8

/-- **A session scheme**, Definition 6 of Alwen, Coretti and Dodis with explicit coins and
partial operations: keys `K`, coins `CA` of `Init-A`, coins `CS` of `Send`, coins `CR` of
`Rcv`, states `S` and headers `H`. `send` and `rcv` take the party, since the operations of a
session take both addresses. Messages and ciphertexts are byte strings (L9). -/
structure SessionScheme (K CA CS CR S H : Type) where
  /-- `Init-A(k; r)`, `none` on failure. -/
  initA : K → CA → Option S
  /-- `Init-B(k)`, `none` on failure. -/
  initB : K → Option S
  /-- `Send(P, s, m; r)`: the new state and the ciphertext, `none` on failure (L3). -/
  send : Party → S → Bytes → CS → Option (S × Bytes)
  /-- `Rcv(P, s, c; r)`: the new state and the message, `none` on rejection (L1, L2). -/
  rcv : Party → S → Bytes → CR → Option (S × Bytes)
  /-- The header of a ciphertext, which stands for its epoch and index (L4). -/
  hdr : Bytes → Option H

/-- The variables of the game for a session scheme with states `S`. -/
abbrev SessState (S : Type) := SMState S Bytes Bytes

/-- The oracle calls; the coins of `transmit` and `chall` are those of `Send`. -/
abbrev SessQuery (CS : Type) := SMQuery Bytes Bytes CS

/-- The answers of the oracles. -/
abbrev SessAnswer (S : Type) := SMAnswer S Bytes Bytes

/-- An attacker of the game at a fixed pair `(t*_L, t*)`. -/
abbrev SessAdversary (S CS : Type) := OracleAdv (SessQuery CS) (Option (SessAnswer S)) Bool

/-! ## The bookkeeping of the changed clauses -/

section Book

variable {S M C : Type}

/-- The record `x` is held by its receiver `P`: `t_P < t + E` for the epoch `t` of `x` and the
eviction delay `E` (L5, L6). -/
def held (E : ℕ) (P : Party) (st : SMState S M C) (x : SMRecord M C) : Bool :=
  decide (st.t P < x.t + E)

/-- The bookkeeping of a successful `Send` of `transmit-P` and `chall-P`: `ep-mgmt(P, good)`
(L2), `i_P++`, `record(P, flag, m, c)`. -/
def sendBook (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M) (c : C) (st : SMState S M C) :
    SMState S M C :=
  let st₁ := epMgmt ΔSM P .good st
  record ΔSM P flag m c { st₁ with i := Function.update st₁.i P (st₁.i P + 1) }

/-- The bookkeeping of a successful receipt by `P` of the record `x`: `t_P ← max(t_P, t)` and
`delete(t, i)` for the epoch `t` and index `i` of `x`. -/
def receiveBook (P : Party) (x : SMRecord M C) (st : SMState S M C) : SMState S M C :=
  delete x.t x.i { st with t := Function.update st.t P (max (st.t P) x.t) }

/-- The bookkeeping of `corr-P`: `comp ← comp + trans(P')` and `t_L ← max(t_A, t_B)`. -/
def corrBook (P : Party) (st : SMState S M C) : SMState S M C :=
  { st with
    comp := st.comp ++ st.trans.filter fun x => decide (x.P = P.other)
    tL := ((max (st.t .A) (st.t .B) : ℕ) : WithBot ℕ) }

/-- The ciphertext `c` corresponds to the record `x` of the peer of `P` when both have the same
header (L4). -/
def corresponds {H : Type} [DecidableEq H] (hdr : C → Option H) (P : Party) (c : C)
    (x : SMRecord M C) : Bool :=
  decide (x.P = P.other ∧ (hdr c).isSome ∧ hdr x.c = hdr c)

/-- The printed `req P' ∉ chall` of `corr-P` in Figure 2: some challenge record of the peer of
`P` is in `chall`. Other calls are not refused. -/
def strictRefuses {M' C' R : Type} (st : SMState S M C) : SMQuery M' C' R → Bool
  | .corr P => st.chall.any fun y => decide (y.P = P.other)
  | _ => false

variable {S' M' : Type} (fs : S → S') (fm : M → M') (fb : Bool → Bool)

/-- The bookkeeping of `Send` commutes with relabelling. -/
theorem sendBook_relabel (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M) (c : C)
    (st : SMState S M C) :
    sendBook ΔSM P flag (fm m) c (relabelState fs fm fb st) =
      relabelState fs fm fb (sendBook ΔSM P flag m c st) := by
  unfold sendBook
  rw [epMgmt_relabel, ← record_relabel]
  rfl

/-- The bookkeeping of a receipt commutes with relabelling. -/
theorem receiveBook_relabel (P : Party) (x : SMRecord M C) (st : SMState S M C) :
    receiveBook P (relabelRec fm x) (relabelState fs fm fb st) =
      relabelState fs fm fb (receiveBook P x st) := by
  unfold receiveBook
  rw [← delete_relabel]
  rfl

/-- The bookkeeping of a corruption commutes with relabelling. -/
theorem corrBook_relabel (P : Party) (st : SMState S M C) :
    corrBook P (relabelState fs fm fb st) = relabelState fs fm fb (corrBook P st) := by
  simp only [corrBook, relabelState, List.filter_map, List.map_append, Function.comp_def]
  rfl

end Book

/-! ## The oracles -/

section Oracles

variable {K CA CS CR S H : Type} [DecidableEq H]

/-- **`transmit-P` and `chall-P` after their `req`**, at the coins `cs` of `Send`.

Change L2: `ep-mgmt` runs with `flag = good` for any coins; printed: `ep-mgmt(P, flag)` with the
flag of `sam-if-nec(r)`, so that chosen coins set `t_L`. The coins of `Send` are those of the
post-quantum ratchet, which the attacker may choose with no penalty.

Change L3: a failed `Send` answers `none` and undoes the call; printed: `Send` is total. -/
def sendStep (SM : SessionScheme K CA CS CR S H) (ΔSM : ℕ) (P : Party) (flag : RecordFlag)
    (m : Bytes) (cs : CS) (st : SessState S) : Option (SessAnswer S) × SessState S :=
  match SM.send P (st.s P) m cs with
  | none => (none, st)
  | some (s', c) =>
    (some (.ciphertext c), { sendBook ΔSM P flag m c st with s := Function.update st.s P s' })

/-- **`chall-P(m₀, m₁, r)`** of §3.3 at the coins `cs`: `req safe-ch_P`, `t_P = t*` and the
length condition, evaluated after `ep-mgmt`.

Change L8: both plaintexts have the length `ptLen`; printed: `|m₀| = |m₁|`. The length of a
challenge is public. -/
def challStep (SM : SessionScheme K CA CS CR S H) (ΔSM ptLen tStar : ℕ) (P : Party)
    (m₀ m₁ : Bytes) (cs : CS) (st : SessState S) : Option (SessAnswer S) × SessState S :=
  let st₁ := epMgmt ΔSM P .good st
  if safeCh ΔSM st₁ P ∧ m₀.size = ptLen ∧ m₁.size = ptLen ∧ st₁.t P = tStar then
    sendStep SM ΔSM P .chall (if st.b then m₁ else m₀) cs st
  else (none, st)

/-- **`deliver-P(c)`** of §3.3 at the coins `cr` of `Rcv`: `req (P', t, i, m, c) ∈ trans`, then
`Rcv`, with no `win` clause.

Change L1: a rejection answers `none` and changes nothing, the state of the receiver included;
printed: `t_P ← max(t_P, t)` and `delete(t, i)` also after `m' = ⊥`, and the state of `Rcv` is
kept. Repair R6 of `deliver` removes the bookkeeping; the rollback is that of Figure 8.

Change L2: the coins of `Rcv` are fresh at each receipt; printed: `Rcv` has internal coins.

Change L6: the call is refused unless the receiver holds the record (`held`); printed: no such
condition. The chain of an evicted record is not open at the receiver.

The answer has the epoch and index of the record. -/
def deliverStep (SM : SessionScheme K CA CS CR S H) (E : ℕ) (P : Party) (c : Bytes) (cr : CR)
    (st : SessState S) : Option (SessAnswer S) × SessState S :=
  match st.trans.find? fun x => decide (x.P = P.other ∧ x.c = c) with
  | none => (none, st)
  | some x =>
    if held E P st x then
      match SM.rcv P (st.s P) c cr with
      | none => (none, st)
      | some (s', m') =>
        let isChall := st.chall.any fun y => decide (y.t = x.t ∧ y.i = x.i ∧ y.m = x.m)
        (some (.received x.t x.i (if isChall then none else some m')),
          { receiveBook P x st with s := Function.update st.s P s' })
    else (none, st)

/-- **The reduced `inject-P(c)`** of §3.3 at the coins `cr`: `req (P', c) ∉ trans and
safe-inj`, then `Rcv` at a ciphertext that corresponds to a compromised record.

Change L4: `c` corresponds to the earliest record `x ∈ comp` of the peer with the header of `c`
(`corresponds`), and the answer has the epoch and index of `x`; otherwise the answer is `none`.
Printed: `c` corresponds to `(t', i') ∈ comp`, and otherwise the answer is `(t', i', ⊥)`. The
header stands for `(t, i)`, as `Rcv` returns no epoch number.

Change L1: a rejection answers `none` and changes nothing; printed (with Repair R6): the state of
`Rcv` is kept.

Change L6: the call is refused unless the receiver holds `x`. -/
def injectStep (SM : SessionScheme K CA CS CR S H) (ΔSM E : ℕ) (P : Party) (c : Bytes) (cr : CR)
    (st : SessState S) : Option (SessAnswer S) × SessState S :=
  if injectReq ΔSM P c st then
    match st.comp.find? (corresponds SM.hdr P c) with
    | none => (none, st)
    | some x =>
      if held E P st x then
        match SM.rcv P (st.s P) c cr with
        | none => (none, st)
        | some (s', m') =>
          (some (.received x.t x.i (some m')),
            { receiveBook P x st with s := Function.update st.s P s' })
      else (none, st)
  else (none, st)

/-- **`corr-P`**: no challenge to `P` is held, then `comp ← comp + trans(P')`,
`t_L ← max(t_A, t_B)`, and the state of `P` is returned.

Change L5: the call is refused only while a challenge to `P` is held (`held`); printed:
`req P' ∉ chall`. A challenge whose chain the receiver has evicted does not protect the
receiver. The printed condition is the game `sessOracleStrict`. -/
def corrStep {S : Type} (E : ℕ) (P : Party) (st : SessState S) :
    Option (SessAnswer S) × SessState S :=
  if st.chall.any (fun y => decide (y.P = P.other) && held E P st y) then (none, st)
  else (some (.state (st.s P)), corrBook P st)

/-- One oracle call at the coins `ω` of `Send` and `Rcv`. -/
def sessStep (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen tStar : ℕ) (q : SessQuery CS)
    (ω : CS × CR) (st : SessState S) : Option (SessAnswer S) × SessState S :=
  match q with
  | .transmit P m _ => sendStep SM ΔSM P .norm m ω.1 st
  | .chall P m₀ m₁ _ => challStep SM ΔSM ptLen tStar P m₀ m₁ ω.1 st
  | .deliver P c => deliverStep SM E P c ω.2 st
  | .inject P c => injectStep SM ΔSM E P c ω.2 st
  | .corr P => corrStep E P st

/-- The coins of `Send` given with a call, `r` of `transmit-P(m, r)` and `chall-P(m₀, m₁, r)`. -/
def SMQuery.sendCoins {M C R : Type} : SMQuery M C R → Option R
  | .transmit _ _ r => r
  | .chall _ _ _ r => r
  | _ => none

/-- The coins of a call: those of `Send` by `sam-if-nec`, those of `Rcv` uniform (L2). A call
uses at most one of them. -/
noncomputable def sessCoins [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR]
    (q : SessQuery CS) : PMF (CS × CR) :=
  (samIfNec (SMQuery.sendCoins q)).bind fun x =>
    (PMF.uniformFintype CR).map fun cr => (x.1, cr)

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR]

/-- **The oracles of the privacy game** of §3.3 for a session scheme, with the changes L1 to L8,
the threshold `ΔSM`, the eviction delay `E`, the challenge length `ptLen` and the announced
pair `(t*_L, t*)`, and the loss on `t_L ∈ {t*_L + 1, ..., t* - 1}`. -/
noncomputable def sessOracle (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (st : SessState S) (q : SessQuery CS) :
    PMF (Option (SessAnswer S) × SessState S) :=
  whileRunning st.status st <|
    (sessCoins q).map fun ω => loseIfLeak tLStar tStar (sessStep SM ΔSM E ptLen tStar q ω st)

/-- **The oracles with the printed `req` of `corr-P`**: `sessOracle` with `corr-P` refused while
a challenge of the peer is in `chall`, held or not. -/
noncomputable def sessOracleStrict (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (st : SessState S) (q : SessQuery CS) :
    PMF (Option (SessAnswer S) × SessState S) :=
  if strictRefuses st q then PMF.pure (none, st)
  else sessOracle SM ΔSM E ptLen tLStar tStar st q

/-- The variables of `init` of Figure 2 after the states `s_A`, `s_B` and the bit `b`. -/
def initState {S : Type} (sA sB : S) (b : Bool) : SessState S where
  s P := match P with
    | .A => sA
    | .B => sB
  t _ := 0
  i _ := 0
  tL := ⊥
  trans := []
  chall := []
  comp := []
  sent _ := 0
  b := b
  status := .running

/-- **`init`** of Figure 2 at the key `k`, the coins `ca` of `Init-A` and the bit `b`.

Change L7: a failing initialisation gives `none`, at which the attacker loses; printed: the
initialisations are total. -/
def initOf (SM : SessionScheme K CA CS CR S H) (k : K) (ca : CA) (b : Bool) :
    Option (SessState S) :=
  (SM.initA k ca).bind fun sA => (SM.initB k).map fun sB => initState sA sB b

/-- The event that the attacker `A` wins against the oracles `O` from the initialisation `ini`:
`k`, the coins of `Init-A` and `b` uniform; a failed initialisation gives a uniform bit (L7),
otherwise the outcome of the run (§2.1, `gameOutcome`). -/
noncomputable def sessWinsOf [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]
    (ini : K → CA → Bool → Option (SessState S))
    (O : SessState S → SessQuery CS → PMF (Option (SessAnswer S) × SessState S))
    (A : SessAdversary S CS) : PMF Bool :=
  (PMF.uniformFintype K).bind fun k => (PMF.uniformFintype CA).bind fun ca =>
    (PMF.uniformFintype Bool).bind fun b =>
      match ini k ca b with
      | none => PMF.uniformFintype Bool
      | some st => (OracleAdv.run O A st).bind fun x => gameOutcome x.2.status x.2.b x.1

variable [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- **The privacy advantage** `2 * |P[A wins] - 1/2|` of the attacker `A` in the game of §3.3
with the changes L1 to L9, at the announced pair `(t*_L, t*)`. A statement over it takes
`t* ≥ t*_L + ΔSM` as a hypothesis. -/
noncomputable def sessionPrivAdvantage (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (A : SessAdversary S CS) : ℝ≥0∞ :=
  indAdvantage (sessWinsOf (initOf SM) (sessOracle SM ΔSM E ptLen tLStar tStar) A)

/-- The privacy advantage in the game with the printed `req` of `corr-P`. -/
noncomputable def sessionPrivAdvantageStrict (SM : SessionScheme K CA CS CR S H)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (A : SessAdversary S CS) : ℝ≥0∞ :=
  indAdvantage (sessWinsOf (initOf SM) (sessOracleStrict SM ΔSM E ptLen tLStar tStar) A)

end Oracles

/-! ## Facts about one call -/

section Calls

variable {S M C : Type}

/-- `ep-mgmt` keeps the scheme states. -/
@[simp] theorem epMgmt_s (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) :
    (epMgmt ΔSM P flag st).s = st.s := by
  unfold epMgmt
  split <;> rfl

/-- A result that is not lost is the result of the step (`loseIfLeak` did not fire). -/
theorem loseIfLeak_eq_of_running (tLStar : WithBot ℕ) (tStar : ℕ)
    (y : Option (SMAnswer S M C) × SMState S M C)
    (h : (loseIfLeak tLStar tStar y).2.status = .running) : loseIfLeak tLStar tStar y = y := by
  unfold loseIfLeak at h ⊢
  split_ifs at h ⊢
  rfl

/-- `loseIfLeak` keeps the scheme states. -/
@[simp] theorem loseIfLeak_s (tLStar : WithBot ℕ) (tStar : ℕ)
    (y : Option (SMAnswer S M C) × SMState S M C) :
    (loseIfLeak tLStar tStar y).2.s = y.2.s := by
  unfold loseIfLeak
  split_ifs <;> rfl

/-- The bookkeeping of `Send` keeps the scheme states. -/
@[simp] theorem sendBook_s (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M) (c : C)
    (st : SMState S M C) : (sendBook ΔSM P flag m c st).s = st.s := by
  simp [sendBook, record]

end Calls

/-! ## Simulations -/

section Sim

variable {K CA CS CR S S' H : Type}

/-- The answer of an oracle with the state of a corruption encoded by `enc`. -/
def encAnswer (enc : S → S') : Option (SessAnswer S) → Option (SessAnswer S')
  | none => none
  | some (.ciphertext c) => some (.ciphertext c)
  | some (.received t i m) => some (.received t i m)
  | some (.state s) => some (.state (enc s))

/-- The variables of the game with the scheme states encoded by `enc`. -/
def stMap (enc : S → S') (st : SessState S) : SessState S' := relabelState enc id id st

/-- **A simulation** of the session scheme `SM` by `SM'` along the encoding `enc` of states:
the initialisations of `SM'` are those of `SM` encoded, the headers are equal, and at a state
with `Small n` for `n < N` the operations of `SM'` at the encoded state are those of `SM`
encoded. `Small n` holds of the initial states, grows with `n`, and is carried from `n` to
`n + 1` by every operation. -/
structure SessionScheme.Sim (SM' : SessionScheme K CA CS CR S' H)
    (SM : SessionScheme K CA CS CR S H) (enc : S → S') (Small : ℕ → S → Prop) (N : ℕ) :
    Prop where
  /-- `Init-A` of `SM'` is that of `SM` encoded. -/
  initA : ∀ k ca, SM'.initA k ca = (SM.initA k ca).map enc
  /-- `Init-B` of `SM'` is that of `SM` encoded. -/
  initB : ∀ k, SM'.initB k = (SM.initB k).map enc
  /-- The headers are equal. -/
  hdr : SM'.hdr = SM.hdr
  /-- `Send` at an encoded small state. -/
  send : ∀ n P s m cs, n < N → Small n s →
    SM'.send P (enc s) m cs = (SM.send P s m cs).map (Prod.map enc id)
  /-- `Rcv` at an encoded small state. -/
  rcv : ∀ n P s c cr, n < N → Small n s →
    SM'.rcv P (enc s) c cr = (SM.rcv P s c cr).map (Prod.map enc id)
  /-- The states of `Init-A` are small at `0`. -/
  small_initA : ∀ k ca s, SM.initA k ca = some s → Small 0 s
  /-- The states of `Init-B` are small at `0`. -/
  small_initB : ∀ k s, SM.initB k = some s → Small 0 s
  /-- `Small n` grows with `n`. -/
  small_succ : ∀ n s, Small n s → Small (n + 1) s
  /-- `Send` carries `Small n` to `Small (n + 1)`. -/
  small_send : ∀ n P s m cs x, Small n s → SM.send P s m cs = some x → Small (n + 1) x.1
  /-- `Rcv` carries `Small n` to `Small (n + 1)`. -/
  small_rcv : ∀ n P s c cr x, Small n s → SM.rcv P s c cr = some x → Small (n + 1) x.1

/-- Both scheme states of the game are small at `n`. -/
def simLevel (Small : ℕ → S → Prop) (n : ℕ) (st : SessState S) : Prop :=
  ∀ P, Small n (st.s P)

variable {SM' : SessionScheme K CA CS CR S' H} {SM : SessionScheme K CA CS CR S H}
  {enc : S → S'} {Small : ℕ → S → Prop} {N : ℕ}

/-- A call that replaces the state of `P` by a state small at `n + 1` leads from level `n` to
level `n + 1`. -/
theorem SessionScheme.Sim.level_update (h : SM'.Sim SM enc Small N) {n : ℕ}
    {st : SessState S} (hs : simLevel Small n st) (P : Party) {s' : S}
    (hs' : Small (n + 1) s') (g : SessState S → SessState S) :
    simLevel Small (n + 1) { g st with s := Function.update st.s P s' } := by
  intro P'
  by_cases hP : P' = P
  · subst hP; simpa using hs'
  · simpa [Function.update_of_ne hP] using h.small_succ n _ (hs P')

/-- A call that keeps the scheme states leads from level `n` to level `n + 1`. -/
theorem SessionScheme.Sim.level_succ (h : SM'.Sim SM enc Small N) {n : ℕ}
    {st : SessState S} (hs : simLevel Small n st) : simLevel Small (n + 1) st :=
  fun P => h.small_succ n _ (hs P)

/-- Encoding the states commutes with replacing the state of `P`. -/
theorem stMap_update (st : SessState S) (P : Party) (s' : S) (X : SessState S)
    (hX : X.s = st.s) :
    stMap enc { X with s := Function.update st.s P s' } =
      { stMap enc X with s := Function.update (stMap enc st).s P (enc s') } := by
  simp only [stMap, relabelState, hX]
  congr 1
  funext P'
  by_cases hP : P' = P
  · subst hP; simp
  · simp [Function.update_of_ne hP]

/-- Unfolding lemma of `relabelRec` at the identity. -/
theorem relabelRec_id {M C : Type} : relabelRec (id : M → M) = (id : SMRecord M C → _) := rfl

/-- Encoding the states keeps `trans`. -/
@[simp] theorem stMap_trans (st : SessState S) : (stMap enc st).trans = st.trans := by
  simp only [stMap, relabelState, relabelRec_id, List.map_id]

/-- Encoding the states keeps `chall`. -/
@[simp] theorem stMap_chall (st : SessState S) : (stMap enc st).chall = st.chall := by
  simp only [stMap, relabelState, relabelRec_id, List.map_id]

/-- Encoding the states keeps `comp`. -/
@[simp] theorem stMap_comp (st : SessState S) : (stMap enc st).comp = st.comp := by
  simp only [stMap, relabelState, relabelRec_id, List.map_id]

/-- Unfolding lemma of `stMap` at the scheme states. -/
@[simp] theorem stMap_s (st : SessState S) (P : Party) : (stMap enc st).s P = enc (st.s P) :=
  rfl

/-- The bookkeeping of `Send` commutes with encoding the states. -/
theorem sendBook_stMap (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : Bytes) (c : Bytes)
    (st : SessState S) :
    sendBook ΔSM P flag m c (stMap enc st) = stMap enc (sendBook ΔSM P flag m c st) :=
  sendBook_relabel enc id id ΔSM P flag m c st

/-- The bookkeeping of a receipt commutes with encoding the states. -/
theorem receiveBook_stMap (P : Party) (x : SMRecord Bytes Bytes) (st : SessState S) :
    receiveBook P x (stMap enc st) = stMap enc (receiveBook P x st) :=
  receiveBook_relabel enc id id P x st

/-- The bookkeeping of a corruption commutes with encoding the states. -/
theorem corrBook_stMap (P : Party) (st : SessState S) :
    corrBook P (stMap enc st) = stMap enc (corrBook P st) :=
  corrBook_relabel enc id id P st

/-- Unfolding lemma of `held` at `stMap`, which keeps the epoch counters. -/
@[simp] theorem held_stMap (E : ℕ) (P : Party) (st : SessState S) (x : SMRecord Bytes Bytes) :
    held E P (stMap enc st) x = held E P st x := rfl

/-- Encoding the states keeps the `req` of `inject-P`. -/
theorem injectReq_stMap (ΔSM : ℕ) (P : Party) (c : Bytes) (st : SessState S) :
    injectReq ΔSM P c (stMap enc st) = injectReq ΔSM P c st := by
  unfold injectReq
  rw [stMap_trans]
  rfl

/-- The loss on a leak commutes with encoding the states and answers. -/
theorem loseIfLeak_stMap (tLStar : WithBot ℕ) (tStar : ℕ)
    (y : Option (SessAnswer S) × SessState S) :
    loseIfLeak tLStar tStar (encAnswer enc y.1, stMap enc y.2) =
      (encAnswer enc (loseIfLeak tLStar tStar y).1, stMap enc (loseIfLeak tLStar tStar y).2) := by
  unfold loseIfLeak
  change (if tLStar < y.2.tL ∧ y.2.tL < (tStar : WithBot ℕ) then _ else _) = _
  split_ifs <;> rfl

variable (ΔSM E ptLen tStar : ℕ)

/-- `sendStep` at the encoded state is the encoded `sendStep`, and it raises the level. -/
theorem sendStep_sim (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N) {st : SessState S}
    (hs : simLevel Small n st) (P : Party) (flag : RecordFlag) (m : Bytes) (cs : CS) :
    sendStep SM' ΔSM P flag m cs (stMap enc st) =
        (encAnswer enc (sendStep SM ΔSM P flag m cs st).1,
          stMap enc (sendStep SM ΔSM P flag m cs st).2) ∧
      simLevel Small (n + 1) (sendStep SM ΔSM P flag m cs st).2 := by
  unfold sendStep
  rw [stMap_s, h.send n P (st.s P) m cs hn (hs P)]
  cases hsend : SM.send P (st.s P) m cs with
  | none => exact ⟨rfl, h.level_succ hs⟩
  | some y =>
    obtain ⟨s', c⟩ := y
    refine ⟨?_, h.level_update hs P (h.small_send n P _ m cs _ (hs P) hsend)
      (sendBook ΔSM P flag m c)⟩
    simp only [Option.map_some, Prod.map_apply, id_eq]
    rw [stMap_update st P s' _ (sendBook_s ..), sendBook_stMap]
    rfl

/-- `challStep` at the encoded state is the encoded `challStep`, and it raises the level. -/
theorem challStep_sim (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N) {st : SessState S}
    (hs : simLevel Small n st) (P : Party) (m₀ m₁ : Bytes) (cs : CS) :
    challStep SM' ΔSM ptLen tStar P m₀ m₁ cs (stMap enc st) =
        (encAnswer enc (challStep SM ΔSM ptLen tStar P m₀ m₁ cs st).1,
          stMap enc (challStep SM ΔSM ptLen tStar P m₀ m₁ cs st).2) ∧
      simLevel Small (n + 1) (challStep SM ΔSM ptLen tStar P m₀ m₁ cs st).2 := by
  dsimp only [challStep]
  rw [show epMgmt ΔSM P .good (stMap enc st) = stMap enc (epMgmt ΔSM P .good st) from
    epMgmt_relabel enc id id ΔSM P .good st]
  by_cases hc : safeCh ΔSM (epMgmt ΔSM P .good st) P = true ∧ m₀.size = ptLen ∧
    m₁.size = ptLen ∧ (epMgmt ΔSM P .good st).t P = tStar
  · have hc' : safeCh ΔSM (stMap enc (epMgmt ΔSM P .good st)) P = true ∧ m₀.size = ptLen ∧
        m₁.size = ptLen ∧ (stMap enc (epMgmt ΔSM P .good st)).t P = tStar := hc
    rw [ite_eq_left hc', ite_eq_left hc]
    exact sendStep_sim ΔSM h hn hs P .chall _ cs
  · have hc' : ¬(safeCh ΔSM (stMap enc (epMgmt ΔSM P .good st)) P = true ∧ m₀.size = ptLen ∧
        m₁.size = ptLen ∧ (stMap enc (epMgmt ΔSM P .good st)).t P = tStar) := hc
    rw [ite_eq_right hc', ite_eq_right hc]
    exact ⟨rfl, h.level_succ hs⟩

/-- `deliverStep` at the encoded state is the encoded `deliverStep`, and it raises the level. -/
theorem deliverStep_sim (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N) {st : SessState S}
    (hs : simLevel Small n st) (P : Party) (c : Bytes) (cr : CR) :
    deliverStep SM' E P c cr (stMap enc st) =
        (encAnswer enc (deliverStep SM E P c cr st).1,
          stMap enc (deliverStep SM E P c cr st).2) ∧
      simLevel Small (n + 1) (deliverStep SM E P c cr st).2 := by
  unfold deliverStep
  rw [stMap_trans, stMap_chall]
  cases hf : st.trans.find? (fun x => decide (x.P = P.other ∧ x.c = c)) with
  | none => exact ⟨rfl, h.level_succ hs⟩
  | some x =>
    dsimp only
    rw [held_stMap]
    by_cases hh : held E P st x = true
    · rw [ite_eq_left hh, ite_eq_left hh, stMap_s, h.rcv n P (st.s P) c cr hn (hs P)]
      cases hr : SM.rcv P (st.s P) c cr with
      | none => exact ⟨rfl, h.level_succ hs⟩
      | some y =>
        obtain ⟨s', m'⟩ := y
        refine ⟨?_, h.level_update hs P (h.small_rcv n P _ c cr _ (hs P) hr)
          (receiveBook P x)⟩
        dsimp only [Option.map_some, Prod.map_apply, id_eq, encAnswer]
        rw [stMap_update st P s' (receiveBook P x st) rfl, receiveBook_stMap]
    · rw [ite_eq_right hh, ite_eq_right hh]
      exact ⟨rfl, h.level_succ hs⟩

/-- `injectStep` at the encoded state is the encoded `injectStep`, and it raises the level. -/
theorem injectStep_sim [DecidableEq H] (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N)
    {st : SessState S}
    (hs : simLevel Small n st) (P : Party) (c : Bytes) (cr : CR) :
    injectStep SM' ΔSM E P c cr (stMap enc st) =
        (encAnswer enc (injectStep SM ΔSM E P c cr st).1,
          stMap enc (injectStep SM ΔSM E P c cr st).2) ∧
      simLevel Small (n + 1) (injectStep SM ΔSM E P c cr st).2 := by
  unfold injectStep
  rw [h.hdr, stMap_comp, injectReq_stMap]
  by_cases hq : injectReq ΔSM P c st = true
  · rw [ite_eq_left hq, ite_eq_left hq]
    cases hf : st.comp.find? (corresponds SM.hdr P c) with
    | none => exact ⟨rfl, h.level_succ hs⟩
    | some x =>
      dsimp only
      rw [held_stMap]
      by_cases hh : held E P st x = true
      · rw [ite_eq_left hh, ite_eq_left hh, stMap_s, h.rcv n P (st.s P) c cr hn (hs P)]
        cases hr : SM.rcv P (st.s P) c cr with
        | none => exact ⟨rfl, h.level_succ hs⟩
        | some y =>
          obtain ⟨s', m'⟩ := y
          refine ⟨?_, h.level_update hs P (h.small_rcv n P _ c cr _ (hs P) hr)
            (receiveBook P x)⟩
          dsimp only [Option.map_some, Prod.map_apply, id_eq, encAnswer]
          rw [stMap_update st P s' (receiveBook P x st) rfl, receiveBook_stMap]
      · rw [ite_eq_right hh, ite_eq_right hh]
        exact ⟨rfl, h.level_succ hs⟩
  · rw [ite_eq_right hq, ite_eq_right hq]
    exact ⟨rfl, h.level_succ hs⟩

/-- `corrStep` at the encoded state is the encoded `corrStep`, and it raises the level. -/
theorem corrStep_sim (h : SM'.Sim SM enc Small N) {n : ℕ} {st : SessState S}
    (hs : simLevel Small n st) (P : Party) :
    corrStep E P (stMap enc st) =
        (encAnswer enc (corrStep E P st).1, stMap enc (corrStep E P st).2) ∧
      simLevel Small (n + 1) (corrStep E P st).2 := by
  unfold corrStep
  rw [stMap_chall]
  change (if st.chall.any (fun y => decide (y.P = P.other) && held E P st y) then _ else _) =
    _ ∧ _
  split_ifs
  · exact ⟨rfl, h.level_succ hs⟩
  · exact ⟨by rw [corrBook_stMap]; rfl, h.level_succ hs⟩

/-- One call at the encoded state is the encoded call, and it raises the level. -/
theorem sessStep_sim [DecidableEq H] (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N)
    {st : SessState S}
    (hs : simLevel Small n st) (q : SessQuery CS) (ω : CS × CR) :
    sessStep SM' ΔSM E ptLen tStar q ω (stMap enc st) =
        (encAnswer enc (sessStep SM ΔSM E ptLen tStar q ω st).1,
          stMap enc (sessStep SM ΔSM E ptLen tStar q ω st).2) ∧
      simLevel Small (n + 1) (sessStep SM ΔSM E ptLen tStar q ω st).2 := by
  cases q with
  | transmit P m r => exact sendStep_sim ΔSM h hn hs P .norm m ω.1
  | chall P m₀ m₁ r => exact challStep_sim ΔSM ptLen tStar h hn hs P m₀ m₁ ω.1
  | deliver P c => exact deliverStep_sim E h hn hs P c ω.2
  | inject P c => exact injectStep_sim ΔSM E h hn hs P c ω.2
  | corr P => exact corrStep_sim E h hs P

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR]

/-- The oracles of `SM` at a state of level `n < N`, with encoded answers and states, are the
oracles of `SM'` at the encoded state. -/
theorem sessOracle_sim [DecidableEq H] (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N)
    {st : SessState S}
    (hs : simLevel Small n st) (tLStar : WithBot ℕ) (q : SessQuery CS) :
    (sessOracle SM ΔSM E ptLen tLStar tStar st q).map
        (fun x => (encAnswer enc x.1, stMap enc x.2)) =
      sessOracle SM' ΔSM E ptLen tLStar tStar (stMap enc st) q := by
  unfold sessOracle whileRunning
  change _ = if st.status = .running then _ else _
  split_ifs
  · rw [PMF.map_comp]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    rw [(sessStep_sim ΔSM E ptLen tStar h hn hs q ω).1, loseIfLeak_stMap]
  · simp only [oracleExit, PMF.pure_map]
    rfl

/-- Every call of the oracles of `SM` raises the level. -/
theorem sessOracle_level [DecidableEq H] (h : SM'.Sim SM enc Small N) {n : ℕ} (hn : n < N)
    {st : SessState S}
    (hs : simLevel Small n st) (tLStar : WithBot ℕ) (q : SessQuery CS) :
    ∀ x ∈ (sessOracle SM ΔSM E ptLen tLStar tStar st q).support, simLevel Small (n + 1) x.2 := by
  intro x hx
  unfold sessOracle whileRunning at hx
  split_ifs at hx
  · rw [PMF.support_map] at hx
    obtain ⟨ω, -, rfl⟩ := hx
    intro P
    rw [loseIfLeak_s]
    exact (sessStep_sim ΔSM E ptLen tStar h hn hs q ω).2 P
  · simp only [oracleExit, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact h.level_succ hs

omit [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR] in
/-- The initialisation of `SM'` is that of `SM` encoded, and its states are at level `0`. -/
theorem initOf_sim (h : SM'.Sim SM enc Small N) (k : K) (ca : CA) (b : Bool) :
    initOf SM' k ca b = (initOf SM k ca b).map (stMap enc) ∧
      ∀ st, initOf SM k ca b = some st → simLevel Small 0 st := by
  unfold initOf
  rw [h.initA, h.initB]
  cases hA : SM.initA k ca with
  | none => exact ⟨rfl, by simp⟩
  | some sA =>
    cases hB : SM.initB k with
    | none => exact ⟨rfl, by simp⟩
    | some sB =>
      refine ⟨?_, ?_⟩
      · simp only [Option.map_some, Option.bind_some]
        congr 1
        simp only [stMap, relabelState, initState, List.map_nil]
        congr 1
        funext P
        cases P <;> rfl
      · intro st hst
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hst
        subst hst
        intro P
        cases P
        · exact h.small_initA k ca sA hA
        · exact h.small_initB k sB hB

variable [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- **A simulation transfers the advantage.** If `SM'` simulates `SM` along `enc` with range
`N`, then for an attacker `A` with at most `q ≤ N` queries the advantage of `A` against `SM'` is
the advantage against `SM` of `A` with the states of its corruptions encoded by `enc`. -/
theorem SessionScheme.Sim.privAdvantage_eq [DecidableEq H] (h : SM'.Sim SM enc Small N)
    {A : SessAdversary S' CS} {q : ℕ} (hA : A.IsQueryBound q) (hq : q ≤ N)
    (tLStar : WithBot ℕ) :
    sessionPrivAdvantage SM' ΔSM E ptLen tLStar tStar A =
      sessionPrivAdvantage SM ΔSM E ptLen tLStar tStar (A.mapQueryAnswer id (encAnswer enc)) := by
  unfold sessionPrivAdvantage sessWinsOf
  congr 1
  refine congrArg _ (funext fun k => congrArg _ (funext fun ca =>
    congrArg _ (funext fun b => ?_)))
  obtain ⟨hi, hl⟩ := initOf_sim h k ca b
  rw [hi]
  cases hst : initOf SM k ca b with
  | none => rfl
  | some st =>
    dsimp only [Option.map_some]
    rw [← run_map_mapQueryAnswer_of_level (sessOracle SM ΔSM E ptLen tLStar tStar)
      (sessOracle SM' ΔSM E ptLen tLStar tStar) (encAnswer enc) (stMap enc) (simLevel Small) N
      (fun c s d hc hs => sessOracle_level ΔSM E ptLen tStar h hc hs tLStar d)
      (fun c s d hc hs => sessOracle_sim ΔSM E ptLen tStar h hc hs tLStar d)
      hA 0 st (hl st hst) (by omega), PMF.bind_map]
    rfl

end Sim

/-! ## The printed `req` of corruption -/

section Strict

variable {K CA CS CR S H : Type} [DecidableEq H]

/-- The bookkeeping that an attacker can keep: the variables of the game without the scheme
states, the messages of the records and the secret bit. -/
abbrev Book := SMState Unit Unit Bytes

/-- The bookkeeping of the variables of the game. -/
def eraseSt (st : SessState S) : Book :=
  relabelState (fun _ => ()) (fun _ => ()) (fun _ => false) st

/-- The bookkeeping of `init`. -/
def bookInit : Book where
  s _ := ()
  t _ := 0
  i _ := 0
  tL := ⊥
  trans := []
  chall := []
  comp := []
  sent _ := 0
  b := false
  status := .running

/-- The update of the bookkeeping that an attacker computes from its query `q` and the answer
`a`: a returned ciphertext is recorded as by `transmit-P` or `chall-P`, a returned message is
received at the record of `trans` (for `deliver-P`) or `comp` (for `inject-P`) found by the
game, and an answered corruption is booked; every other answer leaves the bookkeeping. -/
def trackerUpdate (hdr : Bytes → Option H) (ΔSM : ℕ) (τ : Book) (q : SessQuery CS)
    (a : Option (SessAnswer S)) : Book :=
  match q, a with
  | .transmit P _ _, some (.ciphertext c) => sendBook ΔSM P .norm () c τ
  | .chall P _ _ _, some (.ciphertext c) => sendBook ΔSM P .chall () c τ
  | .deliver P c, some _ =>
    match τ.trans.find? fun x => decide (x.P = P.other ∧ x.c = c) with
    | some x => receiveBook P x τ
    | none => τ
  | .inject P c, some _ =>
    match τ.comp.find? (corresponds hdr P c) with
    | some x => receiveBook P x τ
    | none => τ
  | .corr P, some _ => corrBook P τ
  | _, _ => τ

/-- **The attacker that refuses its own corruptions**: `A` with the bookkeeping kept by
`trackerUpdate`, which answers `corr-P` itself by `none` while a challenge of the peer of `P` is
in `chall`. -/
def strictTracker (SM : SessionScheme K CA CS CR S H) (ΔSM : ℕ) (A : SessAdversary S CS) :
    SessAdversary S CS :=
  selfRefuse (fun τ q => strictRefuses τ q) (trackerUpdate SM.hdr ΔSM) none A bookInit

/-- The bookkeeping after one call is the update that the attacker computes from its query and
the answer. -/
theorem erase_sessStep (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen tStar : ℕ)
    (q : SessQuery CS) (ω : CS × CR) (st : SessState S) :
    eraseSt (sessStep SM ΔSM E ptLen tStar q ω st).2 =
      trackerUpdate SM.hdr ΔSM (eraseSt st) q (sessStep SM ΔSM E ptLen tStar q ω st).1 := by
  cases q with
  | transmit P m r =>
    dsimp only [sessStep, sendStep]
    cases hs : SM.send P (st.s P) m ω.1 with
    | none => rfl
    | some y =>
      obtain ⟨s', c⟩ := y
      dsimp only [trackerUpdate]
      exact (sendBook_relabel (fun _ : S => ()) (fun _ : Bytes => ()) (fun _ => false)
        ΔSM P .norm m c st).symm
  | chall P m₀ m₁ r =>
    dsimp only [sessStep, challStep]
    by_cases hc : safeCh ΔSM (epMgmt ΔSM P .good st) P = true ∧ m₀.size = ptLen ∧
      m₁.size = ptLen ∧ (epMgmt ΔSM P .good st).t P = tStar
    · rw [ite_eq_left hc]
      dsimp only [sendStep]
      cases hs : SM.send P (st.s P) (if st.b then m₁ else m₀) ω.1 with
      | none => rfl
      | some y =>
        obtain ⟨s', c⟩ := y
        dsimp only [trackerUpdate]
        exact (sendBook_relabel (fun _ : S => ()) (fun _ : Bytes => ()) (fun _ => false)
          ΔSM P .chall _ c st).symm
    · rw [ite_eq_right hc]
      rfl
  | deliver P c =>
    dsimp only [sessStep, deliverStep]
    cases hf : st.trans.find? (fun x => decide (x.P = P.other ∧ x.c = c)) with
    | none => rfl
    | some x =>
      dsimp only
      by_cases hh : held E P st x = true
      · rw [ite_eq_left hh]
        cases hr : SM.rcv P (st.s P) c ω.2 with
        | none => rfl
        | some y =>
          obtain ⟨s', m'⟩ := y
          have hf' : (eraseSt st).trans.find? (fun x => decide (x.P = P.other ∧ x.c = c)) =
              some (relabelRec (fun _ => ()) x) := by
            change (st.trans.map _).find? _ = _
            rw [List.find?_map]
            exact congrArg (Option.map _) hf
          dsimp only [trackerUpdate]
          rw [hf']
          exact (receiveBook_relabel (fun _ : S => ()) (fun _ : Bytes => ()) (fun _ => false)
            P x st).symm
      · rw [ite_eq_right hh]
        rfl
  | inject P c =>
    dsimp only [sessStep, injectStep]
    by_cases hq : injectReq ΔSM P c st = true
    · rw [ite_eq_left hq]
      cases hf : st.comp.find? (corresponds SM.hdr P c) with
      | none => rfl
      | some x =>
        dsimp only
        by_cases hh : held E P st x = true
        · rw [ite_eq_left hh]
          cases hr : SM.rcv P (st.s P) c ω.2 with
          | none => rfl
          | some y =>
            obtain ⟨s', m'⟩ := y
            have hf' : (eraseSt st).comp.find? (corresponds SM.hdr P c) =
                some (relabelRec (fun _ => ()) x) := by
              change (st.comp.map _).find? _ = _
              rw [List.find?_map]
              exact congrArg (Option.map _) hf
            dsimp only [trackerUpdate]
            rw [hf']
            exact (receiveBook_relabel (fun _ : S => ()) (fun _ : Bytes => ()) (fun _ => false)
              P x st).symm
        · rw [ite_eq_right hh]
          rfl
    · rw [ite_eq_right hq]
      rfl
  | corr P =>
    dsimp only [sessStep, corrStep]
    split_ifs
    · rfl
    · exact (corrBook_relabel (fun _ : S => ()) (fun _ : Bytes => ()) (fun _ => false)
        P st).symm

/-- The bookkeeping of every initial state is `bookInit`. -/
theorem eraseSt_initState (sA sB : S) (b : Bool) : eraseSt (initState sA sB b) = bookInit := by
  simp only [eraseSt, relabelState, initState, bookInit, List.map_nil]

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR]

/-- After a call that leaves the game running, the tracker is the bookkeeping of the game. -/
theorem sessOracle_tracker (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (τ : Book) (st : SessState S)
    (hrel : st.status = .running → τ = eraseSt st) (q : SessQuery CS) :
    ∀ x ∈ (sessOracle SM ΔSM E ptLen tLStar tStar st q).support,
      x.2.status = .running → trackerUpdate SM.hdr ΔSM τ q x.1 = eraseSt x.2 := by
  intro x hx hrun
  unfold sessOracle whileRunning at hx
  split_ifs at hx with hst
  · rw [PMF.support_map] at hx
    obtain ⟨ω, -, rfl⟩ := hx
    rw [hrel hst]
    grind [loseIfLeak_eq_of_running, erase_sessStep]
  · simp only [oracleExit, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact absurd hrun hst

/-- The printed refusal of the game and that of the tracker agree while the game runs; after it,
the oracles answer `none` and keep the state. -/
theorem strictRefuses_agree (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (τ : Book) (st : SessState S)
    (hrel : st.status = .running → τ = eraseSt st) (q : SessQuery CS) :
    strictRefuses st q = strictRefuses τ q ∨
      sessOracle SM ΔSM E ptLen tLStar tStar st q = PMF.pure (none, st) := by
  by_cases hst : st.status = .running
  · left
    rw [hrel hst]
    cases q with
    | corr P =>
      simp only [strictRefuses, eraseSt, relabelState, List.any_map, Function.comp_def]
      rfl
    | _ => rfl
  · right
    unfold sessOracle whileRunning
    rw [ite_eq_right hst]
    rfl

variable [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- **The printed `req` of corruption from L5.** The advantage of `A` in the game with the
printed `req P' ∉ chall` of `corr-P` is the advantage in the game with L5 of `strictTracker A`,
the attacker that refuses its own corruptions while a challenge of the peer is in `chall`. -/
theorem sessionPrivAdvantageStrict_eq (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (A : SessAdversary S CS) :
    sessionPrivAdvantageStrict SM ΔSM E ptLen tLStar tStar A =
      sessionPrivAdvantage SM ΔSM E ptLen tLStar tStar (strictTracker SM ΔSM A) := by
  unfold sessionPrivAdvantageStrict sessionPrivAdvantage sessWinsOf
  congr 1
  refine congrArg _ (funext fun k => congrArg _ (funext fun ca =>
    congrArg _ (funext fun b => ?_)))
  cases hst : initOf SM k ca b with
  | none => rfl
  | some st =>
    dsimp only
    have hinit : eraseSt st = bookInit := by
      unfold initOf at hst
      cases hA : SM.initA k ca <;> cases hB : SM.initB k <;>
        simp only [hA, hB, Option.bind_some, Option.bind_none, Option.map_some,
          Option.map_none, Option.some.injEq, reduceCtorEq] at hst
      subst hst
      exact eraseSt_initState _ _ b
    have hrun := run_selfRefuse (sessOracle SM ΔSM E ptLen tLStar tStar)
      (fun st q => strictRefuses st q) (fun τ q => strictRefuses τ q)
      (trackerUpdate SM.hdr ΔSM) none (fun τ st => st.status = .running → τ = eraseSt st)
      (fun τ st q hrel => strictRefuses_agree SM ΔSM E ptLen tLStar tStar τ st hrel q)
      (fun τ st q hrel x hx hx2 =>
        sessOracle_tracker SM ΔSM E ptLen tLStar tStar τ st hrel q x hx hx2)
      A bookInit st (fun _ => hinit.symm)
    exact congrArg (fun p => p.bind fun x => gameOutcome x.2.status x.2.b x.1) hrun

omit [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR] [Fintype K] [Nonempty K] [Fintype CA]
  [Nonempty CA] in
/-- The attacker that refuses its own corruptions makes at most the queries of `A`, so that
`sessionPrivAdvantageStrict_eq` carries a bound at the attackers of at most `q` queries. -/
theorem strictTracker_isQueryBound (SM : SessionScheme K CA CS CR S H) (ΔSM : ℕ) {q : ℕ}
    {A : SessAdversary S CS} (hA : A.IsQueryBound q) :
    (strictTracker SM ΔSM A).IsQueryBound q :=
  isQueryBound_selfRefuse _ _ _ hA _

end Strict

/-! ## Averaging over the announced pair -/

/-- The advantage of a mixture of games is at most the average of their advantages. -/
theorem indAdvantage_bind_le {α : Type} (μ : PMF α) (f : α → PMF Bool) :
    indAdvantage (μ.bind f) ≤ ∑' a, μ a * indAdvantage (f a) := by
  unfold indAdvantage Advantage
  simp only [prTrue_liftPMF, PMF.bind_apply]
  generalize prTrue (SPComp.sample Bool) Heap.empty = c
  have hc : ∑' a, μ a * c = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsum : ∑' a, μ a * (2 * ((f a true - c) ⊔ (c - f a true))) =
      2 * ∑' a, μ a * ((f a true - c) ⊔ (c - f a true)) := by
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext a
    ring
  rw [hsum]
  gcongr
  apply sup_le
  · rw [tsub_le_iff_right]
    calc ∑' a, μ a * f a true
        ≤ ∑' a, (μ a * ((f a true - c) ⊔ (c - f a true)) + μ a * c) :=
          tsum_le_tsum fun a => by
            rw [← mul_add]
            gcongr
            exact le_tsub_add.trans (by gcongr; exact le_sup_left)
      _ = _ := by rw [tsum_add, hc]
  · rw [tsub_le_iff_right]
    calc c = ∑' a, μ a * c := hc.symm
      _ ≤ ∑' a, (μ a * ((f a true - c) ⊔ (c - f a true)) + μ a * f a true) :=
          tsum_le_tsum fun a => by
            rw [← mul_add]
            gcongr
            exact le_tsub_add.trans (by gcongr; exact le_sup_right)
      _ = _ := by rw [tsum_add]

/-- An attacker of the privacy game of §3.3 that draws its arguments `(t*_L, t*)` of `init`,
with `t* ≥ t*_L + Δ_SM`, then plays. -/
structure SessPrivAdversary (ΔSM : ℕ) (S CS : Type) where
  /-- The arguments `(t*_L, t*)` of `init`. -/
  initArgs : PMF (WithBot ℕ × ℕ)
  /-- The requirement `t* ≥ t*_L + Δ_SM` on the arguments. -/
  initArgs_le : ∀ a ∈ initArgs.support, a.1 + (ΔSM : WithBot ℕ) ≤ (a.2 : WithBot ℕ)
  /-- The oracle calls and the guess, given `(t*_L, t*)`. -/
  play : WithBot ℕ → ℕ → SessAdversary S CS

section Announced

variable {K CA CS CR S H : Type} [DecidableEq H] [Fintype CS] [Nonempty CS] [Fintype CR]
  [Nonempty CR] [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- The privacy advantage of an attacker that draws `(t*_L, t*)`. -/
noncomputable def sessAnnouncedAdvantage (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (A : SessPrivAdversary ΔSM S CS) : ℝ≥0∞ :=
  indAdvantage <| A.initArgs.bind fun a =>
    sessWinsOf (initOf SM) (sessOracle SM ΔSM E ptLen a.1 a.2) (A.play a.1 a.2)

/-- **Averaging over the announced pair.** The advantage of an attacker that draws `(t*_L, t*)`
is at most the average over the drawn pairs of the advantages at fixed pairs. -/
theorem sessAnnouncedAdvantage_le_tsum (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen : ℕ)
    (A : SessPrivAdversary ΔSM S CS) :
    sessAnnouncedAdvantage SM ΔSM E ptLen A ≤
      ∑' a, A.initArgs a * sessionPrivAdvantage SM ΔSM E ptLen a.1 a.2 (A.play a.1 a.2) :=
  indAdvantage_bind_le _ _

end Announced

end CatCrypt.Crypto.Messaging.ACD19.Session
