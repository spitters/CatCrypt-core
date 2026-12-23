/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.SignedDHDDH

/-!
# Signed Diffie–Hellman: forgery events

A session in slot `k` that accepts verifies a signature of its peer on a message
`verifiedMsg`; a session signs the message `signedMsg` recorded by its state.
`signedBy g j μ` holds when some session of party `j` in state `g` has signed `μ`.

`reasonJ j` records, along a run, the first of two events for party `j`: a session
with peer `j` accepts while `j` is uncorrupted on a message that `j` has not
signed (`FReason.forged μ σ`, with the received signature `σ`), or `j` is
corrupted (`FReason.corrupted`). The invariant `ForgeInv` shows that at the end of
every run, an accepted session with an uncorrupted peer `j` on a message that `j`
never signed implies the reason `forged`. In a reachable fresh state in which no
pair of slots matches around the tested session (`pairE`), the tested session is
such a session for its peer (`unsignedAccept_of_fresh`).

## Main definitions

* `signedMsg`, `verifiedMsg`, `signedBy`, `unsignedAccept`
* `FReason`, `reasonJ`, `ForgeInv`

## Main results

* `session_after` — how a session record changes in one transition
* `signedBy_step` — signed messages are never lost
* `forgeInv_step` — the invariant is preserved
* `unsignedAccept_of_fresh` — a fresh state without matching slots has an
  accepted session on a message its peer never signed
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

variable {Pty : Type} [DecidableEq Pty] {cg : CyclicGroupDef} {PK SK Sig : Type}
  [Inhabited Sig] {S : PSigScheme (SigMsg Pty cg.G) PK SK Sig}

local notation "SP" => sdhProtocol cg S

/-- The message signed by a session, as recorded by its state. -/
def signedMsg (s : Session SP) : Option (SigMsg Pty cg.G) :=
  match s.role, (s.st : St cg.G) with
  | .resp, .respWait3 X Y => some (.resp, X, Y, s.peer)
  | .resp, .respDone X Y => some (.resp, X, Y, s.peer)
  | .init, .initDone X Y => some (.init, X, Y, s.peer)
  | _, _ => none

/-- The message whose signature an accepted session verified under its peer's key. -/
def verifiedMsg (s : Session SP) : Option (SigMsg Pty cg.G) :=
  match s.role, (s.st : St cg.G) with
  | .init, .initDone X Y => some (.resp, X, Y, s.owner)
  | .resp, .respDone X Y => some (.init, X, Y, s.owner)
  | _, _ => none

/-- Some session of party `j` signed `μ`. -/
def signedBy (g : GState SP) (j : Pty) (μ : SigMsg Pty cg.G) : Prop :=
  ∃ idx : ℕ, ∃ s : Session SP, g.sessions[idx]? = some s ∧ s.owner = j ∧ signedMsg s = some μ

/-- An accepted session with peer `j`, uncorrupted when it accepted, verified a
message that `j` did not sign. -/
def unsignedAccept (g : GState SP) (j : Pty) : Prop :=
  ∃ idx : ℕ, ∃ s : Session SP, ∃ μ, g.sessions[idx]? = some s ∧ s.status.sid?.isSome = true ∧
    s.peerCorrupt = false ∧
    s.peer = j ∧ verifiedMsg s = some μ ∧ ¬ signedBy g j μ

/-- The first event for a party: a forgery on `μ` with signature `σ`, or corruption. -/
inductive FReason (Pty G Sig : Type) where
  | forged (μ : SigMsg Pty G) (σ : Sig)
  | corrupted

/-- The signature carried by a message. -/
def sigOf : Msg cg.G Sig → Sig
  | .m1 _ => default
  | .m2 _ σ => σ
  | .m3 σ => σ

open Classical in
/-- The forgery event for party `j` on the transition from `g` to `g'` on
`send k m`: the session in slot `k` was running and accepted, its peer is `j`,
`j` is uncorrupted, and `j` did not sign the verified message. -/
noncomputable def forgeryAt (j : Pty) (g : GState SP) (k : ℕ) (m : Msg cg.G Sig)
    (g' : GState SP) : Option (FReason Pty cg.G Sig) :=
  match g.sessions[k]?, g'.sessions[k]? with
  | some s, some s' =>
    match verifiedMsg s' with
    | some μ =>
      if s.status.isRunning = true ∧ s'.status.sid?.isSome = true ∧ s.peer = j ∧
          g.corrupted j = false ∧ ¬ signedBy g j μ then some (.forged μ (sigOf m))
      else none
    | none => none
  | _, _ => none

/-- The reason for party `j` on a transition. -/
noncomputable def reasonJ (j : Pty) (g : GState SP) :
    Query SP → Reply SP → GState SP → Option (FReason Pty cg.G Sig)
  | .corrupt p, _, _ => if p = j then some .corrupted else none
  | .send k m, _, g' => forgeryAt j g k m g'
  | _, _, _ => none

/-! ## Session records across a transition -/

omit [DecidableEq Pty] in
theorem getElem?_append_some {α : Type} {l : List α} {x a : α} {j : ℕ}
    (h : (l ++ [x])[j]? = some a) : l[j]? = some a ∨ (l[j]? = none ∧ a = x) := by
  by_cases hj : j < l.length
  · left; rwa [List.getElem?_append_left hj] at h
  · right
    rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
    split_ifs at h
    · exact ⟨List.getElem?_eq_none (by omega), (Option.some.inj h).symm⟩

/-- A session record after a transition is the record before it, its revealed copy
(for an accepted session), its stepped copy (for a running session that received a
message), or a new running session. -/
theorem session_after (e : Env cg S) (g : GState SP) (d : Query SP) (σ' : Option Sig)
    (idx : ℕ) (s₁ : Session SP) (h : (stepResult e g d σ').2.sessions[idx]? = some s₁) :
    g.sessions[idx]? = some s₁ ∨
    (∃ s₀ sid, g.sessions[idx]? = some s₀ ∧ s₀.status = .accepted sid ∧
      s₁ = { s₀ with revealed := true }) ∨
    (∃ s₀ m, g.sessions[idx]? = some s₀ ∧ s₀.status.isRunning = true ∧ d = .send idx m ∧
      s₁ = { s₀ with
        st := (stepOut cg S (e.pk s₀.peer) (e.sh idx) s₀.role s₀.owner s₀.st m σ').1,
        status := (stepOut cg S (e.pk s₀.peer) (e.sh idx) s₀.role s₀.owner s₀.st m σ').2.2,
        peerCorrupt := g.corrupted s₀.peer }) ∨
    (g.sessions[idx]? = none ∧ s₁.status = .running ∧ signedMsg s₁ = none ∧
      verifiedMsg s₁ = none) := by
  cases d with
  | newSession o p r =>
    simp only [stepResult, newFin] at h
    split_ifs at h
    · rcases getElem?_append_some h with h' | ⟨h', rfl⟩
      · exact Or.inl h'
      · refine Or.inr (Or.inr (Or.inr ⟨h', rfl, ?_, ?_⟩)) <;> cases r <;> rfl
    · exact Or.inl h
  | send k m =>
    simp only [stepResult, sendFin] at h
    cases hk : g.sessions[k]? with
    | none => simp only [hk] at h; exact Or.inl h
    | some s₀ =>
      simp only [hk] at h
      split_ifs at h with hr
      · rcases getElem?_set_some h with ⟨rfl, rfl, -⟩ | ⟨-, h'⟩
        · exact Or.inr (Or.inr (Or.inl ⟨s₀, m, hk, hr, rfl, rfl⟩))
        · exact Or.inl h'
      · exact Or.inl h
  | reveal k =>
    simp only [stepResult, revealFin] at h
    cases hk : g.sessions[k]? with
    | none => simp only [hk] at h; exact Or.inl h
    | some s₀ =>
      simp only [hk] at h
      cases hs : s₀.status with
      | accepted sid =>
        simp only [hs] at h
        rcases getElem?_set_some h with ⟨rfl, rfl, -⟩ | ⟨-, h'⟩
        · exact Or.inr (Or.inl ⟨s₀, sid, hk, hs, by rw [hs]⟩)
        · exact Or.inl h'
      | running => simp only [hs] at h; exact Or.inl h
      | rejected => simp only [hs] at h; exact Or.inl h
  | corrupt p => exact Or.inl h
  | test k =>
    simp only [stepResult, testFin] at h
    split at h
    · split at h <;> exact Or.inl h
    · exact Or.inl h

/-- A session record present before a transition is present after it. -/
theorem session_before (e : Env cg S) (g : GState SP) (d : Query SP) (σ' : Option Sig)
    (idx : ℕ) (s₀ : Session SP) (h : g.sessions[idx]? = some s₀) :
    ∃ s₁, (stepResult e g d σ').2.sessions[idx]? = some s₁ := by
  have hl : idx < g.sessions.length := (List.getElem?_eq_some_iff.mp h).1
  have hlen : idx < (stepResult e g d σ').2.sessions.length := by
    have : g.sessions.length ≤ (stepResult e g d σ').2.sessions.length := by
      cases d with
      | newSession o p r =>
        simp only [stepResult, newFin]; split_ifs <;> simp
      | send k m =>
        simp only [stepResult, sendFin]
        cases g.sessions[k]? with
        | none => exact le_rfl
        | some s => simp only; split_ifs <;> simp
      | reveal k =>
        simp only [stepResult, revealFin]
        cases g.sessions[k]? with
        | none => exact le_rfl
        | some s => simp only; split <;> simp
      | corrupt p => exact le_rfl
      | test k =>
        simp only [stepResult, testFin]
        split
        · split <;> exact le_rfl
        · exact le_rfl
    omega
  exact ⟨_, List.getElem?_eq_getElem hlen⟩

omit [DecidableEq Pty] in
theorem signedMsg_reveal (s : Session SP) : signedMsg (S := S) { s with revealed := true } =
    signedMsg s := rfl

omit [DecidableEq Pty] in
theorem verifiedMsg_reveal (s : Session SP) : verifiedMsg (S := S) { s with revealed := true } =
    verifiedMsg s := rfl

omit [DecidableEq Pty] in
/-- Stepping a running reachable session keeps its signed message, if it had one. -/
theorem signedMsg_stepOut (sh : ℕ → cg.G) (e : Env cg S) (k : ℕ) (s : Session SP)
    (hs : SessOK sh k s) (hr : s.status.isRunning = true) (m : Msg cg.G Sig)
    (σ' : Option Sig) (c : Bool) (μ : SigMsg Pty cg.G) (hμ : signedMsg s = some μ) :
    signedMsg (S := S)
      { s with st := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').1,
               status := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').2.2,
               peerCorrupt := c } = some μ := by
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  obtain ⟨-, hst⟩ := hs
  cases status with
  | accepted sid => simp [Status.isRunning] at hr
  | rejected => simp [Status.isRunning] at hr
  | running =>
    cases role <;> cases st <;> simp [signedMsg, Status.sid?] at hμ hst <;>
      cases m <;> simp_all [stepOut, signedMsg] <;> split_ifs <;> simp_all

/-- Signed messages are never lost along a transition. -/
theorem signedBy_step (e : Env cg S) (g : GState SP) (hg : Reach e.sh g) (d : Query SP)
    (σ' : Option Sig) (j : Pty) (μ : SigMsg Pty cg.G) (h : signedBy g j μ) :
    signedBy (stepResult e g d σ').2 j μ := by
  obtain ⟨idx, s₀, h₀, hown, hμ⟩ := h
  obtain ⟨s₁, h₁⟩ := session_before e g d σ' idx s₀ h₀
  refine ⟨idx, s₁, h₁, ?_⟩
  rcases session_after e g d σ' idx s₁ h₁ with h' | ⟨s₂, sid, h', -, rfl⟩ |
      ⟨s₂, m, h', hr, -, rfl⟩ | ⟨h', -⟩
  · rw [h₀] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨hown, hμ⟩
  · rw [h₀] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨hown, hμ⟩
  · rw [h₀] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨hown, signedMsg_stepOut e.sh e idx s₀ (hg idx s₀ h₀) hr m σ' _ μ hμ⟩
  · rw [h₀] at h'
    exact absurd h' (by simp)

theorem stepResult_corrupted (e : Env cg S) (g : GState SP) (d : Query SP) (σ' : Option Sig) :
    (stepResult e g d σ').2.corrupted =
      match d with
      | .corrupt p => Function.update g.corrupted p true
      | _ => g.corrupted := by
  cases d with
  | newSession o p r => simp only [stepResult, newFin]; split_ifs <;> rfl
  | send k m =>
    simp only [stepResult, sendFin]
    cases g.sessions[k]? with
    | none => rfl
    | some s => simp only; split_ifs <;> rfl
  | reveal k =>
    simp only [stepResult, revealFin]
    cases g.sessions[k]? with
    | none => rfl
    | some s => simp only; split <;> rfl
  | corrupt p => rfl
  | test k =>
    simp only [stepResult, testFin]
    split
    · split <;> rfl
    · rfl

/-- The invariant for party `j`: reachability; without a reason `j` is uncorrupted;
the reason `corrupted` means `j` is corrupted; an accepted session with
uncorrupted peer `j` on a message `j` never signed means the reason `forged`. -/
def ForgeInv (e : Env cg S) (j : Pty) (s : GState SP × Option (FReason Pty cg.G Sig)) : Prop :=
  Reach e.sh s.1 ∧ (s.2 = none → s.1.corrupted j = false) ∧
    (s.2 = some .corrupted → s.1.corrupted j = true) ∧
    (unsignedAccept s.1 j → ∃ μ σ, s.2 = some (.forged μ σ))

theorem forgeInv_init (e : Env cg S) (j : Pty) : ForgeInv e j (GState.init SP, none) := by
  refine ⟨reach_init e.sh, fun _ => rfl, fun h => absurd h (by simp), ?_⟩
  rintro ⟨idx, s, μ, h, -⟩
  simp [GState.init] at h

open Classical in
/-- `ForgeInv` is preserved by every transition with the reason `reasonJ j`. -/
theorem forgeInv_step (e : Env cg S) (j : Pty) (g : GState SP)
    (o : Option (FReason Pty cg.G Sig)) (hinv : ForgeInv e j (g, o)) (d : Query SP)
    (σ' : Option Sig) :
    ForgeInv e j ((stepResult e g d σ').2,
      o.or (reasonJ j g d (stepResult e g d σ').1 (stepResult e g d σ').2)) := by
  obtain ⟨hR, hN, hC, hU⟩ := hinv
  set x := stepResult e g d σ' with hx
  have hcorr := stepResult_corrupted e g d σ'
  refine ⟨(reach_stepResult e g hR d σ').1, ?_, ?_, ?_⟩
  · intro h
    have ho : o = none := by cases o <;> simp_all
    rw [ho, Option.none_or] at h
    cases d with
    | corrupt p =>
      simp only [reasonJ] at h
      split_ifs at h with hp
      rw [← hx] at hcorr
      simp only at hcorr
      rw [hcorr, Function.update_of_ne (Ne.symm hp)]
      exact hN ho
    | _ =>
      rw [← hx] at hcorr
      simp only at hcorr
      rw [hcorr]
      exact hN ho
  · intro h
    cases o with
    | some c =>
      simp only [Option.some_or] at h
      rw [h] at hC
      have := hC rfl
      cases d with
      | corrupt p =>
        rw [← hx] at hcorr; simp only at hcorr; rw [hcorr]
        by_cases hp : j = p
        · subst hp; simp
        · rw [Function.update_of_ne hp]; exact this
      | _ => rw [← hx] at hcorr; simp only at hcorr; rw [hcorr]; exact this
    | none =>
      simp only [Option.none_or] at h
      cases d with
      | corrupt p =>
        simp only [reasonJ] at h
        split_ifs at h with hp
        subst hp
        rw [← hx] at hcorr; simp only at hcorr; rw [hcorr]; simp
      | send k m =>
        simp only [reasonJ, forgeryAt] at h
        split at h
        · split at h
          · split_ifs at h <;> exact absurd h (by simp)
          · exact absurd h (by simp)
        · exact absurd h (by simp)
      | newSession => simp [reasonJ] at h
      | reveal => simp [reasonJ] at h
      | test => simp [reasonJ] at h
  · rintro ⟨idx, s₁, μ, h₁, hacc, hpc, hpeer, hver, hns⟩
    have hns₀ : ¬ signedBy g j μ := fun h => hns (signedBy_step e g hR d σ' j μ h)
    have old : ∀ s₀ : Session SP, g.sessions[idx]? = some s₀ → s₀.status.sid?.isSome = true →
        s₀.peerCorrupt = false → s₀.peer = j → verifiedMsg s₀ = some μ →
        ∃ μ' σ, o.or (reasonJ j g d x.1 x.2) = some (.forged μ' σ) := by
      intro s₀ h₀ ha hp hpe hv
      obtain ⟨μ', σ, ho⟩ := hU ⟨idx, s₀, μ, h₀, ha, hp, hpe, hv, hns₀⟩
      simp only at ho
      exact ⟨μ', σ, by rw [ho, Option.some_or]⟩
    rcases session_after e g d σ' idx s₁ h₁ with h' | ⟨s₀, sid, h', hs₀, rfl⟩ |
        ⟨s₀, m, h', hr, rfl, rfl⟩ | ⟨-, -, -, hv⟩
    · exact old s₁ h' hacc hpc hpeer hver
    · exact old s₀ h' (by rw [hs₀]; rfl) hpc hpeer (by rw [← hver]; rfl)
    · -- the session in slot `idx` accepted on this transition
      cases o with
      | some c =>
        cases c with
        | forged μ' σ => exact ⟨μ', σ, rfl⟩
        | corrupted =>
          have := hC rfl
          simp only at hpc hpeer
          rw [hpeer, this] at hpc
          exact absurd hpc (by simp)
      | none =>
        refine ⟨μ, sigOf m, ?_⟩
        simp only [Option.none_or, reasonJ, forgeryAt]
        rw [h', h₁]
        simp only at hver ⊢
        rw [hver]
        simp only at hacc hpc hpeer
        dsimp only
        have hcj : g.corrupted j = false := hpeer ▸ hpc
        rw [ite_eq_left (And.intro hr (And.intro hacc (And.intro hpeer (And.intro hcj hns₀))))]
    · rw [hv] at hver
      exact absurd hver (by simp)

/-- The peer of the tested session. -/
def peerOfTested (g : GState SP) : Option Pty :=
  match g.tested with
  | some k => (g.sessions[k]?).map Session.peer
  | none => none

omit [DecidableEq Pty] in
/-- In a reachable fresh state in which no pair of slots matches around the tested
session, the tested session accepted on a message its peer never signed. -/
theorem unsignedAccept_of_fresh (sh : ℕ → cg.G) (mode : FreshMode) (g : GState SP)
    (hR : Reach sh g) (hf : fresh mode g = true) (hE : ∀ i r, ¬ pairE i r g) :
    ∃ j, peerOfTested g = some j ∧ unsignedAccept g j := by
  obtain ⟨k, s, sid, hk, hs, hsid, -, hpc, -⟩ := fresh_unrevealed mode g hf
  refine ⟨s.peer, by simp [peerOfTested, hk, hs], ?_⟩
  obtain ⟨-, hok⟩ := hR k s hs
  have hacc : s.status.sid?.isSome = true := by rw [hsid]; rfl
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  subst hsid
  cases role <;> cases st <;> simp [Status.sid?] at hok
  case init.initDone X Y =>
    refine ⟨k, _, _, hs, hacc, hpc, rfl, rfl, ?_⟩
    rintro ⟨idx, s', hs', hown, hμ⟩
    obtain ⟨o', p', role', st', status', rv', pc'⟩ := s'
    cases role' <;> cases st' <;> simp [signedMsg] at hμ
    all_goals
      obtain ⟨rfl, rfl, -⟩ := hμ
      first
      | exact hE k idx ⟨_, _, _, _, hs, hs', rfl, rfl, rfl, Or.inl rfl, Or.inl hk⟩
      | exact hE k idx ⟨_, _, _, _, hs, hs', rfl, rfl, rfl, Or.inr rfl, Or.inl hk⟩
  case resp.respDone X Y =>
    refine ⟨k, _, _, hs, hacc, hpc, rfl, rfl, ?_⟩
    rintro ⟨idx, s', hs', hown, hμ⟩
    obtain ⟨o', p', role', st', status', rv', pc'⟩ := s'
    cases role' <;> cases st' <;> simp [signedMsg] at hμ
    obtain ⟨rfl, rfl, -⟩ := hμ
    exact hE idx k ⟨_, _, _, _, hs', hs, rfl, rfl, rfl, Or.inr rfl, Or.inr hk⟩

theorem toOuterMeasure_mono_support {α : Type} (p : PMF α) (A B : Set α)
    (h : ∀ x ∈ p.support, x ∈ A → x ∈ B) : p.toOuterMeasure A ≤ p.toOuterMeasure B := by
  rw [← PMF.toOuterMeasure_apply_inter_support p A]
  exact MeasureTheory.measure_mono fun x hx => h x hx.2 hx.1

/-- On every outcome of a run with the reason of party `j`, `ForgeInv` holds. -/
theorem run_forgeInv (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig) (j : Pty)
    (A : OracleAdv (Query SP) (Reply SP) Bool) :
    ∀ x ∈ (OracleAdv.run (OracleAdv.withReason (sdhOracle e sgn) (reasonJ j)) A
      (GState.init SP, none)).support, ForgeInv e j x.2 := by
  refine OracleAdv.run_support_inv _ (ForgeInv e j) ?_ A _ (forgeInv_init e j)
  intro s d y hs hy
  simp only [OracleAdv.withReason, PMF.support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨σ', rfl⟩ := sdhOracle_support e sgn s.1 d z hz
  exact forgeInv_step e j s.1 s.2 hs d σ'

/-- **The forgery event for party `j`.** The probability that the final state is
fresh, has no pair of matching slots, and has a tested session with peer `j` is at
most the probability that the run with the reason of `j` ends with `forged`. -/
theorem run_fresh_unmatched_le (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig)
    (j : Pty) (mode : FreshMode) (A : OracleAdv (Query SP) (Reply SP) Bool) :
    (OracleAdv.run (sdhOracle e sgn) A (GState.init SP)).toOuterMeasure
        {x | fresh mode x.2 = true ∧ (∀ i r, ¬ pairE i r x.2) ∧ peerOfTested x.2 = some j} ≤
      (OracleAdv.run (OracleAdv.withReason (sdhOracle e sgn) (reasonJ j)) A
        (GState.init SP, none)).toOuterMeasure
        {x | ∃ μ σ, x.2.2 = some (.forged μ σ)} := by
  rw [← OracleAdv.run_withReason_map (sdhOracle e sgn) (reasonJ j) A (GState.init SP, none),
    PMF.toOuterMeasure_map_apply]
  refine toOuterMeasure_mono_support _ _ _ fun x hx hA => ?_
  obtain ⟨hR, -, -, hU⟩ := run_forgeInv e sgn j A x hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_snd] at hA
  obtain ⟨hf, hE, hj⟩ := hA
  obtain ⟨j', hj', hUj⟩ := unsignedAccept_of_fresh e.sh mode x.2.1 hR hf hE
  rw [hj] at hj'
  obtain rfl := Option.some.inj hj'
  exact hU hUj

end CatCrypt.Crypto.AKE.SignedDH
