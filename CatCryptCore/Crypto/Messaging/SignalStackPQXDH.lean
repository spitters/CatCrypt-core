/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackUC
public import CatCryptCore.Crypto.AKE.PQXDHSquareGDH
public import CatCryptCore.Crypto.Messaging.SignalStackShared

/-!
# The PQXDH Signal stack realizes the view functionality `F_SC`

The PQXDH key exchange `pqxdhReal P G` followed by the key layer `keyLayer realV` realizes the
functionality `F_SC realV idealV` of `SignalStackUC.lean`, which answers each `getKey` with a view
and has no event for sending or receiving. Its bound `pqxdhStackBound` contains the probability
that a key is read twice, which is `1` when both partners of an unexposed session always read
their key. The proof is the instance of the
KE-then-channel composition `stack_realizes_FSC_of` at the PQXDH square
`pqxdh_realizesSim_gapDH` of `PQXDHSquareGDH.lean`: the PQXDH simulator `simProt P G` is a
forwarding simulator for the data `pqFwd`, and the simulator over `F_SC` is
`chanSim (simProt P G) pqFwd`.

With one transcript per context, the PQXDH key exchange behind the sharing layer
`shareLayer realV` of `SignalStackShared.lean` realizes `F_SC₁ realV idealV` behind the same
simulator, with the bound `pqxdhStackBound₁`, which has no term for a second read of a key. The
proof is `shareStack_realizes_FSC₁_of` at the PQXDH square, with the static forwarding invariant
`pqInv` of the PQXDH simulator: the invariant `x3dhInvSt` of the X3DH simulator at the state of
`F_AKE` in its copy.

The time certificate of the simulator is in `SignalStackPQXDHTimed.lean`.

## Main results

* `pqPhase`, `pqFwd`: the forwarding data of the PQXDH simulator.
* `pqSimStart_noHon`: the `start` step of the PQXDH simulator outputs nothing on the honest port.
* `simProt_isFwd`: the PQXDH simulator is a forwarding simulator for `pqFwd`.
* `pqxdhStackBound`, `pqxdh_stack_realizes_FSC`: the bound and the realization of `F_SC`.
* `pqInv`, `pqSimProtK_staticFwd`, `pqSimProt_staticFwd`: the static forwarding invariant of the
  PQXDH simulator.
* `pqxdhStackBound₁`, `pqxdh_stack_realizes_FSC₁`: the bound and the realization of `F_SC₁`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackPQXDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.AKE.PQXDHSquare
open CatCrypt.Crypto.AKE.PQXDHSquareGDH (gdhBoundP pqxdh_realizesSim_gapDH)
open CatCrypt.Crypto.KEM.Games (Scheme)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open PubView (eqView)
open scoped ENNReal

section Fwd

variable {S W K PK SK SS C : Type}

/-- The stored adversary output of a phase of the PQXDH simulator: none in the phase `fwd`. -/
def pqPhase : Phase S W K PK C → Option (POut S W K PK C)
  | .fwd => none
  | .out r => some r

/-- **The forwarding data of the PQXDH simulator**: the phase `fwd` after an answer of `F_AKE`,
the output stored in the phase, and the acknowledgement `.inl .ack`. -/
def pqFwd : FwdData (SimSt S W K PK SK SS C) (POut S W K PK C) where
  reset s := (s.1, s.2.1, .fwd)
  phase s := pqPhase s.2.2
  ack := .inl .ack

/-- A decision of the PQXDH simulator that is not an honest output. -/
def PNoHon (d : Dec S W K PK C) : Prop := ∀ h, d ≠ .inr (.inl h)

end Fwd

section Sim

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (O : KemOps PK SK SS C) (G : DHGroup S W)

omit [Field S] [Fintype S] in
/-- The delivery of a key calls `F_AKE`. -/
theorem pqDeliver_noHon (s : PSt S W K PK SK SS C) (inp : Inst → Option (PInp W SS)) (x : Inst)
    (r : Rec K) (ip : PInp W SS) {q : SimSt S W K PK SK SS C × Dec S W K PK C}
    (hq : IsOutcome (deliver s inp x r ip) q) : PNoHon q.2 := by
  unfold deliver at hq
  split at hq
  · obtain ⟨a, _, rfl⟩ := isOutcome_map_iff.mp hq
    intro h hh
    simp at hh
  · rw [← isOutcome_pure hq]
    intro h hh
    simp at hh

/-- **The PQXDH simulator outputs nothing on the honest port by itself**: every honest output of
the simulated world is an answer of the functionality. -/
theorem pqSimStart_noHon (s : SimSt S W K PK SK SS C) (e : OEv W SS C)
    {q : SimSt S W K PK SK SS C × Dec S W K PK C} (hq : IsOutcome (simStart O G s e) q) :
    PNoHon q.2 := by
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) |
    (_ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e, c⟩ | x)
  all_goals simp only [simStart, simCorrupt, simComplete, simSend] at hq
  case inl.newSession =>
    split at hq
    · obtain ⟨y, _, hq⟩ := isOutcome_bind hq
      split at hq
      · obtain ⟨a, _, rfl⟩ := isOutcome_map_iff.mp hq; intro h hh; simp at hh
      · rw [← isOutcome_pure hq]; intro h hh; simp at hh
    · rw [← isOutcome_pure hq]; intro h hh; simp at hh
  all_goals repeat' split at hq
  all_goals first
    | (rw [← isOutcome_pure hq]; intro h hh; simp at hh)
    | (obtain ⟨a, _, rfl⟩ := isOutcome_map_iff.mp hq; intro h hh; simp at hh)
    | (obtain ⟨_, _, hq⟩ := isOutcome_bind hq; obtain ⟨_, _, hq⟩ := isOutcome_bind hq
       obtain ⟨_, _, hq⟩ := isOutcome_bind hq; exact pqDeliver_noHon _ _ _ _ _ hq)
    | (obtain ⟨_, _, hq⟩ := isOutcome_bind hq; obtain ⟨_, _, hq⟩ := isOutcome_bind hq
       exact pqDeliver_noHon _ _ _ _ _ hq)

/-- **The PQXDH simulator is a forwarding simulator** for the data `pqFwd`. -/
theorem simProt_isFwd (P : Scheme PK SK SS C) : IsFwd (simProt (K := K) P G) pqFwd where
  fuel_eq := rfl
  finish_eq s o := by
    rcases s with ⟨a, b, ph⟩
    cases ph <;> rcases o with o | o <;> rfl
  start_noHon s e _ hq := pqSimStart_noHon (kemOps P) G s e hq

end Sim

section Stack

variable {S W K PK SK SS C V : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- The bound of the PQXDH Signal stack at an environment `Z`: the gap Diffie–Hellman bound of
the PQXDH square at the environment reduced through the key layer, and `scBound` at the
environment reduced through the simulator. -/
noncomputable def pqxdhStackBound (N : Finset PartyId) (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k)) (ζ : Type)
    (Z : Env (Strat ζ (OEv W SS C) (HOut V ⊕ POut S W K PK C)) ζ) : ℝ≥0∞ :=
  gdhBoundP P G N ((OProt.oracle (Q := OEv W SS C) (A := OOut S W K PK C)).reduction
      ((Hybrid.seqCtxR (E := OEv W SS C) (keyLayer realV)
        (keyLayer_noFail fun k => (hR k).2)).reduceEnv Z)) +
    scBound realV idealV ((simSCOver (simProt (K := K) P G) pqFwd).reduceEnv (.inr .idle) Z)

/-- **The PQXDH Signal stack realizes the view functionality `F_SC`** (genuine UC).

*Ideal functionality.* `F_SC realV idealV`: the multi-session functionality over `F_AKE` with
unlinked delivery, whose honest port outputs on `getKey` the ideal view `idealV` for a completed
session, the real view `realV k` under the adversary key `k` for a session exposed by corruption,
and nothing for a session without a key.

*Real world.* The real PQXDH protocol `pqxdhReal P G` followed by the key layer
`keyLayer realV`, which keys the view `realV` with the session key of every `getKey` answer.

*Simulator.* `chanSim (simProt P G) pqFwd`: the PQXDH simulator with its decisions read over
`F_SC`. It keeps a copy of the real state, draws the long-term, session and KEM secrets, forwards
the honest events, answers the adversary events on its copy, corrupts under the static rule, and
delivers keys through `newKey` or `newKeyUnlinked`; in the phase `fwd` it passes the answers of
`F_SC` on the honest port unchanged.

*Bound.* For views that neither touch the heap nor fail, for every finite set of parties `N` and
every environment `Z`, the distance is at most `pqxdhStackBound`: the gap Diffie–Hellman bound
`gdhBoundP` of the PQXDH square at the environment reduced through the key layer, plus
`scBound realV idealV` at the environment reduced through the simulator, whose term for a key read
twice is `1` when both partners of an unexposed session always read their key. -/
theorem pqxdh_stack_realizes_FSC (N : Finset PartyId) (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV) :
    RealizesSim ((pqxdhReal (K := K) P G).seq (keyLayer realV)) (F_SC realV idealV)
      (chanSim (simProt P G) pqFwd) (pqxdhStackBound P G N realV idealV hR) :=
  stack_realizes_FSC_of (pqxdhReal (K := K) P G) (simProt P G) (simProt_opaque P G) pqFwd
    (simProt_isFwd G P) (pqxdh_realizesSim_gapDH P G N) realV idealV hR hI

end Stack

/-! ## The static forwarding invariant of the PQXDH simulator -/

section Static

open CatCrypt.Crypto.Messaging.SignalStackShared (StaticFwd Admissible x3dhInvSt CopyOK
  CopyOK.refl x3dhInvSt_of_copy x3dhInvSt_addSession advSt_recPR ltStep_st drawOf advSt advOut
  advSys_step_eq recPR)
open CatCrypt.Crypto.AKE.X3DHSquare (Named ltStep keyed rInit)
open CatCrypt.Crypto.AKE.X3DHSquareHops (addSession_of_isSome)

variable {S W K PK SK SS C : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (O : KemOps PK SK SS C) (G : DHGroup S W)

/-- **The static forwarding invariant of the PQXDH simulator**: the invariant `x3dhInvSt` at the
state of `F_AKE` in its copy of the real state and the state `t` of `F_AKE`. -/
def pqInv (p : SimSt S W K PK SK SS C) (t : St K) : Prop := x3dhInvSt p.1.x.st t

omit [Field S] [Fintype S] in
/-- A delivery of the PQXDH simulator keeps the notices and the peers and roles of its copy, and
its decision is a key delivery of `F_AKE`. -/
theorem pqDeliver_copy {s : PSt S W K PK SK SS C} {inp : Inst → Option (PInp W SS)} {x : Inst}
    {r : Rec K} {ip : PInp W SS} (hx : s.x.st.recs x = some r)
    {q : SimSt S W K PK SK SS C × Dec S W K PK C} (hq : IsOutcome (deliver s inp x r ip) q) :
    CopyOK s.x.st q.1.1.x.st ∧ ∃ a, q.2 = .inl (.inr a) ∧ ∀ pid, a ≠ .corrupt pid := by
  have hk : ∀ (k : K) ro, CopyOK s.x.st (pKeyed s x r k ro).x.st :=
    fun k ro => ⟨rfl, fun y => by
      by_cases hy : y = x
      · subst hy; simp [pKeyed, keyed, setRec, hx, recPR]
      · simp [pKeyed, keyed, setRec, Function.update_of_ne hy]⟩
  unfold deliver at hq
  split_ifs at hq
  · obtain ⟨p, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact ⟨hk _ _, _, rfl, fun _ h => by cases h⟩
  all_goals
    obtain rfl := isOutcome_pure hq
    exact ⟨hk _ _, _, rfl, fun _ h => by cases h⟩

/-- **The adversary events of the PQXDH simulator**: they keep the notices and the peers and roles
of its copy, and their decision is an adversary output or an adversary event of `F_AKE` that
corrupts only a party that no session of the copy names. -/
theorem pqSimStart_adv {p : SimSt S W K PK SK SS C} {a : PAEv W SS C}
    {q : SimSt S W K PK SK SS C × Dec S W K PK C} (hq : IsOutcome (simStart O G p (.inr a)) q) :
    CopyOK p.1.x.st q.1.1.x.st ∧ ((∃ o, q.2 = .inr o) ∨
      ∃ a', q.2 = .inl (.inr a') ∧ ∀ pid, a' = .corrupt pid → Named p.1.x.st pid = false) := by
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e, c⟩ | x
  · obtain rfl := isOutcome_pure hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
  · obtain rfl := isOutcome_pure hq
    refine ⟨⟨?_, fun y => ?_⟩, .inl ⟨_, rfl⟩⟩ <;> simp only [pollStep] <;> split <;> rfl
  · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
    refine ⟨?_, .inl ⟨_, rfl⟩⟩
    change CopyOK p.1.x.st l.2.st
    rw [ltStep_st _ _ hl]
    exact CopyOK.refl _
  · obtain rfl := isOutcome_pure hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
  · obtain rfl := isOutcome_pure hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
  · simp only [simStart, simCorrupt] at hq
    split_ifs at hq with hn
    · obtain rfl := isOutcome_pure hq
      exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
    · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
      refine ⟨?_, .inr ⟨_, rfl, fun pid' h => ?_⟩⟩
      · change CopyOK p.1.x.st (corruptStep l.2.st pid)
        rw [ltStep_st _ _ hl]
        exact ⟨rfl, fun _ => rfl⟩
      · cases h
        simpa using hn
  · simp only [simStart, simComplete] at hq
    repeat' split at hq
    all_goals first
      | (obtain rfl := isOutcome_pure hq
         exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩)
      | (obtain ⟨la, hla, hq⟩ := isOutcome_bind hq
         obtain ⟨lb, hlb, hq⟩ := isOutcome_bind hq
         obtain ⟨kc, -, hq⟩ := isOutcome_bind hq
         have h1 := ltStep_st _ _ hla
         have h2 := ltStep_st _ _ hlb
         obtain ⟨hc, a', ha', hn⟩ := pqDeliver_copy (by dsimp only; rwa [h2, h1]) hq
         refine ⟨?_, .inr ⟨a', ha', fun pid' h => absurd h (hn pid')⟩⟩
         rw [← h1, ← h2]
         exact hc)
  · simp only [simStart, simSend] at hq
    repeat' split at hq
    all_goals first
      | (obtain rfl := isOutcome_pure hq
         exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩)
      | (obtain ⟨la, hla, hq⟩ := isOutcome_bind hq
         obtain ⟨lb, hlb, hq⟩ := isOutcome_bind hq
         have h1 := ltStep_st _ _ hla
         have h2 := ltStep_st _ _ hlb
         obtain ⟨hc, a', ha', hn⟩ := pqDeliver_copy (by dsimp only; rwa [h2, h1]) hq
         refine ⟨?_, .inr ⟨a', ha', fun pid' h => absurd h (hn pid')⟩⟩
         rw [← h1, ← h2]
         exact hc)
  · obtain ⟨l, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩

/-- The honest events of the PQXDH simulator are forwarded in the phase `fwd`; a new session is
opened in its copy, and `getKey` keeps its copy. -/
theorem pqSimStart_hon {p : SimSt S W K PK SK SS C} {h : HEv}
    {q : SimSt S W K PK SK SS C × Dec S W K PK C} (hq : IsOutcome (simStart O G p (.inl h)) q) :
    q.2 = .inl (.inl h) ∧ q.1.2.2 = .fwd ∧ (match h with
      | .newSession sid pid peer role => q.1.1.x.st = addSession p.1.x.st (sid, pid) peer role
      | .getKey _ _ => q.1.1.x.st = p.1.x.st) := by
  rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · simp only [simStart] at hq
    split_ifs at hq with hn hr
    · obtain ⟨y, -, hq⟩ := isOutcome_bind hq
      obtain ⟨kp, -, rfl⟩ := isOutcome_map_iff.mp hq
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨y, -, hq⟩ := isOutcome_bind hq
      obtain rfl := isOutcome_pure hq
      exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := isOutcome_pure hq
      exact ⟨rfl, rfl,
        (addSession_of_isSome (Option.isSome_iff_ne_none.mpr (by simpa using hn)) peer role).symm⟩
  · obtain rfl := isOutcome_pure hq
    exact ⟨rfl, rfl, rfl⟩

/-- **The PQXDH simulator over the KEM operations `O` keeps a static forwarding invariant**:
`pqInv`. -/
theorem pqSimProtK_staticFwd : StaticFwd (simProtK (K := K) O G) pqFwd pqInv where
  init := ⟨fun _ => rfl, fun _ _ h => by simp [simProtK, pInit, rInit, initSt] at h⟩
  honest p h q hq := ⟨(pqSimStart_hon O G hq).1, by
    change pqPhase q.1.2.2 = none
    rw [(pqSimStart_hon O G hq).2.1]; rfl⟩
  advDec p a q h hq := by
    rcases (pqSimStart_adv O G hq).2 with ⟨o, ho⟩ | ⟨a', ha', -⟩
    · rw [ho]; simp
    · rw [ha']; simp
  admissible p t e q a hI hq hd := by
    rcases e with h | e
    · rw [(pqSimStart_hon O G hq).1] at hd; cases hd
    rcases (pqSimStart_adv O G hq).2 with ⟨o, ho⟩ | ⟨a', ha', hn⟩
    · rw [ho] at hd; cases hd
    rw [ha'] at hd
    cases hd
    cases a with
    | corrupt pid =>
      intro x r hx
      have hN := hn pid rfl
      have h1 := hI.1 x
      rw [hx] at h1
      obtain ⟨r0, hr0, he⟩ := Option.map_eq_some_iff.mp h1.symm
      have hp : r0.peer = r.peer := congrArg Prod.fst he
      obtain ⟨n1, n2⟩ := hI.2 x r0 hr0
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, hN] at n1; cases n1
      · rw [← hp] at h; rw [h, hN] at n2; cases n2
    | _ => trivial
  presOut p t e q o hI hq hd := by
    rcases e with h | e
    · rw [(pqSimStart_hon O G hq).1] at hd; cases hd
    exact x3dhInvSt_of_copy hI (pqSimStart_adv O G hq).1 fun _ => rfl
  presCall p t e q g t' o hI hq hd ho := by
    change x3dhInvSt q.1.1.x.st t'
    rcases e with h | e
    · obtain ⟨h1, -, h3⟩ := pqSimStart_hon O G hq
      rw [h1] at hd
      cases hd
      rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
      · simp only [F_AKE, F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          SPComp.map, SPComp.pure_bind] at ho
        obtain ⟨rfl, -⟩ := Prod.mk.inj (isOutcome_pure ho)
        rw [h3]
        exact x3dhInvSt_addSession hI _ _ _
      · simp only [F_AKE, F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          SPComp.map, SPComp.pure_bind] at ho
        obtain ⟨rfl, -⟩ := Prod.mk.inj (isOutcome_pure ho)
        rw [h3]
        exact hI
    · obtain ⟨hc, hd'⟩ := pqSimStart_adv O G hq
      rcases hd' with ⟨o', ho'⟩ | ⟨a', ha', -⟩
      · rw [ho'] at hd; cases hd
      rw [ha'] at hd
      cases hd
      have hstepF : (F_AKE (SPComp.sample K) true).step t (.inr a') =
          SPComp.bind (drawOf a') fun kf => SPComp.pure (advSt t a' kf, .inr (advOut t a')) := by
        simp only [F_AKE, F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inr, advSys_step_eq, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
      rw [hstepF] at ho
      obtain ⟨kf, -, hkf⟩ := isOutcome_bind ho
      obtain ⟨rfl, -⟩ := Prod.mk.inj (isOutcome_pure hkf)
      exact x3dhInvSt_of_copy hI hc (advSt_recPR t a' kf)

/-- **The PQXDH simulator keeps a static forwarding invariant**: `pqInv`. -/
theorem pqSimProt_staticFwd (P : Scheme PK SK SS C) :
    StaticFwd (simProt (K := K) P G) pqFwd pqInv :=
  pqSimProtK_staticFwd (kemOps P) G

end Static

/-! ## The PQXDH stack with one transcript per context -/

section Stack₁

open CatCrypt.Crypto.Messaging.SignalStackShared (shareLayer linkMemo F_SC₁ memoBound
  shareStack_realizes_FSC₁_of)

variable {S W K PK SK SS C V : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K]
  [Nonempty K] [Inhabited K] [DecidableEq SS] (P : Scheme PK SK SS C) (G : DHGroup S W)

/-- The bound of the PQXDH Signal stack with one transcript per context at an environment `Z`:
the gap Diffie–Hellman bound of the PQXDH square at the environment reduced through the sharing
layer, `rounds / |K|` for the collisions of fresh keys, and `memoBound` at the environment
reduced through the simulator. -/
noncomputable def pqxdhStackBound₁ (N : Finset PartyId) (realV : K → SPComp V)
    (idealV : SPComp V) (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (ζ : Type) (Z : Env (Strat ζ (OEv W SS C) (HOut V ⊕ POut S W K PK C)) ζ) : ℝ≥0∞ :=
  gdhBoundP P G N ((OProt.oracle (Q := OEv W SS C) (A := OOut S W K PK C)).reduction
      ((shareLayer (AE := PAEv W SS C) (R := POut S W K PK C) realV fun k => (hR k).2).reduceEnv
        Z)) +
    Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
    memoBound realV idealV ((simSCOver (simProt (K := K) P G) pqFwd).reduceEnv (.inr .idle) Z)

/-- **The PQXDH Signal stack with one transcript per context realizes `F_SC₁`** (genuine UC).

*Ideal functionality.* `F_SC₁ realV idealV`: the transcript functionality `F_SC` behind the memo
`linkMemo`. The two partners of a completed session read one ideal view `idealV`; a session
exposed by corruption reads the real view `realV k` of its context and adversary key `k`, once
per context and key; a session without a key reads nothing.

*Real world.* The real PQXDH protocol `pqxdhReal P G` behind the sharing layer
`shareLayer realV`, which keys one view `realV k` per context `(sid, initiator, responder)` and
session key `k` and gives the stored view to every later read.

*Simulator.* `chanSim (simProt P G) pqFwd`, the PQXDH simulator with its decisions read over
`F_SC`, as in `pqxdh_stack_realizes_FSC`.

*Bound.* For views that neither touch the heap nor fail, for every finite set of parties `N` and
every environment `Z`, the distance is at most `pqxdhStackBound₁`: the gap Diffie–Hellman bound
`gdhBoundP` of the PQXDH square, `rounds / |K|`, and `memoBound realV idealV` at the environment
reduced through the simulator. It has no term for a second read of a key. -/
theorem pqxdh_stack_realizes_FSC₁ (N : Finset PartyId) (realV : K → SPComp V)
    (idealV : SPComp V) (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV) :
    RealizesSim ((shareLayer (AE := PAEv W SS C) (R := POut S W K PK C) realV
        fun k => (hR k).2).withSub (pqxdhReal (K := K) P G))
      (F_SC₁ realV idealV) (chanSim (simProt P G) pqFwd)
      (pqxdhStackBound₁ P G N realV idealV hR) :=
  shareStack_realizes_FSC₁_of (pqxdhReal (K := K) P G) (simProt P G) (simProt_opaque P G) pqFwd
    (simProt_isFwd G P) (pqSimProt_staticFwd G P) (pqxdh_realizesSim_gapDH P G N) realV idealV
    hR hI

end Stack₁

end CatCrypt.Crypto.Messaging.SignalStackPQXDH
