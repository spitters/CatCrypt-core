/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackUC

/-!
# One transcript per session context in the Signal stack

The Signal stack of `SignalStackUC` runs the double ratchet afresh at every `getKey`, so the two
partners of a session read two independent transcripts of one root key. This module gives the
stack with one transcript per session context.

## Main definitions

* `ShareSt`, `shareLayer sm`: the sharing layer of the real stack. It stores one transcript
  `sm k` per context `(sid, initiator, responder)` and session key `k`, drawn at the first read.
* `MemoSt`, `linkMemo`: the memo of the ideal functionality. It keeps a shadow of the hybrid-world
  state below and one transcript per key index, and per context and adversary key for exposed
  sessions.
* `F_SC₁ realV idealV`: the transcript functionality `F_SC` behind `linkMemo`.
* `StaticFwd π F Inv`: a forwarding simulator that forwards honest events and corrupts only
  parties that no session names.
* `signalBound₁`: the bound of the Signal stack with one transcript per context.
* `linkMemoK sp`, `F_SC₁K sp realV idealD`, `RelFK sp`, `StaticFwdK FA`, `memoBoundK sp`: the
  same objects for a key with a public datum, split by `sp : KeySplit K Ks D`; the objects above
  are these at the split without a datum.
* `Mixed`, `KeyOfStatus`, `RelFImp sp`: a context with a completed and a compromised session of
  one key, and the relation of the sharing layer and the memo without a condition on corruptions.
  `RelFK sp` is `RelFImp sp` at static statuses (`RelFK.toImp`, `RelFImp.toFK`).
* `Avoids fr ε`: a key kernel draws a given key with probability at most `ε`.

## Main results

* `prBad_hyb_memo`: behind the memo, a key index of a hybrid world is read at most once.
* `shareStack_realizes`: sharing by key against sharing by key index, at the loss
  `rounds / |K|`, for a simulator with `StaticFwd`.
* `shareStack_realizes_FSC₁_of`: the composition for any key exchange that realizes `F_AKE`
  behind a forwarding simulator with `StaticFwd`.
* `prBad_worldK_memo`, `prBad_hybK_memo`, `shareStack_realizesK`,
  `shareStack_realizes_of_memo`, `shareStack_realizes_FSCK₁_of`: the same results at a split,
  with the loss `rounds / |Ks|` when the key is injective in the secret part (`avoids_fresh`).
* `RelFImp.adv`: the relation after an adversary event of `F_AKEImpK fr imp`, the event
  `impersonate` included.
* `simProt_staticFwd`: the X3DH simulator satisfies `StaticFwd`.
* `signal_stack_realizes_FSC₁`: X3DH behind the sharing layer realizes `F_SC₁` behind
  `scSim G` with `signalBound₁`.
* `F_SC₁_partners_agree`, `shareLayer_partners_agree`: two partners that read one stored
  transcript receive the same value, in `F_SC₁` and in the real stack.

## References

* R. Canetti, P. Jain, M. Swanberg, M. Varia, *Universally composable end-to-end secure
  messaging*, CRYPTO 2022, Figures 3 and 4 (the functionality `F_SM`).
* R. Canetti, H. Krawczyk, *Universally composable notions of key exchange and secure channels*,
  Eurocrypt 2002, Section 2.5.
* J. Alwen, S. Coretti, Y. Dodis, *The double ratchet: security notions, proofs, and
  modularization for the Signal protocol*, Eurocrypt 2019, Definition 8.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackShared

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.UCCoupling
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.PAKE.DHExtract
open CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.Assumptions
open PubView (eqView)
open scoped ENNReal


/-! ## Session contexts -/

/-- The context of a session: the session identifier, the initiator and the responder, the
session identifier of Canetti, Jain, Swanberg and Varia. A context has at most two sessions. -/
abbrev Ctx := SessionId × PartyId × PartyId

/-- The context of the session `x` with the peer `peer` in the role `role`. -/
def ctxOf (x : Inst) (peer : PartyId) (role : Role) : Ctx :=
  match role with
  | .initiator => (x.1, x.2, peer)
  | .responder => (x.1, peer, x.2)

/-! ## The sharing layer of the real stack -/

section Share

variable {K V AE R : Type}

/-- The state of the sharing layer: the peer and the role of the first `newSession` at each
session, the transcript stored for each context and key, and the session of the current
`getKey`. -/
structure ShareSt (K V : Type) where
  /-- The peer and the role of each session that was opened. -/
  who : Inst → Option (PartyId × Role)
  /-- The transcript of each context and key. -/
  tr : Ctx × K → Option V
  /-- The session of the current `getKey`. -/
  cur : Option Inst

/-- The initial state of the sharing layer. -/
def ShareSt.init : ShareSt K V := ⟨fun _ => none, fun _ => none, none⟩

/-- The state of the sharing layer after an event of the stack. -/
def shareIn (s : ShareSt K V) : HEv ⊕ AE → ShareSt K V
  | .inl (.newSession sid pid peer role) =>
    { s with who := if (s.who (sid, pid)).isSome then s.who
        else Function.update s.who (sid, pid) (some (peer, role)), cur := none }
  | .inl (.getKey sid pid) => { s with cur := some (sid, pid) }
  | .inr _ => { s with cur := none }

/-- The context of the current `getKey`. -/
def ShareSt.ctx (s : ShareSt K V) : Option Ctx :=
  s.cur.bind fun x => (s.who x).map fun pr => ctxOf x pr.1 pr.2

open Classical in
/-- The answer of the sharing layer to the key `k`: the transcript stored for the context of the
current `getKey` and `k`, or a new transcript `sm k` that is stored. -/
noncomputable def shareKey (sm : K → SPComp V) (s : ShareSt K V) (k : K) :
    SPComp (ShareSt K V × (HOut V ⊕ R)) :=
  match s.ctx with
  | some c =>
    match s.tr (c, k) with
    | some v => SPComp.pure (s, .inl (.key (some v)))
    | none => SPComp.map (fun v => ({ s with tr := Function.update s.tr (c, k) (some v) },
        .inl (.key (some v)))) (sm k)
  | none => SPComp.map (fun v => (s, .inl (.key (some v)))) (sm k)

/-- The answer of the sharing layer to an output of the key exchange. -/
noncomputable def sharePost (sm : K → SPComp V) (s : ShareSt K V) :
    HOut K ⊕ R → SPComp (ShareSt K V × (HOut V ⊕ R))
  | .inl .ok => SPComp.pure (s, .inl .ok)
  | .inl (.key none) => SPComp.pure (s, .inl (.key none))
  | .inl (.key (some k)) => shareKey sm s k
  | .inr r => SPComp.pure (s, .inr r)

/-- The answer of the sharing layer never fails when the transcripts never fail. -/
theorem sharePost_noFail {sm : K → SPComp V} (hsm : ∀ k, SPComp.NoFail (sm k))
    (s : ShareSt K V) (o : HOut K ⊕ R) : SPComp.NoFail (sharePost (R := R) sm s o) := by
  rcases o with (_ | (_ | k)) | r
  · exact SPComp.pure_noFail _
  · exact SPComp.pure_noFail _
  · simp only [sharePost, shareKey]
    split
    · split
      · exact SPComp.pure_noFail _
      · exact map_noFail _ (hsm k)
    · exact map_noFail _ (hsm k)
  · exact SPComp.pure_noFail _

/-- **The sharing layer** over a key exchange with adversary events `AE` and outputs `R`: on
the output `key (some k)` of a `getKey` of the session `x`, the transcript of the context of
`x` and the key `k`, drawn by `sm k` at the first such output and stored. The two partners of
a session that derive one key read one transcript; sessions of one context with different keys
read different transcripts. Every other output passes. -/
noncomputable def shareLayer (sm : K → SPComp V) (hsm : ∀ k, SPComp.NoFail (sm k)) :
    Hybrid (ShareSt K V) (HEv ⊕ AE) (HOut V ⊕ R) (HEv ⊕ AE) (HOut K ⊕ R) where
  init := ShareSt.init
  pre s e := SPComp.pure (shareIn s e, e)
  post := sharePost sm
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail := sharePost_noFail hsm

end Share

/-! ## The memo of the ideal functionality -/

section Memo

variable {K V : Type} [Inhabited K]

/-- The pending answer of an open call of the memo: pass the answer, answer the stored
transcript `v`, or store the answer as the transcript of the key index `j` or of the context
`c` and the adversary key `k`. -/
inductive Pend (K V : Type) where
  /-- Pass the answer. -/
  | pass
  /-- Answer the stored transcript. -/
  | hit (v : V)
  /-- Store the answer for the key index `j`. -/
  | link (j : ℕ)
  /-- Store the answer for the context `c` and the adversary key `k`. -/
  | exp (c : Ctx) (k : K)

/-- The state of the memo: the shadow of the hybrid-world state of the functionality below (its
records with the key `default` at the completed sessions, the key index of each completed
session, the number of non-idle activations), the transcript of each key index and of each
context with an adversary key, and the pending answers of the open calls. -/
structure MemoSt (K V : Type) where
  /-- The shadow of the state below. -/
  sh : WSt K
  /-- The transcript of each key index. -/
  tl : ℕ → Option V
  /-- The transcript of each context and adversary key. -/
  te : Ctx × K → Option V
  /-- The pending answers of the open calls, innermost first. -/
  pend : List (Pend K V)

/-- The initial state of the memo. -/
def MemoSt.init : MemoSt K V := ⟨WSt.init, fun _ => none, fun _ => none, []⟩

/-- The stored transcript of the session `x` in the memo: at the key index of a completed
session, at the context and the adversary key of an exposed session. -/
def MemoSt.look (m : MemoSt K V) (x : Inst) : Option V :=
  match m.sh.st.recs x with
  | some r =>
    match r.key with
    | some k =>
      match m.sh.ix x with
      | some j => m.tl j
      | none => m.te (ctxOf x r.peer r.role, k)
    | none => none
  | none => none

/-- The pending answer of a `getKey` of the session `x` without a stored transcript. -/
def MemoSt.pendOf (m : MemoSt K V) (x : Inst) : Pend K V :=
  match m.sh.st.recs x with
  | some r =>
    match r.key with
    | some k =>
      match m.sh.ix x with
      | some j => .link j
      | none => .exp (ctxOf x r.peer r.role) k
    | none => .pass
  | none => .pass

section Split

variable {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)

/-- The memo before a call at the split `sp`: a `getKey` of a session with a stored transcript
calls the idle event below and answers the transcript; every other event passes and advances the
shadow by `wNextK sp` with the stand-in of the proposal of the event. -/
def memoPreK (m : MemoSt K V) (e : HEv ⊕ AEv K) : MemoSt K V × (HEv ⊕ AEv K) :=
  match e with
  | .inl (.getKey sid pid) =>
    match m.look (sid, pid) with
    | some v => ({ m with pend := .hit v :: m.pend }, .inr .idle)
    | none => ({ m with
        sh := wNextK sp m.sh e (sp.ph (propOf e)), pend := m.pendOf (sid, pid) :: m.pend }, e)
  | _ => ({ m with sh := wNextK sp m.sh e (sp.ph (propOf e)), pend := .pass :: m.pend }, e)

end Split

/-- The memo before a call: `memoPreK` at the split without a datum, whose shadow advances by
`wNext` with the key `default`. -/
def memoPre (m : MemoSt K V) (e : HEv ⊕ AEv K) : MemoSt K V × (HEv ⊕ AEv K) :=
  memoPreK (KeySplit.trivial K) m e

open Classical in
/-- The memo after a call: the pending answer of the innermost open call. -/
noncomputable def memoPost (m : MemoSt K V) (o : HOut V ⊕ AOut) : MemoSt K V × (HOut V ⊕ AOut) :=
  match m.pend with
  | [] => (m, o)
  | p :: ps =>
    match p with
    | .pass => ({ m with pend := ps }, o)
    | .hit v => ({ m with pend := ps }, .inl (.key (some v)))
    | .link j =>
      match o with
      | .inl (.key (some v)) => ({ m with tl := Function.update m.tl j (some v), pend := ps }, o)
      | _ => ({ m with pend := ps }, o)
    | .exp c k =>
      match o with
      | .inl (.key (some v)) =>
        ({ m with te := Function.update m.te (c, k) (some v), pend := ps }, o)
      | _ => ({ m with pend := ps }, o)

/-- **The memo of the ideal functionality at the split `sp`**: one transcript per key index and
per context with an adversary key. On `getKey` of a session it answers the stored transcript of
the session and calls the idle event below; without a stored transcript it calls `getKey` below
and stores the answer. It keeps a shadow of the hybrid-world state below (`wNextK sp` with the
stand-in of the proposal), which depends on the keys of completed sessions only through their
data. -/
noncomputable def linkMemoK {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D) :
    Hybrid (MemoSt K V) (HEv ⊕ AEv K) (HOut V ⊕ AOut) (HEv ⊕ AEv K) (HOut V ⊕ AOut) where
  init := MemoSt.init
  pre m e := SPComp.pure (memoPreK sp m e)
  post m o := SPComp.pure (memoPost m o)
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail _ _ := SPComp.pure_noFail _

/-- **The memo of the ideal functionality**: `linkMemoK` at the split without a datum. Its shadow
of the hybrid-world state below (`wNext` with the key `default`) does not depend on the keys of
completed sessions. -/
noncomputable def linkMemo :
    Hybrid (MemoSt K V) (HEv ⊕ AEv K) (HOut V ⊕ AOut) (HEv ⊕ AEv K) (HOut V ⊕ AOut) :=
  linkMemoK (KeySplit.trivial K)

/-- **The transcript functionality with a datum `F_SC₁K`**: the view functionality
`F_SCK sp realV idealD` behind the memo `linkMemoK sp`. The partners of a completed session,
which share a key index, read one ideal transcript at the datum of their key; an exposed session
reads the real transcript of its context and adversary key, once per context and key. -/
noncomputable def F_SC₁K {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (realV : K → SPComp V) (idealD : D → SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ AEv K) (HOut V ⊕ AOut) :=
  (linkMemoK (K := K) (V := V) sp).withSub (F_SCK sp realV idealD)

omit [Inhabited K] in
/-- Unfolding lemma of `wNextK` at the idle event: the state is unchanged. -/
theorem wNextK_idle {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D) (w : WSt K) (kf : K) :
    wNextK sp w (.inr .idle) kf = w := rfl

/-- The memo at a split over a system idle at the idle event is idle at the idle event. -/
theorem linkMemoK_idleAt {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D) {τ : Type}
    {X : Sys τ (HEv ⊕ AEv K) (HOut V ⊕ AOut)}
    (hX : MultiHybrid.IdleAt X (.inr .idle) (.inr .ack)) :
    MultiHybrid.IdleAt ((linkMemoK (K := K) (V := V) sp).withSub X) (.inr .idle) (.inr .ack) :=
  fun t => by
    simp only [Hybrid.withSub, linkMemoK, memoPreK, hX t.2, SPComp.pure_bind, memoPost,
      wNextK_idle]

/-- `F_SC₁K` is idle at the idle event of the adversary. -/
theorem F_SC₁K_idleAt {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (realV : K → SPComp V) (idealD : D → SPComp V) :
    MultiHybrid.IdleAt (F_SC₁K sp realV idealD) (.inr .idle) (.inr .ack) :=
  linkMemoK_idleAt sp (F_SCK_idleAt sp realV idealD)

variable [Fintype K] [Nonempty K]

/-- **The transcript functionality `F_SC₁`**: the view functionality `F_SC realV idealV` behind
the memo `linkMemo`. The partners of a completed session, which share a key index, read one
ideal transcript; an exposed session reads the real transcript of its context and adversary key,
once per context and key. The ports, the state of `F_AKE` and the adversary interface are those
of `F_SC`. Of the functionality `F_SM` of Canetti, Jain, Swanberg and Varia (CRYPTO 2022,
Figures 3 and 4) it has one instance per session identifier `(sid, initiator, responder)`, used
by the two named parties, and separate transcripts after the partners diverge
(`newKeyUnlinked`); it has no events for sending or receiving messages, no injection, and
corruption is that of `F_AKE`. -/
noncomputable def F_SC₁ (realV : K → SPComp V) (idealV : SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ AEv K) (HOut V ⊕ AOut) :=
  F_SC₁K (KeySplit.trivial K) realV fun _ => idealV

omit [Fintype K] [Nonempty K] in
/-- Unfolding lemma of `wNext` at the idle event: the state is unchanged. -/
theorem wNext_idle (w : WSt K) (kf : K) : wNext w (.inr .idle) kf = w :=
  wNextK_idle (KeySplit.trivial K) w kf

omit [Fintype K] [Nonempty K] in
/-- The memo over a system idle at the idle event is idle at the idle event. -/
theorem linkMemo_idleAt {τ : Type} {X : Sys τ (HEv ⊕ AEv K) (HOut V ⊕ AOut)}
    (hX : MultiHybrid.IdleAt X (.inr .idle) (.inr .ack)) :
    MultiHybrid.IdleAt ((linkMemo (K := K) (V := V)).withSub X) (.inr .idle) (.inr .ack) :=
  linkMemoK_idleAt (KeySplit.trivial K) hX

omit [Fintype K] [Nonempty K] in
/-- `F_SC₁` is idle at the idle event of the adversary. -/
theorem F_SC₁_idleAt (realV : K → SPComp V) (idealV : SPComp V) :
    MultiHybrid.IdleAt (F_SC₁ realV idealV) (.inr .idle) (.inr .ack) :=
  F_SC₁K_idleAt (KeySplit.trivial K) realV fun _ => idealV

end Memo

/-! ## Bad events through a one-call layer -/

section Reduce

variable {σ τ ζ E O EG OG : Type}

/-- The run of `Z` against `π.withSub X` with a flag on the state of `X` is the run of the
reduced environment against `X` with that flag, up to regrouping the configuration. -/
theorem loop_withSub_flag (π : Hybrid σ E O EG OG) (X : Sys τ EG OG) (bad : τ → Bool)
    (Z : Strat ζ E O) :
    ∀ n (c : ζ × (σ × τ) × Bool),
      SPComp.map (fun c => ((c.1, c.2.1.1), c.2.1.2, c.2.2))
          (loop (π.withSub X) (fun t => bad t.2) Z n c) =
        loop X bad (π.reduce Z) n ((c.1, c.2.1.1), c.2.1.2, c.2.2) := by
  intro n
  induction n with
  | zero => intro c; simp [loop, SPComp.map]
  | succ n ih =>
    intro c
    simp only [loop, Hybrid.withSub, Hybrid.reduce, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind] at ih ⊢
    congr 1; funext a; congr 1; funext b; congr 1; funext q; congr 1; funext r
    congr 1; funext z
    exact ih _

/-- The probability of a bad state of `X` at the environment reduced through `π` is that of the
bad state of the subroutine in the run of `π.withSub X`. -/
theorem prBad_reduceEnv (π : Hybrid σ E O EG OG) (X : Sys τ EG OG) (bad : τ → Bool)
    (Z : Env (Strat ζ E O) ζ) :
    prBad X bad (π.reduceEnv Z) = prBad (π.withSub X) (fun t => bad t.2) Z := by
  have h := loop_withSub_flag π X bad Z.input Z.input.rounds
    (Z.input.init, (π.withSub X).init, bad X.init)
  have h' : loop X bad (π.reduce Z.input) Z.input.rounds
      ((Z.input.init, π.init), X.init, bad X.init) =
      SPComp.map (fun c => ((c.1, c.2.1.1), c.2.1.2, c.2.2))
        (loop (π.withSub X) (fun t => bad t.2) Z.input Z.input.rounds
          (Z.input.init, (π.withSub X).init, bad X.init)) := h.symm
  unfold prBad run
  change prTrue (SPComp.bind (loop X bad (π.reduce Z.input) Z.input.rounds
      ((Z.input.init, π.init), X.init, bad X.init)) _) Z.heap = _
  rw [h']
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- A bind accepts with probability `0` when its continuation does so at every possible outcome
of its head. -/
theorem prTrue_bind_eq_zero_of_outcome {α : Type} {c : SPComp α} {k : α → SPComp Bool}
    (P : α → Prop) (hc : ∀ a, IsOutcome c a → P a) (hk : ∀ a h, P a → prTrue (k a) h = 0)
    (h : Heap) : prTrue (SPComp.bind c k) h = 0 := by
  obtain ⟨γ, c', g, rfl, hg⟩ := exists_bind_pure_of_isOutcome c P hc
  rw [SPComp.bind_assoc]
  refine le_antisymm ?_ bot_le
  calc _ ≤ prTrue (SPComp.bind c' fun _ => (SPComp.fail : SPComp Bool)) h :=
        prTrue_bind_le_of_le _ _ _ _ fun b h' => by
          rw [SPComp.pure_bind, hk _ _ (hg b), prTrue_fail]
    _ = 0 := by rw [bind_fail_right, prTrue_fail]

/-- **No bad state under an invariant of the outcomes.** If an invariant holds at the start,
excludes the bad states and holds at every possible outcome of a step from a state where it
holds, the bad flag is set with probability `0`. -/
theorem prBad_eq_zero_of_outcomeInv (S : Sys τ E O) (bad : τ → Bool) (Inv : τ → Prop)
    (hinit : Inv S.init) (hbad : ∀ t, Inv t → bad t = false)
    (hstep : ∀ t e q, Inv t → IsOutcome (S.step t e) q → Inv q.1)
    (Z : Env (Strat ζ E O) ζ) : prBad S bad Z = 0 := by
  have key : ∀ n z t h, Inv t →
      prTrue (SPComp.bind (loop S bad Z.input n (z, t, false)) fun c => SPComp.pure c.2.2)
        h = 0 := by
    intro n
    induction n with
    | zero => intro z t h _; simp [loop, prTrue_pure]
    | succ n ih =>
      intro z t h ht
      simp only [loop, SPComp.bind_assoc]
      refine prTrue_bind_eq_zero_of_outcome (fun _ => True) (fun _ _ => trivial)
        (fun a h' _ => ?_) h
      refine prTrue_bind_eq_zero_of_outcome (fun p => Inv p.1)
        (fun p hp => hstep t a.2 p ht hp) (fun p h'' hp => ?_) h'
      refine prTrue_bind_eq_zero_of_outcome (fun _ => True) (fun _ _ => trivial)
        (fun z' h''' _ => ?_) h''
      rw [hbad _ hp, Bool.or_false]
      exact ih _ _ _ hp
  unfold prBad run
  rw [hbad _ hinit]
  exact key _ _ _ _ hinit

end Reduce

/-! ## The memo over the hybrid worlds at a split reads each key index once -/

section MemoWorldK

variable {K V Ks D : Type} [Inhabited K] [Inhabited Ks] (sp : KeySplit K Ks D)
  (fr : K → SPComp K) (realV : K → SPComp V) (idealD : D → SPComp V)

/-- The invariant of the memo over a hybrid world at the split `sp`: no open call, the shadow
equal to the world except at the keys, the world invariant at `sp`, at most one read of each key
index, and a stored transcript at every key index that was read. -/
def MemoInvK (p : MemoSt K V × WSt K) : Prop :=
  p.1.pend = [] ∧ p.1.sh.st = p.2.st ∧ p.1.sh.ix = p.2.ix ∧ p.1.sh.steps = p.2.steps ∧
    p.1.sh.rd = p.2.rd ∧ WInvK sp p.2 ∧ (∀ j, p.2.rd j ≤ 1) ∧
    (∀ j, p.2.rd j = 1 → (p.1.tl j).isSome)

omit [Inhabited K] in
/-- The fields of the next state of a hybrid world at a split other than the keys depend on the
fields of the state other than the keys. -/
theorem wNextK_fields {a b : WSt K} (hst : a.st = b.st) (hix : a.ix = b.ix)
    (hs : a.steps = b.steps) (hrd : a.rd = b.rd) (e : HEv ⊕ AEv K) (k k' : K) :
    (wNextK sp a e k).st = (wNextK sp b e k').st ∧ (wNextK sp a e k).ix = (wNextK sp b e k').ix ∧
      (wNextK sp a e k).steps = (wNextK sp b e k').steps ∧
      (wNextK sp a e k).rd = (wNextK sp b e k').rd := by
  obtain ⟨ast, aix, as, ard, akv⟩ := a
  obtain ⟨bst, bix, bs, brd, bkv⟩ := b
  simp only at hst hix hs hrd
  subst hst hix hs hrd
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rcases e with _ | (_ | _ | _ | _ | _ | _) <;> rfl
  · rcases e with (_ | _) | _ <;> rfl

/-- A `getKey` of a session with a key gives a transcript in a hybrid world at a split. -/
theorem world_getKey_outK {i : ℕ} {cre : K → SPComp K} {rd1 rd2 : K → SPComp V} {w : WSt K}
    {x : Inst} {r : Rec K} {k : K} (hx : w.st.recs x = some r) (hk : r.key = some k)
    {q : WSt K × (HOut V ⊕ AOut)}
    (hq : IsOutcome ((worldK sp fr realV idealD i cre rd1 rd2).step w
      (.inl (.getKey x.1 x.2))) q) :
    ∃ v, q.2 = .inl (.key (some v)) := by
  simp only [worldImp, wDrawK, isNewKey, Bool.false_eq_true, ite_false, SPComp.pure_bind, wOutK,
    chanOut, hx, hk] at hq
  simp only [isOutcome_map_iff] at hq
  obtain ⟨o, ⟨o', ⟨v, _, rfl⟩, rfl⟩, rfl⟩ := hq
  exact ⟨v, rfl⟩

omit [Inhabited K] in
/-- The memo after a call with the pending answer `p` keeps its shadow, closes the call, and
keeps the transcripts of the key indices unless `p` stores one. -/
theorem memoPost_cons {m : MemoSt K V} {p : Pend K V} {ps : List (Pend K V)}
    (o : HOut V ⊕ AOut) (hm : m.pend = p :: ps) :
    (memoPost m o).1.sh = m.sh ∧ (memoPost m o).1.pend = ps ∧
      ((∀ j, p ≠ .link j) → (memoPost m o).1.tl = m.tl) := by
  obtain ⟨sh, tl, te, pend⟩ := m
  simp only at hm
  subst hm
  cases p with
  | pass => exact ⟨rfl, rfl, fun _ => rfl⟩
  | hit v => exact ⟨rfl, rfl, fun _ => rfl⟩
  | link j =>
    refine ⟨?_, ?_, fun h => absurd rfl (h j)⟩ <;> rcases o with (_ | (_ | v)) | a <;> rfl
  | exp c k => refine ⟨?_, ?_, fun _ => ?_⟩ <;> rcases o with (_ | (_ | v)) | a <;> rfl

/-- The memo at a split over a hybrid world at that split keeps its invariant, for kernels that
keep the stand-in of the proposal. -/
theorem memoInv_stepK (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p)
    {cre : K → SPComp K} (hcre : ∀ p kf, IsOutcome (cre p) kf → sp.ph kf = sp.ph p) (i : ℕ)
    (rd1 rd2 : K → SPComp V) {p : MemoSt K V × WSt K} (hp : MemoInvK sp p) (e : HEv ⊕ AEv K)
    {q : (MemoSt K V × WSt K) × (HOut V ⊕ AOut)}
    (hq : IsOutcome (((linkMemoK (K := K) (V := V) sp).withSub
      (worldK sp fr realV idealD i cre rd1 rd2)).step p e) q) :
    MemoInvK sp q.1 := by
  obtain ⟨m, w⟩ := p
  obtain ⟨hpd, hst, hix, hs, hrd, hw, hle, htl⟩ := hp
  simp only at hpd hst hix hs hrd hw hle htl
  simp only [Hybrid.withSub, linkMemoK, SPComp.pure_bind] at hq
  obtain ⟨q', hq', hqq⟩ := isOutcome_bind hq
  rw [← isOutcome_pure hqq]
  have hwI : WInvK sp q'.1 := world_invK sp fr realV idealD hfr hcre hw hq'
  obtain ⟨kf, -, hq1⟩ := world_outcomeK sp fr realV idealD hq'
  change q'.1 = wNextK sp w _ kf at hq1
  have hrdq := world_rdK sp fr realV idealD hq'
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) | a
  · have hf := wNextK_fields sp hst hix hs hrd (.inl (.newSession sid pid peer role))
      (sp.ph (propOf (.inl (.newSession sid pid peer role)))) kf
    simp only [memoPreK, memoPost, hpd] at hq1 hrdq ⊢
    rw [← hq1] at hf
    exact ⟨rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwI, fun j => by rw [hrdq]; exact hle j,
      fun j => by rw [hrdq]; exact htl j⟩
  · cases hlk : m.look (sid, pid) with
    | some v =>
      simp only [memoPreK, hlk] at hq' ⊢
      rw [world_idleAtK sp fr realV idealD i cre rd1 rd2 w] at hq'
      obtain rfl := isOutcome_pure hq'
      simp only [memoPost, hpd]
      exact ⟨rfl, hst, hix, hs, hrd, hw, hle, htl⟩
    | none =>
      have hf := wNextK_fields sp hst hix hs hrd (.inl (.getKey sid pid))
        (sp.ph (propOf (.inl (.getKey sid pid)))) kf
      simp only [memoPreK, hlk] at hq1 hrdq hq' ⊢
      rw [← hq1] at hf
      cases hj : w.ix (sid, pid) with
      | none =>
        have hrd' : q'.1.rd = w.rd := by rw [hrdq]; simp [rdNext, hj]
        have hpne : ∀ j, m.pendOf (sid, pid) ≠ .link j := fun j h => by
          simp only [MemoSt.pendOf, hix, hj] at h
          split at h <;> (try split at h) <;> simp at h
        obtain ⟨h3, h2, h1⟩ := memoPost_cons (m := { m with
          sh := wNextK sp m.sh (.inl (.getKey sid pid)) (sp.ph (propOf (.inl (.getKey sid pid)))),
          pend := m.pendOf (sid, pid) :: m.pend }) q'.2 rfl
        refine ⟨by rw [h2, hpd], ?_, ?_, ?_, ?_, hwI, fun j => by rw [hrd']; exact hle j,
          fun j hj' => by rw [h1 hpne]; exact htl j (by rw [← hrd']; exact hj')⟩
        · rw [h3]; exact hf.1
        · rw [h3]; exact hf.2.1
        · rw [h3]; exact hf.2.2.1
        · rw [h3]; exact hf.2.2.2
      | some j =>
        obtain ⟨-, r, hr, hc⟩ := hw.1 _ j hj
        obtain ⟨j', hj', hk⟩ := hw.2 _ r hr hc
        rw [hj] at hj'
        obtain rfl : j = j' := Option.some.inj hj'
        have hlt : m.tl j = none := by
          simp only [MemoSt.look, hst, hr, hk, hix, hj] at hlk
          exact hlk
        have h0 : w.rd j = 0 := by
          have := hle j
          have h1 : w.rd j ≠ 1 := fun h => by simpa [hlt] using htl j h
          omega
        have hrd' : q'.1.rd = Function.update w.rd j 1 := by
          rw [hrdq]; simp [rdNext, hj, h0]
        obtain ⟨v, hv⟩ := world_getKey_outK sp fr realV idealD (x := (sid, pid)) hr hk hq'
        have hpe : m.pendOf (sid, pid) = .link j := by
          simp [MemoSt.pendOf, hst, hr, hk, hix, hj]
        simp only [hpe, hv, memoPost, hpd]
        refine ⟨rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwI, fun j' => ?_, fun j' hj' => ?_⟩
        · rw [hrd']
          by_cases h : j' = j
          · subst h; simp
          · rw [Function.update_of_ne h]; exact hle j'
        · by_cases h : j' = j
          · subst h; simp
          · change (Function.update m.tl j (some v) j').isSome = true
            rw [Function.update_of_ne h]
            change q'.1.rd j' = 1 at hj'
            rw [hrd', Function.update_of_ne h] at hj'
            exact htl j' hj'
  · have hpre : memoPreK sp m (.inr a) = ({ m with
        sh := wNextK sp m.sh (.inr a) (sp.ph (propOf (.inr a))), pend := .pass :: m.pend },
        .inr a) := by
      cases a <;> rfl
    have hf := wNextK_fields sp hst hix hs hrd (.inr a) (sp.ph (propOf (.inr a))) kf
    rw [hpre] at hq1 hrdq ⊢
    simp only [memoPost, hpd]
    rw [← hq1] at hf
    exact ⟨rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwI, fun j => by rw [hrdq]; exact hle j,
      fun j => by rw [hrdq]; exact htl j⟩

/-- **The memo at a split reads each key index of a hybrid world at most once**: for kernels that
keep the stand-in of the proposal, at the environment reduced through `linkMemoK sp`, a key index
is read twice in the hybrid world `i` at `sp` with probability `0`. -/
theorem prBad_worldK_memo (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p)
    {cre : K → SPComp K} (hcre : ∀ p kf, IsOutcome (cre p) kf → sp.ph kf = sp.ph p) (i : ℕ)
    (rd1 rd2 : K → SPComp V) {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) :
    prBad (worldK sp fr realV idealD i cre rd1 rd2) (reuse i)
      ((linkMemoK (K := K) (V := V) sp).reduceEnv Z) = 0 := by
  rw [prBad_reduceEnv]
  refine prBad_eq_zero_of_outcomeInv _ _ (MemoInvK sp) ?_ (fun t ht => ?_)
    (fun t e q ht hq => memoInv_stepK sp fr realV idealD hfr hcre i rd1 rd2 ht e hq) Z
  · exact ⟨rfl, rfl, rfl, rfl, rfl, wInv_initK sp, fun _ => Nat.zero_le _,
      fun j h => (Nat.zero_ne_one h).elim⟩
  · have := ht.2.2.2.2.2.2.1 i
    simp only [reuse, decide_eq_false_iff_not, not_le]
    omega

/-- **The memo at a split reads each key index of the hybrid world `hybK sp` at most once**:
`prBad_worldK_memo` at the kernel `sp.fresh`. -/
theorem prBad_hybK_memo [Fintype Ks] [Nonempty Ks] (i : ℕ) {ζ : Type}
    (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) :
    prBad (hybK sp realV idealD i) (reuse i) ((linkMemoK (K := K) (V := V) sp).reduceEnv Z) = 0 :=
  prBad_worldK_memo sp sp.fresh realV idealD sp.ph_of_fresh sp.ph_of_fresh i realV realV Z

end MemoWorldK

section MemoWorld

variable {K V : Type} [Fintype K] [Nonempty K] [Inhabited K]
  (realV : K → SPComp V) (idealV : SPComp V)

/-- The invariant of the memo over a hybrid world: no open call, the shadow equal to the world
except at the keys, the world invariant, at most one read of each key index, and a stored
transcript at every key index that was read. -/
def MemoInv (p : MemoSt K V × WSt K) : Prop := MemoInvK (KeySplit.trivial K) p

omit [Fintype K] [Nonempty K] in
/-- The fields of the next state of a hybrid world other than the keys depend on the fields of
the state other than the keys. -/
theorem wNext_fields {a b : WSt K} (hst : a.st = b.st) (hix : a.ix = b.ix)
    (hs : a.steps = b.steps) (hrd : a.rd = b.rd) (e : HEv ⊕ AEv K) (k k' : K) :
    (wNext a e k).st = (wNext b e k').st ∧ (wNext a e k).ix = (wNext b e k').ix ∧
      (wNext a e k).steps = (wNext b e k').steps ∧ (wNext a e k).rd = (wNext b e k').rd :=
  wNextK_fields (KeySplit.trivial K) hst hix hs hrd e k k'

/-- A `getKey` of a session with a key gives a transcript in a hybrid world. -/
theorem world_getKey_out {i : ℕ} {cre : SPComp K} {rd1 rd2 : K → SPComp V} {w : WSt K}
    {x : Inst} {r : Rec K} {k : K} (hx : w.st.recs x = some r) (hk : r.key = some k)
    {q : WSt K × (HOut V ⊕ AOut)}
    (hq : IsOutcome ((world realV idealV i cre rd1 rd2).step w (.inl (.getKey x.1 x.2))) q) :
    ∃ v, q.2 = .inl (.key (some v)) :=
  world_getKey_outK (KeySplit.trivial K) _ realV _ hx hk hq

/-- The memo over a hybrid world keeps its invariant. -/
theorem memoInv_step (i : ℕ) {p : MemoSt K V × WSt K} (hp : MemoInv p) (e : HEv ⊕ AEv K)
    {q : (MemoSt K V × WSt K) × (HOut V ⊕ AOut)}
    (hq : IsOutcome (((linkMemo (K := K) (V := V)).withSub (hyb realV idealV i)).step p e) q) :
    MemoInv q.1 :=
  memoInv_stepK (KeySplit.trivial K) (fun _ => SPComp.sample K) realV (fun _ => idealV)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) i realV realV hp e hq

/-- **The memo reads each key index of a hybrid world at most once**: at the environment reduced
through `linkMemo`, a key index is read twice in the hybrid world `i` with probability `0`. -/
theorem prBad_hyb_memo (i : ℕ) {ζ : Type}
    (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) :
    prBad (hyb realV idealV i) (reuse i) ((linkMemo (K := K) (V := V)).reduceEnv Z) = 0 :=
  prBad_worldK_memo (KeySplit.trivial K) (fun _ => SPComp.sample K) realV (fun _ => idealV)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) i realV realV Z

end MemoWorld

/-! ## Sharing by key and sharing by link -/

section Link

variable {K V : Type} [Inhabited K] {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)

/-- The context of the session `x` with the record `r`. -/
def rctx (x : Inst) (r : Rec K) : Ctx := ctxOf x r.peer r.role

/-- The record with the stand-in `sp.ph k` of its key `k` at a completed session. -/
def Rec.phCK (r : Rec K) : Rec K :=
  if r.status = .completed then { r with key := some (sp.ph (r.key.getD default)) } else r

/-- The state with the stand-ins of the keys at the completed sessions: the shadow of the state
that the memo at the split `sp` keeps. -/
def St.phCK (t : St K) : St K := { t with recs := fun x => (t.recs x).map (Rec.phCK sp) }

/-- The party or the peer of the session `x` with the record `r` is corrupt. -/
def ExpC (t : St K) (x : Inst) (r : Rec K) : Prop := t.corrupt x.2 = true ∨ t.corrupt r.peer = true

instance (t : St K) (x : Inst) (r : Rec K) : Decidable (ExpC t x r) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The status of a session is that of a static corruption: fresh without a key, compromised
with a key when its party or its peer is corrupt, completed otherwise. -/
def StatusOk (t : St K) : Prop :=
  ∀ x r, t.recs x = some r →
    r.status = if r.key.isSome then (if ExpC t x r then .compromised else .completed) else .fresh

/-- An adversary event of `F_AKE` is admissible at the state `t`: a corrupted party is named by
no session. -/
def Admissible (t : St K) : AEv K → Prop
  | .corrupt pid => ∀ x r, t.recs x = some r → x.2 ≠ pid ∧ r.peer ≠ pid
  | _ => True

omit [Inhabited K] in
/-- Two sessions of one context are one session or the two partners of the context. -/
theorem rctx_eq_cases {x y : Inst} {rx ry : Rec K} (h : rctx x rx = rctx y ry) :
    x = y ∨ (x.1 = y.1 ∧ y.2 = rx.peer ∧ ry.peer = x.2 ∧ ry.role ≠ rx.role) := by
  obtain ⟨sx, px⟩ := x
  obtain ⟨sy, py⟩ := y
  rcases hrx : rx.role <;> rcases hry : ry.role <;>
    simp_all [rctx, ctxOf, Prod.ext_iff]

omit [Inhabited K] in
/-- Two sessions of one context name the same two parties. -/
theorem expC_of_rctx_eq {t : St K} {x y : Inst} {rx ry : Rec K} (h : rctx x rx = rctx y ry) :
    ExpC t x rx ↔ ExpC t y ry := by
  obtain ⟨sx, px⟩ := x
  obtain ⟨sy, py⟩ := y
  rcases hrx : rx.role <;> rcases hry : ry.role <;>
    simp_all only [rctx, ctxOf, Prod.ext_iff, ExpC] <;> grind

/-- The relation at the split `sp` of the sharing layer and the memo at the state `t` of
`F_AKEK`: no open call of the memo, its shadow is `t` with the stand-ins of the keys at the
completed sessions and keeps the world invariant at `sp`, the layer knows the peer and the role
of every session, the statuses are static, the sessions of one key index have one context and
one key, two completed sessions of one context with one key have one key index, the transcripts
of the layer and of the memo agree at every session with a key, every stored transcript belongs
to a session, and the key indices with a transcript are below the number of activations of the
shadow. -/
structure RelFK (s : ShareSt K V) (t : St K) (m : MemoSt K V) : Prop where
  pend : m.pend = []
  sh : m.sh.st = St.phCK sp t
  winv : WInvK sp m.sh
  who : ∀ x, s.who x = (t.recs x).map fun r => (r.peer, r.role)
  status : StatusOk t
  link : ∀ x y rx ry j, t.recs x = some rx → t.recs y = some ry → m.sh.ix x = some j →
    m.sh.ix y = some j → rctx x rx = rctx y ry ∧ rx.key = ry.key
  nocoll : ∀ x y rx ry, t.recs x = some rx → t.recs y = some ry → rx.status = .completed →
    ry.status = .completed → rctx x rx = rctx y ry → rx.key = ry.key → m.sh.ix x = m.sh.ix y
  tabC : ∀ x r k j, t.recs x = some r → r.key = some k → m.sh.ix x = some j →
    s.tr (rctx x r, k) = m.tl j
  tabE : ∀ x r k, t.recs x = some r → r.key = some k → r.status = .compromised →
    s.tr (rctx x r, k) = m.te (rctx x r, k)
  trOwn : ∀ c k v, s.tr (c, k) = some v → ∃ x r, t.recs x = some r ∧ r.key = some k ∧ rctx x r = c
  teOwn : ∀ c k v, m.te (c, k) = some v →
    ∃ x r, t.recs x = some r ∧ r.key = some k ∧ r.status = .compromised ∧ rctx x r = c
  tlLt : ∀ j v, m.tl j = some v → j < m.sh.steps

/-- The relation holds at the start. -/
theorem relFK_init :
    RelFK sp (ShareSt.init : ShareSt K V) initSt (MemoSt.init : MemoSt K V) := by
  refine ⟨rfl, rfl, wInv_initK sp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [initSt, StatusOk, ShareSt.init, MemoSt.init, WSt.init]

omit [Inhabited K] in
/-- The partner of a session is in its context. -/
theorem rctx_partner {x : Inst} {r p : Rec K} (h : Partner x r p) :
    rctx (x.1, r.peer) p = rctx x r := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨sid, pid⟩ := x
  rcases hr : r.role <;> rcases hp : p.role <;> simp_all [rctx, ctxOf]

omit [Inhabited K] in
/-- A completed session of the context of a session `x` other than `x` is its partner. -/
theorem partner_of_rctx {t : St K} {x y : Inst} {r p : Rec K} (hy : t.recs y = some p)
    (hc : p.status = .completed) (hne : y ≠ x) (h : rctx y p = rctx x r) :
    y = (x.1, r.peer) ∧ Partner x r p := by
  rcases rctx_eq_cases h with h' | ⟨h1, h2, h3, h4⟩
  · exact absurd h' hne
  · obtain ⟨sy, py⟩ := y
    obtain ⟨sx, px⟩ := x
    simp only at h1 h2 h3 h4
    subst h1 h2
    exact ⟨by simp [h3], rfl, Ne.symm h4, hc⟩

/-- Unfolding lemma of `St.phCK` at the records. -/
theorem phCK_recs (t : St K) (x : Inst) :
    (St.phCK sp t).recs x = (t.recs x).map (Rec.phCK sp) := rfl

/-- The status, the peer and the role of a record are those of its shadow. -/
theorem phCK_fields (r : Rec K) : (Rec.phCK sp r).status = r.status ∧
    (Rec.phCK sp r).peer = r.peer ∧ (Rec.phCK sp r).role = r.role := by
  unfold Rec.phCK; split <;> simp

/-- The shadow commutes with `addSession`. -/
theorem addSession_phCK (t : St K) (x : Inst) (peer : PartyId) (role : Role) :
    addSession (St.phCK sp t) x peer role = St.phCK sp (addSession t x peer role) := by
  unfold addSession St.phCK
  by_cases h : (t.recs x).isSome = true
  · simp [h]
  · have h' : ¬ (Option.map (Rec.phCK sp) (t.recs x)).isSome = true := by simpa using h
    simp only [h, h', Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext y
    by_cases hy : y = x <;> simp [Function.update, hy, Rec.phCK]

/-- The shadow commutes with `pollStep`. -/
theorem pollStep_phCK (t : St K) :
    pollStep (St.phCK sp t) = (St.phCK sp (pollStep t).1, (pollStep t).2) := by
  unfold pollStep
  split <;> simp_all [St.phCK]

/-- The shadow commutes with `corruptStep`: unfolding lemma of `corruptStep` at the shadow. -/
theorem corruptStep_phCK (t : St K) (pid : PartyId) :
    corruptStep (St.phCK sp t) pid = St.phCK sp (corruptStep t pid) := rfl

/-- The shadow commutes with `setRec`. -/
theorem setRec_phCK (t : St K) (x : Inst) (r : Rec K) :
    St.phCK sp (setRec t x r) = setRec (St.phCK sp t) x (Rec.phCK sp r) := by
  unfold setRec St.phCK
  congr 1
  funext y
  by_cases hy : y = x <;> simp [Function.update, hy]

/-- Exposure does not depend on the keys. -/
theorem exposed_phCK (t : St K) (x : Inst) (r : Rec K) :
    Exposed (St.phCK sp t) x (Rec.phCK sp r) ↔ Exposed t x r := by
  obtain ⟨h1, h2, -⟩ := phCK_fields sp r
  simp [Exposed, St.phCK, h1, h2]

/-- Exposure in the shadow is exposure. -/
theorem exposed_phCK_iff (t : St K) (x : Inst) (r : Rec K) :
    Exposed (St.phCK sp t) x r ↔ Exposed t x r := by
  simp [Exposed, St.phCK]

/-- Partnership does not depend on the keys. -/
theorem partner_phCK (x : Inst) (r p : Rec K) :
    Partner x (Rec.phCK sp r) (Rec.phCK sp p) ↔ Partner x r p := by
  obtain ⟨h1, h2, h3⟩ := phCK_fields sp r
  obtain ⟨h4, h5, h6⟩ := phCK_fields sp p
  simp [Partner, h3, h4, h5, h6]

/-- A record of a session that did not complete is its own shadow. -/
theorem phCK_of_not_completed {r : Rec K} (h : r.status ≠ .completed) : Rec.phCK sp r = r := by
  simp [Rec.phCK, h]

/-- **A mixed context**: a completed session and a compromised session of one context hold one
key. The sharing layer gives them one transcript, the memo two. -/
def Mixed (t : St K) : Prop :=
  ∃ x y rx ry k, t.recs x = some rx ∧ t.recs y = some ry ∧ rx.status = .completed ∧
    ry.status = .compromised ∧ rctx x rx = rctx y ry ∧ rx.key = some k ∧ ry.key = some k

/-- The flag of a state with a mixed context. -/
noncomputable def mixedB (t : St K) : Bool := @decide (Mixed t) (Classical.propDecidable _)

omit [Inhabited K] in
/-- The flag is set exactly at a state with a mixed context. -/
theorem mixedB_eq_true {t : St K} : mixedB t = true ↔ Mixed t := by
  simp [mixedB]

omit [Inhabited K] in
/-- The initial state has no mixed context. -/
theorem mixedB_initSt : mixedB (initSt : St K) = false := by
  simp [mixedB, Mixed, initSt]

/-- The key of a session follows its status under any corruption and impersonation: a fresh
session has no key and a completed session has one. -/
def KeyOfStatus (t : St K) : Prop :=
  ∀ x r, t.recs x = some r → (r.status = .fresh → r.key = none) ∧
    (r.status = .completed → r.key.isSome)

omit [Inhabited K] in
/-- Static statuses satisfy `KeyOfStatus`. -/
theorem keyOfStatus_of_statusOk {t : St K} (hs : StatusOk t) : KeyOfStatus t := fun x r hx => by
  have h1 := hs x r hx
  rw [h1]
  cases r.key <;> grind

/-- **The relation of the sharing layer and the memo without a condition on corruptions**, at
the state `t` of the key functionality: the fields of `RelFK sp` with the statuses `KeyOfStatus` in
place of the static statuses, and no mixed context. -/
structure RelFImp (s : ShareSt K V) (t : St K) (m : MemoSt K V) : Prop where
  pend : m.pend = []
  sh : m.sh.st = St.phCK sp t
  winv : WInvK sp m.sh
  who : ∀ x, s.who x = (t.recs x).map fun r => (r.peer, r.role)
  status : KeyOfStatus t
  sep : ¬ Mixed t
  link : ∀ x y rx ry j, t.recs x = some rx → t.recs y = some ry → m.sh.ix x = some j →
    m.sh.ix y = some j → rctx x rx = rctx y ry ∧ rx.key = ry.key
  nocoll : ∀ x y rx ry, t.recs x = some rx → t.recs y = some ry → rx.status = .completed →
    ry.status = .completed → rctx x rx = rctx y ry → rx.key = ry.key → m.sh.ix x = m.sh.ix y
  tabC : ∀ x r k j, t.recs x = some r → r.key = some k → m.sh.ix x = some j →
    s.tr (rctx x r, k) = m.tl j
  tabE : ∀ x r k, t.recs x = some r → r.key = some k → r.status = .compromised →
    s.tr (rctx x r, k) = m.te (rctx x r, k)
  trOwn : ∀ c k v, s.tr (c, k) = some v → ∃ x r, t.recs x = some r ∧ r.key = some k ∧ rctx x r = c
  teOwn : ∀ c k v, m.te (c, k) = some v →
    ∃ x r, t.recs x = some r ∧ r.key = some k ∧ r.status = .compromised ∧ rctx x r = c
  tlLt : ∀ j v, m.tl j = some v → j < m.sh.steps

/-- The relation holds at the start. -/
theorem relFImp_init :
    RelFImp sp (ShareSt.init : ShareSt K V) initSt (MemoSt.init : MemoSt K V) := by
  refine ⟨rfl, rfl, wInv_initK sp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [initSt, KeyOfStatus, Mixed, ShareSt.init, MemoSt.init, WSt.init]

omit [Inhabited K] in
/-- A record of a completed session has a key under the statuses `KeyOfStatus`. -/
theorem key_isSome_of_completedW {t : St K} (hs : KeyOfStatus t) {x : Inst} {r : Rec K}
    (hx : t.recs x = some r) (hc : r.status = .completed) : r.key.isSome :=
  (hs x r hx).2 hc

/-- The key of the shadow of a record is defined when the key of the record is, under the
statuses `KeyOfStatus`. -/
theorem phCK_key_isNoneW {t : St K} (hs : KeyOfStatus t) {x : Inst} {r : Rec K}
    (hx : t.recs x = some r) : (Rec.phCK sp r).key.isNone = r.key.isNone := by
  by_cases hc : r.status = .completed
  · have := key_isSome_of_completedW hs hx hc
    cases hk : r.key <;> simp_all [Rec.phCK]
  · rw [phCK_of_not_completed sp hc]

/-- The key that `newKey` gives to an unexposed session in the shadow is the stand-in of the key
it gives in the state, under the statuses `KeyOfStatus`. -/
theorem newKeyVal_phCKW {t : St K} (hs : KeyOfStatus t) {x : Inst} {r : Rec K} (k kf : K)
    (hkf : sp.ph kf = sp.ph k) (he : ¬ Exposed (St.phCK sp t) x r) :
    newKeyVal (St.phCK sp t) x r k (sp.ph k) = sp.ph (newKeyVal t x r k kf) := by
  have he' : ¬ Exposed t x r := fun h => he ((exposed_phCK_iff sp t x r).mpr h)
  unfold newKeyVal
  simp only [he, he', ↓reduceIte, phCK_recs]
  rcases hp : t.recs (x.1, r.peer) with _ | p
  · exact hkf.symm
  · simp only [Option.map_some]
    have hiff : Partner x r (Rec.phCK sp p) ↔ Partner x r p := by
      obtain ⟨h4, h5, h6⟩ := phCK_fields sp p
      simp [Partner, h4, h5, h6]
    by_cases hpt : Partner x r p
    · have hc : p.status = .completed := hpt.2.2
      obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp (key_isSome_of_completedW hs hp hc)
      simp [hpt, Rec.phCK, hc, hkp]
      grind [Rec.phCK]
    · simp [hiff, hpt, hkf]

/-- The shadow commutes with `newKeyStep` under the statuses `KeyOfStatus`. -/
theorem newKeyStep_phCKW {t : St K} (hs : KeyOfStatus t) (x : Inst) (k kf : K)
    (hkf : sp.ph kf = sp.ph k) :
    newKeyStep (St.phCK sp t) x k (sp.ph k) = St.phCK sp (newKeyStep t x k kf) := by
  unfold newKeyStep
  rw [phCK_recs]
  rcases hx : t.recs x with _ | r
  · rfl
  · simp only [Option.map_some]
    rw [phCK_key_isNoneW sp hs hx]
    by_cases hk : r.key.isNone = true
    · have hnc : r.status ≠ .completed := fun hc => by
        have := key_isSome_of_completedW hs hx hc
        simp_all
      rw [phCK_of_not_completed sp hnc]
      simp only [hk, ↓reduceIte]
      rw [setRec_phCK]
      congr 1
      have hE := exposed_phCK_iff sp t x r
      by_cases he : Exposed t x r
      · have he' := hE.mpr he
        simp [he, he', newKeyVal, Rec.phCK]
      · have he' : ¬ Exposed (St.phCK sp t) x r := fun h => he (hE.mp h)
        rw [newKeyVal_phCKW sp hs k kf hkf he']
        simp [he, he', Rec.phCK]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]

/-- The shadow commutes with `newKeyFreshStep` under the statuses `KeyOfStatus`. -/
theorem newKeyFreshStep_phCKW {t : St K} (hs : KeyOfStatus t) (x : Inst) (k kf : K)
    (hkf : sp.ph kf = sp.ph k) :
    newKeyFreshStep (St.phCK sp t) x k (sp.ph k) = St.phCK sp (newKeyFreshStep t x k kf) := by
  unfold newKeyFreshStep
  rw [phCK_recs]
  rcases hx : t.recs x with _ | r
  · rfl
  · simp only [Option.map_some]
    rw [phCK_key_isNoneW sp hs hx]
    by_cases hk : r.key.isNone = true
    · have hnc : r.status ≠ .completed := fun hc => by
        have := key_isSome_of_completedW hs hx hc
        simp_all
      rw [phCK_of_not_completed sp hnc]
      simp only [hk, ↓reduceIte]
      rw [setRec_phCK]
      congr 1
      have hE := exposed_phCK_iff sp t x r
      by_cases he : Exposed t x r
      · have he' := hE.mpr he
        simp [he, he', Rec.phCK]
      · have he' : ¬ Exposed (St.phCK sp t) x r := fun h => he (hE.mp h)
        simp [he, he', Rec.phCK, hkf]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]

/-- The index of `newKey` does not depend on the keys, under the statuses `KeyOfStatus`. -/
theorem newKeyIx_phCKW {t : St K} (hs : KeyOfStatus t) (ix : Inst → Option ℕ) (n : ℕ) (x : Inst) :
    newKeyIx (St.phCK sp t) ix n x = newKeyIx t ix n x := by
  unfold newKeyIx
  simp only [phCK_recs]
  rcases hx : t.recs x with _ | r
  · rfl
  · simp only [Option.map_some, phCK_key_isNoneW sp hs hx, exposed_phCK, (phCK_fields sp r).2.1]
    rcases t.recs (x.1, r.peer) with _ | p
    · rfl
    · simp only [Option.map_some, partner_phCK]

/-- The index of `newKeyUnlinked` does not depend on the keys, under the statuses `KeyOfStatus`. -/
theorem newKeyFreshIx_phCKW {t : St K} (hs : KeyOfStatus t) (ix : Inst → Option ℕ) (n : ℕ)
    (x : Inst) : newKeyFreshIx (St.phCK sp t) ix n x = newKeyFreshIx t ix n x := by
  unfold newKeyFreshIx
  simp only [phCK_recs]
  rcases hx : t.recs x with _ | r
  · rfl
  · simp only [Option.map_some, phCK_key_isNoneW sp hs hx, exposed_phCK]

omit [Inhabited K] in
/-- A record of a completed session has a key under a static status. -/
theorem key_isSome_of_completed {t : St K} (hs : StatusOk t) {x : Inst} {r : Rec K}
    (hx : t.recs x = some r) (hc : r.status = .completed) : r.key.isSome :=
  key_isSome_of_completedW (keyOfStatus_of_statusOk hs) hx hc

/-- The key of the shadow of a record is defined when the key of the record is, under a static
status. -/
theorem phCK_key_isNone {t : St K} (hs : StatusOk t) {x : Inst} {r : Rec K}
    (hx : t.recs x = some r) : (Rec.phCK sp r).key.isNone = r.key.isNone :=
  phCK_key_isNoneW sp (keyOfStatus_of_statusOk hs) hx

/-- The key that `newKey` gives to an unexposed session in the shadow is the stand-in of the key
it gives in the state, for a fresh key `kf` with the stand-in of the proposal `k`. -/
theorem newKeyVal_phCK {t : St K} (hs : StatusOk t) {x : Inst} {r : Rec K} (k kf : K)
    (hkf : sp.ph kf = sp.ph k) (he : ¬ Exposed (St.phCK sp t) x r) :
    newKeyVal (St.phCK sp t) x r k (sp.ph k) = sp.ph (newKeyVal t x r k kf) :=
  newKeyVal_phCKW sp (keyOfStatus_of_statusOk hs) k kf hkf he

/-- The shadow commutes with `newKeyStep`, for a fresh key `kf` with the stand-in of the
proposal `k`, the stored key of a completed session being its stand-in. -/
theorem newKeyStep_phCK {t : St K} (hs : StatusOk t) (x : Inst) (k kf : K)
    (hkf : sp.ph kf = sp.ph k) :
    newKeyStep (St.phCK sp t) x k (sp.ph k) = St.phCK sp (newKeyStep t x k kf) :=
  newKeyStep_phCKW sp (keyOfStatus_of_statusOk hs) x k kf hkf

/-- The shadow commutes with `newKeyFreshStep`, for a fresh key `kf` with the stand-in of the
proposal `k`, the stored key of a completed session being its stand-in. -/
theorem newKeyFreshStep_phCK {t : St K} (hs : StatusOk t) (x : Inst) (k kf : K)
    (hkf : sp.ph kf = sp.ph k) :
    newKeyFreshStep (St.phCK sp t) x k (sp.ph k) = St.phCK sp (newKeyFreshStep t x k kf) :=
  newKeyFreshStep_phCKW sp (keyOfStatus_of_statusOk hs) x k kf hkf

/-- The index of `newKey` does not depend on the keys, under a static status. -/
theorem newKeyIx_phCK {t : St K} (hs : StatusOk t) (ix : Inst → Option ℕ) (n : ℕ) (x : Inst) :
    newKeyIx (St.phCK sp t) ix n x = newKeyIx t ix n x :=
  newKeyIx_phCKW sp (keyOfStatus_of_statusOk hs) ix n x

/-- The index of `newKeyUnlinked` does not depend on the keys, under a static status. -/
theorem newKeyFreshIx_phCK {t : St K} (hs : StatusOk t) (ix : Inst → Option ℕ) (n : ℕ)
    (x : Inst) : newKeyFreshIx (St.phCK sp t) ix n x = newKeyFreshIx t ix n x :=
  newKeyFreshIx_phCKW sp (keyOfStatus_of_statusOk hs) ix n x

/-- The shadow commutes with `impStepOf imp`: the step changes only a fresh session, which is
its own shadow. -/
theorem impStepOf_phCK (imp : Rec K → Bool) (t : St K) (x : Inst) :
    impStepOf imp (St.phCK sp t) x = St.phCK sp (impStepOf imp t x) := by
  rcases hx : t.recs x with _ | r
  · have h1 : (St.phCK sp t).recs x = none := by rw [phCK_recs, hx]; rfl
    simp only [impStepOf, h1, hx]
  · have h1 : (St.phCK sp t).recs x = some (Rec.phCK sp r) := by rw [phCK_recs, hx]; rfl
    by_cases hc : r.status = .completed
    · have hf : ¬ (r.status = .fresh ∧ r.key.isNone = true) := fun h => by
        rw [hc] at h; cases h.1
      have hf' : ¬ ((Rec.phCK sp r).status = .fresh ∧ (Rec.phCK sp r).key.isNone = true) :=
        fun h => by rw [(phCK_fields sp r).1, hc] at h; cases h.1
      simp only [impStepOf, impStep, h1, hx, hf, hf', ↓reduceIte, ite_self]
    · rw [phCK_of_not_completed sp hc] at h1
      have hnc : ({ r with status := .compromised } : Rec K).status ≠ .completed := by simp
      simp only [impStepOf, impStep, h1, hx]
      split_ifs <;> simp only [setRec_phCK, phCK_of_not_completed sp hnc]

omit [Inhabited K] in
/-- A state whose sessions with a key are sessions of `t` with that key has no mixed context
when `t` has none. -/
theorem not_mixed_of {t t' : St K} (h : ¬ Mixed t)
    (hk : ∀ y q, t'.recs y = some q → q.key.isSome → t.recs y = some q) : ¬ Mixed t' := by
  rintro ⟨x, y, rx, ry, k, hx, hy, hcx, hcy, hctx, hkx, hky⟩
  exact h ⟨x, y, rx, ry, k, hk x rx hx (by simp [hkx]), hk y ry hy (by simp [hky]), hcx, hcy,
    hctx, hkx, hky⟩

omit [Inhabited K] in
/-- The records after `setRec`. -/
theorem recs_setRec (t : St K) (x : Inst) (r : Rec K) (y : Inst) :
    (setRec t x r).recs y = if y = x then some r else t.recs y := by
  simp [setRec, Function.update_apply]

omit [Inhabited K] in
/-- `setRec` keeps the corruptions: unfolding lemma of `ExpC` at `setRec`. -/
theorem expC_setRec (t : St K) (x : Inst) (r : Rec K) (y : Inst) (q : Rec K) :
    ExpC (setRec t x r) y q ↔ ExpC t y q := Iff.rfl

namespace RelF

variable {s s' : ShareSt K V} {t : St K} {m m' : MemoSt K V}

omit [Inhabited K] in
/-- A session with a key is not the session `x` without a key. -/
theorem ne_of_key {x y : Inst} {r q : Rec K} (hx : t.recs x = some r) (hk : r.key = none)
    (hy : t.recs y = some q) {k : K} (hq : q.key = some k) : y ≠ x := by
  rintro rfl
  rw [hx] at hy
  cases hy
  simp_all

omit [Inhabited K] in
/-- Static statuses after an exposed session receives the key `k` and the status
compromised. -/
theorem statusOk_setRec_compromised (hs : StatusOk t) {x : Inst} {r : Rec K} (hE : ExpC t x r)
    (k : K) : StatusOk (setRec t x { r with key := some k, status := .compromised }) := by
  intro y q hy
  rw [recs_setRec] at hy
  split_ifs at hy with hyx
  · subst hyx
    cases hy
    have he' : ExpC (setRec t y { r with key := some k, status := .compromised }) y
        { r with key := some k, status := .compromised } := hE
    simp [he']
  · exact hs y q hy

omit [Inhabited K] in
/-- Static statuses after an unexposed session receives the key `k` and the status
completed. -/
theorem statusOk_setRec_completed (hs : StatusOk t) {x : Inst} {r : Rec K} (hE : ¬ ExpC t x r)
    (k : K) : StatusOk (setRec t x { r with key := some k, status := .completed }) := by
  intro y q hy
  rw [recs_setRec] at hy
  split_ifs at hy with hyx
  · subst hyx
    cases hy
    have he' : ¬ ExpC (setRec t y { r with key := some k, status := .completed }) y
        { r with key := some k, status := .completed } := hE
    simp [he']
  · exact hs y q hy

end RelF

omit [Inhabited K] in
/-- Static statuses exclude a mixed context: two sessions of one context are exposed
together. -/
theorem not_mixed_of_statusOk {t : St K} (h : StatusOk t) : ¬ Mixed t := by
  rintro ⟨x, y, rx, ry, k, hx, hy, hcx, hcy, hctx, hkx, hky⟩
  have h1 := h x rx hx
  have h2 := h y ry hy
  have he := expC_of_rctx_eq (t := t) hctx
  grind

namespace RelFK

variable {sp} {s : ShareSt K V} {t : St K} {m : MemoSt K V}

/-- The relation `RelFK sp` of the static case is an instance of `RelFImp sp`. -/
theorem toImp (h : RelFK sp s t m) : RelFImp sp s t m where
  pend := h.pend
  sh := h.sh
  winv := h.winv
  who := h.who
  status := keyOfStatus_of_statusOk h.status
  sep := not_mixed_of_statusOk h.status
  link := h.link
  nocoll := h.nocoll
  tabC := h.tabC
  tabE := h.tabE
  trOwn := h.trOwn
  teOwn := h.teOwn
  tlLt := h.tlLt

end RelFK

namespace RelFImp

open RelF (ne_of_key)

variable {sp} {s s' : ShareSt K V} {t t' : St K} {m m' : MemoSt K V}

/-- The relation `RelFImp sp` at a state with static statuses is the relation `RelFK sp`. -/
theorem toFK (h : RelFImp sp s t m) (hs : StatusOk t) : RelFK sp s t m where
  pend := h.pend
  sh := h.sh
  winv := h.winv
  who := h.who
  status := hs
  link := h.link
  nocoll := h.nocoll
  tabC := h.tabC
  tabE := h.tabE
  trOwn := h.trOwn
  teOwn := h.teOwn
  tlLt := h.tlLt

/-- A key index belongs to a completed session below the number of activations. -/
theorem ix_some (h : RelFImp sp s t m) {y : Inst} {j : ℕ} (hj : m.sh.ix y = some j) :
    j < m.sh.steps ∧ ∃ r, t.recs y = some r ∧ r.status = .completed := by
  obtain ⟨hlt, r, hr, hc⟩ := h.winv.1 y j hj
  rw [h.sh, phCK_recs] at hr
  obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨hlt, r', hr', by rwa [(phCK_fields sp r').1] at hc⟩

/-- A completed session has a key index. -/
theorem ix_of_completed (h : RelFImp sp s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hc : r.status = .completed) : ∃ j, m.sh.ix y = some j := by
  have hr : m.sh.st.recs y = some (Rec.phCK sp r) := by rw [h.sh, phCK_recs, hy]; rfl
  obtain ⟨j, hj, -⟩ := h.winv.2 y _ hr (by rw [(phCK_fields sp r).1]; exact hc)
  exact ⟨j, hj⟩

/-- A session that did not complete has no key index. -/
theorem ix_none (h : RelFImp sp s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hc : r.status ≠ .completed) : m.sh.ix y = none := by
  cases hj : m.sh.ix y with
  | none => rfl
  | some j =>
    obtain ⟨-, r', hr', hc'⟩ := h.ix_some hj
    rw [hy] at hr'
    cases hr'
    exact absurd hc' hc

/-- A session without a key did not complete. -/
theorem not_completed_of_none (h : RelFImp sp s t m) {y : Inst} {r : Rec K}
    (hy : t.recs y = some r) (hk : r.key = none) : r.status ≠ .completed := fun hc => by
  have := key_isSome_of_completedW h.status hy hc
  simp [hk] at this

/-- A session with a key that did not complete is compromised. -/
theorem compromised_of_keyed (h : RelFImp sp s t m) {y : Inst} {r : Rec K}
    (hy : t.recs y = some r) {k : K} (hk : r.key = some k) (hc : r.status ≠ .completed) :
    r.status = .compromised := by
  have h1 := (h.status y r hy).1
  cases hs : r.status
  · exact absurd (h1 hs) (by simp [hk])
  · rfl
  · exact absurd hs hc

/-- **The frame of an event that changes neither the sessions nor the transcripts.** -/
theorem frame (h : RelFImp sp s t m) (hrecs : t'.recs = t.recs)
    (hsh : m'.sh.st = St.phCK sp t') (hw : WInvK sp m'.sh) (hix : m'.sh.ix = m.sh.ix)
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFImp sp s' t' m' where
  pend := hpend
  sh := hsh
  winv := hw
  who x := by rw [hwho, hrecs]; exact h.who x
  status x r hx := h.status x r (hrecs ▸ hx)
  sep := not_mixed_of h.sep fun y q hy _ => hrecs ▸ hy
  link x y rx ry j hx hy := by
    rw [hrecs] at hx hy; rw [hix]; exact h.link x y rx ry j hx hy
  nocoll x y rx ry hx hy := by
    rw [hrecs] at hx hy; rw [hix]; exact h.nocoll x y rx ry hx hy
  tabC x r k j hx := by rw [hrecs] at hx; rw [hix, htr, htl]; exact h.tabC x r k j hx
  tabE x r k hx := by rw [hrecs] at hx; rw [htr, hte]; exact h.tabE x r k hx
  trOwn c k v hv := by rw [htr] at hv; rw [hrecs]; exact h.trOwn c k v hv
  teOwn c k v hv := by rw [hte] at hv; rw [hrecs]; exact h.teOwn c k v hv
  tlLt j v hv := by rw [htl] at hv; exact (h.tlLt j v hv).trans_le hsteps

/-- **A session without a key changes its status**: the record of the session `x` without a key
is replaced by a record without a key that did not complete, with the same peer and role. -/
theorem setKeyless (h : RelFImp sp s t m) {x : Inst} {r r' : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hk' : r'.key = none) (hc' : r'.status ≠ .completed)
    (hpr : r'.peer = r.peer ∧ r'.role = r.role)
    (hsh : m'.sh.st = St.phCK sp (setRec t x r')) (hw : WInvK sp m'.sh)
    (hix : m'.sh.ix = m.sh.ix) (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl)
    (hte : m'.te = m.te) (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFImp sp s' (setRec t x r') m' := by
  have hix0 : m.sh.ix x = none := h.ix_none hx (h.not_completed_of_none hx hk)
  have hold : ∀ y q, (setRec t x r').recs y = some q → q.key.isSome →
      y ≠ x ∧ t.recs y = some q := fun y q hy hq => by
    rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · cases hy; simp [hk'] at hq
    · exact ⟨hyx, hy⟩
  have hctx : rctx x r' = rctx x r := by simp [rctx, hpr.1, hpr.2]
  refine ⟨hpend, hsh, hw, fun y => ?_, fun y q hy => ?_,
    not_mixed_of h.sep fun y q hy hq => (hold y q hy hq).2, fun y z ry rz j hy hz hjy hjz => ?_,
    fun y z ry rz hy hz hcy hcz => ?_, fun y q k' j hy hk'' hj => ?_, fun y q k' hy hkq hcq => ?_,
    fun c k' v hv => ?_, fun c k' v hv => ?_, fun j v hv => ?_⟩
  · rw [hwho, recs_setRec]
    split_ifs with hyx
    · subst hyx; rw [h.who, hx]; simp [hpr.1, hpr.2]
    · exact h.who y
  · rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · cases hy; exact ⟨fun _ => hk', fun hc => absurd hc hc'⟩
    · exact h.status y q hy
  · rw [hix] at hjy hjz
    have hyx : y ≠ x := fun e => by subst e; simp [hix0] at hjy
    have hzx : z ≠ x := fun e => by subst e; simp [hix0] at hjz
    simp only [recs_setRec, hyx, hzx, ↓reduceIte] at hy hz
    exact h.link y z ry rz j hy hz hjy hjz
  · rw [recs_setRec] at hy hz
    split_ifs at hy hz with hyx hzx hzx
    · cases hy; exact absurd hcy hc'
    · cases hy; exact absurd hcy hc'
    · cases hz; exact absurd hcz hc'
    · rw [hix]; exact h.nocoll y z ry rz hy hz hcy hcz
  · obtain ⟨-, hy'⟩ := hold y q hy (by simp [hk''])
    rw [htr, htl, hix] at *
    exact h.tabC y q k' j hy' hk'' hj
  · obtain ⟨-, hy'⟩ := hold y q hy (by simp [hkq])
    rw [htr, hte]
    exact h.tabE y q k' hy' hkq hcq
  · rw [htr] at hv
    obtain ⟨z, rz, hz, hzk, hzc⟩ := h.trOwn c k' v hv
    have hzx := ne_of_key hx hk hz hzk
    exact ⟨z, rz, by simp only [recs_setRec, hzx, ↓reduceIte]; exact hz, hzk, hzc⟩
  · rw [hte] at hv
    obtain ⟨z, rz, hz, hzk, hzs, hzc⟩ := h.teOwn c k' v hv
    have hzx := ne_of_key hx hk hz hzk
    exact ⟨z, rz, by simp only [recs_setRec, hzx, ↓reduceIte]; exact hz, hzk, hzs, hzc⟩
  · rw [htl] at hv; exact (h.tlLt j v hv).trans_le hsteps

/-- **Delivery to an exposed session**: the session `x` without a key receives the adversary key
`k` and is compromised, into a state without a mixed context. -/
theorem deliverE (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (k : K)
    (hm : ¬ Mixed (setRec t x { r with key := some k, status := .compromised }))
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some k, status := .compromised }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = m.sh.ix) (hsteps : m.sh.steps ≤ m'.sh.steps)
    (htl : m'.tl = m.tl) (hte : m'.te = m.te) (hpend : m'.pend = []) (hwho : s'.who = s.who)
    (htr : s'.tr = s.tr) :
    RelFImp sp s' (setRec t x { r with key := some k, status := .compromised }) m' := by
  have hix0 : m.sh.ix x = none := h.ix_none hx (h.not_completed_of_none hx hk)
  have hc : rctx x { r with key := some k, status := .compromised } = rctx x r := rfl
  refine ⟨hpend, hsh, hw, fun y => ?_, fun y q hy => ?_, hm, fun y z ry rz j hy hz hjy hjz => ?_,
    fun y z ry rz hy hz hcy hcz => ?_, fun y q k' j hy hk' hj => ?_, fun y q k' hy hk' hcq => ?_,
    fun c k' v hv => ?_, fun c k' v hv => ?_, fun j v hv => ?_⟩
  · rw [hwho, recs_setRec]
    split_ifs with hyx
    · subst hyx; rw [h.who, hx]; rfl
    · exact h.who y
  · rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · cases hy
      simp
    · exact h.status y q hy
  · rw [hix] at hjy hjz
    have hyx : y ≠ x := fun e => by subst e; simp [hix0] at hjy
    have hzx : z ≠ x := fun e => by subst e; simp [hix0] at hjz
    simp only [recs_setRec, hyx, ↓reduceIte] at hy
    simp only [recs_setRec, hzx, ↓reduceIte] at hz
    exact h.link y z ry rz j hy hz hjy hjz
  · rw [recs_setRec] at hy hz
    split_ifs at hy hz with hyx hzx hzx
    · cases hy; simp at hcy
    · cases hy; simp at hcy
    · cases hz; simp at hcz
    · rw [hix]; exact h.nocoll y z ry rz hy hz hcy hcz
  · rw [hix] at hj
    have hyx : y ≠ x := fun e => by subst e; simp [hix0] at hj
    simp only [recs_setRec, hyx, ↓reduceIte] at hy
    rw [htr, htl]; exact h.tabC y q k' j hy hk' hj
  · rw [htr, hte]
    rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · subst hyx
      cases hy
      simp only [Option.some.injEq] at hk'
      subst hk'
      rw [hc]
      cases hv : m.te (rctx y r, k) with
      | some v =>
        obtain ⟨z, rz, hz, hzk, hzc, hzx⟩ := h.teOwn _ _ v hv
        rw [← hzx, h.tabE z rz k hz hzk hzc, hzx]
        exact hv
      | none =>
        cases hs' : s.tr (rctx y r, k) with
        | none => rfl
        | some v =>
          obtain ⟨z, rz, hz, hzk, hzx⟩ := h.trOwn _ _ v hs'
          have hzne := ne_of_key hx hk hz hzk
          by_cases hzc : rz.status = .completed
          · refine absurd ⟨z, y, rz, { r with key := some k, status := .compromised }, k, ?_,
              by simp [recs_setRec], hzc, rfl, hzx, hzk, rfl⟩ hm
            simp only [recs_setRec, hzne, ↓reduceIte]
            exact hz
          · have := h.tabE z rz k hz hzk (h.compromised_of_keyed hz hzk hzc)
            rw [hzx, hs', hv] at this
            cases this
    · exact h.tabE y q k' hy hk' hcq
  · rw [htr] at hv
    obtain ⟨z, rz, hz, hzk, hzc⟩ := h.trOwn c k' v hv
    have hzx := ne_of_key hx hk hz hzk
    exact ⟨z, rz, by simp only [recs_setRec, hzx, ↓reduceIte]; exact hz, hzk, hzc⟩
  · rw [hte] at hv
    obtain ⟨z, rz, hz, hzk, hzs, hzc⟩ := h.teOwn c k' v hv
    have hzx := ne_of_key hx hk hz hzk
    exact ⟨z, rz, by simp only [recs_setRec, hzx, ↓reduceIte]; exact hz, hzk, hzs, hzc⟩
  · rw [htl] at hv; exact (h.tlLt j v hv).trans_le hsteps

/-- **Delivery to an unexposed session**: the session `x` without a key receives the key `kx`
at the key index `jx` and completes, where the sessions of the key index `jx` are in the
context of `x` with the key `kx`, a completed session of that context with the key `kx` has
the key index `jx`, and the transcripts at `kx` and at `jx` agree. -/
theorem deliverU (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (kx : K) (jx : ℕ)
    (hlinkx : ∀ y q, t.recs y = some q → m.sh.ix y = some jx →
      rctx y q = rctx x r ∧ q.key = some kx)
    (hcoll : ∀ y q, t.recs y = some q → q.status = .completed → rctx y q = rctx x r →
      q.key = some kx → m.sh.ix y = some jx)
    (htab : s.tr (rctx x r, kx) = m.tl jx)
    (hm : ¬ Mixed (setRec t x { r with key := some kx, status := .completed }))
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some kx, status := .completed }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some jx))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFImp sp s' (setRec t x { r with key := some kx, status := .completed }) m' := by
  have hc : rctx x { r with key := some kx, status := .completed } = rctx x r := rfl
  have hixy : ∀ y, y ≠ x → m'.sh.ix y = m.sh.ix y := fun y hy => by
    rw [hix, Function.update_of_ne hy]
  have hixx : m'.sh.ix x = some jx := by rw [hix, Function.update_self]
  refine ⟨hpend, hsh, hw, fun y => ?_, fun y q hy => ?_, hm, fun y z ry rz j hy hz hjy hjz => ?_,
    fun y z ry rz hy hz hcy hcz hctx hkey => ?_, fun y q k' j hy hk' hj => ?_,
    fun y q k' hy hk' hcq => ?_, fun c k' v hv => ?_, fun c k' v hv => ?_, fun j v hv => ?_⟩
  · rw [hwho, recs_setRec]
    split_ifs with hyx
    · subst hyx; rw [h.who, hx]; rfl
    · exact h.who y
  · rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · cases hy
      simp
    · exact h.status y q hy
  · rw [recs_setRec] at hy hz
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx hzx; simp only [↓reduceIte] at hy hz; cases hy; cases hz
      exact ⟨rfl, rfl⟩
    · subst hyx
      simp only [↓reduceIte, hzx] at hy hz
      cases hy
      rw [hixx] at hjy; cases hjy
      rw [hixy z hzx] at hjz
      obtain ⟨h1, h2⟩ := hlinkx z rz hz hjz
      exact ⟨by rw [hc, h1], by rw [h2]⟩
    · subst hzx
      simp only [↓reduceIte, hyx] at hy hz
      cases hz
      rw [hixx] at hjz; cases hjz
      rw [hixy y hyx] at hjy
      obtain ⟨h1, h2⟩ := hlinkx y ry hy hjy
      exact ⟨by rw [hc, h1], by rw [h2]⟩
    · simp only [hyx, hzx, ↓reduceIte] at hy hz
      rw [hixy y hyx] at hjy
      rw [hixy z hzx] at hjz
      exact h.link y z ry rz j hy hz hjy hjz
  · rw [recs_setRec] at hy hz
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx hzx; rfl
    · subst hyx
      simp only [↓reduceIte, hzx] at hy hz
      cases hy
      rw [hixx, hixy z hzx]
      exact (hcoll z rz hz hcz (by rw [← hctx, hc]) (by rw [← hkey])).symm
    · subst hzx
      simp only [↓reduceIte, hyx] at hy hz
      cases hz
      rw [hixx, hixy y hyx]
      exact hcoll y ry hy hcy (by rw [hctx, hc]) (by rw [hkey])
    · simp only [hyx, hzx, ↓reduceIte] at hy hz
      rw [hixy y hyx, hixy z hzx]
      exact h.nocoll y z ry rz hy hz hcy hcz hctx hkey
  · rw [htr, htl]
    rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · subst hyx
      cases hy
      simp only [Option.some.injEq] at hk'
      subst hk'
      rw [hixx] at hj
      cases hj
      exact htab
    · rw [hixy y hyx] at hj
      exact h.tabC y q k' j hy hk' hj
  · rw [htr, hte]
    rw [recs_setRec] at hy
    split_ifs at hy with hyx
    · subst hyx; cases hy; simp at hcq
    · exact h.tabE y q k' hy hk' hcq
  · rw [htr] at hv
    obtain ⟨z, rz, hz, hzk, hzc⟩ := h.trOwn c k' v hv
    have hzx := ne_of_key hx hk hz hzk
    exact ⟨z, rz, by simp only [recs_setRec, hzx, ↓reduceIte]; exact hz, hzk, hzc⟩
  · rw [hte] at hv
    obtain ⟨z, rz, hz, hzk, hzs, hzc⟩ := h.teOwn c k' v hv
    have hzx := ne_of_key hx hk hz hzk
    exact ⟨z, rz, by simp only [recs_setRec, hzx, ↓reduceIte]; exact hz, hzk, hzs, hzc⟩
  · rw [htl] at hv; exact (h.tlLt j v hv).trans_le hsteps

/-- Delivery of a key at a new key index to an unexposed session, when no completed session of
its context has that key. -/
theorem deliverFresh (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (kx : K)
    (hfree : ∀ y q, t.recs y = some q → q.status = .completed → rctx y q = rctx x r →
      q.key ≠ some kx)
    (hm : ¬ Mixed (setRec t x { r with key := some kx, status := .completed }))
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some kx, status := .completed }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some m.sh.steps))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFImp sp s' (setRec t x { r with key := some kx, status := .completed }) m' := by
  refine h.deliverU hx hk kx m.sh.steps (fun y q _ hj => ?_)
    (fun y q hy hc hctx hkey => absurd hkey (hfree y q hy hc hctx)) ?_ hm hsh hw hix hsteps htl hte
    hpend hwho htr
  · exact absurd (h.ix_some hj).1 (lt_irrefl _)
  · have htl0 : m.tl m.sh.steps = none := by
      cases hv : m.tl m.sh.steps with
      | none => rfl
      | some v => exact absurd (h.tlLt _ v hv) (lt_irrefl _)
    rw [htl0]
    cases hv : s.tr (rctx x r, kx) with
    | none => rfl
    | some v =>
      obtain ⟨z, rz, hz, hzk, hzc⟩ := h.trOwn _ _ v hv
      by_cases hzs : rz.status = .completed
      · exact absurd hzk (hfree z rz hz hzs hzc)
      · have hzne := ne_of_key hx hk hz hzk
        refine absurd ⟨x, z, { r with key := some kx, status := .completed }, rz, kx,
          by simp [recs_setRec], ?_, rfl,
          h.compromised_of_keyed hz hzk hzs, hzc.symm, rfl, hzk⟩ hm
        simp only [recs_setRec, hzne, ↓reduceIte]
        exact hz

/-- Delivery of the key of the completed partner at its key index to an unexposed session. -/
theorem deliverLink (h : RelFImp sp s t m) {x : Inst} {r p : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hp : t.recs (x.1, r.peer) = some p)
    (hpt : Partner x r p) {kp : K} (hpk : p.key = some kp) {jp : ℕ}
    (hjp : m.sh.ix (x.1, r.peer) = some jp)
    (hm : ¬ Mixed (setRec t x { r with key := some kp, status := .completed }))
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some kp, status := .completed }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some jp))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFImp sp s' (setRec t x { r with key := some kp, status := .completed }) m' := by
  have hctx := rctx_partner hpt
  refine h.deliverU hx hk kp jp (fun y q hy hj => ?_) (fun y q hy hc hctx' hkey => ?_) ?_ hm hsh
    hw hix hsteps htl hte hpend hwho htr
  · obtain ⟨h1, h2⟩ := h.link y _ q p jp hy hp hj hjp
    exact ⟨h1.trans hctx, h2.trans hpk⟩
  · rw [h.nocoll y _ q p hy hp hc hpt.2.2 (hctx'.trans hctx.symm) (hkey.trans hpk.symm), hjp]
  · rw [← hctx]; exact h.tabC _ p kp jp hp hpk hjp

end RelFImp

namespace RelFK

variable {sp} {s : ShareSt K V} {t : St K} {m : MemoSt K V}

/-- A key index belongs to a completed session below the number of activations. -/
theorem ix_some (h : RelFK sp s t m) {y : Inst} {j : ℕ} (hj : m.sh.ix y = some j) :
    j < m.sh.steps ∧ ∃ r, t.recs y = some r ∧ r.status = .completed :=
  h.toImp.ix_some hj

/-- A completed session has a key index. -/
theorem ix_of_completed (h : RelFK sp s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hc : r.status = .completed) : ∃ j, m.sh.ix y = some j :=
  h.toImp.ix_of_completed hy hc

/-- A session that did not complete has no key index. -/
theorem ix_none (h : RelFK sp s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hc : r.status ≠ .completed) : m.sh.ix y = none :=
  h.toImp.ix_none hy hc

theorem status_keyed (h : RelFK sp s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    {k : K} (hk : r.key = some k) :
    r.status = if ExpC t y r then .compromised else .completed := by
  have := h.status y r hy
  simpa [hk] using this

/-- A session without a key is fresh. -/
theorem status_none (h : RelFK sp s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hk : r.key = none) : r.status = .fresh := by
  have := h.status y r hy
  simpa [hk] using this

/-- Two sessions of one context with keys have one status. -/
theorem status_eq (h : RelFK sp s t m) {x y : Inst} {rx ry : Rec K} (hx : t.recs x = some rx)
    (hy : t.recs y = some ry) {kx ky : K} (hkx : rx.key = some kx) (hky : ry.key = some ky)
    (hc : rctx x rx = rctx y ry) : rx.status = ry.status := by
  rw [h.status_keyed hx hkx, h.status_keyed hy hky]
  by_cases he : ExpC t x rx
  · have := (expC_of_rctx_eq (t := t) hc).mp he
    simp [he, this]
  · have : ¬ ExpC t y ry := fun h' => he ((expC_of_rctx_eq hc).mpr h')
    simp [he, this]

/-- **The frame of an event that changes neither the sessions nor the transcripts.** -/
theorem frame {s' : ShareSt K V} {t' : St K} {m' : MemoSt K V} (h : RelFK sp s t m)
    (hrecs : t'.recs = t.recs) (hsh : m'.sh.st = St.phCK sp t') (hw : WInvK sp m'.sh)
    (hix : m'.sh.ix = m.sh.ix) (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl)
    (hte : m'.te = m.te) (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr)
    (hstat : StatusOk t') : RelFK sp s' t' m' :=
  (h.toImp.frame hrecs hsh hw hix hsteps htl hte hpend hwho htr).toFK hstat

end RelFK

namespace RelFK

open RelF (ne_of_key)

variable {sp} {s s' : ShareSt K V} {t : St K} {m m' : MemoSt K V}

/-- **Delivery to an exposed session**: the session `x` without a key receives the adversary key
`k` and is compromised. -/
theorem deliverE (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ExpC t x r) (k : K)
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some k, status := .compromised }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = m.sh.ix) (hsteps : m.sh.steps ≤ m'.sh.steps)
    (htl : m'.tl = m.tl) (hte : m'.te = m.te) (hpend : m'.pend = []) (hwho : s'.who = s.who)
    (htr : s'.tr = s.tr) :
    RelFK sp s' (setRec t x { r with key := some k, status := .compromised }) m' :=
  have hs := RelF.statusOk_setRec_compromised h.status hE k
  have hm := not_mixed_of_statusOk hs
  (h.toImp.deliverE hx hk k hm hsh hw hix hsteps htl hte hpend hwho htr).toFK hs

/-- **Delivery to an unexposed session**: the session `x` without a key receives the key `kx`
at the key index `jx` and completes, where the sessions of the key index `jx` are in the
context of `x` with the key `kx`, a completed session of that context with the key `kx` has
the key index `jx`, and the transcripts at `kx` and at `jx` agree. -/
theorem deliverU (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ¬ ExpC t x r) (kx : K) (jx : ℕ)
    (hlinkx : ∀ y q, t.recs y = some q → m.sh.ix y = some jx →
      rctx y q = rctx x r ∧ q.key = some kx)
    (hcoll : ∀ y q, t.recs y = some q → q.status = .completed → rctx y q = rctx x r →
      q.key = some kx → m.sh.ix y = some jx)
    (htab : s.tr (rctx x r, kx) = m.tl jx)
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some kx, status := .completed }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some jx))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFK sp s' (setRec t x { r with key := some kx, status := .completed }) m' :=
  have hs := RelF.statusOk_setRec_completed h.status hE kx
  have hm := not_mixed_of_statusOk hs
  (h.toImp.deliverU hx hk kx jx hlinkx hcoll htab hm hsh hw hix hsteps htl hte hpend hwho
    htr).toFK hs

/-- Delivery of a key at a new key index to an unexposed session, when no completed session of
its context has that key. -/
theorem deliverFresh (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ¬ ExpC t x r) (kx : K)
    (hfree : ∀ y q, t.recs y = some q → q.status = .completed → rctx y q = rctx x r →
      q.key ≠ some kx)
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some kx, status := .completed }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some m.sh.steps))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFK sp s' (setRec t x { r with key := some kx, status := .completed }) m' :=
  have hs := RelF.statusOk_setRec_completed h.status hE kx
  have hm := not_mixed_of_statusOk hs
  (h.toImp.deliverFresh hx hk kx hfree hm hsh hw hix hsteps htl hte hpend hwho htr).toFK hs

/-- Delivery of the key of the completed partner at its key index to an unexposed session. -/
theorem deliverLink (h : RelFK sp s t m) {x : Inst} {r p : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ¬ ExpC t x r) (hp : t.recs (x.1, r.peer) = some p)
    (hpt : Partner x r p) {kp : K} (hpk : p.key = some kp) {jp : ℕ}
    (hjp : m.sh.ix (x.1, r.peer) = some jp)
    (hsh : m'.sh.st = St.phCK sp (setRec t x { r with key := some kp, status := .completed }))
    (hw : WInvK sp m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some jp))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelFK sp s' (setRec t x { r with key := some kp, status := .completed }) m' :=
  have hs := RelF.statusOk_setRec_completed h.status hE kp
  have hm := not_mixed_of_statusOk hs
  (h.toImp.deliverLink hx hk hp hpt hpk hjp hm hsh hw hix hsteps htl hte hpend hwho htr).toFK hs

end RelFK


/-- The state of `F_AKE` with unlinked delivery after the adversary event `a` with the fresh
key `kf`. -/
def advSt (t : St K) : AEv K → K → St K
  | .idle, _ => t
  | .poll, _ => (pollStep t).1
  | .corrupt pid, _ => corruptStep t pid
  | .impersonate _ _, _ => t
  | .newKey sid pid k, kf => newKeyStep t (sid, pid) k kf
  | .newKeyUnlinked sid pid k, kf => newKeyFreshStep t (sid, pid) k kf

/-- **The collision of an unlinked delivery**: `newKeyUnlinked` at a session whose partner
completed with the fresh key `kf`. -/
def Collides (t : St K) : AEv K → K → Prop
  | .newKeyUnlinked sid pid _, kf => ∃ r p, t.recs (sid, pid) = some r ∧
      t.recs (sid, r.peer) = some p ∧ Partner (sid, pid) r p ∧ p.key = some kf
  | _, _ => False

namespace RelF

variable {t : St K}

omit [Inhabited K] in
/-- The state of `newKeyStep` at a session without a key. -/
theorem newKeyStep_eq {x : Inst} {r : Rec K} (hx : t.recs x = some r) (hk : r.key = none)
    (k kf : K) : newKeyStep t x k kf = setRec t x
      { r with key := some (newKeyVal t x r k kf),
               status := if Exposed t x r then .compromised else .completed } := by
  simp [newKeyStep, hx, hk]

omit [Inhabited K] in
/-- The state of `newKeyFreshStep` at a session without a key. -/
theorem newKeyFreshStep_eq {x : Inst} {r : Rec K} (hx : t.recs x = some r) (hk : r.key = none)
    (k kf : K) : newKeyFreshStep t x k kf = setRec t x
      { r with key := some (if Exposed t x r then k else kf),
               status := if Exposed t x r then .compromised else .completed } := by
  simp [newKeyFreshStep, hx, hk]

omit [Inhabited K] in
/-- The status of a session by its exposure, transported along an equivalence of exposures. -/
theorem status_congr {t t' : St K} {y : Inst} {q : Rec K}
    (hs : q.status = if q.key.isSome then (if ExpC t y q then .compromised else .completed)
      else .fresh) (he : ExpC t' y q ↔ ExpC t y q) :
    q.status = if q.key.isSome then (if ExpC t' y q then .compromised else .completed)
      else .fresh := by
  by_cases hq : ExpC t y q
  · have hq' := he.mpr hq
    simp only [hq, ↓reduceIte] at hs
    simp only [hq', ↓reduceIte]
    exact hs
  · have hq' : ¬ ExpC t' y q := fun h' => hq (he.mp h')
    simp only [hq, ↓reduceIte] at hs
    simp only [hq', ↓reduceIte]
    exact hs

omit [Inhabited K] in
/-- A state with the sessions of `t` and the exposures of `t` has static statuses when `t` has. -/
theorem statusOk_of {t t' : St K} (hs : StatusOk t) (hrecs : t'.recs = t.recs)
    (he : ∀ y q, t.recs y = some q → (ExpC t' y q ↔ ExpC t y q)) : StatusOk t' := by
  intro y q hy
  rw [hrecs] at hy
  exact status_congr (hs y q hy) (he y q hy)

omit [Inhabited K] in
/-- `pollStep` keeps the corruptions. -/
theorem pollStep_corrupt (t : St K) : (pollStep t).1.corrupt = t.corrupt := by
  unfold pollStep; split <;> rfl

end RelF

namespace RelFK

open RelF (ne_of_key newKeyStep_eq newKeyFreshStep_eq status_congr statusOk_of pollStep_corrupt)

variable {sp} {s : ShareSt K V} {t : St K} {m : MemoSt K V}

/-- The shadow after an adversary event is the shadow of the state after the event, for a fresh
key `kf` with the stand-in of the proposal. -/
theorem shadow_adv (h : RelFK sp s t m) (a : AEv K) (kf : K)
    (hkf : sp.ph kf = sp.ph (propOf (.inr a : HEv ⊕ AEv K))) :
    (wNextK sp m.sh (.inr a) (sp.ph (propOf (.inr a)))).st = St.phCK sp (advSt t a kf) := by
  cases a with
  | idle => exact h.sh
  | poll =>
    change (pollStep m.sh.st).1 = _
    rw [h.sh, pollStep_phCK]; rfl
  | corrupt pid =>
    change corruptStep m.sh.st pid = _
    rw [h.sh]; rfl
  | impersonate sid pid =>
    change impStepOf (fun _ => false) m.sh.st (sid, pid) = _
    rw [impStepOf_false, h.sh]; rfl
  | newKey sid pid k =>
    change newKeyStep m.sh.st (sid, pid) k (sp.ph k) = _
    rw [h.sh]; exact newKeyStep_phCK sp h.status _ _ _ hkf
  | newKeyUnlinked sid pid k =>
    change newKeyFreshStep m.sh.st (sid, pid) k (sp.ph k) = _
    rw [h.sh]; exact newKeyFreshStep_phCK sp h.status _ _ _ hkf

/-- **The relation after an adversary event of `F_AKEK`**: an admissible event without a
collision keeps the relation, with the shadow advanced by the event, for a fresh key `kf` with
the stand-in of the proposal. -/
theorem adv (h : RelFK sp s t m) (a : AEv K) (ha : Admissible t a) (kf : K)
    (hkf : sp.ph kf = sp.ph (propOf (.inr a : HEv ⊕ AEv K))) (hc' : ¬ Collides t a kf) :
    RelFK sp { s with cur := none } (advSt t a kf)
      { m with sh := wNextK sp m.sh (.inr a) (sp.ph (propOf (.inr a))) } := by
  have hsh := h.shadow_adv a kf hkf
  have hw : WInvK sp (wNextK sp m.sh (.inr a) (sp.ph (propOf (.inr a)))) :=
    wInv_nextK sp h.winv _ _ fun _ => congrArg (sp.key default) (sp.dat_ph _)
  have hsteps : m.sh.steps ≤ (wNextK sp m.sh (.inr a) (sp.ph (propOf (.inr a)))).steps :=
    Nat.le_add_right _ _
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid, k⟩ | ⟨sid, pid, k⟩
  · exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl h.status
  · refine h.frame (pollStep_recs t) hsh hw rfl hsteps rfl rfl h.pend rfl rfl
      (statusOk_of h.status (pollStep_recs t) fun y q _ => ?_)
    simp only [advSt, ExpC, pollStep_corrupt]
  · refine h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl
      (statusOk_of h.status rfl fun y q hy => ?_)
    obtain ⟨h1, h2⟩ := ha y q hy
    simp only [advSt, ExpC, corruptStep, Function.update_of_ne h1, Function.update_of_ne h2]
  · exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl h.status
  · -- newKey
    have hix' : (wNextK sp m.sh (.inr (.newKey sid pid k))
        (sp.ph (propOf (.inr (.newKey sid pid k))))).ix =
        newKeyIx t m.sh.ix m.sh.steps (sid, pid) := by
      change newKeyIx m.sh.st m.sh.ix m.sh.steps (sid, pid) = _
      rw [h.sh, newKeyIx_phCK sp h.status]
    change RelFK sp _ (newKeyStep t (sid, pid) k kf) _
    change _ = St.phCK sp (newKeyStep t (sid, pid) k kf) at hsh
    rcases hx : t.recs (sid, pid) with _ | r
    · have ht : newKeyStep t (sid, pid) k kf = t := by simp [newKeyStep, hx]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyIx, hx]) hsteps rfl rfl h.pend rfl rfl
        h.status
    cases hk : r.key with
    | some k0 =>
      have ht : newKeyStep t (sid, pid) k kf = t := by simp [newKeyStep, hx, hk]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyIx, hx, hk]) hsteps rfl rfl h.pend rfl
        rfl h.status
    | none =>
      have hfr := h.status_none hx hk
      have hEx : Exposed t (sid, pid) r ↔ ExpC t (sid, pid) r := by simp [Exposed, ExpC, hfr]
      by_cases hE : ExpC t (sid, pid) r
      · have he := hEx.mpr hE
        have ht : newKeyStep t (sid, pid) k kf =
            setRec t (sid, pid) { r with key := some k, status := .compromised } := by
          rw [newKeyStep_eq hx hk]; simp [newKeyVal, he]
        rw [ht] at hsh ⊢
        exact h.deliverE hx hk hE k hsh hw (by rw [hix']; simp [newKeyIx, hx, hk, he]) hsteps
          rfl rfl h.pend rfl rfl
      · have he : ¬ Exposed t (sid, pid) r := fun h' => hE (hEx.mp h')
        by_cases hpt : ∃ p, t.recs (sid, r.peer) = some p ∧ Partner (sid, pid) r p
        · obtain ⟨p, hp, hpt⟩ := hpt
          obtain ⟨kp, hpk⟩ := Option.isSome_iff_exists.mp
            (key_isSome_of_completed h.status hp hpt.2.2)
          obtain ⟨jp, hjp⟩ := h.ix_of_completed hp hpt.2.2
          have ht : newKeyStep t (sid, pid) k kf =
              setRec t (sid, pid) { r with key := some kp, status := .completed } := by
            rw [newKeyStep_eq hx hk]; simp [newKeyVal, he, hp, hpt, hpk]
          rw [ht] at hsh ⊢
          exact h.deliverLink hx hk hE hp hpt hpk hjp hsh hw
            (by rw [hix']; simp [newKeyIx, hx, hk, he, hp, hpt, hjp]) hsteps rfl rfl h.pend rfl rfl
        · have hnp : ∀ p, t.recs (sid, r.peer) = some p → ¬ Partner (sid, pid) r p :=
            fun p hp hh => hpt ⟨p, hp, hh⟩
          have ht : newKeyStep t (sid, pid) k kf =
              setRec t (sid, pid) { r with key := some kf, status := .completed } := by
            rw [newKeyStep_eq hx hk]
            cases hp : t.recs (sid, r.peer) with
            | none => simp [newKeyVal, he, hp]
            | some p => simp [newKeyVal, he, hp, hnp p hp]
          have hixe : (wNextK sp m.sh (.inr (.newKey sid pid k))
              (sp.ph (propOf (.inr (.newKey sid pid k))))).ix =
              Function.update m.sh.ix (sid, pid) (some m.sh.steps) := by
            rw [hix']
            cases hp : t.recs (sid, r.peer) with
            | none => simp [newKeyIx, hx, hk, he, hp]
            | some p => simp [newKeyIx, hx, hk, he, hp, hnp p hp]
          rw [ht] at hsh ⊢
          refine h.deliverFresh hx hk hE kf (fun y q hy hc hctx hkey => ?_) hsh hw hixe hsteps
            rfl rfl h.pend rfl rfl
          have hne := ne_of_key hx hk hy hkey
          obtain ⟨rfl, hpq⟩ := partner_of_rctx hy hc hne hctx
          exact hnp q hy hpq
  · -- newKeyUnlinked
    have hix' : (wNextK sp m.sh (.inr (.newKeyUnlinked sid pid k))
        (sp.ph (propOf (.inr (.newKeyUnlinked sid pid k))))).ix =
        newKeyFreshIx t m.sh.ix m.sh.steps (sid, pid) := by
      change newKeyFreshIx m.sh.st m.sh.ix m.sh.steps (sid, pid) = _
      rw [h.sh, newKeyFreshIx_phCK sp h.status]
    change RelFK sp _ (newKeyFreshStep t (sid, pid) k kf) _
    change _ = St.phCK sp (newKeyFreshStep t (sid, pid) k kf) at hsh
    rcases hx : t.recs (sid, pid) with _ | r
    · have ht : newKeyFreshStep t (sid, pid) k kf = t := by simp [newKeyFreshStep, hx]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyFreshIx, hx]) hsteps rfl rfl h.pend rfl
        rfl h.status
    cases hk : r.key with
    | some k0 =>
      have ht : newKeyFreshStep t (sid, pid) k kf = t := by simp [newKeyFreshStep, hx, hk]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyFreshIx, hx, hk]) hsteps rfl rfl h.pend
        rfl rfl h.status
    | none =>
      have hfr := h.status_none hx hk
      have hEx : Exposed t (sid, pid) r ↔ ExpC t (sid, pid) r := by simp [Exposed, ExpC, hfr]
      by_cases hE : ExpC t (sid, pid) r
      · have he := hEx.mpr hE
        have ht : newKeyFreshStep t (sid, pid) k kf =
            setRec t (sid, pid) { r with key := some k, status := .compromised } := by
          rw [newKeyFreshStep_eq hx hk]; simp [he]
        rw [ht] at hsh ⊢
        exact h.deliverE hx hk hE k hsh hw (by rw [hix']; simp [newKeyFreshIx, hx, hk, he]) hsteps
          rfl rfl h.pend rfl rfl
      · have he : ¬ Exposed t (sid, pid) r := fun h' => hE (hEx.mp h')
        have ht : newKeyFreshStep t (sid, pid) k kf =
            setRec t (sid, pid) { r with key := some kf, status := .completed } := by
          rw [newKeyFreshStep_eq hx hk]; simp [he]
        rw [ht] at hsh ⊢
        refine h.deliverFresh hx hk hE kf (fun y q hy hc hctx hkey => ?_) hsh hw
          (by rw [hix']; simp [newKeyFreshIx, hx, hk, he]) hsteps rfl rfl h.pend rfl rfl
        have hne := ne_of_key hx hk hy hkey
        obtain ⟨rfl, hpq⟩ := partner_of_rctx hy hc hne hctx
        exact hc' ⟨r, q, hx, hy, hpq, hkey⟩

end RelFK

/-- The state of `F_AKEImpK fr imp` with unlinked delivery after the adversary event `a` with
the fresh key `kf`. -/
def advStImp (imp : Rec K → Bool) (t : St K) : AEv K → K → St K
  | .idle, _ => t
  | .poll, _ => (pollStep t).1
  | .corrupt pid, _ => corruptStep t pid
  | .impersonate sid pid, _ => impStepOf imp t (sid, pid)
  | .newKey sid pid k, kf => newKeyStep t (sid, pid) k kf
  | .newKeyUnlinked sid pid k, kf => newKeyFreshStep t (sid, pid) k kf

namespace RelFImp

variable {sp}

/-- **The relation after an adversary event of `F_AKEImpK fr imp`**, the event `impersonate`
included: an event without a collision of an unlinked delivery, into a state without a mixed
context, keeps the relation, with the shadow advanced by `wNextImp imp sp`, for a fresh key `kf`
with the stand-in of the proposal. -/
theorem adv (imp : Rec K → Bool) {s : ShareSt K V} {t : St K} {m : MemoSt K V}
    (h : RelFImp sp s t m) (a : AEv K) (kf : K)
    (hkf : sp.ph kf = sp.ph (propOf (.inr a : HEv ⊕ AEv K))) (hc : ¬ Collides t a kf)
    (hm : ¬ Mixed (advStImp imp t a kf)) :
    RelFImp sp { s with cur := none } (advStImp imp t a kf)
      { m with sh := wNextImp imp sp m.sh (.inr a) (sp.ph (propOf (.inr a))) } := by
  have hsh : (wNextImp imp sp m.sh (.inr a) (sp.ph (propOf (.inr a)))).st =
      St.phCK sp (advStImp imp t a kf) := by
    cases a with
    | idle => exact h.sh
    | poll =>
      change (pollStep m.sh.st).1 = _
      rw [h.sh, pollStep_phCK]; rfl
    | corrupt pid =>
      change corruptStep m.sh.st pid = _
      rw [h.sh]; rfl
    | impersonate sid pid =>
      change impStepOf imp m.sh.st (sid, pid) = _
      rw [h.sh]; exact impStepOf_phCK sp imp t _
    | newKey sid pid k =>
      change newKeyStep m.sh.st (sid, pid) k (sp.ph k) = _
      rw [h.sh]; exact newKeyStep_phCKW sp h.status _ _ _ hkf
    | newKeyUnlinked sid pid k =>
      change newKeyFreshStep m.sh.st (sid, pid) k (sp.ph k) = _
      rw [h.sh]; exact newKeyFreshStep_phCKW sp h.status _ _ _ hkf
  have hw : WInvK sp (wNextImp imp sp m.sh (.inr a) (sp.ph (propOf (.inr a)))) :=
    wInv_nextImp sp imp h.winv _ _ fun _ => congrArg (sp.key default) (sp.dat_ph _)
  have hsteps : m.sh.steps ≤ (wNextImp imp sp m.sh (.inr a) (sp.ph (propOf (.inr a)))).steps :=
    Nat.le_add_right _ _
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid, k⟩ | ⟨sid, pid, k⟩
  · exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl
  · exact h.frame (pollStep_recs t) hsh hw rfl hsteps rfl rfl h.pend rfl rfl
  · exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl
  · -- impersonate
    change RelFImp sp _ (impStepOf imp t (sid, pid)) _
    change _ = St.phCK sp (impStepOf imp t (sid, pid)) at hsh
    rcases hx : t.recs (sid, pid) with _ | r
    · have ht : impStepOf imp t (sid, pid) = t := by simp [impStepOf, hx]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl
    by_cases hcond : imp r = true ∧ r.status = .fresh ∧ r.key.isNone = true
    · have ht : impStepOf imp t (sid, pid) =
          setRec t (sid, pid) { r with status := .compromised } := by
        simp [impStepOf, impStep, hx, hcond]
      have hk : r.key = none := by simpa using hcond.2.2
      rw [ht] at hsh ⊢
      exact h.setKeyless hx hk hk (by simp) ⟨rfl, rfl⟩ hsh hw rfl hsteps rfl rfl h.pend rfl rfl
    · have ht : impStepOf imp t (sid, pid) = t := by
        by_cases hi : imp r = true
        · have hc' : ¬ (r.status = .fresh ∧ r.key.isNone = true) := fun hh => hcond ⟨hi, hh⟩
          simp only [impStepOf, impStep, hx, hi, ↓reduceIte]
          exact ite_eq_right_iff.mpr fun hh => absurd hh hc'
        · simp [impStepOf, hx, hi]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend rfl rfl
  · -- newKey
    have hix' : (wNextImp imp sp m.sh (.inr (.newKey sid pid k))
        (sp.ph (propOf (.inr (.newKey sid pid k))))).ix =
        newKeyIx t m.sh.ix m.sh.steps (sid, pid) := by
      change newKeyIx m.sh.st m.sh.ix m.sh.steps (sid, pid) = _
      rw [h.sh, newKeyIx_phCKW sp h.status]
    change RelFImp sp _ (newKeyStep t (sid, pid) k kf) _
    change _ = St.phCK sp (newKeyStep t (sid, pid) k kf) at hsh
    change ¬ Mixed (newKeyStep t (sid, pid) k kf) at hm
    rcases hx : t.recs (sid, pid) with _ | r
    · have ht : newKeyStep t (sid, pid) k kf = t := by simp [newKeyStep, hx]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyIx, hx]) hsteps rfl rfl h.pend rfl rfl
    cases hk : r.key with
    | some k0 =>
      have ht : newKeyStep t (sid, pid) k kf = t := by simp [newKeyStep, hx, hk]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyIx, hx, hk]) hsteps rfl rfl h.pend rfl
        rfl
    | none =>
      by_cases he : Exposed t (sid, pid) r
      · have ht : newKeyStep t (sid, pid) k kf =
            setRec t (sid, pid) { r with key := some k, status := .compromised } := by
          rw [RelF.newKeyStep_eq hx hk]; simp [newKeyVal, he]
        rw [ht] at hsh hm ⊢
        exact h.deliverE hx hk k hm hsh hw (by rw [hix']; simp [newKeyIx, hx, hk, he]) hsteps
          rfl rfl h.pend rfl rfl
      · by_cases hpt : ∃ p, t.recs (sid, r.peer) = some p ∧ Partner (sid, pid) r p
        · obtain ⟨p, hp, hpt⟩ := hpt
          obtain ⟨kp, hpk⟩ := Option.isSome_iff_exists.mp
            (key_isSome_of_completedW h.status hp hpt.2.2)
          obtain ⟨jp, hjp⟩ := h.ix_of_completed hp hpt.2.2
          have ht : newKeyStep t (sid, pid) k kf =
              setRec t (sid, pid) { r with key := some kp, status := .completed } := by
            rw [RelF.newKeyStep_eq hx hk]; simp [newKeyVal, he, hp, hpt, hpk]
          rw [ht] at hsh hm ⊢
          exact h.deliverLink hx hk hp hpt hpk hjp hm hsh hw
            (by rw [hix']; simp [newKeyIx, hx, hk, he, hp, hpt, hjp]) hsteps rfl rfl h.pend rfl rfl
        · have hnp : ∀ p, t.recs (sid, r.peer) = some p → ¬ Partner (sid, pid) r p :=
            fun p hp hh => hpt ⟨p, hp, hh⟩
          have ht : newKeyStep t (sid, pid) k kf =
              setRec t (sid, pid) { r with key := some kf, status := .completed } := by
            rw [RelF.newKeyStep_eq hx hk]
            cases hp : t.recs (sid, r.peer) with
            | none => simp [newKeyVal, he, hp]
            | some p => simp [newKeyVal, he, hp, hnp p hp]
          have hixe : (wNextImp imp sp m.sh (.inr (.newKey sid pid k))
              (sp.ph (propOf (.inr (.newKey sid pid k))))).ix =
              Function.update m.sh.ix (sid, pid) (some m.sh.steps) := by
            rw [hix']
            cases hp : t.recs (sid, r.peer) with
            | none => simp [newKeyIx, hx, hk, he, hp]
            | some p => simp [newKeyIx, hx, hk, he, hp, hnp p hp]
          rw [ht] at hsh hm ⊢
          refine h.deliverFresh hx hk kf (fun y q hy hc hctx hkey => ?_) hm hsh hw hixe hsteps
            rfl rfl h.pend rfl rfl
          have hne := RelF.ne_of_key hx hk hy hkey
          obtain ⟨rfl, hpq⟩ := partner_of_rctx hy hc hne hctx
          exact hnp q hy hpq
  · -- newKeyUnlinked
    have hix' : (wNextImp imp sp m.sh (.inr (.newKeyUnlinked sid pid k))
        (sp.ph (propOf (.inr (.newKeyUnlinked sid pid k))))).ix =
        newKeyFreshIx t m.sh.ix m.sh.steps (sid, pid) := by
      change newKeyFreshIx m.sh.st m.sh.ix m.sh.steps (sid, pid) = _
      rw [h.sh, newKeyFreshIx_phCKW sp h.status]
    change RelFImp sp _ (newKeyFreshStep t (sid, pid) k kf) _
    change _ = St.phCK sp (newKeyFreshStep t (sid, pid) k kf) at hsh
    change ¬ Mixed (newKeyFreshStep t (sid, pid) k kf) at hm
    rcases hx : t.recs (sid, pid) with _ | r
    · have ht : newKeyFreshStep t (sid, pid) k kf = t := by simp [newKeyFreshStep, hx]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyFreshIx, hx]) hsteps rfl rfl h.pend
        rfl rfl
    cases hk : r.key with
    | some k0 =>
      have ht : newKeyFreshStep t (sid, pid) k kf = t := by simp [newKeyFreshStep, hx, hk]
      rw [ht] at hsh ⊢
      exact h.frame rfl hsh hw (by rw [hix']; simp [newKeyFreshIx, hx, hk]) hsteps rfl rfl
        h.pend rfl rfl
    | none =>
      by_cases he : Exposed t (sid, pid) r
      · have ht : newKeyFreshStep t (sid, pid) k kf =
            setRec t (sid, pid) { r with key := some k, status := .compromised } := by
          rw [RelF.newKeyFreshStep_eq hx hk]; simp [he]
        rw [ht] at hsh hm ⊢
        exact h.deliverE hx hk k hm hsh hw (by rw [hix']; simp [newKeyFreshIx, hx, hk, he])
          hsteps rfl rfl h.pend rfl rfl
      · have ht : newKeyFreshStep t (sid, pid) k kf =
            setRec t (sid, pid) { r with key := some kf, status := .completed } := by
          rw [RelF.newKeyFreshStep_eq hx hk]; simp [he]
        rw [ht] at hsh hm ⊢
        refine h.deliverFresh hx hk kf (fun y q hy hc' hctx hkey => ?_) hm hsh hw
          (by rw [hix']; simp [newKeyFreshIx, hx, hk, he]) hsteps rfl rfl h.pend rfl rfl
        have hne := RelF.ne_of_key hx hk hy hkey
        obtain ⟨rfl, hpq⟩ := partner_of_rctx hy hc' hne hctx
        exact hc ⟨r, q, hx, hy, hpq, hkey⟩

end RelFImp

namespace RelFImp

variable {sp} {s : ShareSt K V} {t : St K} {m : MemoSt K V}

variable {AE : Type}

/-- **The relation after `newSession`.** -/
theorem newSession (imp : Rec K → Bool) (h : RelFImp sp s t m) (sid : SessionId)
    (pid peer : PartyId) (role : Role) :
    RelFImp sp (shareIn (AE := AE) s (.inl (.newSession sid pid peer role)))
      (addSession t (sid, pid) peer role)
      { m with
          sh := wNextImp imp sp m.sh (.inl (.newSession sid pid peer role))
            (sp.ph (propOf (.inl (.newSession sid pid peer role)))) } := by
  set w' := wNextImp imp sp m.sh (.inl (.newSession sid pid peer role))
    (sp.ph (propOf (.inl (.newSession sid pid peer role)))) with hw'
  have hsh : w'.st = St.phCK sp (addSession t (sid, pid) peer role) := by
    change addSession m.sh.st (sid, pid) peer role = _
    rw [h.sh, addSession_phCK]
  have hw : WInvK sp w' := wInv_nextImp sp imp h.winv _ _ fun h => by simp [isNewKey] at h
  have hsteps : m.sh.steps ≤ w'.steps := Nat.le_add_right _ _
  by_cases hx : (t.recs (sid, pid)).isSome = true
  · have ht : addSession t (sid, pid) peer role = t := by simp [addSession, hx]
    have hwho : (shareIn (AE := AE) s (.inl (.newSession sid pid peer role))).who = s.who := by
      have : (s.who (sid, pid)).isSome = true := by rw [h.who]; simpa using hx
      simp [shareIn, this]
    rw [ht] at hsh ⊢
    exact h.frame rfl hsh hw rfl hsteps rfl rfl h.pend hwho rfl
  · have hx0 : t.recs (sid, pid) = none := by simpa using hx
    have hw0 : s.who (sid, pid) = none := by rw [h.who, hx0]; rfl
    have hix0 : m.sh.ix (sid, pid) = none := by
      cases hj : m.sh.ix (sid, pid) with
      | none => rfl
      | some j => obtain ⟨-, r, hr, -⟩ := h.ix_some hj; rw [hx0] at hr; cases hr
    have hrecs : ∀ y, (addSession t (sid, pid) peer role).recs y =
        if y = (sid, pid) then some ⟨peer, role, .fresh, none⟩ else t.recs y := fun y => by
      simp [addSession, hx0, Function.update_apply]
    have hold : ∀ y q, (addSession t (sid, pid) peer role).recs y = some q → q.key.isSome →
        y ≠ (sid, pid) ∧ t.recs y = some q := fun y q hy hk => by
      rw [hrecs] at hy
      split_ifs at hy with hyx
      · cases hy; simp at hk
      · exact ⟨hyx, hy⟩
    have holdix : ∀ y j, m.sh.ix y = some j → y ≠ (sid, pid) := fun y j hj e => by
      subst e; rw [hix0] at hj; cases hj
    refine ⟨h.pend, hsh, hw, fun y => ?_, fun y q hy => ?_,
      not_mixed_of h.sep fun y q hy hq => (hold y q hy hq).2, fun y z ry rz j hy hz hjy hjz => ?_,
      fun y z ry rz hy hz hcy hcz hctx hkey => ?_, fun y q k j hy hk hj => ?_,
      fun y q k hy hk hcq => ?_, fun c k v hv => ?_, fun c k v hv => ?_,
      fun j v hv => (h.tlLt j v hv).trans_le hsteps⟩
    · simp only [shareIn, hw0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hrecs, Function.update_apply]
      split_ifs <;> simp [h.who]
    · rw [hrecs] at hy
      split_ifs at hy with hyx
      · cases hy; simp
      · exact h.status y q hy
    · have hyx := holdix y j hjy
      have hzx := holdix z j hjz
      simp only [hrecs, hyx, hzx, ↓reduceIte] at hy hz
      exact h.link y z ry rz j hy hz hjy hjz
    · rw [hrecs] at hy hz
      split_ifs at hy hz with hyx hzx hzx
      · cases hy; simp at hcy
      · cases hy; simp at hcy
      · cases hz; simp at hcz
      · exact h.nocoll y z ry rz hy hz hcy hcz hctx hkey
    · obtain ⟨-, hy'⟩ := hold y q hy (by simp [hk])
      exact h.tabC y q k j hy' hk hj
    · obtain ⟨-, hy'⟩ := hold y q hy (by simp [hk])
      exact h.tabE y q k hy' hk hcq
    · obtain ⟨z, rz, hz, hzk, hzc⟩ := h.trOwn c k v hv
      refine ⟨z, rz, ?_, hzk, hzc⟩
      have hzx : z ≠ (sid, pid) := fun e => by subst e; rw [hx0] at hz; cases hz
      simp only [hrecs, hzx, ↓reduceIte]
      exact hz
    · obtain ⟨z, rz, hz, hzk, hzs, hzc⟩ := h.teOwn c k v hv
      refine ⟨z, rz, ?_, hzk, hzs, hzc⟩
      have hzx : z ≠ (sid, pid) := fun e => by subst e; rw [hx0] at hz; cases hz
      simp only [hrecs, hzx, ↓reduceIte]
      exact hz

/-- The stored transcript of the memo at a session with a key is that of the sharing layer. -/
theorem look_eq (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) : m.look x = s.tr (rctx x r, k) := by
  have hr : m.sh.st.recs x = some (Rec.phCK sp r) := by rw [h.sh, phCK_recs, hx]; rfl
  by_cases hc : r.status = .completed
  · obtain ⟨j, hj⟩ := h.ix_of_completed hx hc
    simp only [MemoSt.look, hr, hj]
    have : (Rec.phCK sp r).key = some (sp.ph k) := by simp [Rec.phCK, hc, hk]
    rw [this]
    exact (h.tabC x r k j hx hk hj).symm
  · have hix := h.ix_none hx hc
    have hcq := h.compromised_of_keyed hx hk hc
    rw [phCK_of_not_completed sp hc] at hr
    simp only [MemoSt.look, hr, hk, hix]
    exact (h.tabE x r k hx hk hcq).symm

/-- The pending answer of the memo at a session with a key. -/
theorem pendOf_eq (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) :
    m.pendOf x = match m.sh.ix x with
      | some j => .link j
      | none => .exp (rctx x r) k := by
  have hr : m.sh.st.recs x = some (Rec.phCK sp r) := by rw [h.sh, phCK_recs, hx]; rfl
  by_cases hc : r.status = .completed
  · obtain ⟨j, hj⟩ := h.ix_of_completed hx hc
    have : (Rec.phCK sp r).key = some (sp.ph k) := by simp [Rec.phCK, hc, hk]
    simp only [MemoSt.pendOf, hr, this, hj]
  · rw [phCK_of_not_completed sp hc] at hr
    simp only [MemoSt.pendOf, hr, hk, h.ix_none hx hc]
    rfl

/-- The stored transcript and the pending answer of the memo at a session without a key. -/
theorem look_none (h : RelFImp sp s t m) {x : Inst} (hx : keyOf t x = none) :
    m.look x = none ∧ m.pendOf x = .pass := by
  have hr : m.sh.st.recs x = (t.recs x).map (Rec.phCK sp) := by rw [h.sh, phCK_recs]
  unfold keyOf at hx
  rcases hxr : t.recs x with _ | r
  · rw [hxr] at hr; simp [MemoSt.look, MemoSt.pendOf, hr]
  · rw [hxr] at hr hx
    have hk : r.key = none := by simpa using hx
    have hc : r.status ≠ .completed := h.not_completed_of_none hxr hk
    rw [Option.map_some, phCK_of_not_completed sp hc] at hr
    simp [MemoSt.look, MemoSt.pendOf, hr, hk]

/-- **The relation after a `getKey` that changes no transcript.** -/
theorem getKey_frame (h : RelFImp sp s t m) (x : Inst) (w : WSt K) (hst : w.st = m.sh.st)
    (hw : WInvK sp w) (hix : w.ix = m.sh.ix) (hsteps : m.sh.steps ≤ w.steps) :
    RelFImp sp { s with cur := some x } t { m with sh := w } :=
  h.frame rfl (hst.trans h.sh) hw hix hsteps rfl rfl h.pend rfl rfl

open Classical in
/-- **The relation after the first read of a completed session.** The transcript `v` is stored
for the context and the key of the session and for its key index. -/
theorem storeLink (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) {j : ℕ} (hj : m.sh.ix x = some j) (v : V) (w : WSt K)
    (hst : w.st = m.sh.st) (hw : WInvK sp w) (hix : w.ix = m.sh.ix)
    (hsteps : m.sh.steps ≤ w.steps) :
    RelFImp sp { s with cur := some x, tr := Function.update s.tr (rctx x r, k) (some v) } t
      { m with sh := w, tl := Function.update m.tl j (some v) } := by
  obtain ⟨hjlt, rx, hrx, hcx⟩ := h.ix_some hj
  rw [hx] at hrx; cases hrx
  refine ⟨h.pend, hst.trans h.sh, hw, h.who, h.status, h.sep, fun y z ry rz j' hy hz hjy hjz => ?_,
    fun y z ry rz hy hz hcy hcz hctx hkey => ?_, fun y q k' j' hy hk' hj' => ?_,
    fun y q k' hy hk' hcq => ?_, fun c k' v' hv => ?_, fun c k' v' hv => ?_, fun j' v' hv => ?_⟩
  · rw [hix] at hjy hjz; exact h.link y z ry rz j' hy hz hjy hjz
  · rw [hix]; exact h.nocoll y z ry rz hy hz hcy hcz hctx hkey
  · rw [hix] at hj'
    simp only
    by_cases hjj : j' = j
    · subst hjj
      obtain ⟨h1, h2⟩ := h.link y x q r j' hy hx hj' hj
      rw [hk'] at h2
      rw [h1, ← Option.some.inj (h2.trans hk), Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hjj]
      have hne : (rctx y q, k') ≠ (rctx x r, k) := fun e => by
        obtain ⟨-, y', hy', hcy'⟩ := h.ix_some hj'
        rw [hy] at hy'; cases hy'
        have := h.nocoll y x q r hy hx hcy' hcx (Prod.mk.inj e).1
          (by rw [hk', hk, (Prod.mk.inj e).2])
        rw [hj', hj] at this
        exact hjj (Option.some.inj this)
      rw [Function.update_of_ne hne]
      exact h.tabC y q k' j' hy hk' hj'
  · simp only
    have hne : (rctx y q, k') ≠ (rctx x r, k) := fun e => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      subst h2
      exact h.sep ⟨x, y, r, q, k', hx, hy, hcx, hcq, h1.symm, hk, hk'⟩
    rw [Function.update_of_ne hne]
    exact h.tabE y q k' hy hk' hcq
  · simp only at hv
    by_cases he : (c, k') = (rctx x r, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨x, r, hx, hk, rfl⟩
    · rw [Function.update_of_ne he] at hv
      exact h.trOwn c k' v' hv
  · exact h.teOwn c k' v' hv
  · simp only at hv
    by_cases hjj : j' = j
    · subst hjj; exact hjlt.trans_le hsteps
    · rw [Function.update_of_ne hjj] at hv
      exact (h.tlLt j' v' hv).trans_le hsteps

open Classical in
/-- **The relation after the first read of an exposed session.** The transcript `v` is stored
for the context and the adversary key of the session. -/
theorem storeExp (h : RelFImp sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) (hc : r.status = .compromised) (v : V) (w : WSt K)
    (hst : w.st = m.sh.st) (hw : WInvK sp w) (hix : w.ix = m.sh.ix)
    (hsteps : m.sh.steps ≤ w.steps) :
    RelFImp sp { s with cur := some x, tr := Function.update s.tr (rctx x r, k) (some v) } t
      { m with sh := w, te := Function.update m.te (rctx x r, k) (some v) } := by
  refine ⟨h.pend, hst.trans h.sh, hw, h.who, h.status, h.sep, fun y z ry rz j' hy hz hjy hjz => ?_,
    fun y z ry rz hy hz hcy hcz hctx hkey => ?_, fun y q k' j' hy hk' hj' => ?_,
    fun y q k' hy hk' hcq => ?_, fun c k' v' hv => ?_, fun c k' v' hv => ?_, fun j' v' hv => ?_⟩
  · rw [hix] at hjy hjz; exact h.link y z ry rz j' hy hz hjy hjz
  · rw [hix]; exact h.nocoll y z ry rz hy hz hcy hcz hctx hkey
  · rw [hix] at hj'
    simp only
    obtain ⟨-, y', hy', hcy'⟩ := h.ix_some hj'
    rw [hy] at hy'; cases hy'
    have hne : (rctx y q, k') ≠ (rctx x r, k) := fun e => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      subst h2
      exact h.sep ⟨y, x, q, r, k', hy, hx, hcy', hc, h1, hk', hk⟩
    rw [Function.update_of_ne hne]
    exact h.tabC y q k' j' hy hk' hj'
  · simp only
    by_cases he : (rctx y q, k') = (rctx x r, k)
    · rw [he, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact h.tabE y q k' hy hk' hcq
  · simp only at hv
    by_cases he : (c, k') = (rctx x r, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨x, r, hx, hk, rfl⟩
    · rw [Function.update_of_ne he] at hv
      exact h.trOwn c k' v' hv
  · simp only at hv
    by_cases he : (c, k') = (rctx x r, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨x, r, hx, hk, hc, rfl⟩
    · rw [Function.update_of_ne he] at hv
      exact h.teOwn c k' v' hv
  · exact (h.tlLt j' v' hv).trans_le hsteps

end RelFImp

namespace RelFK

open RelF (status_congr)

variable {sp} {s : ShareSt K V} {t : St K} {m : MemoSt K V}

variable {AE : Type}

/-- **The relation after `newSession`.** -/
theorem newSession (h : RelFK sp s t m) (sid : SessionId) (pid peer : PartyId) (role : Role) :
    RelFK sp (shareIn (AE := AE) s (.inl (.newSession sid pid peer role)))
      (addSession t (sid, pid) peer role)
      { m with
          sh := wNextK sp m.sh (.inl (.newSession sid pid peer role))
            (sp.ph (propOf (.inl (.newSession sid pid peer role)))) } := by
  refine (h.toImp.newSession (AE := AE) (fun _ => false) sid pid peer role).toFK ?_
  by_cases hx : (t.recs (sid, pid)).isSome = true
  · have ht : addSession t (sid, pid) peer role = t := by simp [addSession, hx]
    rw [ht]
    exact h.status
  · have hx0 : t.recs (sid, pid) = none := by simpa using hx
    have hcor : (addSession t (sid, pid) peer role).corrupt = t.corrupt := by
      simp [addSession, hx0]
    intro y q hy
    have hrecs : (addSession t (sid, pid) peer role).recs y =
        if y = (sid, pid) then some ⟨peer, role, .fresh, none⟩ else t.recs y := by
      simp [addSession, hx0, Function.update_apply]
    rw [hrecs] at hy
    split_ifs at hy with hyx
    · cases hy; simp
    · exact status_congr (h.status y q hy) (by simp only [ExpC, hcor])

/-- The stored transcript of the memo at a session with a key is that of the sharing layer. -/
theorem look_eq (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) : m.look x = s.tr (rctx x r, k) :=
  h.toImp.look_eq hx hk

/-- The pending answer of the memo at a session with a key. -/
theorem pendOf_eq (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) :
    m.pendOf x = match m.sh.ix x with
      | some j => .link j
      | none => .exp (rctx x r) k :=
  h.toImp.pendOf_eq hx hk

/-- The stored transcript and the pending answer of the memo at a session without a key. -/
theorem look_none (h : RelFK sp s t m) {x : Inst} (hx : keyOf t x = none) :
    m.look x = none ∧ m.pendOf x = .pass :=
  h.toImp.look_none hx

/-- **The relation after a `getKey` that changes no transcript.** -/
theorem getKey_frame (h : RelFK sp s t m) (x : Inst) (w : WSt K) (hst : w.st = m.sh.st)
    (hw : WInvK sp w) (hix : w.ix = m.sh.ix) (hsteps : m.sh.steps ≤ w.steps) :
    RelFK sp { s with cur := some x } t { m with sh := w } :=
  (h.toImp.getKey_frame x w hst hw hix hsteps).toFK h.status

open Classical in
/-- **The relation after the first read of a completed session.** The transcript `v` is stored
for the context and the key of the session and for its key index. -/
theorem storeLink (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) {j : ℕ} (hj : m.sh.ix x = some j) (v : V) (w : WSt K)
    (hst : w.st = m.sh.st) (hw : WInvK sp w) (hix : w.ix = m.sh.ix)
    (hsteps : m.sh.steps ≤ w.steps) :
    RelFK sp { s with cur := some x, tr := Function.update s.tr (rctx x r, k) (some v) } t
      { m with sh := w, tl := Function.update m.tl j (some v) } :=
  (h.toImp.storeLink hx hk hj v w hst hw hix hsteps).toFK h.status

open Classical in
/-- **The relation after the first read of an exposed session.** The transcript `v` is stored
for the context and the adversary key of the session. -/
theorem storeExp (h : RelFK sp s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) (hc : r.status = .compromised) (v : V) (w : WSt K)
    (hst : w.st = m.sh.st) (hw : WInvK sp w) (hix : w.ix = m.sh.ix)
    (hsteps : m.sh.steps ≤ w.steps) :
    RelFK sp { s with cur := some x, tr := Function.update s.tr (rctx x r, k) (some v) } t
      { m with sh := w, te := Function.update m.te (rctx x r, k) (some v) } :=
  (h.toImp.storeExp hx hk hc v w hst hw hix hsteps).toFK h.status

end RelFK

/-! ### The relation at the split without a datum -/

/-- The record with the key `default` at a completed session: `Rec.phCK` at the split without a
datum. -/
def Rec.phC (r : Rec K) : Rec K := Rec.phCK (KeySplit.trivial K) r

/-- The state with the key `default` at the completed sessions: the shadow of the state that
the memo keeps; `St.phCK` at the split without a datum. -/
def St.phC (t : St K) : St K := St.phCK (KeySplit.trivial K) t

/-- The relation of the sharing layer and the memo at the state `t` of `F_AKE`: `RelFK` at the
split without a datum, whose shadow holds the key `default` at the completed sessions. -/
abbrev RelF (s : ShareSt K V) (t : St K) (m : MemoSt K V) : Prop :=
  RelFK (KeySplit.trivial K) s t m

/-- The relation holds at the start. -/
theorem relF_init : RelF (ShareSt.init : ShareSt K V) initSt (MemoSt.init : MemoSt K V) :=
  relFK_init _

/-- Unfolding lemma of `St.phC` at the records. -/
theorem phC_recs (t : St K) (x : Inst) : (St.phC t).recs x = (t.recs x).map Rec.phC :=
  phCK_recs _ t x

/-- The status, the peer and the role of a record are those of its shadow. -/
theorem phC_fields (r : Rec K) : (Rec.phC r).status = r.status ∧ (Rec.phC r).peer = r.peer ∧
    (Rec.phC r).role = r.role := phCK_fields _ r

/-- The shadow commutes with `addSession`. -/
theorem addSession_phC (t : St K) (x : Inst) (peer : PartyId) (role : Role) :
    addSession (St.phC t) x peer role = St.phC (addSession t x peer role) :=
  addSession_phCK _ t x peer role

/-- The shadow commutes with `pollStep`. -/
theorem pollStep_phC (t : St K) :
    pollStep (St.phC t) = (St.phC (pollStep t).1, (pollStep t).2) := pollStep_phCK _ t

/-- The shadow commutes with `corruptStep`: unfolding lemma of `corruptStep` at the shadow. -/
theorem corruptStep_phC (t : St K) (pid : PartyId) :
    corruptStep (St.phC t) pid = St.phC (corruptStep t pid) := corruptStep_phCK _ t pid

/-- The shadow commutes with `setRec`. -/
theorem setRec_phC (t : St K) (x : Inst) (r : Rec K) :
    St.phC (setRec t x r) = setRec (St.phC t) x (Rec.phC r) := setRec_phCK _ t x r

/-- Exposure does not depend on the keys. -/
theorem exposed_phC (t : St K) (x : Inst) (r : Rec K) :
    Exposed (St.phC t) x (Rec.phC r) ↔ Exposed t x r := exposed_phCK _ t x r

/-- Exposure in the shadow is exposure. -/
theorem exposed_phC_iff (t : St K) (x : Inst) (r : Rec K) :
    Exposed (St.phC t) x r ↔ Exposed t x r := exposed_phCK_iff _ t x r

/-- Partnership does not depend on the keys. -/
theorem partner_phC (x : Inst) (r p : Rec K) :
    Partner x (Rec.phC r) (Rec.phC p) ↔ Partner x r p := partner_phCK _ x r p

/-- A record of a session that did not complete is its own shadow. -/
theorem phC_of_not_completed {r : Rec K} (h : r.status ≠ .completed) : Rec.phC r = r :=
  phCK_of_not_completed _ h

/-- The key of the shadow of a record is defined when the key of the record is, under a static
status. -/
theorem phC_key_isNone {t : St K} (hs : StatusOk t) {x : Inst} {r : Rec K}
    (hx : t.recs x = some r) : (Rec.phC r).key.isNone = r.key.isNone :=
  phCK_key_isNone _ hs hx

/-- The key that `newKey` gives to an unexposed session in the shadow is `default`. -/
theorem newKeyVal_phC {t : St K} {x : Inst} {r : Rec K} (k : K)
    (he : ¬ Exposed (St.phC t) x r) : newKeyVal (St.phC t) x r k default = default := by
  unfold newKeyVal
  simp only [he, ↓reduceIte, phC_recs]
  rcases t.recs (x.1, r.peer) with _ | p
  · rfl
  · simp only [Option.map_some]
    split_ifs with hp
    · have hc : (Rec.phC p).status = .completed := hp.2.2
      rw [(phC_fields p).1] at hc
      simp only [Rec.phC, Rec.phCK, hc, ↓reduceIte, Option.getD_some]
      rfl
    · rfl

/-- The shadow commutes with `newKeyStep`, the stored key of a completed session being
`default`. -/
theorem newKeyStep_phC {t : St K} (hs : StatusOk t) (x : Inst) (k kf : K) :
    newKeyStep (St.phC t) x k default = St.phC (newKeyStep t x k kf) :=
  newKeyStep_phCK _ hs x k kf rfl

/-- The shadow commutes with `newKeyFreshStep`, the stored key of a completed session being
`default`. -/
theorem newKeyFreshStep_phC {t : St K} (hs : StatusOk t) (x : Inst) (k kf : K) :
    newKeyFreshStep (St.phC t) x k default = St.phC (newKeyFreshStep t x k kf) :=
  newKeyFreshStep_phCK _ hs x k kf rfl

/-- The index of `newKey` does not depend on the keys, under a static status. -/
theorem newKeyIx_phC {t : St K} (hs : StatusOk t) (ix : Inst → Option ℕ) (n : ℕ) (x : Inst) :
    newKeyIx (St.phC t) ix n x = newKeyIx t ix n x := newKeyIx_phCK _ hs ix n x

/-- The index of `newKeyUnlinked` does not depend on the keys, under a static status. -/
theorem newKeyFreshIx_phC {t : St K} (hs : StatusOk t) (ix : Inst → Option ℕ) (n : ℕ)
    (x : Inst) : newKeyFreshIx (St.phC t) ix n x = newKeyFreshIx t ix n x :=
  newKeyFreshIx_phCK _ hs ix n x

namespace RelF

variable {AE : Type} {s s' : ShareSt K V} {t : St K} {m m' : MemoSt K V}

/-- A key index belongs to a completed session below the number of activations. -/
theorem ix_some (h : RelF s t m) {y : Inst} {j : ℕ} (hj : m.sh.ix y = some j) :
    j < m.sh.steps ∧ ∃ r, t.recs y = some r ∧ r.status = .completed := RelFK.ix_some h hj

/-- A completed session has a key index. -/
theorem ix_of_completed (h : RelF s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hc : r.status = .completed) : ∃ j, m.sh.ix y = some j := RelFK.ix_of_completed h hy hc

/-- A session that did not complete has no key index. -/
theorem ix_none (h : RelF s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hc : r.status ≠ .completed) : m.sh.ix y = none := RelFK.ix_none h hy hc

/-- The status of a session with a key, by the corruption of its parties. -/
theorem status_keyed (h : RelF s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    {k : K} (hk : r.key = some k) :
    r.status = if ExpC t y r then .compromised else .completed := RelFK.status_keyed h hy hk

/-- A session without a key is fresh. -/
theorem status_none (h : RelF s t m) {y : Inst} {r : Rec K} (hy : t.recs y = some r)
    (hk : r.key = none) : r.status = .fresh := RelFK.status_none h hy hk

/-- Two sessions of one context with keys have one status. -/
theorem status_eq (h : RelF s t m) {x y : Inst} {rx ry : Rec K} (hx : t.recs x = some rx)
    (hy : t.recs y = some ry) {kx ky : K} (hkx : rx.key = some kx) (hky : ry.key = some ky)
    (hc : rctx x rx = rctx y ry) : rx.status = ry.status := RelFK.status_eq h hx hy hkx hky hc

/-- **The frame of an event that changes neither the sessions nor the transcripts.** -/
theorem frame {s' : ShareSt K V} {t' : St K} {m' : MemoSt K V} (h : RelF s t m)
    (hrecs : t'.recs = t.recs) (hsh : m'.sh.st = St.phC t') (hw : WInv m'.sh)
    (hix : m'.sh.ix = m.sh.ix) (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl)
    (hte : m'.te = m.te) (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr)
    (hstat : StatusOk t') : RelF s' t' m' :=
  RelFK.frame h hrecs hsh hw hix hsteps htl hte hpend hwho htr hstat

/-- **Delivery to an exposed session**: the session `x` without a key receives the adversary key
`k` and is compromised. -/
theorem deliverE (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ExpC t x r) (k : K)
    (hsh : m'.sh.st = St.phC (setRec t x { r with key := some k, status := .compromised }))
    (hw : WInv m'.sh) (hix : m'.sh.ix = m.sh.ix) (hsteps : m.sh.steps ≤ m'.sh.steps)
    (htl : m'.tl = m.tl) (hte : m'.te = m.te) (hpend : m'.pend = []) (hwho : s'.who = s.who)
    (htr : s'.tr = s.tr) :
    RelF s' (setRec t x { r with key := some k, status := .compromised }) m' :=
  RelFK.deliverE h hx hk hE k hsh hw hix hsteps htl hte hpend hwho htr

/-- **Delivery to an unexposed session**: the session `x` without a key receives the key `kx`
at the key index `jx` and completes, where the sessions of the key index `jx` are in the
context of `x` with the key `kx`, a completed session of that context with the key `kx` has
the key index `jx`, and the transcripts at `kx` and at `jx` agree. -/
theorem deliverU (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ¬ ExpC t x r) (kx : K) (jx : ℕ)
    (hlinkx : ∀ y q, t.recs y = some q → m.sh.ix y = some jx →
      rctx y q = rctx x r ∧ q.key = some kx)
    (hcoll : ∀ y q, t.recs y = some q → q.status = .completed → rctx y q = rctx x r →
      q.key = some kx → m.sh.ix y = some jx)
    (htab : s.tr (rctx x r, kx) = m.tl jx)
    (hsh : m'.sh.st = St.phC (setRec t x { r with key := some kx, status := .completed }))
    (hw : WInv m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some jx))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelF s' (setRec t x { r with key := some kx, status := .completed }) m' :=
  RelFK.deliverU h hx hk hE kx jx hlinkx hcoll htab hsh hw hix hsteps htl hte hpend hwho htr

/-- Delivery of a key at a new key index to an unexposed session, when no completed session of
its context has that key. -/
theorem deliverFresh (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ¬ ExpC t x r) (kx : K)
    (hfree : ∀ y q, t.recs y = some q → q.status = .completed → rctx y q = rctx x r →
      q.key ≠ some kx)
    (hsh : m'.sh.st = St.phC (setRec t x { r with key := some kx, status := .completed }))
    (hw : WInv m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some m.sh.steps))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelF s' (setRec t x { r with key := some kx, status := .completed }) m' :=
  RelFK.deliverFresh h hx hk hE kx hfree hsh hw hix hsteps htl hte hpend hwho htr

/-- Delivery of the key of the completed partner at its key index to an unexposed session. -/
theorem deliverLink (h : RelF s t m) {x : Inst} {r p : Rec K} (hx : t.recs x = some r)
    (hk : r.key = none) (hE : ¬ ExpC t x r) (hp : t.recs (x.1, r.peer) = some p)
    (hpt : Partner x r p) {kp : K} (hpk : p.key = some kp) {jp : ℕ}
    (hjp : m.sh.ix (x.1, r.peer) = some jp)
    (hsh : m'.sh.st = St.phC (setRec t x { r with key := some kp, status := .completed }))
    (hw : WInv m'.sh) (hix : m'.sh.ix = Function.update m.sh.ix x (some jp))
    (hsteps : m.sh.steps ≤ m'.sh.steps) (htl : m'.tl = m.tl) (hte : m'.te = m.te)
    (hpend : m'.pend = []) (hwho : s'.who = s.who) (htr : s'.tr = s.tr) :
    RelF s' (setRec t x { r with key := some kp, status := .completed }) m' :=
  RelFK.deliverLink h hx hk hE hp hpt hpk hjp hsh hw hix hsteps htl hte hpend hwho htr

/-- The shadow after an adversary event is the shadow of the state after the event. -/
theorem shadow_adv (h : RelF s t m) (a : AEv K) (kf : K) :
    (wNext m.sh (.inr a) default).st = St.phC (advSt t a kf) := RelFK.shadow_adv h a kf rfl

/-- **The relation after an adversary event of `F_AKE`**: an admissible event without a
collision keeps the relation, with the shadow advanced by the event. -/
theorem adv (h : RelF s t m) (a : AEv K) (ha : Admissible t a) (kf : K)
    (hc' : ¬ Collides t a kf) :
    RelF { s with cur := none } (advSt t a kf) { m with sh := wNext m.sh (.inr a) default } :=
  RelFK.adv h a ha kf rfl hc'

/-- **The relation after `newSession`.** -/
theorem newSession (h : RelF s t m) (sid : SessionId) (pid peer : PartyId) (role : Role) :
    RelF (shareIn (AE := AE) s (.inl (.newSession sid pid peer role)))
      (addSession t (sid, pid) peer role)
      { m with sh := wNext m.sh (.inl (.newSession sid pid peer role)) default } :=
  RelFK.newSession h sid pid peer role

/-- The stored transcript of the memo at a session with a key is that of the sharing layer. -/
theorem look_eq (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) : m.look x = s.tr (rctx x r, k) := RelFK.look_eq h hx hk

/-- The pending answer of the memo at a session with a key. -/
theorem pendOf_eq (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) :
    m.pendOf x = match m.sh.ix x with
      | some j => .link j
      | none => .exp (rctx x r) k := RelFK.pendOf_eq h hx hk

/-- The stored transcript and the pending answer of the memo at a session without a key. -/
theorem look_none (h : RelF s t m) {x : Inst} (hx : keyOf t x = none) :
    m.look x = none ∧ m.pendOf x = .pass := RelFK.look_none h hx

/-- **The relation after a `getKey` that changes no transcript.** -/
theorem getKey_frame (h : RelF s t m) (x : Inst) (w : WSt K) (hst : w.st = m.sh.st)
    (hw : WInv w) (hix : w.ix = m.sh.ix) (hsteps : m.sh.steps ≤ w.steps) :
    RelF { s with cur := some x } t { m with sh := w } :=
  RelFK.getKey_frame h x w hst hw hix hsteps

open Classical in
/-- **The relation after the first read of a completed session.** The transcript `v` is stored
for the context and the key of the session and for its key index. -/
theorem storeLink (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) {j : ℕ} (hj : m.sh.ix x = some j) (v : V) (w : WSt K)
    (hst : w.st = m.sh.st) (hw : WInv w) (hix : w.ix = m.sh.ix) (hsteps : m.sh.steps ≤ w.steps) :
    RelF { s with cur := some x, tr := Function.update s.tr (rctx x r, k) (some v) } t
      { m with sh := w, tl := Function.update m.tl j (some v) } :=
  RelFK.storeLink h hx hk hj v w hst hw hix hsteps

open Classical in
/-- **The relation after the first read of an exposed session.** The transcript `v` is stored
for the context and the adversary key of the session. -/
theorem storeExp (h : RelF s t m) {x : Inst} {r : Rec K} (hx : t.recs x = some r) {k : K}
    (hk : r.key = some k) (hc : r.status = .compromised) (v : V) (w : WSt K)
    (hst : w.st = m.sh.st) (hw : WInv w) (hix : w.ix = m.sh.ix) (hsteps : m.sh.steps ≤ w.steps) :
    RelF { s with cur := some x, tr := Function.update s.tr (rctx x r, k) (some v) } t
      { m with sh := w, te := Function.update m.te (rctx x r, k) (some v) } :=
  RelFK.storeExp h hx hk hc v w hst hw hix hsteps

end RelF

end Link

/-! ## A uniform key avoids a fixed key -/

section Sample

open Classical in
/-- **A diagonal sub-coupling outside an event.** A sub-distribution is coupled with itself on
the diagonal outside the event `B`, at the grade of the mass of `B`. -/
theorem liftRApprox_self_diag {α : Type} (d : SDistr α) (B : α → Prop) {ε : ℝ≥0∞}
    (hB : ∑' a, (if B a then d (some a) else 0) ≤ ε) :
    liftRApprox ε (fun a b => a = b ∧ ¬ B a) d d := by
  set w : SDistr (α × α) := d.bind fun x => if B x then SDistr.fail else SDistr.pure (x, x)
  have hjoint : ∀ a b, w (some (a, b)) = if a = b ∧ ¬ B a then d (some a) else 0 := by
    intro a b
    rw [SDistr.bind_apply_some, tsum_eq_single a]
    · by_cases hab : a = b
      · subst hab; by_cases hB : B a <;> simp [hB]
      · by_cases hB : B a <;> simp [hB, hab]
    · intro x hx
      by_cases hBx : B x <;> simp [hBx, hx]
  have hrow : ∀ a, ∑' b, w (some (a, b)) = if ¬ B a then d (some a) else 0 := by
    intro a
    simp_rw [hjoint]
    rw [tsum_eq_single a fun b hb => by simp [Ne.symm hb]]
    simp
  have hcol : ∀ b, ∑' a, w (some (a, b)) = if ¬ B b then d (some b) else 0 := by
    intro b
    simp_rw [hjoint]
    rw [tsum_eq_single b fun a ha => by simp [ha]]
    simp
  have hdef : ∑' a, (d (some a) - if ¬ B a then d (some a) else 0) ≤ ε := by
    refine le_trans (le_of_eq (tsum_congr fun a => ?_)) hB
    by_cases hBa : B a <;> simp [hBa]
  refine ⟨⟨w, fun a => ?_, fun b => ?_, ?_, ?_⟩, fun a b hw => ?_⟩
  · rw [hrow]; split_ifs <;> simp
  · rw [hcol]; split_ifs <;> simp
  · simp_rw [hrow]; exact hdef
  · simp_rw [hcol]; exact hdef
  · rw [hjoint] at hw
    split_ifs at hw with h
    · exact h
    · exact absurd rfl hw

variable {K : Type} [Fintype K] [Nonempty K]

open Classical in
/-- **A uniform key avoids a fixed key**: two uniform draws from equal heaps are coupled on
the diagonal, with the drawn key other than `k₀`, at the grade `1 / |K|`. -/
theorem rHoareApprox_sample_ne (k₀ : K) :
    rHoareApprox (Fintype.card K : ℝ≥0∞)⁻¹ eqPre (SPComp.sample K) (SPComp.sample K)
      (fun a h b h' => h = h' ∧ a = b ∧ a ≠ k₀) := by
  rintro h₁ h₂ (rfl : h₁ = h₂)
  refine liftRApprox_mono_rel (R := fun p q => p = q ∧ ¬ (p.1 = k₀))
    (fun p q hpq => ?_) (liftRApprox_self_diag _ _ ?_)
  · obtain ⟨rfl, hne⟩ := hpq; exact ⟨rfl, rfl, hne⟩
  · have hs : ∀ (a : K) (h' : Heap), SPComp.sample K h₁ (some (a, h')) =
        if h' = h₁ then (Fintype.card K : ℝ≥0∞)⁻¹ else 0 := by
      intro a h'
      simp only [SPComp.sample]
      rw [SDistr.bind_apply_some, tsum_eq_single a]
      · by_cases hh : h' = h₁
        · subst hh; simp [SDistr.uniform_apply_some]
        · have : h₁ ≠ h' := Ne.symm hh
          simp [hh, this]
      · intro x hx; simp [hx]
    rw [tsum_eq_single (k₀, h₁)]
    · simp [hs]
    · rintro ⟨a, h'⟩ hne
      by_cases ha : a = k₀
      · subst ha
        have : h' ≠ h₁ := fun e => hne (by rw [e])
        simp [hs, this]
      · simp [ha]

end Sample

/-! ## Sharing by key against sharing by link: the coupling -/

section Couple

variable {K V AE R σ : Type} [Fintype K] [Nonempty K] [Inhabited K]

/-- **A forwarding simulator with static corruption over the key functionality `FA`**, for an
invariant `Inv` of its state and the state of `FA`: it forwards honest events unchanged and
passes their answers, it calls no honest event on an adversary event, it corrupts no party that a
session of `FA` names, and `Inv` holds at the start and after every activation. -/
structure StaticFwdK (FA : Sys (St K) (HEv ⊕ AEv K) (HOut K ⊕ AOut))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (Inv : σ → St K → Prop) : Prop where
  /-- The invariant holds at the start. -/
  init : Inv π.init initSt
  /-- Honest events are forwarded and their answers passed. -/
  honest : ∀ p h q, IsOutcome (π.start p (.inl h)) q → q.2 = .inl (.inl h) ∧ F.phase q.1 = none
  /-- An adversary event calls no honest event. -/
  advDec : ∀ p a q h, IsOutcome (π.start p (.inr a)) q → q.2 ≠ .inl (.inl h)
  /-- A corrupted party is named by no session. -/
  admissible : ∀ p t e q a, Inv p t → IsOutcome (π.start p e) q → q.2 = .inl (.inr a) →
    Admissible t a
  /-- The invariant after an activation without a call. -/
  presOut : ∀ p t e q o, Inv p t → IsOutcome (π.start p e) q → q.2 = .inr o → Inv q.1 t
  /-- The invariant after an activation with a call. -/
  presCall : ∀ p t e q g t' o, Inv p t → IsOutcome (π.start p e) q → q.2 = .inl g →
    IsOutcome (FA.step t g) (t', o) → Inv (F.reset q.1) t'

/-- **A forwarding simulator with static corruption**: `StaticFwdK` over `F_AKE` with uniform
keys and unlinked delivery. -/
abbrev StaticFwd (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (Inv : σ → St K → Prop) : Prop :=
  StaticFwdK (F_AKE (K := K) (SPComp.sample K) true) π F Inv

/-- The relation at the split `sp` of the real stack with the sharing layer over `π` over
`F_AKEK` and of `π` over the memo over `FRK`: equal states of `π` and of the key functionality,
the invariant, and `RelFK sp`. -/
def RelBK {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D) (Inv : σ → St K → Prop)
    (a : ShareSt K V × (σ × St K)) (b : σ × (MemoSt K V × St K)) : Prop :=
  a.2.1 = b.1 ∧ a.2.2 = b.2.2 ∧ Inv a.2.1 a.2.2 ∧ RelFK sp a.1 a.2.2 b.2.1

/-- The relation of the real stack with the sharing layer over `π` over `F_AKE` and of `π` over
the memo over `FR`: `RelBK` at the split without a datum. -/
def RelB (Inv : σ → St K → Prop) (a : ShareSt K V × (σ × St K))
    (b : σ × (MemoSt K V × St K)) : Prop :=
  RelBK (KeySplit.trivial K) Inv a b

/-- The draw of an adversary event of `F_AKEK fr`: the kernel `fr` at the proposal of a
delivery. -/
noncomputable def drawOfK (fr : K → SPComp K) : AEv K → SPComp K
  | .newKey _ _ k => fr k
  | .newKeyUnlinked _ _ k => fr k
  | _ => SPComp.pure default

/-- The draw of an adversary event of `F_AKE`: a uniform key at a delivery. -/
noncomputable def drawOf (ae : AEv K) : SPComp K := drawOfK (fun _ => SPComp.sample K) ae

/-- The answer of `F_AKE` to an adversary event. -/
def advOut (t : St K) : AEv K → AOut
  | .poll => .notice (pollStep t).2
  | _ => .ack

omit [Fintype K] [Nonempty K] in
/-- The adversary port of `F_AKEK fr` with unlinked delivery, by its draw. -/
theorem advSys_step_eqK (fr : K → SPComp K) (t : St K) (ae : AEv K) :
    (advSysImp (fun _ => false) true fr).step t ae =
      SPComp.map (fun kf => (advSt t ae kf, advOut t ae)) (drawOfK fr ae) := by
  cases ae <;> simp [advSysImp, advSt, advOut, drawOfK, SPComp.map, SPComp.pure_bind]

/-- The adversary port of `F_AKE` with unlinked delivery, by its draw. -/
theorem advSys_step_eq (t : St K) (ae : AEv K) :
    (advSysImp (fun _ => false) true (fun _ => SPComp.sample K)).step t ae =
      SPComp.map (fun kf => (advSt t ae kf, advOut t ae)) (drawOf ae) :=
  advSys_step_eqK _ t ae

omit [Fintype K] [Nonempty K] in
/-- The draws of an adversary event from a kernel that keeps the stand-in of the proposal have
the stand-in of the proposal of the event. -/
theorem drawOfK_ph {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D) {fr : K → SPComp K}
    (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p) {ae : AEv K} {kf : K}
    (h : IsOutcome (drawOfK fr ae) kf) : sp.ph kf = sp.ph (propOf (.inr ae : HEv ⊕ AEv K)) := by
  cases ae with
  | newKey _ _ k => exact hfr k kf h
  | newKeyUnlinked _ _ k => exact hfr k kf h
  | _ => obtain rfl := isOutcome_pure h; rfl

omit [Inhabited K] in
/-- Every key is a possible outcome of a uniform draw. -/
theorem isOutcome_sample (k : K) : IsOutcome (SPComp.sample K) k := by
  refine ⟨Heap.empty, Heap.empty, ?_⟩
  classical
  simp only [SPComp.sample]
  rw [SDistr.bind_apply_some, tsum_eq_single k fun a ha => by simp [ha]]
  simp [SDistr.uniform_apply_some]

end Couple

section Couple2

variable {K V AE R σ : Type} [Fintype K] [Nonempty K] [Inhabited K]

/-- Two binds over one head are coupled at grade `ε` when their continuations are coupled at
grade `ε` at every possible outcome of the head. -/
theorem rHoareApprox_bind_outcome {α β γ : Type} {c : SPComp α} {f₁ : α → SPComp β}
    {f₂ : α → SPComp γ} {ε : ℝ≥0∞} {Ψ : RPost β γ}
    (hf : ∀ q, IsOutcome c q → rHoareApprox ε eqPre (f₁ q) (f₂ q) Ψ) :
    rHoareApprox ε eqPre (SPComp.bind c f₁) (SPComp.bind c f₂) Ψ := by
  obtain ⟨δ, c', g, hc, hg⟩ := exists_bind_pure_of_isOutcome c (IsOutcome c) fun _ h => h
  rw [hc, SPComp.bind_assoc, SPComp.bind_assoc]
  refine rHoareApprox_mono_eps (le_of_eq (zero_add ε))
    (rHoareApprox_bind (rHoareApprox_refl_of_pre c' fun _ _ h => h) fun b b' => ?_)
  refine rHoareApprox_of_pre_fact (P := b = b') (fun _ _ hh => hh.1) fun hb => ?_
  subst hb
  simp only [SPComp.pure_bind]
  exact rHoareApprox_conseq (fun _ _ hh => (hh : eqPost b _ b _).2) (fun _ _ _ _ => id) le_rfl
    (hf _ (hg b))

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- A collision determines the fresh key. -/
theorem collides_unique {t : St K} {ae : AEv K} {kf kf' : K} (h : Collides t ae kf)
    (h' : Collides t ae kf') : kf = kf' := by
  cases ae with
  | newKeyUnlinked sid pid k =>
    obtain ⟨r, p, hr, hp, -, hk⟩ := h
    obtain ⟨r', p', hr', hp', -, hk'⟩ := h'
    rw [hr] at hr'; cases hr'
    rw [hp] at hp'; cases hp'
    exact Option.some.inj (hk.symm.trans hk')
  | _ => exact h.elim

/-- **A key kernel avoids a fixed key at the grade `ε`**: for every proposal `p` and key `k₀`,
two draws of `fr p` from equal heaps are coupled on the diagonal, with a possible draw other than
`k₀`, at the grade `ε`. -/
def Avoids (fr : K → SPComp K) (ε : ℝ≥0∞) : Prop :=
  ∀ p k₀, rHoareApprox ε eqPre (fr p) (fr p)
    (fun a h b h' => h = h' ∧ a = b ∧ a ≠ k₀ ∧ IsOutcome (fr p) a)

omit [Inhabited K] in
/-- A uniform key avoids a fixed key at the grade `1 / |K|`. -/
theorem avoids_sample : Avoids (fun _ => SPComp.sample K) (Fintype.card K : ℝ≥0∞)⁻¹ :=
  fun _ k₀ => rHoareApprox_conseq (fun _ _ h => h)
    (fun a _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, isOutcome_sample a⟩) le_rfl
    (rHoareApprox_sample_ne k₀)

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The key of the split without a datum is injective in the secret part. -/
theorem trivial_key_injective (d : Unit) :
    Function.Injective fun s => (KeySplit.trivial K).key s d := fun _ _ h => h

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The key of the split of a pair into its first component and the datum `d` is injective in
the first component. -/
example {Ks D : Type} (d : D) :
    Function.Injective fun s => (⟨Prod.mk, Prod.snd, fun _ _ => rfl⟩ : KeySplit (Ks × D) Ks D).key
      s d :=
  fun _ _ h => (Prod.mk.inj h).1

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- **The fresh-key kernel of a split avoids a fixed key at the grade `1 / |Ks|`** when the key
is injective in the secret part. -/
theorem avoids_fresh {Ks D : Type} [Fintype Ks] [Nonempty Ks] (sp : KeySplit K Ks D)
    (hinj : ∀ d, Function.Injective fun s => sp.key s d) :
    Avoids sp.fresh (Fintype.card Ks : ℝ≥0∞)⁻¹ := by
  classical
  intro p k₀
  have hc : ∀ s₀ : Ks, (∀ s, sp.key s (sp.dat p) = k₀ → s = s₀) →
      rHoareApprox (Fintype.card Ks : ℝ≥0∞)⁻¹ eqPre (sp.fresh p) (sp.fresh p)
        (fun a h b h' => h = h' ∧ a = b ∧ a ≠ k₀ ∧ IsOutcome (sp.fresh p) a) := by
    intro s₀ hs₀
    simp only [KeySplit.fresh, SPComp.map]
    refine rHoareApprox_mono_eps (le_of_eq (add_zero _))
      (rHoareApprox_bind (rHoareApprox_sample_ne s₀) fun a b => ?_)
    refine rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_)
    obtain ⟨rfl, rfl, hne⟩ := hh
    exact ⟨rfl, rfl, fun he => hne (hs₀ a he), isOutcome_map _ (isOutcome_sample a)⟩
  by_cases h : ∃ s, sp.key s (sp.dat p) = k₀
  · obtain ⟨s₀, hs₀⟩ := h
    exact hc s₀ fun s hs => hinj _ (hs.trans hs₀.symm)
  · exact hc (Classical.arbitrary Ks) fun s hs => absurd ⟨s, hs⟩ h

omit [Fintype K] [Nonempty K] in
/-- **Coupling of the draws of an adversary event of `F_AKEK fr`**: for a kernel that avoids a
fixed key at the grade `ε`, two maps of the draw are coupled at the grade `ε` when their values
are related at every draw without a collision. -/
theorem rHoareApprox_map_drawK {α β : Type} (fr : K → SPComp K) {ε : ℝ≥0∞} (hav : Avoids fr ε)
    (t : St K) (ae : AEv K) {f : K → α} {g : K → β} {Ψ : RPost α β}
    (hf : ∀ kf h, IsOutcome (drawOfK fr ae) kf → ¬ Collides t ae kf → Ψ (f kf) h (g kf) h) :
    rHoareApprox ε eqPre
      (SPComp.bind (drawOfK fr ae) fun kf => SPComp.pure (f kf))
      (SPComp.bind (drawOfK fr ae) fun kf => SPComp.pure (g kf)) Ψ := by
  classical
  have hrefl : (∀ kf, ¬ Collides t ae kf) →
      rHoareApprox ε eqPre
        (SPComp.bind (drawOfK fr ae) fun kf => SPComp.pure (f kf))
        (SPComp.bind (drawOfK fr ae) fun kf => SPComp.pure (g kf)) Ψ :=
    fun hn => rHoareApprox_bind_outcome fun a ha => rHoareApprox_mono_eps bot_le
      (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => by
        cases (hh : h = h'); exact hf a h ha (hn a)))
  cases ae with
  | newKeyUnlinked sid pid k =>
    set k₀ : K := if hc : ∃ kf, Collides t (.newKeyUnlinked sid pid k) kf then hc.choose
      else default
    have hk₀ : ∀ kf, Collides t (.newKeyUnlinked sid pid k) kf → kf = k₀ := fun kf hc => by
      have he : ∃ kf, Collides t (.newKeyUnlinked sid pid k) kf := ⟨kf, hc⟩
      simp only [k₀, he, ↓reduceDIte]
      exact collides_unique hc he.choose_spec
    refine rHoareApprox_mono_eps (le_of_eq (add_zero _))
      (rHoareApprox_bind (hav k k₀) fun a b => ?_)
    refine rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_)
    obtain ⟨rfl, rfl, hne, hout⟩ := hh
    exact hf a h hout fun hc => hne (hk₀ a hc)
  | idle => exact hrefl fun _ h => h
  | poll => exact hrefl fun _ h => h
  | corrupt _ => exact hrefl fun _ h => h
  | impersonate _ _ => exact hrefl fun _ h => h
  | newKey _ _ _ => exact hrefl fun _ h => h

/-- **Coupling of the draws of an adversary event**: two maps of the draw are coupled at the
grade `1 / |K|` when their values are related at every draw without a collision. -/
theorem rHoareApprox_map_draw {α β : Type} (t : St K) (ae : AEv K) {f : K → α} {g : K → β}
    {Ψ : RPost α β}
    (hf : ∀ kf h, IsOutcome (drawOf ae) kf → ¬ Collides t ae kf → Ψ (f kf) h (g kf) h) :
    rHoareApprox (Fintype.card K : ℝ≥0∞)⁻¹ eqPre
      (SPComp.bind (drawOf ae) fun kf => SPComp.pure (f kf))
      (SPComp.bind (drawOf ae) fun kf => SPComp.pure (g kf)) Ψ :=
  rHoareApprox_map_drawK _ avoids_sample t ae hf

end Couple2

section Couple3

variable {K V AE R σ : Type} [Fintype K] [Nonempty K] [Inhabited K]

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- A possible outcome of a bind into a point mass. -/
theorem isOutcome_bind_pure {α β : Type} {c : SPComp α} {f : α → β} {a : α}
    (h : IsOutcome c a) : IsOutcome (SPComp.bind c fun x => SPComp.pure (f x)) (f a) :=
  isOutcome_map f h

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The step of the real stack with the sharing layer over `π` over `F_AKEK fr`. -/
theorem shareStack_stepK (fr : K → SPComp K) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (s : ShareSt K V) (p : σ)
    (t : St K) (e : HEv ⊕ AE) :
    ((shareLayer (AE := AE) (R := R) sm hsm).withSub
        (π.withSub (F_AKEK fr true))).step (s, (p, t)) e =
      SPComp.bind (π.start p e) fun q =>
        SPComp.bind (π.drive (F_AKEK fr true) π.fuel q.1 q.2 t) fun p' =>
          SPComp.bind (sharePost sm (shareIn s e) p'.2.2) fun r =>
            SPComp.pure ((r.1, (p'.1, p'.2.1)), r.2) := by
  simp only [Hybrid.withSub, MultiHybrid.withSub, shareLayer, SPComp.pure_bind, SPComp.bind_assoc]

omit [Fintype K] [Nonempty K] in
/-- The step of `π` over the memo at the split `sp` over `FRK fr`. -/
theorem memoStack_stepK {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D) (fr : K → SPComp K)
    (sm : K → SPComp V)
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R) (p : σ)
    (m : MemoSt K V) (t : St K) (e : HEv ⊕ AE) :
    ((simSCOver (V := V) π F).withSub ((linkMemoK (K := K) (V := V) sp).withSub
        (FRK fr sm))).step (p, (m, t)) e =
      SPComp.bind (π.start p e) fun q =>
        SPComp.bind ((simSCOver (V := V) π F).drive
            ((linkMemoK (K := K) (V := V) sp).withSub (FRK fr sm)) 0 q.1 (decK q.2) (m, t))
          fun p' => SPComp.pure ((p'.1, p'.2.1), p'.2.2) := by
  simp only [MultiHybrid.withSub, simSCOver, SPComp.map, SPComp.pure_bind, SPComp.bind_assoc]

omit [Fintype K] [Nonempty K] in
/-- **One activation of the two stacks at the split `sp`.** For a kernel `fr` that keeps the
stand-in of the proposal and avoids a fixed key at the grade `ε`, from related states, an
activation of the real stack with the sharing layer over `π` over `F_AKEK fr` and an activation
of `π` over the memo at `sp` over `FRK fr sm` are coupled at the grade `ε`, with equal outputs
and related states. -/
theorem shareStack_step_coupleK {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (fr : K → SPComp K) (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p) {ε : ℝ≥0∞}
    (hav : Avoids fr ε) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (hF : IsFwd π F) {Inv : σ → St K → Prop} (hS : StaticFwdK (F_AKEK fr true) π F Inv)
    (a : ShareSt K V × (σ × St K)) (b : σ × (MemoSt K V × St K)) (hab : RelBK sp Inv a b)
    (e : HEv ⊕ AE) :
    rHoareApprox ε eqPre
      (((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
        (π.withSub (F_AKEK fr true))).step a e)
      (((simSCOver (V := V) π F).withSub ((linkMemoK (K := K) (V := V) sp).withSub
        (FRK fr sm))).step b e)
      (stepPost (RelBK sp Inv)) := by
  obtain ⟨s, p, t⟩ := a
  obtain ⟨p', m, t'⟩ := b
  obtain ⟨hp, ht, hInv, hR⟩ := hab
  simp only at hp ht hInv hR
  subst hp ht
  rw [shareStack_stepK, memoStack_stepK, hF.fuel_eq]
  refine rHoareApprox_bind_outcome fun q hq => ?_
  obtain ⟨p₁, d⟩ := q
  rcases d with g | o
  · simp only [MultiHybrid.drive, hF.finish_eq, simSCOver, decK, SPComp.bind_assoc,
      SPComp.pure_bind]
    rcases g with hh | ae
    · obtain ⟨he, hph⟩ : e = .inl hh ∧ F.phase p₁ = none := by
        rcases e with h' | a'
        · obtain ⟨h1, h2⟩ := hS.honest p h' _ hq
          simp only [Sum.inl.injEq] at h1
          exact ⟨by rw [h1], h2⟩
        · exact absurd rfl (hS.advDec p a' _ hh hq)
      subst he
      have hInv' : ∀ t' o, IsOutcome ((F_AKEK fr true).step t (.inl hh))
          (t', o) → Inv (F.reset p₁) t' :=
        fun t' o ho => hS.presCall p t _ _ _ t' o hInv hq rfl ho
      obtain ⟨msh, mtl, mte, mpend⟩ := m
      obtain rfl : mpend = [] := hR.pend
      rcases hh with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
      · simp only [F_AKEK, F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          Hybrid.withSub, linkMemoK, memoPreK, FRK, FRImp, chanHon, memoPost, hph, fwdOut,
          sharePost, SPComp.pure_bind, SPComp.map] at hInv' ⊢
        refine rHoareApprox_mono_eps bot_le
          (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
        exact ⟨hh, ⟨rfl, rfl, hInv' _ _ (isOutcome_pure_iff.mpr rfl),
          hR.newSession (AE := AE) sid pid peer role⟩, rfl⟩
      · simp only [F_AKEK, F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          Hybrid.withSub, linkMemoK, FRK, FRImp, chanHon, hph, fwdOut,
          SPComp.pure_bind, SPComp.bind_assoc, SPComp.map] at hInv' ⊢
        have hInvT : Inv (F.reset p₁) t := hInv' _ _ (isOutcome_pure_iff.mpr rfl)
        clear hInv'
        rcases hk : keyOf t (sid, pid) with _ | k
        · obtain ⟨hl, hpo⟩ := hR.look_none hk
          have hco : chanOut (fun _ k => sm k) t (sid, pid) = SPComp.pure (.key none) := by
            unfold keyOf at hk
            rcases hx : t.recs (sid, pid) with _ | r
            · simp [chanOut, hx]
            · rw [hx] at hk
              simp only [Option.bind_some] at hk
              simp [chanOut, hx, hk]
          simp only [sharePost, memoPreK, hl, hpo, Sys.ofPorts_step_inl, hco, SPComp.pure_bind,
            memoPost, shareIn, SPComp.map]
          refine rHoareApprox_mono_eps bot_le
            (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
          exact ⟨hh, ⟨rfl, rfl, hInvT, hR.getKey_frame _ _ rfl
            (wInv_nextK sp hR.winv _ _ fun h => by simp [isNewKey] at h) rfl
            (Nat.le_add_right _ _)⟩, rfl⟩
        · obtain ⟨r, hx, hkr⟩ : ∃ r, t.recs (sid, pid) = some r ∧ r.key = some k := by
            rcases hx : t.recs (sid, pid) with _ | r
            · simp [keyOf, hx] at hk
            · exact ⟨r, rfl, by simpa [keyOf, hx] using hk⟩
          have hco : chanOut (fun _ k => sm k) t (sid, pid) =
              SPComp.map (fun v => HOut.key (some v)) (sm k) := by
            simp [chanOut, hx, hkr]
          have hctx : (shareIn (AE := AE) s (.inl (.getKey sid pid))).ctx =
              some (rctx (sid, pid) r) := by
            simp [shareIn, ShareSt.ctx, hR.who, hx, rctx]
          have hstr : (shareIn (AE := AE) s (.inl (.getKey sid pid))).tr = s.tr := rfl
          have hlk := hR.look_eq hx hkr
          rcases hv : s.tr (rctx (sid, pid) r, k) with _ | v
          · rw [hv] at hlk
            have hpo := hR.pendOf_eq hx hkr
            simp only [sharePost, shareKey, hctx, hstr, hv, memoPreK, hlk, Sys.ofPorts_step_inl,
              hco, SPComp.pure_bind, SPComp.map, SPComp.bind_assoc, memoPost, hpo]
            have hw := wInv_nextK sp hR.winv (.inl (.getKey sid pid))
              (sp.ph (propOf (.inl (.getKey sid pid)))) fun h => by simp [isNewKey] at h
            rcases hj : msh.ix (sid, pid) with _ | j
            · have hc : r.status = .compromised := by
                have hs := hR.status_keyed hx hkr
                split_ifs at hs with hE
                · exact hs
                · obtain ⟨j, hj'⟩ := hR.ix_of_completed hx hs
                  simp only at hj'
                  rw [hj] at hj'
                  cases hj'
              refine rHoareApprox_bind_outcome fun v _ => rHoareApprox_mono_eps bot_le
                (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
              exact ⟨hh, ⟨rfl, rfl, hInvT,
                hR.storeExp hx hkr hc v _ rfl hw rfl (Nat.le_add_right _ _)⟩, rfl⟩
            · refine rHoareApprox_bind_outcome fun v _ => rHoareApprox_mono_eps bot_le
                (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
              exact ⟨hh, ⟨rfl, rfl, hInvT,
                hR.storeLink hx hkr hj v _ rfl hw rfl (Nat.le_add_right _ _)⟩, rfl⟩
          · rw [hv] at hlk
            simp only [sharePost, shareKey, hctx, hstr, hv, memoPreK, hlk, Sys.ofPorts_step_inr,
              advSysImp, SPComp.pure_bind, SPComp.map, memoPost]
            refine rHoareApprox_mono_eps bot_le
              (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
            exact ⟨hh, ⟨rfl, rfl, hInvT, hR.getKey_frame _ _ rfl hR.winv rfl le_rfl⟩, rfl⟩
    · obtain ⟨a', rfl⟩ : ∃ a', e = .inr a' := by
        rcases e with h' | a'
        · exact absurd (hS.honest p h' _ hq).1 (by simp)
        · exact ⟨a', rfl⟩
      have hpre : memoPreK sp m (.inr ae) = ({ m with
          sh := wNextK sp m.sh (.inr ae) (sp.ph (propOf (.inr ae))), pend := .pass :: m.pend },
          .inr ae) := by
        cases ae <;> rfl
      have hstepF : (F_AKEK fr true).step t (.inr ae) = SPComp.bind (drawOfK fr ae) fun kf =>
          SPComp.pure (advSt t ae kf, .inr (advOut t ae)) := by
        simp only [F_AKEK, F_AKEImpK, Sys.ofPorts_step_inr, advSys_step_eqK, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
      have hstepR : (FRK fr sm).step t (.inr ae) = SPComp.bind (drawOfK fr ae) fun kf =>
          SPComp.pure (advSt t ae kf, .inr (advOut t ae)) := by
        simp only [FRK, FRImp, Sys.ofPorts_step_inr, advSys_step_eqK, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
      have hph : ∀ (W : Type) (ph : Option R), ∃ rr,
          fwdOut (V := W) F.ack ph (.inr (advOut t ae)) = .inr rr :=
        fun W ph => by cases ph <;> exact ⟨_, rfl⟩
      obtain ⟨rr, hrr⟩ := hph V (F.phase p₁)
      obtain ⟨rk, hrk⟩ := hph K (F.phase p₁)
      have hrkr : rk = rr := by
        cases hp : F.phase p₁ <;> simp only [hp, fwdOut, Sum.inr.injEq] at hrr hrk <;>
          rw [← hrr, ← hrk]
      subst hrkr
      simp only [hstepF, Hybrid.withSub, linkMemoK, hpre, hstepR, SPComp.bind_assoc,
        SPComp.pure_bind, hrr, hrk, sharePost, memoPost, shareIn]
      refine rHoareApprox_map_drawK fr hav t ae ?_
      intro kf h hkf hc
      refine ⟨rfl, ⟨rfl, rfl, ?_, ?_⟩, rfl⟩
      · refine hS.presCall p t (.inr a') _ (.inr ae) (advSt t ae kf) (.inr (advOut t ae)) hInv hq
          rfl ?_
        rw [hstepF]
        exact isOutcome_bind_pure hkf
      · exact hR.adv ae (hS.admissible p t (.inr a') _ ae hInv hq rfl) kf
          (drawOfK_ph sp hfr hkf) hc
  · obtain ⟨rr, rfl⟩ : ∃ rr, o = .inr rr := by
      rcases o with h' | rr
      · exact absurd rfl (hF.start_noHon p e _ hq h')
      · exact ⟨rr, rfl⟩
    rcases e with h0 | a0
    · exact absurd (hS.honest p h0 _ hq).1 (by simp)
    simp only [MultiHybrid.drive, decK, SPComp.pure_bind, sharePost]
    refine rHoareApprox_mono_eps bot_le (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
    refine ⟨hh, ⟨rfl, rfl, hS.presOut p t _ _ _ hInv hq rfl, ?_⟩, rfl⟩
    exact hR.frame rfl hR.sh hR.winv rfl le_rfl rfl rfl hR.pend rfl rfl hR.status

omit [Inhabited K] in
/-- The step of the real stack with the sharing layer over `π` over `F_AKE`. -/
theorem shareStack_step (sm : K → SPComp V) (hsm : ∀ k, SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (s : ShareSt K V) (p : σ)
    (t : St K) (e : HEv ⊕ AE) :
    ((shareLayer (AE := AE) (R := R) sm hsm).withSub
        (π.withSub (F_AKE (SPComp.sample K) true))).step (s, (p, t)) e =
      SPComp.bind (π.start p e) fun q =>
        SPComp.bind (π.drive (F_AKE (SPComp.sample K) true) π.fuel q.1 q.2 t) fun p' =>
          SPComp.bind (sharePost sm (shareIn s e) p'.2.2) fun r =>
            SPComp.pure ((r.1, (p'.1, p'.2.1)), r.2) :=
  shareStack_stepK _ sm hsm π s p t e

/-- The step of `π` over the memo over `FR`. -/
theorem memoStack_step (sm : K → SPComp V)
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R) (p : σ)
    (m : MemoSt K V) (t : St K) (e : HEv ⊕ AE) :
    ((simSCOver (V := V) π F).withSub ((linkMemo (K := K) (V := V)).withSub (FR sm))).step
        (p, (m, t)) e =
      SPComp.bind (π.start p e) fun q =>
        SPComp.bind ((simSCOver (V := V) π F).drive ((linkMemo (K := K) (V := V)).withSub (FR sm))
            0 q.1 (decK q.2) (m, t)) fun p' =>
          SPComp.pure ((p'.1, p'.2.1), p'.2.2) :=
  memoStack_stepK _ _ sm π F p m t e

/-- **One activation of the two stacks.** From related states, an activation of the real stack
with the sharing layer over `π` over `F_AKE` and an activation of `π` over the memo over
`FR sm` are coupled at the grade `1 / |K|`, with equal outputs and related states. -/
theorem shareStack_step_couple (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (hF : IsFwd π F) {Inv : σ → St K → Prop} (hS : StaticFwd π F Inv)
    (a : ShareSt K V × (σ × St K)) (b : σ × (MemoSt K V × St K)) (hab : RelB Inv a b)
    (e : HEv ⊕ AE) :
    rHoareApprox (Fintype.card K : ℝ≥0∞)⁻¹ eqPre
      (((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
        (π.withSub (F_AKE (SPComp.sample K) true))).step a e)
      (((simSCOver (V := V) π F).withSub ((linkMemo (K := K) (V := V)).withSub (FR sm))).step b e)
      (stepPost (RelB Inv)) :=
  shareStack_step_coupleK (KeySplit.trivial K) _ (fun _ _ _ => rfl) avoids_sample sm hsm π F hF
    hS a b hab e

end Couple3

/-! ## The composition -/

section Compose

variable {K V AE R σ : Type} [Fintype K] [Nonempty K] [Inhabited K]

omit [Fintype K] [Nonempty K] in
/-- **Sharing by key against sharing by link at the split `sp`.** For a kernel `fr` that keeps
the stand-in of the proposal and avoids a fixed key at the grade `ε`, and a forwarding simulator
`π` with a static forwarding invariant over `F_AKEK fr`, the real stack with the sharing layer
over `π` over `F_AKEK fr` realizes `π` over the memo at `sp` over `FRK fr sm` with the bound
`rounds * ε`: one collision of a fresh key with the key of a completed partner per activation. -/
theorem shareStack_realizesK {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (fr : K → SPComp K) (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p) {ε : ℝ≥0∞}
    (hav : Avoids fr ε) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (hF : IsFwd π F) {Inv : σ → St K → Prop} (hS : StaticFwdK (F_AKEK fr true) π F Inv) :
    Realizes ((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
        (π.withSub (F_AKEK fr true)))
      ((simSCOver (V := V) π F).withSub ((linkMemoK (K := K) (V := V) sp).withSub (FRK fr sm)))
      (fun _ Z => Z.input.rounds * ε) :=
  realizes_of_couplingApprox _ _ (RelBK sp Inv) _ ⟨rfl, rfl, hS.init, relFK_init sp⟩
    fun a b e hab => shareStack_step_coupleK sp fr hfr hav sm hsm π F hF hS a b hab e

/-- **Sharing by key against sharing by link.** For a forwarding simulator `π` with a static
forwarding invariant, the real stack with the sharing layer over `π` over `F_AKE` realizes `π`
over the memo over `FR sm` with the bound `rounds / |K|`: one collision of a fresh key with the
key of a completed partner per activation. -/
theorem shareStack_realizes (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (hF : IsFwd π F) {Inv : σ → St K → Prop} (hS : StaticFwd π F Inv) :
    Realizes ((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
        (π.withSub (F_AKE (SPComp.sample K) true)))
      ((simSCOver (V := V) π F).withSub ((linkMemo (K := K) (V := V)).withSub (FR sm)))
      (fun _ Z => Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹) :=
  shareStack_realizesK (KeySplit.trivial K) _ (fun _ _ _ => rfl) avoids_sample sm hsm π F hF hS

/-- The bound of the memo over `FR`: over the keys `i` of the run of the environment `Z₁`
reduced through the memo, the advantage of the reduction `hopRed i Z₁` against the real view
under a uniform key and the ideal view. -/
noncomputable def memoBound (realV : K → SPComp V) (idealV : SPComp V) {ζ : Type}
    (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range ((linkMemo (K := K) (V := V)).reduceEnv Z).input.rounds,
    AdvantageA (SPComp.bind (SPComp.sample K) realV) idealV
      (hopRed realV idealV i ((linkMemo (K := K) (V := V)).reduceEnv Z))

/-- **The memo over `FR` realizes `F_SC₁`.** For views that neither touch the heap nor fail,
the memo over `FR realV` realizes `F_SC₁ realV idealV` with `memoBound`: the bound `scBound`
at the environment reduced through the memo, whose reuse terms are `0`. -/
theorem memo_realizes (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV) :
    Realizes ((linkMemo (K := K) (V := V)).withSub (FR realV)) (F_SC₁ realV idealV)
      (fun _ Z => memoBound realV idealV Z) := by
  intro ζ Z
  have h := Hybrid.adv_withSub (linkMemo (K := K) (V := V)) (FR realV) (F_SC realV idealV) Z
  unfold adv at h
  change Env.gap _ (view ((linkMemo (K := K) (V := V)).withSub (F_SC realV idealV))) Z ≤ _
  rw [h]
  refine (FR_realizes_F_SC realV idealV hR hI _ _).trans (le_of_eq ?_)
  simp only [scBound, memoBound, prBad_hyb_memo, add_zero]

/-- **The wrapper over the memo over `FR` realizes the wrapper over `F_SC₁`**, with
`memoBound` at the environment reduced through the wrapper. -/
theorem simSCOver_memo_realizes (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV) :
    Realizes ((simSCOver (V := V) π F).withSub ((linkMemo (K := K) (V := V)).withSub (FR realV)))
      ((simSCOver π F).withSub (F_SC₁ realV idealV))
      (fun _ Z => memoBound realV idealV ((simSCOver π F).reduceEnv (.inr .idle) Z)) := by
  intro ζ Z
  have h := MultiHybrid.adv_withSub (simSCOver (V := V) π F) (.inr .idle) (.inr .ack)
    (.inr .ack) ((linkMemo (K := K) (V := V)).withSub (FR realV)) (F_SC₁ realV idealV)
    (linkMemo_idleAt (FR_idleAt realV)) (F_SC₁_idleAt realV idealV) Z
  unfold adv at h
  change Env.gap _ _ Z ≤ _
  rw [h]
  exact memo_realizes realV idealV hR hI _ _

omit [Fintype K] [Nonempty K] in
/-- The bound of the memo at the split `sp` over `FRK sp.fresh`: over the keys `i` of the run of
the environment `Z₁` reduced through the memo, the chosen-datum advantage of the two-stage
reduction `hopRedK i Z₁` between the real view at a uniform secret part and the ideal view. -/
noncomputable def memoBoundK {Ks D : Type} [Fintype Ks] [Nonempty Ks] [Inhabited Ks]
    (sp : KeySplit K Ks D) (realV : K → SPComp V) (idealD : D → SPComp V) {ζ : Type}
    (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range ((linkMemoK (K := K) (V := V) sp).reduceEnv Z).input.rounds,
    (hopRedK sp realV idealD i ((linkMemoK (K := K) (V := V) sp).reduceEnv Z)).advantage
      (sp.real realV) idealD

omit [Fintype K] [Nonempty K] in
/-- **The memo at a split over `FRK sp.fresh` realizes `F_SC₁K`.** For views that neither touch
the heap nor fail, the memo at `sp` over `FRK sp.fresh realV` realizes `F_SC₁K sp realV idealD`
with `memoBoundK`: the bound `scBoundK` at the environment reduced through the memo, whose reuse
terms are `0`. -/
theorem memo_realizesK {Ks D : Type} [Fintype Ks] [Nonempty Ks] [Inhabited Ks]
    (sp : KeySplit K Ks D) (realV : K → SPComp V) (idealD : D → SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d)) :
    Realizes ((linkMemoK (K := K) (V := V) sp).withSub (FRK sp.fresh realV))
      (F_SC₁K sp realV idealD) (fun _ Z => memoBoundK sp realV idealD Z) := by
  intro ζ Z
  have h := Hybrid.adv_withSub (linkMemoK (K := K) (V := V) sp) (FRK sp.fresh realV)
    (F_SCK sp realV idealD) Z
  unfold adv at h
  change Env.gap _ (view ((linkMemoK (K := K) (V := V) sp).withSub (F_SCK sp realV idealD))) Z
    ≤ _
  rw [h]
  refine (FRK_realizes_F_SCK sp realV idealD hR hI _ _).trans (le_of_eq ?_)
  simp only [scBoundK, scBoundImp, memoBoundK, hopRedK, prBad_hybK_memo, add_zero]

omit [Fintype K] [Nonempty K] in
/-- **The wrapper over the memo at a split over `FRK sp.fresh` realizes the wrapper over
`F_SC₁K`**, with `memoBoundK` at the environment reduced through the wrapper. -/
theorem simSCOver_memo_realizesK {Ks D : Type} [Fintype Ks] [Nonempty Ks] [Inhabited Ks]
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (sp : KeySplit K Ks D) (realV : K → SPComp V) (idealD : D → SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d)) :
    Realizes ((simSCOver (V := V) π F).withSub
        ((linkMemoK (K := K) (V := V) sp).withSub (FRK sp.fresh realV)))
      ((simSCOver π F).withSub (F_SC₁K sp realV idealD))
      (fun _ Z => memoBoundK sp realV idealD ((simSCOver π F).reduceEnv (.inr .idle) Z)) := by
  intro ζ Z
  have h := MultiHybrid.adv_withSub (simSCOver (V := V) π F) (.inr .idle) (.inr .ack)
    (.inr .ack) ((linkMemoK (K := K) (V := V) sp).withSub (FRK sp.fresh realV))
    (F_SC₁K sp realV idealD) (linkMemoK_idleAt sp (FRK_idleAt sp.fresh realV))
    (F_SC₁K_idleAt sp realV idealD) Z
  unfold adv at h
  change Env.gap _ _ Z ≤ _
  rw [h]
  exact memo_realizesK sp realV idealD hR hI _ _

omit [Fintype K] [Nonempty K] in
/-- **KE-then-channel composition with one transcript per context, by the last hop.** Let the
key exchange `X` realize `F_AKEK fr` with unlinked delivery behind the opaque forwarding
simulator `π` with the bound `ε`, let `π` keep a static forwarding invariant over `F_AKEK fr`,
let the kernel `fr` keep the stand-in of the proposal at the split `sp` and avoid a fixed key at
the grade `ε₀`, and let the wrapper over the memo at `sp` over `FRK fr realV` realize the wrapper
over the functionality `G` with the bound `δ`. Then `X` behind the sharing layer realizes `G`
behind `chanSim π F` with the bound `ε` at the environment reduced through the sharing layer,
`rounds * ε₀`, and `δ`. -/
theorem shareStack_realizes_of_memo {τ μ Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (fr : K → SPComp K) (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p) {ε₀ : ℝ≥0∞}
    (hav : Avoids fr ε₀) (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F) {Inv : σ → St K → Prop}
    (hS : StaticFwdK (F_AKEK fr true) π F Inv)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKEK fr true) (Simulator.ofMultiHybrid π hπ) ε)
    (realV : K → SPComp V) (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (G : Sys μ (HEv ⊕ AEv K) (HOut V ⊕ AOut))
    {δ : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut V ⊕ R)) ζ → ℝ≥0∞}
    (hG : Realizes ((simSCOver (V := V) π F).withSub
        ((linkMemoK (K := K) (V := V) sp).withSub (FRK fr realV)))
      ((simSCOver π F).withSub G) δ) :
    RealizesSim ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X) G
      (chanSim π F)
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z) +
        Z.input.rounds * ε₀ + δ ζ Z) := by
  have hA : Realizes ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X)
      ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub
        (π.withSub (F_AKEK fr true)))
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z)) := by
    intro ζ Z
    have h := Hybrid.adv_withSub (shareLayer (AE := AE) (R := R) realV fun k => (hR k).2) X
      (π.withSub (F_AKEK fr true)) Z
    unfold adv at h
    change Env.gap _ _ Z ≤ _
    rw [h]
    exact hX _ _
  exact (hA.trans (shareStack_realizesK sp fr hfr hav realV hR π F hF hS)).trans hG

/-- **KE-then-channel composition with one transcript per context** (genuine UC). Let the key
exchange `X` realize `F_AKE` with uniform keys and unlinked delivery behind the opaque
forwarding simulator `π` with the bound `ε`, let `π` keep a static forwarding invariant, and
let the views `realV k` and `idealV` neither touch the heap nor fail.

*Ideal functionality.* `F_SC₁ realV idealV`: one transcript per key index of a completed
session, shared by its partners, and one per context and adversary key of an exposed session.

*Real world.* `X` followed by the sharing layer `shareLayer realV`, which keys one transcript
`realV k` per context and session key.

*Simulator.* `chanSim π F`.

*Bound.* For every environment `Z`: `ε` at the environment reduced through the sharing layer,
`rounds / |K|` for the collisions of fresh keys, and `memoBound` at the environment reduced
through the simulator. -/
theorem shareStack_realizes_FSC₁_of {τ : Type} (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F) {Inv : σ → St K → Prop} (hS : StaticFwd π F Inv)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKE (SPComp.sample K) true) (Simulator.ofMultiHybrid π hπ) ε)
    (realV : K → SPComp V) (idealV : SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV) :
    RealizesSim ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X)
      (F_SC₁ realV idealV) (chanSim π F)
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z) +
        Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
        memoBound realV idealV ((simSCOver π F).reduceEnv (.inr .idle) Z)) :=
  shareStack_realizes_of_memo (KeySplit.trivial K) _ (fun _ _ _ => rfl) avoids_sample X π hπ F hF
    hS hX realV hR (F_SC₁ realV idealV) (simSCOver_memo_realizes π F realV idealV hR hI)

omit [Fintype K] [Nonempty K] in
/-- **KE-then-channel composition with a public datum and one transcript per context** (genuine
UC). Let the key `k` split into a secret part and a public datum by `sp`, injectively in the
secret part. Let the key exchange `X` realize `F_AKEK sp.fresh` with unlinked delivery behind the
opaque forwarding simulator `π` with the bound `ε`, let `π` keep a static forwarding invariant
over `F_AKEK sp.fresh`, and let the views `realV k` and `idealD d` neither touch the heap nor
fail.

*Ideal functionality.* `F_SC₁K sp realV idealD`: one transcript per key index of a completed
session, the ideal view at the datum of its key, shared by its partners, and one per context and
adversary key of an exposed session.

*Real world.* `X` followed by the sharing layer `shareLayer realV`, which keys one transcript
`realV k` per context and session key.

*Simulator.* `chanSim π F`.

*Bound.* For every environment `Z`: `ε` at the environment reduced through the sharing layer,
`rounds / |Ks|` for the collisions of fresh keys, and `memoBoundK` at the environment reduced
through the simulator. -/
theorem shareStack_realizes_FSCK₁_of {τ Ks D : Type} [Fintype Ks] [Nonempty Ks] [Inhabited Ks]
    (sp : KeySplit K Ks D) (hinj : ∀ d, Function.Injective fun s => sp.key s d)
    (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F) {Inv : σ → St K → Prop}
    (hS : StaticFwdK (F_AKEK sp.fresh true) π F Inv)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKEK sp.fresh true) (Simulator.ofMultiHybrid π hπ) ε)
    (realV : K → SPComp V) (idealD : D → SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d)) :
    RealizesSim ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X)
      (F_SC₁K sp realV idealD) (chanSim π F)
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z) +
        Z.input.rounds * (Fintype.card Ks : ℝ≥0∞)⁻¹ +
        memoBoundK sp realV idealD ((simSCOver π F).reduceEnv (.inr .idle) Z)) :=
  shareStack_realizes_of_memo sp sp.fresh sp.ph_of_fresh (avoids_fresh sp hinj) X π hπ F hF hS hX
    realV hR (F_SC₁K sp realV idealD) (simSCOver_memo_realizesK π F sp realV idealD hR hI)

end Compose

/-! ## The X3DH simulator keeps a static forwarding invariant -/

section X3DH

open CatCrypt.Crypto.AKE.X3DHSquareHops (addSession_of_isSome)

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The peer and the role of a record. -/
def recPR (r : Rec K) : PartyId × Role := (r.peer, r.role)

/-- A change of the state of `F_AKE` that keeps the notices and the peers and the roles of the
records. -/
def CopyOK (a b : St K) : Prop :=
  b.notices = a.notices ∧ ∀ x, (b.recs x).map recPR = (a.recs x).map recPR

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- `CopyOK` is reflexive. -/
theorem CopyOK.refl (a : St K) : CopyOK a a := ⟨rfl, fun _ => rfl⟩

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- `CopyOK` is transitive. -/
theorem CopyOK.trans {a b c : St K} (h₁ : CopyOK a b) (h₂ : CopyOK b c) : CopyOK a c :=
  ⟨h₂.1.trans h₁.1, fun x => (h₂.2 x).trans (h₁.2 x)⟩

/-- **The static forwarding invariant of the X3DH simulator** at the state `c` of its copy and
the state `t` of `F_AKE`: the sessions of `F_AKE` are those of the copy, with their peers and
roles, and every session of the copy names its party and its peer. -/
def x3dhInvSt (c t : St K) : Prop :=
  (∀ x, (t.recs x).map recPR = (c.recs x).map recPR) ∧
    ∀ x r, c.recs x = some r → Named c x.2 = true ∧ Named c r.peer = true

/-- The static forwarding invariant at a state of the X3DH simulator. -/
def x3dhInv (p : SimSt S W K) (t : St K) : Prop := x3dhInvSt p.1.st t

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The invariant after steps that keep the notices and the peers and roles of the records. -/
theorem x3dhInvSt_of_copy {c c' t t' : St K} (h : x3dhInvSt c t) (hc : CopyOK c c')
    (ht : ∀ x, (t'.recs x).map recPR = (t.recs x).map recPR) : x3dhInvSt c' t' := by
  have hN : ∀ pid, Named c' pid = Named c pid := fun pid => by simp only [Named, hc.1]
  refine ⟨fun x => (ht x).trans ((h.1 x).trans (hc.2 x).symm), fun x r hx => ?_⟩
  have h2 := hc.2 x
  rw [hx] at h2
  obtain ⟨r0, hr0, he⟩ := Option.map_eq_some_iff.mp h2.symm
  have hp : r0.peer = r.peer := congrArg Prod.fst he
  rw [hN, hN, ← hp]
  exact h.2 x r0 hr0

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The invariant after a new session in the copy and in `F_AKE`. -/
theorem x3dhInvSt_addSession {c t : St K} (h : x3dhInvSt c t) (x : Inst) (peer : PartyId)
    (role : Role) : x3dhInvSt (addSession c x peer role) (addSession t x peer role) := by
  by_cases hc : (c.recs x).isSome = true
  · have ht : (t.recs x).isSome = true := by
      have := h.1 x
      rcases hcx : c.recs x with _ | r
      · simp [hcx] at hc
      · rw [hcx] at this
        rcases htx : t.recs x with _ | r'
        · rw [htx] at this; simp at this
        · rfl
    rw [addSession_of_isSome hc, addSession_of_isSome ht]
    exact h
  · have hc0 : c.recs x = none := by simpa using hc
    have ht0 : t.recs x = none := by
      have := h.1 x
      rw [hc0] at this
      simpa using this
    have hc' : (c.recs x).isSome = false := by simp [hc0]
    have ht' : (t.recs x).isSome = false := by simp [ht0]
    simp only [addSession, hc', ht', Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun y => ?_, fun y r hy => ?_⟩
    · by_cases hy : y = x
      · subst hy; simp
      · simp only [Function.update_of_ne hy]; exact h.1 y
    · simp only [Named, List.any_append, Bool.or_eq_true]
      by_cases hyx : y = x
      · subst hyx
        simp only [Function.update_self, Option.some.injEq] at hy
        subst hy
        simp
      · simp only [Function.update_of_ne hyx] at hy
        obtain ⟨h1, h2⟩ := h.2 y r hy
        exact ⟨Or.inl h1, Or.inl h2⟩

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The adversary steps of `F_AKE` keep the peers and the roles of the records. -/
theorem advSt_recPR (t : St K) (a : AEv K) (kf : K) (x : Inst) :
    ((advSt t a kf).recs x).map recPR = (t.recs x).map recPR := by
  have hset : ∀ (y : Inst) (r r' : Rec K), t.recs y = some r → r'.peer = r.peer →
      r'.role = r.role → ((setRec t y r').recs x).map recPR = (t.recs x).map recPR := by
    intro y r r' hy hp hr
    by_cases hxy : x = y
    · subst hxy; simp [setRec, hy, recPR, hp, hr]
    · simp [setRec, Function.update_of_ne hxy]
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | ⟨sid, pid, k⟩ | ⟨sid, pid, k⟩
  · rfl
  · simp only [advSt, pollStep]; split <;> rfl
  · rfl
  · rfl
  · simp only [advSt, newKeyStep]
    split
    next _ r hr =>
      split
      · exact hset _ r _ hr rfl rfl
      · rfl
    · rfl
  · simp only [advSt, newKeyFreshStep]
    split
    next _ r hr =>
      split
      · exact hset _ r _ hr rfl rfl
      · rfl
    · rfl

omit [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The outcomes of `ltStep` keep the state of `F_AKE` of the copy. -/
theorem ltStep_st (rs : RSt S W K) (pid : PartyId) {l : (S × S) × RSt S W K}
    (hl : IsOutcome (ltStep rs pid) l) : l.2.st = rs.st := by
  unfold ltStep at hl
  split at hl
  · obtain rfl := isOutcome_pure hl
    rfl
  · obtain ⟨v, -, rfl⟩ := isOutcome_map_iff.mp hl
    rfl

omit [Field S] [Fintype S] in
/-- A delivery of the simulator keeps the notices and the peers and roles of its copy, and its
decision is a key delivery of `F_AKE`. -/
theorem deliver_copy {rs : RSt S W K} {inp : Inst → Option (Inp W)} {x : Inst} {r : Rec K}
    {ip : Inp W} (hx : rs.st.recs x = some r) {q : SimSt S W K × Dec S W K}
    (hq : IsOutcome (deliver rs inp x r ip) q) :
    CopyOK rs.st q.1.1.st ∧ ∃ a, q.2 = .inl (.inr a) ∧ ∀ pid, a ≠ .corrupt pid := by
  have hk : ∀ (k : K) (ro : List (Inp W × K)), CopyOK rs.st (keyed rs x r k ro).st :=
    fun k ro => ⟨rfl, fun y => by
      by_cases hy : y = x
      · subst hy; simp [keyed, setRec, hx, recPR]
      · simp [keyed, setRec, Function.update_of_ne hy]⟩
  unfold deliver at hq
  split_ifs at hq
  · obtain ⟨p, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact ⟨hk _ _, _, rfl, fun _ h => by cases h⟩
  all_goals
    obtain rfl := isOutcome_pure hq
    exact ⟨hk _ _, _, rfl, fun _ h => by cases h⟩

/-- **The adversary events of the X3DH simulator**: they keep the notices and the peers and roles
of its copy, and their decision is an adversary output or an adversary event of `F_AKE` that
corrupts only a party that no session of the copy names. -/
theorem simStart_adv {p : SimSt S W K} {a : RAEv W} {q : SimSt S W K × Dec S W K}
    (hq : IsOutcome (simStart G p (.inr a)) q) :
    CopyOK p.1.st q.1.1.st ∧ ((∃ o, q.2 = .inr o) ∨
      ∃ a', q.2 = .inl (.inr a') ∧ ∀ pid, a' = .corrupt pid → Named p.1.st pid = false) := by
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e⟩ | x
  · obtain rfl := isOutcome_pure hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
  · obtain rfl := isOutcome_pure hq
    refine ⟨⟨?_, fun y => ?_⟩, .inl ⟨_, rfl⟩⟩ <;> simp only [pollStep] <;> split <;> rfl
  · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
    refine ⟨?_, .inl ⟨_, rfl⟩⟩
    change CopyOK p.1.st l.2.st
    rw [ltStep_st _ _ hl]
    exact CopyOK.refl _
  · obtain rfl := isOutcome_pure hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
  · simp only [simStart, simCorrupt] at hq
    split_ifs at hq with hn
    · obtain rfl := isOutcome_pure hq
      exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩
    · obtain ⟨l, hl, rfl⟩ := isOutcome_map_iff.mp hq
      refine ⟨?_, .inr ⟨_, rfl, fun pid' h => ?_⟩⟩
      · change CopyOK p.1.st (corruptStep l.2.st pid)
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
         have h1 := ltStep_st _ _ hla
         have h2 := ltStep_st _ _ hlb
         obtain ⟨hc, a', ha', hn⟩ := deliver_copy (by rwa [h2, h1]) hq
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
         obtain ⟨hc, a', ha', hn⟩ := deliver_copy (by rwa [h2, h1]) hq
         refine ⟨?_, .inr ⟨a', ha', fun pid' h => absurd h (hn pid')⟩⟩
         rw [← h1, ← h2]
         exact hc)
  · obtain ⟨l, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact ⟨CopyOK.refl _, .inl ⟨_, rfl⟩⟩

/-- The honest events of the X3DH simulator are forwarded in the phase `fwd`; a new session is
opened in its copy, and `getKey` keeps its copy. -/
theorem simStart_hon {p : SimSt S W K} {h : HEv} {q : SimSt S W K × Dec S W K}
    (hq : IsOutcome (simStart G p (.inl h)) q) :
    q.2 = .inl (.inl h) ∧ q.1.2.2 = .fwd ∧ (match h with
      | .newSession sid pid peer role => q.1.1.st = addSession p.1.st (sid, pid) peer role
      | .getKey _ _ => q.1.1.st = p.1.st) := by
  rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · simp only [simStart] at hq
    split_ifs at hq with hn
    · obtain ⟨y, -, rfl⟩ := isOutcome_map_iff.mp hq
      exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := isOutcome_pure hq
      exact ⟨rfl, rfl,
        (addSession_of_isSome (Option.isSome_iff_ne_none.mpr (by simpa using hn)) peer role).symm⟩
  · obtain rfl := isOutcome_pure hq
    exact ⟨rfl, rfl, rfl⟩

/-- **The X3DH simulator keeps a static forwarding invariant**: `x3dhInv`. -/
theorem simProt_staticFwd : StaticFwd (simProt (K := K) G) x3dhFwd x3dhInv where
  init := ⟨fun _ => rfl, fun _ _ h => by simp [simProt, rInit, initSt] at h⟩
  honest p h q hq := ⟨(simStart_hon G hq).1, by
    change phaseOut q.1.2.2 = none
    rw [(simStart_hon G hq).2.1]; rfl⟩
  advDec p a q h hq := by
    rcases (simStart_adv G hq).2 with ⟨o, ho⟩ | ⟨a', ha', -⟩
    · rw [ho]; simp
    · rw [ha']; simp
  admissible p t e q a hI hq hd := by
    rcases e with h | e
    · rw [(simStart_hon G hq).1] at hd; cases hd
    rcases (simStart_adv G hq).2 with ⟨o, ho⟩ | ⟨a', ha', hn⟩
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
    · rw [(simStart_hon G hq).1] at hd; cases hd
    exact x3dhInvSt_of_copy hI (simStart_adv G hq).1 fun _ => rfl
  presCall p t e q g t' o hI hq hd ho := by
    change x3dhInvSt q.1.1.st t'
    rcases e with h | e
    · obtain ⟨h1, -, h3⟩ := simStart_hon G hq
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
    · obtain ⟨hc, hd'⟩ := simStart_adv G hq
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

end X3DH

/-! ## Agreement of partners -/

section Agree

variable {K V AE R : Type} [Inhabited K]

omit [Inhabited K] in
/-- The stored transcript of a session with a key and a key index is that of the index. -/
theorem MemoSt.look_of_ix {m : MemoSt K V} {x : Inst} {r : Rec K} {k : K} {j : ℕ}
    (hx : m.sh.st.recs x = some r) (hk : r.key = some k) (hj : m.sh.ix x = some j) :
    m.look x = m.tl j := by
  simp only [MemoSt.look, hx, hk, hj]

/-- **A cached `getKey` of `F_SC₁K`** answers the stored transcript and changes nothing. -/
theorem F_SC₁K_getKey_hit {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (realV : K → SPComp V) (idealD : D → SPComp V)
    {m : MemoSt K V} {t : St K} {x : Inst} {v : V} (hv : m.look x = some v) :
    (F_SC₁K sp realV idealD).step (m, t) (.inl (.getKey x.1 x.2)) =
      SPComp.pure ((m, t), .inl (.key (some v))) := by
  simp only [F_SC₁K, Hybrid.withSub, linkMemoK, memoPreK, hv, SPComp.pure_bind,
    F_SCK_idleAt sp realV idealD t, memoPost]

/-- **A cached `getKey` of `F_SC₁`** answers the stored transcript and changes nothing. -/
theorem F_SC₁_getKey_hit (realV : K → SPComp V) (idealV : SPComp V)
    {m : MemoSt K V} {t : St K} {x : Inst} {v : V} (hv : m.look x = some v) :
    (F_SC₁ realV idealV).step (m, t) (.inl (.getKey x.1 x.2)) =
      SPComp.pure ((m, t), .inl (.key (some v))) :=
  F_SC₁K_getKey_hit (KeySplit.trivial K) realV (fun _ => idealV) hv

/-- **Agreement over `F_SC₁`**: two sessions with keys at one key index whose transcript is
stored read the same transcript `v`. -/
theorem F_SC₁_partners_agree (realV : K → SPComp V)
    (idealV : SPComp V) {m : MemoSt K V} {t : St K} {x y : Inst} {rx ry : Rec K} {kx ky : K}
    {j : ℕ} {v : V} (hx : m.sh.st.recs x = some rx) (hkx : rx.key = some kx)
    (hjx : m.sh.ix x = some j) (hy : m.sh.st.recs y = some ry) (hky : ry.key = some ky)
    (hjy : m.sh.ix y = some j) (hv : m.tl j = some v) :
    (F_SC₁ realV idealV).step (m, t) (.inl (.getKey x.1 x.2)) =
        SPComp.pure ((m, t), .inl (.key (some v))) ∧
      (F_SC₁ realV idealV).step (m, t) (.inl (.getKey y.1 y.2)) =
        SPComp.pure ((m, t), .inl (.key (some v))) :=
  ⟨F_SC₁_getKey_hit realV idealV ((MemoSt.look_of_ix hx hkx hjx).trans hv),
    F_SC₁_getKey_hit realV idealV ((MemoSt.look_of_ix hy hky hjy).trans hv)⟩

omit [Inhabited K] in
/-- **A cached key of the sharing layer**: at a `getKey` of the session `x` with the peer
`peer` and the role `role`, the key `k` with a stored transcript `v` for the context of `x`
is answered by `v`, and the transcripts are kept. -/
theorem shareLayer_getKey_hit (sm : K → SPComp V) (hsm : ∀ k, SPComp.NoFail (sm k))
    {s : ShareSt K V} {x : Inst} {peer : PartyId} {role : Role} {k : K} {v : V}
    (hw : s.who x = some (peer, role)) (hv : s.tr (ctxOf x peer role, k) = some v) :
    (shareLayer (AE := AE) (R := R) sm hsm).post (shareIn (AE := AE) s (.inl (.getKey x.1 x.2)))
        (.inl (.key (some k))) =
      SPComp.pure ({ s with cur := some x }, .inl (.key (some v))) := by
  simp only [shareLayer, sharePost, shareKey, shareIn, ShareSt.ctx, Option.bind_some, hw,
    Option.map_some, hv]

omit [Inhabited K] in
/-- **Agreement in the real stack**: two partners of one context that hold one key `k` with a
stored transcript `v` read `v`. -/
theorem shareLayer_partners_agree (sm : K → SPComp V) (hsm : ∀ k, SPComp.NoFail (sm k))
    {s : ShareSt K V} {x : Inst} {r p : Rec K} {k : K} {v : V} (hpart : Partner x r p)
    (hwx : s.who x = some (r.peer, r.role)) (hwy : s.who (x.1, r.peer) = some (p.peer, p.role))
    (hv : s.tr (rctx x r, k) = some v) :
    (shareLayer (AE := AE) (R := R) sm hsm).post (shareIn (AE := AE) s (.inl (.getKey x.1 x.2)))
        (.inl (.key (some k))) =
        SPComp.pure ({ s with cur := some x }, .inl (.key (some v))) ∧
      (shareLayer (AE := AE) (R := R) sm hsm).post
        (shareIn (AE := AE) s (.inl (.getKey x.1 r.peer)))
        (.inl (.key (some k))) =
        SPComp.pure ({ s with cur := some (x.1, r.peer) }, .inl (.key (some v))) := by
  have hc : ctxOf (x.1, r.peer) p.peer p.role = rctx x r := rctx_partner hpart
  exact ⟨shareLayer_getKey_hit sm hsm hwx hv,
    shareLayer_getKey_hit (x := (x.1, r.peer)) sm hsm hwy (by rw [hc]; exact hv)⟩

end Agree

/-! ## The Signal stack with one transcript per context -/

section Signal

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)
variable {Sc Msg Key Sa M Ct : Type} [SampleableType M] [SampleableType Ct]

/-- The bound of the Signal stack with one transcript per context at an environment `Z`: the
gap Diffie–Hellman bound of the X3DH square at the environment reduced through the sharing
layer, `rounds / |K|` for the collisions of fresh keys, and, at the environment `Z₁` reduced
through the simulator and the memo, over the keys `i` below the number of activations of `Z₁`,
the secure-messaging advantage of the reduction `hopRed i Z₁`. -/
noncomputable def signalBound₁ (P : Finset PartyId) (C : CKADef Sc Msg Key)
    (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa)) (D : AEADDef M Ct)
    (msgs : List (List (M × M))) (hC : CKAPureNF C) (ζ : Type)
    (Z : Env (Strat ζ (OEv W) (HOut (SMView Msg Ct) ⊕ ROut S W K)) ζ) : ℝ≥0∞ :=
  gdhBound G P ((OProt.oracle (Q := OEv W) (A := OOut S W K)).reduction
      ((shareLayer (AE := RAEv W) (R := ROut S W K) (smRealAt C R Gp D msgs)
        fun k => (smRealAt_pureNF hC R Gp D msgs k).2).reduceEnv Z)) +
    Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
    ∑ i ∈ Finset.range ((linkMemo (K := K) (V := SMView Msg Ct)).reduceEnv
        ((simSC (V := SMView Msg Ct) G).reduceEnv (.inr .idle) Z)).input.rounds,
      SM_Advantage C R Gp D msgs (hopRed (smRealAt C R Gp D msgs) (sm_ideal C msgs) i
        ((linkMemo (K := K) (V := SMView Msg Ct)).reduceEnv
          ((simSC (V := SMView Msg Ct) G).reduceEnv (.inr .idle) Z)))

/-- **The Signal stack with one transcript per context realizes `F_SC₁`** (genuine UC).

*Ideal functionality.* `F_SC₁ (smRealAt C R Gp D msgs) (sm_ideal C msgs)`: the transcript
functionality `F_SC` behind the memo `linkMemo`. The two partners of a completed session read
one ideal transcript `sm_ideal C msgs`; a session exposed by corruption reads the real
transcript `smRealAt C R Gp D msgs k` of its context and adversary key `k`, once per context
and key; a session without a key reads nothing. Its ports are those of `F_SC`.

*Real world.* The real X3DH protocol `x3dhReal G` behind the sharing layer
`shareLayer (smRealAt C R Gp D msgs)`, which runs the double ratchet once per context
`(sid, initiator, responder)` and session key and gives the stored transcript to every later
read.

*Simulator.* `scSim G`, the X3DH simulator over `F_SC`.

*Bound.* For a CKA that neither touches the heap nor fails, for every finite set of parties `P`
and every environment `Z`, the distance is at most `signalBound₁`: the gap Diffie–Hellman
bound of the X3DH square, `rounds / |K|`, and the secure-messaging advantages of the explicit
reductions `hopRed`. It has no term for a second read of a key. -/
theorem signal_stack_realizes_FSC₁ (P : Finset PartyId) {C : CKADef Sc Msg Key}
    (hC : CKAPureNF C) (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa))
    (D : AEADDef M Ct) (msgs : List (List (M × M))) :
    RealizesSim ((shareLayer (AE := RAEv W) (R := ROut S W K) (smRealAt C R Gp D msgs)
        fun k => (smRealAt_pureNF hC R Gp D msgs k).2).withSub (x3dhReal (K := K) G))
      (F_SC₁ (smRealAt C R Gp D msgs) (sm_ideal C msgs)) (scSim G)
      (signalBound₁ G P C R Gp D msgs hC) := by
  have h := shareStack_realizes_FSC₁_of (x3dhReal (K := K) G) (simProt G) (simProt_opaque G)
    x3dhFwd (simProt_isFwd G) (simProt_staticFwd G) (x3dh_realizesSim_gapDH G P)
    (smRealAt C R Gp D msgs) (sm_ideal C msgs) (fun k => smRealAt_pureNF hC R Gp D msgs k)
    (sm_ideal_pureNF hC msgs)
  intro ζ Z
  refine (h ζ Z).trans (le_of_eq ?_)
  simp only [signalBound₁, memoBound, SM_Advantage, sm_real_eq_bind_smRealAt]
  rfl

end Signal

end CatCrypt.Crypto.Messaging.SignalStackShared
