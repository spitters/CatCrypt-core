/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.FAKEReveal
public import CatCryptCore.Crypto.AKE.TLSSquareGDH

/-!
# The TLS 1.3 handshake with an early state reveal

`TLSSquare` states that the filtered TLS 1.3 handshake realizes `F_AKEImp … srvImp true` behind
the simulator `tlsSim`. This module adds to the adversary interface of the real protocol the
reveal of the session state of an instance before it completes, and states the square against the
functionality with the reveal port, `F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true`
of `FAKEReveal`, whose third event `revealNewKey` the simulator uses.

**The early-reveal rule E** (`revealOf`). Beside the state `TRStT` the real protocol keeps `XSt`:
the share `rcv z` that the server session `z` received at the `srvRecv` it answered, and the list
`taint` of tainted client shares. The *client share* of a session `z` with record `r`
(`cshare`) is the share of the client session `clientOf z r` of its protocol session. A reveal of
`w` answers `none` and changes nothing when
1. `w` has no record, or no secret (a client without an ephemeral secret, a server that did not
   answer), or its client share is not drawn;
2. `w` has a key;
3. `w` is a server and its received share is not its client share (the server was impersonated);
4. the client share `X` of `w` is not tainted and a session of the notices with a key has the
   client share `X` (`KeyedShare`).
Otherwise the answer is the ephemeral secret of a client, or the (EC)DHE value of a server, and
`X` joins `taint`.

**Simulator.** `tlsRevSimProt A` keeps the state of `tlsSimProt A` and an `XSt` of its own. It
answers a reveal by rule E on its copy and makes no call. A completion of a session that is not
exposed on the copy and whose client share is tainted receives the key derivation of the copy, as
an exposed completion does, passed by the composite call `revealNewKey`; every other event is the
event of `tlsSimProt A` (`simCore`). The simulator has fuel `0`, reads no key of the functionality
(`tlsRevSimProt_opaque`), and calls the reveal port only at the completion of a session whose
client share is tainted (`tlsRevSimProt_calls`).

**Results.** The square in oracle-game form, `tlsRev_filt_realizesSim_oracleGame`.

## Main definitions

* `TRv`, `TROEv`, `TROut`, `TROOut`, `tROuterView`: the interface with a reveal.
* `XSt`, `cshare`, `KeyedShare`, `revealOf`, `revealStep`, `rcvUpd`: rule E.
* `realRevK`, `gameRK`, `realGameRK`, `filtGameRK`, `tlsRevRealOfK`, `tlsRevRealOf`,
  `tlsRevFiltOfK`: the real and the filtered protocol with a reveal.
* `Tainted`, `deliverT`, `simCoreR`, `tlsRevSimProt`, `tlsRevSim`: the simulator.
* `simGameR`: the simulated world as an oracle game.

## Main results

* `tlsRevSimProt_opaque`, `tlsRevSimProt_calls`, `tlsRevSimProt_taint`.
* `F_AKERImp_pureNF`, `simWorldR_pureNF`, `simWorldR_realizes`.
* `tlsRev_filt_realizesSim_oracleGame`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSReveal

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut subView)
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map withSub_pureNF pureGame
  pureGame_realizes)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareGDH (clientOf)
open PubView (eqView)
open scoped ENNReal

/-! ## The interface with a reveal -/

/-- The reveal event of the adversary port of the real protocol. -/
inductive TRv where
  /-- Reveal the session state of the session of `pid` in `sid`. -/
  | reveal (sid : SessionId) (pid : PartyId)

/-- The adversary events of the real protocol with a reveal. -/
abbrev TREv (W Tr Sig Sec : Type) := TEv W Tr Sig Sec ⊕ TRv

/-- The events of the real protocol with a reveal. -/
abbrev TROEv (W Tr Sig Sec : Type) := HEv ⊕ TREv W Tr Sig Sec

/-- The adversary outputs of the real protocol with a reveal: the answer of a reveal is the
ephemeral secret of a client (`inl`) or the (EC)DHE value of a server (`inr`), or `none` when the
reveal is refused. -/
abbrev TROut (S W VK SK Sig Sec : Type) := TOut W VK SK Sig Sec ⊕ Option (S ⊕ W)

/-- The outputs of the real protocol with a reveal. -/
abbrev TROOut (S W VK SK Sig Sec : Type) := HOut (TKey Sec) ⊕ TROut S W VK SK Sig Sec

/-- The view of the real interface with a reveal. -/
abbrev tROuterView {S W Tr VK SK Sig Sec : Type} :
    PubView (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) := keHonView.sum eqView

/-- The events of the functionality with the reveal port. -/
abbrev RFEv (K : Type) := HEv ⊕ (AEv K ⊕ REv K)

/-- The outputs of the functionality with the reveal port. -/
abbrev RFOut (K : Type) := HOut K ⊕ (AOut ⊕ ROut K)

/-- The view of the interface of the functionality with the reveal port. -/
abbrev rSubView {K : Type} : PubView (RFEv K) (RFOut K) := keHonView.sum eqView

/-! ## Rule E -/

/-- The state of rule E: the share each server session received at the `srvRecv` it answered,
and the tainted client shares. -/
structure XSt (W : Type) where
  /-- The share received by a server session that answered. -/
  rcv : Inst → Option W
  /-- The tainted client shares. -/
  taint : List W

/-- The initial state of rule E. -/
def xInit {W : Type} : XSt W := ⟨fun _ => none, []⟩

/-- The share received by the event `e`: the server session and the share of `srvRecv`. -/
def recvdOf {W Tr Sig Sec : Type} : TEv W Tr Sig Sec → Option (Inst × W)
  | .idle => none
  | .poll => none
  | .pub _ => none
  | .corrupt _ => none
  | .hello _ _ => none
  | .srvRecv sid pid X => some ((sid, pid), X)
  | .cliRecv _ _ _ _ _ => none
  | .srvFin _ _ _ => none
  | .kdf _ => none

section Rule

variable {S W Tr VK SK Sig Sec T : Type} [DecidableEq W]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The record of the received share after the event `e` from the state `s` to the state `s'`:
the server session of a `srvRecv` that answered (it had no recorded flight in `s` and has one
in `s'`) records the share it received. -/
def rcvUpd (s s' : TRStT S W Tr VK SK Sec T) (xs : XSt W) (e : TEv W Tr Sig Sec) : XSt W :=
  match recvdOf e with
  | some (x, X) =>
    if (s.srv x).isNone ∧ (s'.srv x).isSome then
      { xs with rcv := Function.update xs.rcv x (some X) }
    else xs
  | none => xs

/-- The client share of the session `z` with the record `r`: the share of the client session of
its protocol session, if drawn. -/
def cshare {K : Type} (s : TRStT S W Tr VK SK Sec T) (z : Inst) (r : Rec K) : Option W :=
  shareOf A s (clientOf z r)

/-- Whether a session of the notices with a key has the client share `X`. -/
def KeyedShare (s : TRStT S W Tr VK SK Sec T) (X : W) : Bool :=
  s.st.notices.any fun n =>
    match s.st.recs (n.sid, n.pid) with
    | some r => r.key.isSome && decide (cshare A s (n.sid, n.pid) r = some X)
    | none => false

/-- **Rule E.** The answer to a reveal of `w` and the client share of `w`, or `none` when the
reveal is refused: `w` has no record, has a key, has no client share, its client share is
untainted while a session with a key has it, it is a client without an ephemeral secret, or it is
a server that did not answer or received a share other than its client share. -/
def revealOf (s : TRStT S W Tr VK SK Sec T) (xs : XSt W) (w : Inst) : Option ((S ⊕ W) × W) :=
  match s.st.recs w with
  | some r =>
    if r.key.isSome then none else
    match cshare A s w r with
    | some X =>
      if X ∉ xs.taint ∧ KeyedShare A s X = true then none else
      if r.role = .initiator then (s.eph w).map fun e => (.inl e, X)
      else
        match s.srv w with
        | some p => if xs.rcv w = some X then some (.inr p.2.1, X) else none
        | none => none
    | none => none
  | none => none

/-- A reveal of `w`: the answer of rule E, and the client share of `w` joins `taint` when the
reveal is answered. -/
def revealStep (s : TRStT S W Tr VK SK Sec T) (xs : XSt W) (w : Inst) :
    Option (S ⊕ W) × XSt W :=
  match revealOf A s xs w with
  | some (a, X) => (some a, { xs with taint := X :: xs.taint })
  | none => (none, xs)

end Rule

/-! ## The real protocol with a reveal -/

/-- The state of the real protocol with a reveal. -/
abbrev TRXStT (S W Tr VK SK Sec T : Type) := TRStT S W Tr VK SK Sec T × XSt W

section Real

variable {S W Tr VK SK Sig Sec T : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  (κ : KDFOp T (TInp Tr W) Sec) (A : TLSAlg S W Tr VK SK Sig Sec)

/-- A step of the adversary port of the real protocol with a reveal: an event of `TEv` is the
step of `realAdvK` on the state of `TLSSquare`, followed by the record of the received share; a
reveal is `revealStep`. -/
noncomputable def realRevK (filt : Bool) (s : TRXStT S W Tr VK SK Sec T) :
    TREv W Tr Sig Sec → PMF (TROut S W VK SK Sig Sec × TRXStT S W Tr VK SK Sec T)
  | .inl e => (realAdvK κ A filt s.1 e).map fun p => (.inl p.1, (p.2, rcvUpd s.1 p.2 s.2 e))
  | .inr (.reveal sid pid) =>
    PMF.pure (.inr (revealStep A s.1 s.2 (sid, pid)).1, (s.1, (revealStep A s.1 s.2 (sid, pid)).2))

/-- The protocol with a reveal as an oracle game, with the filter `filt`. -/
noncomputable def gameRK (filt : Bool) :
    KeyedGame (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) where
  Key := Unit
  State := TRXStT S W Tr VK SK Sec T
  keyDist := PMF.pure ()
  oracle _ s
    | .inl h => (realHonK κ s.1 h).map fun p => (.inl p.1, (p.2, s.2))
    | .inr a => (realRevK κ A filt s a).map fun p => (.inr p.1, p.2)
  init := (tInitK κ, xInit)

/-- **The real game with a reveal.** -/
noncomputable def realGameRK : KeyedGame (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) :=
  gameRK κ A false

/-- **The filtered game with a reveal.** -/
noncomputable def filtGameRK : KeyedGame (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) :=
  gameRK κ A true

/-- **The real protocol with a reveal** as a system. -/
noncomputable def tlsRevRealOfK :=
  (OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).sys (realGameRK κ A)

/-- **The filtered protocol with a reveal** as a system. -/
noncomputable def tlsRevFiltOfK :=
  (OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).sys (filtGameRK κ A)

/-- **The real protocol with a reveal**, with the lazily sampled key derivation. -/
noncomputable def tlsRevRealOf := tlsRevRealOfK (lazyKDF (D := TInp Tr W) (K := Sec)) A

end Real

/-! ## The simulator -/

/-- The state of the simulator with a reveal. -/
abbrev TRSimSt (S W Tr VK SK Sig Sec : Type) := TSimSt S W Tr VK SK Sig Sec × XSt W

/-- A decision of the simulator with a reveal. -/
abbrev TRDec (S W VK SK Sig Sec : Type) := RFEv (TKey Sec) ⊕ TROOut S W VK SK Sig Sec

/-- A decision of `simCore` as a decision of the simulator with a reveal. -/
def liftF {S W VK SK Sig Sec : Type} :
    FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec → RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec
  | .inl (.inl h) => .inl (.inl h)
  | .inl (.inr a) => .inl (.inr (.inl a))
  | .inr o => .inr (.inl o)

/-- A call of the functionality or an adversary output as a decision. -/
def liftDecR {S W VK SK Sig Sec : Type} :
    RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec → TRDec S W VK SK Sig Sec
  | .inl e => .inl e
  | .inr o => .inr (.inr o)

/-- The answer of the simulator to an answer of the functionality: the answer of `tlsSimProt`
to its reading as an answer of `F_AKE`. -/
def fwdOutR {S W VK SK Sig Sec : Type} (ph : Option (TOut W VK SK Sig Sec))
    (o : RFOut (TKey Sec)) : TROOut S W VK SK Sig Sec :=
  Sum.map id Sum.inl (fwdOut .ack ph (revProj o))

section Sim

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- Whether the client share of the session `z` with record `r` is tainted. -/
def Tainted {T : Type} {K : Type} (s : TRStT S W Tr VK SK Sec T) (xs : XSt W) (z : Inst)
    (r : Rec K) : Bool :=
  match cshare A s z r with
  | some X => decide (X ∈ xs.taint)
  | none => false

/-- The delivery of the key of the session `x` with a reveal. A session that is not exposed on
the copy and whose client share is tainted receives the key derivation of the copy, passed by
`revealNewKey`; every other session is delivered by `deliver`. -/
noncomputable def deliverT (rs : TRSt S W Tr VK SK Sec) (inp : Inst → Option (TInp Tr W))
    (xs : XSt W) (x : Inst) (tSF : Tr) (Z : W) (cf : Sec) (o : TOut W VK SK Sig Sec) :
    PMF (TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec)) :=
  match rs.st.recs x with
  | some r =>
    if ¬ Exposed rs.st x r ∧ Tainted A rs xs x r = true then
      (keysK lazyKDF A rs.ro x tSF Z cf).map fun k =>
        (((setKey rs x k.1 k.2, Function.update inp x (some ⟨.cap, tSF, Z⟩), some o), xs),
          .inl (.inr (.inr (.revealNewKey x.1 x.2 k.1))))
    else (deliver A rs inp x tSF Z cf o).map fun q => ((q.1, xs), liftF q.2)
  | none => PMF.pure (((rs, inp, none), xs), .inr (.inl o))

/-- An event of `TEv` other than a completion: the step of `simCore` and the record of the
received share. -/
noncomputable def simCoreE (s : TRSimSt S W Tr VK SK Sig Sec) (e : TEv W Tr Sig Sec) :
    PMF (TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec)) :=
  (simCore A s.1 (.inr e)).map fun q => ((q.1, rcvUpd s.1.1 q.1.1 s.2 e), liftF q.2)

/-- **The start of an activation of the simulator with a reveal.** Honest events and the events
of `TEv` other than completions are those of `simCore`; a completion is `deliverT`; a reveal is
answered by rule E on the copy, without a call. -/
noncomputable def simCoreR (s : TRSimSt S W Tr VK SK Sig Sec) :
    TROEv W Tr Sig Sec →
      PMF (TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec))
  | .inl h => (simCore A s.1 (.inl h)).map fun q => ((q.1, s.2), liftF q.2)
  | .inr (.inl .idle) => simCoreE A s .idle
  | .inr (.inl .poll) => simCoreE A s .poll
  | .inr (.inl (.pub pid)) => simCoreE A s (.pub pid)
  | .inr (.inl (.corrupt pid)) => simCoreE A s (.corrupt pid)
  | .inr (.inl (.hello sid pid)) => simCoreE A s (.hello sid pid)
  | .inr (.inl (.srvRecv sid pid X)) => simCoreE A s (.srvRecv sid pid X)
  | .inr (.inl (.cliRecv sid pid Y σ sf)) =>
      (cliCheckK lazyKDF A true s.1.1 (sid, pid) Y σ sf).bind fun c =>
        match c.1 with
        | some p => deliverT A c.2 s.1.2.1 s.2 (sid, pid) p.1 p.2.1 p.2.2 (.cliFin (some p.2.2))
        | none => PMF.pure (((c.2, s.1.2.1, none), s.2), .inr (.inl (.cliFin none)))
  | .inr (.inl (.srvFin sid pid cfin)) =>
      match srvFinCheck s.1.1 (sid, pid) cfin with
      | some p => deliverT A s.1.1 s.1.2.1 s.2 (sid, pid) p.1 p.2.1 p.2.2 .ack
      | none => PMF.pure (((s.1.1, s.1.2.1, none), s.2), .inr (.inl .ack))
  | .inr (.inl (.kdf i)) => simCoreE A s (.kdf i)
  | .inr (.inr (.reveal sid pid)) =>
      PMF.pure (((s.1.1, s.1.2.1, none), (revealStep A s.1.1 s.2 (sid, pid)).2),
        .inr (.inr (revealStep A s.1.1 s.2 (sid, pid)).1))

/-- The start of an activation of the simulator with a reveal, as a computation. -/
noncomputable def simStartR (s : TRSimSt S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec) :
    SPComp (TRSimSt S W Tr VK SK Sig Sec × TRDec S W VK SK Sig Sec) :=
  SPComp.map (fun q => (q.1, liftDecR q.2)) (liftPMF (simCoreR A s e))

/-- The start of the simulator neither touches the heap nor fails. -/
theorem simStartR_pureNF (s : TRSimSt S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec) :
    PureNF (simStartR A s e) :=
  PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- The state of the simulator after an answer of the functionality. -/
def simResetR (s : TRSimSt S W Tr VK SK Sig Sec) : TRSimSt S W Tr VK SK Sig Sec :=
  (simReset s.1, s.2)

/-- **The TLS simulator with a reveal**, over the functionality with the reveal port, one call
per activation. -/
noncomputable def tlsRevSimProt :
    MultiHybrid (TRSimSt S W Tr VK SK Sig Sec) (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec)
      (RFEv (TKey Sec)) (RFOut (TKey Sec)) where
  init := ((tInitK lazyKDF, fun _ => none, none), xInit)
  fuel := 0
  start := simStartR A
  resume s o := SPComp.pure (simResetR s, .inr (fwdOutR s.1.2.2 o))
  finish s o := SPComp.pure (simResetR s, fwdOutR s.1.2.2 o)
  start_noFail s e := (simStartR_pureNF A s e).2
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

end Sim

/-! ## The call discipline -/

section Calls

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- `liftF` makes no call of the reveal port. -/
theorem liftF_ne_rev (d : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) (ρ : REv (TKey Sec)) :
    liftF (S := S) d ≠ .inl (.inr (.inr ρ)) := by
  rcases d with (h | a) | o <;> simp [liftF]

omit [Fintype S] [Nonempty S] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [Inhabited Sec] in
/-- The check of `cliRecv` keeps the session records and the ephemeral secrets. -/
theorem cliCheckK_frame {T : Type} (κ : KDFOp T (TInp Tr W) Sec) (filt : Bool)
    (s : TRStT S W Tr VK SK Sec T) (x : Inst) (Y : W) (σ : Sig) (sf : Sec)
    (p : Option (Tr × W × Sec) × TRStT S W Tr VK SK Sec T)
    (hp : p ∈ (cliCheckK κ A filt s x Y σ sf).support) :
    p.2.st = s.st ∧ p.2.eph = s.eph := by
  unfold cliCheckK at hp
  split at hp
  · split at hp
    · simp only [PMF.support_bind, Set.mem_iUnion] at hp
      obtain ⟨l, hl, sv, -, hp⟩ := hp
      obtain ⟨hl2, -⟩ := CatCrypt.Crypto.AKE.TLSSquareSigned.ltAt_support A _ _ l hl
      split_ifs at hp
      · simp only [PMF.support_map, Set.mem_image] at hp
        obtain ⟨cf, -, rfl⟩ := hp
        simp [hl2]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        simp [hl2]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨rfl, rfl⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, rfl⟩

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- A call of the reveal port by `deliverT` is `revealNewKey` at the delivered session, which is
not exposed on the copy and has a tainted client share. -/
theorem deliverT_calls (rs : TRSt S W Tr VK SK Sec) (inp : Inst → Option (TInp Tr W))
    (xs : XSt W) (x : Inst) (tSF : Tr) (Z : W) (cf : Sec) (o : TOut W VK SK Sig Sec)
    (q : TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec))
    (hq : q ∈ (deliverT A rs inp xs x tSF Z cf o).support) (ρ : REv (TKey Sec))
    (h : q.2 = .inl (.inr (.inr ρ))) :
    ∃ k r, ρ = .revealNewKey x.1 x.2 k ∧ rs.st.recs x = some r ∧ ¬ Exposed rs.st x r ∧
      Tainted A rs xs x r = true := by
  unfold deliverT at hq
  split at hq
  · next r hr =>
    split_ifs at hq with hc
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨k, -, rfl⟩ := hq
      simp only [Sum.inl.injEq, Sum.inr.injEq] at h
      exact ⟨k.1, r, h.symm, hr, hc.1, hc.2⟩
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨d, -, rfl⟩ := hq
      exact absurd h (liftF_ne_rev _ _)
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    simp at h

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- `deliverT` keeps the state of rule E. -/
theorem deliverT_xst (rs : TRSt S W Tr VK SK Sec) (inp : Inst → Option (TInp Tr W))
    (xs : XSt W) (x : Inst) (tSF : Tr) (Z : W) (cf : Sec) (o : TOut W VK SK Sig Sec)
    (q : TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec))
    (hq : q ∈ (deliverT A rs inp xs x tSF Z cf o).support) : q.1.2 = xs := by
  unfold deliverT at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨k, -, rfl⟩ := hq
      rfl
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨d, -, rfl⟩ := hq
      rfl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The record of a received share keeps the tainted shares. -/
theorem rcvUpd_taint {T : Type} (s s' : TRStT S W Tr VK SK Sec T) (xs : XSt W)
    (e : TEv W Tr Sig Sec) : (rcvUpd s s' xs e).taint = xs.taint := by
  unfold rcvUpd
  split
  · split_ifs <;> rfl
  · rfl

/-- **The call discipline of the simulator, reveal port.** The only call of the reveal port is
`revealNewKey` at the session of a completion (`cliRecv` or `srvFin`), and the session is not
exposed on the copy and its client share is tainted. -/
theorem tlsRevSimProt_calls (s : TRSimSt S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec)
    (q : TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec))
    (hq : q ∈ (simCoreR A s e).support) (ρ : REv (TKey Sec))
    (h : q.2 = .inl (.inr (.inr ρ))) :
    ∃ sid pid k r, ρ = .revealNewKey sid pid k ∧
      ((∃ Y σ sf, e = .inr (.inl (.cliRecv sid pid Y σ sf))) ∨
        ∃ cfin, e = .inr (.inl (.srvFin sid pid cfin))) ∧
      s.1.1.st.recs (sid, pid) = some r ∧ ¬ Exposed s.1.1.st (sid, pid) r ∧
      Tainted A s.1.1 s.2 (sid, pid) r = true := by
  have hE : ∀ e' (q : TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec)),
      q ∈ (simCoreE A s e').support → q.2 ≠ .inl (.inr (.inr ρ)) := by
    intro e' q hq
    simp only [simCoreE, PMF.support_map, Set.mem_image] at hq
    obtain ⟨d, -, rfl⟩ := hq
    exact liftF_ne_rev _ _
  rcases e with hh | (e | ⟨sid, pid⟩)
  · simp only [simCoreR, PMF.support_map, Set.mem_image] at hq
    obtain ⟨d, -, rfl⟩ := hq
    exact absurd h (liftF_ne_rev _ _)
  · cases e with
    | idle => exact absurd h (hE _ q hq)
    | poll => exact absurd h (hE _ q hq)
    | pub pid => exact absurd h (hE _ q hq)
    | corrupt pid => exact absurd h (hE _ q hq)
    | hello sid pid => exact absurd h (hE _ q hq)
    | srvRecv sid pid X => exact absurd h (hE _ q hq)
    | kdf i => exact absurd h (hE _ q hq)
    | cliRecv sid pid Y σ sf =>
      simp only [simCoreR, PMF.support_bind, Set.mem_iUnion] at hq
      obtain ⟨c, hc, hq⟩ := hq
      obtain ⟨hst, heph⟩ := cliCheckK_frame A lazyKDF true s.1.1 (sid, pid) Y σ sf c hc
      split at hq
      · obtain ⟨k, r, hρ, hr, hx, ht⟩ := deliverT_calls A _ _ _ _ _ _ _ _ q hq ρ h
        refine ⟨sid, pid, k, r, hρ, Or.inl ⟨Y, σ, sf, rfl⟩, hst ▸ hr, hst ▸ hx, ?_⟩
        simpa [Tainted, cshare, shareOf, heph] using ht
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        simp at h
    | srvFin sid pid cfin =>
      simp only [simCoreR] at hq
      split at hq
      · obtain ⟨k, r, hρ, hr, hx, ht⟩ := deliverT_calls A _ _ _ _ _ _ _ _ q hq ρ h
        exact ⟨sid, pid, k, r, hρ, Or.inr ⟨cfin, rfl⟩, hr, hx, ht⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        simp at h
  · simp only [simCoreR, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    simp at h

/-- **The call discipline of the simulator, taint.** The tainted shares change only at a reveal
that rule E answers, by the client share of the revealed session. -/
theorem tlsRevSimProt_taint (s : TRSimSt S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec)
    (q : TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec))
    (hq : q ∈ (simCoreR A s e).support) :
    q.1.2.taint = s.2.taint ∨ ∃ sid pid a X, e = .inr (.inr (.reveal sid pid)) ∧
      revealOf A s.1.1 s.2 (sid, pid) = some (a, X) ∧ q.1.2.taint = X :: s.2.taint := by
  have hE : ∀ e' (q : TRSimSt S W Tr VK SK Sig Sec × (RFEv (TKey Sec) ⊕ TROut S W VK SK Sig Sec)),
      q ∈ (simCoreE A s e').support → q.1.2.taint = s.2.taint := by
    intro e' q hq
    simp only [simCoreE, PMF.support_map, Set.mem_image] at hq
    obtain ⟨d, -, rfl⟩ := hq
    exact rcvUpd_taint _ _ _ _
  rcases e with hh | (e | ⟨sid, pid⟩)
  · simp only [simCoreR, PMF.support_map, Set.mem_image] at hq
    obtain ⟨d, -, rfl⟩ := hq
    exact Or.inl rfl
  · cases e with
    | idle => exact Or.inl (hE _ q hq)
    | poll => exact Or.inl (hE _ q hq)
    | pub pid => exact Or.inl (hE _ q hq)
    | corrupt pid => exact Or.inl (hE _ q hq)
    | hello sid pid => exact Or.inl (hE _ q hq)
    | srvRecv sid pid X => exact Or.inl (hE _ q hq)
    | kdf i => exact Or.inl (hE _ q hq)
    | cliRecv sid pid Y σ sf =>
      simp only [simCoreR, PMF.support_bind, Set.mem_iUnion] at hq
      obtain ⟨c, -, hq⟩ := hq
      split at hq
      · exact Or.inl (congrArg XSt.taint (deliverT_xst A _ _ _ _ _ _ _ _ q hq))
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact Or.inl rfl
    | srvFin sid pid cfin =>
      simp only [simCoreR] at hq
      split at hq
      · exact Or.inl (congrArg XSt.taint (deliverT_xst A _ _ _ _ _ _ _ _ q hq))
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact Or.inl rfl
  · simp only [simCoreR, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    unfold revealStep
    split
    · next a X hr => exact Or.inr ⟨sid, pid, a, X, rfl, hr, rfl⟩
    · exact Or.inl rfl

end Calls

/-! ## Opacity of the simulator -/

/-- Every decision of the simulator with a reveal is related to itself. -/
theorem tRStepRel_refl {S W Tr VK SK Sig Sec : Type} (d : TRDec S W VK SK Sig Sec) :
    PubView.StepRel (tROuterView (Tr := Tr)) rSubView d d := by
  rcases d with (h | a | r) | (o | o)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

/-- The answers of the simulator to related answers of the functionality are related. -/
theorem fwdOutR_rel {S W Tr VK SK Sig Sec : Type} (ph : Option (TOut W VK SK Sig Sec))
    {o o' : RFOut (TKey Sec)} (h : (rSubView (K := TKey Sec)).out o o') :
    (tROuterView (S := S) (Tr := Tr)).out (fwdOutR ph o) (fwdOutR ph o') := by
  cases ph with
  | none =>
    cases h with
    | inl _ => exact Sum.LiftRel.inl trivial
    | inr h => subst h; exact Sum.LiftRel.inr rfl
  | some r => exact Sum.LiftRel.inr rfl

section SimOpaque

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- **The unwinding condition of the simulator with a reveal** for the equality of states. -/
theorem tlsRevSimProt_unwinding :
    (tlsRevSimProt A).Unwinding tROuterView rSubView Eq := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro s _ e e' rfl he
    have he' : e = e' := by
      cases he with
      | inl h => exact congrArg Sum.inl h
      | inr h => exact congrArg Sum.inr h
    subst he'
    exact rHoare_conseq (fun _ _ h => h)
      (fun _ _ _ _ hp => by obtain ⟨rfl, rfl⟩ := hp; exact ⟨rfl, rfl, tRStepRel_refl _⟩)
      (rHoare_refl _)
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, fwdOutR_rel _ ho⟩
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, fwdOutR_rel _ ho⟩

/-- **Opacity of the simulator with a reveal**: it reads no key of the functionality. -/
theorem tlsRevSimProt_opaque : (tlsRevSimProt A).Opaque tROuterView rSubView :=
  ⟨Eq, tlsRevSimProt_unwinding A⟩

/-- **The TLS simulator with a reveal** as a bundled opaque simulator. -/
noncomputable def tlsRevSim :
    Simulator (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) (RFEv (TKey Sec))
      (RFOut (TKey Sec)) tROuterView rSubView :=
  Simulator.ofMultiHybrid (tlsRevSimProt A) (tlsRevSimProt_opaque A)

end SimOpaque

/-! ## The square in oracle-game form -/

/-- The steps of the functionality with the reveal port, an impersonation predicate and uniform
keys neither touch the heap nor fail. -/
theorem F_AKERImp_pureNF {K : Type} [Fintype K] [Nonempty K] (imp : Rec K → Bool)
    {unlinked : Bool} (t : St K) (e : RFEv K) :
    PureNF ((F_AKERImpK (fun _ => SPComp.sample K) imp unlinked).step t e) := by
  rcases e with h | e
  · simp only [F_AKERImpK, Sys.ofPorts_step_inl, honSys]
    exact (pureNF_pure _).map _
  · simp only [F_AKERImpK, Sys.ofPorts_step_inr]
    exact (advRevSys_pureNF imp unlinked t e).map _

section SimWorld

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The steps of the simulated world with a reveal do not touch the heap. -/
theorem simWorldR_pureNF :
    ∀ t e, PureNF (((tlsRevSimProt A).withSub
      (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)).step t e) :=
  withSub_pureNF _ _ (F_AKERImp_pureNF srvImp) (simStartR_pureNF A)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)

/-- **The simulated TLS game with a reveal.** -/
noncomputable def simGameR : KeyedGame (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) :=
  pureGame ((tlsRevSimProt A).withSub
    (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)) (simWorldR_pureNF A)

/-- The oracle system of `simGameR A` realizes the simulated world at distance `0`. -/
theorem simWorldR_realizes :
    Realizes ((OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).sys
        (simGameR A))
      ((tlsRevSimProt A).withSub (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true))
      (fun _ _ => 0) :=
  pureGame_realizes _ _

/-- **The filtered TLS protocol with a reveal realizes `F_AKERImpK … srvImp true` behind
`tlsRevSim`, in oracle-game form.** For every environment `Z`, the distance is at most the
advantage of `OProt.oracle.reduction Z` between `filtGameRK lazyKDF A` and `simGameR A`. -/
theorem tlsRev_filt_realizesSim_oracleGame :
    RealizesSim (tlsRevFiltOfK (lazyKDF (D := TInp Tr W) (K := Sec)) A)
      (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true) (tlsRevSim A)
      (fun _ Z => KeyedGame.advantage (filtGameRK lazyKDF A) (simGameR A)
        (OProt.oracle.reduction Z)) :=
  fun ζ Z => le_of_le_of_eq
    ((Realizes.trans
      (Realizes.ofOracleGame OProt.oracle (filtGameRK (lazyKDF (D := TInp Tr W) (K := Sec)) A)
        (simGameR A))
      (simWorldR_realizes A)) ζ Z) (add_zero _)

end SimWorld

end CatCrypt.Crypto.AKE.TLSReveal
