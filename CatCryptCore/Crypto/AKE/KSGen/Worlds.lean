/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Interface

/-!
# Generic key-schedule square: the worlds

A protocol over a key-schedule instance `I` is a state, an initial state and an activation
program per event, with a filter flag (the flag of the filtered corner: a session accepts only
when the instance's authentication condition holds). The four corners of the square and the
remainder of its vertical edge are stated here for every such protocol, in the form of
`TLSSquareKS` and `TLSSquareKSVert`, with the protocol-specific parts as data.

* `GProt`, `GProt.oprot`: a protocol of activation programs as a protocol over the oracle of the
  key schedule.
* `realW`, `idealW`, `filtW`: the protocol over the real key-schedule game, over the ideal game
  `gksIdeal I`, and filtered over the ideal game.
* `CopySt`, `runCopy`: the private copy `gksSplit I ns` of the simulator, with the session-key
  names `ns` split, and a run against it.
* `advStepF`, `fStepF`: a step of `F_AKEImp` with unlinked deliveries at a fresh key (`advDI`,
  `fStepDI` of `TLSSquareKSVert`).
* `deliverG`: **the delivery decision of the simulator** after a step of the session `x` on its
  copy (`simDeliver` of TLS with the completion data `D` of the instance in place of
  `KHd × Tr`): an exposed session gets the copy's key by `newKey`; a session whose partner has not
  completed or completed with the same data gets `newKey`; any other session gets
  `newKeyUnlinked`.
* `SimHooks`, `simCoreG`, `fwdOutG`, `simWorldG`, `simOrcG`: the start of the simulator (honest
  events forwarded; at an adversary event the filtered program on the copy, followed by the
  delivery decision at an event that may complete a session, or by the call the instance asks for,
  `corrupt` or `impersonate`), and the simulated world with the functionality at a uniform fresh key.
* `ostOverG`: a step of the filtered protocol over an arbitrary key-schedule game (`OstOver`).
* `CoupleStepG`, `gap_le_of_coupleStep`: **the assembly of the vertical remainder.** For every
  relation of the joint states that holds initially and a per-step coupling of the protocol over
  the split copy and of the simulated world flagged by a bad event, the distance of the output
  probabilities of every adversary is at most the probability of the flag. The TLS proof reaches
  `splitGapKS ≤ tlsCollBound` this way; the coupling is the open obligation of the generic square
  as of the TLS proof (`CoupleStep` of `TLSSquareKSCouple`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.XDijkstra (Couples)
open scoped ENNReal

/-! ## Protocols and corners -/

section Corners

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ E O : Type}

/-- **A protocol over a key schedule**: the initial state and the activation program of an event,
with the filter flag of the filtered corner. -/
structure GProt (N L SH SQ SA W A Hs Sec T VK SK Sig σ E O : Type) where
  /-- The initial state. -/
  init : σ
  /-- The activation program of an event; the flag is the filter. -/
  step : Bool → σ → E → KProg N L SH SQ SA W A Hs Sec T VK SK Sig (σ × O)

/-- **A protocol of activation programs as a protocol over the oracle of the key schedule.** -/
noncomputable def GProt.oprot (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ E O)
    (Al : GAlg T VK SK Sig Sec) (filt : Bool) :
    OProt σ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) where
  init := P.init
  step s e := (P.step filt s e).toAdv Al

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ E O)
  (Al : GAlg T VK SK Sig Sec)

/-- **The real protocol over the real key schedule.** -/
noncomputable def realW := (P.oprot Al false).sys (gks I (cfgReal I))

/-- **The real protocol over the key-schedule functionality** (the ideal key-schedule game). -/
noncomputable def idealW := (P.oprot Al false).sys (gksIdeal I)

/-- **The filtered protocol over the key-schedule functionality.** -/
noncomputable def filtW := (P.oprot Al true).sys (gksIdeal I)

/-- **A step of the protocol over an arbitrary key-schedule game** at its key, on the joint state
of the protocol and the game, answer first. -/
noncomputable def ostOverG (G : KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec))
    (filt : Bool) (key : G.Key) (st : σ × G.State) (e : E) : PMF (O × (σ × G.State)) :=
  (OracleAdv.run (G.oracle key) ((P.step filt st.1 e).toAdv Al) st.2).map
    fun x => (x.1.2, (x.1.1, x.2))

end Corners

/-! ## The copy of the simulator and the functionality -/

section Copy

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- The state of the private copy `gksSplit I ns`: its key, once drawn, and its state. -/
abbrev CopySt : Type := Option (gksSplit I ns).Key × (gksSplit I ns).State

/-- The run of an oracle program against the copy; the key is drawn at the first run. -/
noncomputable def runCopy {α : Type} (g : CopySt I ns)
    (Pr : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) :
    PMF (α × CopySt I ns) :=
  match g.1 with
  | some k => (OracleAdv.run ((gksSplit I ns).oracle k) Pr g.2).map fun x => (x.1, (some k, x.2))
  | none => (gksSplit I ns).keyDist.bind fun k =>
      (OracleAdv.run ((gksSplit I ns).oracle k) Pr g.2).map fun x => (x.1, (some k, x.2))

end Copy

section Func

variable {K : Type}

/-- A step of the adversary port of `F_AKEImp` with the impersonation predicate `imp` and
unlinked deliveries, at the fresh key `kf`. -/
def advStepF (imp : Rec K → Bool) (t : St K) (a : AEv K) (kf : K) : St K × AOut :=
  match a with
  | .idle => (t, .ack)
  | .poll => ((pollStep t).1, .notice (pollStep t).2)
  | .corrupt pid => (corruptStep t pid, .ack)
  | .impersonate sid pid => (impStepOf imp t (sid, pid), .ack)
  | .newKey sid pid k => (newKeyStep t (sid, pid) k kf, .ack)
  | .newKeyUnlinked sid pid k => (newKeyFreshStep t (sid, pid) k kf, .ack)

/-- A step of `F_AKEImp` with the impersonation predicate `imp` and unlinked deliveries, at the
fresh key `kf`. -/
def fStepF (imp : Rec K → Bool) (t : St K) (g : HEv ⊕ AEv K) (kf : K) : St K × (HOut K ⊕ AOut) :=
  match g with
  | .inl h => ((honStep t h).1, .inl (honStep t h).2)
  | .inr a => ((advStepF imp t a kf).1, .inr (advStepF imp t a kf).2)

end Func

/-! ## The delivery decision and the simulator -/

section Deliver

variable {σ D Oa K : Type} [DecidableEq D]

/-- **The delivery decision of the simulator** after a step of the session `x` from the copy
`s₀` to `s₁` with the adversary output `o`, for the record state `st`, the stored keys `key` and
the completion data `done` of the protocol state. When the step completed the session, the key
is delivered: to an exposed session the key of the copy by `newKey`; to any other session the
key of the functionality, by `newKey` when its partner has not completed or completed with the
same data, and by `newKeyUnlinked` otherwise. A step that completed nothing is answered by `o`. -/
def deliverG (st : σ → St K) (done : σ → Inst → Option D) (s₀ s₁ : σ) (x : Inst) (o : Oa) :
    (σ × Option Oa) × ((HEv ⊕ AEv K) ⊕ Oa) :=
  match (st s₀).recs x, keyOf (st s₁) x, done s₁ x with
  | some r, some k, some d =>
    if r.key.isNone then
      ((s₁, some o), .inl (.inr (
        if Exposed (st s₀) x r then .newKey x.1 x.2 k
        else if (done s₁ (x.1, r.peer)).all (· = d) then .newKey x.1 x.2 k
        else .newKeyUnlinked x.1 x.2 k)))
    else ((s₁, none), .inr o)
  | _, _, _ => ((s₁, none), .inr o)

/-- A step that completes no new key is answered by the adversary output. -/
theorem deliverG_of_key_none (st : σ → St K) (done : σ → Inst → Option D) (s₀ s₁ : σ) (x : Inst)
    (o : Oa) (h : keyOf (st s₁) x = none) :
    deliverG st done s₀ s₁ x o = ((s₁, none), .inr o) := by
  unfold deliverG
  rw [h]
  split <;> simp_all

/-- A step at a session that had a key already is answered by the adversary output. -/
theorem deliverG_of_keyed (st : σ → St K) (done : σ → Inst → Option D) (s₀ s₁ : σ) (x : Inst)
    (o : Oa) (r : Rec K) (hr : (st s₀).recs x = some r) (hk : r.key.isSome) :
    deliverG st done s₀ s₁ x o = ((s₁, none), .inr o) := by
  unfold deliverG
  rw [hr]
  split
  · rename_i r' k d h1 h2 h3
    obtain rfl : r = r' := Option.some.inj h1
    have : r.key.isNone = false := by simpa using hk
    simp [this]
  · rfl

end Deliver

/-- **The protocol-specific data of the simulator**: the record state, the stored keys and the
completion data of a protocol state; the session that an adversary event may complete; the
functionality call that an adversary event causes otherwise (with the copy state adjusted, as
`impersonate` marks the record); and the acknowledgement. -/
structure SimHooks (σ Ea Oa K D : Type) where
  /-- The record state of a protocol state. -/
  st : σ → St K
  /-- The completion data of a session. -/
  done : σ → Inst → Option D
  /-- The session an event may complete. -/
  deliverAt : Ea → Option Inst
  /-- The call of the functionality an event causes, from the copy before and after the step,
  with the adjusted copy. -/
  react : σ → σ → Ea → Option (AEv K × σ)
  /-- The acknowledgement. -/
  ack : Oa

section Sim

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ Ea Oa K D : Type} [DecidableEq N] [DecidableEq L]
  [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [DecidableEq D]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ (HEv ⊕ Ea) (HOut K ⊕ Oa))
  (Al : GAlg T VK SK Sig Sec) (Hk : SimHooks σ Ea Oa K D)

/-- The state of the simulator: its copy of the protocol state, its copy of the split
key-schedule game, and the adversary output stored for the answer of the functionality. -/
abbrev SimSt : Type := σ × CopySt I ns × Option Oa

/-- The adversary output of a protocol output (an honest output is never produced on the
adversary port; it is read as the acknowledgement). -/
def advOut (ack : Oa) : HOut K ⊕ Oa → Oa
  | .inl _ => ack
  | .inr o => o

/-- **The start of an activation of the simulator.** An honest event runs the protocol on the
copies and goes to the functionality. An adversary event runs the filtered protocol on the
copies; at an event that may complete a session the delivery decision follows; otherwise the
call that the instance asks for, if any, goes to the functionality with the output stored, and
the output is forwarded when there is no call. -/
noncomputable def simCoreG (s : SimSt I ns (σ := σ) (Oa := Oa)) :
    HEv ⊕ Ea → PMF (SimSt I ns (σ := σ) (Oa := Oa) × ((HEv ⊕ AEv K) ⊕ Oa))
  | .inl h =>
      (runCopy I ns s.2.1 ((P.step true s.1 (.inl h)).toAdv Al)).map fun p =>
        ((p.1.1, p.2, none), .inl (.inl h))
  | .inr e =>
      (runCopy I ns s.2.1 ((P.step true s.1 (.inr e)).toAdv Al)).map fun p =>
        match Hk.deliverAt e with
        | some x =>
          (((deliverG Hk.st Hk.done s.1 p.1.1 x (advOut Hk.ack p.1.2)).1.1, p.2,
            (deliverG Hk.st Hk.done s.1 p.1.1 x (advOut Hk.ack p.1.2)).1.2),
            (deliverG Hk.st Hk.done s.1 p.1.1 x (advOut Hk.ack p.1.2)).2)
        | none =>
          match Hk.react s.1 p.1.1 e with
          | some c => ((c.2, p.2, some (advOut Hk.ack p.1.2)), .inl (.inr c.1))
          | none => ((p.1.1, p.2, none), .inr (advOut Hk.ack p.1.2))

/-- The output of the simulator after an answer of the functionality: the stored output, or the
honest answer forwarded, or the acknowledgement (`fwdOut` of `SignalStackUC`). -/
def fwdOutG {R V : Type} (ack : R) : Option R → HOut V ⊕ AOut → HOut V ⊕ R
  | none, .inl o => .inl o
  | none, .inr _ => .inr ack
  | some r, _ => .inr r

variable [Fintype K] [Nonempty K]

/-- **A step of the simulated world**: the start of the simulator, followed, when it calls the
functionality, by a step of the functionality at a uniform fresh key (`simWorldP` of TLS). -/
noncomputable def simWorldG (imp : Rec K → Bool) (t : SimSt I ns (σ := σ) (Oa := Oa) × St K)
    (e : HEv ⊕ Ea) : PMF ((SimSt I ns (σ := σ) (Oa := Oa) × St K) × (HOut K ⊕ Oa)) :=
  (simCoreG I ns P Al Hk t.1 e).bind fun r =>
    match r.2 with
    | .inl g => (PMF.uniformFintype K).map fun kf =>
        (((r.1.1, r.1.2.1, none), (fStepF imp t.2 g kf).1),
          fwdOutG Hk.ack r.1.2.2 (fStepF imp t.2 g kf).2)
    | .inr o => PMF.pure ((r.1, t.2), .inr o)

/-- **The oracle of the simulated world**, answer first. -/
noncomputable def simOrcG (imp : Rec K → Bool) (t : SimSt I ns (σ := σ) (Oa := Oa) × St K)
    (e : HEv ⊕ Ea) : PMF ((HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K)) :=
  (simWorldG I ns P Al Hk imp t e).map Prod.swap

/-- The initial state of the simulated world. -/
noncomputable def simInitG : SimSt I ns (σ := σ) (Oa := Oa) × St K :=
  ((P.init, (none, (gksSplit I ns).init), none), initSt)

end Sim

/-! ## The assembly of the vertical remainder -/

section Gap

variable {S₁ S₂ E O : Type}

/-- **The per-step coupling obligation** of the vertical remainder: from related states, a step
of the left oracle (the protocol over the split copy) and a step of the right oracle flagged by
`bad` (the simulated world) couple for "flag set, or equal answers, unset flag and related
states". This is `CoupleStep` of `TLSSquareKSCouple` for an arbitrary protocol. -/
def CoupleStepG (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] : Prop :=
  ∀ s₁ s₂ e, Rel s₁ s₂ → Couples (O₁ s₁ e) (OracleAdv.flagWhen bad O₂ (s₂, false) e)
    (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1))

/-- **The vertical remainder from the coupling obligation.** For a relation that holds at the
initial states and the per-step coupling of the left oracle with the flagged right oracle, the
output probabilities of every adversary differ by at most the probability that the flagged run
sets the flag; with a bound `ε` of that probability, by `ε`. -/
theorem gap_le_of_coupleStep {α : Type} (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (hS : CoupleStepG Rel O₁ O₂ bad)
    (B : OracleAdv E O α) (s₁ : S₁) (s₂ : S₂) (h0 : Rel s₁ s₂) (Ev : Set α) (ε : ℝ≥0∞)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad O₂) B (s₂, false)).toOuterMeasure
      {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run O₁ B s₁).toOuterMeasure {x | x.1 ∈ Ev})
        ((OracleAdv.run (OracleAdv.flagWhen bad O₂) B (s₂, false)).toOuterMeasure
          {x | x.1 ∈ Ev}) ≤ ε :=
  (absDiff_run_le_flag Rel O₁ (OracleAdv.flagWhen bad O₂) (flagWhen_keep bad O₂) hS B s₁ s₂ h0
    Ev).trans hflag

end Gap

end CatCrypt.Crypto.AKE.KSGen
