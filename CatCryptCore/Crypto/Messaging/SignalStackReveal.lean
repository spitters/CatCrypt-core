/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.X3DHSquareReveal
public import CatCryptCore.Crypto.Messaging.SignalStackUC

/-!
# The Signal stack over X3DH with a reveal of the session secret

`X3DHSquareReveal` gives X3DH with a reveal of the session secret of an instance as the real
protocol `x3dhRealR`, with the events `(HEv ⊕ RAEv W) ⊕ Inst`, and its square against `F_AKE`
behind `x3dhSimR`. The channel stack of `SignalStackUC` takes a key exchange with the events
`HEv ⊕ AE`, so the reveal is placed on the adversary port: `AE = RAEv W ⊕ Inst`, with the
outputs `ROut S W K ⊕ Option S`. This module relabels the real protocol and the simulator along
the reassociation of the sums, shows that the relabelled simulator is a forwarding simulator that
forwards the honest port, and states the Signal stack at the reveal machine.

**The reveal answer.** The simulator answers a reveal from its copy of the real state, in its
`start` step, and makes no call to `F_AKE`. The condition `IsFwd.finish_eq` fixes the state and
the output after an answer of `F_AKE`, so a reveal answer that the simulator read from the
functionality would have to be ignored by `finish`. The answer of a state reveal is the session
secret of the simulator's copy and is not an answer of the functionality: `finish` is that of
`simProt` and `finish_eq` holds without a hypothesis. A reveal that returned a delivered key to
the simulator (a key-carrying answer of a reveal port of the functionality) would give `finish` an
answer to read, and `IsFwd` would not apply to it.

## Main definitions

* `MultiHybrid.mapPorts`, `stratRelabel`, `envRelabel`: relabelling of the ports of a simulator, of
  an environment strategy and of an environment.
* `x3dhRealRA`, `simProtRA`: the real protocol and the simulator on the adversary port
  `RAEv W ⊕ Inst`.
* `revFwd`: the forwarding data of `simProtRA`.

## Main results

* `realizes_mapPorts`: realization is kept under the relabelling of the ports of both systems.
* `simProtRA_opaque`, `simProtRA_isFwd`, `simProtRA_fwdHon`: opacity, forwarding and forwarding of
  the honest port.
* `x3dhRA_realizesSim_gapDH`: the square of X3DH with a reveal on the reassociated interface.
* `signal_stack_reveal_realizes_FSC_of`: the stack over `F_SC` for views that neither touch the
  heap nor fail.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackReveal

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStack
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.AKE.X3DHSquareReveal
open PubView (eqView)
open scoped ENNReal

/-! ## Relabelling of ports -/

section Relabel

variable {σ τ υ ζ E E' O O' EG OG : Type}

/-- The strategy of an environment over `(E', O')` as a strategy over `(E, O)`, for maps `fe`
of events and `fo` of outputs: its events are mapped by `fe` and the outputs it observes by
`fo`. -/
noncomputable def stratRelabel (fe : E' → E) (fo : O → O') (Z : Strat ζ E' O') : Strat ζ E O where
  rounds := Z.rounds
  init := Z.init
  next z := SPComp.map (fun q => (q.1, fe q.2)) (Z.next z)
  obs z o := Z.obs z (fo o)
  next_noFail z := Assumptions.SPComp.bind_noFail (Z.next_noFail z) fun _ => SPComp.pure_noFail _
  obs_noFail z o := Z.obs_noFail z (fo o)

/-- The environment over `(E', O')` as an environment over `(E, O)`. -/
noncomputable def envRelabel (fe : E' → E) (fo : O → O') (Z : Env (Strat ζ E' O') ζ) :
    Env (Strat ζ E O) ζ where
  input := stratRelabel fe fo Z.input
  heap := Z.heap
  dist := Z.dist

/-- The run of a relabelled system against a strategy is the run of the system against the
relabelled strategy. -/
theorem loop_mapPorts (S : Sys τ E O) (fe : E' → E) (fo : O → O') (bad : τ → Bool)
    (Z : Strat ζ E' O') (n : ℕ) (c : ζ × τ × Bool) :
    loop (S.mapPorts fe fo) bad Z n c = loop S bad (stratRelabel fe fo Z) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [loop, stratRelabel, Sys.mapPorts_step, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind, ih]

/-- The view of a relabelled system is the view of the system at the relabelled strategy. -/
theorem view_mapPorts (S : Sys τ E O) (fe : E' → E) (fo : O → O') (Z : Strat ζ E' O') :
    view (S.mapPorts fe fo) Z = view S (stratRelabel fe fo Z) := by
  simp only [view, run, loop_mapPorts]
  rfl

/-- **Realization is kept under the relabelling of the ports of both systems**: the bound at an
environment is the bound at the relabelled environment. -/
theorem realizes_mapPorts {R : Sys τ E O} {I : Sys υ E O}
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (fe : E' → E) (fo : O → O')
    (h : Realizes R I b) :
    Realizes (R.mapPorts fe fo) (I.mapPorts fe fo) (fun ζ Z => b ζ (envRelabel fe fo Z)) := by
  intro ζ Z
  have := h ζ (envRelabel fe fo Z)
  simpa only [Env.gap, envRelabel, view_mapPorts] using this

end Relabel

section Hybrid

variable {σ τ E E' O O' EG OG : Type}

/-- The multi-call simulator `π` on the ports `(E', O')`: its events are mapped by `fe` and its
outer outputs by `fo`. -/
noncomputable def _root_.CatCrypt.Crypto.UCTransparent.MultiHybrid.mapPorts
    (π : MultiHybrid σ E O EG OG) (fe : E' → E) (fo : O → O') : MultiHybrid σ E' O' EG OG where
  init := π.init
  fuel := π.fuel
  start s e := SPComp.map (fun q => (q.1, Sum.map id fo q.2)) (π.start s (fe e))
  resume s o := SPComp.map (fun q => (q.1, Sum.map id fo q.2)) (π.resume s o)
  finish s o := SPComp.map (fun q => (q.1, fo q.2)) (π.finish s o)
  start_noFail s e := map_noFail _ (π.start_noFail s (fe e))
  resume_noFail s o := map_noFail _ (π.resume_noFail s o)
  finish_noFail s o := map_noFail _ (π.finish_noFail s o)

theorem mapPorts_resume (π : MultiHybrid σ E O EG OG) (fe : E' → E) (fo : O → O') (s : σ)
    (o : OG) : (π.mapPorts fe fo).resume s o =
      SPComp.map (fun q => (q.1, Sum.map id fo q.2)) (π.resume s o) := rfl

theorem mapPorts_finish (π : MultiHybrid σ E O EG OG) (fe : E' → E) (fo : O → O') (s : σ)
    (o : OG) : (π.mapPorts fe fo).finish s o =
      SPComp.map (fun q => (q.1, fo q.2)) (π.finish s o) := rfl

/-- The rest of an activation of a relabelled simulator is that of the simulator, with the output
mapped. -/
theorem drive_mapPorts (π : MultiHybrid σ E O EG OG) (fe : E' → E) (fo : O → O')
    (X : Sys τ EG OG) :
    ∀ (n : ℕ) (s : σ) (d : EG ⊕ O) (t : τ),
      (π.mapPorts fe fo).drive X n s (Sum.map id fo d) t =
        SPComp.map (fun p => (p.1, p.2.1, fo p.2.2)) (π.drive X n s d t) := by
  intro n
  induction n with
  | zero =>
    rintro s (g | o) t
    · simp only [MultiHybrid.drive, Sum.map_inl, id_eq, mapPorts_finish, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind]
    · simp only [MultiHybrid.drive, Sum.map_inr, SPComp.map, SPComp.pure_bind]
  | succ n ih =>
    rintro s (g | o) t
    · simp only [MultiHybrid.drive, Sum.map_inl, id_eq, mapPorts_resume, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind, ih]
    · simp only [MultiHybrid.drive, Sum.map_inr, SPComp.map, SPComp.pure_bind]

/-- **A relabelled simulator running with a subroutine is the relabelled system.** -/
theorem withSub_mapPorts (π : MultiHybrid σ E O EG OG) (fe : E' → E) (fo : O → O')
    (X : Sys τ EG OG) :
    (π.mapPorts fe fo).withSub X = (π.withSub X).mapPorts fe fo := by
  have hs : ∀ S₁ S₂ : Sys (σ × τ) E' O', S₁.init = S₂.init →
      (∀ t e, S₁.step t e = S₂.step t e) → S₁ = S₂ := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ rfl h
    exact congrArg _ (funext fun t => funext (h t))
  refine hs _ _ rfl fun t e => ?_
  simp only [MultiHybrid.withSub, Sys.mapPorts_step, MultiHybrid.mapPorts, SPComp.map,
    SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  have := drive_mapPorts π fe fo X π.fuel r.1 r.2 t.2
  simp only [MultiHybrid.mapPorts, SPComp.map] at this
  rw [this]
  simp only [SPComp.bind_assoc, SPComp.pure_bind]

end Hybrid

/-! ## The reveal machine on the adversary port `RAEv W ⊕ Inst` -/

section Reveal

variable {S W K : Type}

/-- The events of the stack over the reveal machine, read as events of `OEvR W`. -/
def evRA : HEv ⊕ (RAEv W ⊕ Inst) → OEvR W
  | .inl h => .inl (.inl h)
  | .inr (.inl a) => .inl (.inr a)
  | .inr (.inr x) => .inr x

/-- The outputs of `OOutR S W K` on the honest port and on the adversary port
`ROut S W K ⊕ Option S`. -/
def outRA : OOutR S W K → HOut K ⊕ (ROut S W K ⊕ Option S)
  | .inl (.inl h) => .inl h
  | .inl (.inr r) => .inr (.inl r)
  | .inr o => .inr (.inr o)

/-- The view of the stack interface with the reveal on the adversary port. -/
abbrev viewRA : PubView (HEv ⊕ (RAEv W ⊕ Inst)) (HOut K ⊕ (ROut S W K ⊕ Option S)) :=
  (keHonView (K := K)).sum (eqView (E := RAEv W ⊕ Inst) (O := ROut S W K ⊕ Option S))

/-- Related events of `viewRA` are equal. -/
theorem viewRA_ev_eq {e e' : HEv ⊕ (RAEv W ⊕ Inst)} (he : (viewRA (S := S) (K := K)).ev e e') :
    e = e' := by
  cases he with
  | inl h => exact congrArg Sum.inl h
  | inr h => exact congrArg Sum.inr h

/-- Related outputs of `outerViewR` stay related after relabelling. -/
theorem outRA_rel {x y : OOutR S W K} (h : (outerViewR (S := S) (W := W) (K := K)).out x y) :
    (viewRA (S := S) (W := W) (K := K)).out (outRA x) (outRA y) := by
  cases h with
  | inl h =>
    cases h with
    | inl _ => exact Sum.LiftRel.inl trivial
    | inr h => exact Sum.LiftRel.inr (congrArg Sum.inl h)
  | inr h => exact Sum.LiftRel.inr (congrArg Sum.inr h)

/-- Every decision over `viewRA` is related to itself. -/
theorem stepRel_reflRA (d : FEv K ⊕ (HOut K ⊕ (ROut S W K ⊕ Option S))) :
    PubView.StepRel (viewRA (S := S) (W := W)) subView d d := by
  rcases d with (h | a) | (o | r)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

variable [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K]
  (G : DHGroup S W)

/-- **The real X3DH protocol with a reveal on the adversary port `RAEv W ⊕ Inst`.** -/
noncomputable def x3dhRealRA :=
  (x3dhRealR (K := K) G).mapPorts (evRA (W := W)) (outRA (S := S) (W := W) (K := K))

/-- **The X3DH simulator with a reveal on the adversary port `RAEv W ⊕ Inst`**, as a multi-call
simulator over `F_AKE`. -/
noncomputable def simProtRA :
    MultiHybrid (SimSt S W K) (HEv ⊕ (RAEv W ⊕ Inst)) (HOut K ⊕ (ROut S W K ⊕ Option S))
      (FEv K) (FOut K) :=
  (simProtR (K := K) G).mapPorts evRA outRA

/-- **The unwinding condition of the relabelled simulator** for the equality of states. -/
theorem simProtRA_unwinding :
    (simProtRA (K := K) G).Unwinding viewRA subView Eq := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro s _ e e' rfl he
    obtain rfl := viewRA_ev_eq he
    refine rHoare_conseq (fun _ _ h => h) (fun _ _ _ _ hp => ?_) (rHoare_refl _)
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, rfl, stepRel_reflRA _⟩
  · rintro s _ o o' rfl ho
    simp only [simProtRA, mapPorts_resume, simProtR, SPComp.map, SPComp.pure_bind]
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, outRA_rel (Sum.LiftRel.inl (simOut_rel _ ho))⟩
  · rintro s _ o o' rfl ho
    simp only [simProtRA, mapPorts_finish, simProtR, SPComp.map, SPComp.pure_bind]
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, outRA_rel (Sum.LiftRel.inl (simOut_rel _ ho))⟩

/-- **Opacity of the relabelled simulator**: it reads no key of `F_AKE`. -/
theorem simProtRA_opaque : (simProtRA (K := K) G).Opaque viewRA subView :=
  ⟨Eq, simProtRA_unwinding G⟩

/-- The forwarding data of the relabelled simulator: the phase `fwd` after an answer of
`F_AKE`, the output stored in the phase, and the acknowledgement `ack`. The reveal sets no
phase. -/
def revFwd : FwdData (SimSt S W K) (ROut S W K ⊕ Option S) where
  reset s := (s.1, s.2.1, .fwd)
  phase s := (phaseOut s.2.2).map Sum.inl
  ack := .inl .ack

/-- The start step of the simulator with a reveal, on a reveal of `x`, is an adversary output: it
makes no call to `F_AKE`. -/
theorem simStartR_reveal (s : SimSt S W K) (x : Inst) {q : SimSt S W K × (FEv K ⊕ OOutR S W K)}
    (hq : IsOutcome (simStartR G s (.inr x)) q) : ∃ o, q.2 = .inr (.inr o) := by
  obtain rfl := isOutcome_pure hq
  exact ⟨_, rfl⟩

/-- The start step of the simulator with a reveal outputs no honest output of the port of
`F_AKE`: an honest output is an answer of the functionality. -/
theorem simStartR_noHon (s : SimSt S W K) (e : OEvR W) {q : SimSt S W K × (FEv K ⊕ OOutR S W K)}
    (hq : IsOutcome (simStartR G s e) q) : ∀ h, q.2 ≠ .inr (.inl (.inl h)) := by
  cases e with
  | inl e =>
    obtain ⟨b, hb, rfl⟩ := isOutcome_map_iff.mp hq
    rcases b with ⟨b₁, d⟩
    have hn := simStart_noHon G s e hb
    rcases d with d | (h' | r)
    · simp
    · exact fun h => absurd rfl (hn h')
    · simp
  | inr x =>
    obtain ⟨o, ho⟩ := simStartR_reveal G s x hq
    simp [ho]

/-- **The relabelled simulator is a forwarding simulator** for the data `revFwd`: `finish` is that
of `simProt`, since an answer to a reveal comes from the simulator's copy and not from
`F_AKE`. -/
theorem simProtRA_isFwd : IsFwd (simProtRA (K := K) G) revFwd where
  fuel_eq := rfl
  finish_eq s o := by
    rcases s with ⟨a, b, ph⟩
    simp only [simProtRA, mapPorts_finish, simProtR, SPComp.map, SPComp.pure_bind]
    cases ph <;> rcases o with o | o <;> rfl
  start_noHon s e q hq h := by
    have hq' : IsOutcome (SPComp.map (fun q => (q.1, Sum.map id outRA q.2))
        (simStartR G s (evRA e))) q := hq
    obtain ⟨a, ha, rfl⟩ := isOutcome_map_iff.mp hq'
    have hn := simStartR_noHon G s (evRA e) ha
    rcases a with ⟨a₁, d⟩
    rcases d with d | x
    · simp
    · rcases x with (h' | r) | o
      · simp only [Sum.map_inr, outRA, ne_eq, Sum.inr.injEq, Sum.inl.injEq]
        intro h''
        subst h''
        exact hn _ rfl
      · simp [outRA]
      · simp [outRA]

/-- **The square of X3DH with a reveal on the adversary port `RAEv W ⊕ Inst`**: the square of
`X3DHSquareReveal` along the reassociation of the events. The bound is the gap Diffie–Hellman
bound at the environment relabelled to `OEvR W`. -/
theorem x3dhRA_realizesSim_gapDH (P : Finset PartyId) :
    RealizesSim (x3dhRealRA (K := K) G) (F_AKE (SPComp.sample K) true)
      (Simulator.ofMultiHybrid (simProtRA G) (simProtRA_opaque G))
      (fun _ Z => gdhBoundR G P ((OProt.oracle (Q := OEvR W) (A := OOutR S W K)).reduction
        (envRelabel evRA outRA Z))) := by
  have h := realizes_mapPorts (evRA (W := W)) (outRA (S := S) (W := W) (K := K))
    (x3dhR_realizesSim_gapDH G P)
  change Realizes _ ((simProtRA G).withSub _) _
  rw [simProtRA, withSub_mapPorts]
  exact h

section Stack

variable {V : Type}

/-- **The Signal stack over X3DH with a reveal, for views that neither touch the heap nor fail.**
The real world is X3DH with a reveal of the session secret followed by the key layer of `realV`;
the ideal functionality is `F_SC realV idealV` and the simulator is `simProtRA G` over it. The
bound is the gap Diffie–Hellman bound of the reveal square at the environment reduced through the
key layer, plus `scBound` at the environment reduced through the simulator. -/
theorem signal_stack_reveal_realizes_FSC_of (P : Finset PartyId) (realV : K → SPComp V)
    (idealV : SPComp V) (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : SPComp.IsPure idealV ∧ SPComp.NoFail idealV) :
    RealizesSim ((x3dhRealRA (K := K) G).seq (keyLayer realV)) (F_SC realV idealV)
      (chanSim (simProtRA G) revFwd)
      (fun _ Z =>
        gdhBoundR G P ((OProt.oracle (Q := OEvR W) (A := OOutR S W K)).reduction
          (envRelabel evRA outRA ((Hybrid.seqCtxR (E := HEv ⊕ (RAEv W ⊕ Inst)) (keyLayer realV)
            (keyLayer_noFail fun k => (hR k).2)).reduceEnv Z))) +
        scBound realV idealV ((simSCOver (simProtRA G) revFwd).reduceEnv (.inr .idle) Z)) :=
  stack_realizes_FSC_of (x3dhRealRA (K := K) G) (simProtRA G) (simProtRA_opaque G) revFwd
    (simProtRA_isFwd G) (x3dhRA_realizesSim_gapDH G P) realV idealV hR hI

end Stack

section SM

variable {Sc Msg Key Sa M Ct : Type} [SampleableType M] [SampleableType Ct] [Fintype Key]
  [Nonempty Key] [Fintype Sa] [Nonempty Sa]

/-- The bound of the Signal stack over X3DH with a reveal at an environment `Z` of the stack: the
gap Diffie–Hellman bound of the reveal square at the environment reduced through the ratchet layer
and relabelled, and, at the environment reduced through the simulator, over the keys `i` below
the number of activations, the secure-messaging advantage of the reduction `hopRed i` and the
probability that the key `i` is read twice. -/
noncomputable def signalBoundR (P : Finset PartyId) (C : CKADef Sc Msg Key)
    (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa)) (D : AEADDef M Ct)
    (msgs : List (List (M × M))) (hC : CKAPureNF C) (ζ : Type)
    (Z : Env (Strat ζ (HEv ⊕ (RAEv W ⊕ Inst))
      (HOut (SMView Msg Ct) ⊕ (ROut S W K ⊕ Option S))) ζ) : ℝ≥0∞ :=
  gdhBoundR G P ((OProt.oracle (Q := OEvR W) (A := OOutR S W K)).reduction
      (envRelabel evRA outRA ((Hybrid.seqCtxR (E := HEv ⊕ (RAEv W ⊕ Inst))
        (keyLayer (smRealAt C R Gp D msgs))
        (keyLayer_noFail fun k => (smRealAt_pureNF hC R Gp D msgs k).2)).reduceEnv Z))) +
    ∑ i ∈ Finset.range ((simSCOver (V := SMView Msg Ct) (simProtRA G) revFwd).reduceEnv
        (.inr .idle) Z).input.rounds,
      (SM_Advantage C R Gp D msgs (hopRed (smRealAt C R Gp D msgs) (sm_ideal C msgs) i
          ((simSCOver (V := SMView Msg Ct) (simProtRA G) revFwd).reduceEnv (.inr .idle) Z)) +
        prBad (hyb (smRealAt C R Gp D msgs) (sm_ideal C msgs) i) (reuse i)
          ((simSCOver (V := SMView Msg Ct) (simProtRA G) revFwd).reduceEnv (.inr .idle) Z))

omit [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] in
/-- **The Signal stack over X3DH with a reveal of the session secret realizes the transcript
functionality `F_SC`.** The statement is that of `signal_stack_realizes_FSC` with the real X3DH
protocol replaced by the protocol with a reveal on the adversary port `RAEv W ⊕ Inst`, and the
simulator by `simProtRA G` over `F_SC`. The simulator answers a reveal from its copy of the real
state and makes no call to `F_SC`. The bound has the form of `signalBound`: the gap
Diffie–Hellman bound of the reveal square, with no term added for the reveal, and the
secure-messaging terms. -/
theorem signal_stack_reveal_realizes_FSC (P : Finset PartyId) {C : CKADef Sc Msg Key}
    (hC : CKAPureNF C) (R : PRGDef (K × Key) (K × Sa)) (Gp : PRGDef Sa (M × Sa))
    (D : AEADDef M Ct) (msgs : List (List (M × M))) :
    RealizesSim ((x3dhRealRA (K := K) G).seq (keyLayer (smRealAt C R Gp D msgs)))
      (F_SC (smRealAt C R Gp D msgs) (sm_ideal C msgs)) (chanSim (simProtRA G) revFwd)
      (signalBoundR G P C R Gp D msgs hC) := by
  have hR : ∀ k, SPComp.IsPure (smRealAt C R Gp D msgs k) ∧
      SPComp.NoFail (smRealAt C R Gp D msgs k) := fun k => smRealAt_pureNF hC R Gp D msgs k
  have h := signal_stack_reveal_realizes_FSC_of G P (smRealAt C R Gp D msgs) (sm_ideal C msgs) hR
    (sm_ideal_pureNF hC msgs)
  intro ζ Z
  refine (h ζ Z).trans (le_of_eq ?_)
  simp only [signalBoundR, scBound, SM_Advantage, sm_real_eq_bind_smRealAt]

end SM

end Reveal

end CatCrypt.Crypto.Messaging.SignalStackReveal
