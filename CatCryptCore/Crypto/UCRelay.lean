/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCStandard
public import CatCryptCore.Crypto.AKE.X3DHSquare
public import CatCryptCore.Crypto.UCMonad.ConcurrentSys

/-!
# Multi-call hybrids that relay the honest port

A multi-call hybrid `S` on the interface `(EH ⊕ EA, OH ⊕ OA)` over a subroutine on
`(EH' ⊕ EA', OH ⊕ OA')` relays the honest port when, on an honest event `e`, its only call is
the honest event `img e` of the subroutine, its state changes by an update that depends on
`img e` alone, and the answer of the subroutine on its honest port is the outer output. The
update is a parameter: `(idSim EH OH).tensor S'`, the simulator of `UCRealizes`, relays the
honest port with the update that changes nothing, and the X3DH simulator relays it with an
update that records the new session and draws its ephemeral secret.

## Main definitions

* `MultiHybrid.RelaysHonest S img upd fwd`: `S` relays the honest port, calling the subroutine
  at `img e`, updating its state by `upd`, and awaiting the answer in a state of the form
  `fwd s`.
* `prodHybrid`, `Sys.toProd`: a system with an honest and an adversary port on the interface
  of `Sys.attach`, where every step gives the adversary a leakage of the honest event.
* `X3DHSquare.honUpd`, `X3DHSquare.simFwd`: the update and the awaiting state of the X3DH
  simulator.
* `X3DHSquare.simAdv`: the X3DH simulator as an adversary system on the adversary port of
  `F_AKE` in product form.

## Main results

* `MultiHybrid.RelaysHonest.withSub_step_inl`: over a subroutine that answers honest events on
  the honest port with `FH`, the step of `S.withSub F` on an honest event is the update
  followed by the step of `FH`, whose output is the outer output.
* `MultiHybrid.relaysHonest_tensor_idSim`: `(idSim EH OH).tensor S'` relays the honest port
  with the update that changes nothing.
* `X3DHSquare.simProt_relaysHonest`: the X3DH simulator relays the honest port with the
  update `honUpd`.
* `X3DHSquare.simProt_not_relaysHonest_pure`: the X3DH simulator does not relay the honest
  port with the update that changes nothing.
* `MultiHybrid.RelaysHonest.realizes_toProd_attach`,
  `MultiHybrid.RelaysHonest.ucEmulatesSys_toProd`: for a relaying hybrid `S` with one call per
  activation, `S.withSub F` in product form is `F` in product form, leaking the honest events,
  with an adversary system attached; a realization of `S.withSub F` gives `UCEmulatesSys` of
  the product forms.
* `X3DHSquare.simProt_ucEmulatesSys_toProd`: the instance at the X3DH simulator and `F_AKE`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete

namespace MultiHybrid

variable {σ τ EH OH EA OA EH' EA' OA' : Type}

/-- **The hybrid `S` relays the honest port.** On an honest event `e` the first decision of
`S` is the call of the subroutine at the honest event `img e`; the state before the call is
`fwd s'` for an outcome `s'` of the update `upd s (img e)`; in a state `fwd s` an answer
of the subroutine on its honest port is the outer output on the honest port, the state
unchanged; and on an adversary event and on an answer on the adversary port, `S` calls the
adversary port of the subroutine or outputs on the adversary port, so that the honest port of
the subroutine is called at the images of the honest events and at nothing else. -/
structure RelaysHonest (S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH' ⊕ EA') (OH ⊕ OA'))
    (img : EH → EH') (upd : σ → EH' → SPComp σ) (fwd : σ → σ) : Prop where
  /-- An honest event is sent to the subroutine at its image, after the update. -/
  start_inl : ∀ s e, S.start s (.inl e) =
    SPComp.map (fun s' => (fwd s', .inl (.inl (img e)))) (upd s (img e))
  /-- An answer on the honest port is the outer output when calls are left. -/
  resume_inl : ∀ s o, S.resume (fwd s) (.inl o) = SPComp.pure (fwd s, .inr (.inl o))
  /-- An answer on the honest port is the outer output when no call is left. -/
  finish_inl : ∀ s o, S.finish (fwd s) (.inl o) = SPComp.pure (fwd s, .inl o)
  /-- On an adversary event the first decision is a call of the adversary port of the
  subroutine or an output on the adversary port. -/
  start_inr : ∀ s a, ∃ c : SPComp (σ × (EA' ⊕ OA)), S.start s (.inr a) =
    SPComp.map (fun r => (r.1, Sum.map Sum.inr Sum.inr r.2)) c
  /-- On an answer on the adversary port the next decision is a call of the adversary port of
  the subroutine or an output on the adversary port. -/
  resume_inr : ∀ s o, ∃ c : SPComp (σ × (EA' ⊕ OA)), S.resume s (.inr o) =
    SPComp.map (fun r => (r.1, Sum.map Sum.inr Sum.inr r.2)) c
  /-- On the last answer on the adversary port the output is on the adversary port. -/
  finish_inr : ∀ s o, ∃ c : SPComp (σ × OA), S.finish s (.inr o) =
    SPComp.map (fun r => (r.1, .inr r.2)) c

/-- **The honest output is the answer of the subroutine.** Over a subroutine `F` that answers
honest events on the honest port with `FH`, the step of `S.withSub F` on an honest event `e`
is the update of the state of `S` followed by the step of `FH` on `img e`, whose output is
the outer output. -/
theorem RelaysHonest.withSub_step_inl
    {S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH' ⊕ EA') (OH ⊕ OA')} {img : EH → EH'}
    {upd : σ → EH' → SPComp σ} {fwd : σ → σ} (h : S.RelaysHonest img upd fwd)
    (F : Sys τ (EH' ⊕ EA') (OH ⊕ OA')) (FH : Sys τ EH' OH)
    (hF : ∀ t g, F.step t (.inl g) = SPComp.map (fun q => (q.1, .inl q.2)) (FH.step t g))
    (s : σ) (t : τ) (e : EH) :
    (S.withSub F).step (s, t) (.inl e) =
      SPComp.bind (upd s (img e)) fun s' =>
        SPComp.map (fun q => ((fwd s', q.1), .inl q.2)) (FH.step t (img e)) := by
  rcases hn : S.fuel with _ | n <;>
    simp [withSub, hn, h.start_inl, h.resume_inl, h.finish_inl, hF, drive, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]

/-- The simulator of `UCRealizes`, which forwards the honest port beside `S`, relays the
honest port with the update that changes nothing. -/
theorem relaysHonest_tensor_idSim {σ₁ : Type} (S : MultiHybrid σ₁ EA OA EA' OA') :
    ((idSim EH OH).tensor S).RelaysHonest id (fun s _ => SPComp.pure s) id where
  start_inl s e := by simp [idSim, SPComp.map, SPComp.pure_bind]
  resume_inl s o := by simp [idSim, SPComp.map, SPComp.pure_bind]
  finish_inl s o := by simp [idSim, SPComp.map, SPComp.pure_bind]
  start_inr s a := ⟨SPComp.map (fun r => ((s.1, r.1), r.2)) (S.start s.2 a), by
    simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  resume_inr s o := ⟨SPComp.map (fun r => ((s.1, r.1), r.2)) (S.resume s.2 o), by
    simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  finish_inr s o := ⟨SPComp.map (fun r => ((s.1, r.1), r.2)) (S.finish s.2 o), by
    simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩

/-! ## The product form: the adversary is told of every honest event -/

end MultiHybrid

section Prod

variable {σ τ υ EH OH EA OA EA' OA' L : Type}

/-- The hybrid that presents a system with an honest and an adversary port on the interface of
`Sys.attach`: every activation gives the output on the honest port, if any, beside the
leakage, which is the image under `leak` of the event when it is an honest event and the
output on the adversary port, if any. -/
noncomputable def prodHybrid (EA OH OA : Type) (leak : EH → L) :
    Hybrid (Option L) (Event EH EA) (Option OH × (Option L × Option OA)) (EH ⊕ EA)
      (OH ⊕ OA) where
  init := none
  pre _ e := SPComp.pure (e.getLeft?.map leak, e)
  post l o := SPComp.pure (none, (o.getLeft?, (l, o.getRight?)))
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail _ _ := SPComp.pure_noFail _

/-- The system `X` in product form, with the leakage `leak` of its honest events. -/
noncomputable def Sys.toProd (X : Sys τ (EH ⊕ EA) (OH ⊕ OA)) (leak : EH → L) :
    Sys (Option L × τ) (Event EH EA) (Option OH × (Option L × Option OA)) :=
  (prodHybrid EA OH OA leak).withSub X

/-- Unfolding lemma of `Sys.toProd`: a step. -/
theorem Sys.toProd_step (X : Sys τ (EH ⊕ EA) (OH ⊕ OA)) (leak : EH → L) (l : Option L) (t : τ)
    (e : Event EH EA) :
    (X.toProd leak).step (l, t) e = SPComp.map
      (fun q => ((none, q.1), (q.2.getLeft?, (e.getLeft?.map leak, q.2.getRight?))))
      (X.step t e) := by
  simp [Sys.toProd, prodHybrid, Hybrid.withSub, SPComp.map, SPComp.pure_bind]

/-- A realization gives the realization in product form, with the bound at the environment
that reads the product form. -/
theorem Realizes.toProd {R : Sys τ (EH ⊕ EA) (OH ⊕ OA)} {I : Sys υ (EH ⊕ EA) (OH ⊕ OA)}
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ENNReal} (h : Realizes R I b)
    (leak : EH → L) :
    Realizes (R.toProd leak) (I.toProd leak)
      (fun ζ Z => b (ζ × Option L) ((prodHybrid EA OH OA leak).reduceEnv Z)) := fun ζ Z => by
  change adv (R.toProd leak) (I.toProd leak) Z ≤ _
  rw [Sys.toProd, Sys.toProd, Hybrid.adv_withSub]
  exact h _ _

end Prod

namespace MultiHybrid

variable {σ τ υ EH OH EA OA EA' OA' : Type}

/-- **A relaying hybrid with one call per activation is an attached adversary system.** Let
`S` relay the honest port with the update `upd`, with one call per activation, and let the
adversary system `A` act as `S` on the adversary port and apply `upd` to the leaked honest
event (`houtH`): on an adversary event `S` runs `actA`, which calls the adversary port of the
subroutine or answers at once (`hact`); `A` makes the same call, or stores the answer by
`stash` and calls the idle event `idle` (`hAact`, `hidle`, `hstash`); the answer of the
subroutine goes through `finA` (`hfin`, `houtA`). Over a subroutine with a heap-independent honest
port, a step of `S.withSub F` in product form is a step of `F` in product form, leaking the
honest events, with `A` attached. -/
theorem RelaysHonest.toProd_withSub_step
    {S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA')}
    {upd : σ → EH → SPComp σ} {fwd : σ → σ} (h : S.RelaysHonest id upd fwd)
    (hfuel : S.fuel = 0) (FH : Sys τ EH OH) (FA : Sys τ EA' OA')
    (hFH : ∀ t e, SPComp.IsPure (FH.step t e))
    (A : AdvSys σ EA EA' (Option EH × Option OA') (Option Unit × Option OA))
    (finA : σ → OA' → SPComp (σ × OA))
    (actA : σ → EA → SPComp (σ × (EA' ⊕ OA))) (idle : EA') (o₀ : OA') (stash : σ → OA → σ)
    (hact : ∀ s a, S.start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => fwd r.1) r.2, Sum.map Sum.inr Sum.inr r.2)) (actA s a))
    (hAact : ∀ s a, A.act s a = SPComp.map (fun r =>
      Sum.elim (fun g => (r.1, g)) (fun o => (stash r.1 o, idle)) r.2) (actA s a))
    (hidle : ∀ t, FA.step t idle = SPComp.pure (t, o₀))
    (hstash : ∀ s o, finA (stash s o) o₀ = SPComp.pure (fwd s, o))
    (hfin : ∀ s o, S.finish s (.inr o) = SPComp.map (fun r => (r.1, .inr r.2)) (finA s o))
    (houtH : ∀ s e, A.out s (some e, none) =
      SPComp.map (fun s' => (fwd s', (some (), none))) (upd s e))
    (houtA : ∀ s o, A.out s (none, some o) =
      SPComp.map (fun r => (r.1, (none, some r.2))) (finA s o))
    (l : Option Unit) (l' : Option EH) (s : σ) (t : τ) (e : Event EH EA) :
    SPComp.map (fun p => ((p.1.2.1, ((none : Option EH), p.1.2.2)), p.2))
        (((S.withSub (Sys.ofPorts FH FA)).toProd fun _ => ()).step (l, (s, t)) e) =
      (((Sys.ofPorts FH FA).toProd id).attach A).step (s, (l', t)) e := by
  rcases e with e | a
  · have hw := h.withSub_step_inl (Sys.ofPorts FH FA) FH (fun _ _ => rfl) s t e
    simp only [id] at hw
    simp only [Sys.toProd_step, hw, Sys.attach,
      Hybrid.withSub, AdvSys.toHybrid, AdvSys.pre, AdvSys.post, Sys.ofPorts_step_inl,
      SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, id, houtH, Sum.getLeft?_inl,
      Sum.getRight?_inl, Option.map_some]
    exact SPComp.isPure_bind_comm_left _ _ _ (hFH t e) |>.symm
  · simp only [Sys.toProd_step, withSub, hfuel, hact, hAact, Sys.attach, Hybrid.withSub,
      AdvSys.toHybrid, AdvSys.pre, AdvSys.post, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]
    congr 1
    funext r
    rcases r with ⟨s', g | o⟩ <;>
      simp [hfin, houtA, hidle, hstash, drive, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- **Realization of a relaying hybrid in product form.** Under the hypotheses of
`RelaysHonest.toProd_withSub_step`, `S.withSub F` in product form realizes `F` in product
form, leaking the honest events, with `A` attached, at distance `0`. -/
theorem RelaysHonest.realizes_toProd_attach
    {S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA')}
    {upd : σ → EH → SPComp σ} {fwd : σ → σ} (h : S.RelaysHonest id upd fwd)
    (hfuel : S.fuel = 0) (FH : Sys τ EH OH) (FA : Sys τ EA' OA')
    (hFH : ∀ t e, SPComp.IsPure (FH.step t e))
    (A : AdvSys σ EA EA' (Option EH × Option OA') (Option Unit × Option OA))
    (hinit : A.init = S.init) (finA : σ → OA' → SPComp (σ × OA))
    (actA : σ → EA → SPComp (σ × (EA' ⊕ OA))) (idle : EA') (o₀ : OA') (stash : σ → OA → σ)
    (hact : ∀ s a, S.start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => fwd r.1) r.2, Sum.map Sum.inr Sum.inr r.2)) (actA s a))
    (hAact : ∀ s a, A.act s a = SPComp.map (fun r =>
      Sum.elim (fun g => (r.1, g)) (fun o => (stash r.1 o, idle)) r.2) (actA s a))
    (hidle : ∀ t, FA.step t idle = SPComp.pure (t, o₀))
    (hstash : ∀ s o, finA (stash s o) o₀ = SPComp.pure (fwd s, o))
    (hfin : ∀ s o, S.finish s (.inr o) = SPComp.map (fun r => (r.1, .inr r.2)) (finA s o))
    (houtH : ∀ s e, A.out s (some e, none) =
      SPComp.map (fun s' => (fwd s', (some (), none))) (upd s e))
    (houtA : ∀ s o, A.out s (none, some o) =
      SPComp.map (fun r => (r.1, (none, some r.2))) (finA s o)) :
    Realizes ((S.withSub (Sys.ofPorts FH FA)).toProd fun _ => ())
      (((Sys.ofPorts FH FA).toProd id).attach A) (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun p => (p.2.1, (none, p.2.2))) ?_ ?_
  · simp [Sys.toProd, prodHybrid, withSub, Sys.attach, Hybrid.withSub, AdvSys.toHybrid, hinit]
  · rintro ⟨l, s, t⟩ e
    exact h.toProd_withSub_step hfuel FH FA hFH A finA actA idle o₀ stash hact hAact hidle
      hstash hfin houtH houtA l none s t e

open UCMonad.ConcurrentSys in
/-- **A realization behind a relaying simulator gives emulation with the simulator on the
adversary port** (composition lemma). If `R` realizes `S.withSub F` with bound `b`, for a
hybrid `S` that relays the honest port with one call per activation and an adversary system
`A` as in `RelaysHonest.toProd_withSub_step`, then `R` in product form emulates `F` in
product form, leaking the honest events, in the sense of `UCEmulatesSys`: the simulator of an
adversary is `A` composed with it, and the bound is `b` at the environment that reads the
product form. -/
theorem RelaysHonest.ucEmulatesSys_toProd
    {S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA')}
    {upd : σ → EH → SPComp σ} {fwd : σ → σ} (h : S.RelaysHonest id upd fwd)
    (hfuel : S.fuel = 0) (FH : Sys τ EH OH) (FA : Sys τ EA' OA')
    (hFH : ∀ t e, SPComp.IsPure (FH.step t e))
    (A : AdvSys σ EA EA' (Option EH × Option OA') (Option Unit × Option OA))
    (hinit : A.init = S.init) (finA : σ → OA' → SPComp (σ × OA))
    (actA : σ → EA → SPComp (σ × (EA' ⊕ OA))) (idle : EA') (o₀ : OA') (stash : σ → OA → σ)
    (hact : ∀ s a, S.start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => fwd r.1) r.2, Sum.map Sum.inr Sum.inr r.2)) (actA s a))
    (hAact : ∀ s a, A.act s a = SPComp.map (fun r =>
      Sum.elim (fun g => (r.1, g)) (fun o => (stash r.1 o, idle)) r.2) (actA s a))
    (hidle : ∀ t, FA.step t idle = SPComp.pure (t, o₀))
    (hstash : ∀ s o, finA (stash s o) o₀ = SPComp.pure (fwd s, o))
    (hfin : ∀ s o, S.finish s (.inr o) = SPComp.map (fun r => (r.1, .inr r.2)) (finA s o))
    (houtH : ∀ s e, A.out s (some e, none) =
      SPComp.map (fun s' => (fwd s', (some (), none))) (upd s e))
    (houtA : ∀ s o, A.out s (none, some o) =
      SPComp.map (fun r => (r.1, (none, some r.2))) (finA s o))
    {R : Sys υ (EH ⊕ EA) (OH ⊕ OA)}
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ENNReal}
    (hR : Realizes R (S.withSub (Sys.ofPorts FH FA)) b) :
    UCEmulatesSys (R.toProd fun _ => ()) ((Sys.ofPorts FH FA).toProd id)
      (fun ζ Z => b (ζ × Option Unit) ((prodHybrid EA OH OA fun _ => ()).reduceEnv Z)) := by
  refine ucEmulatesSys_of_realizes A ?_
  have h2 := (hR.toProd fun _ => ()).trans
    (h.realizes_toProd_attach hfuel FH FA hFH A hinit finA actA idle o₀ stash hact
      hAact hidle hstash hfin houtH houtA)
  simpa using h2

end MultiHybrid

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.AKE.X3DHSquare

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure pureNF_sample PureNF.map)

variable {S W K : Type} [Field S] [Fintype S] [DecidableEq W] [Fintype K]
  [Nonempty K] [Inhabited K] (G : DHGroup S W)

/-- A uniform draw followed by a point mass at `g a` is a point mass at `x` only if `g` is
constantly `x`. -/
private theorem eq_of_uniform_bind_pure_eq_pure {α β : Type} [Fintype α] [Nonempty α]
    (g : α → β) (x : β)
    (h : ((SDistr.uniform α).bind fun a => SDistr.pure (g a)) = SDistr.pure x) (a : α) :
    g a = x := by
  have hm : g a ∈ ((SDistr.uniform α).bind fun a => SDistr.pure (g a)).support := by
    rw [SDistr.mem_support_iff]
    simp [SDistr.bind, SDistr.pure, SDistr.uniform, PMF.bind_apply]
  rw [h, SDistr.mem_support_pure_iff] at hm
  exact hm.symm

/-- The state of the X3DH simulator in the phase that forwards the answer on the
honest port. -/
def simFwd (s : SimSt S W K) : SimSt S W K := (s.1, s.2.1, .fwd)

/-- The update of the X3DH simulator on an honest event: a new session is recorded in its copy
of the real state with a uniform ephemeral secret; every other event changes nothing. -/
noncomputable def honUpd (s : SimSt S W K) : HEv → SPComp (SimSt S W K)
  | .newSession sid pid peer role =>
    if (s.1.st.recs (sid, pid)).isNone then
      SPComp.map (fun y =>
        ({ s.1 with st := addSession s.1.st (sid, pid) peer role,
                    eph := Function.update s.1.eph (sid, pid) (some y) }, s.2.1, .fwd))
        (SPComp.sample S)
    else SPComp.pure s
  | .getKey _ _ => SPComp.pure s

/-- The decision of the simulator on an adversary event: a call of the adversary port of
`F_AKE` or an output on the adversary port. -/
def advDec : Dec S W K → AEv K ⊕ ROut S W K
  | .inl (.inr g) => .inl g
  | .inr (.inr o) => .inr o
  | _ => .inr .ack

/-- The start of the simulator on an adversary event, with its decision on the adversary
ports. -/
noncomputable def simActA (s : SimSt S W K) (a : RAEv W) :
    SPComp (SimSt S W K × (AEv K ⊕ ROut S W K)) :=
  SPComp.map (fun r => (r.1, advDec r.2)) (simStart G s (.inr a))

/-- The output of the simulator on an answer of the adversary port of `F_AKE`. -/
def advOut : Phase S W K → ROut S W K
  | .fwd => .ack
  | .out r => r

/-- On an adversary event the simulator decides on the adversary ports, and a decision that is
an output leaves the simulator in the forwarding phase. -/
theorem simStart_inr (s : SimSt S W K) (a : RAEv W) :
    (simProt (K := K) G).start s (.inr a) = SPComp.map (fun r =>
      (Sum.elim (fun _ => r.1) (fun _ => simFwd r.1) r.2, Sum.map Sum.inr Sum.inr r.2))
      (simActA G s a) := by
  rcases a with _ | _ | pid | ⟨sid, pid⟩ | pid | ⟨sid, pid⟩ | ⟨sid, pid, e⟩ | x
  all_goals simp only [simProt, simActA, simStart, simCorrupt, simComplete, simSend, deliver]
  all_goals repeat' split
  all_goals try (simp [advDec, simFwd, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]; done)
  all_goals
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext la; congr 1; funext lb
    split <;> simp [advDec, simFwd, SPComp.bind_assoc, SPComp.pure_bind]

/-- **The X3DH simulator relays the honest port**: an honest event goes to `F_AKE` unchanged,
the copy of the real state is updated by `honUpd`, and the answer of `F_AKE` on its honest
port is the honest output. -/
theorem simProt_relaysHonest : (simProt (K := K) G).RelaysHonest id honUpd simFwd where
  start_inl s e := by
    rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
    · simp only [simProt, simStart, honUpd, id]
      split <;> simp [simFwd, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · simp [simProt, simStart, honUpd, simFwd, SPComp.map, SPComp.pure_bind]
  resume_inl s o := by simp [simProt, simFwd, simOut]
  finish_inl s o := by simp [simProt, simFwd, simOut]
  start_inr s a := ⟨SPComp.map (fun r =>
    (Sum.elim (fun _ => r.1) (fun _ => simFwd r.1) r.2, r.2)) (simActA G s a), by
    rw [simStart_inr]; simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]⟩
  resume_inr s o := ⟨SPComp.pure (simFwd s, .inr (advOut s.2.2)), by
    cases hp : s.2.2 <;> simp [simProt, simOut, simFwd, advOut, hp, SPComp.map]⟩
  finish_inr s o := ⟨SPComp.pure (simFwd s, advOut s.2.2), by
    cases hp : s.2.2 <;> simp [simProt, simOut, simFwd, advOut, hp, SPComp.map]⟩

/-- **The X3DH simulator changes its state on an honest event**: it does not relay the honest
port with the update that changes nothing, for any image map and any awaiting state. -/
theorem simProt_not_relaysHonest_pure (img : HEv → HEv) (fwd : SimSt S W K → SimSt S W K) :
    ¬ (simProt (K := K) G).RelaysHonest img (fun s _ => SPComp.pure s) fwd := by
  intro h
  have h0 := congrFun (h.start_inl (simProt (K := K) G).init (.newSession 0 0 0 .initiator))
    Heap.empty
  simp only [simProt, simStart, rInit, initSt, SPComp.map, SPComp.bind, SPComp.sample,
    SPComp.pure, SDistr.pure_bind, SDistr.bind_assoc, Option.isNone_none, ↓reduceIte] at h0
  have h1 := (eq_of_uniform_bind_pure_eq_pure _ _ h0 (0 : S)).trans
    (eq_of_uniform_bind_pure_eq_pure _ _ h0 (1 : S)).symm
  have h2 := congrFun (congrArg (fun p => p.1.1.1.eph) h1) (0, 0)
  simp at h2

/-! ## The X3DH simulator as an adversary system -/

/-- **The X3DH simulator as an adversary system** on the adversary port of `F_AKE` in product
form: an adversary event starts the simulator, which calls `F_AKE` or stores its answer and
calls `idle`; a leaked honest event updates the copy of the real state by `honUpd`. -/
noncomputable def simAdv : AdvSys (SimSt S W K) (RAEv W) (AEv K) (Option HEv × Option AOut)
    (Option Unit × Option (ROut S W K)) where
  init := (simProt (K := K) G).init
  act s a := SPComp.map (fun r =>
    Sum.elim (fun g => (r.1, g)) (fun o => ((r.1.1, r.1.2.1, .out o), .idle)) r.2) (simActA G s a)
  out s lk := match lk with
    | (some e, _) => SPComp.map (fun s' => (simFwd s', (some (), none))) (honUpd s e)
    | (none, some _) => SPComp.pure (simFwd s, (none, some (advOut s.2.2)))
    | (none, none) => SPComp.pure (s, (none, none))
  act_noFail s a := (((simStart_pureNF G s (.inr a)).map _).map _).2
  out_noFail s lk := by
    rcases lk with ⟨_ | e, _ | o⟩
    · exact SPComp.pure_noFail _
    · exact SPComp.pure_noFail _
    all_goals
      rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
      · simp only [honUpd]
        split
        · exact (((pureNF_sample _).map _).map _).2
        · exact ((pureNF_pure _).map _).2
      · exact ((pureNF_pure _).map _).2

open UCMonad.ConcurrentSys in
/-- **A realization behind the X3DH simulator gives emulation of `F_AKE` with the simulator on
the adversary port** (composition lemma). If `R` realizes `F_AKE` behind the X3DH simulator
with bound `b`, then `R` in product form emulates `F_AKE` in product form, which
leaks every honest event to the adversary, in the sense of `UCEmulatesSys`; the simulator of an
adversary is `simAdv` composed with it. -/
theorem simProt_ucEmulatesSys_toProd {υ : Type} (keySample : SPComp K) (unlinked : Bool)
    {R : Sys υ (OEv W) (OOut S W K)}
    {b : (ζ : Type) → Env (Strat ζ (OEv W) (OOut S W K)) ζ → ENNReal}
    (hR : RealizesSim R (F_AKE keySample unlinked) (x3dhSim G) b) :
    UCEmulatesSys (R.toProd fun _ => ()) ((F_AKE keySample unlinked).toProd id)
      (fun ζ Z => b (ζ × Option Unit)
        ((prodHybrid (RAEv W) (HOut K) (ROut S W K) fun _ => ()).reduceEnv Z)) :=
  (simProt_relaysHonest G).ucEmulatesSys_toProd rfl honSys
    (advSysImp (fun _ => false) unlinked fun _ => keySample)
    (fun _ _ => SPComp.pure_isPure _) (simAdv G) rfl
    (fun s _ => SPComp.pure (simFwd s, advOut s.2.2)) (simActA G) .idle .ack
    (fun s o => (s.1, s.2.1, .out o)) (simStart_inr G) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)
    (fun s o => by cases hp : s.2.2 <;> simp [simProt, simOut, simFwd, advOut, hp, SPComp.map])
    (fun _ _ => rfl) (fun _ _ => by simp [simAdv, SPComp.map]) hR

end CatCrypt.Crypto.AKE.X3DHSquare
