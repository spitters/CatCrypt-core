/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCRelay
public import CatCryptCore.Crypto.UCLogPort
public import CatCryptCore.Crypto.UCRealizesKernel

/-!
# Deferral: from a relaying simulator on both ports to a simulator on the adversary port

A simulator that relays the honest port (`MultiHybrid.RelaysHonest`) may update its state on an
honest event, and is then not of the form `(idSim EH OH).tensor A` that `UCRealizes` asks for. Over
a subroutine with a log port (`Sys.withLog`), the deferred simulator `A.defer nupd` on the
adversary port reads the log at the start of each activation, applies the update `nupd` once for
each notice it has not seen (`catchUp`), and continues as the adversary half `A`. The two
worlds are at distance `0`: the kernel from the states of the new world to the states of the
old one is the catch-up on the unseen notices (`deferKernel`, `realizes_zero_of_kernel`).

## Main results

* `MultiHybrid.catchUp`, `MultiHybrid.defer`: the catch-up and the deferred simulator.
* `MultiHybrid.defer_withSub_step`: a step of the deferred simulator is the catch-up followed
  by the step of the adversary half.
* `MultiHybrid.Deferrable`: the data of a deferral for a relaying simulator.
* `MultiHybrid.Deferrable.kernel_step`, `MultiHybrid.Deferrable.inv_step`: the step condition
  of the kernel and the preservation of the invariant `DeferInv`.
* `MultiHybrid.Deferrable.realizes`: the two worlds are at distance `0`.
* `MultiHybrid.Deferrable.ucRealizes`: a realization behind the relaying simulator is a
  `UCRealizes` statement for the system with a log port, with the same bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map PureNF.bind withSub_pureNF)
open scoped ENNReal

/-! ## A simulator that reads the log before it acts -/

namespace MultiHybrid

variable {σ τ EH OH EA OA EA' OA' N : Type}

/-- The update `upd` applied once for each notice of a list, oldest first. -/
noncomputable def catchUp (upd : σ → N → SPComp σ) : σ → List N → SPComp σ
  | s, [] => SPComp.pure s
  | s, n :: l => SPComp.bind (upd s n) fun s' => catchUp upd s' l

/-- The catch-up of an update that never fails never fails. -/
theorem catchUp_noFail {upd : σ → N → SPComp σ} (hupd : ∀ s n, SPComp.NoFail (upd s n))
    (s : σ) (l : List N) : SPComp.NoFail (catchUp upd s l) := by
  induction l generalizing s with
  | nil => exact SPComp.pure_noFail _
  | cons n l ih => exact Assumptions.SPComp.bind_noFail (hupd s n) fun s' => ih s'

/-- The catch-up of an update that neither touches the heap nor fails does neither. -/
theorem catchUp_pureNF {upd : σ → N → SPComp σ} (hupd : ∀ s n, PureNF (upd s n))
    (s : σ) (l : List N) : PureNF (catchUp upd s l) := by
  induction l generalizing s with
  | nil => exact pureNF_pure _
  | cons n l ih => exact (hupd s n).bind fun s' => ih s'

/-- The catch-up on an appended list is the catch-up on the first list, then on the second. -/
theorem catchUp_append (upd : σ → N → SPComp σ) (s : σ) (l₁ l₂ : List N) :
    catchUp upd s (l₁ ++ l₂) = SPComp.bind (catchUp upd s l₁) fun s' => catchUp upd s' l₂ := by
  induction l₁ generalizing s with
  | nil => simp [catchUp, SPComp.pure_bind]
  | cons n l ih => simp [catchUp, SPComp.bind_assoc, ih]

/-- **The deferred simulator.** On an outer event it reads the log of the subroutine, applies
`upd` to each notice beyond the `s.2.1` it has seen, and continues as `A` on the event. It makes
one call more than `A` per activation; `o₀` is the output on the answers that the subroutine
never gives. -/
noncomputable def defer (A : MultiHybrid σ EA OA EA' OA') (upd : σ → N → SPComp σ)
    (hupd : ∀ s n, SPComp.NoFail (upd s n)) (o₀ : OA) :
    MultiHybrid (σ × ℕ × Option EA) EA OA (EA' ⊕ Unit) (OA' ⊕ List N) where
  init := (A.init, 0, none)
  fuel := A.fuel + 1
  start s a := SPComp.pure ((s.1, s.2.1, some a), .inl (.inr ()))
  resume s o := match o with
    | .inl o => SPComp.map (fun r => ((r.1, s.2), Sum.map Sum.inl id r.2)) (A.resume s.1 o)
    | .inr l => match s.2.2 with
      | some a => SPComp.bind (catchUp upd s.1 (l.drop s.2.1)) fun s' =>
          SPComp.map (fun r => ((r.1, l.length, none), Sum.map Sum.inl id r.2)) (A.start s' a)
      | none => SPComp.pure (s, .inr o₀)
  finish s o := match o with
    | .inr _ => SPComp.pure (s, o₀)
    | .inl o => SPComp.map (fun r => ((r.1, s.2), r.2)) (A.finish s.1 o)
  start_noFail _ _ := SPComp.pure_noFail _
  resume_noFail s o := by
    obtain ⟨s₁, n, pa⟩ := s
    rcases o with o | l
    · exact Assumptions.SPComp.bind_noFail (A.resume_noFail _ _) fun _ => SPComp.pure_noFail _
    · cases pa with
      | none => exact SPComp.pure_noFail _
      | some a =>
        exact Assumptions.SPComp.bind_noFail (catchUp_noFail hupd _ _) fun _ =>
          Assumptions.SPComp.bind_noFail (A.start_noFail _ _) fun _ => SPComp.pure_noFail _
  finish_noFail s o := by
    rcases o with o | l
    · exact Assumptions.SPComp.bind_noFail (A.finish_noFail _ _) fun _ => SPComp.pure_noFail _
    · exact SPComp.pure_noFail _

section DeferStep

variable (A : MultiHybrid σ EA OA EA' OA') (upd : σ → N → SPComp σ)
  (hupd : ∀ s n, SPComp.NoFail (upd s n)) (o₀ : OA) (FA : Sys τ EA' OA') (log : τ → List N)
  (init : τ)

/-- Unfolding lemma of `defer`: the fuel. -/
theorem defer_fuel : (A.defer upd hupd o₀).fuel = A.fuel + 1 := rfl

/-- Unfolding lemma of `defer`: the start reads the log. -/
theorem defer_start (s : σ × ℕ × Option EA) (a : EA) :
    (A.defer upd hupd o₀).start s a = SPComp.pure ((s.1, s.2.1, some a), .inl (.inr ())) := rfl

/-- Unfolding lemma of `defer`: on the log, the catch-up and the start of `A`. -/
theorem defer_resume_log (s : σ) (m : ℕ) (a : EA) (l : List N) :
    (A.defer upd hupd o₀).resume (s, m, some a) (.inr l) =
      SPComp.bind (catchUp upd s (l.drop m)) fun s' =>
        SPComp.map (fun r => ((r.1, l.length, none), Sum.map Sum.inl id r.2)) (A.start s' a) :=
  rfl

/-- Unfolding lemma of `defer`: an answer of the subroutine of `A` resumes `A`. -/
theorem defer_resume_inl (s : σ × ℕ × Option EA) (o : OA') :
    (A.defer upd hupd o₀).resume s (.inl o) =
      SPComp.map (fun r => ((r.1, s.2), Sum.map Sum.inl id r.2)) (A.resume s.1 o) := rfl

/-- Unfolding lemma of `defer`: the last answer of the subroutine of `A` finishes `A`. -/
theorem defer_finish_inl (s : σ × ℕ × Option EA) (o : OA') :
    (A.defer upd hupd o₀).finish s (.inl o) =
      SPComp.map (fun r => ((r.1, s.2), r.2)) (A.finish s.1 o) := rfl

/-- After the catch-up, the rest of an activation of the deferred simulator over the subroutine
with a log port is the rest of the activation of `A` over the subroutine. -/
theorem defer_drive : ∀ (k : ℕ) (s : σ) (m : ℕ) (d : EA' ⊕ OA) (t : τ),
    (A.defer upd hupd o₀).drive (Sys.ofPorts FA (Sys.logSys init log)) k (s, m, none)
        (Sum.map Sum.inl id d) t =
      SPComp.map (fun r => ((r.1, m, none), r.2.1, r.2.2)) (A.drive FA k s d t) := by
  intro k
  induction k with
  | zero =>
    rintro s m (g | o) t
    · simp [drive, defer_finish_inl, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · simp [drive, SPComp.map, SPComp.pure_bind]
  | succ k ih =>
    rintro s m (g | o) t
    · simp [drive, defer_resume_inl, ih, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · simp [drive, SPComp.map, SPComp.pure_bind]

/-- **A step of the deferred simulator over a subroutine with a log port**: the catch-up on the
notices beyond the `m` seen, then the step of `A` over the subroutine; all notices are seen
afterwards. -/
theorem defer_withSub_step (s : σ) (m : ℕ) (pa : Option EA) (t : τ) (a : EA) :
    ((A.defer upd hupd o₀).withSub (Sys.ofPorts FA (Sys.logSys init log))).step
        ((s, m, pa), t) a =
      SPComp.bind (catchUp upd s ((log t).drop m)) fun s' =>
        SPComp.map (fun q => (((q.1.1, (log t).length, none), q.1.2), q.2))
          ((A.withSub FA).step (s', t) a) := by
  have hd := defer_drive A upd hupd o₀ FA log init A.fuel
  simp only [SPComp.map] at hd
  simp [withSub, defer_fuel, defer_start, defer_resume_log, Sys.logSys_step, drive, hd,
    SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

variable (FH : Sys τ EH OH)

/-- A step on an honest event of the forwarded honest port beside the deferred simulator, over
the system with a log port, is the step of the honest port. -/
theorem deferWorld_step_inl (u : Unit) (s : σ × ℕ × Option EA) (t : τ) (e : EH) :
    (((idSim EH OH).tensor (A.defer upd hupd o₀)).withSub (Sys.withLog FH FA log)).step
        ((u, s), t) (.inl e) =
      SPComp.map (fun q => (((u, s), q.1), .inl q.2)) (FH.step t e) :=
  tensor_idSim_withSub_step_inl _ (Sys.withLog FH FA log) FH (fun _ _ => rfl) u s t e

/-- A step on an adversary event of the forwarded honest port beside the deferred simulator,
over the system with a log port, is the catch-up followed by the step of `A` over the adversary
port. -/
theorem deferWorld_step_inr (u : Unit) (s : σ) (m : ℕ) (pa : Option EA) (t : τ) (a : EA) :
    (((idSim EH OH).tensor (A.defer upd hupd o₀)).withSub (Sys.withLog FH FA log)).step
        ((u, (s, m, pa)), t) (.inr a) =
      SPComp.bind (catchUp upd s ((log t).drop m)) fun s' =>
        SPComp.map (fun q => (((u, (q.1.1, (log t).length, none)), q.1.2), .inr q.2))
          ((A.withSub FA).step (s', t) a) := by
  rw [tensor_idSim_withSub_step_inr _ (Sys.withLog FH FA log)
    (Sys.ofPorts FA (Sys.logSys FH.init log)) (fun _ _ => rfl), defer_withSub_step]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

end DeferStep

/-! ## The deferral of the honest updates of a relaying simulator -/

/-- **The data of a deferral.** The simulator `S` on both ports relays the honest port with the
update `upd`; `A` is its adversary half; the honest port `FH` of the subroutine is
deterministic and extends the log by the notices `new`, on which the catch-up with the update
`nupd` is the update `upd`, up to `fwd`; `Agree s t` relates the states of the simulator and
of the subroutine for which this holds, and the adversary steps keep it and keep the log. -/
structure Deferrable (S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA'))
    (upd : σ → EH → SPComp σ) (fwd : σ → σ) (A : MultiHybrid σ EA OA EA' OA')
    (FH : Sys τ EH OH) (FA : Sys τ EA' OA') (nupd : σ → N → SPComp σ) (log : τ → List N)
    (Agree : σ → τ → Prop) : Prop where
  /-- `S` relays the honest port unchanged, with the update `upd`. -/
  relays : S.RelaysHonest id upd fwd
  /-- On an adversary event, `S` from a forwarding state steps as `A` over the adversary
  port. -/
  adv_step : ∀ s t a, (S.withSub (Sys.ofPorts FH FA)).step (fwd s, t) (.inr a) =
    SPComp.map (fun q => ((fwd q.1.1, q.1.2), .inr q.2)) ((A.withSub FA).step (s, t) a)
  /-- A step of `A` over the adversary port keeps the agreement and the log. -/
  adv_inv : ∀ s t a q, Agree s t → IsOutcome ((A.withSub FA).step (s, t) a) q →
    Agree q.1.1 q.1.2 ∧ log q.1.2 = log t
  /-- A step of the honest port is deterministic and appends the notices `new` to the log; from
  agreeing states, the update of `S` is the catch-up on `new`, which keeps the agreement. -/
  hon_step : ∀ t e, ∃ (t' : τ) (o : OH) (new : List N), FH.step t e = SPComp.pure (t', o) ∧
    log t' = log t ++ new ∧ ∀ s, Agree s t →
      SPComp.map fwd (upd (fwd s) e) = SPComp.map fwd (catchUp nupd s new) ∧
      ∀ s', IsOutcome (catchUp nupd s new) s' → Agree s' t'
  /-- The initial state of `A` is the initial state of `S`, up to `fwd`. -/
  init_fwd : fwd A.init = S.init
  /-- The log is empty initially. -/
  init_log : log FH.init = []
  /-- The initial states agree. -/
  init_agree : Agree A.init FH.init

/-- **The kernel of the deferral**: the state of the simulator on both ports, given the state
of the deferred simulator and of the subroutine, is the catch-up on the notices not yet seen. -/
noncomputable def deferKernel (fwd : σ → σ) (nupd : σ → N → SPComp σ) (log : τ → List N)
    (p : (Unit × (σ × ℕ × Option EA)) × τ) : SPComp (σ × τ) :=
  SPComp.map (fun s' => (fwd s', p.2)) (catchUp nupd p.1.2.1 ((log p.2).drop p.1.2.2.1))

/-- **The invariant of the deferral**: the simulator has seen at most the notices of the log,
and every outcome of the catch-up agrees with the state of the subroutine. -/
def DeferInv (nupd : σ → N → SPComp σ) (log : τ → List N) (Agree : σ → τ → Prop)
    (p : (Unit × (σ × ℕ × Option EA)) × τ) : Prop :=
  p.1.2.2.1 ≤ (log p.2).length ∧
    ∀ s', IsOutcome (catchUp nupd p.1.2.1 ((log p.2).drop p.1.2.2.1)) s' → Agree s' p.2

section Deferral

variable {S : MultiHybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA')}
  {upd : σ → EH → SPComp σ} {fwd : σ → σ} {A : MultiHybrid σ EA OA EA' OA'}
  {FH : Sys τ EH OH} {FA : Sys τ EA' OA'} {nupd : σ → N → SPComp σ} {log : τ → List N}
  {Agree : σ → τ → Prop}

/-- **The step condition of the kernel of the deferral.** On an honest event the log grows by
the notices on which the later catch-up is the update of `S`; on an adversary event the deferred
simulator catches up and then steps as `S`, and no notice is left unseen. -/
theorem Deferrable.kernel_step (h : Deferrable S upd fwd A FH FA nupd log Agree)
    (hn : ∀ s n, SPComp.NoFail (nupd s n)) (o₀ : OA)
    (p : (Unit × (σ × ℕ × Option EA)) × τ) (e : EH ⊕ EA) (hp : DeferInv nupd log Agree p) :
    SPComp.bind (deferKernel fwd nupd log p) (fun u =>
        (S.withSub (Sys.ofPorts FH FA)).step u e) =
      SPComp.bind ((((idSim EH OH).tensor (A.defer nupd hn o₀)).withSub
        (Sys.withLog FH FA log)).step p e) fun x =>
          SPComp.map (fun u => (u, x.2)) (deferKernel fwd nupd log x.1) := by
  obtain ⟨⟨u, s, m, pa⟩, t⟩ := p
  obtain ⟨hm, hag⟩ := hp
  dsimp only at hm hag
  rcases e with e | a
  · obtain ⟨t', o, new, hF, hlog, hrest⟩ := h.hon_step t e
    have hdrop : (log t').drop m = (log t).drop m ++ new := by
      rw [hlog, List.drop_append_of_le_length hm]
    rw [deferWorld_step_inl, hF]
    simp only [deferKernel, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, hdrop,
      catchUp_append]
    refine bind_congr_isOutcome fun s' hs' => ?_
    rw [h.relays.withSub_step_inl _ FH (fun _ _ => rfl), id, hF]
    have h1 := congrArg (SPComp.map fun x => ((x, t'), (Sum.inl o : OH ⊕ OA)))
      (hrest s' (hag s' hs')).1
    simpa only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] using h1
  · rw [deferWorld_step_inr]
    simp only [deferKernel, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine bind_congr_isOutcome fun s' hs' => ?_
    rw [h.adv_step]
    simp only [SPComp.map]
    refine bind_congr_isOutcome fun q hq => ?_
    obtain ⟨-, hl⟩ := h.adv_inv s' t a q (hag s' hs') hq
    simp [hl, catchUp, SPComp.pure_bind]

/-- The steps of the forwarded honest port beside the deferred simulator keep the invariant of
the deferral. -/
theorem Deferrable.inv_step (h : Deferrable S upd fwd A FH FA nupd log Agree)
    (hn : ∀ s n, SPComp.NoFail (nupd s n)) (o₀ : OA)
    (p : (Unit × (σ × ℕ × Option EA)) × τ) (e : EH ⊕ EA) (hp : DeferInv nupd log Agree p)
    (x : ((Unit × (σ × ℕ × Option EA)) × τ) × (OH ⊕ OA))
    (hx : IsOutcome ((((idSim EH OH).tensor (A.defer nupd hn o₀)).withSub
      (Sys.withLog FH FA log)).step p e) x) : DeferInv nupd log Agree x.1 := by
  obtain ⟨⟨u, s, m, pa⟩, t⟩ := p
  obtain ⟨hm, hag⟩ := hp
  dsimp only at hm hag
  rcases e with e | a
  · obtain ⟨t', o, new, hF, hlog, hrest⟩ := h.hon_step t e
    rw [deferWorld_step_inl, hF] at hx
    obtain ⟨y, hy, rfl⟩ := isOutcome_map_iff.mp hx
    obtain rfl := isOutcome_pure hy
    refine ⟨?_, fun s' hs' => ?_⟩
    · change m ≤ (log t').length
      rw [hlog, List.length_append]
      omega
    · change IsOutcome (catchUp nupd s ((log t').drop m)) s' at hs'
      rw [hlog, List.drop_append_of_le_length hm, catchUp_append] at hs'
      obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hs'
      exact (hrest s₁ (hag s₁ h₁)).2 s' h₂
  · rw [deferWorld_step_inr] at hx
    obtain ⟨s₁, h₁, h₂⟩ := isOutcome_bind hx
    obtain ⟨q, hq, rfl⟩ := isOutcome_map_iff.mp h₂
    obtain ⟨hA, hl⟩ := h.adv_inv s₁ t a q (hag s₁ h₁) hq
    refine ⟨?_, fun s' hs' => ?_⟩
    · change (log t).length ≤ (log q.1.2).length
      rw [hl]
    · change IsOutcome (catchUp nupd q.1.1 ((log q.1.2).drop (log t).length)) s' at hs'
      rw [hl, List.drop_length] at hs'
      obtain rfl := isOutcome_pure hs'
      exact hA

/-- **The deferral.** A relaying simulator `S` on both ports over a subroutine, and the
forwarded honest port beside the deferred adversary half of `S` over the subroutine with a log
port, are at distance `0`: the update of the simulator on an honest event moves to the next
adversary activation. -/
theorem Deferrable.realizes (h : Deferrable S upd fwd A FH FA nupd log Agree)
    (hnupd : ∀ s n, PureNF (nupd s n)) (hFA : ∀ t g, PureNF (FA.step t g))
    (hAs : ∀ s a, PureNF (A.start s a)) (hAr : ∀ s o, PureNF (A.resume s o))
    (hAf : ∀ s o, PureNF (A.finish s o))
    (hS : ∀ u e, PureNF ((S.withSub (Sys.ofPorts FH FA)).step u e)) (o₀ : OA) :
    Realizes (S.withSub (Sys.ofPorts FH FA))
      (((idSim EH OH).tensor (A.defer nupd (fun s n => (hnupd s n).2) o₀)).withSub
        (Sys.withLog FH FA log)) (fun _ _ => 0) := by
  refine fun ζ => (realizes_zero_of_kernel _ _ (deferKernel fwd nupd log)
    (DeferInv nupd log Agree) (fun p => (catchUp_pureNF hnupd _ _).map _) ?_ hS ?_ ?_
    (h.kernel_step _ o₀) (h.inv_step _ o₀) ζ).symm
  · rintro ⟨⟨u, s, m, pa⟩, t⟩ (e | a)
    · obtain ⟨t', o, new, hF, -⟩ := h.hon_step t e
      rw [deferWorld_step_inl, hF]
      exact (pureNF_pure _).map _
    · rw [deferWorld_step_inr]
      exact (catchUp_pureNF hnupd _ _).bind fun s' =>
        (withSub_pureNF A FA hFA hAs hAr hAf _ _).map _
  · change SPComp.map (fun s' => (fwd s', FH.init))
      (catchUp nupd A.init ((log FH.init).drop 0)) = SPComp.pure (S.init, FH.init)
    rw [h.init_log]
    simp [catchUp, SPComp.map, SPComp.pure_bind, h.init_fwd]
  · refine ⟨Nat.zero_le _, fun s' hs' => ?_⟩
    change IsOutcome (catchUp nupd A.init ((log FH.init).drop 0)) s' at hs'
    rw [h.init_log] at hs'
    obtain rfl := isOutcome_pure hs'
    exact h.init_agree

/-- **A realization behind a relaying simulator on both ports is a realization of the system
with a log port behind the deferred simulator on the adversary port** (composition lemma), with
the same bound. -/
theorem Deferrable.ucRealizes (h : Deferrable S upd fwd A FH FA nupd log Agree)
    (hnupd : ∀ s n, PureNF (nupd s n)) (hFA : ∀ t g, PureNF (FA.step t g))
    (hAs : ∀ s a, PureNF (A.start s a)) (hAr : ∀ s o, PureNF (A.resume s o))
    (hAf : ∀ s o, PureNF (A.finish s o))
    (hS : ∀ u e, PureNF ((S.withSub (Sys.ofPorts FH FA)).step u e)) (o₀ : OA)
    (VH : PubView EH OH) {υ : Type} {R : Sys υ (EH ⊕ EA) (OH ⊕ OA)}
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (hR : Realizes R (S.withSub (Sys.ofPorts FH FA)) b) :
    UCRealizes VH R (Sys.withLog FH FA log) (A.defer nupd (fun s n => (hnupd s n).2) o₀)
      (A.defer nupd (fun s n => (hnupd s n).2) o₀).opaque_eqView b := by
  refine ⟨Sys.withLog_isPure log (fun t e => ?_) (fun t e => (hFA t e).1), fun ζ =>
    ((hR ζ).triangle (h.realizes hnupd hFA hAs hAr hAf hS o₀ ζ)).mono fun _ => by simp⟩
  obtain ⟨t', o, new, hF, -⟩ := h.hon_step t e
  rw [hF]
  exact SPComp.pure_isPure _

end Deferral

end MultiHybrid

end CatCrypt.Crypto.UCTransparent
