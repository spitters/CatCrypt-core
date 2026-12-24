/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Async
public import CatCryptCore.Crypto.Choreography.Session.Examples.SingleMessage
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

/-!
# Deadlock-freedom for the asynchronous session model

`Async.lean` supplies the buffered multiparty step relation `AStep` together
with `AConsistent` — every reachable asynchronous configuration makes progress.
This file makes the *deadlock-freedom* reading of that predicate explicit and
exhibits a concrete asynchronous-consistent session.

* `AStuck c` is the buffered deadlock: `c` is neither finished nor able to step.
* `astuck_no_enabled_send` / `astuck_no_enabled_recv` characterise a stuck
  configuration: no party has an enabled send (a real counterparty and a
  satisfiable payload) and no party has an enabled receive (a matching buffered
  head satisfying its predicate). These are the two ways `AStep` can fire, ruled
  out at a stuck configuration.
* `AConsistent.deadlock_free` is the bridge: a consistent configuration reaches
  no deadlock, mirroring the synchronous `Consistent.deadlock_free`.
* `async_single_message_consistent` is a concrete floor: the two-party
  single-message session `0 → 1`, run asynchronously (sender enqueues, receiver
  later dequeues), is `AConsistent`. Its invariant enumerates the three
  reachable configurations — initial, message-in-flight, drained-and-finished.

## Scope

This file provides the deadlock-freedom **infrastructure** (the stuck-config
characterisation plus the `AConsistent ⟹ no reachable deadlock` bridge) and one
concrete asynchronous-consistent session. The general theorem
`well-projected / LinearL ⟹ AConsistent` — which requires the multiparty
FIFO / sequence-number invariant that links every `recv`-head to a matching
`send`-head or an already-buffered message (the multiparty analogue of the
binary channel-consistency invariant in
`Bridges/IrisBridge/SessionChannel.lean`) — is the remaining open theorem. The
synchronous embedding `gstar_to_astar` already transports the *synchronous*
`Linear`-fragment realisability into the asynchronous model
(`projFamily_linear_areaches`); what is open is asynchronous consistency for
schedules that are **not** send-immediately-followed-by-receive, i.e. genuine
message reordering across independent channels.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

universe u v

variable {P : Type u} {V : Type v} [DecidableEq P]

/-! ## The buffered deadlock and its characterisation -/

/-- A buffered **deadlock**: the configuration is neither finished nor able to
take any asynchronous step. The asynchronous analogue of `Deadlocked`. -/
def AStuck (c : AConfig P V) : Prop := ¬ AAllDone c ∧ ∀ c', ¬ AStep c c'

/-- A finished asynchronous configuration cannot step: every party is `done`, so
neither an `asend` nor an `arecv` premise can be met. -/
theorem AAllDone.no_step {c c' : AConfig P V} (h : AAllDone c) : ¬ AStep c c' := by
  have hd : ∀ p, c.assign p = MProto.done := h.1
  intro hstep
  cases hstep with
  | asend hs _ _ => rw [hd] at hs; simp at hs
  | arecv hr _ _ => rw [hd] at hr; simp at hr

/-- **No enabled send at a stuck configuration.** If `c` is stuck and party `s`
is poised to send to `r`, then either the target is itself (`s = r`, which
`asend` forbids) or the payload predicate is unsatisfiable — otherwise `asend`
would fire. This is the convenient contrapositive of "an enabled send steps". -/
theorem astuck_no_enabled_send {c : AConfig P V} (h : AStuck c) {s r : P}
    {Φ : V → Prop} {ks : V → MProto P V} (hs : c.assign s = .send r Φ ks) :
    s = r ∨ ¬ ∃ v, Φ v := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨hne, v, hΦ⟩ := hcon
  exact h.2 _ (AStep.asend hs hne hΦ)

/-- **No enabled receive at a stuck configuration.** If `c` is stuck and party
`r` is poised to receive from `s`, then no buffered head of the `s → r` channel
satisfies the receive predicate — otherwise `arecv` would fire. Equivalently the
channel is empty or its head fails `Ψ`. -/
theorem astuck_no_enabled_recv {c : AConfig P V} (h : AStuck c) {s r : P}
    {Ψ : V → Prop} {kr : V → MProto P V} (hr : c.assign r = .recv s Ψ kr) :
    ∀ v rest, c.buf s r = v :: rest → ¬ Ψ v := by
  intro v rest hbuf hΨ
  exact h.2 _ (AStep.arecv hr hbuf hΨ)

/-- **Deadlock-freedom.** A consistent asynchronous configuration never reaches a
stuck configuration: progress at the reachable state contradicts stuckness. The
asynchronous analogue of `Consistent.deadlock_free`. -/
theorem AConsistent.deadlock_free {c c' : AConfig P V} (h : AConsistent c)
    (hs : AStepStar c c') : ¬ AStuck c' := by
  rintro ⟨hnd, hstuck⟩
  rcases h c' hs with hd | ⟨c'', hstep⟩
  · exact hnd hd
  · exact hstuck c'' hstep

/-! ## A concrete asynchronous-consistent session

Two parties over `Fin 2`, one `Unit` message `0 → 1`, reusing the synchronous
`Γ0`/`Γdone` shape from `Examples/SingleMessage.lean`. Asynchronously the run
has three reachable configurations:

* `ACinit = ⟨Γ0, emptyBuf⟩` — party `0` poised to send, channels empty;
* `ACmid` — party `0` finished, the payload buffered on the `0 → 1` channel,
  party `1` still poised to receive;
* the drained finished configuration — every party `done`, every channel empty.
-/

/-- Initial asynchronous configuration: the synchronous `Γ0`, empty channels. -/
abbrev ACinit : AConfig (Fin 2) Unit := ⟨Γ0, emptyBuf⟩

/-- Message-in-flight configuration: party `0` has fired its `asend` (now
`done`), the payload sits at the head of the `0 → 1` channel, party `1` is still
poised to receive. -/
abbrev ACmid : AConfig (Fin 2) Unit :=
  ⟨update Γ0 (0 : Fin 2) MProto.done, pushBuf emptyBuf (0 : Fin 2) 1 ()⟩

/-- The initial assignment gives party `0` a single send to party `1`. -/
private theorem Γ0_zero :
    Γ0 (0 : Fin 2) = MProto.send 1 (fun _ => True) (fun _ => MProto.done) := by
  simp [Γ0]

/-- The initial assignment gives party `1` a single receive from party `0`. -/
private theorem Γ0_one :
    Γ0 (1 : Fin 2) = MProto.recv 0 (fun _ => True) (fun _ => MProto.done) := by
  simp [Γ0]

/-- The three-state reachable invariant for the asynchronous single-message
session. -/
def AInv (c : AConfig (Fin 2) Unit) : Prop :=
  c = ACinit ∨ c = ACmid ∨ AAllDone c

/-- **The asynchronous two-party single-message session is consistent.** Every
reachable configuration makes progress: from `ACinit` the sender's `asend`
fires, from `ACmid` the receiver's `arecv` drains the channel, and the finished
configuration is `AAllDone`. Proved via `aconsistent_of_invariant` with the
three-state reachable invariant `AInv`. -/
theorem async_single_message_consistent : AConsistent ACinit := by
  refine aconsistent_of_invariant (I := AInv) ?_ ?_ (Or.inl rfl)
  · -- preservation
    rintro Δ Δ' (rfl | rfl | hdone) hstep
    · -- Δ = ACinit: the only step is the sender's `asend`, landing in `ACmid`.
      right; left
      cases hstep with
      | asend hs hne hΦ =>
        rename_i s r v Φ ks
        have hs0 : s = 0 := by
          rcases eq_or_ne s 0 with h | h
          · exact h
          · exfalso; simp [Γ0, h] at hs
        subst hs0
        have hval : ACinit.assign (0 : Fin 2)
            = MProto.send 1 (fun _ => True) (fun _ => MProto.done) := Γ0_zero
        rw [hval] at hs
        obtain ⟨hr1, _, hks⟩ := MProto.send.inj hs
        subst hr1; subst hks
        rfl
      | arecv hr hbuf hΨ =>
        rename_i s r v rest Ψ kr
        simp [emptyBuf] at hbuf
    · -- Δ = ACmid: the only step is the receiver's `arecv`, landing finished.
      right; right
      cases hstep with
      | asend hs hne hΦ =>
        rename_i s r v Φ ks
        exfalso
        fin_cases s <;> simp [update, Γ0] at hs
      | arecv hr hbuf hΨ =>
        rename_i s r v rest Ψ kr
        have hr1 : r = 1 := by
          rcases eq_or_ne r 0 with h | h
          · exfalso; subst h; simp [update] at hr
          · omega
        subst hr1
        have hrec : ACmid.assign (1 : Fin 2)
            = MProto.recv 0 (fun _ => True) (fun _ => MProto.done) := by
          simp [update, Γ0]
        rw [hrec] at hr
        obtain ⟨hs0, _, hkr⟩ := MProto.recv.inj hr
        subst hs0; subst hkr
        refine ⟨?_, ?_⟩
        · intro p
          fin_cases p <;> simp [update]
        · intro s' r'
          by_cases hg : s' = (0 : Fin 2) ∧ r' = 1 <;>
            simp [popBuf, pushBuf, emptyBuf, hg]
    · exact absurd hstep hdone.no_step
  · -- progress
    rintro Δ (rfl | rfl | hdone)
    · -- ACinit: the sender can `asend`.
      exact Or.inr ⟨_, AStep.asend (c := ACinit) (s := 0) (r := 1) (v := ())
        (Φ := fun _ => True) (ks := fun _ => MProto.done)
        Γ0_zero (by decide) trivial⟩
    · -- ACmid: the receiver can `arecv`.
      refine Or.inr ⟨_, AStep.arecv (c := ACmid) (s := 0) (r := 1) (v := ())
        (rest := []) (Ψ := fun _ => True) (kr := fun _ => MProto.done)
        ?_ ?_ trivial⟩
      · simp [update, Γ0]
      · simp [pushBuf, emptyBuf]
    · exact Or.inl hdone

end CatCrypt.Crypto.Choreography.Session
