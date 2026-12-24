/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Multiparty
public import CatCryptCore.Crypto.Choreography.Session.ProjectionConsistency

/-!
# Asynchronous (buffered) multiparty session model

`Multiparty.lean` gives the *synchronous* multiparty step relation `GStep`: a
send and its matching receive happen atomically, in one step. Real choreographic
message passing is *asynchronous*: a party's `send` deposits the payload into a
per-pair FIFO channel and returns immediately; the counterparty consumes it from
the head of that channel at some later point. This file supplies that buffered
model and connects it back to the synchronous one.

* `Buf P V := P → P → List V` is the family of directed per-pair FIFO channels;
  `pushBuf`/`popBuf` are the enqueue/dequeue operations at the tail/head.
* `AConfig P V` pairs a protocol assignment with a buffer.
* `AStep` is one asynchronous step: `asend` fires a party's `send` and enqueues
  the payload; `arecv` fires a party's `recv` against the head of the matching
  channel. The two are now *independent* transitions.
* `AAllDone`/`AProgress`/`AConsistent` and `aconsistent_of_invariant` mirror the
  synchronous vocabulary, now demanding that every channel is drained.
* `gstep_to_astar` is **the embedding**: one synchronous `GStep` is realised by
  an `asend` immediately followed by the matching `arecv`, with the buffer
  returning to empty. `gstar_to_astar` lifts it to whole runs, and
  `projFamily_linear_areaches` transports the synchronous realisability result
  for the `Linear` fragment into the asynchronous model.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008 —
  the per-pair FIFO channel semantics formalised here.
* Hinrichsen, Jacobs, Krebbers. *Multris.* — the multiparty consistency substrate
  generalised in `Multiparty.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

universe u v

/-! ## Buffers and asynchronous configurations -/

/-- A family of directed per-pair FIFO channels: `Buf s r` is the queue of
in-flight messages from `s` to `r`, head = next to be received. -/
def Buf (P V : Type _) := P → P → List V

variable {P : Type u} {V : Type v} [DecidableEq P]

/-- The empty buffer: every channel is drained. -/
def emptyBuf : Buf P V := fun _ _ => []

/-- An asynchronous configuration: a protocol assignment together with the
current contents of every channel. -/
structure AConfig (P V : Type _) where
  assign : Assign P V
  buf : Buf P V

/-- Enqueue `v` at the tail of the `s → r` channel; other channels unchanged. -/
def pushBuf (b : Buf P V) (s r : P) (v : V) : Buf P V :=
  fun s' r' => if s' = s ∧ r' = r then b s' r' ++ [v] else b s' r'

/-- Dequeue the head of the `s → r` channel; other channels unchanged. -/
def popBuf (b : Buf P V) (s r : P) : Buf P V :=
  fun s' r' => if s' = s ∧ r' = r then (b s' r').tail else b s' r'

/-! ## The asynchronous step relation -/

/-- One asynchronous communication step. `asend`: a party `s` ready to send to
`r` fires immediately, advancing its protocol and enqueueing the payload.
`arecv`: a party `r` ready to receive from `s` consumes the head of the `s → r`
channel, advancing its protocol and dequeuing. The two are independent. -/
inductive AStep : AConfig P V → AConfig P V → Prop where
  | asend {c : AConfig P V} {s r : P} {v : V} {Φ : V → Prop} {ks : V → MProto P V}
      (hs : c.assign s = .send r Φ ks) (hne : s ≠ r) (hΦ : Φ v) :
      AStep c ⟨update c.assign s (ks v), pushBuf c.buf s r v⟩
  | arecv {c : AConfig P V} {s r : P} {v : V} {rest : List V} {Ψ : V → Prop}
      {kr : V → MProto P V}
      (hr : c.assign r = .recv s Ψ kr) (hbuf : c.buf s r = v :: rest) (hΨ : Ψ v) :
      AStep c ⟨update c.assign r (kr v), popBuf c.buf s r⟩

/-- Reflexive-transitive closure of `AStep`. -/
inductive AStepStar : AConfig P V → AConfig P V → Prop where
  | refl (c : AConfig P V) : AStepStar c c
  | step {c c' c'' : AConfig P V} : AStep c c' → AStepStar c' c'' → AStepStar c c''

/-- Reachability by asynchronous steps is transitive. -/
theorem AStepStar.trans {c c' c'' : AConfig P V}
    (h1 : AStepStar c c') (h2 : AStepStar c' c'') : AStepStar c c'' := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-! ## Consistency and the invariant principle -/

/-- Every party has finished *and* every channel is drained. -/
def AAllDone (c : AConfig P V) : Prop := AllDone c.assign ∧ ∀ s r, c.buf s r = []

/-- A configuration makes progress if it is finished or can take a step. -/
def AProgress (c : AConfig P V) : Prop := AAllDone c ∨ ∃ c', AStep c c'

/-- **Asynchronous consistency**: every reachable configuration makes progress —
no reachable deadlock with in-flight or awaited messages. -/
def AConsistent (c : AConfig P V) : Prop := ∀ c', AStepStar c c' → AProgress c'

/-- Any `AStep`-preserved invariant is preserved along every reachable path. -/
theorem ainvariant_reachable {I : AConfig P V → Prop}
    (hpres : ∀ {c c' : AConfig P V}, I c → AStep c c' → I c')
    {c c' : AConfig P V} (hstar : AStepStar c c') : I c → I c' := by
  induction hstar with
  | refl => exact id
  | step hs _ ih => exact fun hI => ih (hpres hI hs)

/-- **Safety via invariant**: to prove asynchronous consistency it suffices to
exhibit an `AStep`-preserved invariant that entails progress. -/
theorem aconsistent_of_invariant {I : AConfig P V → Prop}
    (hpres : ∀ {c c' : AConfig P V}, I c → AStep c c' → I c')
    (hprog : ∀ {c : AConfig P V}, I c → AProgress c)
    {c : AConfig P V} (hI : I c) : AConsistent c :=
  fun _ hstar => hprog (ainvariant_reachable hpres hstar hI)

/-! ## The embedding of the synchronous model -/

/-- **The embedding.** One synchronous `GStep` is realised in the asynchronous
model by an `asend` immediately followed by the matching `arecv`: the sender
enqueues its payload, the receiver dequeues it, and the buffer returns to empty.
-/
theorem gstep_to_astar {Γ Γ' : Assign P V} (h : GStep Γ Γ') :
    AStepStar (⟨Γ, emptyBuf⟩ : AConfig P V) ⟨Γ', emptyBuf⟩ := by
  cases h with
  | comm hs hr hne hΦ hΨ =>
    rename_i s r v Φ Ψ ks kr
    refine AStepStar.step (AStep.asend (c := ⟨Γ, emptyBuf⟩) hs hne hΦ) ?_
    have hbuf_eq :
        popBuf (pushBuf (emptyBuf : Buf P V) s r v) s r = (emptyBuf : Buf P V) := by
      funext s' r'
      by_cases hg : s' = s ∧ r' = r <;> simp [popBuf, pushBuf, emptyBuf, hg]
    have hr' : update Γ s (ks v) r = MProto.recv s Ψ kr := by
      simp only [update]
      rw [ite_eq_right (Ne.symm hne)]
      exact hr
    have hbuf' : (pushBuf (emptyBuf : Buf P V) s r v) s r = v :: [] := by
      simp [pushBuf, emptyBuf]
    have step2 :
        AStep (⟨update Γ s (ks v), pushBuf (emptyBuf : Buf P V) s r v⟩ : AConfig P V)
          ⟨update (update Γ s (ks v)) r (kr v), emptyBuf⟩ := by
      have hstep := AStep.arecv
        (c := (⟨update Γ s (ks v), pushBuf (emptyBuf : Buf P V) s r v⟩ : AConfig P V))
        (rest := []) hr' hbuf' hΨ
      rwa [hbuf_eq] at hstep
    exact AStepStar.step step2 (AStepStar.refl _)

/-- The embedding lifted to whole synchronous runs. -/
theorem gstar_to_astar {Γ Γ' : Assign P V} (h : GStepStar Γ Γ') :
    AStepStar (⟨Γ, emptyBuf⟩ : AConfig P V) ⟨Γ', emptyBuf⟩ := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact (gstep_to_astar hs).trans ih

/-! ## Asynchronous realisability for the linear fragment -/

open CatCrypt.Crypto.Choreography.Atomic

/-- **Asynchronous realisability.** The asynchronous configuration of a `Linear`
choreography (its projected family with all channels empty) reaches an
`AAllDone` configuration: every matched block runs as an `asend`/`arecv` pair and
the run terminates with drained channels. -/
theorem projFamily_linear_areaches {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)]
    (D : Defaults cfg) {Out : Type} (c : ChoreoProg cfg Out) (h : Linear c) :
    ∃ Γf, AStepStar (⟨fun p => projProto D p c, emptyBuf⟩ : AConfig (Party' cfg) cfg.Msg)
        ⟨Γf, emptyBuf⟩ ∧ AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' cfg) cfg.Msg) := by
  obtain ⟨Γf, hstar, hdone⟩ := projFamily_linear_reaches D c h
  exact ⟨Γf, gstar_to_astar hstar, hdone, fun _ _ => rfl⟩

end CatCrypt.Crypto.Choreography.Session
