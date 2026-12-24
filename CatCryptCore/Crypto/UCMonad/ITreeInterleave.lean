/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SUCNetwork
public import CatCryptCore.Crypto.UCMonad.ITreeN

/-!
# Interleaving of bounded party trees under a scheduler

A network of parties, each a bounded interaction tree over a monad `T` whose events are the
sending of a message, the receipt of a message and external events, runs under a scheduler as one
bounded tree `interleave N c` over `T`. The internal events (send and receive) are resolved by a
first-in-first-out router held in the configuration; the external events of the running party stay
visible events of the interleaved tree.

## Design

* **Scheduler.** The scheduler is a finite list of picks held in the configuration: `start p`
  activates party `p`, `deliver s r` hands the oldest message of the channel from `s` to `r`
  to its receiver. The scheduler is consulted only when no party runs, that is when the running
  party has finished or blocks at a receipt. An activation is atomic: no other party runs between
  the nodes of one activation. This is the activation discipline of the SUC network `sucSys`
  (Canetti, Cohen, Lindell), where an activation of a party runs until it returns; a scheduler
  that could switch parties at every node would produce interleavings of the effects of `T`
  that no schedule of `sucSys` produces when `T` does not commute.
* **Receipt.** A receipt answers any delivered message with its sender. A delivery activates its
  receiver, as the delivery of `sucSys` does: a party waiting at a receipt resumes with the
  message; a party not yet activated starts, and the message answers its first receipt (it is
  pending, `Cfg.pend`, until then). A party that has finished or is running gets no message, and
  the delivery removes the message from the router; this is the choice of `treeParty`, the SUC
  party of a tree, which `sucSys` activates with the message.
* **Depth.** Each level of the interleaved tree runs one node of the running party or one pick.
  A configuration has the bound `Cfg.bound`: the depths of its parties plus one each, and the
  length of the schedule. For `|P|` parties of depth `n` and a schedule of length `k` this is
  `|P| * (n + 1) + k`; beyond the bound, more fuel does not change the run
  (`flattenAll_interleave_stable`).

## Main results

* Laws: the unfolding lemmas `interleave_zero`, `interleave_run_zero`, `interleave_run`,
  `interleave_pick`, `interleave_nil`, and their flattened forms at a node of each kind
  (`flattenAll_runNode_done`, `flattenAll_runNode_tau`, `flattenAll_runNode_send`,
  `flattenAll_runNode_recv`, `flattenAll_runNode_ext`). A pick without effect can be dropped
  (`flattenAll_interleave_noop`); beyond the bound the run does not depend on the fuel
  (`flattenAll_interleave_stable`). The run does depend on the schedule: the example below
  completes under one schedule and leaves both parties waiting under another.
* Interchange with `flattenAll` (equality): handling the external events after the interleaving
  is handling them inside each party first (`flattenAll_interleave_handleExt`). It holds as an
  equality because `handleExt` runs the handler in the level of the event, so the effect of the
  handler takes the place of the visible event in the same order of effects. The internal events
  have no such law: handling them by a router handler party by party, one party tree after the
  other, is not the interleaving. The example `seqRun_fails` with `interleave_completes` shows a
  network that completes under a schedule and fails under each sequential handler run.
* Relation to `sucSys` (equality of runs): one activation of the interleaved tree is
  `runToBlock` of the active party (`run_activation`); a pick is a step of the SUC network of the
  tree parties `treeParty` (`run_pick`); the run of the interleaved tree is the run of the
  translated schedule in that network (`run_eq_runList`), from the initial state with fuel at least
  `|P| * (n + 1) + |σ|` (`flattenAll_interleave_init_eq_sucSys`).
-/

@[expose] public section

set_option autoImplicit false

namespace UCMonad.ITreeInterleave

open UCMonad.ITreeNUC (EventSig emptyEvSig)
open UCMonad.ITreeGNUC
open CatCrypt.Crypto.Choreography.SUC

/-! ## Flattening through steps of the base monad -/

section Flatten

variable {T : Type → Type} [Monad T] [LawfulMonad T] {Ev : EventSig} {α β : Type}

/-- Flattening a tree that starts with a step `m` of the base monad runs `m` first. -/
private theorem flattenAll_bindBase (handler : ∀ e : Ev.Event, T (Ev.Resp e)) :
    ∀ (n : ℕ) (m : T β) (k : β → T (ITreeGNStep T n Ev α)),
      ITreeGN.flattenAll handler (n + 1) (m >>= k : T (ITreeGNStep T n Ev α)) =
        m >>= fun b => ITreeGN.flattenAll handler (n + 1) (k b) := by
  intro n
  induction n with
  | zero => intro m k; exact bind_assoc m k _
  | succ n ih =>
    intro m k
    change ITreeGN.flattenAll handler (n + 1) (ITreeGN.flatten handler (n + 1) _) = _
    rw [show ITreeGN.flatten handler (n + 1) (m >>= k : T (ITreeGNStep T (n + 1) Ev α)) =
      (m >>= fun b => ITreeGN.flatten handler (n + 1) (k b) : T (ITreeGNStep T n Ev α)) from
        bind_assoc _ _ _]
    exact ih m _

/-- Flattening a visible event runs its handler. -/
private theorem flattenAll_visG (handler : ∀ e : Ev.Event, T (Ev.Resp e)) (n : ℕ)
    (e : Ev.Event) (k : Ev.Resp e → ITreeGN T n Ev α) :
    ITreeGN.flattenAll handler (n + 1) (ITreeGN.vis n e k) =
      handler e >>= fun r => ITreeGN.flattenAll handler n (k r) := by
  cases n with
  | zero => exact pure_bind _ _
  | succ n =>
    change ITreeGN.flattenAll handler (n + 1) (ITreeGN.flatten handler (n + 1) _) = _
    rw [show ITreeGN.flatten handler (n + 1) (ITreeGN.vis (n + 1) e k) =
      (handler e >>= k : T (ITreeGNStep T n Ev α)) from pure_bind _ _]
    exact flattenAll_bindBase handler n (handler e) k

/-- Flattening a silent step continues with its subtree. -/
theorem flattenAll_yieldG (handler : ∀ e : Ev.Event, T (Ev.Resp e)) (n : ℕ)
    (k : ITreeGN T n Ev α) :
    ITreeGN.flattenAll handler (n + 1) (ITreeGN.yield n k) = ITreeGN.flattenAll handler n k := by
  cases n with
  | zero => exact pure_bind _ _
  | succ n =>
    change ITreeGN.flattenAll handler (n + 1) (ITreeGN.flatten handler (n + 1) _) = _
    rw [show ITreeGN.flatten handler (n + 1) (ITreeGN.yield (n + 1) k) = k from pure_bind _ _]

end Flatten

/-! ## Party trees and configurations -/

/-- The events of a party tree: the sending of `m` to `r`, the receipt of a message, and an
external event of `E`. -/
inductive ChanEv (P Msg : Type) (E : EventSig) : Type where
  /-- Send `m` to `r`. -/
  | send (r : P) (m : Msg)
  /-- Receive a message with its sender. -/
  | recv
  /-- An external event. -/
  | ext (e : E.Event)

/-- The responses to the events of a party tree. -/
abbrev ChanEv.Resp {P Msg : Type} {E : EventSig} : ChanEv P Msg E → Type
  | .send _ _ => Unit
  | .recv => P × Msg
  | .ext e => E.Resp e

/-- The event signature of a party tree. -/
abbrev chanSig (P Msg : Type) (E : EventSig) : EventSig := ⟨ChanEv P Msg E, ChanEv.Resp⟩

variable {T : Type → Type} [Monad T] {P Msg : Type} {E : EventSig} {α : Type}

/-- The state of a party: a tree not yet activated, a continuation waiting at a receipt, running
(its tree is the running tree of the configuration), or finished with a result. -/
inductive Proc (T : Type → Type) [Monad T] (P Msg : Type) (E : EventSig) (α : Type) : Type where
  /-- A tree not yet activated. -/
  | fresh (d : ℕ) (t : ITreeGN T d (chanSig P Msg E) α)
  /-- Waiting at a receipt. -/
  | blocked (d : ℕ) (k : P × Msg → ITreeGN T d (chanSig P Msg E) α)
  /-- Running. -/
  | busy
  /-- Finished with a result. -/
  | done (a : α)

/-- The result of a finished party. -/
def Proc.result : Proc T P Msg E α → Option α
  | .done a => some a
  | _ => none

/-- The weight of a party state: its depth plus one for a tree or a continuation. -/
def Proc.weight : Proc T P Msg E α → ℕ
  | .fresh d _ => d + 1
  | .blocked d _ => d + 1
  | _ => 0

/-- A pick of the scheduler: the activation of a party, or the delivery of the oldest message of
the channel from `s` to `r`. -/
inductive Pick (P : Type) : Type where
  /-- Activate party `p`. -/
  | start (p : P)
  /-- Deliver the oldest message from `s` to `r`. -/
  | deliver (s r : P)


/-- A configuration of the network: the party states, the router buffer (first in, first out by
channel), the running party with its tree, and the remaining schedule. -/
structure Cfg (T : Type → Type) [Monad T] (P Msg : Type) (E : EventSig) (α : Type) where
  /-- The party states. -/
  st : P → Proc T P Msg E α
  /-- The router buffer. -/
  held : P × P → List (P × P × Msg)
  /-- The running party and its tree. -/
  cur : Option (P × Σ d, ITreeGN T d (chanSig P Msg E) α)
  /-- The message that activated the running party before its first receipt, answered at that
  receipt. -/
  pend : Option (P × Msg)
  /-- The remaining schedule. -/
  sched : List (Pick P)

variable [DecidableEq P]

/-- The event of the SUC network of a pick, at the first-in-first-out buffer of the channels. -/
def Pick.toNEv {Msg : Type} : Pick P → NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K
  | .start p => .input p ()
  | .deliver s r => .deliver ((s, r) : P × P)

namespace Cfg

/-- The results of the finished parties. -/
def results (c : Cfg T P Msg E α) : P → Option α := fun p => (c.st p).result

/-- The running party `p` stops in the state `s`. -/
def finish (c : Cfg T P Msg E α) (p : P) (s : Proc T P Msg E α) : Cfg T P Msg E α :=
  ⟨Function.update c.st p s, c.held, none, none, c.sched⟩

/-- The running party `p` continues with `x`. -/
def cont (c : Cfg T P Msg E α) (p : P) (x : Σ d, ITreeGN T d (chanSig P Msg E) α) :
    Cfg T P Msg E α :=
  ⟨c.st, c.held, some (p, x), c.pend, c.sched⟩

/-- The running party `p` resumes with `x` after its pending message answered a receipt. -/
def resume (c : Cfg T P Msg E α) (p : P) (x : Σ d, ITreeGN T d (chanSig P Msg E) α) :
    Cfg T P Msg E α :=
  ⟨c.st, c.held, some (p, x), none, c.sched⟩

/-- The running party `p` sends `m` to `r` and continues with `x`. -/
def send (c : Cfg T P Msg E α) (p r : P) (m : Msg) (x : Σ d, ITreeGN T d (chanSig P Msg E) α) :
    Cfg T P Msg E α :=
  ⟨c.st, (Buffer.fifo chan).insert (p, r, m) c.held, some (p, x), c.pend, c.sched⟩

/-- The configuration after the pick `π`, with the schedule `rest` after it. A start activates a
party not yet activated. A delivery removes the oldest message of the channel and activates its
receiver: a waiting receiver resumes with it, a receiver not yet activated starts with it pending;
otherwise the message is lost. -/
def pick (c : Cfg T P Msg E α) (π : Pick P) (rest : List (Pick P)) : Cfg T P Msg E α :=
  match π with
  | .start p =>
    match c.st p with
    | .fresh d t => ⟨Function.update c.st p .busy, c.held, some (p, ⟨d, t⟩), none, rest⟩
    | _ => ⟨c.st, c.held, c.cur, none, rest⟩
  | .deliver s r =>
    match (Buffer.fifo chan).held c.held (s, r) with
    | none => ⟨c.st, c.held, c.cur, none, rest⟩
    | some (s', r', m) =>
      match c.st r' with
      | .fresh d t => ⟨Function.update c.st r' .busy, (Buffer.fifo chan).remove (s, r) c.held,
          some (r', ⟨d, t⟩), some (s', m), rest⟩
      | .blocked d k => ⟨Function.update c.st r' .busy, (Buffer.fifo chan).remove (s, r) c.held,
          some (r', ⟨d, k (s', m)⟩), none, rest⟩
      | _ => ⟨c.st, (Buffer.fifo chan).remove (s, r) c.held, c.cur, none, rest⟩

/-- The bound of a configuration: the weights of the parties, the depth plus one of the running
tree, and the length of the schedule. -/
def bound [Fintype P] (c : Cfg T P Msg E α) : ℕ :=
  (∑ p, (c.st p).weight) + (match c.cur with | some (_, ⟨d, _⟩) => d + 1 | none => 0) +
    c.sched.length

end Cfg

/-! ## The interleaving operator -/

/-- One node of the running party `p` at depth `d + 1`, with the interleaving `rec` of the
remaining levels: a result finishes the party, a silent step continues it, a send hands the
message to the router, a receipt stops the activation, an external event is a visible event. -/
noncomputable def runNode {R : Type} (N : ℕ) (rec : Cfg T P Msg E α → ITreeGN T N E R)
    (c : Cfg T P Msg E α) (p : P) (d : ℕ) :
    ITreeGNStep T d (chanSig P Msg E) α → T (ITreeGNStep T N E R)
  | .inl a => pure (Sum.inr (Sum.inl (rec (c.finish p (.done a)))))
  | .inr (.inl k) => pure (Sum.inr (Sum.inl (rec (c.cont p ⟨d, k⟩))))
  | .inr (.inr ⟨.send r m, k⟩) => pure (Sum.inr (Sum.inl (rec (c.send p r m ⟨d, k ()⟩))))
  | .inr (.inr ⟨.recv, k⟩) =>
    match c.pend with
    | some sm => pure (Sum.inr (Sum.inl (rec (c.resume p ⟨d, k sm⟩))))
    | none => pure (Sum.inr (Sum.inl (rec (c.finish p (.blocked d k)))))
  | .inr (.inr ⟨.ext e, k⟩) => pure (Sum.inr (Sum.inr ⟨e, fun x => rec (c.cont p ⟨d, k x⟩)⟩))

/-- **The interleaving of a network of party trees** with fuel `N`, as one bounded tree over
`T` whose visible events are the external events of the parties, returning the results of the
finished parties. The running party runs one node per level; a send goes to the router, a
receipt stops the activation, an external event is a visible event. When no party runs, the next
pick of the schedule is applied, in one silent level. -/
noncomputable def interleave : (N : ℕ) → Cfg T P Msg E α → ITreeGN T N E (P → Option α)
  | 0, c => (pure c.results : T (P → Option α))
  | N + 1, c =>
    match c.cur with
    | some (p, ⟨0, t⟩) =>
      ((t : T α) >>= fun a => pure (Sum.inr (Sum.inl (interleave N (c.finish p (.done a))))) :
        T (ITreeGNStep T N E (P → Option α)))
    | some (p, ⟨d + 1, t⟩) =>
      ((t : T (ITreeGNStep T d (chanSig P Msg E) α)) >>= runNode N (interleave N) c p d :
        T (ITreeGNStep T N E (P → Option α)))
    | none =>
      match c.sched with
      | [] => ITreeGN.done (N + 1) c.results
      | π :: rest => ITreeGN.yield N (interleave N (c.pick π rest))

/-- The handler of the empty event signature. -/
def noEv : ∀ e : emptyEvSig.Event, T (emptyEvSig.Resp e) := fun e => Empty.elim e

/-! ## Laws of the operator -/

section Laws

variable (N : ℕ) (c : Cfg T P Msg E α)

/-- Unfolding of the interleaving at fuel `0`: the results of the finished parties. -/
theorem interleave_zero : interleave 0 c = (pure c.results : T (P → Option α)) := rfl

/-- Unfolding of the interleaving at a running tree of depth `0`: it runs and finishes. -/
theorem interleave_run_zero {p : P} {t : T α} (hc : c.cur = some (p, ⟨0, t⟩)) :
    interleave (N + 1) c =
      (t >>= fun a => pure (Sum.inr (Sum.inl (interleave N (c.finish p (.done a))))) :
        T (ITreeGNStep T N E (P → Option α))) := by
  obtain ⟨st, held, cur, sched⟩ := c
  subst hc
  rfl

/-- Unfolding of the interleaving at a running tree of positive depth: one node runs. -/
theorem interleave_run {p : P} {d : ℕ} {t : ITreeGN T (d + 1) (chanSig P Msg E) α}
    (hc : c.cur = some (p, ⟨d + 1, t⟩)) :
    interleave (N + 1) c =
      ((t : T (ITreeGNStep T d (chanSig P Msg E) α)) >>= runNode N (interleave N) c p d :
        T (ITreeGNStep T N E (P → Option α))) := by
  obtain ⟨st, held, cur, sched⟩ := c
  subst hc
  rfl

/-- Unfolding of the interleaving at a pick of the scheduler: one silent level. -/
theorem interleave_pick {π : Pick P} {rest : List (Pick P)} (hc : c.cur = none)
    (hs : c.sched = π :: rest) :
    interleave (N + 1) c = ITreeGN.yield N (interleave N (c.pick π rest)) := by
  obtain ⟨st, held, cur, sched⟩ := c
  subst hc hs
  rfl

/-- Unfolding of the interleaving at the end of the schedule with no running party. -/
theorem interleave_nil (hc : c.cur = none) (hs : c.sched = []) :
    interleave (N + 1) c = ITreeGN.done (N + 1) c.results := by
  obtain ⟨st, held, cur, sched⟩ := c
  subst hc hs
  rfl

end Laws

/-! ## The bound -/

section Bound

variable [Fintype P]

/-- The weights of the parties after an update of party `p`. -/
theorem sum_weight_update (f : P → Proc T P Msg E α) (p : P) (s : Proc T P Msg E α) :
    (∑ q, (Function.update f p s q).weight) + (f p).weight = (∑ q, (f q).weight) + s.weight := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have : ∑ q ∈ Finset.univ.erase p, (Function.update f p s q).weight =
      ∑ q ∈ Finset.univ.erase p, (f q).weight :=
    Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [this, Function.update_self]
  omega

/-- The bound after the running party stops in the state `s`. -/
theorem bound_finish (c : Cfg T P Msg E α) (p : P) (s : Proc T P Msg E α) :
    (c.finish p s).bound + (c.st p).weight =
      (∑ q, (c.st q).weight) + s.weight + c.sched.length := by
  have := sum_weight_update c.st p s
  simp only [Cfg.bound, Cfg.finish]
  omega

omit [DecidableEq P] in
/-- The bound of a running tree of depth `d`. -/
theorem bound_some (c : Cfg T P Msg E α) {p : P} {d : ℕ} {t : ITreeGN T d (chanSig P Msg E) α}
    (hc : c.cur = some (p, ⟨d, t⟩)) :
    c.bound = (∑ q, (c.st q).weight) + (d + 1) + c.sched.length := by
  simp only [Cfg.bound, hc]

omit [DecidableEq P] in
/-- The bound with no running tree. -/
theorem bound_none (c : Cfg T P Msg E α) (hc : c.cur = none) :
    c.bound = (∑ q, (c.st q).weight) + c.sched.length := by
  simp only [Cfg.bound, hc, Nat.add_zero]

omit [DecidableEq P] in
/-- Unfolding lemma of the bound of a continuation of the running party. -/
theorem bound_cont (c : Cfg T P Msg E α) (p : P) (d : ℕ) (k : ITreeGN T d (chanSig P Msg E) α) :
    (c.cont p ⟨d, k⟩).bound = (∑ q, (c.st q).weight) + (d + 1) + c.sched.length := rfl

omit [DecidableEq P] in
/-- Unfolding lemma of the bound after the running party resumes with its pending message. -/
theorem bound_resume (c : Cfg T P Msg E α) (p : P) (d : ℕ)
    (k : ITreeGN T d (chanSig P Msg E) α) :
    (c.resume p ⟨d, k⟩).bound = (∑ q, (c.st q).weight) + (d + 1) + c.sched.length := rfl

/-- Unfolding lemma of the bound after a send of the running party. -/
theorem bound_send (c : Cfg T P Msg E α) (p r : P) (m : Msg) (d : ℕ)
    (k : ITreeGN T d (chanSig P Msg E) α) :
    (c.send p r m ⟨d, k⟩).bound = (∑ q, (c.st q).weight) + (d + 1) + c.sched.length := rfl

/-- The bound after the activation of a party of weight `d + 1` with a tree of depth `d`. -/
theorem bound_busy (c : Cfg T P Msg E α) (q : P) (d : ℕ) (x : ITreeGN T d (chanSig P Msg E) α)
    (held : P × P → List (P × P × Msg)) (pm : Option (P × Msg)) (rest : List (Pick P))
    (hq : (c.st q).weight = d + 1) :
    (⟨Function.update c.st q .busy, held, some (q, ⟨d, x⟩), pm, rest⟩ : Cfg T P Msg E α).bound =
      (∑ q, (c.st q).weight) + rest.length := by
  have := sum_weight_update c.st q .busy
  rw [hq] at this
  simp only [Cfg.bound, Proc.weight] at this ⊢
  omega

/-- A pick does not increase the bound beyond the weights and the rest of the schedule. -/
theorem bound_pick (c : Cfg T P Msg E α) (hc : c.cur = none) (π : Pick P) (rest : List (Pick P)) :
    (c.pick π rest).bound ≤ (∑ q, (c.st q).weight) + rest.length := by
  rcases π with p | ⟨s, r⟩
  · simp only [Cfg.pick]
    split
    · next d t h =>
      refine le_of_eq (bound_busy c _ _ _ _ _ _ ?_)
      rw [h]; rfl
    · simp [Cfg.bound, hc]
  · simp only [Cfg.pick]
    split
    · simp [Cfg.bound, hc]
    · split
      · next d t h =>
        refine le_of_eq (bound_busy c _ _ _ _ _ _ ?_)
        rw [h]; rfl
      · next d k h =>
        refine le_of_eq (bound_busy c _ _ _ _ _ _ ?_)
        rw [h]; rfl
      · simp [Cfg.bound, hc]

end Bound

/-! ## Flattened laws -/

section FlatLaws

variable [LawfulMonad T] (h : ∀ e : E.Event, T (E.Resp e)) (N : ℕ) (c : Cfg T P Msg E α)

/-- Flattening the interleaving at a running tree of depth `0`. -/
theorem flattenAll_interleave_run_zero {p : P} {t : T α} (hc : c.cur = some (p, ⟨0, t⟩)) :
    ITreeGN.flattenAll h (N + 1) (interleave (N + 1) c) =
      t >>= fun a => ITreeGN.flattenAll h N (interleave N (c.finish p (.done a))) := by
  rw [interleave_run_zero N c hc]
  refine (flattenAll_bindBase h N t _).trans ?_
  congr 1
  funext a
  exact flattenAll_yieldG h N _

/-- Flattening the interleaving at a running tree of positive depth. -/
theorem flattenAll_interleave_run {p : P} {d : ℕ} {t : ITreeGN T (d + 1) (chanSig P Msg E) α}
    (hc : c.cur = some (p, ⟨d + 1, t⟩)) :
    ITreeGN.flattenAll h (N + 1) (interleave (N + 1) c) =
      (show T (ITreeGNStep T d (chanSig P Msg E) α) from t) >>= fun x =>
        ITreeGN.flattenAll h (N + 1)
          (show ITreeGN T (N + 1) E (P → Option α) from runNode N (interleave N) c p d x) := by
  rw [interleave_run N c hc]
  exact flattenAll_bindBase h N _ _

variable {R : Type} (rec : Cfg T P Msg E α → ITreeGN T N E R) (p : P) (d : ℕ)

/-- Flattening a node that finishes the running party. -/
theorem flattenAll_runNode_done (a : α) :
    ITreeGN.flattenAll h (N + 1) (show ITreeGN T (N + 1) E R from runNode N rec c p d (.inl a)) =
      ITreeGN.flattenAll h N (rec (c.finish p (.done a))) :=
  flattenAll_yieldG h N _

/-- Flattening a silent node of the running party. -/
theorem flattenAll_runNode_tau (k : ITreeGN T d (chanSig P Msg E) α) :
    ITreeGN.flattenAll h (N + 1)
        (show ITreeGN T (N + 1) E R from runNode N rec c p d (.inr (.inl k))) =
      ITreeGN.flattenAll h N (rec (c.cont p ⟨d, k⟩)) :=
  flattenAll_yieldG h N _

/-- Flattening a send of the running party. -/
theorem flattenAll_runNode_send (r : P) (m : Msg) (k : Unit → ITreeGN T d (chanSig P Msg E) α) :
    ITreeGN.flattenAll h (N + 1) (show ITreeGN T (N + 1) E R from
        runNode N rec c p d (.inr (.inr ⟨.send r m, k⟩))) =
      ITreeGN.flattenAll h N (rec (c.send p r m ⟨d, k ()⟩)) :=
  flattenAll_yieldG h N _

/-- Flattening a receipt of the running party with no pending message: it waits. -/
theorem flattenAll_runNode_recv (k : P × Msg → ITreeGN T d (chanSig P Msg E) α)
    (hpend : c.pend = none) :
    ITreeGN.flattenAll h (N + 1) (show ITreeGN T (N + 1) E R from
        runNode N rec c p d (.inr (.inr ⟨.recv, k⟩))) =
      ITreeGN.flattenAll h N (rec (c.finish p (.blocked d k))) := by
  simp only [runNode, hpend]
  exact flattenAll_yieldG h N _

/-- Flattening a receipt of the running party with a pending message: it is answered. -/
theorem flattenAll_runNode_recv_pend (k : P × Msg → ITreeGN T d (chanSig P Msg E) α)
    {sm : P × Msg} (hpend : c.pend = some sm) :
    ITreeGN.flattenAll h (N + 1) (show ITreeGN T (N + 1) E R from
        runNode N rec c p d (.inr (.inr ⟨.recv, k⟩))) =
      ITreeGN.flattenAll h N (rec (c.resume p ⟨d, k sm⟩)) := by
  simp only [runNode, hpend]
  exact flattenAll_yieldG h N _

/-- Flattening an external event of the running party runs the handler. -/
theorem flattenAll_runNode_ext (e : E.Event) (k : E.Resp e → ITreeGN T d (chanSig P Msg E) α) :
    ITreeGN.flattenAll h (N + 1) (show ITreeGN T (N + 1) E R from
        runNode N rec c p d (.inr (.inr ⟨.ext e, k⟩))) =
      h e >>= fun x => ITreeGN.flattenAll h N (rec (c.cont p ⟨d, k x⟩)) :=
  flattenAll_visG h N e _

end FlatLaws

/-! ## Stability under fuel -/

section Stable

variable [LawfulMonad T] [Fintype P] (h : ∀ e : E.Event, T (E.Resp e))

/-- One more level of fuel beyond the bound does not change the run. -/
theorem flattenAll_interleave_succ :
    ∀ (N : ℕ) (c : Cfg T P Msg E α), c.bound ≤ N →
      ITreeGN.flattenAll h (N + 1) (interleave (N + 1) c) =
        ITreeGN.flattenAll h N (interleave N c) := by
  intro N
  induction N with
  | zero =>
    intro c hb
    have hcur : c.cur = none := by
      rcases hc : c.cur with _ | ⟨p, d, t⟩
      · rfl
      · have := bound_some c hc; omega
    have hs : c.sched = [] := by
      have := bound_none c hcur
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [interleave_nil 0 c hcur hs, ITreeGN.flattenAll_pure]
    rfl
  | succ N ih =>
    intro c hb
    rcases hc : c.cur with _ | ⟨p, _ | d, t⟩
    · rcases hs : c.sched with _ | ⟨π, rest⟩
      · rw [interleave_nil _ c hc hs, interleave_nil _ c hc hs, ITreeGN.flattenAll_pure,
          ITreeGN.flattenAll_pure]
      · rw [interleave_pick _ c hc hs, interleave_pick _ c hc hs, flattenAll_yieldG,
          flattenAll_yieldG]
        apply ih
        have := bound_pick c hc π rest
        have := bound_none c hc
        rw [hs] at this
        simp only [List.length_cons] at this
        omega
    · rw [flattenAll_interleave_run_zero h _ c hc, flattenAll_interleave_run_zero h _ c hc]
      congr 1
      funext a
      apply ih
      have := bound_finish c p (.done a)
      have := bound_some c hc
      simp only [Proc.weight] at *
      omega
    · rw [flattenAll_interleave_run h _ c hc, flattenAll_interleave_run h _ c hc]
      congr 1
      funext x
      have hb' := bound_some c hc
      rcases x with a | k | ⟨e, k⟩
      · rw [flattenAll_runNode_done, flattenAll_runNode_done]
        apply ih
        have := bound_finish c p (.done a)
        simp only [Proc.weight] at *
        omega
      · rw [flattenAll_runNode_tau, flattenAll_runNode_tau]
        apply ih
        rw [bound_cont]
        omega
      · rcases e with ⟨r, m⟩ | _ | e
        · rw [flattenAll_runNode_send, flattenAll_runNode_send]
          apply ih
          rw [bound_send]
          omega
        · rcases hpd : c.pend with _ | sm
          · rw [flattenAll_runNode_recv (hpend := hpd), flattenAll_runNode_recv (hpend := hpd)]
            apply ih
            have := bound_finish c p (.blocked d k)
            simp only [Proc.weight] at *
            omega
          · rw [flattenAll_runNode_recv_pend (hpend := hpd),
              flattenAll_runNode_recv_pend (hpend := hpd)]
            apply ih
            rw [bound_resume]
            omega
        · rw [flattenAll_runNode_ext, flattenAll_runNode_ext]
          congr 1
          funext x
          apply ih
          rw [bound_cont]
          omega

/-- **Beyond the bound, the run does not depend on the fuel.** -/
theorem flattenAll_interleave_stable (c : Cfg T P Msg E α) (N : ℕ) (hN : c.bound ≤ N) :
    ITreeGN.flattenAll h N (interleave N c) =
      ITreeGN.flattenAll h c.bound (interleave c.bound c) := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [flattenAll_interleave_succ h N c hN, ih]

omit [Fintype P] in
/-- **A pick without effect can be dropped**: a pick that leaves the configuration unchanged up
to the schedule is a silent level. -/
theorem flattenAll_interleave_noop (N : ℕ) (c : Cfg T P Msg E α) {π : Pick P}
    {rest : List (Pick P)} (hc : c.cur = none) (hs : c.sched = π :: rest)
    (hπ : c.pick π rest = ⟨c.st, c.held, c.cur, none, rest⟩) :
    ITreeGN.flattenAll h (N + 1) (interleave (N + 1) c) =
      ITreeGN.flattenAll h N (interleave N ⟨c.st, c.held, c.cur, none, rest⟩) := by
  rw [interleave_pick N c hc hs, hπ, flattenAll_yieldG]

end Stable

/-! ## Interchange with the handling of external events -/

section Interchange

variable (h : ∀ e : E.Event, T (E.Resp e))

/-- The handling of the external events of a party tree inside the tree: an external event
becomes a silent step after the handler, in the level of the event, so the depth is kept. -/
noncomputable def handleExt :
    (d : ℕ) → ITreeGN T d (chanSig P Msg E) α → ITreeGN T d (chanSig P Msg emptyEvSig) α
  | 0, t => t
  | d + 1, t => ((t : T (ITreeGNStep T d (chanSig P Msg E) α)) >>= fun
      | .inl a => pure (Sum.inl a)
      | .inr (.inl k) => pure (Sum.inr (Sum.inl (handleExt d k)))
      | .inr (.inr ⟨.send r m, k⟩) =>
        pure (Sum.inr (Sum.inr ⟨.send r m, fun x => handleExt d (k x)⟩))
      | .inr (.inr ⟨.recv, k⟩) => pure (Sum.inr (Sum.inr ⟨.recv, fun x => handleExt d (k x)⟩))
      | .inr (.inr ⟨.ext e, k⟩) =>
        h e >>= fun x => pure (Sum.inr (Sum.inl (handleExt d (k x)))) :
      T (ITreeGNStep T d (chanSig P Msg emptyEvSig) α))

/-- The handling of the external events of a party state. -/
noncomputable def Proc.handleExt : Proc T P Msg E α → Proc T P Msg emptyEvSig α
  | .fresh d t => .fresh d (ITreeInterleave.handleExt h d t)
  | .blocked d k => .blocked d fun x => ITreeInterleave.handleExt h d (k x)
  | .busy => .busy
  | .done a => .done a

/-- The handling of the external events of every party of a configuration. -/
noncomputable def Cfg.handleExt (c : Cfg T P Msg E α) : Cfg T P Msg emptyEvSig α :=
  ⟨fun p => (c.st p).handleExt h, c.held,
    c.cur.map fun x => (x.1, ⟨x.2.1, ITreeInterleave.handleExt h x.2.1 x.2.2⟩), c.pend, c.sched⟩

omit [DecidableEq P] in
/-- The handling of external events keeps the results. -/
theorem results_handleExt (c : Cfg T P Msg E α) : (c.handleExt h).results = c.results := by
  funext p
  simp only [Cfg.results, Cfg.handleExt]
  cases c.st p <;> rfl

/-- The handling of external events commutes with the stop of the running party. -/
theorem handleExt_finish (c : Cfg T P Msg E α) (p : P) (s : Proc T P Msg E α) :
    (c.finish p s).handleExt h = (c.handleExt h).finish p (s.handleExt h) := by
  simp only [Cfg.handleExt, Cfg.finish, Option.map_none, Cfg.mk.injEq, and_true]
  funext q
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

/-- The handling of external events commutes with a pick. -/
theorem handleExt_pick (c : Cfg T P Msg E α) (π : Pick P) (rest : List (Pick P)) :
    (c.pick π rest).handleExt h = (c.handleExt h).pick π rest := by
  rcases π with p | ⟨s, r⟩
  · cases hp : c.st p <;>
      simp only [Cfg.handleExt, Proc.handleExt, Cfg.pick, hp, Option.map_some, Cfg.mk.injEq,
        and_self, and_true]
    funext q
    by_cases hq : q = p <;> simp [hq]
  · rcases hm : (Buffer.fifo chan).held c.held (s, r) with _ | ⟨s', r', m⟩
    · simp [Cfg.pick, Cfg.handleExt, hm]
    · cases hq : c.st r' <;>
        simp only [Cfg.handleExt, Proc.handleExt, Cfg.pick, hm, hq, Option.map_some]
      all_goals
        congr 1
        funext q
        by_cases hq' : q = r' <;> simp [hq']

variable [LawfulMonad T]

/-- **Interchange of the interleaving with the handling of external events.** Flattening the
interleaved tree at the handler `h` of the external events is flattening, with no events left,
the interleaving of the parties whose external events are handled inside their trees. -/
theorem flattenAll_interleave_handleExt :
    ∀ (N : ℕ) (c : Cfg T P Msg E α),
      ITreeGN.flattenAll h N (interleave N c) =
        ITreeGN.flattenAll noEv N (interleave N (c.handleExt h)) := by
  intro N
  induction N with
  | zero => intro c; exact congrArg pure (results_handleExt h c).symm
  | succ N ih =>
    intro c
    rcases hc : c.cur with _ | ⟨p, _ | d, t⟩
    · have hc' : (c.handleExt h).cur = none := by simp [Cfg.handleExt, hc]
      rcases hs : c.sched with _ | ⟨π, rest⟩
      · rw [interleave_nil _ c hc hs, interleave_nil _ _ hc' hs, ITreeGN.flattenAll_pure,
          ITreeGN.flattenAll_pure, results_handleExt]
      · rw [interleave_pick _ c hc hs, interleave_pick _ _ hc' hs, flattenAll_yieldG,
          flattenAll_yieldG, ih, handleExt_pick]
    · have hc' : (c.handleExt h).cur = some (p, ⟨0, t⟩) := by simp [Cfg.handleExt, hc]; rfl
      rw [flattenAll_interleave_run_zero h _ c hc, flattenAll_interleave_run_zero _ _ _ hc']
      congr 1
      funext a
      rw [ih, handleExt_finish]
      rfl
    · have hc' : (c.handleExt h).cur = some (p, ⟨d + 1, handleExt h (d + 1) t⟩) := by
        simp [Cfg.handleExt, hc]
      rw [flattenAll_interleave_run h _ c hc, flattenAll_interleave_run _ _ _ hc']
      simp only [handleExt]
      refine Eq.trans ?_ (bind_assoc _ _ _).symm
      congr 1
      funext x
      rcases x with a | k | ⟨e, k⟩
      · simp only [pure_bind]
        rw [flattenAll_runNode_done, flattenAll_runNode_done, ih, handleExt_finish]
        rfl
      · simp only [pure_bind]
        rw [flattenAll_runNode_tau, flattenAll_runNode_tau, ih]
        rfl
      · rcases e with ⟨r, m⟩ | _ | e
        · simp only [pure_bind]
          rw [flattenAll_runNode_send, flattenAll_runNode_send, ih]
          rfl
        · simp only [pure_bind]
          rcases hpd : c.pend with _ | sm
          · rw [flattenAll_runNode_recv (hpend := hpd),
              flattenAll_runNode_recv (c := c.handleExt h) (hpend := hpd), ih, handleExt_finish]
            rfl
          · rw [flattenAll_runNode_recv_pend (hpend := hpd),
              flattenAll_runNode_recv_pend (c := c.handleExt h) (hpend := hpd), ih]
            rfl
        · simp only [bind_assoc, pure_bind]
          rw [flattenAll_runNode_ext]
          congr 1
          funext y
          rw [flattenAll_runNode_tau, ih]
          rfl

end Interchange

/-! ## Relation to the SUC network -/

section SUC

/-- The initial configuration of the party trees `ts` under the schedule `σ`. -/
def initCfg {n : ℕ} (ts : P → ITreeGN T n (chanSig P Msg E) α) (σ : List (Pick P)) :
    Cfg T P Msg E α :=
  ⟨fun p => .fresh n (ts p), fun _ => [], none, none, σ⟩

/-- The run of a party tree until it waits at a receipt or ends, with the messages it sends. A
pending message `pm` answers the first receipt. -/
noncomputable def runToBlock :
    (d : ℕ) → ITreeGN T d (chanSig P Msg emptyEvSig) α → Option (P × Msg) →
      T (List (P × Msg) × Proc T P Msg emptyEvSig α)
  | 0, t, _ => (t : T α) >>= fun a => pure ([], .done a)
  | d + 1, t, pm => (t : T (ITreeGNStep T d (chanSig P Msg emptyEvSig) α)) >>= fun
    | .inl a => pure ([], .done a)
    | .inr (.inl k) => runToBlock d k pm
    | .inr (.inr ⟨.send r m, k⟩) =>
      runToBlock d (k ()) pm >>= fun x => pure ((r, m) :: x.1, x.2)
    | .inr (.inr ⟨.recv, k⟩) =>
      match pm with
      | some sm => runToBlock d (k sm) none
      | none => pure ([], .blocked d k)
    | .inr (.inr ⟨.ext e, _⟩) => Empty.elim e

/-- **The SUC party of a party tree.** Its state is the state of the tree. An input activates a
tree not yet activated, a delivered message resumes a tree waiting at a receipt; the activation
runs until the next receipt or the end, and the sends are the messages of the activation. Every
other activation changes nothing. -/
@[reducible] noncomputable def treeParty {n : ℕ} (t : ITreeGN T n (chanSig P Msg emptyEvSig) α) :
    Party T P Msg Unit Empty where
  St := Proc T P Msg emptyEvSig α
  init := .fresh n t
  act x := fun s =>
    match x, s with
    | .inl (), .fresh d t => runToBlock d t none >>= fun r => pure ((r.1, []), r.2)
    | .inr sm, .fresh d t => runToBlock d t (some sm) >>= fun r => pure ((r.1, []), r.2)
    | .inr sm, .blocked d k => runToBlock d (k sm) none >>= fun r => pure ((r.1, []), r.2)
    | _, s => pure (([], []), s)

/-- The configuration after an activation of `p` that ends in the state `x.2` and sends the
messages `x.1`. -/
def Cfg.after (c : Cfg T P Msg E α) (p : P) (x : List (P × Msg) × Proc T P Msg E α) :
    Cfg T P Msg E α :=
  ⟨Function.update c.st p x.2, sendAll (Buffer.fifo chan) p x.1 c.held, none, none, c.sched⟩

/-- The configuration of a state of the SUC network of tree parties, with the schedule
`rest`. -/
def Cfg.ofNSt {n : ℕ} {ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α}
    (s : NSt (fun p => treeParty (ts p)) (Buffer.fifo chan)) (rest : List (Pick P)) :
    Cfg T P Msg emptyEvSig α :=
  ⟨s.st, s.held, none, none, rest⟩

variable [Fintype P]

/-- The run of a configuration at the handler `h`, with its bound as fuel. -/
noncomputable def Cfg.run (h : ∀ e : E.Event, T (E.Resp e)) (c : Cfg T P Msg E α) :
    T (P → Option α) :=
  ITreeGN.flattenAll h c.bound (interleave c.bound c)

variable [LawfulMonad T]

/-- **One activation of the interleaved tree** runs the tree of the active party to its next
receipt or end, as `runToBlock`, and continues from the configuration after it. -/
theorem run_activation :
    ∀ (d : ℕ) (c : Cfg T P Msg emptyEvSig α) (p : P)
      (t : ITreeGN T d (chanSig P Msg emptyEvSig) α), c.cur = some (p, ⟨d, t⟩) →
      c.run noEv = runToBlock d t c.pend >>= fun x => (c.after p x).run noEv := by
  intro d
  induction d with
  | zero =>
    intro c p t hc
    have hb := bound_some c hc
    obtain ⟨M, hM⟩ : ∃ M, c.bound = M + 1 := ⟨c.bound - 1, by omega⟩
    simp only [Cfg.run]
    rw [hM, flattenAll_interleave_run_zero noEv M c hc]
    simp only [runToBlock]
    refine Eq.trans ?_ (bind_assoc _ _ _).symm
    congr 1
    funext a
    simp only [pure_bind]
    refine flattenAll_interleave_stable noEv (c.finish p (.done a)) M ?_
    have := bound_finish c p (.done a)
    simp only [Proc.weight] at *
    omega
  | succ d ih =>
    intro c p t hc
    have hb := bound_some c hc
    obtain ⟨M, hM⟩ : ∃ M, c.bound = M + 1 := ⟨c.bound - 1, by omega⟩
    simp only [Cfg.run]
    rw [hM, flattenAll_interleave_run noEv M c hc]
    simp only [runToBlock]
    refine Eq.trans ?_ (bind_assoc _ _ _).symm
    congr 1
    funext x
    rcases x with a | k | ⟨e, k⟩
    · simp only [pure_bind]
      rw [flattenAll_runNode_done]
      refine flattenAll_interleave_stable noEv (c.finish p (.done a)) M ?_
      have := bound_finish c p (.done a)
      simp only [Proc.weight] at *
      omega
    · rw [flattenAll_runNode_tau, flattenAll_interleave_stable noEv _ M (by rw [bound_cont]; omega)]
      exact ih (c.cont p ⟨d, k⟩) p k rfl
    · rcases e with ⟨r, m⟩ | _ | e
      · rw [flattenAll_runNode_send,
          flattenAll_interleave_stable noEv _ M (by rw [bound_send]; omega)]
        refine (ih (c.send p r m ⟨d, k ()⟩) p (k ()) rfl).trans ?_
        simp only [bind_assoc, pure_bind]
        rfl
      · rcases hpd : c.pend with _ | sm
        · simp only [pure_bind]
          rw [flattenAll_runNode_recv (hpend := hpd)]
          refine flattenAll_interleave_stable noEv (c.finish p (.blocked d k)) M ?_
          have := bound_finish c p (.blocked d k)
          simp only [Proc.weight] at *
          omega
        · rw [flattenAll_runNode_recv_pend (hpend := hpd),
            flattenAll_interleave_stable noEv _ M (by rw [bound_resume]; omega)]
          exact ih (c.resume p ⟨d, k sm⟩) p (k sm) rfl
      · exact Empty.elim e

/-- **A pick of the scheduler is a step of the SUC network** of the tree parties: the run after
the pick is the step of the translated event followed by the run from the state it reaches. -/
theorem run_pick {Hdr : Type} (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α) (c : Cfg T P Msg emptyEvSig α)
    (hc : c.cur = none) (π : Pick P) (rest : List (Pick P)) :
    (c.pick π rest).run noEv =
      (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false) π.toNEv).run
          ⟨c.st, c.held⟩ >>= fun r => (Cfg.ofNSt r.2 rest).run noEv := by
  rcases π with p | ⟨s, r⟩
  · have hs : (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false)
        (Pick.toNEv (Msg := Msg) (.start p))).run ⟨c.st, c.held⟩ =
        ((treeParty (ts p)).act (.inl ())).run (c.st p) >>= fun r =>
          pure (r.1.1.map (fun q => NObs.sent p q.1 (hdr q.2)) ++ r.1.2.map (NObs.out p),
            ⟨Function.update c.st p r.2, sendAll (Buffer.fifo chan) p r.1.1 c.held⟩) := rfl
    rw [hs]
    cases hp : c.st p with
    | fresh d t =>
      have hpick : c.pick (.start p) rest =
          ⟨Function.update c.st p .busy, c.held, some (p, ⟨d, t⟩), none, rest⟩ := by
        simp [Cfg.pick, hp]
      have hact : ((treeParty (ts p)).act (.inl ())).run (Proc.fresh d t) =
          runToBlock d t none >>= fun r => pure ((r.1, []), r.2) := rfl
      rw [hpick, run_activation d _ p t rfl, hact]
      simp only [bind_assoc, pure_bind]
      congr 1
      funext x
      simp [Cfg.after, Cfg.ofNSt]
    | blocked d k =>
      have hpick : c.pick (.start p) rest = ⟨c.st, c.held, none, none, rest⟩ := by
        simp [Cfg.pick, hp, hc]
      have hact : ((treeParty (ts p)).act (.inl ())).run (Proc.blocked d k) =
          pure (([], []), Proc.blocked d k) := rfl
      rw [hpick, hact, pure_bind, ← hp]
      simp [Cfg.ofNSt]
      rfl
    | busy =>
      have hpick : c.pick (.start p) rest = ⟨c.st, c.held, none, none, rest⟩ := by
        simp [Cfg.pick, hp, hc]
      have hact : ((treeParty (ts p)).act (.inl ())).run Proc.busy = pure (([], []), Proc.busy) :=
        rfl
      rw [hpick, hact, pure_bind, ← hp]
      simp [Cfg.ofNSt]
      rfl
    | done a =>
      have hpick : c.pick (.start p) rest = ⟨c.st, c.held, none, none, rest⟩ := by
        simp [Cfg.pick, hp, hc]
      have hact : ((treeParty (ts p)).act (.inl ())).run (Proc.done a) =
          pure (([], []), Proc.done a) := rfl
      rw [hpick, hact, pure_bind, ← hp]
      simp [Cfg.ofNSt]
      rfl
  · have hs : (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false)
        (Pick.toNEv (Msg := Msg) (.deliver s r))).run ⟨c.st, c.held⟩ =
        match (Buffer.fifo chan).held c.held (s, r) with
        | none => pure ([], ⟨c.st, c.held⟩)
        | some (s', r', m) =>
          ((treeParty (ts r')).act (.inr (s', m))).run (c.st r') >>= fun x =>
            pure (x.1.1.map (fun q => NObs.sent r' q.1 (hdr q.2)) ++ x.1.2.map (NObs.out r'),
              ⟨Function.update c.st r' x.2,
                sendAll (Buffer.fifo chan) r' x.1.1 ((Buffer.fifo chan).remove (s, r) c.held)⟩) :=
      rfl
    rw [hs]
    rcases hm : (Buffer.fifo chan).held c.held (s, r) with _ | ⟨s', r', m⟩
    · have hpick : c.pick (.deliver s r) rest = ⟨c.st, c.held, none, none, rest⟩ := by
        simp [Cfg.pick, hm, hc]
      rw [hpick, pure_bind]
      rfl
    · cases hq : c.st r' with
      | fresh d t =>
        have hpick : c.pick (.deliver s r) rest =
            ⟨Function.update c.st r' .busy, (Buffer.fifo chan).remove (s, r) c.held,
              some (r', ⟨d, t⟩), some (s', m), rest⟩ := by
          simp [Cfg.pick, hm, hq]
        have hact : ((treeParty (ts r')).act (.inr (s', m))).run (Proc.fresh d t) =
            runToBlock d t (some (s', m)) >>= fun x => pure ((x.1, []), x.2) := rfl
        rw [hpick, run_activation d _ r' _ rfl]
        dsimp only
        rw [hq, hact]
        simp only [bind_assoc, pure_bind]
        congr 1
        funext x
        simp [Cfg.after, Cfg.ofNSt]
      | blocked d k =>
        have hpick : c.pick (.deliver s r) rest =
            ⟨Function.update c.st r' .busy, (Buffer.fifo chan).remove (s, r) c.held,
              some (r', ⟨d, k (s', m)⟩), none, rest⟩ := by
          simp [Cfg.pick, hm, hq]
        have hact : ((treeParty (ts r')).act (.inr (s', m))).run (Proc.blocked d k) =
            runToBlock d (k (s', m)) none >>= fun x => pure ((x.1, []), x.2) := rfl
        rw [hpick, run_activation d _ r' _ rfl]
        dsimp only
        rw [hq, hact]
        simp only [bind_assoc, pure_bind]
        congr 1
        funext x
        simp [Cfg.after, Cfg.ofNSt]
      | busy =>
        have hpick : c.pick (.deliver s r) rest =
            ⟨c.st, (Buffer.fifo chan).remove (s, r) c.held, none, none, rest⟩ := by
          simp [Cfg.pick, hm, hq, hc]
        have hact : ((treeParty (ts r')).act (.inr (s', m))).run Proc.busy =
            pure (([], []), Proc.busy) := rfl
        rw [hpick]
        dsimp only
        rw [hq, hact, pure_bind, ← hq]
        simp [Cfg.ofNSt]
        rfl
      | done a =>
        have hpick : c.pick (.deliver s r) rest =
            ⟨c.st, (Buffer.fifo chan).remove (s, r) c.held, none, none, rest⟩ := by
          simp [Cfg.pick, hm, hq, hc]
        have hact : ((treeParty (ts r')).act (.inr (s', m))).run (Proc.done a) =
            pure (([], []), Proc.done a) := rfl
        rw [hpick]
        dsimp only
        rw [hq, hact, pure_bind, ← hq]
        simp [Cfg.ofNSt]
        rfl

/-- **The interleaved tree is the SUC network of the tree parties.** From a configuration with
no running party, the run of the interleaved tree is the run of the translated schedule in the
SUC network of the tree parties with first-in-first-out channels and no corrupted party, followed
by the results of the finished parties. -/
theorem run_eq_runList {Hdr : Type} (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α) :
    ∀ (σ : List (Pick P)) (c : Cfg T P Msg emptyEvSig α), c.cur = none → c.sched = σ →
      c.run noEv =
        (fun r => fun p => Proc.result (r.2.st p)) <$>
          (runList (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false))
            (σ.map Pick.toNEv)).run ⟨c.st, c.held⟩ := by
  intro σ
  induction σ with
  | nil =>
    intro c hc hs
    have key : ∀ N, ITreeGN.flattenAll noEv N (interleave N c) = pure c.results := by
      intro N
      cases N with
      | zero => rfl
      | succ N => rw [interleave_nil _ c hc hs, ITreeGN.flattenAll_pure]
    simp only [Cfg.run, key]
    simp [runList]
    rfl
  | cons π rest ih =>
    intro c hc hs
    have hb := bound_none c hc
    have hpb := bound_pick c hc π rest
    rw [hs] at hb
    obtain ⟨M, hM⟩ : ∃ M, c.bound = M + 1 := ⟨c.bound - 1, by simp at hb; omega⟩
    simp only [Cfg.run]
    rw [hM, interleave_pick M c hc hs, flattenAll_yieldG,
      flattenAll_interleave_stable noEv _ M (by simp at hb; omega)]
    refine (run_pick hdr ts c hc π rest).trans ?_
    simp only [List.map_cons, runList, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
    congr 1
    funext r
    rw [ih (Cfg.ofNSt r.2 rest) rfl rfl]
    simp [Cfg.ofNSt]

/-- **The interleaved tree of party trees is their SUC network.** With fuel at least
`|P| * (n + 1) + |σ|`, the interleaving of the trees `ts` of depth `n` under the schedule `σ`
runs as the schedule `σ` in `sucSys` of the tree parties from its initial state. -/
theorem flattenAll_interleave_init_eq_sucSys {Hdr : Type} (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α) (σ : List (Pick P)) (N : ℕ)
    (hN : Fintype.card P * (n + 1) + σ.length ≤ N) :
    ITreeGN.flattenAll noEv N (interleave N (initCfg ts σ)) =
      (fun r => fun p => Proc.result (r.2.st p)) <$>
        (runList (sucSys (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).step
          (σ.map Pick.toNEv)).run
          (sucSys (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init := by
  have hb : (initCfg ts σ).bound = Fintype.card P * (n + 1) + σ.length := by
    simp [Cfg.bound, initCfg, Proc.weight, Finset.sum_const, Finset.card_univ]
  rw [flattenAll_interleave_stable noEv _ N (hb ▸ hN)]
  exact run_eq_runList hdr ts σ (initCfg ts σ) rfl rfl

end SUC

/-! ## Example: a network that the sequential handler run cannot complete -/

section Example

/-- Two parties. -/
inductive Two : Type where
  | p
  | q
  deriving DecidableEq

/-- Party `p`: receive, then send to `q`. -/
noncomputable def pTree (T : Type → Type) [Monad T] :
    ITreeGN T 2 (chanSig Two Unit emptyEvSig) Unit :=
  ITreeGN.vis 1 .recv fun _ => ITreeGN.vis 0 (.send .q ()) fun _ => ITreeGN.done 0 ()

/-- Party `q`: send to `p`, then receive. -/
noncomputable def qTree (T : Type → Type) [Monad T] :
    ITreeGN T 2 (chanSig Two Unit emptyEvSig) Unit :=
  ITreeGN.vis 1 (.send .p ()) fun _ => ITreeGN.vis 0 .recv fun _ => ITreeGN.done 0 ()

/-- The trees of the two parties. -/
noncomputable def twoTrees (T : Type → Type) [Monad T] :
    Two → ITreeGN T 2 (chanSig Two Unit emptyEvSig) Unit
  | .p => pTree T
  | .q => qTree T

/-- **The interleaving completes** under the schedule `(q, deliver, p, deliver)`: both parties
finish. -/
theorem interleave_completes :
    ITreeGN.flattenAll (noEv (T := Id)) 10 (interleave 10 (initCfg (twoTrees Id)
      [.start .q, .deliver .q .p, .start .p, .deliver .p .q])) =
      (fun _ => some () : Two → Option Unit) := by
  funext x
  cases x <;> exact rfl

/-- Under the schedule `(p, q)` with no delivery, both parties wait at a receipt and none
finishes. -/
theorem interleave_stuck :
    ITreeGN.flattenAll (noEv (T := Id)) 8 (interleave 8 (initCfg (twoTrees Id)
      [.start .p, .start .q])) = (fun _ => none : Two → Option Unit) := by
  funext x
  cases x <;> exact rfl

/-- The router as a handler of the events of one party tree: a send appends to the inbox of the
receiver, a receipt takes the oldest message of the inbox and fails at an empty inbox. -/
def routerH (me : Two) : ∀ e : (chanSig Two Unit emptyEvSig).Event,
    StateT (Two → List (Two × Unit)) Option ((chanSig Two Unit emptyEvSig).Resp e)
  | .send r m => fun b => some ((), Function.update b r (b r ++ [(me, m)]))
  | .recv => fun b =>
    match b me with
    | [] => none
    | x :: xs => some (x, Function.update b me xs)
  | .ext e => Empty.elim e

/-- The sequential handler run: the tree of `a` and then the tree of `b`, each flattened under
the router handler of its party. -/
noncomputable def seqRun (a b : Two)
    (ta tb : ITreeGN (StateT (Two → List (Two × Unit)) Option) 2 (chanSig Two Unit emptyEvSig)
      Unit) :
    StateT (Two → List (Two × Unit)) Option Unit :=
  ITreeGN.flattenAll (routerH a) 2 ta >>= fun _ => ITreeGN.flattenAll (routerH b) 2 tb

/-- **The sequential handler run fails** in both orders: `p` first finds an empty inbox, and
`q` first finds an empty inbox at its receipt. -/
theorem seqRun_fails :
    (seqRun .p .q (pTree _) (qTree _)).run (fun _ => []) = none ∧
      (seqRun .q .p (qTree _) (pTree _)).run (fun _ => []) = none :=
  ⟨rfl, rfl⟩

end Example

end UCMonad.ITreeInterleave
