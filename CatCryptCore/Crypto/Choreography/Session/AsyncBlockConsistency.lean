/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Async
public import CatCryptCore.Crypto.Choreography.Session.BlockConsistency

/-!
# Asynchronous deadlock-freedom of the matched session fragment

`BlockConsistency.lean` proves the *synchronous* deadlock-freedom of the matched
fragment: `linearL_consistent` shows every reachable `GStep` state of a
`LinearL` choreography's projected family is finished or can step. The
synchronous relation collapses a send and its matching receive into one atomic
transition. Real message passing is *asynchronous* (`Async.lean`): a send
deposits its payload into a per-pair FIFO channel and returns; the receiver
consumes it from the head at some later point, and independent channels reorder
freely. This file proves the **asynchronous** deadlock-freedom of the matched
fragment — the async counterpart of `linearL_consistent`, and the model that
matches the framework's buffered FIFO channels and real network protocols.

The engine mirrors `BlockConsistency.lean`, refined for the buffered model:

* A *flagged* block list `List (Block P V × Bool)` records, per block, whether
  its send has already fired (`true` = message in flight, receive pending) or
  not (`false` = untouched). `asyncAssign` folds it into a protocol assignment
  (a sent block contributes only its receive at the target; a pending block
  contributes send-at-source and receive-at-target), and `asyncBuf` reads off
  the in-flight messages as the per-pair FIFO channels (in block order).
* `BufWF` is the reachability well-formedness invariant: on each ordered pair the
  already-sent blocks form a prefix, so `pushBuf`'s append-at-tail keeps the
  channel in block order. It holds initially (all pending) and is preserved.
* `asyncConfigOf_cons_step` — the head block of a nonempty list is *always*
  fireable: if pending, its source is at a send-head (`asend`); if sent, its
  message is at the channel head and the target at the matching receive-head
  (`arecv`). This is the async analogue of `familyOf_head_step`, the fact that
  rules out deadlock.
* `asyncBlocks_preservation` — every `AStep` from an `asyncConfigOf` state lands
  in another `asyncConfigOf` state (an `asend` flips one pending block to sent;
  an `arecv` removes one sent block). Progress + preservation give the invariant
  `∃ bs, BufWF bs ∧ c = asyncConfigOf bs`, and `aconsistent_of_invariant` yields
  `asyncBlocks_aconsistent`.
* `familyOf_aconsistent` specialises to the all-pending initial state
  `⟨familyOf bs, emptyBuf⟩`, and `linearL_aconsistent` transports it to projected
  choreographies via `BlockConsistency`'s `exists_blocks`.

## Scope

This proves asynchronous *consistency* — no reachable buffered deadlock under
adversarial scheduling, including schedules that are **not**
send-immediately-followed-by-receive (message reordering across
independent channels) — for the matched fragment, i.e. `LinearL ⟹ AConsistent`.
It closes the general theorem left open in `AsyncDeadlock.lean`, whose concrete
`async_single_message_consistent` is the two-party instance.

`WellProjectedAt` alone does **not** imply asynchronous consistency: a party at
a `recv` with no matching `send`/buffered message is well-projected yet
deadlocks. Membership in the matched fragment (`LinearL`) is the
communication-safety hypothesis that raw well-projection lacks.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008 —
  the per-pair FIFO channel semantics.
* Hinrichsen, Jacobs, Krebbers. *Multris.* — the multiparty consistency
  substrate generalised in `Multiparty.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

universe u v

variable {P : Type u} {V : Type v} [DecidableEq P]

/-! ## The flagged-block asynchronous model -/

/-- Party `p`'s local async protocol for a flagged block list. A block whose send
already fired (`bf.2 = true`) at source `p` is skipped (its send is gone); every
block targeting `p` still contributes its receive; pending source-blocks
contribute their send. -/
def asyncProto (bs : List (Block P V × Bool)) (p : P) : MProto P V :=
  bs.foldr (fun bf acc =>
    if p = bf.1.s then
      (if bf.2 then acc else MProto.send bf.1.r (fun v => v = bf.1.m) (fun _ => acc))
    else if p = bf.1.r then MProto.recv bf.1.s (fun _ => True) (fun _ => acc)
    else acc) MProto.done

/-- The protocol assignment of a flagged block list. -/
def asyncAssign (bs : List (Block P V × Bool)) : Assign P V := fun p => asyncProto bs p

/-- The per-pair FIFO channels of a flagged block list: the payloads of the
already-sent blocks on the `s → r` channel, in block order (head = next to be
received). -/
def asyncBuf (bs : List (Block P V × Bool)) : Buf P V :=
  fun s r => bs.filterMap
    (fun bf => if bf.2 = true ∧ bf.1.s = s ∧ bf.1.r = r then some bf.1.m else none)

/-- The asynchronous configuration of a flagged block list. -/
def asyncConfigOf (bs : List (Block P V × Bool)) : AConfig P V :=
  ⟨asyncAssign bs, asyncBuf bs⟩

/-- **Well-formedness.** On each ordered pair the already-sent blocks form a
prefix (equivalently, a pending head has no already-sent later block on its own
channel). This is exactly what keeps `pushBuf`'s append-at-tail consistent with
block order; it holds at the all-pending initial state and is preserved by every
step. -/
inductive BufWF : List (Block P V × Bool) → Prop where
  | nil : BufWF []
  | cons_sent {b : Block P V} {rest : List (Block P V × Bool)} :
      BufWF rest → BufWF ((b, true) :: rest)
  | cons_pending {b : Block P V} {rest : List (Block P V × Bool)} :
      BufWF rest → asyncBuf rest b.s b.r = [] → BufWF ((b, false) :: rest)

/-! ## The one-block prefix operations and their commutations -/

/-- The one-block prefix on an assignment, matching `asyncProto`'s head
contribution. -/
def aConsBlock (b : Block P V) (f : Bool) (Γ : Assign P V) : Assign P V :=
  fun p => if p = b.s then
      (if f then Γ p else MProto.send b.r (fun v => v = b.m) (fun _ => Γ p))
    else if p = b.r then MProto.recv b.s (fun _ => True) (fun _ => Γ p)
    else Γ p

/-- The one-block prefix on a buffer: a sent head block prepends its payload to
its own channel. -/
def aConsBuf (b : Block P V) (f : Bool) (β : Buf P V) : Buf P V :=
  fun s r => if f = true ∧ b.s = s ∧ b.r = r then b.m :: β s r else β s r

/-- The assignment of a flagged block list is the head block prefixed to the assignment of the tail.
-/
theorem asyncAssign_cons (b : Block P V) (f : Bool) (rest : List (Block P V × Bool)) :
    asyncAssign ((b, f) :: rest) = aConsBlock b f (asyncAssign rest) := by
  funext p; rfl

/-- The buffer of a flagged block list is the head block prefixed to the buffer of the tail. -/
theorem asyncBuf_cons (b : Block P V) (f : Bool) (rest : List (Block P V × Bool)) :
    asyncBuf ((b, f) :: rest) = aConsBuf b f (asyncBuf rest) := by
  funext s r
  by_cases h : f = true ∧ b.s = s ∧ b.r = r <;> simp [asyncBuf, aConsBuf, h]

/-- A head block whose send has fired leaves the protocol of its source unchanged. -/
theorem aConsBlock_sent_src (b : Block P V) (Γ : Assign P V) :
    aConsBlock b true Γ b.s = Γ b.s := by simp [aConsBlock]

/-- A pending head block prefixes a send to the protocol of its source. -/
theorem aConsBlock_src_pending (b : Block P V) (Γ : Assign P V) :
    aConsBlock b false Γ b.s
      = MProto.send b.r (fun v => v = b.m) (fun _ => Γ b.s) := by simp [aConsBlock]

/-- A head block prefixes a receive to the protocol of its target. -/
theorem aConsBlock_target (b : Block P V) (f : Bool) (Γ : Assign P V) :
    aConsBlock b f Γ b.r
      = MProto.recv b.s (fun _ => True) (fun _ => Γ b.r) := by
  simp [aConsBlock, Ne.symm b.hsr]

/-- A head block leaves the protocol of a party other than its source and target unchanged. -/
theorem aConsBlock_bystander (b : Block P V) (f : Bool) (Γ : Assign P V) {p : P}
    (h1 : p ≠ b.s) (h2 : p ≠ b.r) : aConsBlock b f Γ p = Γ p := by
  simp [aConsBlock, h1, h2]

/-- At a party `p`, the head-block prefix depends only on the value of the assignment at `p`. -/
theorem aConsBlock_congr (b : Block P V) (f : Bool) (Γ Γ' : Assign P V) (p : P)
    (h : Γ p = Γ' p) : aConsBlock b f Γ p = aConsBlock b f Γ' p := by
  simp only [aConsBlock, h]

/-- A head block does not change a channel whose receiver is not its target. -/
theorem asyncBuf_cons_ne_target (b : Block P V) (f : Bool)
    (rest : List (Block P V × Bool)) {s r : P} (hr : r ≠ b.r) :
    asyncBuf ((b, f) :: rest) s r = asyncBuf rest s r := by
  rw [asyncBuf_cons]
  simp only [aConsBuf]
  rw [ite_eq_right]; rintro ⟨_, _, h⟩; exact hr h.symm

/-- Update commutes past the head block when the updated party is not the head's
target, and is the head's source only if that source's send is already gone. -/
theorem update_aConsBlock (b : Block P V) (f : Bool) (Γ : Assign P V) (q : P)
    (Z : MProto P V) (hqr : q ≠ b.r) (hqs : q = b.s → f = true) :
    update (aConsBlock b f Γ) q Z = aConsBlock b f (update Γ q Z) := by
  funext p
  by_cases hpq : p = q
  · subst hpq
    by_cases hps : p = b.s
    · subst hps; simp only [update, aConsBlock, hqs rfl, ite_eq_left]
    · simp only [update, aConsBlock, ite_eq_left, ite_eq_right hps, ite_eq_right hqr]
  · rw [show update (aConsBlock b f Γ) q Z p = aConsBlock b f Γ p by simp [update, hpq]]
    rw [aConsBlock_congr b f Γ (update Γ q Z) p (by simp [update, hpq])]

/-- Pushing a message commutes with prefixing a block to the buffer. -/
theorem push_aConsBuf (b : Block P V) (f : Bool) (β : Buf P V) (s r : P) (v : V) :
    pushBuf (aConsBuf b f β) s r v = aConsBuf b f (pushBuf β s r v) := by
  funext s' r'
  simp only [pushBuf, aConsBuf]
  split_ifs with h1 h2 h3 <;> simp_all [List.cons_append]

/-- Popping a channel other than that of the block commutes with prefixing the block to the buffer.
-/
theorem pop_aConsBuf (b : Block P V) (f : Bool) (β : Buf P V) (s r : P)
    (hpair : ¬ (b.s = s ∧ b.r = r)) :
    popBuf (aConsBuf b f β) s r = aConsBuf b f (popBuf β s r) := by
  funext s' r'
  simp only [popBuf, aConsBuf]
  split_ifs with h1 h2 h3 <;> simp_all

/-! ## Firing the head block -/

theorem fire_asend_assign (b : Block P V) (Γ : Assign P V) :
    update (aConsBlock b false Γ) b.s (Γ b.s) = aConsBlock b true Γ := by
  funext p
  by_cases hps : p = b.s
  · subst hps; simp [update, aConsBlock]
  · simp only [update, aConsBlock, ite_eq_right hps]

/-- Pushing the payload of a pending head block onto its empty channel gives the buffer with the
block marked as sent. -/
theorem fire_asend_buf (b : Block P V) (β : Buf P V) (hempty : β b.s b.r = []) :
    pushBuf (aConsBuf b false β) b.s b.r b.m = aConsBuf b true β := by
  funext s' r'
  simp only [pushBuf, aConsBuf]
  by_cases h : s' = b.s ∧ r' = b.r
  · obtain ⟨e1, e2⟩ := h; subst e1; subst e2; simp [hempty]
  · have hne : ¬ (b.s = s' ∧ b.r = r') := fun ⟨a, c⟩ => h ⟨a.symm, c.symm⟩
    simp [h, hne]

/-- Updating the target of a sent head block to its remaining protocol removes the block from the
assignment. -/
theorem fire_arecv_assign (b : Block P V) (Γ : Assign P V) :
    update (aConsBlock b true Γ) b.r (Γ b.r) = Γ := by
  funext p
  by_cases hpr : p = b.r
  · subst hpr; simp [update]
  · by_cases hps : p = b.s
    · subst hps; simp [update, aConsBlock, b.hsr]
    · simp [update, aConsBlock, hpr, hps]

/-- Popping the channel of a sent head block removes its payload from the buffer. -/
theorem fire_arecv_buf (b : Block P V) (β : Buf P V) :
    popBuf (aConsBuf b true β) b.s b.r = β := by
  funext s' r'
  simp only [popBuf, aConsBuf]
  by_cases h : s' = b.s ∧ r' = b.r
  · obtain ⟨e1, e2⟩ := h; subst e1; subst e2; simp
  · have hne : ¬ (b.s = s' ∧ b.r = r') := fun ⟨a, c⟩ => h ⟨a.symm, c.symm⟩
    simp [h, hne]

/-! ## WF inversion -/

theorem bufWF_rest {b : Block P V} {f : Bool} {rest : List (Block P V × Bool)}
    (h : BufWF ((b, f) :: rest)) : BufWF rest := by cases h <;> assumption

/-- In a well-formed flagged list with a pending head, the channel of the head is empty in the tail.
-/
theorem bufWF_pending_empty {b : Block P V} {rest : List (Block P V × Bool)}
    (h : BufWF ((b, false) :: rest)) : asyncBuf rest b.s b.r = [] := by
  cases h; assumption

/-- A configuration whose assignment and buffer are those of a flagged block list equals
`asyncConfigOf` of that list. -/
theorem asyncConfig_eq {bs' : List (Block P V × Bool)} {A : Assign P V} {B : Buf P V}
    (hA : A = asyncAssign bs') (hB : B = asyncBuf bs') :
    (⟨A, B⟩ : AConfig P V) = asyncConfigOf bs' := by
  rw [asyncConfigOf, hA, hB]

/-! ## Head-block progress -/

/-- **Head-block progress.** The head block of a nonempty flagged block list is
always fireable: pending ⇒ its source's `asend`; sent ⇒ its target's `arecv`
against the channel head. -/
theorem asyncConfigOf_cons_step (b : Block P V) (f : Bool) (rest : List (Block P V × Bool)) :
    ∃ c', AStep (asyncConfigOf ((b, f) :: rest)) c' := by
  cases f with
  | false =>
      refine ⟨_, AStep.asend (c := asyncConfigOf ((b, false) :: rest)) (s := b.s) (r := b.r)
        (v := b.m) (Φ := fun v => v = b.m) (ks := fun _ => asyncAssign rest b.s) ?_ b.hsr rfl⟩
      show asyncAssign ((b, false) :: rest) b.s = _
      rw [asyncAssign_cons, aConsBlock_src_pending]
  | true =>
      refine ⟨_, AStep.arecv (c := asyncConfigOf ((b, true) :: rest)) (s := b.s) (r := b.r)
        (v := b.m) (rest := asyncBuf rest b.s b.r) (Ψ := fun _ => True)
        (kr := fun _ => asyncAssign rest b.r) ?_ ?_ trivial⟩
      · show asyncAssign ((b, true) :: rest) b.r = _
        rw [asyncAssign_cons, aConsBlock_target]
      · show asyncBuf ((b, true) :: rest) b.s b.r = _
        rw [asyncBuf_cons]; simp [aConsBuf]

/-! ## Progress for every well-formed state -/

/-- **Progress.** An `asyncConfigOf` state is finished (empty list) or can step
(fire its head block). -/
theorem asyncBlocks_progress (bs : List (Block P V × Bool)) :
    AProgress (asyncConfigOf bs) := by
  cases bs with
  | nil =>
      refine Or.inl ⟨?_, ?_⟩
      · intro p; rfl
      · intro s r; rfl
  | cons bf rest =>
      obtain ⟨b, f⟩ := bf
      exact Or.inr (asyncConfigOf_cons_step b f rest)

/-! ## Preservation: every step flips or removes exactly one block -/

/-- **Preservation.** Every `AStep` out of an `asyncConfigOf` state lands in
another `asyncConfigOf` state, and well-formedness is preserved: an `asend` flips
the fired pending block to sent; an `arecv` removes the completed sent block. -/
theorem asyncBlocks_preservation :
    ∀ (bs : List (Block P V × Bool)), BufWF bs →
      ∀ {c' : AConfig P V}, AStep (asyncConfigOf bs) c' →
        ∃ bs', BufWF bs' ∧ c' = asyncConfigOf bs' := by
  intro bs
  induction bs with
  | nil =>
      intro _ c' h
      cases h with
      | asend hs hne hΦ =>
          rename_i s r v Φ ks
          simp [asyncConfigOf, asyncAssign, asyncProto] at hs
      | arecv hr hbuf hΨ =>
          rename_i s r v rbuf Ψ kr
          simp [asyncConfigOf, asyncBuf] at hbuf
  | cons bf rest ih =>
      obtain ⟨b, f⟩ := bf
      intro hwf c' h
      cases h with
      | asend hs hne hΦ =>
          rename_i s r v Φ ks
          rw [show (asyncConfigOf ((b, f) :: rest)).assign = asyncAssign ((b, f) :: rest) from rfl,
              asyncAssign_cons] at hs
          by_cases hsbs : s = b.s
          · subst hsbs
            cases f with
            | false =>
                -- head fire: flip the head block to sent
                rw [aConsBlock_src_pending] at hs
                injection hs with e1 e2 e3
                subst e1; subst e3
                have hvm : v = b.m := by rw [← e2] at hΦ; exact hΦ
                subst hvm
                refine ⟨(b, true) :: rest, BufWF.cons_sent (bufWF_rest hwf), ?_⟩
                apply asyncConfig_eq
                · show update (asyncAssign ((b, false) :: rest)) b.s (asyncAssign rest b.s)
                      = asyncAssign ((b, true) :: rest)
                  rw [asyncAssign_cons, asyncAssign_cons]
                  exact fire_asend_assign b (asyncAssign rest)
                · show pushBuf (asyncBuf ((b, false) :: rest)) b.s b.r b.m
                      = asyncBuf ((b, true) :: rest)
                  rw [asyncBuf_cons, asyncBuf_cons]
                  exact fire_asend_buf b (asyncBuf rest) (bufWF_pending_empty hwf)
            | true =>
                -- recurse: the send comes from `rest`
                rw [aConsBlock_sent_src] at hs
                obtain ⟨rest', hwf', hc'⟩ :=
                  ih (bufWF_rest hwf) (AStep.asend (c := asyncConfigOf rest) hs hne hΦ)
                injection hc' with hA hB
                rw [show (asyncConfigOf rest).assign = asyncAssign rest from rfl] at hA
                rw [show (asyncConfigOf rest).buf = asyncBuf rest from rfl] at hB
                refine ⟨(b, true) :: rest', BufWF.cons_sent hwf', ?_⟩
                apply asyncConfig_eq
                · show update (asyncAssign ((b, true) :: rest)) b.s (ks v)
                      = asyncAssign ((b, true) :: rest')
                  rw [asyncAssign_cons, asyncAssign_cons,
                      update_aConsBlock b true (asyncAssign rest) b.s (ks v) b.hsr (fun _ => rfl), hA]
                · show pushBuf (asyncBuf ((b, true) :: rest)) b.s r v
                      = asyncBuf ((b, true) :: rest')
                  rw [asyncBuf_cons, asyncBuf_cons, push_aConsBuf, hB]
          · by_cases hsbr : s = b.r
            · subst hsbr; rw [aConsBlock_target] at hs; simp at hs
            · -- recurse: the send comes from `rest` (head block untouched)
              rw [aConsBlock_bystander b f (asyncAssign rest) hsbs hsbr] at hs
              obtain ⟨rest', hwf', hc'⟩ :=
                ih (bufWF_rest hwf) (AStep.asend (c := asyncConfigOf rest) hs hne hΦ)
              injection hc' with hA hB
              rw [show (asyncConfigOf rest).assign = asyncAssign rest from rfl] at hA
              rw [show (asyncConfigOf rest).buf = asyncBuf rest from rfl] at hB
              refine ⟨(b, f) :: rest', ?_, ?_⟩
              · cases f with
                | true => exact BufWF.cons_sent hwf'
                | false =>
                    refine BufWF.cons_pending hwf' ?_
                    rw [← hB]; simp only [pushBuf]
                    rw [ite_eq_right (by rintro ⟨e, _⟩; exact hsbs e.symm)]
                    exact bufWF_pending_empty hwf
              · apply asyncConfig_eq
                · show update (asyncAssign ((b, f) :: rest)) s (ks v)
                      = asyncAssign ((b, f) :: rest')
                  rw [asyncAssign_cons, asyncAssign_cons,
                      update_aConsBlock b f (asyncAssign rest) s (ks v) hsbr
                        (fun h => absurd h hsbs), hA]
                · show pushBuf (asyncBuf ((b, f) :: rest)) s r v = asyncBuf ((b, f) :: rest')
                  rw [asyncBuf_cons, asyncBuf_cons, push_aConsBuf, hB]
      | arecv hr hbuf hΨ =>
          rename_i s r v rbuf Ψ kr
          rw [show (asyncConfigOf ((b, f) :: rest)).assign = asyncAssign ((b, f) :: rest) from rfl,
              asyncAssign_cons] at hr
          by_cases hrbr : r = b.r
          · subst hrbr
            rw [aConsBlock_target] at hr
            injection hr with e1 e2 e3
            subst e1; subst e3
            cases f with
            | true =>
                -- head fire: remove the completed head block
                refine ⟨rest, bufWF_rest hwf, ?_⟩
                apply asyncConfig_eq
                · show update (asyncAssign ((b, true) :: rest)) b.r (asyncAssign rest b.r)
                      = asyncAssign rest
                  rw [asyncAssign_cons]
                  exact fire_arecv_assign b (asyncAssign rest)
                · show popBuf (asyncBuf ((b, true) :: rest)) b.s b.r = asyncBuf rest
                  rw [asyncBuf_cons]
                  exact fire_arecv_buf b (asyncBuf rest)
            | false =>
                -- a pending head has an empty channel, contradicting the buffered head
                exfalso
                rw [show (asyncConfigOf ((b, false) :: rest)).buf
                      = asyncBuf ((b, false) :: rest) from rfl, asyncBuf_cons] at hbuf
                simp only [aConsBuf, Bool.false_eq_true, false_and, ite_false] at hbuf
                rw [bufWF_pending_empty hwf] at hbuf
                exact (List.cons_ne_nil v rbuf) hbuf.symm
          · -- recurse: the receive comes from `rest`
            rw [show (asyncConfigOf ((b, f) :: rest)).buf = asyncBuf ((b, f) :: rest) from rfl,
                asyncBuf_cons_ne_target b f rest hrbr] at hbuf
            have hrne : ¬ (b.s = s ∧ b.r = r) := fun ⟨_, e⟩ => hrbr e.symm
            have hqs : r = b.s → f = true := by
              intro hrs
              cases f with
              | true => rfl
              | false => exfalso; rw [hrs, aConsBlock_src_pending] at hr; simp at hr
            have hr_rest : asyncAssign rest r = MProto.recv s Ψ kr := by
              by_cases hrbs : r = b.s
              · rw [hrbs, hqs hrbs, aConsBlock_sent_src] at hr; rw [hrbs]; exact hr
              · rw [aConsBlock_bystander b f (asyncAssign rest) hrbs hrbr] at hr; exact hr
            obtain ⟨rest', hwf', hc'⟩ :=
              ih (bufWF_rest hwf) (AStep.arecv (c := asyncConfigOf rest) hr_rest hbuf hΨ)
            injection hc' with hA hB
            rw [show (asyncConfigOf rest).assign = asyncAssign rest from rfl] at hA
            rw [show (asyncConfigOf rest).buf = asyncBuf rest from rfl] at hB
            refine ⟨(b, f) :: rest', ?_, ?_⟩
            · cases f with
              | true => exact BufWF.cons_sent hwf'
              | false =>
                  refine BufWF.cons_pending hwf' ?_
                  rw [← hB]; simp only [popBuf]
                  rw [ite_eq_right (fun ⟨_, e⟩ => hrbr e.symm)]
                  exact bufWF_pending_empty hwf
            · apply asyncConfig_eq
              · show update (asyncAssign ((b, f) :: rest)) r (kr v) = asyncAssign ((b, f) :: rest')
                rw [asyncAssign_cons, asyncAssign_cons,
                    update_aConsBlock b f (asyncAssign rest) r (kr v) hrbr hqs, hA]
              · show popBuf (asyncBuf ((b, f) :: rest)) s r = asyncBuf ((b, f) :: rest')
                rw [asyncBuf_cons, asyncBuf_cons, pop_aConsBuf b f (asyncBuf rest) s r hrne, hB]

/-! ## Consistency of the flagged-block model -/

/-- **Asynchronous consistency of a well-formed flagged block list.** Every
reachable buffered configuration is finished or can step: no reachable async
deadlock. -/
theorem asyncBlocks_aconsistent (bs : List (Block P V × Bool)) (hwf : BufWF bs) :
    AConsistent (asyncConfigOf bs) :=
  aconsistent_of_invariant (I := fun c => ∃ bs, BufWF bs ∧ c = asyncConfigOf bs)
    (fun hI hstep => by
      obtain ⟨bs, hwf, rfl⟩ := hI
      exact asyncBlocks_preservation bs hwf hstep)
    (fun hI => by
      obtain ⟨bs, _, rfl⟩ := hI
      exact asyncBlocks_progress bs)
    ⟨bs, hwf, rfl⟩

/-! ## The all-pending initial state -/

theorem asyncProto_allPending (bs : List (Block P V)) (p : P) :
    asyncProto (bs.map (fun b => (b, false))) p = blockProto bs p := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      show asyncProto ((b, false) :: rest.map (fun b => (b, false))) p = blockProto (b :: rest) p
      rw [show blockProto (b :: rest) p
            = (if p = b.s then MProto.send b.r (fun v => v = b.m) (fun _ => blockProto rest p)
               else if p = b.r then MProto.recv b.s (fun _ => True) (fun _ => blockProto rest p)
               else blockProto rest p) from rfl]
      show (if p = b.s then
              (if (false : Bool) then _ else MProto.send b.r (fun v => v = b.m)
                (fun _ => asyncProto (rest.map (fun b => (b, false))) p))
            else if p = b.r then
              MProto.recv b.s (fun _ => True) (fun _ => asyncProto (rest.map (fun b => (b, false))) p)
            else asyncProto (rest.map (fun b => (b, false))) p) = _
      simp only [Bool.false_eq_true, ite_false, ih]

/-- With every block pending, the assignment is the projected family of the block list. -/
theorem asyncAssign_allPending (bs : List (Block P V)) :
    asyncAssign (bs.map (fun b => (b, false))) = familyOf bs := by
  funext p; exact asyncProto_allPending bs p

/-- With every block pending, all channels are empty. -/
theorem asyncBuf_allPending (bs : List (Block P V)) :
    asyncBuf (bs.map (fun b => (b, false))) = (emptyBuf : Buf P V) := by
  funext s r
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      rw [List.map_cons, asyncBuf_cons]
      simp only [aConsBuf, Bool.false_eq_true, false_and, ite_false]
      exact ih

/-- A flagged block list with every block pending is well formed. -/
theorem bufWF_allPending (bs : List (Block P V)) :
    BufWF (bs.map (fun b => (b, false))) := by
  induction bs with
  | nil => exact BufWF.nil
  | cons b rest ih =>
      refine BufWF.cons_pending ih ?_
      rw [asyncBuf_allPending]; rfl

/-- **Asynchronous consistency of a matched block list.** The all-pending initial
buffered configuration of any block list — its synchronous projected family with
every channel empty — is `AConsistent`. -/
theorem familyOf_aconsistent (bs : List (Block P V)) :
    AConsistent (⟨familyOf bs, emptyBuf⟩ : AConfig P V) := by
  have h := asyncBlocks_aconsistent (bs.map (fun b => (b, false))) (bufWF_allPending bs)
  rwa [asyncConfigOf, asyncAssign_allPending, asyncBuf_allPending] at h

/-! ## Bridge to projected choreographies -/

section Bridge

open CatCrypt.Crypto.Choreography.Atomic

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)] (D : Defaults cfg)

/-- **Asynchronous deadlock-freedom of a matched choreography's projection.** The
all-pending buffered configuration of any `LinearL` choreography's projected
family is `AConsistent`: no reachable asynchronous protocol state deadlocks. This
is the async counterpart of `linearL_consistent`, over the framework's buffered
FIFO channels. -/
theorem linearL_aconsistent {Out : Type} (c : ChoreoProg cfg Out) (h : LinearL D c) :
    AConsistent (⟨fun p => projProto D p c, emptyBuf⟩ : AConfig (Party' cfg) cfg.Msg) := by
  obtain ⟨bs, hbs⟩ := exists_blocks D h
  rw [hbs]
  exact familyOf_aconsistent bs

end Bridge

end CatCrypt.Crypto.Choreography.Session
