/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SUCNetwork

/-!
# The distributed system of the projections in the SUC network at every event

The distributed system of the projections of a concurrent choreography (`Instr.Conc.distSysR`)
at all six events is observationally equal to the network of the simple UC model (SUC) of the
projected parties at the first-in-first-out buffer of the channels, behind an adapter with
state. The adapter keeps, per channel, the contents of the messages in flight, recovered from
their headers at send time, and a cut flag. A step of a party is an input to the network whose
headers the adapter records. A delivery is a delivery of the network. A read shows the oldest
recorded content of its channel: a value is delivered, a handover cuts the channel. A drop cuts
the channel. An injection is an injection of the network followed by its delivery. A placed
action of the adversary is run unchanged.

No hypothesis on handovers to malicious parties, cut channels or channels to oneself is needed:
read, drop and the theft of a handover are strategies of the SUC adversary, which sees the
content of each message at send time when the headers have a left inverse.

## Main definitions

* `Adp`, `adpStep`, `projNetF`: the adapter and the network of the projected parties behind it.
* `ProjRelF`: the relation between the distributed system and the adapted network.

## Main results

* `stepRelH_distSysR_projNetF`: the step relation at every event.
* `distSys_obsEq_projNetF`, `cDistSys_realizes_projNetF`: observational equality, and at the
  classical instance realization at distance `0`.

## References

* R. Canetti, A. Cohen, Y. Lindell, *A Simpler Variant of Universally Composable Security for
  Standard Multiparty Computation*, CRYPTO 2015, Section 2 and Figure 1: the router and the
  authenticated channels of SUC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.SUC

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Elgot
open CatCrypt.Crypto.Choreography.Instr CatCrypt.Crypto.Choreography.Instr.Conc

section Adapter

variable {T : Type → Type} [Monad T] {S : InstrSig T} {P V Hdr : Type} [DecidableEq P]
  [DecidableEq V]

/-- The state of the adapter: the contents of the messages in flight of each channel, recorded
from their headers at send time, and the cut flag of each channel. -/
structure Adp (S : InstrSig T) (P : Type) where
  /-- The recorded contents in flight. -/
  pend : P × P → List (IPay S)
  /-- The channel delivers no further message. -/
  cut : P × P → Bool

/-- The adapter after an observation of the network: the content of a sent header is
recorded. -/
def Adp.record (dec : Hdr → IPay S) (κ : Adp S P) : NObs P (IPay S) Hdr Empty → Adp S P
  | .sent s r h => ⟨Function.update κ.pend (s, r) (κ.pend (s, r) ++ [dec h]), κ.cut⟩
  | _ => κ

/-- The adapter after the oldest recorded content of a channel is taken. -/
def Adp.pop (ch : P × P) (κ : Adp S P) : Adp S P :=
  ⟨Function.update κ.pend ch (κ.pend ch).tail, κ.cut⟩

/-- The adapter after a channel is cut. -/
def Adp.cutAt (ch : P × P) (κ : Adp S P) : Adp S P :=
  ⟨κ.pend, Function.update κ.cut ch true⟩

/-- The adapter after the headers of the messages `l` of the sender `p` are observed. -/
def Adp.observeHeaders (dec : Hdr → IPay S) (hdr : IPay S → Hdr) (p : P) (l : List (P × IPay S))
    (κ : Adp S P) : Adp S P :=
  (l.map fun q => (NObs.sent p q.1 (hdr q.2) : NObs P (IPay S) Hdr Empty)).foldl
    (Adp.record dec) κ

/-- The states of the network of the projected parties at the first-in-first-out buffer of the
channels. -/
abbrev PNSt (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) : Type :=
  NSt (projPty cap t σ) (Buffer.fifo (chan (P := P) (Msg := IPay S)))

/-- The step of the network of the projected parties at the first-in-first-out buffer of the
channels. -/
def pnet (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) (hdr : IPay S → Hdr) :
    NEv P (IPay S) Unit (Buffer.fifo (chan (P := P) (Msg := IPay S))).K →
      StateT (PNSt cap t σ) T (List (NObs P (IPay S) Hdr Empty)) :=
  step (projPty cap t σ) (Buffer.fifo chan) hdr cap.mal

/-- **The step of the adapted network.** A step of `p` is an input to `p` whose sent headers are
recorded. A delivery on an uncut channel is a delivery of the network. A read on a readable
uncut channel shows the oldest recorded content: a value is delivered, a handover cuts the
channel. A drop on an uncut channel with a message in flight cuts it. An injection is an
injection of the network followed by its delivery to an honest receiver. A placed action of the
adversary is run with its outcome observed. -/
def adpStep (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) (hdr : IPay S → Hdr)
    (dec : Hdr → IPay S) : CEv S P → StateT (PNSt cap t σ × Adp S P) T (List (Obs S P))
  | .step p => fun x => (pnet cap t σ hdr (.input p ())).run x.1 >>= fun y =>
      pure ([], (y.2, y.1.foldl (Adp.record dec) x.2))
  | .deliver s r => fun x =>
      if x.2.cut (s, r) then pure ([], x)
      else (pnet cap t σ hdr (.deliver (s, r))).run x.1 >>= fun y =>
        pure ([], (y.2, x.2.pop (s, r)))
  | .read s r => fun x =>
      if (cap.canRead s r || cap.mal s || cap.mal r) && !x.2.cut (s, r) then
        match x.2.pend (s, r) with
        | [] => pure ([], x)
        | m :: _ =>
          if IPay.isRes m then pure ([.saw s r m], (x.1, (x.2.pop (s, r)).cutAt (s, r)))
          else (pnet cap t σ hdr (.deliver (s, r))).run x.1 >>= fun y =>
            pure ([.saw s r m], (y.2, x.2.pop (s, r)))
      else pure ([], x)
  | .drop s r => fun x => pure (
      if cap.canDrop s r && !x.2.cut (s, r) && !(x.2.pend (s, r)).isEmpty then
        ([], (x.1, (x.2.pop (s, r)).cutAt (s, r)))
      else ([], x))
  | .inject s r m => fun x =>
      (runList (pnet cap t σ hdr) (trProj cap (.inject s r m) ()).1).run x.1 >>= fun y =>
        pure ([], (y.2, x.2))
  | .adv s a => fun x => S.place s a >>= fun n => pure ([.outc n], x)

/-- **The network of the projected parties behind the adapter**, at the events of the
distributed system. -/
def projNetF (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) (hdr : IPay S → Hdr)
    (dec : Hdr → IPay S) : SysH T (PNSt cap t σ × Adp S P) (CEv S P) (List (Obs S P)) :=
  ⟨((sucSys (projPty cap t σ) (Buffer.fifo chan) hdr cap.mal).init,
    ⟨fun _ => [], fun _ => false⟩), adpStep cap t σ hdr dec⟩

/-- The relation between a state of the distributed system and a state of the adapted network:
the honest parties agree, the cut flags agree, on an uncut channel the buffer of the router and
the recorded contents are the queue, and a malicious sender has no message in flight and no cut
channel. -/
structure ProjRelF (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ} (d : DSt S P V)
    (x : PNSt cap t σ × Adp S P) : Prop where
  /-- The honest parties agree. -/
  st : ∀ p, cap.mal p = false →
    x.1.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V)
  /-- The cut flags agree. -/
  cut : ∀ ch, x.2.cut ch = d.cut ch
  /-- On an uncut channel the buffer is the queue. -/
  held : ∀ ch : P × P, d.cut ch = false →
    x.1.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m)
  /-- On an uncut channel the recorded contents are the queue. -/
  pend : ∀ ch, d.cut ch = false → x.2.pend ch = d.queue ch
  /-- A malicious party has no message in flight. -/
  malq : ∀ s r, cap.mal s = true → d.queue (s, r) = []
  /-- A channel of a malicious sender is not cut. -/
  malc : ∀ s r, cap.mal s = true → d.cut (s, r) = false

omit [DecidableEq V] in
/-- The cut flags after observed headers. -/
theorem Adp.observeHeaders_cut (dec : Hdr → IPay S) (hdr : IPay S → Hdr) (p : P)
    (l : List (P × IPay S)) (κ : Adp S P) : (κ.observeHeaders dec hdr p l).cut = κ.cut := by
  induction l generalizing κ with
  | nil => rfl
  | cons q l ih => exact ih _

omit [DecidableEq V] in
/-- The recorded contents after observed headers. -/
theorem Adp.observeHeaders_pend (dec : Hdr → IPay S) (hdr : IPay S → Hdr) (p : P)
    (l : List (P × IPay S)) (κ : Adp S P) (ch : P × P) :
    (κ.observeHeaders dec hdr p l).pend ch =
      κ.pend ch ++ if ch.1 = p then (l.filter fun q => q.1 = ch.2).map (fun q => dec (hdr q.2))
        else [] := by
  obtain ⟨a, b⟩ := ch
  induction l generalizing κ with
  | nil => simp [Adp.observeHeaders]
  | cons q l ih =>
    have := ih (κ.record dec (.sent p q.1 (hdr q.2)))
    simp only [Adp.observeHeaders, List.map_cons, List.foldl_cons] at this ⊢
    rw [this]
    obtain ⟨q1, q2⟩ := q
    by_cases ha : a = p
    · subst ha
      by_cases hb : q1 = b
      · subst hb
        simp [Adp.record]
      · have hb' : b ≠ q1 := fun h => hb h.symm
        simp [Adp.record, hb, hb']
    · have ha' : p ≠ a := fun h => ha h.symm
      simp [Adp.record, ha]

/-- A list of the empty type is empty. -/
theorem list_empty_eq_nil (l : List Empty) : l = [] := by
  cases l with
  | nil => rfl
  | cons e _ => exact e.elim

variable [LawfulMonad T]

/-- A step of a party in the adapted network. -/
theorem adpStep_step (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) (p : P) (n : PNSt cap t σ) (κ : Adp S P) :
    (adpStep cap t σ hdr dec (.step p)).run (n, κ) =
      if cap.mal p then pure ([], (n, κ))
      else (lstep cap.mal).run (n.st p) >>= fun r =>
        pure ([], ((⟨Function.update n.st p r.2,
          sendAll (Buffer.fifo chan) p r.1.1 n.held⟩ : PNSt cap t σ),
          κ.observeHeaders dec hdr p r.1.1)) := by
  change (step (projPty cap t σ) (Buffer.fifo chan) hdr cap.mal (.input p ())).run n >>=
    (fun y => pure (([] : List (Obs S P)), (y.2, y.1.foldl (Adp.record dec) κ))) = _
  rw [step_input]
  split
  · simp
  · simp only [activate, projPty, lparty, StateT.run, bind_assoc, pure_bind]
    congr 1
    funext r
    rw [list_empty_eq_nil r.1.2]
    simp [Adp.observeHeaders]

omit [LawfulMonad T] in
/-- The relation after an activation of the honest party `p` with the state `L'` and the
messages `msgs`. -/
theorem projRelF_step_mk {cap : Caps P} {t : List (RItem S P V)} {σ : P → V → ℕ}
    {hdr : IPay S → Hdr} {dec : Hdr → IPay S} (hdec : ∀ m, dec (hdr m) = m)
    {d d' : DSt S P V} {n : PNSt cap t σ} {κ : Adp S P}
    (hr : ProjRelF cap d (n, κ)) {p : P} (hp : cap.mal p = false) {L' : LSt S P V}
    {msgs : List (P × IPay S)}
    (hprog : d'.prog = Function.update d.prog p L'.prog)
    (hstore : d'.store = Function.update d.store p L'.store)
    (hinbox : ∀ q q', d'.inbox (q', q) = if q = p then L'.inbox q' else d.inbox (q', q))
    (hqueue : ∀ ch : P × P, d'.queue ch =
      d.queue ch ++ if ch.1 = p then (msgs.filter fun q => q.1 = ch.2).map (·.2) else [])
    (hcut : d'.cut = d.cut) :
    ProjRelF cap d' ((⟨Function.update n.st p L', sendAll (Buffer.fifo chan) p msgs n.held⟩ :
      PNSt cap t σ), κ.observeHeaders dec hdr p msgs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      refine (Function.update_self q _ n.st).trans ?_
      simp only [hprog, hstore, hinbox, Function.update_self, ↓reduceIte]
      rfl
    · refine (Function.update_of_ne hqp _ n.st).trans ((hr.st q hq).trans ?_)
      simp only [hprog, hstore, hinbox, Function.update_of_ne hqp, hqp, ↓reduceIte]
      rfl
  · intro ch
    rw [Adp.observeHeaders_cut, hcut]
    exact hr.cut ch
  · intro ch hc
    rw [hcut] at hc
    have h1 : n.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m) := hr.held ch hc
    refine (sendAll_fifo_chan p msgs n.held ch).trans ?_
    rw [hqueue, h1, List.map_append]
    congr 1
    split_ifs with h
    · rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      simp [h, hq.2]
    · rfl
  · intro ch hc
    rw [hcut] at hc
    rw [Adp.observeHeaders_pend, hr.pend ch hc, hqueue]
    simp [hdec]
  · intro s r hs
    have hsp : s ≠ p := by grind
    rw [hqueue]
    simp [hr.malq s r hs, hsp]
  · intro s r hs
    rw [hcut]
    exact hr.malc s r hs

omit [LawfulMonad T] in
/-- The relation after an activation of the honest party `p` that changes no state. -/
theorem projRelF_step_same {cap : Caps P} {t : List (RItem S P V)} {σ : P → V → ℕ}
    {hdr : IPay S → Hdr} {dec : Hdr → IPay S} (hdec : ∀ m, dec (hdr m) = m)
    {d : DSt S P V} {n : PNSt cap t σ} {κ : Adp S P}
    (hr : ProjRelF cap d (n, κ)) {p : P} (hp : cap.mal p = false) :
    ProjRelF cap d ((⟨Function.update n.st p
        (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V),
      sendAll (Buffer.fifo chan) p [] n.held⟩ : PNSt cap t σ), κ.observeHeaders dec hdr p []) := by
  refine projRelF_step_mk hdec hr hp ?_ ?_ ?_ ?_ rfl
  · exact (Function.update_eq_self p d.prog).symm
  · exact (Function.update_eq_self p d.store).symm
  · intro q q'
    split_ifs with h <;> simp [h]
  · intro ch
    simp

/-- The relation at a step of a party. -/
theorem projRelF_step (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) (hdec : ∀ m, dec (hdr m) = m) {d : DSt S P V}
    {x : PNSt cap t σ × Adp S P} (hr : ProjRelF cap d x) (p : P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → PNSt cap t σ × Adp S P),
      d.pstep cap p = m >>= (fun i => pure (o i, t' i)) ∧
      (adpStep cap t σ hdr dec (.step p)).run x = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRelF cap (t' i) (u' i) := by
  obtain ⟨n, κ⟩ := x
  rw [adpStep_step]
  by_cases hp : cap.mal p = true
  · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp]
    rw [hX]
    simp only [hp, ↓reduceIte]
    exact stepRelH_pure _ hr
  · have hp' : cap.mal p = false := by simpa using hp
    have hst : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
      hr.st p hp'
    simp only [hp]
    rw [hst]
    rcases hprog : d.prog p with _ | ⟨a, k⟩
    · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog]
      rw [hX]
      simp only [lstep, StateT.run, pure_bind]
      rw [← hprog]
      exact stepRelH_pure _ (projRelF_step_same hdec hr hp')
    · rcases a with ⟨s, a, x⟩ | ⟨r, m⟩ | ⟨q, x⟩ | ⟨b, sel, j⟩ | ⟨q, j⟩
      · refine ⟨ℕ, S.place s (a (d.store p)), fun _ => [],
          fun v => { d with prog := Function.update d.prog p k,
                            store := bindAt d.store p (some x) v },
          fun v => ((⟨Function.update n.st p
              (⟨k, Function.update (d.store p) x v, fun q => d.inbox (q, p)⟩ : LSt S P V),
            sendAll (Buffer.fifo chan) p [] n.held⟩ : PNSt cap t σ), κ.observeHeaders dec hdr p []),
          ?_, ?_, fun v => projRelF_step_mk hdec hr hp' rfl rfl ?_ ?_ rfl⟩
        · simp [DSt.pstep, hp, hprog]
        · simp [lstep, StateT.run]
        · intro q q'
          by_cases h : q = p
          · subst h
            simp
          · simp [h]
        · intro ch
          simp
      · have hX : d.pstep cap p = pure ([], { d with
            prog := Function.update d.prog p k,
            queue := Function.update d.queue (p, r) (d.queue (p, r) ++ [m (d.store p)]) }) := by
          simp [DSt.pstep, hp, hprog]
        rw [hX]
        simp only [lstep, StateT.run, pure_bind]
        refine stepRelH_pure _ (projRelF_step_mk hdec hr hp' rfl ?_ ?_ ?_ rfl)
        · exact (Function.update_eq_self p d.store).symm
        · intro q q'
          by_cases h : q = p
          · subst h
            simp
          · simp [h]
        · intro ch
          grind [Function.update_apply]
      · rcases hib : d.inbox (q, p) with _ | ⟨m, ms⟩
        · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog, hib]
          rw [hX]
          simp only [lstep, hib, StateT.run, pure_bind]
          rw [← hprog]
          exact stepRelH_pure _ (projRelF_step_same hdec hr hp')
        · have hX : d.pstep cap p = pure ([], { d with
              prog := Function.update d.prog p k,
              store := bindAt d.store p x m.valOf,
              inbox := Function.update d.inbox (q, p) ms }) := by
            simp [DSt.pstep, hp, hprog, hib]
          rw [hX]
          simp only [lstep, hib, StateT.run, pure_bind]
          refine stepRelH_pure _ (projRelF_step_mk hdec hr hp' rfl ?_ ?_ ?_ rfl)
          · exact bindAt_eq_update _ _ _ _
          · intro q1 q'
            grind [Function.update_apply]
          · intro ch
            simp
      · have hX : d.pstep cap p = pure ([], { d with
            prog := Function.update d.prog p (if b (d.store p) then k else k.drop j),
            queue := fun ch => if ch.1 = p ∧ ch.2 ∈ sel then
              d.queue ch ++ [selPay (b (d.store p))] else d.queue ch }) := by
          simp [DSt.pstep, hp, hprog]
        rw [hX]
        simp only [lstep, StateT.run, pure_bind]
        refine stepRelH_pure _ (projRelF_step_mk hdec hr hp' rfl ?_ ?_ ?_ rfl)
        · exact (Function.update_eq_self p d.store).symm
        · intro q q'
          by_cases h : q = p
          · subst h
            simp
          · simp [h]
        · intro ch
          rw [filter_map_dedup_sel]
          grind
      · by_cases hq : cap.mal q = true
        · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog, hq]
          rw [hX]
          simp only [lstep, hq, ↓reduceIte, StateT.run, pure_bind]
          rw [← hprog]
          exact stepRelH_pure _ (projRelF_step_same hdec hr hp')
        · rcases hib : d.inbox (q, p) with _ | ⟨m, ms⟩
          · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog, hq, hib]
            rw [hX]
            simp only [lstep, hq, hib, ↓reduceIte, Bool.false_eq_true, StateT.run, pure_bind]
            rw [← hprog]
            exact stepRelH_pure _ (projRelF_step_same hdec hr hp')
          · have hX : d.pstep cap p = pure ([], { d with
                prog := Function.update d.prog p (if m.valOf = 0 then k.drop j else k),
                inbox := Function.update d.inbox (q, p) ms }) := by
              simp [DSt.pstep, hp, hprog, hq, hib]
            rw [hX]
            simp only [lstep, hq, hib, ↓reduceIte, Bool.false_eq_true, StateT.run, pure_bind]
            refine stepRelH_pure _ (projRelF_step_mk hdec hr hp' rfl ?_ ?_ ?_ rfl)
            · exact (Function.update_eq_self p d.store).symm
            · intro q1 q'
              grind [Function.update_apply]
            · intro ch
              simp

omit [LawfulMonad T] in
/-- Unfolding lemma of the adapted network at a delivery. -/
theorem adpStep_deliver (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) (s r : P) (n : PNSt cap t σ) (κ : Adp S P) :
    (adpStep cap t σ hdr dec (.deliver s r)).run (n, κ) =
      if κ.cut (s, r) then pure ([], (n, κ))
      else (pnet cap t σ hdr (.deliver (s, r))).run n >>= fun y =>
        pure ([], (y.2, κ.pop (s, r))) := rfl

omit [LawfulMonad T] in
/-- Unfolding lemma of the adapted network at a read. -/
theorem adpStep_read (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) (s r : P) (n : PNSt cap t σ) (κ : Adp S P) :
    (adpStep cap t σ hdr dec (.read s r)).run (n, κ) =
      if (cap.canRead s r || cap.mal s || cap.mal r) && !κ.cut (s, r) then
        match κ.pend (s, r) with
        | [] => pure ([], (n, κ))
        | m :: _ =>
          if IPay.isRes m then pure ([.saw s r m], (n, (κ.pop (s, r)).cutAt (s, r)))
          else (pnet cap t σ hdr (.deliver (s, r))).run n >>= fun y =>
            pure ([.saw s r m], (y.2, κ.pop (s, r)))
      else pure ([], (n, κ)) := rfl

omit [LawfulMonad T] in
/-- The network delivers nothing from an empty channel. -/
theorem pnet_deliver_nil (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (s r : P) (n : PNSt cap t σ) (hh : n.held (s, r) = []) :
    (pnet cap t σ hdr (.deliver (s, r))).run n = pure ([], n) := by
  simp only [pnet, step_deliver_fifo, hh, List.head?_nil]

/-- The network delivers the first message of a channel: a malicious receiver shows it, an
honest receiver stores it in its inbox. -/
theorem pnet_deliver_cons (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (s r : P) (m : IPay S) (rest : List (P × P × IPay S))
    (n : PNSt cap t σ) (hh : n.held (s, r) = (s, r, m) :: rest) :
    ∃ o, (pnet cap t σ hdr (.deliver (s, r))).run n = pure (o, (⟨if cap.mal r then n.st
      else Function.update n.st r (⟨LSt.prog (n.st r), LSt.store (n.st r),
        Function.update (LSt.inbox (n.st r)) s (LSt.inbox (n.st r) s ++ [m])⟩ : LSt S P V),
      Function.update n.held (s, r) rest⟩ : PNSt cap t σ)) := by
  rw [pnet, step_deliver_fifo, hh]
  by_cases hm : cap.mal r = true
  · exact ⟨[.got s r m], by simp [hm]⟩
  · refine ⟨[], ?_⟩
    simp only [hm, activate, projPty, lparty, StateT.run, Bool.false_eq_true, ↓reduceIte]
    grind only [List.head?_cons, <= pure_bind, sendAll_fifo_nil, List.tail_cons, = List.map_nil]

omit [LawfulMonad T] in
/-- The relation after the first message of an uncut channel is delivered. -/
theorem projRelF_deliver_cons {cap : Caps P} {t : List (RItem S P V)} {σ : P → V → ℕ}
    {d : DSt S P V} {n : PNSt cap t σ} {κ : Adp S P} (hr : ProjRelF cap d (n, κ)) {s r : P}
    (hc : d.cut (s, r) = false) {m : IPay S} {ms : List (IPay S)}
    (hq : d.queue (s, r) = m :: ms) :
    ProjRelF cap { d with
        queue := Function.update d.queue (s, r) ms,
        inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }
      ((⟨if cap.mal r then n.st
        else Function.update n.st r (⟨LSt.prog (n.st r), LSt.store (n.st r),
          Function.update (LSt.inbox (n.st r)) s (LSt.inbox (n.st r) s ++ [m])⟩ : LSt S P V),
        Function.update n.held (s, r) ((d.queue (s, r)).map fun m => (s, r, m)).tail⟩ :
        PNSt cap t σ), κ.pop (s, r)) := by
  have hs : cap.mal s = false := by
    by_contra h
    have := hr.malq s r (by simpa using h)
    simp [hq] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
      hr.st p hp
    by_cases hm : cap.mal r = true
    · have hpr : p ≠ r := by grind
      simp only [hm, ↓reduceIte]
      refine hp'.trans ?_
      congr 1
      funext q
      simp [hpr]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases hpr : p = r
      · subst hpr
        refine (Function.update_self p _ n.st).trans ?_
        rw [hp']
        congr 1
        funext q
        by_cases hqs : q = s <;> simp [hqs]
      · refine (Function.update_of_ne hpr _ n.st).trans (hp'.trans ?_)
        congr 1
        funext q
        simp [hpr]
  · exact hr.cut
  · intro ch hch
    have h1 : n.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m) := hr.held ch hch
    change Function.update n.held (s, r) ((d.queue (s, r)).map fun m => (s, r, m)).tail ch =
      (Function.update d.queue (s, r) ms ch).map fun m => (ch.1, ch.2, m)
    by_cases he : ch = (s, r)
    · subst he
      refine (Function.update_self (s, r) _ n.held).trans ?_
      simp [hq]
    · refine (Function.update_of_ne he _ n.held).trans ?_
      rw [Function.update_of_ne he, h1]
  · intro ch hch
    have h1 : κ.pend ch = d.queue ch := hr.pend ch hch
    have h2 : κ.pend (s, r) = d.queue (s, r) := hr.pend (s, r) hc
    by_cases he : ch = (s, r)
    · subst he
      simp [Adp.pop, h2, hq]
    · simp [Adp.pop, Function.update_of_ne he, h1]
  · intro s' r' hs'
    have hne : (s', r') ≠ (s, r) := by grind
    simp [Function.update_of_ne hne, hr.malq s' r' hs']
  · exact hr.malc

omit [LawfulMonad T] in
/-- The relation after the first message of an uncut channel is taken and the channel cut. -/
theorem projRelF_cut_cons {cap : Caps P} {t : List (RItem S P V)} {σ : P → V → ℕ}
    {d : DSt S P V} {n : PNSt cap t σ} {κ : Adp S P} (hr : ProjRelF cap d (n, κ)) {s r : P}
    {m : IPay S} {ms : List (IPay S)} (hq : d.queue (s, r) = m :: ms) :
    ProjRelF cap { d with
        queue := Function.update d.queue (s, r) ms,
        cut := Function.update d.cut (s, r) true } (n, (κ.pop (s, r)).cutAt (s, r)) := by
  have hs : cap.mal s = false := by
    by_contra h
    have := hr.malq s r (by simpa using h)
    simp [hq] at this
  refine ⟨hr.st, ?_, ?_, ?_, ?_, ?_⟩
  · intro ch
    by_cases he : ch = (s, r)
    · subst he
      simp [Adp.cutAt]
    · have h1 : κ.cut ch = d.cut ch := hr.cut ch
      simp [Adp.cutAt, Adp.pop, Function.update_of_ne he, h1]
  · intro ch hch
    by_cases he : ch = (s, r)
    · subst he
      simp at hch
    · have hch' : d.cut ch = false := by simpa [Function.update_of_ne he] using hch
      have h1 : n.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m) := hr.held ch hch'
      change n.held ch = (Function.update d.queue (s, r) ms ch).map fun m => (ch.1, ch.2, m)
      rw [Function.update_of_ne he, h1]
  · intro ch hch
    by_cases he : ch = (s, r)
    · subst he
      simp at hch
    · have hch' : d.cut ch = false := by simpa [Function.update_of_ne he] using hch
      have h1 : κ.pend ch = d.queue ch := hr.pend ch hch'
      simp [Adp.cutAt, Adp.pop, Function.update_of_ne he, h1]
  · intro s' r' hs'
    have hne : (s', r') ≠ (s, r) := by grind
    simp [Function.update_of_ne hne, hr.malq s' r' hs']
  · intro s' r' hs'
    have hne : (s', r') ≠ (s, r) := by grind
    simp [Function.update_of_ne hne, hr.malc s' r' hs']

/-- The relation at a delivery. -/
theorem projRelF_deliver (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) {d : DSt S P V}
    {x : PNSt cap t σ × Adp S P} (hr : ProjRelF cap d x) (s r : P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → PNSt cap t σ × Adp S P),
      (DSt.step cap (.deliver s r)).run d = m >>= (fun i => pure (o i, t' i)) ∧
      (adpStep cap t σ hdr dec (.deliver s r)).run x = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRelF cap (t' i) (u' i) := by
  obtain ⟨n, κ⟩ := x
  rw [adpStep_deliver]
  by_cases hc : d.cut (s, r) = true
  · have hX : (DSt.step cap (.deliver s r)).run d = pure ([], d) := by
      simp [DSt.step, DSt.take, StateT.run, hc]
    have hk : κ.cut (s, r) = true := (hr.cut (s, r)).trans hc
    rw [hX]
    simp only [hk, ↓reduceIte]
    exact stepRelH_pure _ hr
  · have hc' : d.cut (s, r) = false := by simpa using hc
    have hk : κ.cut (s, r) = false := (hr.cut (s, r)).trans hc'
    have hh : n.held (s, r) = (d.queue (s, r)).map fun m => (s, r, m) := hr.held (s, r) hc'
    have hp : κ.pend (s, r) = d.queue (s, r) := hr.pend (s, r) hc'
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    rcases hq : d.queue (s, r) with _ | ⟨m, ms⟩
    · have hX : (DSt.step cap (.deliver s r)).run d = pure ([], d) := by
        simp [DSt.step, DSt.take, StateT.run, hc', hq]
      rw [hX, pnet_deliver_nil cap t σ hdr s r n (hh.trans (congrArg _ hq)), pure_bind]
      refine stepRelH_pure _ ⟨hr.st, hr.cut, hr.held, ?_, hr.malq, hr.malc⟩
      intro ch hch
      by_cases he : ch = (s, r)
      · subst he
        simp [Adp.pop, hp, hq]
      · have h1 : κ.pend ch = d.queue ch := hr.pend ch hch
        simp [Adp.pop, Function.update_of_ne he, h1]
    · have hX : (DSt.step cap (.deliver s r)).run d = pure ([], { d with
          queue := Function.update d.queue (s, r) ms,
          inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }) := by
        simp [DSt.step, DSt.take, StateT.run, hc', hq]
      obtain ⟨o, hY⟩ := pnet_deliver_cons cap t σ hdr s r m (ms.map fun m => (s, r, m)) n
        (hh.trans (congrArg _ hq))
      rw [hX, hY, pure_bind]
      have := projRelF_deliver_cons hr hc' hq
      rw [hq] at this
      exact stepRelH_pure _ this

/-- The relation at a read. -/
theorem projRelF_read (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) {d : DSt S P V}
    {x : PNSt cap t σ × Adp S P} (hr : ProjRelF cap d x) (s r : P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → PNSt cap t σ × Adp S P),
      (DSt.step cap (.read s r)).run d = m >>= (fun i => pure (o i, t' i)) ∧
      (adpStep cap t σ hdr dec (.read s r)).run x = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRelF cap (t' i) (u' i) := by
  obtain ⟨n, κ⟩ := x
  rw [adpStep_read]
  by_cases ha : (cap.canRead s r || cap.mal s || cap.mal r) = true
  · by_cases hc : d.cut (s, r) = true
    · have hX : (DSt.step cap (.read s r)).run d = pure ([], d) := by
        simp [DSt.step, DSt.take, StateT.run, hc, ha]
      have hk : κ.cut (s, r) = true := (hr.cut (s, r)).trans hc
      rw [hX]
      simp only [hk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact stepRelH_pure _ hr
    · have hc' : d.cut (s, r) = false := by simpa using hc
      have hk : κ.cut (s, r) = false := (hr.cut (s, r)).trans hc'
      have hh : n.held (s, r) = (d.queue (s, r)).map fun m => (s, r, m) := hr.held (s, r) hc'
      have hp : κ.pend (s, r) = d.queue (s, r) := hr.pend (s, r) hc'
      simp only [ha, hk, Bool.not_false, Bool.and_self, ↓reduceIte]
      rcases hq : d.queue (s, r) with _ | ⟨m, ms⟩
      · have hX : (DSt.step cap (.read s r)).run d = pure ([], d) := by
          simp [DSt.step, DSt.take, StateT.run, hc', hq, ha]
        rw [hX, hp, hq]
        exact stepRelH_pure _ hr
      · rw [hp, hq]
        by_cases hres : IPay.isRes m = true
        · have hX : (DSt.step cap (.read s r)).run d = pure ([.saw s r m], { d with
              queue := Function.update d.queue (s, r) ms,
              cut := Function.update d.cut (s, r) true }) := by
            simp [DSt.step, DSt.take, StateT.run, hc', hq, ha, hres]
          simp only [hres, ↓reduceIte]
          rw [hX]
          exact stepRelH_pure _ (projRelF_cut_cons hr hq)
        · have hX : (DSt.step cap (.read s r)).run d = pure ([.saw s r m], { d with
              queue := Function.update d.queue (s, r) ms,
              inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }) := by
            simp [DSt.step, DSt.take, StateT.run, hc', hq, ha, hres]
          obtain ⟨o, hY⟩ := pnet_deliver_cons cap t σ hdr s r m (ms.map fun m => (s, r, m)) n
            (hh.trans (congrArg _ hq))
          simp only [hres, Bool.false_eq_true, ↓reduceIte]
          rw [hX, hY, pure_bind]
          have := projRelF_deliver_cons hr hc' hq
          rw [hq] at this
          exact stepRelH_pure _ this
  · have hX : (DSt.step cap (.read s r)).run d = pure ([], d) := by
      simp [DSt.step, StateT.run, ha]
    rw [hX]
    simp only [Bool.not_eq_true] at ha
    simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact stepRelH_pure _ hr

/-- The relation at a drop. -/
theorem projRelF_drop (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) {d : DSt S P V}
    {x : PNSt cap t σ × Adp S P} (hr : ProjRelF cap d x) (s r : P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → PNSt cap t σ × Adp S P),
      (DSt.step cap (.drop s r)).run d = m >>= (fun i => pure (o i, t' i)) ∧
      (adpStep cap t σ hdr dec (.drop s r)).run x = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRelF cap (t' i) (u' i) := by
  obtain ⟨n, κ⟩ := x
  have hY : (adpStep cap t σ hdr dec (.drop s r)).run (n, κ) = pure (
      if cap.canDrop s r && !κ.cut (s, r) && !(κ.pend (s, r)).isEmpty then
        ([], (n, (κ.pop (s, r)).cutAt (s, r)))
      else ([], (n, κ))) := rfl
  rw [hY]
  by_cases hD : cap.canDrop s r = true
  · by_cases hc : d.cut (s, r) = true
    · have hX : (DSt.step cap (.drop s r)).run d = pure ([], d) := by
        simp [DSt.step, DSt.take, StateT.run, hc, hD]
      have hk : κ.cut (s, r) = true := (hr.cut (s, r)).trans hc
      rw [hX]
      simp only [hk, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      exact stepRelH_pure _ hr
    · have hc' : d.cut (s, r) = false := by simpa using hc
      have hk : κ.cut (s, r) = false := (hr.cut (s, r)).trans hc'
      have hp : κ.pend (s, r) = d.queue (s, r) := hr.pend (s, r) hc'
      rcases hq : d.queue (s, r) with _ | ⟨m, ms⟩
      · have hX : (DSt.step cap (.drop s r)).run d = pure ([], d) := by
          simp [DSt.step, DSt.take, StateT.run, hc', hq, hD]
        rw [hX]
        simp only [hp, hq, List.isEmpty_nil, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        exact stepRelH_pure _ hr
      · have hX : (DSt.step cap (.drop s r)).run d = pure ([], { d with
            queue := Function.update d.queue (s, r) ms,
            cut := Function.update d.cut (s, r) true }) := by
          simp [DSt.step, DSt.take, StateT.run, hc', hq, hD]
        rw [hX]
        simp only [hp, hq, hD, hk, List.isEmpty_cons, Bool.not_false, Bool.and_self,
          ↓reduceIte]
        exact stepRelH_pure _ (projRelF_cut_cons hr hq)
  · have hX : (DSt.step cap (.drop s r)).run d = pure ([], d) := by
      simp [DSt.step, StateT.run, hD]
    rw [hX]
    simp only [Bool.not_eq_true] at hD
    simp only [hD, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact stepRelH_pure _ hr

/-- The relation at an injection. -/
theorem projRelF_inject (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) {d : DSt S P V}
    {x : PNSt cap t σ × Adp S P} (hr : ProjRelF cap d x) (s r : P) (m : IPay S) :
    ∃ (ι : Type) (m' : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → PNSt cap t σ × Adp S P),
      (DSt.step cap (.inject s r m)).run d = m' >>= (fun i => pure (o i, t' i)) ∧
      (adpStep cap t σ hdr dec (.inject s r m)).run x = m' >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRelF cap (t' i) (u' i) := by
  obtain ⟨n, κ⟩ := x
  have hX : (DSt.step cap (.inject s r m)).run d = pure (if cap.mal s then
      ([], { d with inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) })
      else ([], d)) := rfl
  have hY : (adpStep cap t σ hdr dec (.inject s r m)).run (n, κ) =
      (runList (pnet cap t σ hdr) (trProj cap (.inject s r m) ()).1).run n >>= fun y =>
        pure ([], (y.2, κ)) := rfl
  rw [hX, hY]
  by_cases hs : cap.mal s = true
  · by_cases hm : cap.mal r = true
    · simp only [trProj, hs, hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        runList, StateT.run_pure, pure_bind]
      refine stepRelH_pure _ ⟨?_, hr.cut, hr.held, hr.pend, hr.malq, hr.malc⟩
      intro p hp
      have hpr : p ≠ r := by grind
      have hp' : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
        hr.st p hp
      refine hp'.trans ?_
      congr 1
      funext q
      simp [hpr]
    · have hq : d.queue (s, r) = [] := hr.malq s r hs
      have hh : n.held (s, r) = (d.queue (s, r)).map fun m => (s, r, m) :=
        hr.held (s, r) (hr.malc s r hs)
      have hst : n.st r = (⟨d.prog r, d.store r, fun q => d.inbox (q, r)⟩ : LSt S P V) :=
        hr.st r (by simpa using hm)
      have hins : (⟨n.st, (Buffer.fifo chan).insert (s, r, m) n.held⟩ :
          PNSt cap t σ).held (s, r) = [(s, r, m)] :=
        (Function.update_self (s, r) _ n.held).trans (by
          change n.held (s, r) ++ [(s, r, m)] = [(s, r, m)]
          rw [hh, hq]
          rfl)
      obtain ⟨o, hD⟩ := pnet_deliver_cons cap t σ hdr s r m [] _ hins
      have hI : (pnet cap t σ hdr (.inject s r m)).run n =
          pure ([.sent s r (hdr m)], ⟨n.st, (Buffer.fifo chan).insert (s, r, m) n.held⟩) := by
        simp only [pnet, step_inject, hs, ↓reduceIte]
      have hR : (trProj cap (.inject s r m) ()).1 = [.inject s r m, .deliver (s, r)] := by
        simp [trProj, hs, hm]
      rw [hR]
      simp only [runList, StateT.run_bind, StateT.run_pure]
      rw [hI, pure_bind, hD, pure_bind, pure_bind, pure_bind, pure_bind]
      simp only [hs, hm, Bool.false_eq_true, ↓reduceIte]
      refine stepRelH_pure _ ⟨?_, hr.cut, ?_, hr.pend, hr.malq, hr.malc⟩
      · intro p hp
        have hp' : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
          hr.st p hp
        by_cases hpr : p = r
        · subst hpr
          refine (Function.update_self p _ n.st).trans ?_
          rw [hst]
          congr 1
          funext q
          by_cases hqs : q = s <;> simp [hqs]
        · refine (Function.update_of_ne hpr _ n.st).trans (hp'.trans ?_)
          congr 1
          funext q
          simp [hpr]
      · intro ch hch
        have h1 : n.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m) := hr.held ch hch
        by_cases he : ch = (s, r)
        · subst he
          grind
        · exact (Function.update_of_ne he _ _).trans ((Function.update_of_ne he _ n.held).trans h1)
  · simp only [trProj, hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, runList,
      StateT.run_pure, pure_bind]
    exact stepRelH_pure _ hr

omit [LawfulMonad T] in
/-- The relation at a placed action of the adversary. -/
theorem projRelF_adv (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) {d : DSt S P V}
    {x : PNSt cap t σ × Adp S P} (hr : ProjRelF cap d x) (s : S.Foot) (a : S.Act s) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → PNSt cap t σ × Adp S P),
      (DSt.step cap (.adv s a)).run d = m >>= (fun i => pure (o i, t' i)) ∧
      (adpStep cap t σ hdr dec (.adv s a)).run x = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRelF cap (t' i) (u' i) :=
  ⟨ℕ, S.place s a, fun v => [.outc v], fun _ => d, fun _ => x, rfl, rfl, fun _ => hr⟩

/-- **The step relation between the distributed system of the projections and the network of
the projected parties behind the adapter** (the SUC network of Canetti, Cohen, Lindell,
CRYPTO 2015, at the first-in-first-out buffer of the channels), at every event. -/
theorem stepRelH_distSysR_projNetF (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) (hdec : ∀ m, dec (hdr m) = m) :
    StepRelH (distSysR cap t σ) (projNetF cap t σ hdr dec) (ProjRelF cap) := by
  rintro d x e hr
  rcases e with p | ⟨s, r⟩ | ⟨s, r⟩ | ⟨s, r⟩ | ⟨s, r, m⟩ | ⟨s, a⟩
  · exact projRelF_step cap hdr dec hdec hr p
  · exact projRelF_deliver cap hdr dec hr s r
  · exact projRelF_read cap hdr dec hr s r
  · exact projRelF_drop cap hdr dec hr s r
  · exact projRelF_inject cap hdr dec hr s r m
  · exact projRelF_adv cap hdr dec hr s a

omit [LawfulMonad T] in
/-- The initial states are related. -/
theorem projRelF_init (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) :
    ProjRelF cap (distSysR cap t σ).init (projNetF cap t σ hdr dec).init := by
  constructor <;> simp [distSysR, projNetF, sucSys, projPty, lparty, Buffer.fifo]

/-- **The distributed system of the projections is observationally equal to the SUC network of
the projected parties behind the adapter**, at the first-in-first-out buffer of the channels and
at every event, when the content of a message is recovered from its header. -/
theorem distSys_obsEq_projNetF (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (dec : Hdr → IPay S) (hdec : ∀ m, dec (hdr m) = m) :
    ObsEqH (distSysR cap t σ) (projNetF cap t σ hdr dec) :=
  obsEqH_of_stepRelH (projRelF_init cap t σ hdr dec)
    (stepRelH_distSysR_projNetF cap t σ hdr dec hdec)

end Adapter

section Classical

open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {P V Hdr : Type} [DecidableEq P] [DecidableEq V]

/-- **The projection into the SUC network at every event, at the classical instance**: the
distributed system of the projections realizes the network of the projected parties behind the
adapter at distance `0`. -/
theorem cDistSys_realizes_projNetF (cap : Caps P) (t : List (RItem cSig P V))
    (σ : P → V → ℕ) (hdr : IPay cSig → Hdr) (dec : Hdr → IPay cSig)
    (hdec : ∀ m, dec (hdr m) = m) :
    UCTransparent.Realizes (distSysR cap t σ).toSys (projNetF cap t σ hdr dec).toSys
      (fun _ _ => 0) :=
  realizes_of_stepRelH (projRelF_init cap t σ hdr dec)
    (stepRelH_distSysR_projNetF cap t σ hdr dec hdec)

end Classical

end CatCrypt.Crypto.Choreography.SUC
