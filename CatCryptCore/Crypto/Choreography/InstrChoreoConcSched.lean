/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConc
public import CatCryptCore.Crypto.Choreography.SchedSwap

/-!
# Schedules, ownership and tampering in the concurrent choreography

Three extensions of the concurrent model of instrument choreographies
(`InstrChoreoConc`), each stated on every reachable state through an invariant of the residual
that structural steps (`TStep`) preserve.

Ownership. The invariant `WO` states that every item of the residual is well owned, that
no communication has a malicious sender and that every message was sent in order by an honest
owner. The state of ownership at a party (`posSt`) is the state after the items before its
first item, so a received handover has moved its footprint. For a linear discipline
(`LinOwn`) footprints owned by distinct parties at their states are disjoint. The adversary
owns what a malicious party owns (`AdvOwns`): its actions on such a footprint commute with
the step of every party.

Schedules. Steps of distinct parties are independent events (`StepInd`). Schedules related
by swaps of independent events, or with equal projections on the dependent pairs, give the
same computation of the final state; a schedule with the projections of the schedule in the
order of the choreography gives the stores of the centralised run.

Tampering. The step relation between the distributed system and the concurrent choreography
carries every invariant that structural steps preserve. A label `tam s r` marks the channels
on which the adversary replaces values in flight; a handover is not replaced. When no
selection travels on such a channel (`SelAuth`), the systems with tampering are related at
every event.

## Main definitions

* `CStm.hon`, `RItem.Good`, `WO`: the ownership invariant.
* `LinOwn`, `posSt`, `AdvOwns`: linear disciplines, the state of ownership at a party and
  ownership of the adversary.
* `StepInd`: independence of events.
* `SelAuth`, `tamperPay`, `TEv`, `concSysT`, `distSysT`: integrity of the selections and
  the systems with tampering.

## Main results

* `wo_step`, `wo_init`: every event preserves the ownership invariant.
* `wo_posSt_disj`, `CSt.nextFoot_disj_wo`, `CSt.advFoot_disj`: ownership gives disjointness
  on every state of the invariant, also after received handovers and for the adversary.
* `CSt.pstep_diamond_wo`, `CSt.adv_pstep_diamond_wo`: the step diamonds on every state of
  the invariant.
* `concSys_exec_swapEq`, `concSys_exec_proj`: run equivalence of schedules up to swaps of
  independent events.
* `concSys_sched_seq`: existence of a sequential representative.
* `stepRelH_dist_concR_inv`, `stepRelH_dist_concR_wo`: the step relation carries the
  invariants of structural steps, among them ownership.
* `tamper_rel`, `stepRelH_dist_concT`, `distSysT_obsEq_concSysT`: the projection theorem
  with tampering.

## References

* F. Montesi, *Introduction to Choreographies*, CUP 2023, ch. 4: out-of-order execution.
* A. Mazurkiewicz, *Trace theory*, LNCS 255 (1987): schedules up to independent swaps.
* J. Paykin, Baldasty, J. Near, C. Skalka, Qoreo: ownership of qubits (`LinOwn`, `WO`).
* C. Acay, J. Gancher, R. Recto, A. Myers, *Secure synthesis of distributed cryptographic
  applications*, CSF 2024: integrity of the guard of a conditional (`SelAuth`).
-/
@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open CatCrypt.Crypto.Choreography.Sched

variable {T : Type → Type} [Monad T] {S : InstrSig T} {P V : Type}
variable [DecidableEq P] [DecidableEq V]

/-! ## Ownership on every reachable state -/

mutual
/-- No communication of the statement, in any branch, has a malicious sender. -/
def CStm.hon (cap : Caps P) : CStm S P V → Prop
  | .act a => ∀ q r x, a.ends = some (q, r, x) → cap.mal q = false
  | .ite _ _ _ c₁ c₂ => CStm.honL cap c₁ ∧ CStm.honL cap c₂
/-- No communication of the statements has a malicious sender. -/
def CStm.honL (cap : Caps P) : List (CStm S P V) → Prop
  | [] => True
  | s :: c => CStm.hon cap s ∧ CStm.honL cap c
end

/-- The item is sent in order by an owner: a communication not yet run has an honest sender; a
message has an honest sender that no item before it involves (`B` holds of the parties that
an earlier item involves), and a handover is of a footprint its sender owns in the state `st`
of ownership before it. -/
def RItem.Good (cap : Caps P) (D : OwnDisc S P) (st : D.St) (B : P → Prop) :
    RItem S P V → Prop
  | .act a => ∀ q r x, a.ends = some (q, r, x) → cap.mal q = false
  | .msg _ q _ m _ => cap.mal q = false ∧ ¬ B q ∧ ∀ s, m = .res s → D.owns st q s
  | .ite p b sel c₁ c₂ => CStm.hon cap (.ite p b sel c₁ c₂)
  | _ => True

/-- **The ownership invariant** of a residual from the state `st` of ownership, after items
that involve the parties of `B`: every item is well owned (`RItem.Owned`) and sent in order by
an owner (`RItem.Good`). -/
def WO (cap : Caps P) (D : OwnDisc S P) : D.St → (P → Prop) → List (RItem S P V) → Prop
  | _, _, [] => True
  | st, B, it :: t => it.Owned D st ∧ it.Good cap D st B ∧
      WO cap D (it.own D st) (fun u => B u ∨ it.blocks u = true) t

/-- The state of ownership after the items of a residual. -/
def thr (D : OwnDisc S P) (st : D.St) (t : List (RItem S P V)) : D.St :=
  t.foldl (fun st it => it.own D st) st

/-- An item of the list involves the party. -/
def blk (l : List (RItem S P V)) (u : P) : Prop := ∃ b ∈ l, b.blocks u = true

omit [DecidableEq P] [DecidableEq V] in
/-- The ownership state after a concatenation of residuals is the state after the second from the
state after the first. -/
theorem thr_append (D : OwnDisc S P) (st : D.St) (l₁ l₂ : List (RItem S P V)) :
    thr D st (l₁ ++ l₂) = thr D (thr D st l₁) l₂ := by
  simp [thr]

omit [DecidableEq V] in
/-- The ownership invariant depends only on the extension of the predicate of involved parties. -/
theorem wo_congr (cap : Caps P) (D : OwnDisc S P) (st : D.St) {B B' : P → Prop}
    (h : ∀ u, B u ↔ B' u) (t : List (RItem S P V)) : WO cap D st B t ↔ WO cap D st B' t := by
  have : B = B' := funext fun u => propext (h u)
  subst this
  rfl

omit [DecidableEq P] [DecidableEq V] in
/-- `RItem.Good` is preserved when the set of involved parties shrinks. -/
theorem RItem.good_mono (cap : Caps P) (D : OwnDisc S P) (st : D.St) {B B' : P → Prop}
    (h : ∀ u, B' u → B u) (it : RItem S P V) (hg : it.Good cap D st B) :
    it.Good cap D st B' := by
  cases it <;> grind [RItem.Good]

omit [DecidableEq V] in
/-- The ownership invariant is preserved when the set of involved parties shrinks. -/
theorem wo_mono (cap : Caps P) (D : OwnDisc S P) (t : List (RItem S P V)) :
    ∀ (st : D.St) (B B' : P → Prop), (∀ u, B' u → B u) → WO cap D st B t →
      WO cap D st B' t := by
  induction t with
  | nil => intro _ _ _ _ _; trivial
  | cons it t ih =>
    intro st B B' h hw
    exact ⟨hw.1, RItem.good_mono cap D st h it hw.2.1,
      ih _ _ _ (fun u hu => hu.imp (h u) id) hw.2.2⟩

omit [DecidableEq V] in
/-- The ownership invariant of two residuals in sequence. -/
theorem wo_append (cap : Caps P) (D : OwnDisc S P) (l₁ : List (RItem S P V)) :
    ∀ (st : D.St) (B : P → Prop) (l₂ : List (RItem S P V)),
      WO cap D st B (l₁ ++ l₂) ↔
        WO cap D st B l₁ ∧ WO cap D (thr D st l₁) (fun u => B u ∨ blk l₁ u) l₂ := by
  induction l₁ with
  | nil =>
    intro st B l₂
    simp only [List.nil_append, WO, true_and, thr, List.foldl_nil]
    exact wo_congr cap D st (fun u => by simp [blk]) l₂
  | cons it l₁ ih =>
    intro st B l₂
    simp only [List.cons_append, WO, ih, and_assoc, thr, List.foldl_cons]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact wo_congr cap D _ (fun u => by simp [blk, or_assoc]) l₂

omit [DecidableEq V] in
/-- The ownership invariant after an item is replaced by items that involve no further party
and end in the same state of ownership. -/
theorem wo_rewrite (cap : Caps P) (D : OwnDisc S P) (x : RItem S P V)
    (xs : List (RItem S P V))
    (hblk : ∀ u, ∀ it ∈ xs, it.blocks u = true → x.blocks u = true)
    (pre post : List (RItem S P V)) (st : D.St) (B : P → Prop)
    (hx : x.Owned D (thr D st pre) → x.Good cap D (thr D st pre) (fun u => B u ∨ blk pre u) →
      WO cap D (thr D st pre) (fun u => B u ∨ blk pre u) xs ∧
        thr D (thr D st pre) xs = x.own D (thr D st pre))
    (h : WO cap D st B (pre ++ x :: post)) : WO cap D st B (pre ++ xs ++ post) := by
  rw [wo_append] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := hx h2 h3
  rw [List.append_assoc, wo_append, wo_append]
  refine ⟨h1, h5, ?_⟩
  rw [h6]
  exact wo_mono cap D post _ _ _ (fun u hu => hu.imp id fun ⟨b, hb, hbu⟩ => hblk u b hb hbu) h4

omit [DecidableEq V] in
/-- Items that are well owned, sent in order and keep the state of ownership. -/
theorem wo_trivial (cap : Caps P) (D : OwnDisc S P) (l : List (RItem S P V))
    (h : ∀ it ∈ l, ∀ st B, it.Owned D st ∧ it.Good cap D st B ∧ it.own D st = st) :
    ∀ (st : D.St) (B : P → Prop), WO cap D st B l ∧ thr D st l = st := by
  induction l with
  | nil => exact fun _ _ => ⟨trivial, rfl⟩
  | cons it l ih =>
    intro st B
    obtain ⟨h1, h2, h3⟩ := h it (by simp) st B
    have := ih (fun it' h' => h it' (by simp [h'])) st (fun u => B u ∨ it.blocks u = true)
    exact ⟨⟨h1, h2, by rw [h3]; exact this.1⟩,
      by simp only [thr, List.foldl_cons, h3]; exact this.2⟩

omit [DecidableEq V] in
/-- Well-owned statements without malicious senders, as items. -/
theorem wo_map_item (cap : Caps P) (D : OwnDisc S P) (c : List (CStm S P V)) :
    ∀ (st en : D.St) (B : P → Prop), CStm.OwnedL D st en c → CStm.honL cap c →
      WO cap D st B (c.map CStm.item) ∧ thr D st (c.map CStm.item) = en := by
  induction c with
  | nil =>
    intro st en B h _
    simp only [CStm.OwnedL] at h
    exact ⟨trivial, h⟩
  | cons s c ih =>
    intro st en B h hh
    simp only [CStm.OwnedL] at h
    simp only [CStm.honL] at hh
    obtain ⟨h1, h2⟩ := ih _ en (fun u => B u ∨ s.item.blocks u = true) h.2 hh.2
    refine ⟨⟨(CStm.owned_item D st s).2 h.1, ?_, h1⟩, by simpa [thr] using h2⟩
    cases s <;> simpa [CStm.item, RItem.Good, CStm.hon] using hh.1

omit [DecidableEq V] in
/-- The items of a decided conditional satisfy the ownership invariant and keep the state of
ownership. -/
theorem wo_decided (cap : Caps P) (D : OwnDisc S P) (st : D.St) (B : P → Prop) (p : P)
    (bit : Bool) (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V))
    (ho : (RItem.ite p b sel c₁ c₂ : RItem S P V).Owned D st)
    (hg : CStm.hon cap (.ite p b sel c₁ c₂ : CStm S P V)) :
    WO cap D st B (decided p bit sel c₁ c₂) ∧ thr D st (decided p bit sel c₁ c₂) = st := by
  have ho' : CStm.OwnedL D st st c₁ ∧ CStm.OwnedL D st st c₂ := by
    simpa [RItem.Owned, CStm.Owned] using ho
  have hg' : CStm.honL cap c₁ ∧ CStm.honL cap c₂ := by simpa [CStm.hon] using hg
  have hs : ∀ (n : P → ℕ) (dd : P → List (LAct S P V)) (B : P → Prop),
      WO cap D st B (sel.map (fun r => RItem.smsg .fly p r bit (n r) (dd r))) ∧
        thr D st (sel.map (fun r => RItem.smsg .fly p r bit (n r) (dd r))) = st := by
    intro n dd B
    refine wo_trivial cap D _ (fun it hit st B => ?_) st B
    simp only [List.mem_map] at hit
    obtain ⟨r, -, rfl⟩ := hit
    exact ⟨trivial, trivial, rfl⟩
  have hj : ∀ (l : List P) (B : P → Prop),
      WO cap D st B (l.map (fun r => RItem.jmp (S := S) r (CStm.lprojs r c₂))) ∧
        thr D st (l.map (fun r => RItem.jmp (S := S) r (CStm.lprojs r c₂))) = st := by
    intro l B
    refine wo_trivial cap D _ (fun it hit st B => ?_) st B
    simp only [List.mem_map] at hit
    obtain ⟨r, -, rfl⟩ := hit
    exact ⟨trivial, trivial, rfl⟩
  cases bit
  · simp only [decided, Bool.false_eq_true, ite_false]
    obtain ⟨a1, a2⟩ := hs _ _ B
    rw [wo_append, thr_append, a2]
    obtain ⟨b1, b2⟩ := wo_map_item cap D c₂ st st _ ho'.2 hg'.2
    exact ⟨⟨a1, b1⟩, b2⟩
  · simp only [decided, ite_true]
    obtain ⟨a1, a2⟩ := hs _ _ B
    have hb := fun B => wo_map_item cap D c₁ st st B ho'.1 hg'.1
    rw [wo_append, wo_append]
    simp only [thr_append]
    rw [a2, (hb B).2]
    exact ⟨⟨⟨a1, (hb _).1⟩, (hj _ _).1⟩, (hj _ B).2⟩

omit [DecidableEq V] in
/-- **Structural steps preserve the ownership invariant.** -/
theorem wo_tstep (cap : Caps P) (D : OwnDisc S P) (st : D.St) {t t' : List (RItem S P V)}
    (hstep : TStep cap t t') (h : WO cap D st (fun _ => False) t) :
    WO cap D st (fun _ => False) t' := by
  cases hstep with
  | refl => exact h
  | rw p _ pre x xs post hp hs hrw =>
    obtain ⟨rfl, hxb, hpre⟩ := splitP_eq_some hs
    refine wo_rewrite cap D x xs (fun u => hrw.blocks u) pre post st _ (fun hO hG => ?_) h
    have hnb : ¬ (False ∨ blk pre p) := by
      rintro (hf | ⟨b, hb, hbb⟩)
      · exact hf
      · simp [hpre b hb] at hbb
    cases hrw with
    | op s a x => exact ⟨trivial, rfl⟩
    | send a r x σ he =>
      refine ⟨⟨trivial, ⟨hp, hnb, fun s hs => ?_⟩, trivial⟩, ?_⟩
      · cases a <;> simp_all [CAct.ends, CAct.pay, RItem.Owned]
      · cases a <;> simp_all [CAct.ends, CAct.pay, RItem.own, thr]
    | inj a q x m he hmq =>
      have := hG q p x he
      simp [this] at hmq
    | recv q m x => exact ⟨⟨trivial, hG, trivial⟩, by cases m <;> rfl⟩
    | dec b sel c₁ c₂ bit => exact wo_decided cap D _ _ p bit b sel c₁ c₂ hO hG
    | srecv q b n dd => exact ⟨⟨trivial, trivial, trivial⟩, rfl⟩
    | jmp k => exact ⟨trivial, rfl⟩
  | mv s r _ pre q r' m x post g hs =>
    obtain ⟨rfl, -, -⟩ := splitP_eq_some hs
    have := wo_rewrite cap D (.msg .fly q r' m x) [.msg g q r' m x]
      (fun u it hit hb => by
        simp only [List.mem_singleton] at hit
        subst hit
        simp only [RItem.blocks, RItem.lproj] at hb ⊢
        grind)
      pre post st _ (fun hO hG => ⟨⟨trivial, hG, trivial⟩, by cases m <;> rfl⟩) h
    simpa using this
  | smv s r _ pre q r' b n dd post g hs =>
    obtain ⟨rfl, -, -⟩ := splitP_eq_some hs
    have := wo_rewrite cap D (.smsg .fly q r' b n dd) [.smsg g q r' b n dd]
      (fun u it hit hb => by
        simp only [List.mem_singleton] at hit
        subst hit
        simp only [RItem.blocks, RItem.lproj] at hb ⊢
        grind)
      pre post st _ (fun hO hG => ⟨⟨trivial, trivial, trivial⟩, rfl⟩) h
    simpa using this

/-- **Every event preserves the ownership invariant**, in every outcome. -/
theorem wo_step [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (st : D.St) :
    Pres (CSt.step (S := S) (V := V) cap) (fun c => WO cap D st (fun _ => False) c.term) := by
  intro c e h
  obtain ⟨ι, m, o, c', h1, h2⟩ := CSt.step_tstep cap c e
  exact ⟨ι, m, o, c', h1, fun i => wo_tstep cap D st (h2 i) h⟩

omit [DecidableEq V] in
/-- The ownership invariant of a choreography with conditionals that is well owned and has no
malicious sender. -/
theorem wo_init (cap : Caps P) (D : OwnDisc S P) (st en : D.St) (c : List (CStm S P V))
    (ho : CStm.OwnedL D st en c) (hh : CStm.honL cap c) :
    WO cap D st (fun _ => False) (c.map CStm.item) :=
  (wo_map_item cap D c st en _ ho hh).1

omit [DecidableEq V] in
/-- The ownership invariant of a well-owned residual of statements not yet run without
malicious senders. -/
theorem wo_of_ownedR_act (cap : Caps P) (D : OwnDisc S P) (c : List (CAct S P V))
    (hh : ∀ a ∈ c, ∀ q r x, a.ends = some (q, r, x) → cap.mal q = false) :
    ∀ (st : D.St) (B : P → Prop), OwnedR D st (c.map RItem.act) →
      WO cap D st B (c.map RItem.act) := by
  induction c with
  | nil => intro _ _ _; trivial
  | cons a c ih =>
    intro st B h
    exact ⟨h.1, hh a (by simp), ih (fun a' ha' => hh a' (by simp [ha'])) _ _ h.2⟩

/-- A linear ownership discipline: a handover gives ownership to its receiver only, and what
the receiver owns after a handover is covered by the footprint handed over and by what it owned
before. -/
structure LinOwn (D : OwnDisc S P) : Prop where
  /-- A handover gives ownership to its receiver only. -/
  gain : ∀ st r s q t, q ≠ r → D.owns (D.move st r s) q t → D.owns st q t
  /-- A footprint disjoint from the footprint handed over and from what the receiver owned is
  disjoint from what the receiver owns after the handover. -/
  movedL : ∀ st r s t u, D.owns (D.move st r s) r t → S.Disj u s →
    (∀ t', D.owns st r t' → S.Disj u t') → S.Disj u t
  /-- The symmetric form of `movedL`. -/
  movedR : ∀ st r s t u, D.owns (D.move st r s) r t → S.Disj s u →
    (∀ t', D.owns st r t' → S.Disj t' u) → S.Disj t u

omit [DecidableEq V] in
/-- What a party owns after an item that does not involve it, it owned before the item, unless
the item is a handover it has received. -/
theorem RItem.own_back (D : OwnDisc S P) (hL : LinOwn D) (st : D.St) (it : RItem S P V)
    (q' : P) (t : S.Foot) (hnb : it.blocks q' = false) (h : D.owns (it.own D st) q' t) :
    D.owns st q' t ∨ ∃ q₀ s' y, it = .msg .done q₀ q' (.res s') y := by
  cases it with
  | act a =>
    cases a with
    | op p s a x => exact .inl h
    | tell p r e x => exact .inl h
    | xfer q₀ r s' =>
      have hne : q' ≠ r := by
        rintro rfl
        simp [RItem.blocks, RItem.lproj, CAct.lproj] at hnb
      exact .inl (hL.gain st r s' q' t hne h)
  | msg g q₀ r m y =>
    cases m with
    | tok => exact .inl h
    | val n => exact .inl h
    | res s' =>
      by_cases hr : q' = r
      · subst hr
        have hg : g = .done := by simpa [RItem.blocks, RItem.lproj] using hnb
        subst hg
        exact .inr ⟨q₀, s', y, rfl⟩
      · exact .inl (hL.gain _ _ _ _ _ hr h)
  | ite p b sel c₁ c₂ => exact .inl h
  | smsg g q₀ r b n dd => exact .inl h
  | jmp r k => exact .inl h

omit [DecidableEq V] in
/-- In a residual with the ownership invariant whose first item involves party `p`, a footprint
that `p` owns before the residual is disjoint from every footprint that a party the residual
does not involve owns after it. -/
theorem wo_own_back (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D) (st : D.St)
    (B : P → Prop) (p : P) (s : S.Foot) (x : RItem S P V) (hp : D.owns st p s)
    (hx : x.blocks p = true) :
    ∀ mid : List (RItem S P V), WO cap D st B (x :: mid) → ∀ q', q' ≠ p →
      (∀ b ∈ x :: mid, b.blocks q' = false) → ∀ t, D.owns (thr D st (x :: mid)) q' t →
      S.Disj s t ∧ S.Disj t s := by
  intro mid
  induction mid using List.reverseRecOn with
  | nil =>
    intro hW q' hq hnb t ht
    rcases RItem.own_back D hL st x q' t (hnb x (by simp)) (by simpa [thr] using ht) with
      h | ⟨q₀, s', y, rfl⟩
    · exact ⟨D.disj st p q' s t (Ne.symm hq) hp h, D.disj st q' p t s hq h hp⟩
    · simp [RItem.blocks, RItem.lproj] at hx
  | append_singleton mid it ih =>
    intro hW q' hq hnb t ht
    rw [← List.cons_append, wo_append] at hW
    obtain ⟨hW1, hO, hG, -⟩ := hW
    have ht' : D.owns (it.own D (thr D st (x :: mid))) q' t := by
      simpa [thr, List.foldl_append] using ht
    have hnb' : ∀ b ∈ x :: mid, b.blocks q' = false := fun b hb =>
      hnb b (by simp only [List.mem_cons, List.mem_append] at hb ⊢; tauto)
    rcases RItem.own_back D hL _ it q' t (hnb it (by simp)) ht' with h | ⟨q₀, s', y, rfl⟩
    · exact ih hW1 q' hq hnb' t h
    · obtain ⟨-, hnB, hown⟩ := hG
      have hq0 : q₀ ≠ p := by
        rintro rfl
        exact hnB (Or.inr ⟨x, by simp, hx⟩)
      have hnb0 : ∀ b ∈ x :: mid, b.blocks q₀ = false := fun b hb => by
        by_contra hc
        exact hnB (Or.inr ⟨b, hb, by simpa using hc⟩)
      have h0 := ih hW1 q₀ hq0 hnb0 s' (hown s' rfl)
      have h1 := fun t' (h : D.owns (thr D st (x :: mid)) q' t') => ih hW1 q' hq hnb' t' h
      exact ⟨hL.movedL _ q' s' t s ht' h0.1 (fun t' h => (h1 t' h).1),
        hL.movedR _ q' s' t s ht' h0.2 (fun t' h => (h1 t' h).2)⟩

/-- **The state of ownership at a party**: the state after the items before the first item
that involves the party, or after the whole residual when no item involves it. A received
handover before that item has moved its footprint. -/
def posSt (D : OwnDisc S P) (st : D.St) (p : P) (t : List (RItem S P V)) : D.St :=
  match splitP (RItem.blocks p) t with
  | some (pre, _, _) => thr D st pre
  | none => thr D st t

omit [DecidableEq V] in
/-- Under a linear discipline, a footprint owned by `p` before `x` is disjoint from a footprint
owned after `x :: mid` by a party `q` that no item of `x :: mid` involves, where `x` involves `p`.
-/
theorem wo_pos_lt (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D) {st : D.St} {B : P → Prop}
    {pre mid : List (RItem S P V)} {x : RItem S P V} {p q : P} {s u : S.Foot}
    (h : WO cap D st B (pre ++ x :: mid)) (hpq : q ≠ p) (hx : x.blocks p = true)
    (hp : D.owns (thr D st pre) p s) (hq : ∀ b ∈ x :: mid, b.blocks q = false)
    (hu : D.owns (thr D st (pre ++ x :: mid)) q u) : S.Disj s u ∧ S.Disj u s := by
  rw [wo_append] at h
  rw [thr_append] at hu
  exact wo_own_back cap D hL _ _ p s x hp hx mid h.2 q hpq hq u hu

omit [DecidableEq V] in
/-- **Ownership gives disjointness on every state of the invariant**: footprints that distinct
parties own, each in the state of ownership at the party, are disjoint. -/
theorem wo_posSt_disj (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D) {st : D.St}
    {t : List (RItem S P V)} (h : WO cap D st (fun _ => False) t) {p q : P} (hpq : p ≠ q)
    {s u : S.Foot} (hs : D.owns (posSt D st p t) p s) (hu : D.owns (posSt D st q t) q u) :
    S.Disj s u := by
  cases hP : splitP (RItem.blocks p) t with
  | none =>
    cases hQ : splitP (RItem.blocks q) t with
    | none =>
      simp only [posSt, hP, hQ] at hs hu
      exact D.disj _ p q s u hpq hs hu
    | some vQ =>
      obtain ⟨preQ, xQ, postQ⟩ := vQ
      simp only [posSt, hP, hQ] at hs hu
      obtain ⟨rfl, hQ2, hQ3⟩ := splitP_eq_some hQ
      have hnone := (splitP_eq_none_iff _ _).1 hP
      exact (wo_pos_lt cap D hL h hpq hQ2 hu
        (fun b hb => hnone b (by simp only [List.mem_append]; exact .inr hb)) hs).2
  | some vP =>
    obtain ⟨preP, xP, postP⟩ := vP
    obtain ⟨hP1, hP2, hP3⟩ := splitP_eq_some hP
    cases hQ : splitP (RItem.blocks q) t with
    | none =>
      simp only [posSt, hP, hQ] at hs hu
      subst hP1
      have hnone := (splitP_eq_none_iff _ _).1 hQ
      exact (wo_pos_lt cap D hL h hpq.symm hP2 hs
        (fun b hb => hnone b (by simp only [List.mem_append]; exact .inr hb)) hu).1
    | some vQ =>
      obtain ⟨preQ, xQ, postQ⟩ := vQ
      simp only [posSt, hP, hQ] at hs hu
      obtain ⟨hQ1, hQ2, hQ3⟩ := splitP_eq_some hQ
      have heq : preP ++ xP :: postP = preQ ++ xQ :: postQ := hP1.symm.trans hQ1
      rcases List.append_eq_append_iff.1 heq with ⟨a', ha1, ha2⟩ | ⟨c', hc1, hc2⟩
      · cases a' with
        | nil =>
          simp only [List.append_nil] at ha1
          subst ha1
          exact D.disj _ p q s u hpq hs hu
        | cons y a' =>
          simp only [List.cons_append, List.cons.injEq] at ha2
          obtain ⟨rfl, -⟩ := ha2
          subst ha1
          rw [hQ1, wo_append] at h
          exact (wo_pos_lt cap D hL h.1 hpq.symm hP2 hs
            (fun b hb => hQ3 b (by simp only [List.mem_append]; exact .inr hb)) hu).1
      · cases c' with
        | nil =>
          simp only [List.append_nil] at hc1
          subst hc1
          exact D.disj _ p q s u hpq hs hu
        | cons y c' =>
          simp only [List.cons_append, List.cons.injEq] at hc2
          obtain ⟨rfl, -⟩ := hc2
          subst hc1
          rw [hP1, wo_append] at h
          exact (wo_pos_lt cap D hL h.1 hpq hQ2 hu
            (fun b hb => hP3 b (by simp only [List.mem_append]; exact .inr hb)) hs).2

omit [DecidableEq V] in
/-- A party owns the footprint of its next action in the state of ownership at the party. -/
theorem wo_nextFoot_owns (cap : Caps P) (D : OwnDisc S P) {st : D.St} {B : P → Prop}
    {c : CSt S P V} (h : WO cap D st B c.term) {p : P} {s : S.Foot}
    (hs : c.nextFoot p = some s) : D.owns (posSt D st p c.term) p s := by
  obtain ⟨pre, a, x, post, h1⟩ := CSt.nextFoot_eq_some hs
  obtain ⟨ht, -, -⟩ := splitP_eq_some h1
  simp only [posSt, h1]
  rw [ht, wo_append] at h
  exact h.2.1

omit [DecidableEq V] in
/-- **Disjointness of the next actions on every state of the ownership invariant**, also after
received handovers. Anchor: linearity of qubit ownership in Qoreo. -/
theorem CSt.nextFoot_disj_wo (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D) (st : D.St)
    (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term) {p q : P} (hpq : p ≠ q)
    (s t : S.Foot) (hs : c.nextFoot p = some s) (ht : c.nextFoot q = some t) : S.Disj s t :=
  wo_posSt_disj cap D hL h hpq (wo_nextFoot_owns cap D h hs) (wo_nextFoot_owns cap D h ht)

/-- **The adversary as owner**: the adversary owns the footprint `s` when a malicious party
owns it in the state of ownership at that party. -/
def AdvOwns (cap : Caps P) (D : OwnDisc S P) (st : D.St) (t : List (RItem S P V))
    (s : S.Foot) : Prop :=
  ∃ q, cap.mal q = true ∧ D.owns (posSt D st q t) q s

omit [DecidableEq V] in
/-- A footprint the adversary owns is disjoint from the next action of every honest party. -/
theorem CSt.advFoot_disj (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D) (st : D.St)
    (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term) {p : P}
    (hp : cap.mal p = false) (s t : S.Foot) (hs : AdvOwns cap D st c.term s)
    (ht : c.nextFoot p = some t) : S.Disj s t := by
  obtain ⟨q, hq, hqs⟩ := hs
  have hqp : q ≠ p := by
    rintro rfl
    simp [hp] at hq
  exact wo_posSt_disj cap D hL h hqp hqs (wo_nextFoot_owns cap D h ht)

/-- **Step diamond on every state of the ownership invariant**: steps of distinct parties
commute. -/
theorem CSt.pstep_diamond_wo [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term) {p q : P}
    (hpq : p ≠ q) :
    (c.pstep cap p >>= fun x => x.2.pstep cap q >>= fun y => pure (x.1 ++ y.1, y.2)) =
      (c.pstep cap q >>= fun y => y.2.pstep cap p >>= fun x => pure (x.1 ++ y.1, x.2)) :=
  CSt.pstep_diamond cap hpq c fun s t hs ht => CSt.nextFoot_disj_wo cap D hL st c h hpq s t hs ht

/-- **Diamond for the adversary as owner**: an action of the adversary on a footprint it owns
commutes with the step of every party. -/
theorem CSt.adv_pstep_diamond_wo [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P)
    (hL : LinOwn D) (st : D.St) (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term)
    (p : P) (s : S.Foot) (a : S.Act s) (hs : AdvOwns cap D st c.term s) :
    (S.place s a >>= fun n => c.pstep cap p >>= fun x => pure (n, x)) =
      (c.pstep cap p >>= fun x => S.place s a >>= fun n => pure (n, x)) := by
  by_cases hp : cap.mal p = true
  · simp [CSt.pstep_mal hp]
  · exact CSt.adv_pstep_diamond cap p c s a fun t ht =>
      CSt.advFoot_disj cap D hL st c h (by simpa using hp) s t hs ht

/-! ## Schedules up to swaps of independent events -/

/-- The state after a step of party `p`. -/
def CSt.pnext (cap : Caps P) (p : P) (c : CSt S P V) : T (CSt S P V) :=
  (fun x => x.2) <$> c.pstep cap p

/-- A step of a party has no observation. -/
theorem CSt.pstep_eq [LawfulMonad T] (cap : Caps P) (p : P) (c : CSt S P V) :
    c.pstep cap p = c.pnext cap p >>= fun c' => pure ([], c') := by
  have h := CSt.pstep_spec cap p c
  cases h <;> (rename_i hM; simp [CSt.pnext, hM])

/-- Independence of events: steps of distinct parties. -/
inductive StepInd : CEv S P → CEv S P → Prop
  | step (p q : P) : p ≠ q → StepInd (.step p) (.step q)

omit [DecidableEq P] [DecidableEq V] in
/-- No event is independent of itself. -/
theorem StepInd.irrefl (a : CEv S P) : ¬ StepInd a a := by
  intro h
  cases h with
  | step p q hpq => exact hpq rfl

/-- Independent events commute at the states of the ownership invariant. -/
theorem conc_commAt [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term) {e e' : CEv S P}
    (hi : StepInd e e') : CommAt (CSt.step cap) e e' c := by
  cases hi with
  | step p q hpq =>
    have hd := CSt.pstep_diamond_wo cap D hL st c h hpq
    have := congrArg (fun m => m >>= fun z =>
      pure (([] : List (Obs S P)), ([] : List (Obs S P)), z.2)) hd
    change (c.pstep cap p >>= fun a => a.2.pstep cap q >>= fun b => pure (a.1, b.1, b.2)) =
      (c.pstep cap q >>= fun b => b.2.pstep cap p >>= fun a => pure (a.1, b.1, a.2))
    simp only [CSt.pstep_eq, bind_assoc, pure_bind] at this ⊢
    exact this

/-- **Run equivalence of a schedule and its permutation by independent swaps**: two schedules
of the concurrent choreography related by swaps of adjacent steps of distinct parties give the
same computation of the final state, from every state of the ownership invariant. -/
theorem concSys_exec_swapEq [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) {l l' : List (CEv S P)} (hsw : SwapEq StepInd l l') (c : CSt S P V)
    (h : WO cap D st (fun _ => False) c.term) :
    exec (CSt.step cap) l c = exec (CSt.step cap) l' c :=
  exec_eq_of_swapEq (wo_step cap D st) (fun t _ _ ht hi => conc_commAt cap D hL st t ht hi)
    hsw c h

/-- Two schedules with the same projection on every pair of dependent events give the same
computation of the final state. -/
theorem concSys_exec_proj [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) {l l' : List (CEv S P)}
    (hl : ∀ a b, ¬ StepInd a b → pairProj a b l = pairProj a b l') (c : CSt S P V)
    (h : WO cap D st (fun _ => False) c.term) :
    exec (CSt.step cap) l c = exec (CSt.step cap) l' c :=
  exec_eq_of_proj StepInd.irrefl (wo_step cap D st)
    (fun t _ _ ht hi => conc_commAt cap D hL st t ht hi) hl c h

omit [DecidableEq P] [DecidableEq V] in
/-- The final state of a run is the state of the run with its outputs. -/
theorem exec_eq_runEvs [LawfulMonad T] {τ E O : Type} (X : SysH T τ E O) (l : List E) :
    ∀ t : τ, exec X.step l t = (fun x => x.2) <$> (runEvs X l).run t := by
  induction l with
  | nil => intro t; simp [exec, runEvs]
  | cons e l ih => intro t; simp [exec, runEvs, ih]

omit [DecidableEq P] [DecidableEq V] in
/-- With no malicious party, a choreography consisting of actions is honest. -/
theorem honL_map_act (cap : Caps P) (hm : ∀ p, cap.mal p = false) (c : List (CAct S P V)) :
    CStm.honL cap (c.map .act) := by
  induction c with
  | nil => trivial
  | cons a c ih => exact ⟨fun q _ _ _ => hm q, ih⟩

/-- **Existence of a sequential representative**: a schedule with the projections of the
schedule in the order of the choreography on every pair of dependent events gives the stores
of the centralised run, for a well-owned choreography without malicious parties. -/
theorem concSys_sched_seq [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (hL : LinOwn D) (st en : D.St) (c : List (CAct S P V))
    (σ : P → V → ℕ) (ho : CStm.OwnedL D st en (c.map .act)) (l : List (CEv S P))
    (hl : ∀ a b, ¬ StepInd a b → pairProj a b l = pairProj a b (c.flatMap CAct.sched)) :
    (fun x => x.store) <$> exec (CSt.step cap) l (concSys cap c σ).init = (toI c σ).run := by
  have hw : WO cap D st (fun _ => False) (concSys cap c σ).init.term := by
    have := wo_init cap D st en (c.map .act) ho (honL_map_act cap hm c)
    simpa [concSys,
      show (CStm.item ∘ CStm.act : CAct S P V → RItem S P V) = RItem.act from rfl] using this
  rw [concSys_exec_proj cap D hL st hl _ hw, ← concSys_sched_run cap hm c σ]
  have := exec_eq_runEvs (concSys cap c σ) (c.flatMap CAct.sched) (concSys cap c σ).init
  simp only [concSys, concSysR_step] at this ⊢
  rw [this]
  simp

/-! ## Invariants of the step relation, integrity labels and tampering -/

omit [DecidableEq V] in
/-- A step with no effect preserves the step relation and an invariant `Q` of the residual, in the
form of a computation shared by both systems. -/
theorem stepRelH_pure_inv [LawfulMonad T] (cap : Caps P) (Q : List (RItem S P V) → Prop)
    (o : List (Obs S P)) {d : DSt S P V} {c : CSt S P V} (h : ConcRel cap d c)
    (hq : Q c.term) :
    ∃ (ι : Type) (m : T ι) (o' : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → CSt S P V),
      (pure (o, d) : T _) = m >>= (fun i => pure (o' i, t' i)) ∧
      (pure (o, c) : T _) = m >>= (fun i => pure (o' i, u' i)) ∧
        ∀ i, ConcRel cap (t' i) (u' i) ∧ Q (u' i).term :=
  ⟨PUnit, pure (), fun _ => o, fun _ => d, fun _ => c, by simp, by simp, fun _ => ⟨h, hq⟩⟩

/-- **What the step relation preserves**: the projection theorem, step form, with an invariant
of the residual. Every property of the residual that structural steps (`TStep`) preserve is
carried by the step relation between the distributed system and the concurrent
choreography. -/
theorem stepRelH_dist_concR_inv [LawfulMonad T] (cap : Caps P) (t : List (RItem S P V))
    (σ : P → V → ℕ) (Q : List (RItem S P V) → Prop)
    (hQ : ∀ t t', TStep cap t t' → Q t → Q t') :
    StepRelH (distSysR cap t σ) (concSysR cap t σ) (fun d c => ConcRel cap d c ∧ Q c.term) := by
  rintro d c0 e ⟨h, hq⟩
  cases e with
  | step p =>
    obtain ⟨ι, m, d', c', h1, h2, h3⟩ := pstep_rel_tstep cap h p
    exact ⟨ι, m, fun _ => [], d', c', h1, h2, fun i => ⟨(h3 i).1, hQ _ _ (h3 i).2 hq⟩⟩
  | deliver s r =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    rcases take_rel cap h s r (fun _ => true) with ⟨h1, h2⟩ | ⟨d', t, m, h1, h2, h3⟩
    · simp only [ite_true] at h2
      rw [h1, h2]
      exact stepRelH_pure_inv cap Q _ h hq
    · simp only [ite_true] at h2
      rw [h1, h2]
      exact stepRelH_pure_inv cap Q _ h3 (hQ _ _ (moveOpen_tstep cap h2) hq)
  | read s r =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    have hg : (fun m : IPay S => if (!IPay.isRes m) = true then Stage.inb else Stage.lost) =
        fun m => if IPay.isRes m = true then Stage.lost else Stage.inb := by
      funext m
      cases IPay.isRes m <;> rfl
    split
    · rcases take_rel cap h s r (fun m => !IPay.isRes m) with ⟨h1, h2⟩ | ⟨d', t, m, h1, h2, h3⟩
      · rw [hg] at h2
        rw [h1, h2]
        exact stepRelH_pure_inv cap Q _ h hq
      · rw [hg] at h2
        rw [h1, h2]
        exact stepRelH_pure_inv cap Q _ h3 (hQ _ _ (moveOpen_tstep cap h2) hq)
    · exact stepRelH_pure_inv cap Q _ h hq
  | drop s r =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    split
    · rcases take_rel cap h s r (fun _ => false) with ⟨h1, h2⟩ | ⟨d', t, m, h1, h2, h3⟩
      · simp only [Bool.false_eq_true, ite_false] at h2
        rw [h1, h2]
        exact stepRelH_pure_inv cap Q _ h hq
      · simp only [Bool.false_eq_true, ite_false] at h2
        rw [h1, h2]
        exact stepRelH_pure_inv cap Q _ h3 (hQ _ _ (moveOpen_tstep cap h2) hq)
    · exact stepRelH_pure_inv cap Q _ h hq
  | inject s r m =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    split
    · exact stepRelH_pure_inv cap Q _ (inject_rel cap h s r m (by assumption)) hq
    · exact stepRelH_pure_inv cap Q _ h hq
  | adv s a =>
    exact ⟨ℕ, S.place s a, fun n => [.outc n], fun _ => d, fun _ => c0, rfl, rfl,
      fun _ => ⟨h, hq⟩⟩

/-- **The step relation preserves ownership**: the distributed system of the projections and
the concurrent choreography are related at every event by `ConcRel` and the ownership
invariant of the residual. -/
theorem stepRelH_dist_concR_wo [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (st : D.St)
    (t : List (RItem S P V)) (σ : P → V → ℕ) :
    StepRelH (distSysR cap t σ) (concSysR cap t σ)
      (fun d c => ConcRel cap d c ∧ WO cap D st (fun _ => False) c.term) :=
  stepRelH_dist_concR_inv cap t σ _ (fun _ _ hs h => wo_tstep cap D st hs h)

mutual
/-- The selections of the statement, in every branch, travel on channels with integrity: the
adversary does not tamper (`tam`) on a channel from a decider to a party of its selection. -/
def CStm.selAuth (tam : P → P → Bool) : CStm S P V → Prop
  | .act _ => True
  | .ite p _ sel c₁ c₂ => (∀ r ∈ sel, tam p r = false) ∧ CStm.selAuthL tam c₁ ∧
      CStm.selAuthL tam c₂
/-- The selections of the statements travel on channels with integrity. -/
def CStm.selAuthL (tam : P → P → Bool) : List (CStm S P V) → Prop
  | [] => True
  | s :: c => CStm.selAuth tam s ∧ CStm.selAuthL tam c
end

/-- The selections of the item travel on channels with integrity. -/
def RItem.selAuth (tam : P → P → Bool) : RItem S P V → Prop
  | .ite p b sel c₁ c₂ => CStm.selAuth tam (.ite p b sel c₁ c₂)
  | .smsg _ q r _ _ _ => tam q r = false
  | _ => True

/-- **Integrity of the selections**: the label `tam s r` marks the channels on which the
adversary replaces values, and no selection of the residual travels on such a channel. -/
def SelAuth (tam : P → P → Bool) (t : List (RItem S P V)) : Prop := ∀ it ∈ t, it.selAuth tam

omit [DecidableEq P] [DecidableEq V] in
/-- If the statements carry their selections on channels with integrity, then so does the residual
of their items. -/
theorem selAuth_map_item (tam : P → P → Bool) (c : List (CStm S P V))
    (h : CStm.selAuthL tam c) : SelAuth tam (c.map CStm.item) := by
  induction c with
  | nil => intro it hit; simp at hit
  | cons s c ih =>
    simp only [CStm.selAuthL] at h
    intro it hit
    simp only [List.map_cons, List.mem_cons] at hit
    rcases hit with rfl | hit
    · cases s with
      | act a => trivial
      | ite p b sel c₁ c₂ => exact h.1
    · exact ih h.2 it hit

omit [DecidableEq V] in
/-- The items that replace a decided conditional carry their selections on channels with integrity
when the conditional does. -/
theorem selAuth_decided (tam : P → P → Bool) (p : P) (bit : Bool) (b : (V → ℕ) → Bool)
    (sel : List P) (c₁ c₂ : List (CStm S P V))
    (h : CStm.selAuth tam (.ite p b sel c₁ c₂ : CStm S P V)) :
    SelAuth tam (decided p bit sel c₁ c₂) := by
  simp only [CStm.selAuth] at h
  obtain ⟨h1, h2, h3⟩ := h
  intro it hit
  cases bit <;> simp only [decided, Bool.false_eq_true, ite_true, ite_false, List.mem_append,
    List.mem_map] at hit
  · rcases hit with ⟨r, hr, rfl⟩ | hit
    · exact h1 r hr
    · exact selAuth_map_item tam c₂ h3 it (by simpa using hit)
  · rcases hit with (⟨r, hr, rfl⟩ | hit) | ⟨r, hr, rfl⟩
    · exact h1 r hr
    · exact selAuth_map_item tam c₁ h2 it (by simpa using hit)
    · trivial

omit [DecidableEq V] in
/-- Structural steps preserve the integrity of the selections. -/
theorem selAuth_tstep (cap : Caps P) (tam : P → P → Bool) {t t' : List (RItem S P V)}
    (hs : TStep cap t t') (h : SelAuth tam t) : SelAuth tam t' := by
  cases hs with
  | refl => exact h
  | rw p _ pre x xs post hp hs hrw =>
    obtain ⟨rfl, -, -⟩ := splitP_eq_some hs
    have hx : x.selAuth tam := h x (by simp)
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | hit
    · exact h it (by simp [hit])
    · cases hrw with
      | op s a x => simp at hit
      | send a r x σ he => simp only [List.mem_singleton] at hit; subst hit; trivial
      | inj a q x m he hmq => simp only [List.mem_singleton] at hit; subst hit; trivial
      | recv q m x => simp only [List.mem_singleton] at hit; subst hit; trivial
      | dec b sel c₁ c₂ bit => exact selAuth_decided tam p bit b sel c₁ c₂ hx it hit
      | srecv q b n dd => simp only [List.mem_singleton] at hit; subst hit; exact hx
      | jmp k => simp at hit
    · exact h it (by simp [hit])
  | mv s r _ pre q r' m x post g hs =>
    obtain ⟨rfl, -, -⟩ := splitP_eq_some hs
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hit | rfl | hit
    · exact h it (by simp [hit])
    · trivial
    · exact h it (by simp [hit])
  | smv s r _ pre q r' b n dd post g hs =>
    obtain ⟨rfl, -, -⟩ := splitP_eq_some hs
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hit | rfl | hit
    · exact h it (by simp [hit])
    · exact h (.smsg .fly q r' b n dd) (by simp)
    · exact h it (by simp [hit])

/-- The payload after the adversary replaces a value by its image under `f`. A token and the
handover of a footprint are not replaced. -/
def tamperPay (f : ℕ → ℕ) : IPay S → IPay S
  | .val v => .val (f v)
  | m => m

/-- The residual after the adversary tampers with the first undelivered message from `s` to
`r`, when it is in flight. -/
def tamperOpen (s r : P) (f : ℕ → ℕ) (t : List (RItem S P V)) : List (RItem S P V) :=
  match splitP (RItem.openOn s r) t with
  | some (pre, .msg .fly q r' m x, post) => pre ++ .msg .fly q r' (tamperPay f m) x :: post
  | _ => t

/-- The router after the adversary tampers with the first message in flight from `s` to `r`,
when the channel is not cut. -/
def DSt.tamper (s r : P) (f : ℕ → ℕ) (d : DSt S P V) : DSt S P V :=
  if d.cut (s, r) then d
  else { d with queue := (Function.update d.queue (s, r)
    ((d.queue (s, r)).modifyHead (tamperPay f))) }

/-- The events with tampering: an event of `CEv`, or the replacement of the value in flight
on the channel from `s` to `r` by its image under `f`. -/
inductive TEv (S : InstrSig T) (P : Type) : Type where
  /-- An event of the systems without tampering. -/
  | ev (e : CEv S P)
  /-- Replace the first value in flight from `s` to `r` by its image under `f`. -/
  | tamper (s r : P) (f : ℕ → ℕ)

/-- One activation of the concurrent choreography with tampering on the channels of `tam`. -/
def CSt.tstep (cap : Caps P) (tam : P → P → Bool) :
    TEv S P → StateT (CSt S P V) T (List (Obs S P))
  | .ev e => CSt.step cap e
  | .tamper s r f => fun c =>
      pure ([], if tam s r then { c with term := tamperOpen s r f c.term } else c)

/-- One activation of the distributed system with tampering on the channels of `tam`. -/
def DSt.tstep (cap : Caps P) (tam : P → P → Bool) :
    TEv S P → StateT (DSt S P V) T (List (Obs S P))
  | .ev e => DSt.step cap e
  | .tamper s r f => fun d => pure ([], if tam s r then d.tamper s r f else d)

/-- The concurrent choreography with tampering from the residual `t` and the stores `σ`. -/
def concSysT (cap : Caps P) (tam : P → P → Bool) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    SysH T (CSt S P V) (TEv S P) (List (Obs S P)) :=
  ⟨(concSysR cap t σ).init, CSt.tstep cap tam⟩

/-- The distributed system with tampering of the projections of the residual `t`. -/
def distSysT (cap : Caps P) (tam : P → P → Bool) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    SysH T (DSt S P V) (TEv S P) (List (Obs S P)) :=
  ⟨(distSysR cap t σ).init, DSt.tstep cap tam⟩

omit [DecidableEq V] in
/-- Tampering with a message preserves the integrity of the selections of the residual. -/
theorem selAuth_tamper (tam : P → P → Bool) (s r : P) (f : ℕ → ℕ) {t : List (RItem S P V)}
    (h : SelAuth tam t) : SelAuth tam (tamperOpen s r f t) := by
  unfold tamperOpen
  split
  · rename_i pre q r' m x post heq
    obtain ⟨rfl, -, -⟩ := splitP_eq_some heq
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hit | rfl | hit
    · exact h it (by simp [hit])
    · trivial
    · exact h it (by simp [hit])
  · exact h

omit [DecidableEq V] in
/-- **Tampering preserves the relation**: on a channel that carries no selection, the
replacement of the value in flight in the router is the replacement of the payload of the first
message in flight in the residual. -/
theorem tamper_rel (cap : Caps P) (tam : P → P → Bool) {d : DSt S P V} {c : CSt S P V}
    (h : ConcRel cap d c) (hsel : SelAuth tam c.term) (s r : P) (f : ℕ → ℕ)
    (htam : tam s r = true) :
    ConcRel cap (d.tamper s r f) { c with term := tamperOpen s r f c.term } := by
  cases hs : splitP (RItem.openOn s r) c.term with
  | none =>
    have hno := (splitP_eq_none_iff _ _).1 hs
    have hq : d.queue (s, r) = [] := by
      rw [h.queue]
      grind [RItem.openOn, chanPays_eq_nil]
    have e1 : tamperOpen s r f c.term = c.term := by simp [tamperOpen, hs]
    have e2 : d.tamper s r f = d := by
      unfold DSt.tamper
      split
      · rfl
      · have : Function.update d.queue (s, r) ((d.queue (s, r)).modifyHead (tamperPay f)) =
            d.queue := by
          rw [hq]
          funext ch
          by_cases hch : ch = (s, r)
          · subst hch; simp [hq]
          · simp [Function.update_of_ne hch]
        rw [this]
    rw [e1, e2]
    exact h
  | some v =>
    obtain ⟨pre, it, post⟩ := v
    obtain ⟨ht, hb, hpre⟩ := splitP_eq_some hs
    cases it with
    | act a => simp [RItem.openOn] at hb
    | ite p b sel c₁ c₂ => simp [RItem.openOn] at hb
    | jmp p k => simp [RItem.openOn] at hb
    | smsg g q r' b n dd =>
      have hb' : (g = .fly ∨ g = .lost) ∧ q = s ∧ r' = r := by simpa [RItem.openOn] using hb
      obtain ⟨-, rfl, rfl⟩ := hb'
      have := hsel (.smsg g q r' b n dd) (by simp [ht])
      simp [RItem.selAuth, htam] at this
    | msg g q r' m x =>
      have hb' : (g = .fly ∨ g = .lost) ∧ q = s ∧ r' = r := by simpa [RItem.openOn] using hb
      obtain ⟨hg, rfl, rfl⟩ := hb'
      have hpl : ∀ g', (g' = Stage.fly ∨ g' = Stage.lost) → chanPays g' q r' pre = [] := by
        intro g' hg'
        grind [RItem.openOn, chanPays_eq_nil]
      rcases hg with rfl | rfl
      · have hord := h.ord q r'
        rw [ht] at hord
        have hrk : (RItem.msg .fly q r' m x : RItem S P V).rank q r' = some 2 := by
          simp [RItem.rank]
        have hpost := ord_post hord hrk
        have hpostl : chanPays .lost q r' post = [] :=
          chanPays_eq_nil _ _ _ _
            (fun m' x' hm => by have := hpost _ hm; simp [RItem.rank] at this)
            (fun b' n' dd' hm => by have := hpost _ hm; simp [RItem.rank] at this)
        have hcut : d.cut (q, r') = false := by
          rw [h.cut, ht]
          simp [chanPays_cons_msg, hpl, hpostl]
        have hq : d.queue (q, r') = m :: chanPays .fly q r' post := by
          rw [h.queue, ht]
          simp [chanPays_cons_msg, hpl]
        have e1 : tamperOpen q r' f c.term =
            pre ++ .msg .fly q r' (tamperPay f m) x :: post := by simp [tamperOpen, hs]
        have e2 : d.tamper q r' f = { d with queue := (Function.update d.queue (q, r')
            (tamperPay f m :: chanPays .fly q r' post)) } := by
          simp [DSt.tamper, hcut, hq]
        rw [e1, e2]
        refine ⟨?_, h.store, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          have := h.prog p hp
          rw [ht] at this
          simpa [RItem.lproj] using this
        · intro s₁ r₁
          by_cases he : (s₁, r₁) = (q, r')
          · cases he
            simp [chanPays_cons_msg, hpl]
          · have := h.queue s₁ r₁
            rw [ht] at this
            have hne : ¬ (q = s₁ ∧ r' = r₁) := by
              rintro ⟨rfl, rfl⟩
              exact he rfl
            simpa [Function.update_of_ne he, chanPays_cons_msg, hne] using this
        · intro s₁ r₁
          have := h.inbox s₁ r₁
          rw [ht] at this
          simpa [chanPays_cons_msg] using this
        · intro s₁ r₁
          have := h.cut s₁ r₁
          rw [ht] at this
          simpa [chanPays_cons_msg] using this
        · intro s₁ r₁
          have := h.ord s₁ r₁
          rw [ht] at this
          have hrk : (RItem.msg .fly q r' (tamperPay f m) x : RItem S P V).rank s₁ r₁ =
              (RItem.msg .fly q r' m x : RItem S P V).rank s₁ r₁ := rfl
          simpa only [List.filterMap_append, List.filterMap_cons, hrk] using this
        · intro it hit
          simp only [List.mem_append, List.mem_cons] at hit
          rcases hit with hit | rfl | hit
          · exact h.wf it (by simp [ht, hit])
          · exact h.wf (.msg .fly q r' m x) (by simp [ht])
          · exact h.wf it (by simp [ht, hit])
      · have hcut : d.cut (q, r') = true := by
          rw [h.cut, ht]
          simp [chanPays_cons_msg, hpl]
        have e1 : tamperOpen q r' f c.term = c.term := by simp [tamperOpen, hs]
        have e2 : d.tamper q r' f = d := by simp [DSt.tamper, hcut]
        rw [e1, e2]
        exact h

/-- **The projection theorem with tampering, step form**: when no selection travels on a
channel the adversary tampers on, the distributed system and the concurrent choreography with
tampering are related at every event by `ConcRel` and the integrity of the selections. A read
copies a value and intercepts a handover; tampering replaces a value and leaves a handover as
it is. -/
theorem stepRelH_dist_concT [LawfulMonad T] (cap : Caps P) (tam : P → P → Bool)
    (t : List (RItem S P V)) (σ : P → V → ℕ) :
    StepRelH (distSysT cap tam t σ) (concSysT cap tam t σ)
      (fun d c => ConcRel cap d c ∧ SelAuth tam c.term) := by
  rintro d c e ⟨h, hq⟩
  cases e with
  | ev e =>
    exact stepRelH_dist_concR_inv cap t σ _ (fun _ _ hs h => selAuth_tstep cap tam hs h)
      d c e ⟨h, hq⟩
  | tamper s r f =>
    simp only [distSysT, concSysT, DSt.tstep, CSt.tstep, StateT.run]
    by_cases htam : tam s r = true
    · simp only [htam, ite_true]
      exact stepRelH_pure_inv cap (SelAuth tam) _ (tamper_rel cap tam h hq s r f htam)
        (selAuth_tamper tam s r f hq)
    · simp only [htam, Bool.false_eq_true, ite_false]
      exact stepRelH_pure_inv cap (SelAuth tam) _ h hq

/-- **The projection theorem with tampering**: for a well-formed choreography with conditionals
whose selections travel on channels with integrity, no environment over `T` distinguishes the
distributed system of the projections from the concurrent choreography, when the adversary
also replaces values in flight on the channels of `tam`. -/
theorem distSysT_obsEq_concSysT [LawfulMonad T] (cap : Caps P) (tam : P → P → Bool)
    (c : List (CStm S P V)) (hc : CStm.WFs c) (hs : CStm.selAuthL tam c) (σ : P → V → ℕ)
    :
    ObsEqH (distSysT cap tam (c.map CStm.item) σ) (concSysT cap tam (c.map CStm.item) σ) :=
  obsEqH_of_stepRelH ⟨concRel_initC cap c hc σ, selAuth_map_item tam c hs⟩
    (stepRelH_dist_concT cap tam _ σ)

end CatCrypt.Crypto.Choreography.Instr.Conc
