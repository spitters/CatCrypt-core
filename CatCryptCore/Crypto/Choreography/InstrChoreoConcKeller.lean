/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcIndep
public import CatCryptCore.Crypto.Choreography.SchedKellerTerminal

/-!
# The concurrent system of a choreography as a semantics over its control shapes

The residual of a choreography with payloads erased is a deterministic control system whose events
are the steps and the deliveries; the concurrent system is a semantics over it.

## Main definitions

* `CEv.isSD`, `SDEv`: the steps of parties and the deliveries.
* `RItem.erase`, `CSt.sh`: an item with its payload erased, and the shape of a state.
* `stepCtl`, `evCtl`, `shStep`, `effB`: the control system on shapes.
* `WFR`, `NoCondR`, `JR`: the shape invariants (senders in order, no conditional).
* `repFirst`, `stepItem`, `movedL`: the control steps as rewrites of a first item.
* `concInv`: the invariant of states, the ownership invariant and `JR` of the shape.
* `CAct.schedSD`: the schedule of a statement as steps and deliveries.

## Main results

* `jR_shStep`: `JR` is preserved by enabled events.
* `repFirst_diamond`, `evCtl_diamond`: distinct enabled events of a shape commute and stay
  enabled.
* `concSys_keller`: the control system of shapes is a Keller system on `JR`.
* `concSys_sem_shape`, `concSys_sem_det`, `concSys_sem_idle`: the fields `shape`, `det` and
  `idle` of `Sem` for the concurrent system without malicious parties.
* `concSys_sem_of_comm`: the concurrent system is a semantics over the shapes, given `comm`.
* `CSt.mv_pstep_at`, `commAt_step_deliver`: a step of a party and a delivery enabled at the
  shape commute.
* `concSys_sem_comm`, `concSys_sem`: the field `comm`, and the concurrent system without
  malicious parties as a semantics over the control system of shapes.
* `shRun_sched_aux`, `terminal_of_done`: the schedule in the order of the choreography ends at
  a terminal shape.
* `concSys_sched_terminal`: every schedule of steps and deliveries that ends at a terminal
  shape gives the stores of the centralised run.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open CatCrypt.Crypto.Choreography.Sched

variable {T : Type → Type} [Monad T] {S : InstrSig T} {P V : Type}

/-! ## Events and shapes -/

/-- The event is the step of a party or a delivery. -/
def CEv.isSD : CEv S P → Bool
  | .step _ => true
  | .deliver _ _ => true
  | _ => false

/-- The steps of parties and the deliveries. -/
abbrev SDEv (S : InstrSig T) (P : Type) := {e : CEv S P // e.isSD = true}

/-- The item with its payload erased: a message carries the token, a selection the second
branch. -/
def RItem.erase : RItem S P V → RItem S P V
  | .act a => .act a
  | .msg g q r _ x => .msg g q r .tok x
  | .ite p b sel c₁ c₂ => .ite p b sel c₁ c₂
  | .smsg g q r _ n dd => .smsg g q r false n dd
  | .jmp r k => .jmp r k

/-- The shape of a state: its residual with payloads erased. -/
def CSt.sh (c : CSt S P V) : List (RItem S P V) := c.term.map RItem.erase

variable [DecidableEq P]

/-- The control step of party `p` on a shape: a placed action is removed, a communication of
the sender `p` goes in flight, a delivered message is received; `none` when the party is
malicious or its first item is none of these. -/
def stepCtl (cap : Caps P) (p : P) (t : List (RItem S P V)) : Option (List (RItem S P V)) :=
  if cap.mal p then none
  else
    match splitP (RItem.blocks p) t with
    | some (pre, .act (.op _ _ _ _), post) => some (pre ++ post)
    | some (pre, .act a, post) =>
        match a.ends with
        | some (q, r, x) => if p = q then some (pre ++ .msg .fly q r .tok x :: post) else none
        | none => none
    | some (pre, .msg .inb q r m x, post) => some (pre ++ .msg .done q r m x :: post)
    | _ => none

/-- The control step of an event on a shape: the step of a party (`stepCtl`), the delivery of
the first message in flight of a channel; `none` when the event is not enabled. -/
def evCtl (cap : Caps P) : CEv S P → List (RItem S P V) → Option (List (RItem S P V))
  | .step p, t => stepCtl cap p t
  | .deliver s r, t => (moveOpen s r (fun _ => .inb) t).map Prod.fst
  | _, _ => none

/-- The transition of the control system: the control step, or the shape itself when the event
is not enabled. -/
def shStep (cap : Caps P) (e : SDEv S P) (t : List (RItem S P V)) : List (RItem S P V) :=
  (evCtl cap e.1 t).getD t

/-- The event is enabled at the shape. -/
def effB (cap : Caps P) (t : List (RItem S P V)) (e : SDEv S P) : Bool :=
  (evCtl cap e.1 t).isSome

/-! ## Shape invariants -/

/-- A message is sent by a party that the predicate `B` does not hold of. -/
def RItem.SndOK (B : P → Prop) : RItem S P V → Prop
  | .msg _ q _ _ _ => ¬ B q
  | _ => True

/-- Every message of the list is sent by a party that no item before it involves, `B` holding
of the parties involved before the list. -/
def WFRB : (P → Prop) → List (RItem S P V) → Prop
  | _, [] => True
  | B, it :: t => it.SndOK B ∧ WFRB (fun u => B u ∨ it.blocks u = true) t

/-- **Senders in order**: no item before a message involves its sender. -/
def WFR (t : List (RItem S P V)) : Prop := WFRB (fun _ => False) t

/-- The item is a statement or a message. -/
def RItem.isAM : RItem S P V → Bool
  | .act _ => true
  | .msg .. => true
  | _ => false

/-- **No conditional**: the shape has no conditional, selection or skip. -/
def NoCondR (t : List (RItem S P V)) : Prop := ∀ it ∈ t, it.isAM = true

/-- The invariant of shapes: senders in order and no conditional. -/
def JR (t : List (RItem S P V)) : Prop := WFR t ∧ NoCondR t

/-! ## Erasure -/

/-- Erasure keeps the parties an item involves. -/
@[simp] theorem RItem.blocks_erase (p : P) (it : RItem S P V) :
    it.erase.blocks p = it.blocks p := by
  cases it <;> rfl

/-- Erasure keeps the open messages of a channel. -/
@[simp] theorem RItem.openOn_erase (s r : P) (it : RItem S P V) :
    it.erase.openOn s r = it.openOn s r := by
  cases it <;> rfl

omit [DecidableEq P] in
/-- Erasure keeps the kind of an item. -/
@[simp] theorem RItem.isAM_erase (it : RItem S P V) : it.erase.isAM = it.isAM := by
  cases it <;> rfl

/-- `splitP` along a map that keeps the predicate. -/
theorem splitP_map {α β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    splitP f (l.map g) =
      (splitP (fun a => f (g a)) l).map fun v => (v.1.map g, g v.2.1, v.2.2.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f (g a) <;> simp_all [splitP, Option.map_map, Function.comp_def]

/-- `splitP` of a party on an erased residual. -/
theorem splitP_blocks_erase (p : P) (t : List (RItem S P V)) :
    splitP (RItem.blocks p) (t.map RItem.erase) =
      (splitP (RItem.blocks p) t).map fun v =>
        (v.1.map RItem.erase, v.2.1.erase, v.2.2.map RItem.erase) := by
  rw [splitP_map]
  simp

/-- `splitP` of a channel on an erased residual. -/
theorem splitP_openOn_erase (s r : P) (t : List (RItem S P V)) :
    splitP (RItem.openOn s r) (t.map RItem.erase) =
      (splitP (RItem.openOn s r) t).map fun v =>
        (v.1.map RItem.erase, v.2.1.erase, v.2.2.map RItem.erase) := by
  rw [splitP_map]
  simp

/-- The delivery on an erased residual is the erasure of the delivery. -/
theorem moveOpen_erase (s r : P) (g : Stage) (t : List (RItem S P V)) :
    (moveOpen s r (fun _ => g) (t.map RItem.erase)).map Prod.fst =
      (moveOpen s r (fun _ => g) t).map fun v => v.1.map RItem.erase := by
  rw [moveOpen_eq, moveOpen_eq, splitP_openOn_erase]
  cases splitP (RItem.openOn s r) t with
  | none => rfl
  | some v =>
    obtain ⟨a, y, b⟩ := v
    cases y with
    | msg g' q r' m x => cases g' <;> simp [RItem.moved, RItem.erase]
    | smsg g' q r' b n dd => cases g' <;> simp [RItem.moved, RItem.erase]
    | act => simp [RItem.moved, RItem.erase]
    | ite => simp [RItem.moved, RItem.erase]
    | jmp => simp [RItem.moved, RItem.erase]

/-! ## The invariant `WFR` -/

omit [DecidableEq P] in
/-- `SndOK` is antitone in the predicate. -/
theorem RItem.sndOK_mono {B B' : P → Prop} (h : ∀ u, B' u → B u) (it : RItem S P V)
    (hk : it.SndOK B) : it.SndOK B' := by
  cases it <;> grind [RItem.SndOK]

/-- `WFRB` is antitone in the predicate. -/
theorem wfrB_mono (t : List (RItem S P V)) :
    ∀ (B B' : P → Prop), (∀ u, B' u → B u) → WFRB B t → WFRB B' t := by
  induction t with
  | nil => simp [WFRB]
  | cons it t ih =>
    intro B B' h hw
    exact ⟨RItem.sndOK_mono h it hw.1, ih _ _ (fun u hu => hu.imp (h u) id) hw.2⟩

/-- An item of a list satisfying `WFRB` is sent by a party no earlier item involves. -/
theorem wfrB_mid (B : P → Prop) (pre : List (RItem S P V)) (it : RItem S P V)
    (post : List (RItem S P V)) (h : WFRB B (pre ++ it :: post)) :
    it.SndOK (fun u => B u ∨ ∃ b ∈ pre, b.blocks u = true) := by
  induction pre generalizing B with
  | nil => exact RItem.sndOK_mono (by simp) it h.1
  | cons b pre ih =>
    refine RItem.sndOK_mono ?_ it (ih _ h.2)
    grind

/-- Removing an item keeps `WFRB`. -/
theorem wfrB_remove (B : P → Prop) (pre : List (RItem S P V)) (it : RItem S P V)
    (post : List (RItem S P V)) (h : WFRB B (pre ++ it :: post)) : WFRB B (pre ++ post) := by
  induction pre generalizing B with
  | nil => exact wfrB_mono post _ _ (fun u hu => Or.inl hu) h.2
  | cons b pre ih => exact ⟨h.1, ih _ h.2⟩

/-- Replacing an item by one that involves fewer parties, and whose sender no earlier item
involves, keeps `WFRB`. -/
theorem wfrB_replace (B : P → Prop) (pre : List (RItem S P V)) (it it' : RItem S P V)
    (post : List (RItem S P V)) (h : WFRB B (pre ++ it :: post))
    (hb : ∀ u, it'.blocks u = true → it.blocks u = true)
    (hs : it'.SndOK (fun u => B u ∨ ∃ b ∈ pre, b.blocks u = true)) :
    WFRB B (pre ++ it' :: post) := by
  induction pre generalizing B with
  | nil =>
    refine ⟨RItem.sndOK_mono (by simp) it' hs, wfrB_mono post _ _ ?_ h.2⟩
    grind
  | cons b pre ih =>
    refine ⟨h.1, ih _ h.2 (RItem.sndOK_mono ?_ it' hs)⟩
    grind

/-! ## Preservation of the shape invariant -/

/-- Replacing an item by a statement or a message that involves fewer parties, and whose sender
no earlier item involves, keeps `JR`. -/
theorem jR_replace (pre : List (RItem S P V)) (it it' : RItem S P V) (post : List (RItem S P V))
    (hJ : JR (pre ++ it :: post)) (hb : ∀ u, it'.blocks u = true → it.blocks u = true)
    (hs : it'.SndOK (fun u => False ∨ ∃ b ∈ pre, b.blocks u = true)) (ha : it'.isAM = true) :
    JR (pre ++ it' :: post) := by
  refine ⟨wfrB_replace _ pre it it' post hJ.1 hb hs, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact hJ.2 x (by simp [hx])
  · exact ha
  · exact hJ.2 x (by simp [hx])

/-- Removing an item keeps `JR`. -/
theorem jR_remove (pre : List (RItem S P V)) (it : RItem S P V) (post : List (RItem S P V))
    (hJ : JR (pre ++ it :: post)) : JR (pre ++ post) := by
  refine ⟨wfrB_remove _ pre it post hJ.1, fun x hx => hJ.2 x ?_⟩
  simp only [List.mem_append, List.mem_cons] at hx ⊢
  tauto

/-- **`JR` is preserved by enabled events.** -/
theorem jR_shStep (cap : Caps P) (t : List (RItem S P V)) (e : SDEv S P) (hJ : JR t)
    (he : effB cap t e = true) : JR (shStep cap e t) := by
  obtain ⟨e, hsd⟩ := e
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp he
  have hst : shStep cap ⟨e, hsd⟩ t = s' := by
    unfold shStep
    rw [hs']
    rfl
  rw [hst]
  cases e with
  | step p =>
    change stepCtl cap p t = some s' at hs'
    by_cases hmal : cap.mal p = true
    · simp [stepCtl, hmal] at hs'
    cases hs : splitP (RItem.blocks p) t with
    | none => simp [stepCtl, hs] at hs'
    | some v =>
      obtain ⟨pre, it, post⟩ := v
      obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
      rw [ht] at hJ
      cases it with
      | act a =>
        cases a with
        | op q f a x =>
          simp only [stepCtl, hmal, Bool.false_eq_true, ↓reduceIte, hs, Option.some.injEq] at hs'
          subst hs'
          exact jR_remove pre _ post hJ
        | tell q r f x =>
          simp only [stepCtl, hmal, Bool.false_eq_true, ↓reduceIte, hs, CAct.ends,
            Option.ite_none_right_eq_some, Option.some.injEq] at hs'
          obtain ⟨rfl, rfl⟩ := hs'
          refine jR_replace pre _ _ post hJ ?_ ?_ rfl
          · intro u hu
            simp [RItem.blocks, RItem.lproj, CAct.lproj] at hu ⊢
            grind
          · simp only [RItem.SndOK]
            grind
        | xfer q r f =>
          simp only [stepCtl, hmal, Bool.false_eq_true, ↓reduceIte, hs, CAct.ends,
            Option.ite_none_right_eq_some, Option.some.injEq] at hs'
          obtain ⟨rfl, rfl⟩ := hs'
          refine jR_replace pre _ _ post hJ ?_ ?_ rfl
          · intro u hu
            simp [RItem.blocks, RItem.lproj, CAct.lproj] at hu ⊢
            grind
          · simp only [RItem.SndOK]
            grind
      | msg g q r m x =>
        cases g <;> simp only [stepCtl, hmal, Bool.false_eq_true, ↓reduceIte, hs, reduceCtorEq,
          Option.some.injEq] at hs'
        subst hs'
        refine jR_replace pre _ _ post hJ ?_
          (by exact wfrB_mid (fun _ => False) pre (.msg .inb q r m x) post hJ.1) rfl
        simp [RItem.blocks, RItem.lproj]
      | ite => simp [stepCtl, hmal, hs] at hs'
      | smsg => simp [stepCtl, hmal, hs] at hs'
      | jmp => simp [stepCtl, hmal, hs] at hs'
  | deliver s r =>
    change (moveOpen s r (fun _ => .inb) t).map Prod.fst = some s' at hs'
    obtain ⟨⟨t', m⟩, hmo, rfl⟩ := Option.map_eq_some_iff.mp hs'
    unfold moveOpen at hmo
    split at hmo
    · rename_i pre q r' m' x post heq
      obtain ⟨ht, -, -⟩ := splitP_eq_some heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hmo
      obtain ⟨rfl, rfl⟩ := hmo
      rw [ht] at hJ
      refine jR_replace pre _ _ post hJ ?_
        (by exact wfrB_mid (fun _ => False) pre (.msg .fly q r' m' x) post hJ.1) rfl
      simp [RItem.blocks, RItem.lproj]
    · rename_i pre q r' b n dd post heq
      obtain ⟨ht, -, -⟩ := splitP_eq_some heq
      have := hJ.2 (.smsg .fly q r' b n dd) (by rw [ht]; simp)
      simp [RItem.isAM] at this
    · cases hmo
  | read => simp [CEv.isSD] at hsd
  | drop => simp [CEv.isSD] at hsd
  | inject => simp [CEv.isSD] at hsd
  | adv => simp [CEv.isSD] at hsd

/-! ## The control steps as rewrites of a first item -/

/-- The list with its first element that satisfies `f` replaced by the elements that `h` gives
it; `none` when no element satisfies `f` or `h` gives none. -/
def repFirst {α : Type} (f : α → Bool) (h : α → Option (List α)) (l : List α) :
    Option (List α) :=
  (splitP f l).bind fun v => (h v.2.1).map fun ys => v.1 ++ ys ++ v.2.2

/-- `repFirst` on a cons. -/
theorem repFirst_cons {α : Type} (f : α → Bool) (h : α → Option (List α)) (a : α)
    (l : List α) :
    repFirst f h (a :: l) =
      if f a then (h a).map (· ++ l) else (repFirst f h l).map (a :: ·) := by
  by_cases ha : f a = true <;> simp [repFirst, splitP, ha, Option.map_bind, Function.comp_def]
  grind

/-- `repFirst` after elements that do not satisfy the predicate. -/
theorem repFirst_append {α : Type} (f : α → Bool) (h : α → Option (List α)) (A l : List α)
    (hA : ∀ b ∈ A, f b = false) : repFirst f h (A ++ l) = (repFirst f h l).map (A ++ ·) := by
  induction A with
  | nil => simp
  | cons a A ih => simp_all [repFirst_cons, Option.map_map, Function.comp_def]

/-- A rewrite of a first element has an element that satisfies the predicate. -/
theorem exists_of_repFirst {α : Type} {f : α → Bool} {h : α → Option (List α)}
    {l l' : List α} (e : repFirst f h l = some l') : ∃ y ∈ l, f y = true := by
  obtain ⟨⟨pre, y, post⟩, hs, -⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ht, hy, -⟩ := splitP_eq_some hs
  exact ⟨y, by simp [ht], hy⟩

/-- **Rewrites of first elements of two predicates commute**, when no element is rewritten by
both and an element rewritten before an element of the other predicate is replaced by elements
outside that predicate. -/
theorem repFirst_diamond {α : Type} (f₁ f₂ : α → Bool) (h₁ h₂ : α → Option (List α))
    (l : List α)
    (hx : ∀ x ∈ l, f₁ x = true → f₂ x = true → (h₁ x).isSome → (h₂ x).isSome → False)
    (H₁ : ∀ A x B ys, l = A ++ x :: B → f₁ x = true → f₂ x = false →
      (∃ y ∈ B, f₂ y = true) → h₁ x = some ys → ∀ z ∈ ys, f₂ z = false)
    (H₂ : ∀ A x B ys, l = A ++ x :: B → f₂ x = true → f₁ x = false →
      (∃ y ∈ B, f₁ y = true) → h₂ x = some ys → ∀ z ∈ ys, f₁ z = false)
    {l₁ l₂ : List α} (e₁ : repFirst f₁ h₁ l = some l₁) (e₂ : repFirst f₂ h₂ l = some l₂) :
    ∃ l', repFirst f₂ h₂ l₁ = some l' ∧ repFirst f₁ h₁ l₂ = some l' := by
  induction l generalizing l₁ l₂ with
  | nil => simp [repFirst, splitP] at e₁
  | cons a l ih =>
    rw [repFirst_cons] at e₁ e₂
    by_cases ha₁ : f₁ a = true <;> by_cases ha₂ : f₂ a = true
    · simp only [ha₁, ha₂, ite_true] at e₁ e₂
      exact (hx a (by simp) ha₁ ha₂ (by cases h : h₁ a <;> simp_all)
        (by cases h : h₂ a <;> simp_all)).elim
    · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ha₁] using e₁)
      obtain ⟨l₂', hl₂, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ha₂] using e₂)
      have hz := H₁ [] a l ys rfl ha₁ (by simpa using ha₂) (exists_of_repFirst hl₂) hy
      refine ⟨ys ++ l₂', ?_, ?_⟩
      · simp [repFirst_append _ _ _ _ hz, hl₂]
      · simp [repFirst_cons, ha₁, hy]
    · obtain ⟨l₁', hl₁, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ha₁] using e₁)
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ha₂] using e₂)
      have hz := H₂ [] a l ys rfl ha₂ (by simpa using ha₁) (exists_of_repFirst hl₁) hy
      refine ⟨ys ++ l₁', ?_, ?_⟩
      · simp [repFirst_cons, ha₂, hy]
      · simp [repFirst_append _ _ _ _ hz, hl₁]
    · obtain ⟨l₁', hl₁, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ha₁] using e₁)
      obtain ⟨l₂', hl₂, rfl⟩ := Option.map_eq_some_iff.mp (by simpa [ha₂] using e₂)
      obtain ⟨l', k₁, k₂⟩ := ih (fun x hx' => hx x (by simp [hx']))
        (fun A x B ys hl => H₁ (a :: A) x B ys (by simp [hl]))
        (fun A x B ys hl => H₂ (a :: A) x B ys (by simp [hl])) hl₁ hl₂
      exact ⟨a :: l', by simp [repFirst_cons, ha₂, k₁], by simp [repFirst_cons, ha₁, k₂]⟩

/-- The items that replace the first item of party `p` at its control step: none for a placed
action, the message in flight for a communication of the sender `p`, the received message for a
delivered one; `none` when the party does not run the item. -/
def stepItem (p : P) : RItem S P V → Option (List (RItem S P V))
  | .act (.op _ _ _ _) => some []
  | .act a =>
      match a.ends with
      | some (q, r, x) => if p = q then some [.msg .fly q r .tok x] else none
      | none => none
  | .msg .inb q r m x => some [.msg .done q r m x]
  | _ => none

/-- The control step of an honest party rewrites its first item by `stepItem`. -/
theorem stepCtl_of_hon (cap : Caps P) {p : P} (hp : cap.mal p = false)
    (t : List (RItem S P V)) : stepCtl cap p t = repFirst (RItem.blocks p) (stepItem p) t := by
  unfold stepCtl repFirst
  rcases splitP (RItem.blocks p) t with _ | ⟨pre, it, post⟩
  · simp [hp]
  · cases it with
    | act a => cases a <;> simp [hp, stepItem, CAct.ends]
    | msg g => cases g <;> simp [hp, stepItem]
    | _ => simp [hp, stepItem]

/-- The control step of a party is a rewrite of its first item by an honest party. -/
theorem stepCtl_some (cap : Caps P) {p : P} {t t' : List (RItem S P V)} :
    stepCtl cap p t = some t' ↔
      cap.mal p = false ∧ repFirst (RItem.blocks p) (stepItem p) t = some t' := by
  cases hp : cap.mal p with
  | true => simp [stepCtl, hp]
  | false => simp [stepCtl_of_hon cap hp]

/-- The items that replace a message in flight at its delivery. -/
def movedL (y : RItem S P V) : Option (List (RItem S P V)) :=
  (y.moved fun _ => .inb).map fun w => [w.1]

/-- The control step of a delivery rewrites the first undelivered message of its channel. -/
theorem evCtl_deliver (cap : Caps P) (s r : P) (t : List (RItem S P V)) :
    evCtl cap (.deliver s r) t = repFirst (RItem.openOn s r) movedL t := by
  simp only [evCtl, moveOpen_eq, repFirst, movedL]
  rcases splitP (RItem.openOn s r) t with _ | v <;> simp [Option.map_map, Function.comp_def]

/-- An item that replaces the first item of a party involves only parties that item involves. -/
theorem stepItem_blocks {p u : P} {x z : RItem S P V} {ys : List (RItem S P V)}
    (h : stepItem p x = some ys) (hz : z ∈ ys) (hu : z.blocks u = true) : x.blocks u = true := by
  cases x <;> (try rename CAct S P V => a; cases a) <;> (try rename Stage => g; cases g) <;>
    simp_all [stepItem, CAct.ends, RItem.blocks, RItem.lproj, CAct.lproj] <;> grind

/-- An item that two parties can run and that involves both is of one party. -/
theorem stepItem_same {p q : P} {x : RItem S P V} (hp : (stepItem p x).isSome)
    (hq : (stepItem q x).isSome) (hbp : x.blocks p = true) (hbq : x.blocks q = true) :
    p = q := by
  cases x <;> (try rename CAct S P V => a; cases a) <;> (try rename Stage => g; cases g) <;>
    simp_all [stepItem, CAct.ends, RItem.blocks, RItem.lproj, CAct.lproj]

/-- An item that a party can run is not an undelivered message. -/
theorem stepItem_not_open {p s r : P} {x : RItem S P V} (h : (stepItem p x).isSome) :
    x.openOn s r = false := by
  cases x <;> (try rename CAct S P V => a; cases a) <;> (try rename Stage => g; cases g) <;>
    simp_all [stepItem, RItem.openOn]

/-- An undelivered message that replaces the first item of a party is sent by that party. -/
theorem stepItem_open {p s r : P} {x z : RItem S P V} {ys : List (RItem S P V)}
    (h : stepItem p x = some ys) (hz : z ∈ ys) (ho : z.openOn s r = true) : p = s := by
  cases x <;> (try rename CAct S P V => a; cases a) <;> (try rename Stage => g; cases g) <;>
    simp_all [stepItem, CAct.ends, RItem.openOn] <;> grind [RItem.openOn]

/-- An undelivered message involves its receiver. -/
theorem RItem.openOn_blocks {s r : P} {x : RItem S P V} (h : x.openOn s r = true) :
    x.blocks r = true := by
  cases x <;> (try rename Stage => g; cases g) <;>
    simp_all [RItem.openOn, RItem.blocks, RItem.lproj]

/-- A delivered message involves only parties the message in flight involves. -/
theorem movedL_blocks {s r u : P} {x z : RItem S P V} {ys : List (RItem S P V)}
    (hx : x.openOn s r = true) (h : movedL x = some ys) (hz : z ∈ ys) (hu : z.blocks u = true) :
    x.blocks u = true := by
  cases x <;> (try rename Stage => g; cases g) <;>
    simp_all [movedL, RItem.moved, RItem.openOn, RItem.blocks, RItem.lproj] <;> grind

/-- A delivered message is not an undelivered message of another channel. -/
theorem movedL_openOn {s r s' r' : P} {x z : RItem S P V} {ys : List (RItem S P V)}
    (hx : x.openOn s r = true) (h : movedL x = some ys) (hz : z ∈ ys) :
    z.openOn s' r' = false := by
  cases x <;> (try rename Stage => g; cases g) <;>
    simp_all [movedL, RItem.moved, RItem.openOn] <;> grind [RItem.openOn]

/-- **No item before an undelivered message involves its sender**, on a shape of `JR`. -/
theorem wfr_open_before {l A B : List (RItem S P V)} {y : RItem S P V} (hJ : JR l)
    (hl : l = A ++ y :: B) {s r : P} (hy : y.openOn s r = true) :
    ∀ b ∈ A, b.blocks s = false := by
  subst hl
  have hw := wfrB_mid (fun _ => False) A y B hJ.1
  have ha := hJ.2 y (by simp)
  cases y <;> simp_all [RItem.openOn, RItem.SndOK, RItem.isAM]

/-- Steps of distinct parties on a shape commute and stay enabled. -/
theorem diamond_step_step (cap : Caps P) (t : List (RItem S P V)) {p q : P} (hpq : p ≠ q)
    {t₁ t₂ : List (RItem S P V)} (h₁ : stepCtl cap p t = some t₁)
    (h₂ : stepCtl cap q t = some t₂) :
    ∃ t', stepCtl cap q t₁ = some t' ∧ stepCtl cap p t₂ = some t' := by
  obtain ⟨hp, h₁⟩ := (stepCtl_some cap).mp h₁
  obtain ⟨hq, h₂⟩ := (stepCtl_some cap).mp h₂
  rw [stepCtl_of_hon cap hp, stepCtl_of_hon cap hq]
  refine repFirst_diamond _ _ _ _ t ?_ ?_ ?_ h₁ h₂
  · exact fun x _ hx hx' h h' => hpq (stepItem_same h h' hx hx')
  · grind [stepItem_blocks]
  · grind [stepItem_blocks]

/-- A step of a party and a delivery on a shape of `JR` commute and stay enabled. -/
theorem diamond_step_deliver (cap : Caps P) (t : List (RItem S P V)) (hJ : JR t) {p s r : P}
    {t₁ t₂ : List (RItem S P V)} (h₁ : stepCtl cap p t = some t₁)
    (h₂ : evCtl cap (.deliver s r) t = some t₂) :
    ∃ t', evCtl cap (.deliver s r) t₁ = some t' ∧ stepCtl cap p t₂ = some t' := by
  obtain ⟨hp, h₁⟩ := (stepCtl_some cap).mp h₁
  rw [evCtl_deliver] at h₂ ⊢
  rw [stepCtl_of_hon cap hp]
  refine repFirst_diamond _ _ _ _ t ?_ ?_ ?_ h₁ h₂
  · intro x _ _ hx' h _
    simp [stepItem_not_open (s := s) (r := r) h] at hx'
  · intro A x B ys hl hx _ ⟨y, hyB, hy⟩ hys z hz
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hyB
    have hb := wfr_open_before hJ (A := A ++ x :: B₁) (B := B₂) (by simp [hl]) hy x (by simp)
    grind [stepItem_open]
  · grind [movedL_blocks]

/-- Deliveries on distinct channels of a shape commute and stay enabled. -/
theorem diamond_deliver_deliver (cap : Caps P) (t : List (RItem S P V)) {s r s' r' : P}
    (hne : (s, r) ≠ (s', r')) {t₁ t₂ : List (RItem S P V)}
    (h₁ : evCtl cap (.deliver s r) t = some t₁) (h₂ : evCtl cap (.deliver s' r') t = some t₂) :
    ∃ t', evCtl cap (.deliver s' r') t₁ = some t' ∧ evCtl cap (.deliver s r) t₂ = some t' := by
  rw [evCtl_deliver] at h₁ h₂ ⊢
  rw [evCtl_deliver]
  refine repFirst_diamond _ _ _ _ t ?_ ?_ ?_ h₁ h₂
  · intro x _ hx hx' _ _
    simp [RItem.openOn_disj hx hne] at hx'
  · grind [movedL_openOn]
  · grind [movedL_openOn]

/-- **Distinct enabled events of a shape of `JR` commute and stay enabled.** -/
theorem evCtl_diamond (cap : Caps P) (t : List (RItem S P V)) (e e' : SDEv S P) (hJ : JR t)
    (hne : e ≠ e') {t₁ t₂ : List (RItem S P V)} (h₁ : evCtl cap e.1 t = some t₁)
    (h₂ : evCtl cap e'.1 t = some t₂) :
    ∃ t', evCtl cap e'.1 t₁ = some t' ∧ evCtl cap e.1 t₂ = some t' := by
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  have hne' : e ≠ e' := fun h => hne (Subtype.ext h)
  cases e with
  | step p =>
    cases e' with
    | step q => exact diamond_step_step cap t (by grind) h₁ h₂
    | deliver s r => exact diamond_step_deliver cap t hJ h₁ h₂
    | _ => simp [CEv.isSD] at he'
  | deliver s r =>
    cases e' with
    | step q =>
      obtain ⟨t', k₁, k₂⟩ := diamond_step_deliver cap t hJ h₂ h₁
      exact ⟨t', k₂, k₁⟩
    | deliver s' r' => exact diamond_deliver_deliver cap t (by grind) h₁ h₂
    | _ => simp [CEv.isSD] at he'
  | _ => simp [CEv.isSD] at he

/-- **The control system of shapes is a Keller system** on `JR`: `JR` is invariant, and
distinct enabled steps and deliveries stay enabled and commute. -/
theorem concSys_keller (cap : Caps P) : Keller (shStep (S := S) (V := V) cap) (effB cap) JR where
  inv := jR_shStep cap
  pers := by
    intro t e e' hJ hne he he'
    obtain ⟨t₁, h₁⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨t₂, h₂⟩ := Option.isSome_iff_exists.mp he'
    obtain ⟨t', k₁, -⟩ := evCtl_diamond cap t e e' hJ hne h₁ h₂
    simp [effB, shStep, h₁, k₁]
  diam := by
    intro t e e' hJ hne he he'
    obtain ⟨t₁, h₁⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨t₂, h₂⟩ := Option.isSome_iff_exists.mp he'
    obtain ⟨t', k₁, k₂⟩ := evCtl_diamond cap t e e' hJ hne h₁ h₂
    simp [shStep, h₁, h₂, k₁, k₂]

omit [DecidableEq P] in
/-- Erasure keeps the sender condition. -/
theorem RItem.sndOK_erase (B : P → Prop) (it : RItem S P V) :
    it.erase.SndOK B ↔ it.SndOK B := by
  cases it <;> simp [RItem.erase, RItem.SndOK]

/-- Erasure keeps `WFRB`. -/
theorem wfrB_map_erase (t : List (RItem S P V)) :
    ∀ B : P → Prop, WFRB B (t.map RItem.erase) ↔ WFRB B t := by
  induction t with
  | nil => simp [WFRB]
  | cons it t ih => simp [WFRB, RItem.sndOK_erase, ih]

/-- Erasure keeps `JR`. -/
theorem jR_map_erase (t : List (RItem S P V)) : JR (t.map RItem.erase) ↔ JR t := by
  simp [JR, WFR, wfrB_map_erase, NoCondR]

/-! ## The fields of the semantics -/

variable [DecidableEq V]

/-- The invariant of states: the ownership invariant of the residual from the state `st` of
ownership, and `JR` of the shape. -/
def concInv (cap : Caps P) (D : OwnDisc S P) (st : D.St) (c : CSt S P V) : Prop :=
  WO cap D st (fun _ => False) c.term ∧ JR c.sh

omit [DecidableEq V] in
/-- **The field `shape` of the semantics.** -/
theorem concSys_sem_shape (cap : Caps P) (D : OwnDisc S P) (st : D.St) (c : CSt S P V)
    (h : concInv cap D st c) : JR c.sh :=
  h.2

/-- An enabled step of a party is a computation followed by a pure update whose residual is a
structural step and whose shape is the control step. -/
theorem pstep_ctl [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false) (p : P)
    (c : CSt S P V) {s' : List (RItem S P V)} (h : stepCtl cap p c.sh = some s') :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      c.pstep cap p = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, TStep cap c.term (c' i).term ∧ (c' i).sh = s' := by
  have hsp := splitP_blocks_erase p c.term
  cases CSt.pstep_spec cap p c with
  | mal hp _ => simp [hm p] at hp
  | idle hp hs _ => simp [stepCtl, CSt.sh, hsp, hs, hp] at h
  | op hp pre post s a x hs hM =>
    refine ⟨ℕ, _, fun _ => [], _, hM, fun n => ⟨?_, ?_⟩⟩
    · simpa using TStep.rw p c.term pre _ [] post hp hs (.op s a x)
    · simp only [stepCtl, CSt.sh, hsp, hs, hp] at h
      simpa [CSt.sh, RItem.erase] using h
  | send hp pre post a r x hs he hM =>
    refine ⟨PUnit, pure (), fun _ => [],
      fun _ => { c with term := pre ++ .msg .fly p r (a.pay (c.store p)) x :: post },
      by simp [hM], fun _ => ⟨?_, ?_⟩⟩
    · simpa using TStep.rw p c.term pre _ _ post hp hs (.send a r x (c.store p) he)
    · simp only [stepCtl, CSt.sh, hsp, hs, hp] at h
      cases a <;> simp_all [CAct.ends, RItem.erase, CSt.sh]
  | inj hp pre post a q x m ms hs he hq hmq => simp [hm q] at hmq
  | injWait hp pre post a q x hs he hq hmq => simp [hm q] at hmq
  | wait hp pre post a q x hs he hq hmq hM =>
    simp only [stepCtl, CSt.sh, hsp, hs, hp] at h
    cases a <;> simp_all [CAct.ends, RItem.erase]
  | recv hp pre post q m x hs hM =>
    refine ⟨PUnit, pure (), fun _ => [], fun _ => { c with
      term := pre ++ .msg .done q p m x :: post, store := bindAt c.store p x m.valOf },
      by simp [hM], fun _ => ⟨?_, ?_⟩⟩
    · simpa using TStep.rw p c.term pre _ _ post hp hs (.recv q m x)
    · simp only [stepCtl, CSt.sh, hsp, hs, hp] at h
      simpa [CSt.sh, RItem.erase] using h
  | stuck hp pre post g q m x hs hg =>
    rcases hg with rfl | rfl <;> simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | dec hp pre post b sel c₁ c₂ hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | decBad hp pre post b sel c₁ c₂ hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | decWait hp pre post q b sel c₁ c₂ hs =>
    simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | srecv hp pre post q b n dd hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | sstuck hp pre post g q b n dd hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | jmp hp pre post k hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h

omit [DecidableEq P] [DecidableEq V] in
/-- The first item of a party at a shape without conditionals is a statement or a message. -/
theorem isAM_of_splitP {f : RItem S P V → Bool} {c : CSt S P V} {pre post : List (RItem S P V)}
    {it : RItem S P V} (hn : NoCondR c.sh) (hs : splitP f c.term = some (pre, it, post)) :
    it.isAM = true := by
  have hmem : it.erase ∈ c.sh :=
    List.mem_map_of_mem (f := RItem.erase) (by rw [(splitP_eq_some hs).1]; simp)
  simpa using hn _ hmem

/-- A step of a party that is not enabled at a shape without conditionals is idle. -/
theorem pstep_ctl_none (cap : Caps P) (hm : ∀ p, cap.mal p = false) (p : P) (c : CSt S P V)
    (h : stepCtl cap p c.sh = none) (hn : NoCondR c.sh) : c.pstep cap p = pure ([], c) := by
  have hsp := splitP_blocks_erase p c.term
  cases CSt.pstep_spec cap p c with
  | mal _ hM => exact hM
  | idle _ _ hM => exact hM
  | op hp pre post s a x hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | send hp pre post a r x hs he =>
    simp only [stepCtl, CSt.sh, hsp, hs, hp] at h
    cases a <;> simp_all [CAct.ends, RItem.erase]
  | inj hp pre post a q x m ms hs he hq hmq => simp [hm q] at hmq
  | injWait _ _ _ _ _ _ _ _ _ _ _ hM => exact hM
  | wait _ _ _ _ _ _ _ _ _ _ hM => exact hM
  | recv hp pre post q m x hs => simp [stepCtl, CSt.sh, hsp, hs, hp, RItem.erase] at h
  | stuck _ _ _ _ _ _ _ _ _ hM => exact hM
  | dec hp pre post b sel c₁ c₂ hs => simpa [RItem.isAM] using isAM_of_splitP hn hs
  | decBad _ _ _ _ _ _ _ _ _ hM => exact hM
  | decWait _ _ _ _ _ _ _ _ _ _ hM => exact hM
  | srecv hp pre post q b n dd hs => simpa [RItem.isAM] using isAM_of_splitP hn hs
  | sstuck _ _ _ _ _ _ _ _ _ _ hM => exact hM
  | jmp hp pre post k hs => simpa [RItem.isAM] using isAM_of_splitP hn hs

/-- **The field `det` of the semantics.** -/
theorem concSys_sem_det [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (st : D.St) (c : CSt S P V) (e : SDEv S P) (h : concInv cap D st c)
    (he : effB cap c.sh e = true) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      (CSt.step cap e.1).run c = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, concInv cap D st (c' i) ∧ (c' i).sh = shStep cap e c.sh := by
  have hJ := jR_shStep cap c.sh e h.2 he
  obtain ⟨e, hsd⟩ := e
  cases e with
  | step p =>
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨ι, m, o, c', hM, hI⟩ := pstep_ctl cap hm p c hs'
    have hst : shStep cap ⟨.step p, hsd⟩ c.sh = s' := by
      unfold shStep
      rw [hs']
      rfl
    refine ⟨ι, m, o, c', hM, fun i => ⟨⟨wo_tstep cap D st (hI i).1 h.1, ?_⟩, ?_⟩⟩
    · rw [(hI i).2, ← hst]
      exact hJ
    · rw [(hI i).2, hst]
  | deliver s r =>
    have hev : evCtl cap (.deliver s r) c.sh =
        (moveOpen s r (fun _ => .inb) c.term).map fun v => v.1.map RItem.erase := by
      simp only [evCtl, CSt.sh]
      exact moveOpen_erase s r .inb c.term
    rcases hmo : moveOpen s r (fun _ => Stage.inb) c.term with _ | ⟨t', m0⟩
    · simp [effB, hev, hmo] at he
    · have hst : shStep cap ⟨.deliver s r, hsd⟩ c.sh = t'.map RItem.erase := by
        simp [shStep, hev, hmo]
      refine ⟨PUnit, pure (), fun _ => [], fun _ => { c with term := t' }, ?_,
        fun _ => ⟨⟨wo_tstep cap D st (moveOpen_tstep cap hmo) h.1, ?_⟩, ?_⟩⟩
      · simp [StateT.run, CSt.step, hmo]
      · change JR (t'.map RItem.erase)
        rw [← hst]
        exact hJ
      · rw [hst]
        rfl
  | read => simp [CEv.isSD] at hsd
  | drop => simp [CEv.isSD] at hsd
  | inject => simp [CEv.isSD] at hsd
  | adv => simp [CEv.isSD] at hsd

/-- **The field `idle` of the semantics.** -/
theorem concSys_sem_idle [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (st : D.St) (c : CSt S P V) (e : SDEv S P) (h : concInv cap D st c)
    (he : effB cap c.sh e = false) : ∃ o, (CSt.step cap e.1).run c = pure (o, c) := by
  obtain ⟨e, hsd⟩ := e
  cases e with
  | step p =>
    cases hs' : stepCtl cap p c.sh with
    | none => exact ⟨[], pstep_ctl_none cap hm p c hs' h.2.2⟩
    | some s' => simp [effB, evCtl, hs'] at he
  | deliver s r =>
    have hev : evCtl cap (.deliver s r) c.sh =
        (moveOpen s r (fun _ => .inb) c.term).map fun v => v.1.map RItem.erase := by
      simp only [evCtl, CSt.sh]
      exact moveOpen_erase s r .inb c.term
    rcases hmo : moveOpen s r (fun _ => Stage.inb) c.term with _ | ⟨t', m0⟩
    · exact ⟨[], by simp [StateT.run, CSt.step, hmo]⟩
    · simp [effB, hev, hmo] at he
  | read => simp [CEv.isSD] at hsd
  | drop => simp [CEv.isSD] at hsd
  | inject => simp [CEv.isSD] at hsd
  | adv => simp [CEv.isSD] at hsd

/-- **The fields `shape`, `det` and `idle` of the semantics**: the concurrent system without
malicious parties is a semantics over the control system of shapes, given the field `comm`. -/
theorem concSys_sem_of_comm [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (st : D.St)
    (hcomm : ∀ t e e', concInv cap D st t → kInd (effB cap) (CSt.sh t) e e' →
      CommAt (fun e : SDEv S P => CSt.step (V := V) cap e.1) e e' t) :
    Sem (shStep (V := V) cap) (effB cap) JR (fun e : SDEv S P => CSt.step cap e.1)
      (concInv cap D st) CSt.sh where
  shape := concSys_sem_shape cap D st
  det := concSys_sem_det cap hm D st
  idle := concSys_sem_idle cap hm D st
  comm := hcomm

/-! ## Commutation of a step and a delivery -/

omit [DecidableEq V] in
/-- The first undelivered message of a channel, when one lies in the prefix `pre`, is moved in
that prefix. -/
theorem CSt.mv_pre (s r : P) (g : IPay S → Stage) {pre : List (RItem S P V)}
    (hany : pre.any (RItem.openOn s r) = true) (rest : List (RItem S P V)) (σ : P → V → ℕ)
    (adq : P × P → List (IPay S)) :
    CSt.mv s r g ⟨pre ++ rest, σ, adq⟩ =
      (⟨modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) pre ++ rest, σ, adq⟩,
        (pre.find? (RItem.openOn s r)).bind fun y => (y.moved g).map Prod.snd) := by
  obtain ⟨y, hy⟩ : ∃ y, pre.find? (RItem.openOn s r) = some y := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    simpa using hany
  simp [CSt.mv, modFirst_append, hany, List.find?_append, hy]

/-- **An event on a channel commutes with a step of a party** when the moved items do not
involve the party if the first undelivered message lies before the party's first item, and the
first item of the party and the items that replace it are not undelivered messages of the channel
otherwise. -/
theorem CSt.mv_pstep_at [LawfulMonad T] (cap : Caps P) {p s r : P} (g : IPay S → Stage)
    (c : CSt S P V) {β : Type} (k : List (Obs S P) → CSt S P V → Option (IPay S) → T β)
    {pre post : List (RItem S P V)} {x : RItem S P V}
    (hs : splitP (RItem.blocks p) c.term = some (pre, x, post))
    (hA : pre.any (RItem.openOn s r) = true → ∀ y y' : RItem S P V, RItem.openOn s r y = true →
      (y.moved g).map Prod.fst = some y' → y'.blocks p = false)
    (hB : ¬ pre.any (RItem.openOn s r) = true → x.openOn s r = false ∧ p ≠ s) :
    ((c.mv s r g).1.pstep cap p >>= fun w => k w.1 w.2 (c.mv s r g).2) =
      (c.pstep cap p >>= fun w => k w.1 (w.2.mv s r g).1 (w.2.mv s r g).2) := by
  obtain ⟨ht, hx, hpre⟩ := splitP_eq_some hs
  obtain ⟨t, σ, adq⟩ := c
  by_cases hp : cap.mal p = true
  · simp [CSt.pstep_mal hp]
  have hp' : cap.mal p = false := by simpa using hp
  simp only at ht
  subst ht
  obtain ⟨m, xs, σ', row', hrw, eq⟩ :=
    CSt.locStepRw cap hp' x hx (σ p) (fun q' => adq (q', p))
  by_cases hany : pre.any (RItem.openOn s r) = true
  · have hmb := hA hany
    have hc := CSt.mv_pre s r g hany (x :: post) σ adq
    have hn := fun n => CSt.mv_pre s r g hany (xs n ++ post) (Function.update σ p (σ' n))
      (fun k => if k.2 = p then row' n k.1 else adq k)
    simp only [← List.append_assoc] at hn
    rw [eq ⟨pre ++ x :: post, σ, adq⟩ pre post (splitP_append _ pre x post hpre hx) rfl
      (fun _ => rfl)]
    simp only [bind_assoc, pure_bind, hn, hc]
    rw [eq ⟨modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) pre ++ x :: post,
        σ, adq⟩ _ post
      (splitP_append _ _ x post (forall_mem_modFirst _ _ _ pre hpre hmb) hx) rfl (fun _ => rfl)]
    simp only [bind_assoc, pure_bind]
  · obtain ⟨hxo', hps⟩ := hB hany
    have hxo : ∀ b ∈ [x], RItem.openOn s r b = false := by simpa using hxo'
    have hxso : ∀ n, ∀ it ∈ xs n, it.openOn s r = false := by
      intro n
      rcases hrw n with h | h
      · rw [h]
        exact hxo
      · exact h.not_open hps r
    have hc := CSt.mv_frame s r g pre [x] post σ adq hxo
    have hn := fun n => CSt.mv_frame s r g pre (xs n) post (Function.update σ p (σ' n))
      (fun k => if k.2 = p then row' n k.1 else adq k) (hxso n)
    simp only [List.singleton_append] at hc
    simp only [← List.append_assoc] at hn
    rw [eq ⟨pre ++ x :: post, σ, adq⟩ pre post (splitP_append _ pre x post hpre hx) rfl
      (fun _ => rfl)]
    simp only [bind_assoc, pure_bind, hn, hc]
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    rw [eq ⟨pre ++ x :: modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) post,
        σ, adq⟩ pre _ (splitP_append _ pre x _ hpre hx) rfl (fun _ => rfl)]
    simp only [bind_assoc, pure_bind]

omit [DecidableEq V] in
/-- An enabled step of a party at a shape is the step of an honest party on the residual, whose
first item of the party is no undelivered message. -/
theorem step_enabled_term (cap : Caps P) {p : P} {t' : List (RItem S P V)} (c : CSt S P V)
    (h : stepCtl cap p c.sh = some t') :
    ∃ pre x post, splitP (RItem.blocks p) c.term = some (pre, x, post) ∧
      ∀ s r, x.openOn s r = false := by
  obtain ⟨-, hr⟩ := (stepCtl_some cap).mp h
  obtain ⟨⟨pre', y, post'⟩, hs', hm⟩ := Option.bind_eq_some_iff.mp hr
  rw [show c.sh = c.term.map RItem.erase from rfl, splitP_blocks_erase] at hs'
  obtain ⟨⟨pre, x, post⟩, hs, hf⟩ := Option.map_eq_some_iff.mp hs'
  simp only [Prod.mk.injEq] at hf
  obtain ⟨-, rfl, -⟩ := hf
  obtain ⟨ys, hys, -⟩ := Option.map_eq_some_iff.mp hm
  refine ⟨pre, x, post, hs, fun s r => ?_⟩
  simpa using stepItem_not_open (p := p) (s := s) (r := r) (x := x.erase) (by simp [hys])

omit [DecidableEq V] in
/-- An enabled delivery at a shape has an undelivered message of its channel in the residual. -/
theorem deliver_enabled_term (cap : Caps P) {s r : P} {t' : List (RItem S P V)} (c : CSt S P V)
    (h : evCtl cap (.deliver s r) c.sh = some t') : ∃ y ∈ c.term, y.openOn s r = true := by
  rw [evCtl_deliver] at h
  obtain ⟨y, hy, hyo⟩ := exists_of_repFirst h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact ⟨z, hz, by simpa using hyo⟩

omit [DecidableEq V] in
/-- `JR` of the shape of a state is `JR` of its residual. -/
theorem jR_term (c : CSt S P V) (h : JR c.sh) : JR c.term := (jR_map_erase c.term).mp h

/-- **A step of a party and a delivery enabled at the shape of a state of `JR` commute.** -/
theorem commAt_step_deliver [LawfulMonad T] (cap : Caps P) {p s r : P} (c : CSt S P V)
    (hJ : JR c.sh) {t₁ t₂ : List (RItem S P V)} (h₁ : stepCtl cap p c.sh = some t₁)
    (h₂ : evCtl cap (.deliver s r) c.sh = some t₂) :
    CommAt (CSt.step cap) (.step p) (.deliver s r) c := by
  obtain ⟨pre, x, post, hs, hxo⟩ := step_enabled_term cap c h₁
  obtain ⟨y, hy, hyo⟩ := deliver_enabled_term cap c h₂
  obtain ⟨ht, hx, hpre⟩ := splitP_eq_some hs
  have hJ' := jR_term c hJ
  obtain ⟨en, g, ob, hstep⟩ :=
    CSt.step_chan (V := V) cap (e := (.deliver s r : CEv S P)) (s := s) (r := r) rfl
  have h1 : ∀ c : CSt S P V, (CSt.step cap (.step p)).run c = c.pstep cap p := fun _ => rfl
  simp only [CommAt, hstep, h1, pure_bind]
  cases en with
  | false => simp [CSt.chanStep]
  | true =>
    simp only [CSt.chanStep, ↓reduceIte]
    refine (CSt.mv_pstep_at cap g c (fun o c' om => pure (o, ob om, c')) hs ?_ ?_).symm
    · intro hany y₀ y' hy₀ hm
      have hpr : p ≠ r := by
        obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hany
        rintro rfl
        have := hpre b hb
        have := RItem.openOn_blocks hbo
        grind
      exact RItem.moved_blocks hy₀ hm hpr
    · intro hany
      refine ⟨hxo s r, ?_⟩
      have hyt : y ∈ pre ++ x :: post := ht ▸ hy
      obtain ⟨B₁, B₂, hpost⟩ : ∃ B₁ B₂, post = B₁ ++ y :: B₂ := by
        rcases List.mem_append.mp hyt with h | h
        · exact absurd (List.any_eq_true.mpr ⟨y, h, hyo⟩) hany
        · rcases List.mem_cons.mp h with h | h
          · subst h
            simp [hxo s r] at hyo
          · exact List.append_of_mem h
      have hb := wfr_open_before hJ' (A := pre ++ x :: B₁) (B := B₂)
        (by simp [ht, hpost]) hyo x (by simp)
      rintro rfl
      grind

/-- **The field `comm` of the semantics**: distinct events enabled at the shape of a state of
the invariant commute at the state. -/
theorem concSys_sem_comm [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) : ∀ (t : CSt S P V) (e e' : SDEv S P), concInv cap D st t →
      kInd (effB cap) (CSt.sh t) e e' →
      CommAt (fun e : SDEv S P => CSt.step (V := V) cap e.1) e e' t := by
  intro t e e' h hk
  obtain ⟨hne, he, he'⟩ := hk
  obtain ⟨t₁, h₁⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨t₂, h₂⟩ := Option.isSome_iff_exists.mp he'
  obtain ⟨e, hsd⟩ := e
  obtain ⟨e', hsd'⟩ := e'
  have hne' : e ≠ e' := fun h => hne (Subtype.ext h)
  cases e with
  | step p =>
    cases e' with
    | step q => exact conc_commAt cap D hL st t h.1 (.step p q (fun h => hne' (by rw [h])))
    | deliver s r => exact commAt_step_deliver cap t h.2 h₁ h₂
    | _ => simp [CEv.isSD] at hsd'
  | deliver s r =>
    cases e' with
    | step q => exact commAt_symm (commAt_step_deliver cap t h.2 h₂ h₁)
    | deliver s' r' =>
      exact commAt_chan_chan cap rfl rfl (fun h => hne' (by simp_all)) t
    | _ => simp [CEv.isSD] at hsd'
  | _ => simp [CEv.isSD] at hsd

/-- **The concurrent system without malicious parties is a semantics over the control system of
shapes**, for a well-owned choreography. -/
theorem concSys_sem [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (hL : LinOwn D) (st : D.St) :
    Sem (shStep (V := V) cap) (effB cap) JR (fun e : SDEv S P => CSt.step cap e.1)
      (concInv cap D st) CSt.sh :=
  concSys_sem_of_comm cap hm D st (concSys_sem_comm cap D hL st)

/-! ## Terminal schedules -/

omit [DecidableEq P] [DecidableEq V] in
/-- The events that run a statement as steps of parties and deliveries: `CAct.sched` with
the proofs that its events are steps or deliveries. -/
def CAct.schedSD : CAct S P V → List (SDEv S P)
  | .op p .. => [⟨.step p, rfl⟩]
  | .tell p r .. => [⟨.step p, rfl⟩, ⟨.deliver p r, rfl⟩, ⟨.step r, rfl⟩]
  | .xfer p r _ => [⟨.step p, rfl⟩, ⟨.deliver p r, rfl⟩, ⟨.step r, rfl⟩]

omit [DecidableEq P] [DecidableEq V] in
/-- The events of `CAct.schedSD` are those of `CAct.sched`. -/
@[simp] theorem CAct.schedSD_val (a : CAct S P V) : a.schedSD.map Subtype.val = a.sched := by
  cases a <;> rfl

omit [DecidableEq P] [DecidableEq V] in
/-- The run of a handler of events restricted to steps and deliveries is the run of the
handler on the underlying events. -/
theorem exec_sd {τ O : Type} (step : CEv S P → StateT τ T O) (l : List (SDEv S P)) (t : τ) :
    exec (fun e : SDEv S P => step e.1) l t = exec step (l.map Subtype.val) t := by
  induction l generalizing t <;> simp_all [exec]

omit [DecidableEq V] in
/-- A shape whose items involve no party and have no undelivered message is terminal. -/
theorem terminal_of_done (cap : Caps P) {t : List (RItem S P V)}
    (h1 : ∀ it ∈ t, ∀ p, it.blocks p = false) (h2 : ∀ it ∈ t, ∀ s r, it.openOn s r = false) :
    Terminal (effB cap) t := by
  rintro ⟨e, he⟩
  cases e with
  | step p =>
    have hs : splitP (RItem.blocks p) t = none :=
      (splitP_eq_none_iff _ _).2 fun it hit => h1 it hit p
    simp [effB, evCtl, stepCtl, hs]
  | deliver s r =>
    have hs : splitP (RItem.openOn s r) t = none :=
      (splitP_eq_none_iff _ _).2 fun it hit => h2 it hit s r
    simp [effB, evCtl, moveOpen_eq, hs]
  | _ => simp [CEv.isSD] at he

omit [DecidableEq V] in
/-- The control steps of the schedule of a choreography after a prefix of received messages end
at a shape whose items involve no party and have no undelivered message. -/
theorem shRun_sched_aux (cap : Caps P) (hm : ∀ p, cap.mal p = false) :
    ∀ (c : List (CAct S P V)) (dn : List (RItem S P V)), (∀ it ∈ dn, ∀ p, it.blocks p = false) →
      (∀ it ∈ dn, ∀ s r, it.openOn s r = false) →
      ∃ dn' : List (RItem S P V), (∀ it ∈ dn', ∀ p, it.blocks p = false) ∧
        (∀ it ∈ dn', ∀ s r, it.openOn s r = false) ∧
        shRun (shStep cap) (effB cap) (c.flatMap CAct.schedSD) (dn ++ c.map .act) = dn' := by
  intro c
  induction c with
  | nil =>
    intro dn h1 h2
    exact ⟨dn, h1, h2, by simp⟩
  | cons a c ih =>
    intro dn h1 h2
    cases he : a.ends with
    | none =>
      obtain ⟨p, s, f, x, rfl⟩ := CAct.ends_eq_none he
      have hs := splitP_append (RItem.blocks p) dn (.act (.op p s f x)) (c.map .act)
        (fun it hit => h1 it hit p) (by simp [RItem.blocks, RItem.lproj, CAct.lproj])
      have e1 : evCtl cap (.step p) (dn ++ .act (.op p s f x) :: c.map .act) =
          some (dn ++ c.map .act) := by
        simp [evCtl, stepCtl, hm p, hs]
      obtain ⟨dn', h1', h2', hr⟩ := ih dn h1 h2
      refine ⟨dn', h1', h2', ?_⟩
      simp [CAct.schedSD, shStep, effB, e1, hr]
    | some v =>
      obtain ⟨p, r, x⟩ := v
      have hsd : a.schedSD = [⟨.step p, rfl⟩, ⟨.deliver p r, rfl⟩, ⟨.step r, rfl⟩] := by
        cases a <;> simp_all [CAct.ends, CAct.schedSD]
      have hs1 := splitP_append (RItem.blocks p) dn (.act a) (c.map .act)
        (fun it hit => h1 it hit p) (by simp [RItem.blocks, RItem.lproj, CAct.lproj_of_ends p he])
      have e1 : evCtl cap (.step p) (dn ++ .act a :: c.map .act) =
          some (dn ++ .msg .fly p r .tok x :: c.map .act) := by
        cases a <;> simp_all [evCtl, stepCtl, CAct.ends]
      have hs2 := splitP_append (RItem.openOn p r) dn (.msg .fly p r .tok x) (c.map .act)
        (fun it hit => h2 it hit p r) (by simp [RItem.openOn])
      have e2 : evCtl cap (.deliver p r) (dn ++ .msg .fly p r .tok x :: c.map .act) =
          some (dn ++ .msg .inb p r .tok x :: c.map .act) := by
        simp [evCtl, moveOpen_eq, hs2, RItem.moved]
      have hs3 := splitP_append (RItem.blocks r) dn (.msg .inb p r .tok x) (c.map .act)
        (fun it hit => h1 it hit r) (by simp [RItem.blocks, RItem.lproj])
      have e3 : evCtl cap (.step r) (dn ++ .msg .inb p r .tok x :: c.map .act) =
          some (dn ++ .msg .done p r .tok x :: c.map .act) := by
        simp [evCtl, stepCtl, hm r, hs3]
      obtain ⟨dn', h1', h2', hr⟩ := ih (dn ++ [.msg .done p r .tok x])
        (by
          intro it hit p'
          rcases List.mem_append.1 hit with hit | hit
          · exact h1 it hit p'
          · simp only [List.mem_singleton] at hit
            subst hit
            simp [RItem.blocks, RItem.lproj])
        (by
          intro it hit s' r'
          rcases List.mem_append.1 hit with hit | hit
          · exact h2 it hit s' r'
          · simp only [List.mem_singleton] at hit
            subst hit
            simp [RItem.openOn])
      refine ⟨dn', h1', h2', ?_⟩
      simp [hsd, shStep, effB, e1, e2, e3, ← hr]

/-- **Determinacy of terminal schedules**: for a well-owned choreography without conditionals
and without malicious parties, every schedule of steps and deliveries, with any number of idle
steps, that ends with no step and no delivery enabled gives the stores of the centralised
run. -/
theorem concSys_sched_terminal [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (hL : LinOwn D) (st en : D.St) (c : List (CAct S P V))
    (σ : P → V → ℕ) (ho : CStm.OwnedL D st en (c.map .act)) (l : List (SDEv S P))
    (hT : Terminal (effB cap)
      (shRun (shStep cap) (effB cap) l (CSt.sh (concSys cap c σ).init))) :
    (fun x => x.store) <$> exec (fun e : SDEv S P => CSt.step cap e.1) l (concSys cap c σ).init =
      (toI c σ).run := by
  have hw : WO cap D st (fun _ => False) (concSys cap c σ).init.term := by
    have := wo_init cap D st en (c.map .act) ho (honL_map_act cap hm c)
    simpa [concSys,
      show (CStm.item ∘ CStm.act : CAct S P V → RItem S P V) = RItem.act from rfl] using this
  have hsh : CSt.sh (concSys cap c σ).init = [] ++ c.map .act := by
    simp [CSt.sh, concSys, concSysR, Function.comp_def, RItem.erase]
  have hJ : JR (CSt.sh (concSys cap c σ).init) := by
    rw [hsh]
    refine ⟨?_, ?_⟩
    · have hW : ∀ (d : List (CAct S P V)) (B : P → Prop), WFRB B (d.map RItem.act) := by
        intro d
        induction d with
        | nil => intro _; trivial
        | cons a d ih => intro B; exact ⟨trivial, ih _⟩
      exact hW c _
    · simp [NoCondR, RItem.isAM]
  obtain ⟨dn', h1, h2, hr⟩ := shRun_sched_aux cap hm c [] (by simp) (by simp)
  have hT' : Terminal (effB cap) (shRun (shStep cap) (effB cap) (c.flatMap CAct.schedSD)
      (CSt.sh (concSys cap c σ).init)) := by
    rw [hsh, hr]
    exact terminal_of_done cap h1 h2
  rw [exec_eq_of_terminal (concSys_keller cap) (concSys_sem cap hm D hL st) _ ⟨hw, hJ⟩ hT hT',
    exec_sd, List.map_flatMap]
  simp only [CAct.schedSD_val]
  rw [← concSys_sched_run cap hm c σ]
  have := exec_eq_runEvs (concSys cap c σ) (c.flatMap CAct.sched) (concSys cap c σ).init
  simp only [concSys, concSysR_step] at this ⊢
  rw [this]
  simp

end CatCrypt.Crypto.Choreography.Instr.Conc
