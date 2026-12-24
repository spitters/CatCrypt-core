/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcSched

/-!
# Independence of deliveries and adversary events in the concurrent choreography

The independence of events of the concurrent choreography of instrument choreographies
(`InstrChoreoConcSched`) relates steps of distinct parties. The relation `EvInd` of this
module contains it and relates further events: an event on a channel (delivery, reading,
dropping) and a step of a party that is neither end of the channel; events on distinct
channels; an injection and a step of a party other than the receiver of its channel;
injections on distinct channels; an injection or an action of the adversary and an event on a
channel; an action of the adversary on a footprint of the set `A` and a step.

An event on a channel changes the first undelivered message of the channel (`CSt.mv`); a
step of a party replaces the first item of the party by items of `IRw` (`CSt.locStepRw`).
The two positions differ when the party is not the receiver, and the replacing items are not
undelivered messages of the channel when the party is not the sender (`IRw.not_open`).

## Main definitions

* `modFirst`, `RItem.moved`, `CSt.mv`: the first undelivered message of a channel at another
  stage, as a function of the state.
* `CSt.LocStepRw`: the local description of a step with the items of `IRw`.
* `EvInd`: independence of events.

## Main results

* `CSt.locStepRw`, `IRw.not_open`: the items that replace the first item of a party.
* `CSt.mv_pstep`, `CSt.inj_pstep`, `CSt.mv_mv`: the commutations on states.
* `conc_commAt_ext`: independent events commute at the states of the ownership invariant.
* `concSys_exec_swapEq_inv`, `concSys_exec_swapEq_ext`, `concSys_exec_proj_ext`: run
  equivalence of schedules up to swaps of independent events.
* `concSys_sched_seq_ext`: existence of a sequential representative.

## References

* A. Mazurkiewicz, *Trace theory*, LNCS 255 (1987): schedules up to independent swaps.
* F. Montesi, *Introduction to Choreographies*, CUP 2023, ch. 4: out-of-order execution.
-/
@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open CatCrypt.Crypto.Choreography.Sched

/-! ## The first element that satisfies a predicate, replaced -/

/-- The list with the first element that satisfies `f` replaced by its image under `h`, where
`h` is defined at it. -/
def modFirst {α : Type} (f : α → Bool) (h : α → Option α) : List α → List α
  | [] => []
  | a :: l => if f a then (h a).getD a :: l else a :: modFirst f h l

/-- Replacement of the first element satisfying `f` is the identity on a list with no such element.
-/
theorem modFirst_eq_self {α : Type} (f : α → Bool) (h : α → Option α) (l : List α)
    (hl : ∀ a ∈ l, f a = false) : modFirst f h l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all [modFirst]

/-- Replacement of the first element satisfying `f` on a concatenation acts on the first list if it
has such an element, and on the second otherwise. -/
theorem modFirst_append {α : Type} (f : α → Bool) (h : α → Option α) (l₁ l₂ : List α) :
    modFirst f h (l₁ ++ l₂) =
      if l₁.any f then modFirst f h l₁ ++ l₂ else l₁ ++ modFirst f h l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => by_cases ha : f a <;> by_cases hl : l.any f <;> simp_all [modFirst]

/-- The replacement of the first element that satisfies `f` around elements that do not. -/
theorem modFirst_frame {α : Type} (f : α → Bool) (h : α → Option α) (pre xs post : List α)
    (hxs : ∀ b ∈ xs, f b = false) :
    modFirst f h (pre ++ (xs ++ post)) =
      if pre.any f then modFirst f h pre ++ (xs ++ post)
      else pre ++ (xs ++ modFirst f h post) := by
  have hany : xs.any f = false := by simpa using hxs
  rw [modFirst_append, modFirst_append, hany]
  simp

/-- The search for an element satisfying `f` ignores a middle segment with none. -/
theorem find?_frame {α : Type} (f : α → Bool) (pre xs post : List α)
    (hxs : ∀ b ∈ xs, f b = false) :
    (pre ++ (xs ++ post)).find? f = (pre.find? f).or (post.find? f) := by
  have : xs.find? f = none := by simpa using hxs
  simp [List.find?_append, this]

/-- If `h` maps elements satisfying `f` outside `f'`, then the replacement of an element satisfying
`f` does not satisfy `f'`, given that `f` and `f'` are disjoint. -/
theorem getD_eq_false {α : Type} (f f' : α → Bool) (h : α → Option α)
    (hd : ∀ a, f a = true → f' a = false)
    (hh : ∀ a a', f a = true → h a = some a' → f' a' = false) (a : α) (ha : f a = true) :
    f' ((h a).getD a) = false := by
  cases hha : h a with
  | none => simpa using hd a ha
  | some a' => simpa using hh a a' ha hha

/-- A property that holds of the elements of a list and of the replacement holds of the elements
after `modFirst`. -/
theorem forall_mem_modFirst {α : Type} (f : α → Bool) (h : α → Option α) (Q : α → Prop)
    (l : List α) (hl : ∀ a ∈ l, Q a) (hh : ∀ a a', f a = true → h a = some a' → Q a') :
    ∀ a ∈ modFirst f h l, Q a := by
  induction l with
  | nil => simp [modFirst]
  | cons a l ih =>
    by_cases ha : f a = true
    · cases hha : h a with
      | none => simp_all [modFirst]
      | some a' =>
        have := hh a a' ha hha
        simp_all [modFirst]
    · simp_all [modFirst]

/-- Replacements at the first elements of two disjoint predicates commute. -/
theorem modFirst_comm {α : Type} (f f' : α → Bool) (h h' : α → Option α)
    (hd : ∀ a, f a = true → f' a = false)
    (hh : ∀ a a', f a = true → h a = some a' → f' a' = false)
    (hh' : ∀ a a', f' a = true → h' a = some a' → f a' = false) (l : List α) :
    modFirst f h (modFirst f' h' l) = modFirst f' h' (modFirst f h l) := by
  have k := getD_eq_false f f' h hd hh
  have k' := getD_eq_false f' f h' (fun a ha => by grind) hh'
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : f a = true
    · simp [modFirst, ha, hd a ha, k a ha]
    · by_cases ha' : f' a = true
      · simp [modFirst, ha, ha', k' a ha']
      · simp [modFirst, ha, ha', ih]

/-- Replacement at a disjoint predicate does not change the first element satisfying `f`. -/
theorem find?_modFirst {α : Type} (f f' : α → Bool) (h' : α → Option α)
    (hd : ∀ a, f' a = true → f a = false)
    (hh' : ∀ a a', f' a = true → h' a = some a' → f a' = false) (l : List α) :
    (modFirst f' h' l).find? f = l.find? f := by
  have k' := getD_eq_false f' f h' hd hh'
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : f' a = true
    · simp [modFirst, ha, k' a ha, hd a ha]
    · by_cases hfa : f a = true <;> simp [modFirst, ha, hfa, ih]

/-- When `splitP` finds `y`, `find?` returns `y` and `modFirst` replaces exactly that occurrence. -/
theorem splitP_modFirst_some {α : Type} {f : α → Bool} (h : α → Option α) {l a b : List α}
    {y : α} (hs : splitP f l = some (a, y, b)) :
    l.find? f = some y ∧ modFirst f h l = a ++ (h y).getD y :: b := by
  obtain ⟨rfl, hy, ha⟩ := splitP_eq_some hs
  have hany : a.any f = false := by simpa using ha
  have hfind : a.find? f = none := by simpa using ha
  simp [List.find?_append, hfind, hy, modFirst_append, hany, modFirst]

/-- When `splitP` finds nothing, `find?` returns `none` and `modFirst` leaves the list unchanged. -/
theorem splitP_modFirst_none {α : Type} {f : α → Bool} (h : α → Option α) {l : List α}
    (hs : splitP f l = none) : l.find? f = none ∧ modFirst f h l = l := by
  have hl := (splitP_eq_none_iff _ _).1 hs
  exact ⟨by simpa using hl, modFirst_eq_self f h l hl⟩

variable {T : Type → Type} [Monad T] {S : InstrSig T} {P V : Type}
variable [DecidableEq P] [DecidableEq V]

/-! ## The first undelivered message of a channel -/

/-- A message or a selection in flight at the stage that `g` gives its payload, with the
payload. -/
def RItem.moved (g : IPay S → Stage) : RItem S P V → Option (RItem S P V × IPay S)
  | .msg .fly q r m x => some (.msg (g m) q r m x, m)
  | .smsg .fly q r b n dd => some (.smsg (g (selPay b)) q r b n dd, selPay b)
  | _ => none

/-- The state after the first undelivered message from `s` to `r`, when it is in flight,
moves to the stage `g`, with its payload: `moveOpen` as a function of the state. -/
def CSt.mv (s r : P) (g : IPay S → Stage) (c : CSt S P V) : CSt S P V × Option (IPay S) :=
  ({ c with term := modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) c.term },
    (c.term.find? (RItem.openOn s r)).bind fun y => (y.moved g).map Prod.snd)

omit [DecidableEq V] in
/-- `moveOpen` splits the residual at the first undelivered message from `s` to `r` and replaces it
by its image under `RItem.moved`. -/
theorem moveOpen_eq (s r : P) (g : IPay S → Stage) (t : List (RItem S P V)) :
    moveOpen s r g t = (splitP (RItem.openOn s r) t).bind fun v =>
      (v.2.1.moved g).map fun w => (v.1 ++ w.1 :: v.2.2, w.2) := by
  unfold moveOpen
  cases splitP (RItem.openOn s r) t with
  | none => rfl
  | some v =>
    obtain ⟨a, y, b⟩ := v
    cases y <;> (try rename Stage => g'; cases g') <;> rfl

omit [DecidableEq V] in
/-- `moveOpen` in terms of `CSt.mv`. -/
theorem moveOpen_cases (s r : P) (g : IPay S → Stage) (c : CSt S P V) :
    (moveOpen s r g c.term = none ∧ c.mv s r g = (c, none)) ∨
      ∃ m, moveOpen s r g c.term = some ((c.mv s r g).1.term, m) ∧ (c.mv s r g).2 = some m := by
  cases hsp : splitP (RItem.openOn s r) c.term with
  | none =>
    obtain ⟨h1, h2⟩ := splitP_modFirst_none (fun y => (y.moved g).map Prod.fst) hsp
    exact .inl ⟨by simp [moveOpen_eq, hsp], by simp [CSt.mv, h1, h2]⟩
  | some v =>
    obtain ⟨a, y, b⟩ := v
    obtain ⟨h1, h2⟩ := splitP_modFirst_some (fun y => (y.moved g).map Prod.fst) hsp
    obtain ⟨ht, -, -⟩ := splitP_eq_some hsp
    cases hmv : y.moved g with
    | none =>
      exact .inl ⟨by simp [moveOpen_eq, hsp, hmv], by simp [CSt.mv, h1, h2, hmv, ← ht]⟩
    | some w =>
      exact .inr ⟨w.2, by simp [moveOpen_eq, hsp, hmv, CSt.mv, h2], by simp [CSt.mv, h1, hmv]⟩

omit [DecidableEq V] in
/-- A moved message from `s` to `r` involves no party other than `r`. -/
theorem RItem.moved_blocks {s r p : P} {g : IPay S → Stage} {y y' : RItem S P V}
    (hy : y.openOn s r = true) (hm : (y.moved g).map Prod.fst = some y') (hpr : p ≠ r) :
    y'.blocks p = false := by
  cases y <;> (try rename Stage => g'; cases g') <;>
    simp_all [RItem.moved, RItem.openOn, RItem.blocks, RItem.lproj] <;> grind

omit [DecidableEq V] in
/-- A moved message from `s` to `r` is not an undelivered message of another channel. -/
theorem RItem.moved_openOn {s r s' r' : P} {g : IPay S → Stage} {y y' : RItem S P V}
    (hy : y.openOn s r = true) (hm : (y.moved g).map Prod.fst = some y')
    (hne : (s, r) ≠ (s', r')) : y'.openOn s' r' = false := by
  cases y <;> (try rename Stage => g'; cases g') <;>
    simp_all [RItem.moved, RItem.openOn] <;> grind [RItem.openOn]

omit [DecidableEq V] in
/-- An undelivered message of one channel is not an undelivered message of another. -/
theorem RItem.openOn_disj {s r s' r' : P} {y : RItem S P V} (hy : y.openOn s r = true)
    (hne : (s, r) ≠ (s', r')) : y.openOn s' r' = false := by
  cases y <;> simp_all [RItem.openOn]

omit [DecidableEq V] in
/-- An item that involves a party other than the receiver is not an undelivered message of the
channel. -/
theorem RItem.not_open_of_blocks {s r p : P} {x : RItem S P V} (hx : x.blocks p = true)
    (hpr : p ≠ r) : x.openOn s r = false := by
  cases x <;> simp_all [RItem.openOn, RItem.blocks, RItem.lproj]

omit [DecidableEq V] in
/-- The items that replace the first item of a party other than the sender are not undelivered
messages of the channel. -/
theorem IRw.not_open {cap : Caps P} {p : P} {x : RItem S P V} {xs : List (RItem S P V)}
    (h : IRw cap p x xs) {s : P} (hps : p ≠ s) (r : P) :
    ∀ it ∈ xs, it.openOn s r = false := by
  cases h with
  | dec b sel c₁ c₂ bit =>
    intro it hit
    cases bit <;> simp only [decided, Bool.false_eq_true, ite_false, ite_true, List.mem_append,
      List.mem_map, List.mem_cons] at hit
    · rcases hit with ⟨u, -, rfl⟩ | ⟨st, -, rfl⟩
      · simp [RItem.openOn, hps]
      · cases st <;> rfl
    · rcases hit with (⟨u, -, rfl⟩ | ⟨st, -, rfl⟩) | ⟨u, -, rfl⟩
      · simp [RItem.openOn, hps]
      · cases st <;> rfl
      · rfl
  | _ => simp_all [RItem.openOn]

/-! ## The local description of a step with its items -/

/-- A local description of the step of the honest party `p` at its first item `x`, from its
store `σp` and the injected messages `row` of the channels to `p`: a computation, then the
items that replace `x`, the store of `p` and the injected messages. The items are `x` itself
or items of `IRw`. -/
def CSt.LocStepRw (cap : Caps P) (p : P) (x : RItem S P V) (σp : V → ℕ)
    (row : P → List (IPay S)) : Prop :=
  ∃ (m : T ℕ) (xs : ℕ → List (RItem S P V)) (σ' : ℕ → V → ℕ)
    (row' : ℕ → P → List (IPay S)),
    (∀ n, xs n = [x] ∨ IRw cap p x (xs n)) ∧
    ∀ (c : CSt S P V) (pre post : List (RItem S P V)),
      splitP (RItem.blocks p) c.term = some (pre, x, post) → c.store p = σp →
      (∀ q', c.adq (q', p) = row q') →
      c.pstep cap p = m >>= fun n => pure ([], ⟨pre ++ xs n ++ post,
        Function.update c.store p (σ' n), fun k => if k.2 = p then row' n k.1 else c.adq k⟩)

/-- A step given by a fixed replacement of items, store and injected messages satisfies the local
description of steps. -/
theorem CSt.LocStepRw.of_pure [LawfulMonad T] (cap : Caps P) {p : P} {x : RItem S P V}
    {σp : V → ℕ} {row : P → List (IPay S)} (xs0 : List (RItem S P V)) (σ0 : V → ℕ)
    (row0 : P → List (IPay S)) (hrw : xs0 = [x] ∨ IRw cap p x xs0)
    (heq : ∀ (c : CSt S P V) (pre post : List (RItem S P V)),
      splitP (RItem.blocks p) c.term = some (pre, x, post) → c.store p = σp →
      (∀ q', c.adq (q', p) = row q') →
      c.pstep cap p = pure ([], ⟨pre ++ xs0 ++ post, Function.update c.store p σ0,
        fun k => if k.2 = p then row0 k.1 else c.adq k⟩)) :
    CSt.LocStepRw cap p x σp row :=
  ⟨pure 0, fun _ => xs0, fun _ => σ0, fun _ => row0, fun _ => hrw,
    fun c pre post hs hσ hrow => by rw [heq c pre post hs hσ hrow, pure_bind]⟩

/-- A step with no effect satisfies the local description of steps. -/
theorem CSt.LocStepRw.noop [LawfulMonad T] (cap : Caps P) {p : P} {x : RItem S P V}
    {σp : V → ℕ} {row : P → List (IPay S)}
    (heq : ∀ (c : CSt S P V) (pre post : List (RItem S P V)),
      splitP (RItem.blocks p) c.term = some (pre, x, post) → c.store p = σp →
      (∀ q', c.adq (q', p) = row q') → c.pstep cap p = pure ([], c)) :
    CSt.LocStepRw cap p x σp row := by
  refine CSt.LocStepRw.of_pure cap [x] σp row (Or.inl rfl) (fun c pre post hs hσ hrow => ?_)
  obtain ⟨ht, -, -⟩ := splitP_eq_some hs
  rw [heq c pre post hs hσ hrow, adq_row_eq c.adq p row hrow, ← hσ, Function.update_eq_self]
  cases c
  simp_all

/-- Every step of an honest party at its first item has a local description whose items are
the item itself or items of `IRw`. -/
theorem CSt.locStepRw [LawfulMonad T] (cap : Caps P) {p : P} (hp : cap.mal p = false)
    (x : RItem S P V) (hx : x.blocks p = true) (σp : V → ℕ) (row : P → List (IPay S)) :
    CSt.LocStepRw cap p x σp row := by
  cases x with
  | msg g q r m y =>
    have hgr : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hx
    obtain ⟨hg, rfl⟩ := hgr
    cases g with
    | done => exact absurd rfl hg
    | inb =>
      refine CSt.LocStepRw.of_pure cap [.msg .done q p m y] (bindv σp y m.valOf) row
        (Or.inr (.recv q m y)) (fun c pre post hs hσ hrow => ?_)
      subst hσ
      simp [CSt.pstep, hp, hs, bindAt_eq, adq_row_eq c.adq p row hrow]
    | fly =>
      exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
    | lost =>
      exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
  | act a =>
    cases he : a.ends with
    | none =>
      obtain ⟨q, s, f, y, rfl⟩ := CAct.ends_eq_none he
      have hpq : p = q := by simpa [RItem.blocks, RItem.lproj, CAct.lproj] using hx
      subst hpq
      refine ⟨S.place s (f σp), fun _ => [], fun n => Function.update σp y n, fun _ => row,
        fun _ => Or.inr (.op s f y), fun c pre post hs hσ hrow => ?_⟩
      subst hσ
      simp [CSt.pstep, hp, hs, bindAt, adq_row_eq c.adq p row hrow]
    | some v =>
      obtain ⟨q, r, y⟩ := v
      have hqr : p = q ∨ p = r := by
        have := hx
        simp only [RItem.blocks, RItem.lproj, CAct.lproj_of_ends p he] at this
        grind
      by_cases hpq : p = q
      · subst hpq
        refine CSt.LocStepRw.of_pure cap [.msg .fly p r (a.pay σp) y] σp row
          (Or.inr (.send a r y σp he)) (fun c pre post hs hσ hrow => ?_)
        subst hσ
        rw [CSt.pstep_act_eq hp hs he]
        simp [adq_row_eq c.adq p row hrow]
      · have hr : p = r := hqr.resolve_left hpq
        subst hr
        by_cases hmq : cap.mal q = true
        · cases hrq : row q with
          | nil =>
            exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by
              rw [CSt.pstep_act_eq hp hs he]
              simp [hpq, hmq, hrow, hrq])
          | cons m ms =>
            refine CSt.LocStepRw.of_pure cap [.msg .done q p m y] (bindv σp y m.valOf)
              (Function.update row q ms) (Or.inr (.inj a q y m he hmq))
              (fun c pre post hs hσ hrow => ?_)
            subst hσ
            rw [CSt.pstep_act_eq hp hs he]
            simp [hpq, hmq, hrow, hrq, bindAt_eq, adq_row_update c.adq p q row hrow ms]
        · exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by
            rw [CSt.pstep_act_eq hp hs he]
            simp [hpq, hmq])
  | ite q b sel c₁ c₂ =>
    by_cases hpq : p = q
    · subst hpq
      cases hk : knows p sel c₁ c₂ with
      | false =>
        exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by
          simp [CSt.pstep, hp, hs, hk])
      | true =>
        refine CSt.LocStepRw.of_pure cap (decided p (b σp) sel c₁ c₂) σp row
          (Or.inr (.dec b sel c₁ c₂ (b σp))) (fun c pre post hs hσ hrow => ?_)
        subst hσ
        simp [CSt.pstep, hp, hs, hk, adq_row_eq c.adq p row hrow]
    · exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by
        simp [CSt.pstep, hp, hs, hpq])
  | smsg g q r b n dd =>
    have hgr : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hx
    obtain ⟨hg, rfl⟩ := hgr
    cases g with
    | done => exact absurd rfl hg
    | inb =>
      refine CSt.LocStepRw.of_pure cap [.smsg .done q p b n dd] σp row
        (Or.inr (.srecv q b n dd)) (fun c pre post hs hσ hrow => ?_)
      subst hσ
      simp [CSt.pstep, hp, hs, adq_row_eq c.adq p row hrow]
    | fly =>
      exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
    | lost =>
      exact CSt.LocStepRw.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
  | jmp r k =>
    have hpr : p = r := by simpa [RItem.blocks, RItem.lproj] using hx
    subst hpr
    refine CSt.LocStepRw.of_pure cap [] σp row (Or.inr (.jmp k))
      (fun c pre post hs hσ hrow => ?_)
    subst hσ
    simp [CSt.pstep, hp, hs, adq_row_eq c.adq p row hrow]

/-! ## Commutation of steps, events on channels and injections on states -/

omit [DecidableEq V] in
/-- The first undelivered message of a channel around items that are not undelivered messages
of the channel. -/
theorem CSt.mv_frame (s r : P) (g : IPay S → Stage) (pre xs post : List (RItem S P V))
    (σ : P → V → ℕ) (adq : P × P → List (IPay S))
    (hxs : ∀ b ∈ xs, RItem.openOn s r b = false) :
    CSt.mv s r g ⟨pre ++ (xs ++ post), σ, adq⟩ =
      if pre.any (RItem.openOn s r) then
        (⟨modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) pre ++ (xs ++ post),
            σ, adq⟩,
          (pre.find? (RItem.openOn s r)).bind fun y => (y.moved g).map Prod.snd)
      else
        (⟨pre ++ (xs ++ modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) post),
            σ, adq⟩,
          (post.find? (RItem.openOn s r)).bind fun y => (y.moved g).map Prod.snd) := by
  simp only [CSt.mv, modFirst_frame _ _ pre xs post hxs, find?_frame _ pre xs post hxs]
  by_cases hany : pre.any (RItem.openOn s r) = true
  · obtain ⟨y, hy⟩ : ∃ y, pre.find? (RItem.openOn s r) = some y := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      simpa using hany
    simp [hany, hy]
  · have hnone : pre.find? (RItem.openOn s r) = none := by simpa using hany
    simp [hany, hnone]

/-- **An event on a channel commutes with a step of a party that is neither end of the
channel**: the step of the party after the first undelivered message from `s` to `r` has moved
is its step before, followed by the move. -/
theorem CSt.mv_pstep [LawfulMonad T] (cap : Caps P) {p s r : P} (hps : p ≠ s) (hpr : p ≠ r)
    (g : IPay S → Stage) (c : CSt S P V) {β : Type}
    (k : List (Obs S P) → CSt S P V → Option (IPay S) → T β) :
    ((c.mv s r g).1.pstep cap p >>= fun x => k x.1 x.2 (c.mv s r g).2) =
      (c.pstep cap p >>= fun x => k x.1 (x.2.mv s r g).1 (x.2.mv s r g).2) := by
  by_cases hp : cap.mal p = true
  · simp [CSt.pstep_mal hp]
  have hp' : cap.mal p = false := by simpa using hp
  have hmb : ∀ y y' : RItem S P V, RItem.openOn s r y = true → (y.moved g).map Prod.fst = some y' →
      y'.blocks p = false := fun y y' hy hm => RItem.moved_blocks hy hm hpr
  cases hs : splitP (RItem.blocks p) c.term with
  | none =>
    have hno := (splitP_eq_none_iff _ _).1 hs
    have hs' : splitP (RItem.blocks p) (c.mv s r g).1.term = none :=
      (splitP_eq_none_iff _ _).2 (forall_mem_modFirst _ _ _ _ hno hmb)
    rw [CSt.pstep_idle hs, CSt.pstep_idle hs']
    simp
  | some v =>
    obtain ⟨pre, x, post⟩ := v
    obtain ⟨ht, hx, hpre⟩ := splitP_eq_some hs
    obtain ⟨t, σ, adq⟩ := c
    simp only at ht
    subst ht
    obtain ⟨m, xs, σ', row', hrw, eq⟩ :=
      CSt.locStepRw cap hp' x hx (σ p) (fun q' => adq (q', p))
    have hxo : ∀ b ∈ [x], RItem.openOn s r b = false := by
      simpa using RItem.not_open_of_blocks hx hpr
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
    by_cases hany : pre.any (RItem.openOn s r) = true
    · simp only [hany, ↓reduceIte]
      rw [eq ⟨modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) pre ++ x :: post,
          σ, adq⟩ _ post
        (splitP_append _ _ x post (forall_mem_modFirst _ _ _ pre hpre hmb) hx) rfl
        (fun _ => rfl)]
      simp only [bind_assoc, pure_bind]
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      rw [eq ⟨pre ++ x :: modFirst (RItem.openOn s r) (fun y => (y.moved g).map Prod.fst) post,
          σ, adq⟩ pre _
        (splitP_append _ pre x _ hpre hx) rfl (fun _ => rfl)]
      simp only [bind_assoc, pure_bind]

/-- **An injection commutes with a step of a party other than the receiver of its channel.** -/
theorem CSt.inj_pstep [LawfulMonad T] (cap : Caps P) {p r : P} (hpr : p ≠ r) (s : P)
    (m : IPay S) (c : CSt S P V) {β : Type} (k : List (Obs S P) → CSt S P V → T β) :
    (CSt.pstep cap p { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) } >>=
        fun x => k x.1 x.2) =
      (c.pstep cap p >>= fun x => k x.1
        { x.2 with adq := Function.update x.2.adq (s, r) (x.2.adq (s, r) ++ [m]) }) := by
  by_cases hp : cap.mal p = true
  · simp [CSt.pstep_mal hp]
  have hp' : cap.mal p = false := by simpa using hp
  cases hs : splitP (RItem.blocks p) c.term with
  | none =>
    rw [CSt.pstep_idle hs, CSt.pstep_idle
      (c := { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) }) hs]
    simp
  | some v =>
    obtain ⟨pre, x, post⟩ := v
    obtain ⟨-, hx, -⟩ := splitP_eq_some hs
    obtain ⟨m', xs, σ', row', -, eq⟩ :=
      CSt.locStepRw cap hp' x hx (c.store p) (fun q' => c.adq (q', p))
    rw [eq c pre post hs rfl (fun _ => rfl),
      eq { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) } pre post hs rfl
        (fun q' => Function.update_of_ne (fun h => hpr (congrArg Prod.snd h)) _ _)]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext n
    congr 1
    simp only [CSt.mk.injEq, true_and]
    funext kk
    grind

omit [DecidableEq V] in
/-- **Events on distinct channels commute**: the moves of the first undelivered messages of two
distinct channels commute, and the first keeps the payload of the second. -/
theorem CSt.mv_mv {s r s' r' : P} (hne : (s, r) ≠ (s', r')) (g g' : IPay S → Stage)
    (c : CSt S P V) :
    ((c.mv s r g).1.mv s' r' g').1 = ((c.mv s' r' g').1.mv s r g).1 ∧
      ((c.mv s r g).1.mv s' r' g').2 = (c.mv s' r' g').2 := by
  refine ⟨?_, ?_⟩
  · simp only [CSt.mv]
    congr 1
    exact modFirst_comm _ _ _ _ (fun a ha => RItem.openOn_disj ha (Ne.symm hne))
      (fun a a' ha hm => RItem.moved_openOn ha hm (Ne.symm hne))
      (fun a a' ha hm => RItem.moved_openOn ha hm hne) c.term
  · simp only [CSt.mv]
    rw [find?_modFirst _ _ _ (fun a ha => RItem.openOn_disj ha hne)
      (fun a a' ha hm => RItem.moved_openOn ha hm hne)]

/-! ## Independence of events -/

/-- The channel of a delivery, a reading or a dropping. -/
def CEv.chan : CEv S P → Option (P × P)
  | .deliver s r => some (s, r)
  | .read s r => some (s, r)
  | .drop s r => some (s, r)
  | _ => none

/-- The observations and the state after an event on the channel from `s` to `r`: when the
event is enabled, the first undelivered message moves to the stage `g` and `ob` gives the
observations from its payload. -/
def CSt.chanStep (s r : P) (en : Bool) (g : IPay S → Stage)
    (ob : Option (IPay S) → List (Obs S P)) (c : CSt S P V) : List (Obs S P) × CSt S P V :=
  if en then (ob (c.mv s r g).2, (c.mv s r g).1) else ([], c)

/-- Every event on a channel is a pure step of the form `CSt.chanStep`. -/
theorem CSt.step_chan (cap : Caps P) {e : CEv S P} {s r : P} (he : e.chan = some (s, r)) :
    ∃ (en : Bool) (g : IPay S → Stage) (ob : Option (IPay S) → List (Obs S P)),
      ∀ c : CSt S P V, (CSt.step cap e).run c = pure (c.chanStep s r en g ob) := by
  cases e with
  | deliver s' r' =>
    obtain ⟨rfl, rfl⟩ : s' = s ∧ r' = r := by simpa [CEv.chan] using he
    refine ⟨true, fun _ => .inb, fun _ => [], fun c => ?_⟩
    rcases moveOpen_cases s' r' (fun _ => .inb) c with ⟨h1, h2⟩ | ⟨m, h1, -⟩
    · simp [CSt.step, StateT.run, CSt.chanStep, h1, h2]
    · simp [CSt.step, StateT.run, CSt.chanStep, h1, CSt.mv]
  | read s' r' =>
    obtain ⟨rfl, rfl⟩ : s' = s ∧ r' = r := by simpa [CEv.chan] using he
    refine ⟨cap.canRead s' r' || cap.mal s' || cap.mal r',
      fun m => if IPay.isRes m then .lost else .inb,
      fun o => match o with
        | some m => [.saw s' r' m]
        | none => [], fun c => ?_⟩
    rcases moveOpen_cases s' r' (fun m => if IPay.isRes m then .lost else .inb) c with
      ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · simp [CSt.step, StateT.run, CSt.chanStep, h1, h2]
    · simp [CSt.step, StateT.run, CSt.chanStep, h1, h2]
      rfl
  | drop s' r' =>
    obtain ⟨rfl, rfl⟩ : s' = s ∧ r' = r := by simpa [CEv.chan] using he
    refine ⟨cap.canDrop s' r', fun _ => .lost, fun _ => [], fun c => ?_⟩
    rcases moveOpen_cases s' r' (fun _ => .lost) c with ⟨h1, h2⟩ | ⟨m, h1, -⟩
    · simp [CSt.step, StateT.run, CSt.chanStep, h1, h2]
    · simp [CSt.step, StateT.run, CSt.chanStep, h1, CSt.mv]
  | _ => simp [CEv.chan] at he

/-- The generating pairs of the independence of events, for the set `A` of footprints on
which actions of the adversary are independent of steps. -/
inductive EvInd0 (A : S.Foot → Prop) : CEv S P → CEv S P → Prop
  /-- Steps of distinct parties. -/
  | step (p q : P) : p ≠ q → EvInd0 A (.step p) (.step q)
  /-- A step of a party and an event on a channel of which the party is neither end. -/
  | stepChan (p : P) (e : CEv S P) (s r : P) : e.chan = some (s, r) → p ≠ s → p ≠ r →
      EvInd0 A (.step p) e
  /-- A step of a party and an injection on a channel to another party. -/
  | stepInj (p s r : P) (m : IPay S) : p ≠ r → EvInd0 A (.step p) (.inject s r m)
  /-- A step and an action of the adversary on a footprint of `A`. -/
  | stepAdv (p : P) (s : S.Foot) (a : S.Act s) : A s → EvInd0 A (.step p) (.adv s a)
  /-- Events on distinct channels. -/
  | chan (e e' : CEv S P) (s r s' r' : P) : e.chan = some (s, r) → e'.chan = some (s', r') →
      (s, r) ≠ (s', r') → EvInd0 A e e'
  /-- An event on a channel and an injection. -/
  | chanInj (e : CEv S P) (s r s' r' : P) (m : IPay S) : e.chan = some (s, r) →
      EvInd0 A e (.inject s' r' m)
  /-- Injections on distinct channels. -/
  | injInj (s r s' r' : P) (m m' : IPay S) : (s, r) ≠ (s', r') →
      EvInd0 A (.inject s r m) (.inject s' r' m')
  /-- An event on a channel and an action of the adversary. -/
  | chanAdv (e : CEv S P) (s r : P) (t : S.Foot) (a : S.Act t) : e.chan = some (s, r) →
      EvInd0 A e (.adv t a)
  /-- An injection and an action of the adversary. -/
  | injAdv (s r : P) (m : IPay S) (t : S.Foot) (a : S.Act t) :
      EvInd0 A (.inject s r m) (.adv t a)

/-- **Independence of events**, the symmetric closure of `EvInd0`: steps of distinct
parties; a step of a party and an event on a channel of which it is neither end, or an
injection to another party, or an action of the adversary on a footprint of `A`; events on
distinct channels; injections on distinct channels; an event on a channel or an injection and
an injection or an action of the adversary. -/
def EvInd (A : S.Foot → Prop) (a b : CEv S P) : Prop := EvInd0 A a b ∨ EvInd0 A b a

omit [DecidableEq P] in
/-- No event is independent of itself. -/
theorem EvInd.irrefl (A : S.Foot → Prop) (a : CEv S P) : ¬ EvInd A a a := by
  have h0 : ¬ EvInd0 A a a := by
    intro h
    cases h <;> simp_all [CEv.chan]
  exact fun h => h.elim h0 h0

omit [DecidableEq P] [DecidableEq V] in
/-- Steps of distinct parties are independent events. -/
theorem StepInd.evInd (A : S.Foot → Prop) {a b : CEv S P} (h : StepInd a b) : EvInd A a b := by
  cases h with
  | step p q hpq => exact .inl (.step p q hpq)

omit [DecidableEq P] [DecidableEq V] in
/-- Commutation of two events at a state is symmetric. -/
theorem commAt_symm [LawfulMonad T] {τ E O : Type} {step : E → StateT τ T O} {e e' : E}
    {t : τ} (h : CommAt step e e' t) : CommAt step e' e t := by
  have := congrArg (fun m => m >>= fun z => pure (z.2.1, z.1, z.2.2)) h
  simpa [CommAt] using this.symm

/-- A step of a party that is neither end of a channel commutes with an event on that channel. -/
theorem commAt_step_chan [LawfulMonad T] (cap : Caps P) {p s r : P} {e : CEv S P}
    (he : e.chan = some (s, r)) (hps : p ≠ s) (hpr : p ≠ r) (c : CSt S P V) :
    CommAt (CSt.step cap) (.step p) e c := by
  obtain ⟨en, g, ob, hstep⟩ := CSt.step_chan (V := V) cap he
  have h1 : ∀ c : CSt S P V, (CSt.step cap (.step p)).run c = c.pstep cap p := fun _ => rfl
  simp only [CommAt, hstep, h1, pure_bind]
  cases en with
  | false => simp [CSt.chanStep]
  | true =>
    simp only [CSt.chanStep, ↓reduceIte]
    exact (CSt.mv_pstep cap hps hpr g c fun o c' om => pure (o, ob om, c')).symm

/-- A step of a party commutes with an injection to another party. -/
theorem commAt_step_inj [LawfulMonad T] (cap : Caps P) {p r : P} (hpr : p ≠ r) (s : P)
    (m : IPay S) (c : CSt S P V) : CommAt (CSt.step cap) (.step p) (.inject s r m) c := by
  have h1 : ∀ c : CSt S P V, (CSt.step cap (.step p)).run c = c.pstep cap p := fun _ => rfl
  have h2 : ∀ c : CSt S P V, (CSt.step cap (.inject s r m)).run c = pure (
      if cap.mal s then
        ([], { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) })
      else ([], c)) := fun _ => rfl
  simp only [CommAt, h1, h2, pure_bind]
  cases hs : cap.mal s with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    exact (CSt.inj_pstep cap hpr s m c fun o c' => pure (o, [], c')).symm

/-- A pure event commutes with every action of the adversary. -/
theorem commAt_pure_adv [LawfulMonad T] (cap : Caps P) {e : CEv S P}
    (F : CSt S P V → List (Obs S P) × CSt S P V)
    (hF : ∀ c, (CSt.step cap e).run c = pure (F c)) (t : S.Foot) (a : S.Act t)
    (c : CSt S P V) : CommAt (CSt.step cap) e (.adv t a) c := by
  have h2 : ∀ c : CSt S P V, (CSt.step cap (.adv t a)).run c =
      S.place t a >>= fun n => pure ([.outc n], c) := fun _ => rfl
  simp only [CommAt, hF, h2, pure_bind, bind_assoc]

/-- A step of a party commutes with an action of the adversary on a footprint that the adversary
owns. -/
theorem commAt_step_adv [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term) (p : P)
    (s : S.Foot) (a : S.Act s) (hs : AdvOwns cap D st c.term s) :
    CommAt (CSt.step cap) (.step p) (.adv s a) c := by
  have hd := CSt.adv_pstep_diamond_wo cap D hL st c h p s a hs
  have := congrArg (fun (m : T (_ × (List (Obs S P) × CSt S P V))) =>
    (m >>= fun z => pure (z.2.1, [Obs.outc z.1], z.2.2) :
      T (List (Obs S P) × List (Obs S P) × CSt S P V))) hd
  have h1 : ∀ c : CSt S P V, (CSt.step cap (.step p)).run c = c.pstep cap p := fun _ => rfl
  have h2 : ∀ c : CSt S P V, (CSt.step cap (.adv s a)).run c =
      S.place s a >>= fun n => pure ([.outc n], c) := fun _ => rfl
  simp only [CommAt, h1, h2, bind_assoc, pure_bind] at this ⊢
  exact this.symm

/-- Events on distinct channels commute. -/
theorem commAt_chan_chan [LawfulMonad T] (cap : Caps P) {e e' : CEv S P} {s r s' r' : P}
    (he : e.chan = some (s, r)) (he' : e'.chan = some (s', r')) (hne : (s, r) ≠ (s', r'))
    (c : CSt S P V) : CommAt (CSt.step cap) e e' c := by
  obtain ⟨en, g, ob, hstep⟩ := CSt.step_chan (V := V) cap he
  obtain ⟨en', g', ob', hstep'⟩ := CSt.step_chan (V := V) cap he'
  obtain ⟨k1, k2⟩ := CSt.mv_mv hne g g' c
  have k4 := (CSt.mv_mv (Ne.symm hne) g' g c).2
  simp only [CommAt, hstep, hstep', pure_bind]
  cases en <;> cases en' <;> simp [CSt.chanStep, k1, k2, k4]

/-- An event on a channel commutes with an injection. -/
theorem commAt_chan_inj [LawfulMonad T] (cap : Caps P) {e : CEv S P} {s r : P}
    (he : e.chan = some (s, r)) (s' r' : P) (m : IPay S) (c : CSt S P V) :
    CommAt (CSt.step cap) e (.inject s' r' m) c := by
  obtain ⟨en, g, ob, hstep⟩ := CSt.step_chan (V := V) cap he
  have h2 : ∀ c : CSt S P V, (CSt.step cap (.inject s' r' m)).run c = pure (
      if cap.mal s' then
        ([], { c with adq := Function.update c.adq (s', r') (c.adq (s', r') ++ [m]) })
      else ([], c)) := fun _ => rfl
  simp only [CommAt, hstep, h2, pure_bind]
  cases en <;> cases cap.mal s' <;> simp [CSt.chanStep, CSt.mv]

/-- Injections on distinct channels commute. -/
theorem commAt_inj_inj [LawfulMonad T] (cap : Caps P) {s r s' r' : P}
    (hne : (s, r) ≠ (s', r')) (m m' : IPay S) (c : CSt S P V) :
    CommAt (CSt.step cap) (.inject s r m) (.inject s' r' m') c := by
  have h2 : ∀ (s r : P) (m : IPay S) (c : CSt S P V),
      (CSt.step cap (.inject s r m)).run c = pure (
        if cap.mal s then
          ([], { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) })
        else ([], c)) := fun _ _ _ _ => rfl
  simp only [CommAt, h2, pure_bind]
  cases cap.mal s <;> cases cap.mal s' <;>
    simp [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]

/-- The generating pairs of independent events commute at the states of the ownership
invariant at which the adversary owns the footprints of `A`. -/
theorem conc_commAt_ext0 [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) (A : S.Foot → Prop) (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term)
    (hA : ∀ s, A s → AdvOwns cap D st c.term s) {e e' : CEv S P} (hi : EvInd0 A e e') :
    CommAt (CSt.step cap) e e' c := by
  cases hi with
  | step p q hpq => exact conc_commAt cap D hL st c h (.step p q hpq)
  | stepChan p e s r he hps hpr => exact commAt_step_chan cap he hps hpr c
  | stepInj p s r m hpr => exact commAt_step_inj cap hpr s m c
  | stepAdv p s a hs => exact commAt_step_adv cap D hL st c h p s a (hA s hs)
  | chan e e' s r s' r' he he' hne => exact commAt_chan_chan cap he he' hne c
  | chanInj e s r s' r' m he => exact commAt_chan_inj cap he s' r' m c
  | injInj s r s' r' m m' hne => exact commAt_inj_inj cap hne m m' c
  | chanAdv e s r t a he =>
    obtain ⟨en, g, ob, hstep⟩ := CSt.step_chan (V := V) cap he
    exact commAt_pure_adv cap _ hstep t a c
  | injAdv s r m t a => exact commAt_pure_adv cap _ (fun _ => rfl) t a c

/-- **Independent events commute** at the states of the ownership invariant at which the
adversary owns the footprints of `A`. -/
theorem conc_commAt_ext [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) (A : S.Foot → Prop) (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term)
    (hA : ∀ s, A s → AdvOwns cap D st c.term s) {e e' : CEv S P} (hi : EvInd A e e') :
    CommAt (CSt.step cap) e e' c :=
  hi.elim (conc_commAt_ext0 cap D hL st A c h hA)
    fun h' => commAt_symm (conc_commAt_ext0 cap D hL st A c h hA h')

/-! ## Schedules up to swaps of independent events -/

/-- **Run equivalence of schedules up to swaps of independent events**, from every state of an
invariant `I` of the events that gives the ownership invariant and ownership of the footprints
of `A` by the adversary. -/
theorem concSys_exec_swapEq_inv [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P)
    (hL : LinOwn D) (st : D.St) (A : S.Foot → Prop) (I : CSt S P V → Prop)
    (hI : Pres (CSt.step cap) I) (hIw : ∀ c, I c → WO cap D st (fun _ => False) c.term)
    (hIA : ∀ c, I c → ∀ s, A s → AdvOwns cap D st c.term s) {l l' : List (CEv S P)}
    (hsw : SwapEq (EvInd A) l l') (c : CSt S P V) (hc : I c) :
    exec (CSt.step cap) l c = exec (CSt.step cap) l' c :=
  exec_eq_of_swapEq hI
    (fun t _ _ ht hi => conc_commAt_ext cap D hL st A t (hIw t ht) (hIA t ht) hi) hsw c hc

/-- **Run equivalence of schedules up to swaps of independent events**, from every state of the
ownership invariant: steps, deliveries, readings, droppings and injections, with no action of
the adversary independent of a step. -/
theorem concSys_exec_swapEq_ext [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P)
    (hL : LinOwn D) (st : D.St) {l l' : List (CEv S P)}
    (hsw : SwapEq (EvInd fun _ : S.Foot => False) l l') (c : CSt S P V)
    (h : WO cap D st (fun _ => False) c.term) :
    exec (CSt.step cap) l c = exec (CSt.step cap) l' c :=
  concSys_exec_swapEq_inv cap D hL st _ _ (wo_step cap D st) (fun _ h => h)
    (fun _ _ _ hs => hs.elim) hsw c h

/-- Two schedules with the same projection on every pair of dependent events give the same
computation of the final state. -/
theorem concSys_exec_proj_ext [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (hL : LinOwn D)
    (st : D.St) {l l' : List (CEv S P)}
    (hl : ∀ a b, ¬ EvInd (fun _ : S.Foot => False) a b → pairProj a b l = pairProj a b l')
    (c : CSt S P V) (h : WO cap D st (fun _ => False) c.term) :
    exec (CSt.step cap) l c = exec (CSt.step cap) l' c :=
  concSys_exec_swapEq_ext cap D hL st (swapEq_of_proj (EvInd.irrefl _) l l' hl) c h

/-- **Existence of a sequential representative**: a schedule with the projections of the
schedule in the order of the choreography on every pair of events dependent for `EvInd` gives
the stores of the centralised run, for a well-owned choreography without malicious parties. -/
theorem concSys_sched_seq_ext [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (D : OwnDisc S P) (hL : LinOwn D) (st en : D.St) (c : List (CAct S P V))
    (σ : P → V → ℕ) (ho : CStm.OwnedL D st en (c.map .act)) (l : List (CEv S P))
    (hl : ∀ a b, ¬ EvInd (fun _ : S.Foot => False) a b →
      pairProj a b l = pairProj a b (c.flatMap CAct.sched)) :
    (fun x => x.store) <$> exec (CSt.step cap) l (concSys cap c σ).init = (toI c σ).run := by
  have hw : WO cap D st (fun _ => False) (concSys cap c σ).init.term := by
    have := wo_init cap D st en (c.map .act) ho (honL_map_act cap hm c)
    simpa [concSys,
      show (CStm.item ∘ CStm.act : CAct S P V → RItem S P V) = RItem.act from rfl] using this
  rw [concSys_exec_proj_ext cap D hL st hl _ hw, ← concSys_sched_run cap hm c σ]
  have := exec_eq_runEvs (concSys cap c σ) (c.flatMap CAct.sched) (concSys cap c σ).init
  simp only [concSys, concSysR_step] at this ⊢
  rw [this]
  simp

end CatCrypt.Crypto.Choreography.Instr.Conc
