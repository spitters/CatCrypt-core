/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Schedules of a stateful handler over a monad, up to swaps of independent events

For a stateful handler over a monad `T` whose independent events commute at the states of an
invariant, two schedules related by swaps of adjacent independent events give the same
computation of the final state. Two schedules with the same projection on every pair of
dependent events are related by such swaps (the projection lemma of trace theory).

## Main definitions

* `exec`: the final state of the run of a list of events.
* `CommAt`, `Pres`: commutation of two events at a state, preservation of an invariant.
* `SwapEq`: schedules related by swaps of adjacent independent events.
* `pairProj`: the projection of a schedule on two events.

## Main results

* `exec_eq_of_swapEq`: schedules related by swaps give the same final state.
* `swapEq_of_proj`: schedules with equal projections on the dependent pairs are related by
  swaps.
* `exec_eq_of_proj`: such schedules give the same final state.

## References

* A. Mazurkiewicz, *Trace theory*, Petri Nets: Applications and Relationships to Other Models
  of Concurrency, LNCS 255 (1987): the projection lemma.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Sched

variable {T : Type → Type} [Monad T] {τ E O : Type}

/-- The final state of the run of a list of events. -/
def exec (step : E → StateT τ T O) : List E → τ → T τ
  | [], t => pure t
  | e :: es, t => (step e).run t >>= fun r => exec step es r.2

/-- The events `e` and `e'` commute at the state `t`: the two orders give the same outputs
and the same final state. -/
def CommAt (step : E → StateT τ T O) (e e' : E) (t : τ) : Prop :=
  ((step e).run t >>= fun a => (step e').run a.2 >>= fun b => pure (a.1, b.1, b.2)) =
    ((step e').run t >>= fun b => (step e).run b.2 >>= fun a => pure (a.1, b.1, a.2))

/-- Every step from a state of `Inv` is a computation followed by a pure choice of an output
and a state of `Inv`. -/
def Pres (step : E → StateT τ T O) (Inv : τ → Prop) : Prop :=
  ∀ t e, Inv t → ∃ (ι : Type) (m : T ι) (o : ι → O) (t' : ι → τ),
    (step e).run t = m >>= (fun i => pure (o i, t' i)) ∧ ∀ i, Inv (t' i)

/-- The schedules related by swaps of adjacent independent events. -/
inductive SwapEq (ind : E → E → Prop) : List E → List E → Prop
  | refl (l : List E) : SwapEq ind l l
  | swap (l₁ l₂ : List E) (e e' : E) : ind e e' →
      SwapEq ind (l₁ ++ e :: e' :: l₂) (l₁ ++ e' :: e :: l₂)
  | trans {l₁ l₂ l₃ : List E} : SwapEq ind l₁ l₂ → SwapEq ind l₂ l₃ → SwapEq ind l₁ l₃

/-- The run of two commuting events at the head of a schedule. -/
theorem exec_swap [LawfulMonad T] {step : E → StateT τ T O} {e e' : E} {t : τ}
    (h : CommAt step e e' t) (es : List E) :
    exec step (e :: e' :: es) t = exec step (e' :: e :: es) t := by
  have := congrArg (· >>= fun x => exec step es x.2.2) h
  simpa [exec] using this

/-- Runs that agree at the states of the invariant agree after a common prefix. -/
theorem exec_append_congr [LawfulMonad T] {step : E → StateT τ T O} {Inv : τ → Prop}
    (hP : Pres step Inv) {l l' : List E} (h : ∀ t, Inv t → exec step l t = exec step l' t)
    (l₁ : List E) : ∀ t, Inv t → exec step (l₁ ++ l) t = exec step (l₁ ++ l') t := by
  induction l₁ with
  | nil => exact h
  | cons e l₁ ih =>
    intro t ht
    obtain ⟨ι, m, o, t', hm, hI⟩ := hP t e ht
    simp only [List.cons_append, exec, hm, bind_assoc, pure_bind]
    congr 1
    funext i
    exact ih _ (hI i)

/-- **Schedules related by swaps of independent events give the same final state.** -/
theorem exec_eq_of_swapEq [LawfulMonad T] {step : E → StateT τ T O} {Inv : τ → Prop}
    {ind : E → E → Prop} (hP : Pres step Inv)
    (hc : ∀ t e e', Inv t → ind e e' → CommAt step e e' t)
    {l l' : List E} (h : SwapEq ind l l') : ∀ t, Inv t → exec step l t = exec step l' t := by
  induction h with
  | refl l => exact fun _ _ => rfl
  | swap l₁ l₂ e e' hi =>
    exact exec_append_congr hP (fun t ht => exec_swap (hc t e e' ht hi) l₂) l₁
  | trans _ _ ih₁ ih₂ => exact fun t ht => (ih₁ t ht).trans (ih₂ t ht)

/-- Swaps under a common head. -/
theorem SwapEq.cons {ind : E → E → Prop} (a : E) {l l' : List E} (h : SwapEq ind l l') :
    SwapEq ind (a :: l) (a :: l') := by
  induction h with
  | refl l => exact .refl _
  | swap l₁ l₂ e e' hi => exact .swap (a :: l₁) l₂ e e' hi
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- An event moves to the right past events it is independent of. -/
theorem SwapEq.move {ind : E → E → Prop} (a : E) (pre post : List E)
    (h : ∀ b ∈ pre, ind a b) : SwapEq ind (a :: (pre ++ post)) (pre ++ a :: post) := by
  induction pre with
  | nil => exact .refl _
  | cons b pre ih =>
    exact .trans (.swap [] (pre ++ post) a b (h b (by simp)))
      (SwapEq.cons b (ih fun c hc => h c (by simp [hc])))

open Classical in
/-- The projection of a schedule on the events `a` and `b`. -/
noncomputable def pairProj (a b : E) (l : List E) : List E := l.filter fun e => e = a ∨ e = b

/-- **Projection lemma**: two schedules with the same projection on every pair of dependent
events are related by swaps of independent events, for an irreflexive independence. -/
theorem swapEq_of_proj {ind : E → E → Prop} (hirr : ∀ a, ¬ ind a a) :
    ∀ (l l' : List E), (∀ a b, ¬ ind a b → pairProj a b l = pairProj a b l') → SwapEq ind l l' := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => exact .refl _
    | cons a l' =>
      have := h a a (hirr a)
      simp [pairProj] at this
  | cons a l ih =>
    intro l' h
    have hmem : a ∈ l' := by
      have := h a a (hirr a)
      have h1 : a ∈ pairProj a a l' := by rw [← this]; simp [pairProj]
      exact (List.mem_filter.1 h1).1
    obtain ⟨pre, post, rfl, hpre⟩ := List.eq_append_cons_of_mem hmem
    have key : ∀ c d, ¬ ind c d → (a = c ∨ a = d) → pairProj c d pre = [] := by
      intro c d hcd hacd
      by_contra hne
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
      have hxm : x ∈ pairProj c d pre := by rw [hx]; simp
      have hxp : x ∈ pre := (List.mem_filter.1 hxm).1
      have := h c d hcd
      simp only [pairProj, List.filter_append] at this hx
      rw [hx] at this
      simp only [List.filter_cons, hacd, decide_true, ite_true, List.cons_append,
        List.cons.injEq] at this
      exact hpre (this.1 ▸ hxp)
    have hind : ∀ b ∈ pre, ind a b := by
      intro b hb
      by_contra hn
      have := key a b hn (Or.inl rfl)
      have hb' : b ∈ pairProj a b pre := List.mem_filter.2 ⟨hb, by simp⟩
      rw [this] at hb'
      simp at hb'
    have hrec : ∀ c d, ¬ ind c d → pairProj c d l = pairProj c d (pre ++ post) := by
      intro c d hcd
      have := h c d hcd
      by_cases hacd : a = c ∨ a = d
      · have hk := key c d hcd hacd
        simp only [pairProj, List.filter_append] at this hk ⊢
        simpa [List.filter_cons, hacd, hk] using this
      · simp only [pairProj, List.filter_append] at this ⊢
        simpa [List.filter_cons, hacd] using this
    exact .trans (SwapEq.cons a (ih _ hrec)) (SwapEq.move a pre post hind)

/-- **Schedules with the same projection on every pair of dependent events give the same final
state.** -/
theorem exec_eq_of_proj [LawfulMonad T] {step : E → StateT τ T O} {Inv : τ → Prop}
    {ind : E → E → Prop} (hirr : ∀ a, ¬ ind a a) (hP : Pres step Inv)
    (hc : ∀ t e e', Inv t → ind e e' → CommAt step e e' t) {l l' : List E}
    (h : ∀ a b, ¬ ind a b → pairProj a b l = pairProj a b l') (t : τ) (ht : Inv t) :
    exec step l t = exec step l' t :=
  exec_eq_of_swapEq hP hc (swapEq_of_proj hirr l l' h) t ht

end CatCrypt.Crypto.Choreography.Sched
