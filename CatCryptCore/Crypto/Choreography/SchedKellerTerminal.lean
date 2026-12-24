/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SchedKeller

/-!
# Keller's theorem: terminal schedules of a persistent commutative control system

In a deterministic control system that is persistent and in which distinct enabled events commute,
any two schedules that end at a terminal state are related by exchanges of events enabled at the
same state, and a semantics over the system gives them the same run.

## Main definitions

* `Keller`: invariance of a predicate on control states, persistence of enabled events, and
  commutation of distinct enabled events.

## Main results

* `LSwapEq.path`: exchanges of independent events preserve the schedules enabled along the system.
* `lswapEq_of_terminal`: Keller's theorem, two schedules ending at a terminal state are related
  by `LSwapEq`.
* `exec_eq_of_lswapEq_of_keller`: schedules related by `LSwapEq` give the same run, with
  the path preservation discharged from `Keller`.
* `exec_eq_of_terminal`: two schedules that end at a terminal shape give the same run.

## References

* R. M. Keller, *Formal verification of parallel programs*, Communications of the ACM 19(7),
  1976.
* N. Lynch, E. Stark, *A proof of the Kahn principle for input/output automata*, Information
  and Computation 82(1), 1989.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Sched

variable {T : Type → Type} [Monad T] {τ σ E O : Type}

/-- A deterministic control system is a Keller system on `J`: `J` is invariant under enabled
events, an enabled event stays enabled after a distinct enabled event, and distinct enabled events
commute. -/
structure Keller (δ : E → σ → σ) (en : σ → E → Bool) (J : σ → Prop) : Prop where
  /-- `J` is invariant under enabled events. -/
  inv : ∀ s e, J s → en s e = true → J (δ e s)
  /-- Persistence: an enabled event stays enabled after a distinct enabled event. -/
  pers : ∀ s e e', J s → e ≠ e' → en s e = true → en s e' = true → en (δ e s) e' = true
  /-- Commutativity of distinct enabled events. -/
  diam : ∀ s e e', J s → e ≠ e' → en s e = true → en s e' = true →
    δ e' (δ e s) = δ e (δ e' s)

variable {δ : E → σ → σ} {en : σ → E → Bool} {J : σ → Prop}

/-- Exchanges of independent events preserve the schedules enabled along the system. -/
theorem LSwapEq.path (hK : Keller δ en J) {s : σ} {l l' : List E}
    (h : LSwapEq δ (kInd en) s l l') (hs : J s) (hp : Path δ en s l) : Path δ en s l' := by
  induction h with
  | refl s l => exact hp
  | swap s e e' l hi =>
    obtain ⟨hne, he, he'⟩ := hi
    have hd := hK.diam s e' e hs (Ne.symm hne) he' he
    refine ⟨he', hK.pers s e' e hs (Ne.symm hne) he' he, ?_⟩
    rw [hd]; exact hp.2.2
  | cons s e l l' h ih => exact ⟨hp.1, ih (hK.inv s e hs hp.1) hp.2⟩
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ hs (ih₁ hs hp)

/-- The enabled events of a schedule form a schedule enabled along the system. -/
theorem effSub_path (l : List E) (s : σ) : Path δ en s (effSub δ en l s) := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih => by_cases h : en s e = true <;> simp [h, ih]

/-- The control state reached by the enabled events of a schedule is that of the schedule. -/
theorem shRun_effSub (l : List E) (s : σ) : shRun δ en (effSub δ en l s) s = shRun δ en l s := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih => by_cases h : en s e = true <;> simp [h, ih]

/-- An event enabled at `s` and absent from a schedule is still enabled where the schedule ends. -/
theorem enabled_of_not_mem (hK : Keller δ en J) {e : E} {l : List E} {s : σ} (hs : J s)
    (he : en s e = true) (hp : Path δ en s l) (hn : e ∉ l) :
    en (shRun δ en l s) e = true := by
  induction l generalizing s with
  | nil => simpa using he
  | cons x l ih =>
    have hx : x ≠ e := fun h => hn (by simp [h])
    have hxs := hp.1
    simp only [shRun_cons, hxs, ite_true]
    exact ih (hK.inv s x hs hxs) (hK.pers s x e hs hx hxs he) hp.2
      (fun h => hn (List.mem_cons_of_mem _ h))

/-- A schedule containing `e` splits at the first occurrence of `e`. -/
theorem exists_split {e : E} {l : List E} (h : e ∈ l) :
    ∃ a b, l = a ++ e :: b ∧ e ∉ a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x = e
    · exact ⟨[], l, by simp [hx], by simp⟩
    · obtain ⟨a, b, hl, ha⟩ := ih (List.mem_of_ne_of_mem (Ne.symm hx) h)
      exact ⟨x :: a, b, by simp [hl], by simp [Ne.symm hx, ha]⟩

/-- Moving an enabled event `e` to the front of a schedule that first runs it later. -/
theorem move_front (hK : Keller δ en J) {e : E} {a b : List E} {s : σ} (hs : J s)
    (he : en s e = true) (hp : Path δ en s (a ++ e :: b)) (hn : e ∉ a) :
    LSwapEq δ (kInd en) s (a ++ e :: b) (e :: (a ++ b)) ∧ Path δ en (δ e s) (a ++ b) ∧
      shRun δ en (a ++ b) (δ e s) = shRun δ en (a ++ e :: b) s := by
  induction a generalizing s with
  | nil => exact ⟨.refl _ _, by simpa using hp.2, by simp [he]⟩
  | cons x a ih =>
    have hx : x ≠ e := fun h => hn (by simp [h])
    have hxs := hp.1
    obtain ⟨h1, h2, h3⟩ := ih (hK.inv s x hs hxs) (hK.pers s x e hs hx hxs he) hp.2
      (fun h => hn (List.mem_cons_of_mem _ h))
    have hd := hK.diam s x e hs hx hxs he
    have hex := hK.pers s e x hs (Ne.symm hx) he hxs
    refine ⟨?_, ?_, ?_⟩
    · exact (LSwapEq.cons s x _ _ h1).trans (.swap s x e _ ⟨hx, hxs, he⟩)
    · simp only [List.cons_append, path_cons]
      exact ⟨hex, by rw [← hd]; exact h2⟩
    · simp only [List.cons_append, shRun_cons, hxs, hex, ite_true]
      rw [← hd, h3]

/-- `LSwapEq` is symmetric. -/
theorem lswapEq_symm {s : σ} {l l' : List E} (h : LSwapEq δ (kInd en) s l l') :
    LSwapEq δ (kInd en) s l' l := by
  induction h with
  | refl s l => exact .refl _ _
  | swap s e e' l hi => exact .swap s e' e l ⟨Ne.symm hi.1, hi.2.2, hi.2.1⟩
  | cons s e l l' h ih => exact .cons s e _ _ ih
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- **Keller's theorem.** Two schedules enabled along a Keller system that end at terminal states
are related by exchanges of events enabled at the same state. -/
theorem lswapEq_of_terminal (hK : Keller δ en J) {s : σ} {l l' : List E} (hs : J s)
    (hp : Path δ en s l) (hp' : Path δ en s l')
    (hc : Terminal en (shRun δ en l s)) (hc' : Terminal en (shRun δ en l' s)) :
    LSwapEq δ (kInd en) s l l' := by
  induction l generalizing s l' with
  | nil =>
    cases l' with
    | nil => exact .refl _ _
    | cons x l' => exact absurd hp'.1 (by simpa using hc x)
  | cons e l ih =>
    have he := hp.1
    have hmem : e ∈ l' := by
      by_contra hn
      have := enabled_of_not_mem hK hs he hp' hn
      rw [hc' e] at this
      exact Bool.false_ne_true this
    obtain ⟨a, b, rfl, ha⟩ := exists_split hmem
    obtain ⟨h1, h2, h3⟩ := move_front hK hs he hp' ha
    have := ih (hK.inv s e hs he) hp.2 h2 (by simpa [he] using hc)
      (by rw [h3]; exact hc')
    exact (LSwapEq.cons s e _ _ this).trans (lswapEq_symm h1)

/-- Schedules related by `LSwapEq` give the same run; the path preservation follows from
`Keller`. -/
theorem exec_eq_of_lswapEq_of_keller [LawfulMonad T] {step : E → StateT τ T O} {Inv : τ → Prop}
    {sh : τ → σ} (hK : Keller δ en J) (hS : Sem δ en J step Inv sh) {s : σ} {l l' : List E}
    (h : LSwapEq δ (kInd en) s l l') (t : τ) (ht : Inv t) (hs : sh t = s)
    (hp : Path δ en s l) : exec step l t = exec step l' t :=
  exec_eq_of_lswapEq hS (fun _ _ _ hJ h' hp' => LSwapEq.path hK h' hJ hp') h t ht hs hp

/-- **Determinacy.** Two schedules that end at terminal shapes give the same run. -/
theorem exec_eq_of_terminal [LawfulMonad T] {step : E → StateT τ T O} {Inv : τ → Prop}
    {sh : τ → σ} (hK : Keller δ en J) (hS : Sem δ en J step Inv sh) {l l' : List E} (t : τ)
    (ht : Inv t) (hc : Terminal en (shRun δ en l (sh t)))
    (hc' : Terminal en (shRun δ en l' (sh t))) : exec step l t = exec step l' t := by
  have hJ := hS.shape t ht
  rw [exec_eq_exec_effSub hS l t ht, exec_eq_exec_effSub hS l' t ht]
  exact exec_eq_of_lswapEq_of_keller hK hS
    (lswapEq_of_terminal hK hJ (effSub_path l _) (effSub_path l' _)
      (by rwa [shRun_effSub]) (by rwa [shRun_effSub])) t ht rfl (effSub_path l _)

end CatCrypt.Crypto.Choreography.Sched
