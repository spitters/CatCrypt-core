/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Hax.RustPanicFree

/-!
# Failure of `RustM` programs as a refinement level

A Rust program extracted by hax is a `RustM` computation: a value, a failure (a panic, an
arithmetic overflow, an index out of bounds) or divergence. `FailRef P c b` states that `c`
refines the pure value `b` under the precondition `P`: when `P` holds, `c` returns `b`, so
that failure and divergence occur only outside `P`. Its family form `FailRefOn P c f` states
it for a `RustM` function `c` and a pure function `f` at every argument.

The judgment is the triple `⦃P⦄ c ⦃fun r => r = b⦄` of the `Std.WP` interpretation of
`RustM` with the exception postcondition `⊥` (`failRef_iff_triple`), and the specification
`spec c (· = b)` of the Aeneas weakest precondition (`failRef_iff_spec`). It implies the panic
freedom `PanicFreeOn` of `UCMonad.RustMBridge` and the equation `liftRust (c x) = pure (f x)`
of the embedding into `SPComp`. The square form, in the double category of refinement squares
of `WRPDouble`, is `RustMFailSquare`; the graded form, with a failure probability, is
`RustMFailGraded`.

## Main definitions

* `FailRef P c b`: under `P`, `c = .ok b`.
* `FailRefOn P c f`: `FailRef (P x) (c x) (f x)` at every `x`.

## Main results

* `FailRef.pure`, `FailRef.bind`, `FailRef.ite`, `FailRef.map`, `FailRef.mono`,
  `FailRef.congr`: the rules of the monad operations, weakening of the precondition and change
  of the pure value under the precondition.
* `failRef_fail_iff`, `failRef_div_iff`, `failRef_guard_iff`: failure refines a value exactly
  under a false precondition; a guarded operation under its guard.
* `failRef_addM_w`, `failRef_subM_w`, `failRef_mulM_w`, `failRef_addM_iw`, `failRef_subM_iw`,
  `failRef_mulM_iw`, `failRef_indexM`: the bounded arithmetic and indexing of the hax runtime
  under their guards.
* `FailRefOn.bind`, `FailRefOn.comp_pure`, `FailRefOn.mono`, `FailRefOn.congr`: sequencing
  of families, and vertical composition with an agreement of pure functions under the
  precondition.
* `FailRefOn.loop`: the Aeneas `loop` refines a pure function `F` under an invariant, from a
  refinement of its body by a pure step function and a decreasing measure.
* `FailRefOn.forIn_list`: a `for` loop over a list whose body yields refines `List.foldl`.
* `failRef_iff_triple`, `failRef_iff_spec`, `FailRefOn.panicFreeOn`, `FailRef.liftRust_eq`:
  the bridges to the `Std.WP` triples, the Aeneas `spec`, `PanicFreeOn` and `liftRust`.

## Search words

panic freedom, overflow freedom, absence of runtime errors, refinement of a pure function,
extracted Rust, hax, RustM, failure outside the precondition
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.RustMFail

open UCMonad.RustMBridge (PanicFreeOn liftRust)
open CatCrypt.Core CatCrypt.Prob
open _root_.Std.WP Lean.Order

/-- `c` refines the pure value `b` under `P`: when `P` holds, `c` returns `b`. Failure and
divergence occur only outside `P`. -/
def FailRef {β : Type} (P : Prop) (c : RustM β) (b : β) : Prop :=
  P → c = .ok b

/-- The `RustM` function `c` refines the pure function `f` under the precondition `P`: at
every argument `x` with `P x`, `c x` returns `f x`. -/
def FailRefOn {α β : Type} (P : α → Prop) (c : α → RustM β) (f : α → β) : Prop :=
  ∀ x, FailRef (P x) (c x) (f x)

/-! ## Rules for single computations -/

section FailRef

variable {α β : Type}

/-- `pure b` refines `b` under every precondition. -/
theorem FailRef.pure (P : Prop) (b : β) : FailRef P (Pure.pure b : RustM β) b :=
  fun _ => rfl

/-- `.ok b` refines `b` under every precondition. -/
theorem FailRef.ok (P : Prop) (b : β) : FailRef P (.ok b : RustM β) b :=
  fun _ => rfl

/-- The precondition can be strengthened. -/
theorem FailRef.mono {P P' : Prop} {c : RustM β} {b : β} (h : FailRef P c b) (hP : P' → P) :
    FailRef P' c b :=
  fun hp => h (hP hp)

/-- The pure value can be changed under the precondition. -/
theorem FailRef.congr {P : Prop} {c : RustM β} {b b' : β} (h : FailRef P c b)
    (hb : P → b = b') : FailRef P c b' :=
  fun hp => (hb hp) ▸ h hp

/-- Sequencing: if `c` refines `a` under `P` and the continuation at `a` refines `b` under
`Q`, which `P` implies, the sequence refines `b` under `P`. -/
theorem FailRef.bind {P Q : Prop} {c : RustM α} {a : α} {k : α → RustM β} {b : β}
    (hc : FailRef P c a) (hk : FailRef Q (k a) b) (hPQ : P → Q) :
    FailRef P (c >>= k) b := by
  intro hp
  rw [hc hp]
  exact hk (hPQ hp)

/-- A conditional refines the conditional of the values, under the conditional of the
preconditions. -/
theorem FailRef.ite {P Q : Prop} (d : Prop) [Decidable d] {c₁ c₂ : RustM β} {b₁ b₂ : β}
    (h₁ : FailRef P c₁ b₁) (h₂ : FailRef Q c₂ b₂) :
    FailRef (if d then P else Q) (if d then c₁ else c₂) (if d then b₁ else b₂) := by
  split
  · exact h₁
  · exact h₂

/-- `Functor.map` of a pure function. -/
theorem FailRef.map {P : Prop} {c : RustM α} {a : α} (g : α → β) (h : FailRef P c a) :
    FailRef P (g <$> c) (g a) := by
  intro hp
  rw [h hp]
  rfl

/-- A failure refines a value exactly under a false precondition. -/
theorem failRef_fail_iff {P : Prop} (e : Error) (b : β) :
    FailRef P (.fail e : RustM β) b ↔ ¬ P :=
  ⟨fun h hp => (nomatch h hp), fun h hp => absurd hp h⟩

/-- Divergence refines a value exactly under a false precondition. -/
theorem failRef_div_iff {P : Prop} (b : β) :
    FailRef P (.div : RustM β) b ↔ ¬ P :=
  ⟨fun h hp => (nomatch h hp), fun h hp => absurd hp h⟩

/-- Every computation refines every value under `False`. -/
theorem FailRef.false (c : RustM β) (b : β) : FailRef False c b :=
  fun h => h.elim

/-- A guarded operation, `pure v` when the guard holds and a failure otherwise, refines `v`
exactly under preconditions that imply the guard. -/
theorem failRef_guard_iff {P : Prop} (g : Prop) [Decidable g] (v : β) (e : Error) :
    FailRef P (if g then Pure.pure v else .fail e : RustM β) v ↔ (P → g) := by
  constructor
  · intro h hp
    have := h hp
    split at this
    · assumption
    · exact nomatch this
  · intro h hp
    simp only [h hp, ite_true]
    rfl

/-- A guarded operation refines its value under its guard. -/
theorem failRef_guard (g : Prop) [Decidable g] (v : β) (e : Error) :
    FailRef g (if g then Pure.pure v else .fail e : RustM β) v :=
  (failRef_guard_iff g v e).2 id

/-! ## Bounded arithmetic of the hax runtime -/

/-- Checked unsigned addition of width `w` refines `a + b` when the sum fits. -/
theorem failRef_addM_w (w : ℕ) (a b : ℤ) :
    FailRef (0 ≤ a + b ∧ a + b < 2 ^ w) (Hax.addM_w w a b) (a + b) :=
  failRef_guard _ _ _

/-- Checked unsigned subtraction of width `w` refines `a - b` when the difference fits. -/
theorem failRef_subM_w (w : ℕ) (a b : ℤ) :
    FailRef (0 ≤ a - b ∧ a - b < 2 ^ w) (Hax.subM_w w a b) (a - b) :=
  failRef_guard _ _ _

/-- Checked unsigned multiplication of width `w` refines `a * b` when the product fits. -/
theorem failRef_mulM_w (w : ℕ) (a b : ℤ) :
    FailRef (0 ≤ a * b ∧ a * b < 2 ^ w) (Hax.mulM_w w a b) (a * b) :=
  failRef_guard _ _ _

/-- Checked signed addition of width `w` refines `a + b` when the sum fits. -/
theorem failRef_addM_iw (w : ℕ) (a b : ℤ) :
    FailRef (-2 ^ (w - 1) ≤ a + b ∧ a + b < 2 ^ (w - 1)) (Hax.addM_iw w a b) (a + b) :=
  failRef_guard _ _ _

/-- Checked signed subtraction of width `w` refines `a - b` when the difference fits. -/
theorem failRef_subM_iw (w : ℕ) (a b : ℤ) :
    FailRef (-2 ^ (w - 1) ≤ a - b ∧ a - b < 2 ^ (w - 1)) (Hax.subM_iw w a b) (a - b) :=
  failRef_guard _ _ _

/-- Checked signed multiplication of width `w` refines `a * b` when the product fits. -/
theorem failRef_mulM_iw (w : ℕ) (a b : ℤ) :
    FailRef (-2 ^ (w - 1) ≤ a * b ∧ a * b < 2 ^ (w - 1)) (Hax.mulM_iw w a b) (a * b) :=
  failRef_guard _ _ _

/-- Checked indexing refines the indexed element when the index is in bounds. -/
theorem failRef_indexM {γ : Type} [Inhabited γ] (a : Array γ) (i : ℤ) :
    FailRef (0 ≤ i ∧ i < a.size) (Hax.indexM a i) (Hax.index a i) :=
  failRef_guard _ _ _

/-! ## Bridges -/

/-- `FailRef` is the Aeneas specification `spec c (· = b)` under `P`. -/
theorem failRef_iff_spec {P : Prop} {c : RustM β} {b : β} :
    FailRef P c b ↔ (P → HaxLean.Aeneas.Std.WP.spec c (fun r => r = b)) := by
  refine forall_congr' fun _ => ?_
  cases c with
  | ok v => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | fail e => exact ⟨fun h => (nomatch h), fun h => False.elim h⟩
  | div => exact ⟨fun h => (nomatch h), fun h => False.elim h⟩

/-- `FailRef` is the `Std.WP` triple `⦃P⦄ c ⦃fun r => r = b⦄` with the exception
postcondition `⊥`. -/
theorem failRef_iff_triple {P : Prop} {c : RustM β} {b : β} :
    FailRef P c b ↔ Std.WP.Triple c P (fun r => r = b) Lean.Order.bot := by
  constructor
  · intro h
    refine ⟨fun hp => ?_⟩
    rw [h hp, HaxLean.Aeneas.Std.RustM.wp_ok]
  · intro h hp
    exact RustPanicFree.eq_ok_of_triple_eq h hp

/-- A refinement under `P` that holds makes `liftRust c` the point mass at `b`. -/
theorem FailRef.liftRust_eq {P : Prop} {c : RustM β} {b : β} (h : FailRef P c b) (hp : P) :
    liftRust c = SPComp.pure b := by
  rw [h hp]
  rfl

end FailRef

/-! ## Rules for families -/

section FailRefOn

variable {α β γ : Type}

/-- The precondition of a family can be strengthened. -/
theorem FailRefOn.mono {P P' : α → Prop} {c : α → RustM β} {f : α → β}
    (h : FailRefOn P c f) (hP : ∀ x, P' x → P x) : FailRefOn P' c f :=
  fun x => (h x).mono (hP x)

/-- Vertical composition with an agreement of pure functions under the precondition. -/
theorem FailRefOn.congr {P : α → Prop} {c : α → RustM β} {f g : α → β}
    (h : FailRefOn P c f) (hfg : ∀ x, P x → f x = g x) : FailRefOn P c g :=
  fun x => (h x).congr (hfg x)

/-- `pure ∘ f` refines `f` under every precondition. -/
theorem FailRefOn.pure (P : α → Prop) (f : α → β) :
    FailRefOn P (fun x => (Pure.pure (f x) : RustM β)) f :=
  fun x => FailRef.pure (P x) (f x)

/-- Sequencing of families: the intermediate value meets the precondition of the second
family under the precondition of the first. -/
theorem FailRefOn.bind {P : α → Prop} {Q : β → Prop} {c : α → RustM β} {f : α → β}
    {k : β → RustM γ} {g : β → γ} (hc : FailRefOn P c f) (hk : FailRefOn Q k g)
    (hPQ : ∀ x, P x → Q (f x)) : FailRefOn P (fun x => c x >>= k) (fun x => g (f x)) :=
  fun x => (hc x).bind (hk (f x)) (hPQ x)

/-- Sequencing with a pure function on the right: `c` followed by `pure ∘ g`. -/
theorem FailRefOn.comp_pure {P : α → Prop} {c : α → RustM β} {f : α → β} (g : β → γ)
    (hc : FailRefOn P c f) :
    FailRefOn P (fun x => c x >>= fun y => (Pure.pure (g y) : RustM γ)) (fun x => g (f x)) :=
  hc.bind (FailRefOn.pure (fun _ => True) g) (fun _ _ => trivial)

/-- A refinement of a family is panic freedom on its precondition. -/
theorem FailRefOn.panicFreeOn {P : α → Prop} {c : α → RustM β} {f : α → β}
    (h : FailRefOn P c f) : PanicFreeOn P c :=
  fun x hx => ⟨f x, h x hx⟩

/-- `FailRefOn` from `Std.WP` triples at every argument. -/
theorem failRefOn_iff_triple {P : α → Prop} {c : α → RustM β} {f : α → β} :
    FailRefOn P c f ↔ ∀ x, Std.WP.Triple (c x) (P x) (fun r => r = f x) Lean.Order.bot :=
  forall_congr' fun _ => failRef_iff_triple

/-! ## Loops -/

/-- **Loop rule.** The Aeneas `loop` of a body refines the pure function `F` under an
invariant `inv`, when the body refines a pure step function `step` under `inv`, a step that
finishes returns `F` of its state, and a step that continues keeps `inv` and `F` and decreases
the measure. -/
theorem FailRefOn.loop {inv : α → Prop}
    {body : α → RustM (HaxLean.Aeneas.Std.ControlFlow α β)}
    {step : α → HaxLean.Aeneas.Std.ControlFlow α β} (F : α → β) (measure : α → ℕ)
    (hbody : FailRefOn inv body step)
    (hdone : ∀ x y, inv x → step x = .done y → y = F x)
    (hcont : ∀ x x', inv x → step x = .cont x' →
      inv x' ∧ measure x' < measure x ∧ F x' = F x) :
    FailRefOn inv (HaxLean.Aeneas.Std.loop body) F := by
  intro x₀ hx₀
  have hspec := HaxLean.Aeneas.Std.loop.spec_decr_nat measure
    (fun x => inv x ∧ F x = F x₀) (fun y => y = F x₀) body x₀
    (fun x ⟨hx, hFx⟩ => by
      rw [hbody x hx]
      show (match step x with
        | .done y => y = F x₀
        | .cont x' => (inv x' ∧ F x' = F x₀) ∧ measure x' < measure x)
      cases hs : step x with
      | done y => exact (hdone x y hx hs).trans hFx
      | cont x' =>
        obtain ⟨hi, hm, hF⟩ := hcont x x' hx hs
        exact ⟨⟨hi, hF.trans hFx⟩, hm⟩)
    ⟨hx₀, rfl⟩
  exact (failRef_iff_spec.2 fun _ => hspec) trivial

/-- **`for` over a list.** A `for` loop over `l` whose body yields `g a s` under the
invariant `I`, which each step preserves, refines the left fold of `g` under `I`. -/
theorem FailRefOn.forIn_list {I : β → Prop} (l : List α)
    {body : α → β → RustM (ForInStep β)} (g : α → β → β)
    (hbody : ∀ a ∈ l, FailRefOn I (body a) (fun s => .yield (g a s)))
    (hI : ∀ a ∈ l, ∀ s, I s → I (g a s)) :
    FailRefOn I (fun s => forIn l s body) (fun s => l.foldl (fun s a => g a s) s) := by
  induction l with
  | nil => intro s _; rfl
  | cons a l ih =>
    intro s hs
    show forIn (a :: l) s body = .ok (l.foldl (fun s a => g a s) (g a s))
    rw [List.forIn_cons, hbody a (List.mem_cons_self) s hs]
    exact ih (fun a' ha' => hbody a' (List.mem_cons_of_mem a ha'))
      (fun a' ha' => hI a' (List.mem_cons_of_mem a ha')) (g a s)
      (hI a List.mem_cons_self s hs)

end FailRefOn

end CatCrypt.Refinement.RustMFail
