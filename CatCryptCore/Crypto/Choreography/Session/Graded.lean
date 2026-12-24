/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Multiparty
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Operations

/-!
# Graded refinement of multiparty session protocols

This file adds a *graded refinement calculus* on top of the multiparty local
protocols `MProto` of multiparty session consistency.
It is the **skeleton of a computationally-graded multiparty session logic**: a
refinement relation `Sub ε p q` between two local protocols, annotated by a
grade `ε : ℝ≥0∞`.

## The intended semantics (the programme, not formalised here)

The grade is meant to be instantiated by the security pseudometric `sdist` of
the framework's metric `Q₀`-monad, so that `Sub ε p q` reads as

> *the endpoint executions of the two protocols `p` and `q` are within
> statistical distance `ε`.*

Under that reading the additive grade of `sub_trans` — refining `p` to `q`
within `ε₁` and `q` to `r` within `ε₂` yields `p` to `r` within `ε₁ + ε₂` — is
exactly the **hybrid argument** bound: statistical distance is subadditive along
a chain of intermediate games, and the total advantage is the sum of the
per-hop advantages. `sub_zero_eq` (grade `0` collapses to equality) is the
statement that an adversary with zero advantage cannot distinguish, and `relax`
is monotone weakening of a security bound.

**That semantic adequacy — grade `=` `sdist` of the endpoint denotations — is a
stated programme and is NOT proved in this file.** What is proved here is the
grade *algebra* that any such instantiation reuses: `Sub` is a preorder graded
by the **Lawvere quantale** `(ℝ≥0∞, ≥, +, 0)` (a commutative unital quantale
whose unit `0` is the empty distance and whose multiplication `+` accumulates
distance). Concretely:

* `sub_refl`   — reflexivity at the unit grade `0`;
* `sub_relax`  — grade weakening (`ε ≤ ε' → Sub ε → Sub ε'`), the quantale order;
* `sub_trans`  — transitivity that *adds* grades (the hybrid bound);
* `sub_zero_eq`— soundness of the unit: at grade `0` refinement is equality.

The two congruence rules (`Sub.send`/`Sub.recv`) propagate a grade through the
protocol structure unchanged: refining under a common communication prefix costs
nothing extra, matching the fact that a shared prefix is executed identically on
both sides.

## References

* Hinrichsen, Bengtson, Krebbers, *Actris: session-type based reasoning in
  separation logic*, POPL 2020 — the session substrate `Multiparty.lean`
  generalises.
* Lawvere, *Metric spaces, generalized logic, and closed categories*, 1973 —
  the `(ℝ≥0∞, ≥, +, 0)` quantale grading a preorder into a generalised metric.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Crypto.Choreography.Session

universe u v

variable {P : Type u} {V : Type v}

/-- **Graded refinement** of multiparty local protocols. `Sub ε p q` is the
smallest relation such that:

* `done` refines `done` at grade `0`;
* a `send`/`recv` refines a `send`/`recv` with the *same* counterparty and the
  *same* payload predicate whenever every continuation refines at grade `ε`;
* grades may be weakened upward (`relax`).

Intended reading: the endpoint executions of `p` and `q` differ by at most the
statistical distance `ε` (see the module docstring). -/
inductive Sub : ℝ≥0∞ → MProto P V → MProto P V → Prop where
  | done : Sub 0 .done .done
  | send {ε : ℝ≥0∞} {b : P} {Φ : V → Prop} {k k' : V → MProto P V}
      (h : ∀ v, Sub ε (k v) (k' v)) : Sub ε (.send b Φ k) (.send b Φ k')
  | recv {ε : ℝ≥0∞} {a : P} {Φ : V → Prop} {k k' : V → MProto P V}
      (h : ∀ v, Sub ε (k v) (k' v)) : Sub ε (.recv a Φ k) (.recv a Φ k')
  | relax {ε ε' : ℝ≥0∞} {p q : MProto P V}
      (h : Sub ε p q) (hle : ε ≤ ε') : Sub ε' p q

/-- **Grade weakening.** A named form of the `relax` constructor: a refinement
holding at grade `ε` holds at any larger grade `ε'`. This is the order of the
Lawvere quantale `(ℝ≥0∞, ≥, +, 0)` entering the calculus. -/
theorem sub_relax {ε ε' : ℝ≥0∞} {p q : MProto P V}
    (h : Sub ε p q) (hle : ε ≤ ε') : Sub ε' p q := Sub.relax h hle

/-- **Reflexivity at the unit grade.** Every protocol refines itself at grade
`0`: with no distance budget spent, a protocol is indistinguishable from
itself. -/
theorem sub_refl : ∀ (p : MProto P V), Sub 0 p p
  | .done => Sub.done
  | .send _ _ k => Sub.send (fun v => sub_refl (k v))
  | .recv _ _ k => Sub.recv (fun v => sub_refl (k v))

/-- Inversion for `done`: any protocol refining `done` (at any grade) is `done`.
Stated in hypothesis-equation form so the induction generalises the index. -/
theorem sub_done_inv {ε : ℝ≥0∞} {p r : MProto P V} (h : Sub ε p r) :
    p = MProto.done → r = MProto.done := by
  induction h with
  | done => intro _; rfl
  | send _ _ => intro heq; simp at heq
  | recv _ _ => intro heq; simp at heq
  | relax _ _ ih => intro heq; exact ih heq

/-- Inversion for `send`: a refinement of `send b Φ k` at grade `ε` is a
refinement into another `send b Φ k'` whose continuations refine at the *same*
grade `ε`. The `relax` case reinstates the grade by weakening each
continuation, so the returned grade is uniform. -/
theorem sub_send_inv {ε : ℝ≥0∞} {p r : MProto P V} (h : Sub ε p r) :
    ∀ {b : P} {Φ : V → Prop} {k : V → MProto P V}, p = MProto.send b Φ k →
      ∃ k', r = MProto.send b Φ k' ∧ ∀ v, Sub ε (k v) (k' v) := by
  induction h with
  | done => intro b Φ k heq; simp at heq
  | send h _ => intro b Φ k heq; injection heq with hb hΦ hk; subst hb hΦ hk
                exact ⟨_, rfl, h⟩
  | recv _ _ => intro b Φ k heq; simp at heq
  | relax _ hle ih =>
      intro b Φ k heq
      obtain ⟨k', rfl, hk⟩ := ih heq
      exact ⟨k', rfl, fun v => sub_relax (hk v) hle⟩

/-- Inversion for `recv`, dual to `sub_send_inv`. -/
theorem sub_recv_inv {ε : ℝ≥0∞} {p r : MProto P V} (h : Sub ε p r) :
    ∀ {a : P} {Φ : V → Prop} {k : V → MProto P V}, p = MProto.recv a Φ k →
      ∃ k', r = MProto.recv a Φ k' ∧ ∀ v, Sub ε (k v) (k' v) := by
  induction h with
  | done => intro a Φ k heq; simp at heq
  | send _ _ => intro a Φ k heq; simp at heq
  | recv h _ => intro a Φ k heq; injection heq with ha hΦ hk; subst ha hΦ hk
                exact ⟨_, rfl, h⟩
  | relax _ hle ih =>
      intro a Φ k heq
      obtain ⟨k', rfl, hk⟩ := ih heq
      exact ⟨k', rfl, fun v => sub_relax (hk v) hle⟩

/-- **Transitivity with additive grades — the hybrid bound.** Refining `p` to
`q` within `ε₁` and `q` to `r` within `ε₂` refines `p` to `r` within `ε₁ + ε₂`.
Reading the grade as `sdist`, this is the triangle inequality / hybrid argument:
the total advantage over a chain is the sum of the per-hop advantages.

The proof inducts on the first derivation, generalising the second; each
structural head is analysed against `q` through the corresponding inversion
lemma (which folds any trailing `relax` on the second derivation into a uniform
grade), and the `relax` case of the first derivation absorbs its slack by
monotonicity of `+`. -/
theorem sub_trans {ε₁ ε₂ : ℝ≥0∞} {p q r : MProto P V}
    (h1 : Sub ε₁ p q) (h2 : Sub ε₂ q r) : Sub (ε₁ + ε₂) p r := by
  induction h1 generalizing ε₂ r with
  | done =>
      obtain rfl := sub_done_inv h2 rfl
      rw [zero_add]; exact h2
  | @send ε b Φ k k' _ ih =>
      obtain ⟨k'', rfl, hk⟩ := sub_send_inv h2 rfl
      exact Sub.send (fun v => ih v (hk v))
  | @recv ε a Φ k k' _ ih =>
      obtain ⟨k'', rfl, hk⟩ := sub_recv_inv h2 rfl
      exact Sub.recv (fun v => ih v (hk v))
  | @relax ε ε' p q _ hle ih =>
      exact sub_relax (ih h2) (add_le_add hle (le_refl _))

/-- Grade-`0` refinement, extracted from any grade: if `Sub ε p q` and `ε = 0`
then `p = q`. The `relax` case uses `ε₀ ≤ 0 → ε₀ = 0` to recover the underlying
derivation at grade `0`. -/
theorem sub_eq_of_zero {ε : ℝ≥0∞} {p q : MProto P V} (h : Sub ε p q) :
    ε = 0 → p = q := by
  induction h with
  | done => intro _; rfl
  | @send ε b Φ k k' _ ih =>
      intro hε; have hk : k = k' := funext fun v => ih v hε; rw [hk]
  | @recv ε a Φ k k' _ ih =>
      intro hε; have hk : k = k' := funext fun v => ih v hε; rw [hk]
  | relax _ hle ih =>
      intro hε; exact ih (nonpos_iff_eq_zero.mp (hε ▸ hle))

/-- **Soundness of the unit grade.** At grade `0` the refinement relation is
structural equality: zero statistical distance means the two protocols are
equal. A refinement between distinct protocols therefore has a positive grade. -/
theorem sub_zero_eq {p q : MProto P V} (h : Sub 0 p q) : p = q :=
  sub_eq_of_zero h rfl

end CatCrypt.Crypto.Choreography.Session
