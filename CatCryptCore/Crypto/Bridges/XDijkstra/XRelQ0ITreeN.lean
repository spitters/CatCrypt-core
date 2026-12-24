/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.XDijkstra.XPostShape
public import CatCryptCore.XDijkstra.Rel.XRelQ0
public import CatCryptCore.Crypto.UCMonad.ITreeNInstance
public import CatCryptCore.Crypto.UCMonad.ITreeNMultiSession


@[expose] public section
set_option autoImplicit false

/-!
# `XRelQ0ITreeN`: XDijkstra grounded on the concurrent Q₀-monad `ITreeN`

`XRelQ0.lean` grounds the fused graded+relational axis of the XDijkstra framework
on the classical sub-distribution monad `SDistr`: the grade is the coupling error
`ε`, `RelQ0.liftR ε R` is the graded relational lifting, and grade-additive
sequencing (`xrelQ0_seq`, `ε + δ`) is at once the XDijkstra grade accumulation and
the pRHL coupling composition.

This file carries the same fused axis to the concurrent Q₀-monad
`ITreeN n emptyEvSig` — the round-structured UC monad whose ε-metric `ucSdist`
(`= sdistITreeN`) is the concurrent statistical advantage. It establishes two
results.

## 1. The concurrent advantage is the XDijkstra grade (the metric side)

`ITreeN n emptyEvSig` is a `UCMonadMetric` (`inferInstance`), and its ε-metric
`ucSdist` is definitionally `sdistITreeN` — the concurrent advantage obtained by
flattening every round and taking statistical distance. We carry that advantage
as the head grade of an `XPredTrans` at the `.graded ℝ≥0∞ .pure` shape
(`itreeAdvStep`), and reuse `XRelQ0`'s grade machinery:

* `itreeAdv_is_grade` — the concurrent advantage `ucSdist f g` is exactly the head
  grade of `itreeAdvStep` at that shape;
* `xseq_grade_is_concurrent_sum` — the `xseq` head grade of two advantage steps is
  `ε + δ` (`grade_is_coupling_error`): the grade accumulates additively, the way
  `sdistITreeN_triangle` / `UCEmulatesConcurrent_trans` accumulate the concurrent
  advantage;
* `concurrent_advantage_le_grade` — the concurrent advantage `sdistITreeN f₀ f₂` is
  bounded by the sequenced grade `ε + δ`: the XDijkstra budget VC `grade ≤ budget`
  is the concurrent advantage bound (triangle inequality);
* `uc_concurrent_grade_additive` — two concurrent-UC emulations at grades `ε₁`,
  `ε₂` compose (`UCEmulatesConcurrent_trans`) to one at the `xseq` grade
  `ε₁ + ε₂`: grade-additive sequencing is ε-additive concurrent UC composition.

## 2. `RelQ0 (ITreeN n emptyEvSig)` and the graded relational triple on the concurrent monad

`ITreeN` flattens to the stateful sub-distribution monad
`SPComp α = Heap → SDistr (α × Heap)`, not the plain `SDistr` that `RelQ0` is built
for. `SPComp` is first equipped with a graded relational lifting — the per-heap,
heap-preserving approximate coupling `spCompLiftR` — reducing its four `RelQ0`
laws to `liftRApprox`'s (`instRelQ0SPComp`). Pulling that back through the monad
morphism `ITreeN.flattenAll` (`flattenAll_done`, `flattenAll_bind`) gives
`instRelQ0ITreeN : RelQ0 (ITreeN n emptyEvSig)`, so `XRelTripleQ0` and its
grade-additive `xrelQ0_seq` run verbatim on the concurrent monad
(`XRelTripleITreeN`, `itreeN_graded_relational_seq`).

## The scheduling caveat

The `RelQ0` lifting on `ITreeN` is defined through `flattenAll`, which collapses the
round structure into a single `SPComp`. It is therefore the sequential-collapse
graded coupling — the fragment that fits `RelQ0.liftR`'s monadic shape (two single
monadic values, a value-passing bind), not the schedule-aware concurrent coupling:
`UCEmulatesConcurrent` is `∀ A, ∃ S, sdistITreeN (π >>= A) (F >>= S) ≤ ε` — a
two-sided ∀∃ over a per-round adversary `A` interleaving between rounds — and that
round-interleaving quantification has no place in the monadic `liftR ε R m₁ m₂`,
which relates two fixed monadic values. The concurrent coupling is strictly richer
than a `RelQ0.liftR`; the metric grounding of §1 keeps the round structure inside
`sdistITreeN` and the `UCEmulatesConcurrent` ∀∃, whereas §2's `liftR` captures only
its round-collapsed shadow: the monadic relational lifting sees only the flattened
advantage, while the concurrent advantage lives in the ∀∃ metric.
-/

namespace CatCrypt.XDijkstra

open scoped ENNReal
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad UCMonad.ITreeNUC

/-! ## 1. The concurrent advantage is the XDijkstra grade

`ucSdist` on `ITreeN n emptyEvSig` is `sdistITreeN n emptyEvSig emptyHandler` — the
concurrent statistical advantage. We carry it as the value-level head grade of an
`XPredTrans` at the `ℝ≥0∞`-grade shape and reuse `XRelQ0`'s grade lemmas. -/

section GradeGrounding

variable {Ω : Type} [Preorder Ω]

/-- A transformer whose head grade is a prescribed concurrent advantage `ε`, at the
`ℝ≥0∞`-grade shape. Its WP is a pure step; it carries a coupling error / UC advantage
as its grade value. -/
def itreeAdvStep (ε : ℝ≥0∞) : XPredTrans (.graded ℝ≥0∞ .pure) Ω PUnit where
  apply Q := Q.1 ⟨⟩
  grade := (ε, ⟨⟩)
  mono h := h.1 ⟨⟩

/-- The head grade of `itreeAdvStep ε` is `ε`. -/
@[simp] theorem itreeAdvStep_grade (ε : ℝ≥0∞) :
    (itreeAdvStep (Ω := Ω) ε).grade.1 = ε := rfl

/-- **The concurrent advantage is the head grade.** For any two round-structured
programs `f`, `g`, the `UCMonadMetric` advantage `ucSdist f g` (definitionally the
concurrent `sdistITreeN`) is exactly the head grade carried by `itreeAdvStep`. So
the XDijkstra grade value and the concurrent advantage are the same object. -/
theorem itreeAdv_is_grade {n : Nat} {α β : Type} (f g : α → ITreeN n emptyEvSig β) :
    (itreeAdvStep (Ω := Ω)
        (UCMonadMetric.ucSdist (T := ITreeN n emptyEvSig) f g)).grade.1
      = sdistITreeN n emptyEvSig emptyHandler f g := rfl

/-- **The sequenced grade is the composed advantage `ε + δ`.** Sequencing two
advantage steps via `xseq` yields head grade `ε + δ` (`grade_is_coupling_error`):
the concurrent advantage accumulates additively under XDijkstra sequencing,
matching the additivity of `sdistITreeN_triangle` / `UCEmulatesConcurrent_trans`. -/
theorem xseq_grade_is_concurrent_sum (ε δ : ℝ≥0∞) :
    (xseq (itreeAdvStep (Ω := Ω) ε) (itreeAdvStep (Ω := Ω) δ)).grade.1 = ε + δ :=
  grade_is_coupling_error _ _ (itreeAdvStep_grade ε) (itreeAdvStep_grade δ)

/-- **The budget VC is the concurrent advantage bound.** The two-step concurrent
advantage `sdistITreeN f₀ f₂` is bounded by the sequenced grade of the two per-step
advantage carriers — `grade ≤ budget` at `G := ℝ≥0∞` reads, on `ITreeN`, as the
triangle-inequality advantage bound
`sdistITreeN f₀ f₂ ≤ sdistITreeN f₀ f₁ + sdistITreeN f₁ f₂`. -/
theorem concurrent_advantage_le_grade {n : Nat} {α β : Type}
    (f₀ f₁ f₂ : α → ITreeN n emptyEvSig β) :
    sdistITreeN n emptyEvSig emptyHandler f₀ f₂ ≤
      (xseq (itreeAdvStep (Ω := Ω) (sdistITreeN n emptyEvSig emptyHandler f₀ f₁))
            (itreeAdvStep (Ω := Ω) (sdistITreeN n emptyEvSig emptyHandler f₁ f₂))).grade.1 := by
  rw [xseq_grade_is_concurrent_sum]
  exact sdistITreeN_triangle n emptyEvSig emptyHandler f₀ f₁ f₂

/-- **Grade-additive sequencing is ε-additive concurrent UC composition.** Two
concurrent-UC emulations at advantages `ε₁`, `ε₂` compose
(`UCEmulatesConcurrent_trans`) to one whose advantage is the `xseq` head grade
`ε₁ + ε₂` of the corresponding advantage carriers. The XDijkstra grade
accumulation of §`xseq` and the concurrent-UC composition are one rule. -/
theorem uc_concurrent_grade_additive {n : Nat}
    {hon out leak₁ leak₂ view₂ : Type}
    {π : hon → ITreeN n emptyEvSig (out ⊕ leak₁)}
    {Q : hon → ITreeN n emptyEvSig (out ⊕ leak₂)}
    {F : hon → ITreeN n emptyEvSig (out ⊕ view₂)}
    {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : UCEmulatesConcurrent emptyHandler n ε₁ π Q)
    (h₂ : UCEmulatesConcurrent emptyHandler n ε₂ Q F) :
    UCEmulatesConcurrent emptyHandler n
      ((xseq (itreeAdvStep (Ω := Ω) ε₁) (itreeAdvStep (Ω := Ω) ε₂)).grade.1) π F := by
  rw [xseq_grade_is_concurrent_sum]
  exact UCEmulatesConcurrent_trans emptyHandler n h₁ h₂

end GradeGrounding

/-! ## 2. `RelQ0` on the concurrent monad, via the stateful collapse `SPComp`

`ITreeN.flattenAll` sends a round-structured `ITreeN n E α` to the stateful
sub-distribution `SPComp α = Heap → SDistr (α × Heap)`. `RelQ0`/`liftRApprox` are
built for the plain `SDistr`, so `SPComp` is first given a graded relational
lifting: the per-heap, heap-preserving approximate coupling. -/

/-- **The `SPComp` graded relational lifting.** `spCompLiftR ε R m₁ m₂` couples the
two stateful sub-distributions heap by heap, at grade `ε`, on the diagonal
that preserves the heap (`p.2 = q.2`) and relates the values by `R`. This is the
lifting `SPComp` needs so that `RelQ0`'s value-passing bind law reduces to the
`SDistr` bind law `liftRApprox_bind`. -/
def spCompLiftR {α β : Type} (ε : ℝ≥0∞) (R : α → β → Prop)
    (m₁ : SPComp α) (m₂ : SPComp β) : Prop :=
  ∀ h : Heap, liftRApprox ε (fun p q => R p.1 q.1 ∧ p.2 = q.2) (m₁ h) (m₂ h)

/-- `SPComp.bind` applied at a heap is the `SDistr` bind of the value-passing
continuation — the shape `liftRApprox_bind` consumes. -/
theorem spComp_bind_apply {α β : Type} (m : SPComp α) (k : α → SPComp β) (h : Heap) :
    (SPComp.bind m k) h = (m h).bind (fun p => k p.1 p.2) := rfl

/-- **`SPComp` as a graded relational `RelQ0` monad.** The four laws reduce to
`liftRApprox`'s: `liftR_pure` (heap-preserving exact coupling of `SDistr.pure`
pairs), `liftR_bind` (per-heap `liftRApprox_bind`, the heap threaded through the
support relation), and the two monotonicities. The denotation is the identity, so
adequacy is the lifting itself. -/
noncomputable instance instRelQ0SPComp : RelQ0 SPComp where
  pure' := SPComp.pure
  bind' := SPComp.bind
  liftR := spCompLiftR
  liftR_pure {α β a b R} hR := by
    intro h
    exact liftRApprox_of_liftR (liftR_pure ⟨hR, rfl⟩)
  liftR_bind {α β α' β' ε δ R S m₁ m₂ k₁ k₂} hR hk := by
    intro h
    rw [spComp_bind_apply, spComp_bind_apply]
    refine liftRApprox_bind (hR h) ?_
    rintro p q ⟨hpq, hheap⟩
    rw [← hheap]
    exact hk p.1 q.1 hpq p.2
  liftR_mono_rel {α β ε R S m₁ m₂} hRS h := fun hp =>
    liftRApprox_mono_rel (fun p q hpq => ⟨hRS p.1 q.1 hpq.1, hpq.2⟩) (h hp)
  liftR_mono_eps {α β ε ε' R m₁ m₂} hε h := fun hp =>
    liftRApprox_mono_eps hε (h hp)
  denote m := m
  denote_pure _ _ := rfl
  denote_bind _ _ _ := rfl
  liftR_adequate hm := hm

/-! ### Pulling the lifting back to `ITreeN` along the monad morphism `flattenAll` -/

/-- **The `ITreeN` graded relational lifting**: the `SPComp` coupling of the two
programs' round-collapsed `flattenAll` images. Because `flattenAll` is a monad
morphism (`flattenAll_done`, `flattenAll_bind`), the `RelQ0` laws transport. -/
def itreeNLiftR {n : Nat} {α β : Type} (ε : ℝ≥0∞) (R : α → β → Prop)
    (m₁ : ITreeN n emptyEvSig α) (m₂ : ITreeN n emptyEvSig β) : Prop :=
  spCompLiftR ε R (ITreeN.flattenAll emptyHandler n m₁)
    (ITreeN.flattenAll emptyHandler n m₂)

/-- **`ITreeN n emptyEvSig` as a graded relational `RelQ0` monad.** `pure'`/`bind'`
are the round-monad operations; `liftR` is `itreeNLiftR`. The laws follow from
`instRelQ0SPComp` by rewriting the monad morphism `flattenAll` across `done`
(`flattenAll_done`) and `bind'` (`flattenAll_bind`).

This is the round-collapsed coupling (see the module note): it fits `RelQ0.liftR`'s
monadic shape because `flattenAll` erases the round interleaving that the concurrent
coupling (`UCEmulatesConcurrent`'s ∀∃) observes. -/
noncomputable instance instRelQ0ITreeN (n : Nat) : RelQ0 (ITreeN n emptyEvSig) where
  pure' := ITreeN.done n
  bind' := ITreeN.bind' emptyHandler n
  liftR := itreeNLiftR
  liftR_pure {α β a b R} hR := by
    show spCompLiftR 0 R _ _
    rw [flattenAll_done, flattenAll_done]
    exact RelQ0.liftR_pure (T := SPComp) hR
  liftR_bind {α β α' β' ε δ R S m₁ m₂ k₁ k₂} hR hk := by
    show spCompLiftR (ε + δ) S
      (ITreeN.flattenAll emptyHandler n (ITreeN.bind' emptyHandler n m₁ k₁))
      (ITreeN.flattenAll emptyHandler n (ITreeN.bind' emptyHandler n m₂ k₂))
    rw [flattenAll_bind, flattenAll_bind]
    exact RelQ0.liftR_bind (T := SPComp) hR hk
  liftR_mono_rel {α β ε R S m₁ m₂} hRS h :=
    RelQ0.liftR_mono_rel (T := SPComp) hRS h
  liftR_mono_eps {α β ε ε' R m₁ m₂} hε h :=
    RelQ0.liftR_mono_eps (T := SPComp) hε h
  denote m := ITreeN.flattenAll emptyHandler n m
  denote_pure a h := by
    show ITreeN.flattenAll emptyHandler n (ITreeN.done n a) h = _
    rw [flattenAll_done]
    rfl
  denote_bind m k h := by
    show ITreeN.flattenAll emptyHandler n (ITreeN.bind' emptyHandler n m k) h = _
    rw [flattenAll_bind]
    rfl
  liftR_adequate hm := hm

/-! ### The graded relational triple on the concurrent monad

With `instRelQ0ITreeN` in scope, `XRelTripleQ0` and its grade-additive sequencing
`xrelQ0_seq` run verbatim over `ITreeN` — the graded relational Hoare judgment on
the concurrent Q₀-monad, in its round-collapsed shape. -/

/-- The graded relational triple over the classical crypto monad also runs over the
concurrent monad. -/
noncomputable example (n : Nat) : RelQ0 (ITreeN n emptyEvSig) := inferInstance

/-- **The graded relational triple on `ITreeN`.** `XRelTripleITreeN ε R m₁ m₂` is the
`ε`-graded relational lifting on the concurrent monad — `m₁`, `m₂` are coupled up to
error `ε` on `R`, through the round collapse. -/
def XRelTripleITreeN {n : Nat} {α β : Type}
    (ε : ℝ≥0∞) (R : α → β → Prop)
    (m₁ : ITreeN n emptyEvSig α) (m₂ : ITreeN n emptyEvSig β) : Prop :=
  XRelTripleQ0 (T := ITreeN n emptyEvSig) ε R m₁ m₂

/-- **`XRelTripleITreeN` is `itreeNLiftR`** — the concrete round-collapsed coupling. -/
theorem xRelTripleITreeN_eq {n : Nat} {α β : Type}
    {ε : ℝ≥0∞} {R : α → β → Prop}
    {m₁ : ITreeN n emptyEvSig α} {m₂ : ITreeN n emptyEvSig β} :
    XRelTripleITreeN ε R m₁ m₂ = itreeNLiftR ε R m₁ m₂ := rfl

/-- **Graded relational sequencing on the concurrent monad.** `xrelQ0_seq` at the
`ITreeN` instance: an `ε`- and a `δ`-coupled step compose to an `(ε + δ)`-coupled
sequence. The `ε + δ` is the XDijkstra additive grade and the composed coupling
error, the same fusion as on `SDistr`. -/
theorem itreeN_graded_relational_seq {n : Nat} {α β α' β' : Type}
    {ε δ : ℝ≥0∞} {R : α → β → Prop} {S : α' → β' → Prop}
    {m₁ : ITreeN n emptyEvSig α} {m₂ : ITreeN n emptyEvSig β}
    {k₁ : α → ITreeN n emptyEvSig α'} {k₂ : β → ITreeN n emptyEvSig β'}
    (h : XRelTripleITreeN ε R m₁ m₂)
    (hk : ∀ a b, R a b → XRelTripleITreeN δ S (k₁ a) (k₂ b)) :
    XRelTripleITreeN (ε + δ) S
      (RelQ0.bind' m₁ k₁) (RelQ0.bind' m₂ k₂) :=
  xrelQ0_seq (T := ITreeN n emptyEvSig) h hk

end CatCrypt.XDijkstra
