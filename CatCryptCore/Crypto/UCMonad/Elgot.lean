/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.Order.ScottInduction

/-!
# Elgot monads and least-fixed-point iteration

An Elgot monad has an iteration operator `iter : (α → T (β ⊕ α)) → α → T β` that runs a body
until it exits on the left. In a monad enriched over pointed ω-cpos the iteration is the
supremum of the chain of fuel-bounded runs that fail on exhaustion, and it satisfies the Elgot
axioms.

## Main definitions

* `ElgotMonad T`: iteration with the fixpoint, naturality, codiagonal and uniformity axioms.
* `OmegaMonad T`: each `T α` is an ω-cpo with least element `fail`, and `bind` is strict in
  its first argument and ω-Scott-continuous in both.
* `iterStep f h`: one unfolding of the body `f`, continuing with `h`.
* `iterApprox f n`, `iterChain f`: the iteration with fuel `n` and the chain of these.
* `iterω f`: the supremum of the Kleene chain `iterChain f`.

## Main results

* `iterStep_mono`, `iterStep_continuous`: one unfolding is monotone and ω-Scott-continuous in
  the continuation.
* `iterω_fixpoint`: `iterω f` is a fixed point of `iterStep f`.
* `iterω_le_of_iterStep_le`: Park induction; `iterω f` is the least prefixed point.
* `iterω_scott_induction`: Scott induction for `iterω f`.
* `iterω_naturality`, `iterω_codiagonal`, `iterω_uniformity`: the remaining Elgot axioms.
* `OmegaMonad.toElgot`: a monad enriched over pointed ω-cpos is an Elgot monad.

## References

* J. Adámek, S. Milius, J. Velebil, *Elgot theories: a new perspective on the equational
  properties of iteration*, MSCS 21 (2011).
* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017 (the four axioms of `ElgotMonad`).
* A. Simpson, G. Plotkin, *Complete axioms for categorical fixed-point operators*, LICS 2000
  (least fixed points are Conway operators; used here in the form dual for coproducts).
* S. L. Bloom, Z. Ésik, *Iteration Theories*, Springer 1993.

## Search words

Elgot monad, iteration theory, Conway operator, least fixed point, Kleene chain, Park induction,
Scott induction, while loop, ω-cpo enriched monad
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder

namespace CatCrypt.Crypto.Elgot

/-! ## Elgot monads -/

/-- An Elgot monad: a monad with an iteration operator satisfying the fixpoint, naturality,
codiagonal and uniformity axioms. -/
class ElgotMonad (T : Type → Type) [Monad T] where
  /-- Iteration: run the body until it returns on the left. -/
  iter {α β : Type} : (α → T (β ⊕ α)) → α → T β
  /-- Fixpoint: one unfolding of the iteration. -/
  iter_fixpoint {α β : Type} (f : α → T (β ⊕ α)) (a : α) :
    iter f a = f a >>= Sum.elim pure (iter f)
  /-- Naturality in the exit type. -/
  iter_naturality {α β γ : Type} (f : α → T (β ⊕ α)) (g : β → T γ) (a : α) :
    iter f a >>= g =
      iter (fun a => f a >>= Sum.elim (fun b => Sum.inl <$> g b) (fun a' => pure (Sum.inr a'))) a
  /-- Codiagonal: a nested iteration is one iteration with the two loops merged. -/
  iter_codiagonal {α β : Type} (g : α → T ((β ⊕ α) ⊕ α)) (a : α) :
    iter (fun a => Sum.elim id Sum.inr <$> g a) a = iter (iter g) a
  /-- Uniformity for pure maps of the loop state. -/
  iter_uniformity {α β γ : Type} (f : α → T (β ⊕ α)) (g : γ → T (β ⊕ γ)) (h : α → γ)
    (hfg : ∀ a, Sum.map id h <$> f a = g (h a)) (a : α) : iter f a = iter g (h a)

/-- A monad enriched over pointed ω-cpos: each `T α` is an ω-cpo with least element `fail`,
and `bind` is strict in the computation and ω-Scott-continuous in each argument. -/
class OmegaMonad (T : Type → Type) [Monad T] where
  /-- The order of approximation on computations. -/
  [cpo : ∀ α : Type, OmegaCompletePartialOrder (T α)]
  /-- The failed computation. -/
  fail {α : Type} : T α
  /-- The failed computation is least. -/
  fail_le {α : Type} (c : T α) : fail ≤ c
  /-- `bind` is strict in the computation. -/
  fail_bind {α β : Type} (k : α → T β) : (fail : T α) >>= k = fail
  /-- `bind` is ω-Scott-continuous in the computation. -/
  bind_continuous_left {α β : Type} (k : α → T β) : ωScottContinuous fun c : T α => c >>= k
  /-- `bind` is ω-Scott-continuous in the continuation. -/
  bind_continuous_right {α β : Type} (c : T α) : ωScottContinuous fun k : α → T β => c >>= k

attribute [instance_reducible, instance] OmegaMonad.cpo

/-! ## The Kleene chain of an iteration -/

section Kleene

variable {T : Type → Type} [Monad T] [OmegaMonad T] {α β γ : Type}

/-- One unfolding of the iteration of `f`, continuing with `h`. -/
def iterStep (f : α → T (β ⊕ α)) (h : α → T β) : α → T β :=
  fun a => f a >>= Sum.elim pure h

/-- `iterStep f` is monotone in the continuation. -/
theorem iterStep_mono (f : α → T (β ⊕ α)) : Monotone (iterStep f) := by
  intro h h' hh a
  refine (OmegaMonad.bind_continuous_right (f a)).monotone fun q => ?_
  rcases q with b | a'
  · exact le_rfl
  · exact hh a'

/-- `iterStep f` is ω-Scott-continuous in the continuation. -/
theorem iterStep_continuous (f : α → T (β ⊕ α)) : ωScottContinuous (iterStep f) := by
  refine ωScottContinuous.of_apply₂ fun a => ?_
  have hel : ωScottContinuous fun h : α → T β => (Sum.elim pure h : β ⊕ α → T β) := by
    refine ωScottContinuous.of_apply₂ fun q => ?_
    rcases q with b | a'
    · exact ωScottContinuous.const
    · exact ωScottContinuous.apply a'
  exact (OmegaMonad.bind_continuous_right (f a)).comp hel

/-- The iteration of `f` with fuel `n`, failing when the fuel is exhausted. -/
def iterApprox (f : α → T (β ⊕ α)) : ℕ → α → T β
  | 0 => fun _ => OmegaMonad.fail
  | n + 1 => iterStep f (iterApprox f n)

/-- The fuel-bounded iterations grow with the fuel. -/
theorem iterApprox_le_succ (f : α → T (β ⊕ α)) (n : ℕ) :
    iterApprox f n ≤ iterApprox f (n + 1) := by
  induction n with
  | zero => exact fun a => OmegaMonad.fail_le _
  | succ n ih => exact iterStep_mono f ih

/-- The Kleene chain of the iteration of `f`. -/
def iterChain (f : α → T (β ⊕ α)) : Chain (α → T β) :=
  ⟨iterApprox f, monotone_nat_of_le_succ (iterApprox_le_succ f)⟩

/-- The iteration of `f`: the supremum of its Kleene chain. -/
def iterω (f : α → T (β ⊕ α)) : α → T β :=
  ωSup (iterChain f)

/-- Every fuel-bounded iteration is below the iteration. -/
theorem iterApprox_le_iterω (f : α → T (β ⊕ α)) (n : ℕ) : iterApprox f n ≤ iterω f :=
  le_ωSup (iterChain f) n

/-- Two iterations whose fuel-bounded runs agree at two starting points, after a continuous
map of the first, agree at these points. -/
theorem iterω_eq_of_iterApprox_eq {α' β' δ : Type} [OmegaCompletePartialOrder δ]
    (f : α → T (β ⊕ α)) (f' : α' → T (β' ⊕ α')) (a : α) (a' : α') (F : T β → δ)
    (G : T β' → δ) (hF : ωScottContinuous F) (hG : ωScottContinuous G)
    (h : ∀ n, F (iterApprox f n a) = G (iterApprox f' n a')) :
    F (iterω f a) = G (iterω f' a') := by
  have hF' : ωScottContinuous fun k : α → T β => F (k a) := hF.comp (ωScottContinuous.apply a)
  have hG' : ωScottContinuous fun k : α' → T β' => G (k a') :=
    hG.comp (ωScottContinuous.apply a')
  change (fun k : α → T β => F (k a)) (ωSup (iterChain f)) =
    (fun k : α' → T β' => G (k a')) (ωSup (iterChain f'))
  refine (hF'.map_ωSup _).trans (Eq.trans ?_ (hG'.map_ωSup _).symm)
  exact le_antisymm (ωSup_le _ _ fun n => le_ωSup_of_le n (h n).le)
    (ωSup_le _ _ fun n => le_ωSup_of_le n (h n).ge)

/-- **Fixpoint.** The iteration is a fixed point of `iterStep`. -/
theorem iterω_fixpoint (f : α → T (β ⊕ α)) : iterω f = iterStep f (iterω f) := by
  unfold iterω
  rw [(iterStep_continuous f).map_ωSup]
  refine le_antisymm (ωSup_le _ _ fun n => ?_) (ωSup_le _ _ fun n => ?_)
  · exact le_ωSup_of_le n (iterApprox_le_succ f n)
  · exact le_ωSup (iterChain f) (n + 1)

/-- **Park induction.** The iteration is below every prefixed point of `iterStep`. -/
theorem iterω_le_of_iterStep_le (f : α → T (β ⊕ α)) {h : α → T β} (hh : iterStep f h ≤ h) :
    iterω f ≤ h := by
  refine ωSup_le _ _ fun n => ?_
  induction n with
  | zero => exact fun a => OmegaMonad.fail_le _
  | succ n ih => exact (iterStep_mono f ih).trans hh

/-- **Scott induction.** An admissible predicate that holds at the failing map and is preserved
by `iterStep f` holds at the iteration of `f`. -/
theorem iterω_scott_induction (f : α → T (β ⊕ α)) {P : (α → T β) → Prop} (hP : Admissible P)
    (h0 : P fun _ => OmegaMonad.fail) (hstep : ∀ h, P h → P (iterStep f h)) : P (iterω f) :=
  ωSup_induction hP (iterChain f) (iterStep f) (fun _ => rfl) h0 hstep

variable [LawfulMonad T]

/-- **Naturality** of the least-fixed-point iteration. -/
theorem iterω_naturality (f : α → T (β ⊕ α)) (g : β → T γ) (a : α) :
    iterω f a >>= g =
      iterω (fun a => f a >>= Sum.elim (fun b => Sum.inl <$> g b) (fun a' => pure (Sum.inr a')))
        a := by
  refine iterω_eq_of_iterApprox_eq f _ a a (fun c => c >>= g) id
    (OmegaMonad.bind_continuous_left g) ωScottContinuous.id fun n => ?_
  induction n generalizing a with
  | zero => exact OmegaMonad.fail_bind g
  | succ n ih =>
    simp only [iterApprox, iterStep, bind_assoc, id] at ih ⊢
    congr 1
    funext q
    rcases q with b | a'
    · simp
    · simpa using ih a'

/-- **Codiagonal** of the least-fixed-point iteration. -/
theorem iterω_codiagonal (g : α → T ((β ⊕ α) ⊕ α)) (a : α) :
    iterω (fun a => Sum.elim id Sum.inr <$> g a) a = iterω (iterω g) a := by
  refine congrFun (le_antisymm ?_ ?_) a
  · -- the nested iteration is a fixed point of the merged body
    refine iterω_le_of_iterStep_le _ (le_of_eq ?_)
    funext a
    have h1 : iterω (iterω g) a = iterω g a >>= Sum.elim pure (iterω (iterω g)) :=
      congrFun (iterω_fixpoint (iterω g)) a
    have h2 : iterω g a = g a >>= Sum.elim pure (iterω g) := congrFun (iterω_fixpoint g) a
    rw [h1, h2]
    simp only [iterStep, bind_assoc, bind_map_left]
    congr 1
    funext q
    rcases q with (b | a') | a'
    · simp
    · simp
    · exact congrFun (iterω_fixpoint (iterω g)) a'
  · -- the merged iteration is a prefixed point of the outer body, by Scott induction on the
    -- inner iteration
    set L : α → T β := iterω (fun a => Sum.elim id Sum.inr <$> g a) with hL
    refine iterω_le_of_iterStep_le _ ?_
    have hadm : Admissible fun k : α → T (β ⊕ α) => ∀ a, k a >>= Sum.elim pure L ≤ L a :=
      Admissible.forall_ fun a => (Admissible.le_const (L a)).comp
        ((OmegaMonad.bind_continuous_left _).comp (ωScottContinuous.apply a))
    refine iterω_scott_induction g hadm (fun a => ?_) fun k hk a => ?_
    · rw [OmegaMonad.fail_bind]
      exact OmegaMonad.fail_le _
    · have hfix : L a = g a >>= fun q => Sum.elim pure L (Sum.elim id Sum.inr q) := by
        conv_lhs => rw [hL, iterω_fixpoint, ← hL]
        simp only [iterStep, bind_map_left]
      rw [hfix]
      simp only [iterStep, bind_assoc]
      refine (OmegaMonad.bind_continuous_right (g a)).monotone fun q => ?_
      rcases q with (b | a') | a'
      · simp
      · simp
      · simpa using hk a'

/-- **Uniformity** of the least-fixed-point iteration for pure maps of the loop state. -/
theorem iterω_uniformity (f : α → T (β ⊕ α)) (g : γ → T (β ⊕ γ)) (h : α → γ)
    (hfg : ∀ a, Sum.map id h <$> f a = g (h a)) (a : α) : iterω f a = iterω g (h a) := by
  refine iterω_eq_of_iterApprox_eq f g a (h a) id id ωScottContinuous.id ωScottContinuous.id
    fun n => ?_
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [iterApprox, iterStep, id, ← hfg, bind_map_left] at ih ⊢
    congr 1
    funext q
    rcases q with b | a'
    · simp
    · simpa using ih a'

/-- A monad enriched over pointed ω-cpos is an Elgot monad; iteration is the least fixed
point. -/
instance OmegaMonad.toElgot : ElgotMonad T where
  iter := iterω
  iter_fixpoint f a := congrFun (iterω_fixpoint f) a
  iter_naturality := iterω_naturality
  iter_codiagonal := iterω_codiagonal
  iter_uniformity := iterω_uniformity

end Kleene

end CatCrypt.Crypto.Elgot
