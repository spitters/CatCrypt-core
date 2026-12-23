/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ElgotClassical
public import CatCryptCore.NonUniform.WhileState
public import CatCryptCore.Unary.Rules
public import CatCryptCore.Unary.Lossless
import Mathlib.Tactic.TypeStar

/-!
# While loops as Elgot iterations

The while loop of a monad enriched over pointed ω-cpos is the Elgot iteration `iterω` of the
body that tests the guard and either exits or continues. At `SPComp` the state-threading heap
loop `NonUniform.whileLoopS` is this iteration, because the supremum of a chain of
subdistributions is its pointwise limit `mlim`. The unary rules of the iteration are an
invariant rule for partial correctness, by Scott induction, and a variant rule for certain
termination.

## Main definitions

* `Elgot.whileBody`, `Elgot.whileω`: the loop body and the loop of an `OmegaMonad`.
* `heapGuard`, `heapWhileBody`: a guard that reads the heap, as a computation, and the Elgot
  body of `whileLoopS`.

## Main results

* `Elgot.whileω_unfold`: the unfolding equation of the loop.
* `whileLoopS_eq_iterω`: `whileLoopS guard body = iterω (heapWhileBody guard body)`.
* `pHoare_iterω`, `pHoare_whileLoopS`: the invariant rule of partial correctness.
* `iterω_apply_some`: the weight of an outcome of an iteration is the supremum of its weights
  in the approximants.
* `mass_iterω`: the mass of an iteration is the supremum of the masses of its approximants.
* `isLosslessIf_iterω_of_variant`, `isLosslessIf_whileLoopS_of_variant`: the variant rule of
  certain termination.

## References

* S. Bloom, Z. Ésik, *Iteration theories*, Springer 1993.
* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017.
* R. W. Floyd, *Assigning meanings to programs*, Proc. Symp. Appl. Math. 19, 1967.
* C. A. R. Hoare, *An axiomatic basis for computer programming*, CACM 12(10), 1969.

## Search words

while loop, Elgot iteration, least fixed point, loop invariant, variant, ranking function,
termination, lossless, total correctness, Scott induction
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder

namespace CatCrypt.Crypto.Elgot

/-! ## The loop of an ω-cpo-enriched monad -/

section Generic

variable {T : Type → Type} [Monad T] [OmegaMonad T] {σ : Type}

/-- The Elgot body of `while guard do body`: test the guard, then exit on the left with the
state or continue on the right with the state after one pass of the body. -/
def whileBody (guard : σ → T Bool) (body : σ → T σ) : σ → T (σ ⊕ σ) :=
  fun s => guard s >>= fun b => if b then Sum.inr <$> body s else pure (Sum.inl s)

/-- `while guard do body`, threading a state of `σ`: the Elgot iteration of `whileBody`
(Goncharov–Schröder–Rauch–Piróg 2017, the iteration of an ω-continuous monad). -/
def whileω (guard : σ → T Bool) (body : σ → T σ) : σ → T σ :=
  iterω (whileBody guard body)

/-- The unfolding equation of the loop (the fixpoint identity of Bloom–Ésik iteration
theories). -/
theorem whileω_unfold [LawfulMonad T] (guard : σ → T Bool) (body : σ → T σ) (s : σ) :
    whileω guard body s =
      guard s >>= fun b => if b then body s >>= whileω guard body else pure s := by
  have h := congrFun (iterω_fixpoint (whileBody guard body)) s
  unfold whileω
  rw [h]
  simp only [iterStep, whileBody, bind_assoc]
  congr 1
  funext b
  cases b <;> simp

end Generic

end CatCrypt.Crypto.Elgot

namespace CatCrypt.Prob.SDistr

variable {α β : Type*}

/-- A bind has mass one when the bound distribution has mass one and the continuation has mass
one at every value of nonzero weight. -/
theorem mass_bind_of_support {d : SDistr α} {f : α → SDistr β} (hd : mass d = 1)
    (hf : ∀ a, d (some a) ≠ 0 → mass (f a) = 1) : mass (d.bind f) = 1 := by
  unfold mass SDistr.bind
  simp only [PMF.bind_apply]
  convert_to 1 - (0 : ENNReal) = 1
  · congr 1
    refine tsum_eq_zero_iff.mpr fun oa => ?_
    cases oa with
    | none => rw [mass_one_implies_none_zero hd, zero_mul]
    | some a =>
      by_cases hca : d (some a) = 0
      · rw [hca, zero_mul]
      · change d (some a) * f a none = 0
        exact mul_eq_zero_of_right _ (mass_one_implies_none_zero (hf a hca))
  · exact tsub_zero 1

end CatCrypt.Prob.SDistr

namespace CatCrypt.NonUniform

open CatCrypt.Core CatCrypt.Prob CatCrypt.Unary CatCrypt.Crypto.Elgot

variable {σ α β : Type}

/-! ## Heap loops of `SPComp` are iterations -/

/-- A guard that reads the state and the heap, as a computation that leaves the heap
unchanged. -/
noncomputable def heapGuard (guard : σ → Heap → Bool) : σ → SPComp Bool :=
  fun s h => SDistr.pure (guard s h, h)

/-- The Elgot body of a loop whose guard reads the state and the heap. -/
noncomputable def heapWhileBody (guard : σ → Heap → Bool) (body : σ → SPComp σ) :
    σ → SPComp (σ ⊕ σ) :=
  whileBody (heapGuard guard) body

/-- The body of a heap loop at a heap: one pass of the loop body when the guard holds, and the
exit otherwise. -/
theorem heapWhileBody_apply (guard : σ → Heap → Bool) (body : σ → SPComp σ) (s : σ)
    (h : Heap) :
    heapWhileBody guard body s h =
      if guard s h then SPComp.bind (body s) (fun s' => SPComp.pure (Sum.inr s')) h
      else SPComp.pure (Sum.inl s) h := by
  change (SDistr.pure (guard s h, h)).bind
    (fun q => (if q.1 then Sum.inr <$> body s else (pure (Sum.inl s) : SPComp (σ ⊕ σ))) q.2) = _
  rw [SDistr.pure_bind]
  cases guard s h <;> rfl

/-- The bounded approximants of `whileLoopS` are the Kleene approximants of its body. -/
theorem whileApproxS_eq_iterApprox (guard : σ → Heap → Bool) (body : σ → SPComp σ) (n : ℕ)
    (s : σ) : whileApproxS guard body n s = iterApprox (heapWhileBody guard body) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    funext h
    change _ = (heapWhileBody guard body s h).bind
      fun q => Sum.elim pure (iterApprox (heapWhileBody guard body) n) q.1 q.2
    rw [heapWhileBody_apply]
    cases hg : guard s h with
    | false =>
      rw [whileApproxS_succ_of_not_guard hg]
      simp [SPComp.pure, SDistr.pure_bind]
    | true =>
      rw [whileApproxS_succ_bind_of_guard hg]
      simp [SPComp.bind, SPComp.pure, SDistr.bind_assoc, SDistr.pure_bind, ih]

/-- `NonUniform.whileLoopS` is the Elgot iteration of its body: the limit of the bounded
approximants is the supremum of the Kleene chain. -/
theorem whileLoopS_eq_iterω (guard : σ → Heap → Bool) (body : σ → SPComp σ) :
    whileLoopS guard body = iterω (heapWhileBody guard body) := by
  funext s h
  simp only [whileLoopS, whileApproxS_eq_iterApprox]
  rfl

/-- `NonUniform.whileLoopS` is the loop `whileω` of `SPComp` at the guard `heapGuard`. -/
theorem whileLoopS_eq_whileω (guard : σ → Heap → Bool) (body : σ → SPComp σ) :
    whileLoopS guard body = whileω (heapGuard guard) body :=
  whileLoopS_eq_iterω guard body

/-- A Hoare triple of the body of a heap loop, from a triple of the loop body under the guard
and the exit case. -/
theorem pHoare_heapWhileBody (guard : σ → Heap → Bool) (body : σ → SPComp σ) (s : σ)
    {P : UPre} {Q : UPost (σ ⊕ σ)} (hexit : ∀ h, P h → guard s h = false → Q (.inl s) h)
    (hbody : pHoare (fun h => P h ∧ guard s h = true) (body s) (fun s' h' => Q (.inr s') h')) :
    pHoare P (heapWhileBody guard body s) Q := by
  intro h hP r h' hne
  rw [heapWhileBody_apply] at hne
  cases hg : guard s h with
  | false =>
    rw [hg] at hne
    exact pHoare_ret (a := Sum.inl s) (P := fun h => P h ∧ guard s h = false)
      (fun h₀ hp => hexit h₀ hp.1 hp.2) h ⟨hP, hg⟩ r h' hne
  | true =>
    rw [hg] at hne
    exact pHoare_bind hbody (fun s' => pHoare_ret fun _ hq => hq) h ⟨hP, hg⟩ r h' hne

/-! ## Partial correctness -/

/-- Partial correctness is admissible: an outcome of a supremum is an outcome of a member of
the chain. -/
theorem admissible_pHoare (P : UPre) (Q : UPost α) :
    Admissible fun c : SPComp α => pHoare P c Q := by
  intro c hc h hP a h' hne
  by_contra hQ
  refine hne ?_
  rw [SPComp.ωSup_apply, SDistr.ωSup_apply_some]
  exact ENNReal.iSup_eq_zero.mpr fun n => by_contra fun hn => hQ (hc n h hP a h' hn)

/-- **Invariant rule** of partial correctness for the Elgot iteration, by Scott induction: a
body that from the invariant at `a` exits in `Q` or continues in the invariant gives an
iteration that exits in `Q` (Floyd 1967 and Hoare 1969, for the iteration operator of
Goncharov–Schröder–Rauch–Piróg 2017). -/
theorem pHoare_iterω (f : α → SPComp (β ⊕ α)) (I : α → UPre) (Q : UPost β)
    (hbody : ∀ a, pHoare (I a) (f a)
      (fun r h => Sum.elim (fun b => Q b h) (fun a' => I a' h) r)) (a : α) :
    pHoare (I a) (iterω f a) Q := by
  refine iterω_scott_induction f (P := fun k => ∀ a, pHoare (I a) (k a) Q)
    (Admissible.forall_ fun a => (admissible_pHoare (I a) Q).comp (ωScottContinuous.apply a))
    (fun a => pHoare_fail) (fun k hk a => ?_) a
  refine pHoare_bind (hbody a) fun r => ?_
  rcases r with b | a'
  · exact pHoare_ret fun _ h => h
  · exact hk a'

/-- **Invariant rule** of partial correctness for the state-threading heap loop (the Hoare
while rule): a body that preserves the invariant under the guard gives a loop that ends in the
invariant with the guard false. -/
theorem pHoare_whileLoopS (guard : σ → Heap → Bool) (body : σ → SPComp σ) (I : σ → UPre)
    (hbody : ∀ s, pHoare (fun h => I s h ∧ guard s h = true) (body s) (fun s' h' => I s' h'))
    (s : σ) :
    pHoare (I s) (whileLoopS guard body s) (fun s' h' => I s' h' ∧ guard s' h' = false) := by
  rw [whileLoopS_eq_iterω]
  exact pHoare_iterω _ I (fun s' h' => I s' h' ∧ guard s' h' = false)
    (fun s => pHoare_heapWhileBody guard body s (fun _ hI hg => ⟨hI, hg⟩) (hbody s)) s

/-! ## Total correctness -/

/-- The weight of an outcome of an iteration of `SPComp` is the supremum of its weights in
the approximants: the unfolding of `iterω` at `SPComp`. -/
theorem iterω_apply_some (f : α → SPComp (β ⊕ α)) (a : α) (h : Heap)
    (p : β × Heap) : iterω f a h (some p) = ⨆ n, iterApprox f n a h (some p) := rfl

/-- The mass of an iteration is the supremum of the masses of its approximants. -/
theorem mass_iterω (f : α → SPComp (β ⊕ α)) (a : α) (h : Heap) :
    SDistr.mass (iterω f a h) = ⨆ n, SDistr.mass (iterApprox f n a h) :=
  SDistr.mass_ωSup (((iterChain f).map ⟨fun k => k a, fun _ _ hle => hle a⟩).map
    ⟨fun x => x h, fun _ _ hle => hle h⟩)

/-- **Variant rule** of certain termination for the Elgot iteration (Floyd 1967, well-founded
descent; the total while rule of Hoare logic): a body that is lossless under the invariant
and strictly decreases a natural-number variant on every continuing outcome gives a lossless
iteration. The approximant of fuel `V a h + 1` has mass one. -/
theorem isLosslessIf_iterω_of_variant (f : α → SPComp (β ⊕ α)) (I : α → UPre)
    (V : α → Heap → ℕ) (hll : ∀ a, isLosslessIf (I a) (f a))
    (hdec : ∀ a v, pHoare (fun h => I a h ∧ V a h = v) (f a)
      (fun r h' => Sum.elim (fun _ => True) (fun a' => I a' h' ∧ V a' h' < v) r)) (a : α) :
    isLosslessIf (I a) (iterω f a) := by
  have key : ∀ n a h, I a h → V a h < n → SDistr.mass (iterApprox f n a h) = 1 := by
    intro n
    induction n with
    | zero => intro a h _ hV; omega
    | succ n ih =>
      intro a h hI hV
      change SDistr.mass ((f a h).bind fun q => Sum.elim pure (iterApprox f n) q.1 q.2) = 1
      refine SDistr.mass_bind_of_support (hll a h hI) fun q hq => ?_
      have hq' := hdec a (V a h) h ⟨hI, rfl⟩ q.1 q.2 hq
      rcases q with ⟨b | a', h'⟩
      · exact SDistr.mass_pure _
      · have hlt : V a' h' < V a h := hq'.2
        exact ih a' h' hq'.1 (by omega)
  intro h hI
  rw [mass_iterω]
  exact le_antisymm (iSup_le fun n => tsub_le_self)
    ((key (V a h + 1) a h hI (by omega)).ge.trans
      (le_iSup (fun n => SDistr.mass (iterApprox f n a h)) _))

/-- **Variant rule** of certain termination for the state-threading heap loop (Floyd 1967;
the total while rule of Hoare logic): a body that under the invariant and the guard is
lossless, preserves the invariant and strictly decreases a natural-number variant gives a
lossless loop. -/
theorem isLosslessIf_whileLoopS_of_variant (guard : σ → Heap → Bool) (body : σ → SPComp σ)
    (I : σ → UPre) (V : σ → Heap → ℕ)
    (hll : ∀ s, isLosslessIf (fun h => I s h ∧ guard s h = true) (body s))
    (hdec : ∀ s v, pHoare (fun h => I s h ∧ guard s h = true ∧ V s h = v) (body s)
      (fun s' h' => I s' h' ∧ V s' h' < v)) (s : σ) :
    isLosslessIf (I s) (whileLoopS guard body s) := by
  rw [whileLoopS_eq_iterω]
  refine isLosslessIf_iterω_of_variant _ I V (fun s h hI => ?_) (fun s v => ?_) s
  · rw [heapWhileBody_apply]
    cases hg : guard s h with
    | false => exact SDistr.mass_pure _
    | true =>
      exact SDistr.mass_bind_of_support (hll s h ⟨hI, hg⟩) fun _ _ => SDistr.mass_pure _
  · exact pHoare_heapWhileBody guard body s (fun _ _ _ => trivial)
      (pHoare_mono_pre (hdec s v) fun h hp => ⟨hp.1.1, hp.2, hp.1.2⟩)

end CatCrypt.NonUniform
