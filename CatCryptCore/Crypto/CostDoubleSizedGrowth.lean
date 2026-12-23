/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDoubleSized
public import CatCryptCore.Crypto.UCOutcomeCost
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# D arrows whose grade must grow with the input size

The parity of the length of a list of units is a D arrow between sized types (size of a list its
length, of a boolean `0`) with the size-relative grade of time `2 m + 1` and constant output
size `0` (`dSize_dParity`). Its realizer is the fold `λx. foldl (λp. ¬p.1) false x`.

The lower bound is proved for the realizers whose term is a left fold over the input,
`λx. foldl s z x` with arbitrary terms `s` and `z` (`IsFoldTerm`): such a closure costs at least
the length of the input at every input where it has an outcome (`length_le_cost_of_isFoldTerm`),
so no arrow out of lists with an outcome at every input has a realizer in this class at a constant
time grade (`not_timeAdm_fold`), and every size-relative grade of such a realizer has
`m < g.time m` (`lt_time_of_sizedRealizer_fold`); the parity is an instance
(`not_timeAdm_dParity_fold`). The bound is a property of the class of terms, not of the arrow:
it holds for a constant arrow as well, which has the constant grade `1` through `λx. lit`. The
bound over all closed terms is not proved here. A copy of a list is no witness: the identity of a
D type has the constant grade `1`.

Evaluation at `B` (`dEvalAt`) maps the grade of a composite `g + g' + sizeStep 3` to
`g.time B + g'.time (g.size B) + 3`, and the composite of the images to
`g.time B + g'.time B + 3`. The composite law holds at the first grade `g` for every `g'` in the
lax direction exactly when `B ≤ g.size B`, and in the oplax direction exactly when
`g.size B ≤ B` (`dEvalAt_lax_step_iff`, `dEvalAt_oplax_step_iff`). So `dEvalAt` is lax exactly
at `B = 0` and oplax at no `B`.

## Main definitions

* `unitListSized`, `boolSized`: the lists of units with their length, the booleans of size `0`.
* `lengthParity`, `parityFn`, `dParity`: the parity of the length, and its D arrow.
* `lengthParityBodyT`, `parityT`, `parityGrade`: its realizer and size-relative grade.
* `IsFoldTerm`: the closed terms `λx. foldl s z x`.
* `sizeId`: the size-relative grade with time and output size the identity.

## Main results

* `dSize_dParity`: the parity has the size-relative grade `parityGrade`.
* `length_le_cost_of_isFoldTerm`, with `length_le_cost_foldT` of core `UCOutcomeCost`: a left
  fold costs at least the length of the list.
* `length_lt_of_timeRealizer_fold`, `not_timeAdm_fold`, `lt_time_of_sizedRealizer_fold`: no
  realizer by a left fold of an arrow with an outcome at every input has a constant time grade.
* `not_timeAdm_dParity_fold`: the instance at the parity.
* `dEvalAt_lax_step_iff`, `dEvalAt_oplax_step_iff`, `dEvalAt_lax_iff`, `not_dEvalAt_oplax`:
  the lax and oplax status of evaluation at `B`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CategoryTheory CatCrypt.Core CatCrypt.Complexity.D UCMonad UCTransparent

/-! ### The lax and oplax status of evaluation at a bound -/

section EvalAt

variable (O : CTree.Oracle) (B : ℕ)

/-- The size-relative grade with time and output size the identity. -/
def sizeId : SizeGrade := ⟨_root_.id, _root_.id, monotone_id, monotone_id⟩

/-- Evaluation at `B` of the grade of a composite, an unfolding lemma of `dEvalAt`. -/
theorem dEvalAt_φ_comp (g g' : SizeGrade) :
    (dEvalAt O B).φ (g + g' + ((dSizeGrading O).comap (dBdd B).ι).overhead) =
      g.time B + g'.time (g.size B) + 3 := rfl

/-- The lax composite law of `dEvalAt` holds at the first grade `g` for every second grade
exactly when `B ≤ g.size B`. -/
theorem dEvalAt_lax_step_iff (g : SizeGrade) :
    (∀ g', (dEvalAt O B).φ g + (dEvalAt O B).φ g' + (timeAdmGrading O).overhead ≤
      (dEvalAt O B).φ (g + g' + ((dSizeGrading O).comap (dBdd B).ι).overhead)) ↔
      B ≤ g.size B := by
  constructor
  · intro h
    have h1 := h sizeId
    rw [dEvalAt_φ_comp] at h1
    change g.time B + B + 3 ≤ g.time B + g.size B + 3 at h1
    omega
  · intro h g'
    rw [dEvalAt_φ_comp]
    have h1 := g'.time_mono h
    change g.time B + g'.time B + 3 ≤ _
    omega

/-- The oplax composite law of `dEvalAt` holds at the first grade `g` for every second grade
exactly when `g.size B ≤ B`. -/
theorem dEvalAt_oplax_step_iff (g : SizeGrade) :
    (∀ g', (dEvalAt O B).φ (g + g' + ((dSizeGrading O).comap (dBdd B).ι).overhead) ≤
      (dEvalAt O B).φ g + (dEvalAt O B).φ g' + (timeAdmGrading O).overhead) ↔
      g.size B ≤ B := by
  constructor
  · intro h
    have h1 := h sizeId
    rw [dEvalAt_φ_comp] at h1
    change g.time B + g.size B + 3 ≤ g.time B + B + 3 at h1
    omega
  · intro h g'
    rw [dEvalAt_φ_comp]
    have h1 := g'.time_mono h
    change _ ≤ g.time B + g'.time B + 3
    omega

/-- Evaluation at `B` is lax exactly at `B = 0`. -/
theorem dEvalAt_lax_iff : (dEvalAt O B).Lax ↔ B = 0 := by
  constructor
  · rintro ⟨-, h⟩
    have h1 := (dEvalAt_lax_step_iff O B (sizeConst 0 0)).1 (h _)
    change B ≤ 0 at h1
    omega
  · rintro rfl
    exact ⟨le_rfl, fun g => (dEvalAt_lax_step_iff O 0 g).2 (Nat.zero_le _)⟩

/-- Evaluation at `B` is oplax at no `B`. -/
theorem not_dEvalAt_oplax : ¬ (dEvalAt O B).Oplax := by
  rintro ⟨-, h⟩
  have h1 := (dEvalAt_oplax_step_iff O B (sizeConst 0 (B + 1))).1 (h _)
  change B + 1 ≤ B at h1
  omega

end EvalAt

/-! ### The parity of the length of a list -/

/-- The lists of units of D, a list of size its length. -/
abbrev unitListSized : DSized :=
  (⟨⟨.list .unit, trivial⟩, fun l => List.length (α := Val Ty.unit) l⟩ : SizedFOTy)

/-- The booleans of D, every value of size `0`. -/
abbrev boolSized : DSized := (⟨⟨.bool, trivial⟩, fun _ => 0⟩ : SizedFOTy)

/-- The parity of the length of a list. -/
def lengthParity (l : List (Val Ty.unit)) : Bool := l.foldl (fun b _ => !b) false

/-- The parity of the length as a Kleisli arrow between the values of D types. -/
noncomputable def parityFn (l : Val (.list .unit)) : SPComp (Val .bool) :=
  SPComp.pure (lengthParity l)

/-- The parity of the length as a D arrow. -/
noncomputable def dParity : unitListSized ⟶ boolSized :=
  InducedCategory.homMk (InducedCategory.homMk parityFn)

/-- The body `foldl (λp. ¬p.1) false x` of the realizer of the parity. -/
def lengthParityBodyT : Tm [.list .unit] .bool :=
  .foldl (.lam (.prim .bnot (.fst (.var .here)))) (.lit .bool false) (.var .here)

/-- The realizer `λx. foldl (λp. ¬p.1) false x` of the parity. -/
def parityT : Tm [] (.arr (.list .unit) .bool) := .lam lengthParityBodyT

/-- The size-relative grade of the parity: time `2 m + 1`, output size `0`. -/
def parityGrade : SizeGrade :=
  ⟨fun m => 2 * m + 1, fun _ => 0, fun _ _ h => by dsimp only; omega, monotone_const⟩

/-- A left fold whose step negates the accumulator in two steps is `2` steps per element in
front of the iterated negation. -/
theorem foldT_not {a : Ty} (g : Val (.prod .bool a) → CTree (Val .bool))
    (hg : ∀ p : Val (.prod .bool a), g p = CTree.tick (.ret (!(p.1 : Bool))))
    (l : List (Val a)) :
    ∀ acc : Bool, foldT (c := .bool) CTree.tick g acc l =
      stepN CTree.tick (2 * l.length) (.ret (l.foldl (fun b _ => !b) acc)) := by
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    have h1 : foldT (c := .bool) CTree.tick g acc (x :: xs) =
        CTree.tick (CTree.tick (foldT (c := .bool) CTree.tick g (!acc) xs)) := by
      exact (congrArg
        (fun t => (CTree.tick t).bind fun acc' => foldT (c := .bool) CTree.tick g acc' xs)
        (hg (acc, x))).trans rfl
    rw [h1, ih, List.length_cons, Nat.mul_succ]
    rfl

/-- The call of the realizer of the parity at a list is `2` steps per element in front of the
parity. -/
theorem eval_lengthParityBodyT (l : List (Val Ty.unit)) :
    lengthParityBodyT.eval (Env.nil.cons l) =
      stepN CTree.tick (2 * l.length) (.ret (lengthParity l : Val Ty.bool)) :=
  foldT_not _ (fun _ => rfl) l false

/-- The call of the realizer of the parity at a list costs `2` steps per element. -/
theorem cost_eval_lengthParityBodyT (l : List (Val Ty.unit)) :
    (lengthParityBodyT.eval (Env.nil.cons l)).cost = 2 * l.length :=
  (congrArg CTree.cost (eval_lengthParityBodyT l)).trans ((cost_stepN_tick _ _).trans rfl)

/-- The call of the realizer of the parity at a list means the parity. -/
theorem run_eval_lengthParityBodyT (O : CTree.Oracle) (l : List (Val Ty.unit)) :
    (lengthParityBodyT.eval (Env.nil.cons l)).run O = parityFn l :=
  (congrArg (CTree.run O) (eval_lengthParityBodyT l)).trans ((run_stepN_tick O _ _).trans rfl)

/-- **The size-relative grade of the parity.** -/
theorem dSize_dParity (O : CTree.Oracle) : (dSizeGrading O).Costed dParity parityGrade :=
  ⟨{
    term := parityT
    evalCost := 0
    closure := fun l => lengthParityBodyT.eval (Env.nil.cons l)
    evals := rfl
    eval_le := le_rfl
    cost_le := fun (l : List (Val Ty.unit)) => by
      change 0 + 1 + (lengthParityBodyT.eval (Env.nil.cons l)).cost ≤ 2 * l.length + 1
      rw [cost_eval_lengthParityBodyT]
      omega
    size_le := fun _ => CTree.AllRet.of_forall (fun _ => le_rfl) _
    run_eq := fun (l : List (Val Ty.unit)) => run_eval_lengthParityBodyT O l }⟩

/-! ### Realizers by a left fold -/


/-- The closed terms `λx. foldl s z x`: a left fold over the input, with arbitrary step and
initial value. -/
def IsFoldTerm {a b : Ty} (t : Tm [] (.arr (.list a) b)) : Prop :=
  ∃ (s : Tm [.list a] (.arr (.prod b a) b)) (z : Tm [.list a] b),
    t = .lam (.foldl s z (.var .here))

/-- The realizer of the parity is a left fold. -/
theorem isFoldTerm_parityT : IsFoldTerm parityT := ⟨_, _, rfl⟩

/-- **A left fold costs at least the length of its input.** The closure of a term
`λx. foldl s z x` costs at least `|l|` at every list `l` where it has an outcome. -/
theorem length_le_cost_of_isFoldTerm (O : CTree.Oracle) {a b : Ty} {t : Tm [] (.arr (.list a) b)}
    (ht : IsFoldTerm t) {c : ℕ} {clo : Val (.arr (.list a) b)} (hev : t.EvalsTo c clo)
    (l : List (Val a)) {y : Val b} (hy : IsOutcome ((clo l).run O) y) :
    l.length ≤ (clo l).cost := by
  obtain ⟨s, z, rfl⟩ := ht
  unfold Tm.EvalsTo at hev
  cases c with
  | succ c => cases hev
  | zero =>
    have hclo : (fun v => (Tm.foldl s z (.var .here)).eval (Env.nil.cons v)) = clo :=
      CTree.ret.inj hev
    subst hclo
    obtain ⟨g, hg, hc1⟩ := exists_isOutcome_le_cost_bind O _ _ hy
    obtain ⟨acc, hacc, hc2⟩ := exists_isOutcome_le_cost_bind O _ _ hg
    exact (length_le_cost_foldT O g l acc hacc).trans (hc2.trans hc1)

/-- A time-`n` realizer by a left fold of an arrow with an outcome at the list `l` bounds the
length of `l` by `n - 1`. -/
theorem length_lt_of_timeRealizer_fold {O : CTree.Oracle} {a b : Ty} {n : ℕ}
    {f : Val (.list a) → SPComp (Val b)} (r : TimeRealizer O n f) (hr : IsFoldTerm r.term)
    (l : List (Val a)) {y : Val b} (hy : IsOutcome (f l) y) : l.length < n := by
  have hy' : IsOutcome ((r.closure l).run O) y := by
    rw [show (r.closure l).run O = f l from r.run_eq l]
    exact hy
  have h1 := length_le_cost_of_isFoldTerm O hr r.evals l hy'
  have h2 := r.call_le l
  have h3 := r.time_le
  omega

/-- **No constant time grade by a left fold.** An arrow out of lists with an outcome at every
input has no realizer by a left fold at a constant time. -/
theorem not_timeAdm_fold (O : CTree.Oracle) {a b : Ty} {f : Val (.list a) → SPComp (Val b)}
    (hf : ∀ l, ∃ y, IsOutcome (f l) y) :
    ¬ ∃ n, ∃ r : TimeRealizer O n f, IsFoldTerm r.term := by
  rintro ⟨n, r, hr⟩
  obtain ⟨y, hy⟩ := hf (List.replicate n (Val.default a))
  have h := length_lt_of_timeRealizer_fold r hr _ hy
  simp at h

/-- Every size-relative grade of a realizer by a left fold of an arrow with an outcome at every
input, the size of a list its length, has time above the input size. -/
theorem lt_time_of_sizedRealizer_fold {O : CTree.Oracle} {a b : Ty} {sb : Val b → ℕ}
    {g : SizeGrade} {f : Val (.list a) → SPComp (Val b)} (hf : ∀ l, ∃ y, IsOutcome (f l) y)
    (r : SizedRealizer O (a := .list a) (fun l : List (Val a) => l.length) sb g f)
    (hr : IsFoldTerm r.term)
    (m : ℕ) : m < g.time m := by
  let l : List (Val a) := List.replicate m (Val.default a)
  obtain ⟨y, hy⟩ := hf l
  have hy' : IsOutcome ((r.closure l).run O) y := by
    rw [show (r.closure l).run O = f l from r.run_eq l]
    exact hy
  have h1 := length_le_cost_of_isFoldTerm O hr r.evals l hy'
  have h2 := r.cost_le l
  have hl : l.length = m := List.length_replicate
  change _ ≤ g.time l.length at h2
  rw [hl] at h1 h2
  omega

/-- The parity of the length has an outcome at every list. -/
theorem isOutcome_parityFn (l : List (Val Ty.unit)) :
    IsOutcome (parityFn l) (lengthParity l : Val Ty.bool) :=
  isOutcome_pure_iff.2 rfl

/-- **No constant time grade for the parity by a left fold.** -/
theorem not_timeAdm_dParity_fold (O : CTree.Oracle) :
    ¬ ∃ n, ∃ r : TimeRealizer O n parityFn, IsFoldTerm r.term :=
  not_timeAdm_fold O fun l => ⟨_, isOutcome_parityFn l⟩

end CatCrypt.Crypto
