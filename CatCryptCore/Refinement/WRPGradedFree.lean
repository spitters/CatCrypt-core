/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Container.CodeRelCost
public import CatCryptCore.Refinement.WRPUpToStep

/-!
# Graded interpretation of related programs by related handlers

Handlers `h` of a container `P` and `h'` of a container `Q` in `SPComp` such that `h a` refines
`h' a'` up to `ε` at every pair of positions related by a signature relation `S`, at the return
relation of the directions, interpret programs related by the heterogeneous lift `HFreeRel S R`
to a refinement up to `q * ε` at the return relation of `R`, when the abstract program makes at
most `q` calls (its cost at charge `1` is at most `q`). The errors of the calls add along the
branches of the program by `RefinesUpTo.bind`; the grade of a node is the grade of its call plus
the largest grade of its continuations, which the cost bounds. At `ε = 0` this is the graded
reading of `WRPRelLift.liftM_refines`.

The family form gives `RefinesFamilyUpTo` for families of programs related at every input with a
uniform bound on the calls. Its hypotheses are propositions about the programs, so it is a
theorem; a goal of a structural tactic of `WRPUpToStep` is closed by it after it is stated as a
local hypothesis, which `wrp_upto_grade` closes by `assumption`.

## Main results

* `refinesUpTo_pure_pure_retRel`: `pure` refines `pure` at related values up to every error.
* `RefinesUpTo.of_retRel_pre`: refinement under the precondition of a return relation at two
  values, from refinement under `⊤` when the values are related.
* `liftM_refinesUpTo`: the graded interpretation theorem.
* `refinesFamilyUpTo_liftM`: the family form at equal heaps and equal results.
* `Examples.two_calls_liftM`: a program of two calls to a handler registered at `ε`, interpreted
  up to `2 * ε`.

## Search words

graded refinement, approximate refinement, handler, interpretation, free monad, container,
signature relation, relational handler, number of calls, query bound, cost, hybrid argument
-/

@[expose] public section

set_option autoImplicit false

universe u₁ u₂

namespace CatCrypt.Refinement.WRPGradedFree

open CatCrypt.Core CatCrypt.Prob CatCrypt.Relational CatCrypt.Unary CatCrypt.Container
  CatCrypt.Refinement.WRP RefinementWP Std.WP
open PFunctor (SigRel HFreeRel)
open scoped ENNReal

variable {α β γ δ : Type} {γc : Concretization (Heap → ℝ≥0∞) (Heap → ℝ≥0∞)}
  {eps : ℝ≥0∞ → ℝ≥0∞} {ε : ℝ≥0∞}

/-- `pure a` refines `pure b` up to every error under `⊤` at the return relation `retRel R`
when `R a b` holds. -/
theorem refinesUpTo_pure_pure_retRel {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    RefinesUpTo ε Lean.Order.top γc eps (pure a : SPComp α) (pure b : SPComp β) (retRel R) := by
  refine refinesUpTo_top_iff.2 fun Qa Ea _ _ s => le_trans ?_ le_self_add
  have hb : wp (pure b : SPComp β) Qa Ea = Qa b := funext fun s => by
    rw [wp_eq_wpEF]
    exact wpEF_pure b Qa Ea s
  rw [hb, wp_eq_wpEF]
  change γc.pred (Qa b) s ≤ wpEF (SPComp.pure a) _ _ s
  rw [wpEF_pure, post_expectation_apply]
  exact le_iSup_of_le b (le_min (Lean.Order.CompleteLattice.le_ofProp (γc.pred (Qa b) s) _ hab)
    le_rfl)

/-- Refinement under the precondition `retRel R x y` follows from refinement under `⊤` when
`R x y` holds: otherwise the precondition is `0`. -/
theorem RefinesUpTo.of_retRel_pre {R : γ → δ → Prop} {x : γ} {y : δ} {c : SPComp α}
    {a : SPComp β} {Q : α → β → Heap → ℝ≥0∞}
    (h : R x y → RefinesUpTo ε Lean.Order.top γc eps c a Q) :
    RefinesUpTo ε (retRel R x y) γc eps c a Q := by
  intro Qa Ea hQa hEa s
  by_cases hr : R x y
  · refine le_trans ?_ (h hr Qa Ea hQa hEa s)
    simp [retRel, hr, Lean.Order.meet_apply]
  · simp [retRel, hr, Lean.Order.meet_apply, ENNReal.leanOrder_bot_eq_zero]

/-- **Graded interpretation by related handlers.** Handlers `h` of `P` and `h'` of `Q` in
`SPComp` such that `h a` refines `h' a'` up to `ε` at the direction relation, for `S`-related
positions, interpret `HFreeRel S R`-related programs `x`, `y` to a refinement up to `q * ε` at
`R` when `y` makes at most `q` calls. -/
theorem liftM_refinesUpTo {P : PFunctor.{u₁, 0}} {Q : PFunctor.{u₂, 0}} {S : SigRel P Q}
    {h : (a : P.A) → SPComp (P.B a)} {h' : (a' : Q.A) → SPComp (Q.B a')}
    (hh : ∀ a a', S.pos a a' →
      RefinesUpTo ε Lean.Order.top γc eps (h a) (h' a') (retRel (S.dir a a')))
    {R : α → β → Prop} {x : P.FreeM α} {y : Q.FreeM β} (hxy : HFreeRel S R x y) {q : ℕ}
    (hq : cost (fun _ => 1) y ≤ q) :
    RefinesUpTo (q * ε) Lean.Order.top γc eps (x.liftM h) (y.liftM h') (retRel R) := by
  induction hxy generalizing q with
  | pure hab => exact refinesUpTo_pure_pure_retRel hab
  | @liftBind a a' k k' hpos _ ih =>
    rw [cost_liftBind] at hq
    rcases q with _ | q'
    · simp at hq
    have hk : ∀ d', cost (fun _ => 1) (k' d') ≤ q' := by
      intro d'
      push_cast at hq
      rw [add_comm (1 : ℕ∞)] at hq
      exact (le_iSup (fun d => cost (fun _ => 1) (k' d)) d').trans
        ((ENat.add_le_add_iff_right ENat.one_ne_top).1 hq)
    have hb := RefinesUpTo.bind (hh a a' hpos)
      (fun d d' => RefinesUpTo.of_retRel_pre (fun hd => ih d d' hd (hk d')))
    have he : ε + (q' : ℝ≥0∞) * ε = ((q' + 1 : ℕ) : ℝ≥0∞) * ε := by
      push_cast
      ring
    rw [← he]
    exact hb

/-- **Graded interpretation of families.** Families of programs related by `HFreeRel S Eq` at
every input, of which the abstract ones make at most `q` calls, are interpreted by handlers
related up to `ε` at equal heaps to families related up to `q * ε`. -/
theorem refinesFamilyUpTo_liftM {I : Type} {P : PFunctor.{u₁, 0}} {Q : PFunctor.{u₂, 0}}
    {S : SigRel P Q} {h : (a : P.A) → SPComp (P.B a)} {h' : (a' : Q.A) → SPComp (Q.B a')}
    (hh : ∀ a a', S.pos a a' →
      RefinesUpTo ε Lean.Order.top (heapConc eqPre) (fun e => e) (h a) (h' a')
        (indRel (S.dir a a')))
    {x : I → P.FreeM α} {y : I → Q.FreeM α} (hxy : ∀ i, HFreeRel S Eq (x i) (y i)) {q : ℕ}
    (hq : ∀ i, cost (fun _ => 1) (y i) ≤ q) :
    RefinesFamilyUpTo (fun i => (x i).liftM h) (fun i => (y i).liftM h') (q * ε) :=
  ⟨fun i => refinesUpTo_indRel_iff.2 <|
    liftM_refinesUpTo (fun a a' hp => refinesUpTo_indRel_iff.1 (hh a a' hp)) (hxy i) (hq i)⟩

end CatCrypt.Refinement.WRPGradedFree

namespace CatCrypt.Refinement.WRPGradedFree.Examples

open CatCrypt.Core CatCrypt.Relational CatCrypt.Container CatCrypt.Refinement.WRP
  CatCrypt.Refinement.WRPGradedFree
open PFunctor (SigRel)
open scoped ENNReal

variable {I J O : Type} {ε ε₂ : ℝ≥0∞}

/-- The signature of one operation with inputs `I` and outputs `J`. -/
abbrev callSig (I J : Type) : PFunctor.{0, 0} := ⟨I, fun _ => J⟩

/-- The identity signature relation of `callSig I J`: equal inputs and equal outputs. -/
def callSigRel (I J : Type) : SigRel (callSig I J) (callSig I J) where
  pos := Eq
  dir := fun _ _ => Eq

/-- A program of two calls: the second call is at the input `f j` computed from the first
output `j`, and the program returns the second output. -/
def twoCalls (f : J → I) (i : I) : (callSig I J).FreeM J :=
  .liftBind i fun j => .liftBind (f j) fun j' => .pure j'

/-- A program of two calls makes at most two calls. -/
theorem cost_twoCalls_le (f : J → I) (i : I) : cost (fun _ => 1) (twoCalls f i) ≤ 2 := by
  rw [twoCalls, cost_liftBind]
  have hj : ∀ j, cost (fun _ => 1)
      (PFunctor.FreeM.liftBind (P := callSig I J) (f j) fun j' => .pure j') ≤ 1 := fun j => by
    rw [cost_liftBind]
    have h0 : ∀ d : J, cost (fun _ => 1) (pure d : (callSig I J).FreeM J) = 0 :=
      fun d => cost_pure _ d
    simp [h0]
  calc _ ≤ (1 : ℕ∞) + 1 := add_le_add (by simp) (iSup_le hj)
    _ = 2 := one_add_one_eq_two

/-- A handler `h'` registered as refined by `h` up to `ε` at every input interprets a program of
two calls with `h` and with `h'` to families refined up to `2 * ε`. -/
theorem two_calls_liftM (h h' : I → SPComp J) [hr : RefinesFamilyUpTo h h' ε] (f : J → I) :
    RefinesFamilyUpTo (fun i => (twoCalls f i).liftM h) (fun i => (twoCalls f i).liftM h')
      (2 * ε) := by
  have := refinesFamilyUpTo_liftM (S := callSigRel I J) (h := h) (h' := h') (q := 2)
    (fun a a' hp => by subst hp; exact hr.refines a)
    (x := twoCalls f) (y := twoCalls f)
    (fun i => .liftBind rfl fun _ _ hd => by subst hd; exact .liftBind rfl fun _ _ hd' => .pure hd')
    (cost_twoCalls_le f)
  simpa using this

/-- The interpreted program of two calls followed by a registered refinement, decomposed by
`wrp_steps_upto` with the graded interpretation as a local hypothesis. -/
theorem two_calls_liftM_seq (h h' : I → SPComp J) [RefinesFamilyUpTo h h' ε] (f : J → I)
    (g g' : J → SPComp O) [RefinesFamilyUpTo g g' ε₂] :
    RefinesFamilyUpTo (fun i => (twoCalls f i).liftM h >>= g)
      (fun i => (twoCalls f i).liftM h' >>= g') (2 * ε + ε₂) := by
  have := two_calls_liftM h h' (ε := ε) f
  wrp_steps_upto

end CatCrypt.Refinement.WRPGradedFree.Examples

end
