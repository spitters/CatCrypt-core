/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoReal2Timed

/-!
# Cost bounds of the simulator of the asynchronous real system

Bounds on the cost companions that `derive_reduction asyncSim` (`ChoreoReal2Timed.lean`)
generates: the residual-statement analogue of `ChoreoIdealCosts.lean`, with costed look-ups in
the environments of the parties.

The steps `resume` and `finish` of the costed simulator cost at most
`t + (tp + tm + 11 + 4) * o.length + 5` on the answer `o`, whatever the state
(`asyncSim.resume_stepTime_le`, `asyncSim.finish_stepTime_le`): they filter the observations
of messages out of `o`, testing `pc` and `mal` on a read, and append the pending outputs.

The step `start` runs a step of the copy of the concurrent choreography. For it, the step weight
`RStmt.stepW T te tq tv t` of a residual `t` bounds the cost of a step of any party on `t`
(`RStmt.stepWith_timedCost_le`), with the cost parameters at most `T`, an operation at most
`te`, a look-up at most `tv` and a read of an adversary queue at most `tq`; it also bounds a
delivery and the look-ahead of a step (`RStmt.deliverTo_timedCost_le`,
`RStmt.injFrom_timedCost_le`, `RStmt.recvNext_timedCost_le`), and steps and deliveries do not
raise it (`RStmt.stepW_stepWith`, `RStmt.stepW_deliverTo`). The block a conditional becomes is
weighted with the residual of its branch (`RStmt.stepW_ofC`), its selection targets and the
cost of computing its parties (`RStmt.partW`, `RStmt.partQ`, which steps and deliveries do not
raise either). A test of the membership of a party in a list of parties costs at most four units
per entry (`List.elem.timedCost_le`): the step weight charges the tests of a conditional in its
selection targets and those of a block in its targets and in the parties of its branch, the
latter through `RStmt.partQ`. A step has at most its step weight of outputs
(`RStmt.stepWith_outs_length_le`), and it does not lengthen a queue (`RStmt.stepWith_queues_le`).

The `start` step costs at most `20 * (W + T + tv + tq + cs + ci + L) + 100` from a costed state of
`AsyncStT.Bounded T tv tq cs ci L`, `W` the step weight of its residual
(`asyncSim.start_stepTime_le`). Along a run, the shape `AsyncStT.Shape s i` holds after `i`
activations: the residual has at most the step weight of `s`, and every queue has length at
most `i` (`asyncSim.init_shape`, `asyncSim.start_shape`, `asyncSim.answer_shape`).

The cost companions are bounded along a run by the shape `AsyncStT.ShapeC s R i P`: an input
or an injection raises the companion of a queue or of the stuck test by at most `3`, a step of a
party resets the companions of the queues and environments to `0`, and an activation `activate
o` sets the companion of the override set to `1 + o.cost`, so that after `i` activations these
companions are at most `3 * i + 2` and that of the override set at most `1 + P`, `P` a bound on
the read prices declared so far (`asyncSim.init_shapeC`, `asyncSim.start_shapeC`,
`asyncSim.answer_shapeC`). A state of `AsyncStT.ShapeC s R i P` is `AsyncStT.Bounded` with
bounds affine in `i` and `P` (`AsyncStT.ShapeC.bounded`), and the step weight of `s` is affine
in `T` and `tq` (`CStmt.stepW_add`), so the `start` step costs at most `a + b * (i + P)` with
`a`, `b` independent of `i` and `P` (`asyncSim.start_stepTime_le_shapeC`). With the potential
`i + P` and the import `1 + q` of an event declaring prices at most `q` (`1 + o.length` for an
answer `o`), these are the clauses of a potential time bound (`asyncSim.start_potential`,
`asyncSim.answer_potential`). No module imports this file.

## Main definitions

* `Expr.envWeight`, `Expr.envWeightList`: the weight of an expression and of a list of
  expressions for evaluation in an environment with look-ups of bounded cost.
* `CStmt.partQ`, `RStmt.partQ`, `CStmt.partW`, `RStmt.partW`: bounds on the length and the
  cost of the list of parties of a choreography and of a residual.
* `CStmt.stepW`, `RStmt.stepW`: the step weight of a choreography and of a residual.
* `AsyncStT`, `AsyncStT.Bounded`, `AsyncStT.Shape`: the costed state of the simulator, bounds on
  its cost companions and queues, and its shape after `i` activations.
* `CStmt.stepWT`, `CStmt.stepWQ`: the coefficients of `T` and `tq` in the step weight.
* `AsyncStT.ShapeC`, `ConcEv.PriceLe`: the shape with companion bounds, and a bound on the read
  prices an event declares.

## Main results

* `asyncSim.resume_stepTime_le`, `asyncSim.finish_stepTime_le`: the steps on an answer cost at
  most a constant plus a constant per entry of the answer.
* `Expr.eval_timedCost_le_envWeight`, `Expr.evalList_timedCost_le_envWeight`: the weight bounds
  the evaluation.
* `RStmt.parties_timedCost_le_partW`, `RStmt.parties_length_le_partQ`, `RStmt.partW_stepWith`,
  `RStmt.partW_deliverTo`: the parties weights.
* `RStmt.stepWith_timedCost_le`, `RStmt.deliverTo_timedCost_le`, `RStmt.injFrom_timedCost_le`,
  `RStmt.recvNext_timedCost_le`: the step weight bounds the costs of the steps on a residual.
* `RStmt.stepW_stepWith`, `RStmt.stepW_deliverTo`, `RStmt.stepW_mono`: steps and deliveries do
  not raise the step weight, which grows with the cost of a look-up.
* `RStmt.stepWith_outs_length_le`, `RStmt.stepWith_queues_le`, `CConf.stepWith_shape`: the
  outputs and the queues of a step.
* `asyncSim.start_stepTime_le`: the `start` step from a bounded costed state.
* `asyncSim.init_shape`, `asyncSim.start_shape`, `asyncSim.answer_shape`: the shape after `i`
  activations.
* `CStmt.stepW_add`: the step weight is affine in `T` and `tq`.
* `asyncSim.init_shapeC`, `asyncSim.start_shapeC`, `asyncSim.answer_shapeC`,
  `AsyncStT.ShapeC.bounded`: the companion bounds along a run, and the bounded state they give.
* `asyncSim.start_stepTime_le_shapeC`, `asyncSim.start_potential`, `asyncSim.answer_potential`:
  the step bounds `a + b * (i + P)` and the potential clauses.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type}

/-! ### The steps on an answer -/

/-- The bound of a step on an answer from the cost `F` of the filter over the answer. -/
theorem answerStep_le_of_filter {t F k n : ℕ} (hF : F ≤ (k + 4) * n + 1) :
    max (max 0 (t + F + 3)) (F + 2) + 1 ≤ t + (k + 4) * n + 5 := by
  rw [Nat.zero_max, Nat.max_def]
  split <;> omega

section Answer

variable (w : PartyCorruption H K) (corrupt : H → Bool) (corruptCost : H → ℕ)
  (malicious : H → Bool) (maliciousCost : H → ℕ) (pc : Party H K → Bool)
  (pcCost : Party H K → ℕ) (untr : Label H → Bool) (untrCost : Label H → ℕ)
  (mal : Party H K → Bool) (malCost : Party H K → ℕ) [DecidableEq H] [DecidableEq K]
  (s : CStmt LL H K C) (ρ : Env LL) (ρCost : Var → ℕ)
  (hAppend : List (ConcOut LL H K C) → List (ConcOut LL H K C) → List (ConcOut LL H K C))
  (hAppendCost : List (ConcOut LL H K C) → List (ConcOut LL H K C) → ℕ)
  (evalCost : LL.Op → List LL.Val → ℕ) (choosesCost leaksCost : Party H K → ℕ)
  (pubCost : Label H → ℕ) (toBoolCost : LL.Val → ℕ)

/-- **The `resume` step on an answer.** With appends costing at most `t` and the tests of `pc`
and `mal` at most `tp` and `tm`, the `resume` step of the costed simulator on the answer `o` costs
at most `t + (tp + tm + 11 + 4) * o.length + 5`, from every state: the filter of the
observations tests `pc` and `mal` on a read, and `mal` on a reception. -/
theorem asyncSim.resume_stepTime_le {tc tmal tp tu tm tv t : ℕ}
    (hc : ∀ a, corruptCost a ≤ tc) (hmal : ∀ a, maliciousCost a ≤ tmal) (hp : ∀ a, pcCost a ≤ tp)
    (hu : ∀ a, untrCost a ≤ tu) (hm : ∀ a, malCost a ≤ tm) (hv : ∀ a, ρCost a ≤ tv)
    (ht : ∀ a b, hAppendCost a b ≤ t) (sp) (o : List (ConcOut LL H K C)) :
    SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).resumeCost sp o,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).resume sp o) ≤ t + (tp + tm + 11 + 4) * o.length + 5 := by
  refine le_trans (asyncSim.resume.treeHat.timeBound_timed w corrupt corruptCost malicious
    maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost sp o hc hmal hp
    hu hm hv ht) (answerStep_le_of_filter (k := tp + tm + 11)
      (List.filter.timedCost_le _ _ (fun a => ?_) o))
  rcases a with _ | ⟨_, r, _⟩ | ⟨_, r, _⟩ | _ | _ <;> simp only
  all_goals first | omega | (have := hm r; have := hp r; omega)

/-- **The `finish` step on an answer.** With appends costing at most `t` and the tests of `pc`
and `mal` at most `tp` and `tm`, the `finish` step of the costed simulator on the answer `o` costs
at most `t + (tp + tm + 11 + 4) * o.length + 5`, from every state: the filter of the
observations tests `pc` and `mal` on a read, and `mal` on a reception. -/
theorem asyncSim.finish_stepTime_le {tc tmal tp tu tm tv t : ℕ}
    (hc : ∀ a, corruptCost a ≤ tc) (hmal : ∀ a, maliciousCost a ≤ tmal) (hp : ∀ a, pcCost a ≤ tp)
    (hu : ∀ a, untrCost a ≤ tu) (hm : ∀ a, malCost a ≤ tm) (hv : ∀ a, ρCost a ≤ tv)
    (ht : ∀ a b, hAppendCost a b ≤ t) (sp) (o : List (ConcOut LL H K C)) :
    SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).finishCost sp o,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).finish sp o) ≤ t + (tp + tm + 11 + 4) * o.length + 5 := by
  refine le_trans (asyncSim.finish.treeHat.timeBound_timed w corrupt corruptCost malicious
    maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost sp o hc hmal hp
    hu hm hv ht) (answerStep_le_of_filter (k := tp + tm + 11)
      (List.filter.timedCost_le _ _ (fun a => ?_) o))
  rcases a with _ | ⟨_, r, _⟩ | ⟨_, r, _⟩ | _ | _ <;> simp only
  all_goals first | omega | (have := hm r; have := hp r; omega)

end Answer

/-! ### Expressions in environments with costed look-ups -/

mutual
/-- The weight of the expression `e` for its evaluation in an environment whose look-ups cost at
most `tv`, an operation of the local language costing at most `te`. -/
def Expr.envWeight (te tv : ℕ) : Expr LL → ℕ
  | .var _ => 2 + tv
  | .lit _ => 1
  | .op _ args => 6 + te + Expr.envWeightList te tv args

/-- The weight of a list of expressions for their evaluation. -/
def Expr.envWeightList (te tv : ℕ) : List (Expr LL) → ℕ
  | [] => 1
  | e :: es => 8 + Expr.envWeight te tv e + Expr.envWeightList te tv es
end

mutual
/-- The weight bounds the evaluation of an expression in an environment whose look-ups cost at
most `tv`, the operations costing at most `te`. -/
theorem Expr.eval_timedCost_le_envWeight (ρ : Env LL) (ρCost : Var → ℕ)
    (evalCost : LL.Op → List LL.Val → ℕ) {te tv : ℕ} (hv : ∀ x, ρCost x ≤ tv)
    (he : ∀ a b, evalCost a b ≤ te) :
    (e : Expr LL) → Expr.eval.timedCost ρ ρCost e evalCost ≤ e.envWeight te tv
  | .var x => by
    have := hv x
    simp only [Expr.eval.timedCost, Expr.envWeight]
    omega
  | .lit _ => by simp [Expr.eval.timedCost, Expr.envWeight]
  | .op o args => by
    have h := Expr.evalList_timedCost_le_envWeight ρ ρCost evalCost hv he args
    simp only [Expr.eval.timedCost, Expr.envWeight]
    split
    · omega
    · have := he o ‹_›
      omega

/-- The weight bounds the evaluation of a list of expressions. -/
theorem Expr.evalList_timedCost_le_envWeight (ρ : Env LL) (ρCost : Var → ℕ)
    (evalCost : LL.Op → List LL.Val → ℕ) {te tv : ℕ} (hv : ∀ x, ρCost x ≤ tv)
    (he : ∀ a b, evalCost a b ≤ te) :
    (es : List (Expr LL)) → Expr.evalList.timedCost ρ ρCost es evalCost ≤
      Expr.envWeightList te tv es
  | [] => by simp [Expr.evalList.timedCost, Expr.envWeightList]
  | e :: es => by
    have h1 := Expr.eval_timedCost_le_envWeight ρ ρCost evalCost hv he e
    have h2 := Expr.evalList_timedCost_le_envWeight ρ ρCost evalCost hv he es
    simp only [Expr.evalList.timedCost, Expr.envWeightList]
    split <;> omega
end

/-! ### The parties of a residual -/

/-- The number of parties a choreography names, counting the parties of the branches of a
conditional once more for the selections of the block it becomes. It bounds the length of the
list of parties of its residual (`RStmt.parties_length_le_partQ`). -/
def CStmt.partQ : CStmt LL H K C → ℕ
  | .skip => 0
  | .letAt _ _ _ _ s => 1 + s.partQ
  | .comm _ _ _ _ _ s => 2 + s.partQ
  | .input _ _ _ s => 1 + s.partQ
  | .output _ _ s => 1 + s.partQ
  | .relabel _ _ _ _ _ s => 1 + s.partQ
  | .ite _ _ s₁ s₂ s => 1 + s₁.parties.length + s₂.parties.length + s₁.partQ + s₂.partQ + s.partQ

/-- The number of parties a residual names, with the selection targets of a block and those
of a conditional counted as in `CStmt.partQ`. Steps and deliveries do not raise it. -/
def RStmt.partQ : RStmt LL H K C → ℕ
  | .skip => 0
  | .letAt _ _ _ _ s => 1 + s.partQ
  | .comm _ _ _ _ _ s => 2 + s.partQ
  | .sent _ _ _ _ _ _ _ s => 1 + s.partQ
  | .input _ _ _ s => 1 + s.partQ
  | .output _ _ s => 1 + s.partQ
  | .relabel _ _ _ _ _ s => 1 + s.partQ
  | .ite _ _ _ s₁ s₂ s =>
      1 + s₁.parties.length + s₂.parties.length + s₁.partQ + s₂.partQ + s.partQ
  | .blk _ _ _ _ _ un dv _ body s => un.length + dv.length + body.partQ + s.partQ

/-- The residual of a choreography names as many parties as the choreography. -/
theorem RStmt.partQ_ofC (c : CStmt LL H K C) (lam : Var → Label H) :
    (RStmt.ofC c lam).partQ = c.partQ := by
  induction c generalizing lam <;> simp_all [RStmt.ofC, RStmt.partQ, CStmt.partQ]

/-- `partQ` bounds the length of the list of parties of a choreography. -/
theorem CStmt.parties_length_le_partQ (c : CStmt LL H K C) : c.parties.length ≤ c.partQ := by
  induction c <;> simp only [CStmt.parties, CStmt.partQ, List.length_cons,
    List.length_append, List.length_nil] <;> omega

/-- `partQ` bounds the length of the list of parties of a residual. -/
theorem RStmt.parties_length_le_partQ (t : RStmt LL H K C) : t.parties.length ≤ t.partQ := by
  induction t <;> simp only [RStmt.parties, RStmt.partQ, List.length_cons,
    List.length_append, List.length_nil] <;> omega

/-- A bound on the cost of computing the parties of a choreography, with the cost of the
parties of the block a conditional becomes. -/
def CStmt.partW : CStmt LL H K C → ℕ
  | .skip => 1
  | .letAt _ _ _ _ s => 2 + s.partW
  | .comm _ _ _ _ _ s => 2 + s.partW
  | .input _ _ _ s => 2 + s.partW
  | .output _ _ s => 2 + s.partW
  | .relabel _ _ _ _ _ s => 2 + s.partW
  | .ite _ _ s₁ s₂ s => 13 + 10 * (s₁.parties.length + s₂.parties.length) +
      2 * (s₁.partQ + s₂.partQ) + s₁.partW + s₂.partW + s.partW

/-- A bound on the cost of computing the parties of a residual
(`RStmt.parties_timedCost_le_partW`), which steps and deliveries do not raise. -/
def RStmt.partW : RStmt LL H K C → ℕ
  | .skip => 1
  | .letAt _ _ _ _ s => 2 + s.partW
  | .comm _ _ _ _ _ s => 2 + s.partW
  | .sent _ _ _ _ _ _ _ s => 2 + s.partW
  | .input _ _ _ s => 2 + s.partW
  | .output _ _ s => 2 + s.partW
  | .relabel _ _ _ _ _ s => 2 + s.partW
  | .ite _ _ _ s₁ s₂ s => 13 + 10 * (s₁.parties.length + s₂.parties.length) +
      2 * (s₁.partQ + s₂.partQ) + s₁.partW + s₂.partW + s.partW
  | .blk _ _ _ _ _ un dv _ body s =>
      11 + 6 * (un.length + dv.length) + 2 * body.partQ + body.partW + s.partW

/-- The residual of a choreography has the parties weight of the choreography. -/
theorem RStmt.partW_ofC (c : CStmt LL H K C) (lam : Var → Label H) :
    (RStmt.ofC c lam).partW = c.partW := by
  induction c generalizing lam <;> simp_all [RStmt.ofC, RStmt.partW, CStmt.partW]

/-- `partW` bounds the cost of computing the parties of a choreography. -/
theorem CStmt.parties_timedCost_le_partW (c : CStmt LL H K C) :
    CStmt.parties.timedCost c ≤ c.partW := by
  induction c with
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    simp only [CStmt.parties.timedCost, CStmt.partW, List.append.timedCost_eq, List.length_cons,
      List.length_append]
    omega
  | _ => simp only [CStmt.parties.timedCost, CStmt.partW] at *; omega

/-- `partW` bounds the cost of computing the parties of a residual. -/
theorem RStmt.parties_timedCost_le_partW (t : RStmt LL H K C) :
    RStmt.parties.timedCost t ≤ t.partW := by
  induction t with
  | ite p x lam s₁ s₂ s ih =>
    have h₁ := CStmt.parties_timedCost_le_partW s₁
    have h₂ := CStmt.parties_timedCost_le_partW s₂
    simp only [RStmt.parties.timedCost, RStmt.partW, List.append.timedCost_eq, List.length_cons,
      List.length_append]
    omega
  | blk p x b lam alt un dv sv body s ihb ih =>
    have := RStmt.parties_length_le_partQ body
    simp only [RStmt.parties.timedCost, RStmt.partW, List.append.timedCost_eq,
      List.length_append]
    omega
  | _ => simp only [RStmt.parties.timedCost, RStmt.partW] at *; omega

/-- The selection targets of a conditional that are not malicious are at most the parties of
its branches. -/
theorem selHon_length_le [DecidableEq H] [DecidableEq K] (mal : Party H K → Bool)
    (p : Party H K) (s₁ s₂ : CStmt LL H K C) :
    (selHon mal p s₁ s₂).length ≤ s₁.parties.length + s₂.parties.length := by
  have h1 := List.length_filter_le (fun t => !mal t) (selTargets p s₁ s₂)
  have h2 := (List.dedup_sublist (List.filter (fun x => decide (x ≠ p))
    (s₁.parties ++ s₂.parties))).length_le
  have h3 := List.length_filter_le (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)
  simp only [selHon, selTargets, List.length_append] at *
  omega

/-- The selection targets of a conditional are at most the parties of its branches. -/
theorem selTargets_length_le [DecidableEq H] [DecidableEq K] (p : Party H K)
    (s₁ s₂ : CStmt LL H K C) :
    (selTargets p s₁ s₂).length ≤ s₁.parties.length + s₂.parties.length := by
  have h2 := (List.dedup_sublist (List.filter (fun x => decide (x ≠ p))
    (s₁.parties ++ s₂.parties))).length_le
  have h3 := List.length_filter_le (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)
  simp only [selTargets, List.length_append] at *
  omega

/-! ### The weight of a step -/

mutual
/-- The weight of an expression does not decrease with the cost of a look-up. -/
theorem Expr.envWeight_mono (te : ℕ) {tv tv' : ℕ} (h : tv ≤ tv') :
    (e : Expr LL) → e.envWeight te tv ≤ e.envWeight te tv'
  | .var _ => by simp only [Expr.envWeight]; omega
  | .lit _ => le_rfl
  | .op _ args => by
    have := Expr.envWeightList_mono te h args
    simp only [Expr.envWeight]
    omega

/-- The weight of a list of expressions does not decrease with the cost of a look-up. -/
theorem Expr.envWeightList_mono (te : ℕ) {tv tv' : ℕ} (h : tv ≤ tv') :
    (es : List (Expr LL)) → Expr.envWeightList te tv es ≤ Expr.envWeightList te tv' es
  | [] => le_rfl
  | e :: es => by
    have := Expr.envWeight_mono te h e
    have := Expr.envWeightList_mono te h es
    simp only [Expr.envWeightList]
    omega
end

/-- The weight of a step of a party on a choreography, with the corruption tests, labels and
other cost parameters costing at most `T`, an operation at most `te`, a look-up at most `tv` and
a read of an adversary queue at most `tq`: the weight of the step on its residual
(`RStmt.stepW_ofC`). The block a conditional becomes reads the environments it saved at a cost
of at most `tv + 4`, and tests the membership of a party in the parties of its branch at a cost
of at most four units per party that `partQ` counts. -/
def CStmt.stepW (T te tq : ℕ) : ℕ → CStmt LL H K C → ℕ
  | _, .skip => 1
  | tv, .letAt _ _ _ e s => 60 + 8 * T + tv + tq + e.envWeight te tv + s.stepW T te tq tv
  | tv, .comm _ _ _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .input _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .output _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .relabel _ _ _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .ite _ _ s₁ s₂ s => 60 + 8 * T + tv + tq +
      (3 * T + 50) * (s₁.parties.length + s₂.parties.length) + 5 * (s₁.partW + s₂.partW) +
      4 * (s₁.partQ + s₂.partQ) +
      s₁.stepW T te tq tv + s₂.stepW T te tq tv + s.stepW T te tq (tv + 4)

/-- The weight of a step of a party on a residual, with the costs bounded as in `CStmt.stepW`:
it bounds the cost of the step (`RStmt.stepWith_timedCost_le`), and steps and deliveries do not
raise it. A block charges its tests of the membership of a party in its selection targets, in
its delivered targets and in the parties of its branch four units per party listed or counted
by `partQ` (`List.elem.timedCost_le`). -/
def RStmt.stepW (T te tq : ℕ) : ℕ → RStmt LL H K C → ℕ
  | _, .skip => 1
  | tv, .letAt _ _ _ e s => 60 + 8 * T + tv + tq + e.envWeight te tv + s.stepW T te tq tv
  | tv, .comm _ _ _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .sent _ _ _ _ _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .input _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .output _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .relabel _ _ _ _ _ s => 60 + 8 * T + tv + tq + s.stepW T te tq tv
  | tv, .ite _ _ _ s₁ s₂ s => 60 + 8 * T + tv + tq +
      (3 * T + 50) * (s₁.parties.length + s₂.parties.length) + 5 * (s₁.partW + s₂.partW) +
      4 * (s₁.partQ + s₂.partQ) +
      s₁.stepW T te tq tv + s₂.stepW T te tq tv + s.stepW T te tq (tv + 4)
  | tv, .blk _ _ _ _ _ un dv _ body s => 60 + 8 * T + tv + tq + 9 * (un.length + dv.length) +
      4 * body.partQ + 2 * body.partW + body.stepW T te tq tv + s.stepW T te tq (tv + 4)

/-- The residual of a choreography has the step weight of the choreography. -/
theorem RStmt.stepW_ofC (T te tq tv : ℕ) (c : CStmt LL H K C) (lam : Var → Label H) :
    (RStmt.ofC c lam).stepW T te tq tv = c.stepW T te tq tv := by
  induction c generalizing lam tv <;> simp_all [RStmt.ofC, RStmt.stepW, CStmt.stepW]

/-- The step weight of a choreography does not decrease with the cost of a look-up. -/
theorem CStmt.stepW_mono (T te tq : ℕ) (c : CStmt LL H K C) {tv tv' : ℕ} (h : tv ≤ tv') :
    c.stepW T te tq tv ≤ c.stepW T te tq tv' := by
  induction c generalizing tv tv' with
  | skip => exact le_rfl
  | letAt p x l e s ih =>
    have := Expr.envWeight_mono te h e
    have := ih h
    simp only [CStmt.stepW]
    omega
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    have := ih₁ h
    have := ih₂ h
    have := ih (show tv + 4 ≤ tv' + 4 by omega)
    simp only [CStmt.stepW]
    omega
  | _ => simp only [CStmt.stepW]; have := ‹∀ {tv tv' : ℕ}, _ → _› h; omega

/-- The step weight of a residual does not decrease with the cost of a look-up. -/
theorem RStmt.stepW_mono (T te tq : ℕ) (t : RStmt LL H K C) {tv tv' : ℕ} (h : tv ≤ tv') :
    t.stepW T te tq tv ≤ t.stepW T te tq tv' := by
  induction t generalizing tv tv' with
  | skip => exact le_rfl
  | letAt p x l e s ih =>
    have := Expr.envWeight_mono te h e
    have := ih h
    simp only [RStmt.stepW]
    omega
  | ite p x lam s₁ s₂ s ih =>
    have := CStmt.stepW_mono T te tq s₁ h
    have := CStmt.stepW_mono T te tq s₂ h
    have := ih (show tv + 4 ≤ tv' + 4 by omega)
    simp only [RStmt.stepW]
    omega
  | blk p x b lam alt un dv sv body s ihb ih =>
    have := ihb h
    have := ih (show tv + 4 ≤ tv' + 4 by omega)
    simp only [RStmt.stepW]
    omega
  | _ => simp only [RStmt.stepW]; have := ‹∀ {tv tv' : ℕ}, _ → _› h; omega

/-- Building the residual of a choreography costs at most its parties weight. -/
theorem RStmt.ofC_timedCost_le (c : CStmt LL H K C) (lam : Var → Label H) (lamCost : Var → ℕ) :
    RStmt.ofC.timedCost c lam lamCost ≤ c.partW := by
  induction c generalizing lam lamCost with
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    have := ih lam lamCost
    simp only [RStmt.ofC.timedCost, CStmt.partW]
    omega
  | skip => simp [RStmt.ofC.timedCost, CStmt.partW]
  | _ =>
    simp only [RStmt.ofC.timedCost, CStmt.partW]
    grind

section StepCost

variable (w : PartyCorruption H K) (corrupt : H → Bool) (corruptCost : H → ℕ)
  (pc : Party H K → Bool) (pcCost : Party H K → ℕ) (untr : Label H → Bool)
  (untrCost : Label H → ℕ) (ov : Var → Bool) (ovCost : Var → ℕ) (mal : Party H K → Bool)
  (malCost : Party H K → ℕ) [DecidableEq H] [DecidableEq K] (evalCost : LL.Op → List LL.Val → ℕ)
  (choosesCost leaksCost : Party H K → ℕ) (pubCost : Label H → ℕ) (toBoolCost : LL.Val → ℕ)

/-- **The weight bounds a step.** With the cost parameters at most `T`, an operation at most
`te`, a look-up at most `tv` and a read of an adversary queue at most `tq`, a step of the party
`r` on the residual `t` costs at most `t.stepW T te tq tv`. -/
theorem RStmt.stepWith_timedCost_le {T te tq : ℕ} (hc : ∀ a, corruptCost a ≤ T)
    (hp : ∀ a, pcCost a ≤ T) (hu : ∀ a, untrCost a ≤ T) (ho : ∀ a, ovCost a ≤ T)
    (hm : ∀ a, malCost a ≤ T) (he : ∀ a b, evalCost a b ≤ te) (hch : ∀ a, choosesCost a ≤ T)
    (hl : ∀ a, leaksCost a ≤ T) (hpu : ∀ a, pubCost a ≤ T) (hb : ∀ a, toBoolCost a ≤ T)
    (cc : Bool) (r : Party H K) (a : Option LL.Val) (t : RStmt LL H K C) (ρ : Env LL)
    (ρCost : Var → ℕ) (q : List LL.Val) (aq : Party H K → List (DMsg LL H K))
    (aqCost : Party H K → ℕ) {tv : ℕ} (hv : ∀ x, ρCost x ≤ tv) (hq : ∀ p, aqCost p ≤ tq) :
    RStmt.stepWith.timedCost w corrupt corruptCost pc pcCost untr untrCost ov ovCost mal malCost
        cc r a t ρ ρCost q aq aqCost evalCost choosesCost leaksCost pubCost toBoolCost ≤
      t.stepW T te tq tv := by
  induction t generalizing ρ ρCost q aq aqCost tv with
  | letAt p x l e s ih =>
    have := Expr.eval_timedCost_le_envWeight ρ ρCost evalCost hv he e
    have := ih ρ ρCost q aq aqCost hv hq
    simp only [RStmt.stepWith.timedCost, RStmt.stepW]
    repeat' split
    all_goals grind
  | skip => simp [RStmt.stepWith.timedCost, RStmt.stepW]
  | comm x l p p' c s ih =>
    have := ih ρ ρCost q aq aqCost hv hq
    rcases a with _ | a <;>
      simp only [RStmt.stepWith.timedCost, RStmt.stepW, Function.update.timedCost_eq] <;>
      (repeat' split) <;> grind
  | sent x l p p' c v dl s ih =>
    have := ih ρ ρCost q aq aqCost hv hq
    simp only [RStmt.stepWith.timedCost, RStmt.stepW]
    repeat' split
    all_goals grind
  | input x l h s ih =>
    have := ih ρ ρCost q aq aqCost hv hq
    rcases q with _ | ⟨v, vs⟩ <;> simp only [RStmt.stepWith.timedCost, RStmt.stepW] <;>
      (repeat' split) <;> grind
  | output x h s ih =>
    have := ih ρ ρCost q aq aqCost hv hq
    rcases a with _ | a <;> simp only [RStmt.stepWith.timedCost, RStmt.stepW] <;>
      (repeat' split) <;> grind
  | relabel p x l k y s ih =>
    have := ih ρ ρCost q aq aqCost hv hq
    have hleak : ∀ v, List.map.timedCost ConcOut.c (fun _ => 0)
        (choreoLeakOf w (CEvent.assignAt p x l v) : List (COut LL H K C)) ≤ 4 := fun v => by
      simp only [choreoLeakOf]
      split <;> simp [List.map.timedCost]
    simp only [RStmt.stepWith.timedCost, RStmt.stepW]
    repeat' split
    all_goals grind
  | ite p x lam s₁ s₂ s ih =>
    have := ih ρ ρCost q aq aqCost hv hq
    have := RStmt.stepW_mono T te tq s (show tv ≤ tv + 4 by omega)
    have hsel := selTargets_length_le p s₁ s₂
    have := List.elem.timedCost_le r (selTargets p s₁ s₂)
    have hfl := List.length_filter_le (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)
    rw [List.length_append] at hfl
    have hm1 := Nat.mul_le_mul_left (T + 7) hsel
    have hm2 := Nat.mul_le_mul_left (2 * T + 7) hsel
    have := List.filter.timedCost_le (fun t => !mal t) (fun t => 1 + (1 + malCost t + 1))
      (k := T + 3) (fun t => by have := hm t; omega) (selTargets p s₁ s₂)
    have := List.filter.timedCost_le (fun x => decide (x ≠ p)) (fun _ => 1) (k := 1)
      (fun _ => le_rfl) (s₁.parties ++ s₂.parties)
    rw [List.length_append] at this
    have := List.foldr.timedCost_le (fun x IH => if ∀ y ∈ IH, x ≠ y then x :: IH else IH)
      (fun _ _ => 1) (k := 1) (fun _ _ => le_rfl) []
      (List.filter (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties))
    have hmapc : ∀ b : Bool, List.map.timedCost
        (fun t => if mal t = true then [ConcOut.recv (LL := LL) (C := C) p t (lam x, Sum.inr b)]
          else if pc t = true then [ConcOut.read p t (lam x, Sum.inr b)] else [])
        (fun t => 1 + (1 + malCost t + if mal t = true then 0 else 2 + pcCost t))
        (selTargets p s₁ s₂) ≤ (2 * T + 7) * (selTargets p s₁ s₂).length + 1 :=
      fun b => List.map.timedCost_le _ _ (k := 2 * T + 4)
        (fun t => by have := hm t; have := hp t; split <;> omega) _
    have hflat : ∀ b : Bool, List.flatten.timedCost (List.map
        (fun t => if mal t = true then [ConcOut.recv (LL := LL) (C := C) p t (lam x, Sum.inr b)]
          else if pc t = true then [ConcOut.read p t (lam x, Sum.inr b)] else [])
        (selTargets p s₁ s₂)) ≤ 6 * (selTargets p s₁ s₂).length + 1 := fun b =>
      (List.flatten.timedCost_le 1 _ (fun l hl => by
        simp only [List.mem_map] at hl
        obtain ⟨t, -, rfl⟩ := hl
        split_ifs <;> simp)).trans (by simp)
    have := CStmt.parties_timedCost_le_partW s₁
    have := CStmt.parties_timedCost_le_partW s₂
    have := RStmt.ofC_timedCost_le s₁ lam (fun _ => 0)
    have := RStmt.ofC_timedCost_le s₂ lam (fun _ => 0)
    have := hb
    have hring : (3 * T + 50) * (s₁.parties.length + s₂.parties.length) =
        (T + 7) * (s₁.parties.length + s₂.parties.length) +
          (2 * T + 7) * (s₁.parties.length + s₂.parties.length) +
          36 * (s₁.parties.length + s₂.parties.length) := by ring
    simp only [RStmt.stepWith.timedCost, RStmt.stepW, List.append.timedCost_eq]
    generalize List.filter.timedCost (fun t => !mal t) (fun t => 1 + (1 + malCost t + 1))
      (selTargets p s₁ s₂) = a₁ at *
    generalize List.foldr.timedCost (fun x IH => if ∀ y ∈ IH, x ≠ y then x :: IH else IH)
      (fun _ _ => 1) [] (List.filter (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)) = a₃ at *
    generalize List.filter.timedCost (fun x => decide (x ≠ p)) (fun _ => 1)
      (s₁.parties ++ s₂.parties) = a₂ at *
    repeat' split
    all_goals first
      | grind
      | (rename_i b _ _ _
         have := hmapc b
         have := hflat b
         grind)
  | blk p x b lam alt un dv sv body s ihb ih =>
    have key := fun c hc => ih ((sv r).getD ρ) c q aq aqCost (tv := tv + 4) hc hq
    have := ihb ρ ρCost q aq aqCost hv hq
    have := RStmt.parties_timedCost_le_partW body
    have := RStmt.parties_length_le_partQ body
    have := List.erase.timedCost_le dv r
    have := List.elem.timedCost_le r dv
    have := List.elem.timedCost_le r un
    have := List.elem.timedCost_le r body.parties
    have := hp r
    have := key (fun a => 2 + (1 + 0 + (1 + ρCost a))) (fun a => by have := hv a; omega)
    have := key (fun _ => 2 + (1 + 0 + (1 + 0))) (fun _ => by omega)
    rcases a with _ | a <;> simp only [RStmt.stepWith.timedCost, RStmt.stepW] <;>
      (repeat' split) <;> grind

end StepCost

section Weights

variable (w : PartyCorruption H K) (corrupt : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (ov : Var → Bool) (mal : Party H K → Bool) [DecidableEq H]
  [DecidableEq K]

/-- A step of a party does not raise the parties weights of the residual. -/
theorem RStmt.partW_stepWith (cc : Bool) (r : Party H K) (a : Option LL.Val)
    (t : RStmt LL H K C) (ρ : Env LL) (q : List LL.Val) (aq : Party H K → List (DMsg LL H K))
    (y : RRes LL H K C)
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y) :
    y.1.partQ ≤ t.partQ ∧ y.1.partW ≤ t.partW := by
  induction t generalizing ρ q aq y with
  | ite p x lam s₁ s₂ s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         have := selHon_length_le mal p s₁ s₂
         simp only [RStmt.partQ, RStmt.partW, RStmt.partQ_ofC, RStmt.partW_ofC,
           List.length_nil]
         omega)
  | blk p x b lam alt un dv sv body s ihb ih =>
    simp only [RStmt.stepWith, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ihb _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         have := List.length_erase_le (l := dv) (a := r)
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | skip => simp [RStmt.stepWith] at h
  | letAt p x l e s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | comm x l p p' c s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | sent x l p p' c v dl s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | input x l h s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | output x h s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | relabel p x l k y s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih _ _ _ y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)

/-- A delivery does not raise the parties weights of the residual. -/
theorem RStmt.partW_deliverTo (a b : Party H K) (t : RStmt LL H K C)
    (y : RStmt LL H K C × CMsg LL H) (h : t.deliverTo a b = some y) :
    y.1.partQ ≤ t.partQ ∧ y.1.partW ≤ t.partW := by
  induction t generalizing y with
  | skip => simp [RStmt.deliverTo] at h
  | letAt p x l e s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih y' hy'
    simp only [RStmt.partQ, RStmt.partW]
    omega
  | comm x l p q c s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih y' hy'
    simp only [RStmt.partQ, RStmt.partW]
    omega
  | sent x l p q c v dl s ih =>
    simp only [RStmt.deliverTo] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         simp only [RStmt.partQ, RStmt.partW]
         omega)
  | input x l h s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih y' hy'
    simp only [RStmt.partQ, RStmt.partW]
    omega
  | output x h s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih y' hy'
    simp only [RStmt.partQ, RStmt.partW]
    omega
  | relabel p x l k z s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih y' hy'
    simp only [RStmt.partQ, RStmt.partW]
    omega
  | ite p x lam s₁ s₂ s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih y' hy'
    simp only [RStmt.partQ, RStmt.partW]
    omega
  | blk p x bb lam alt un dv sv body s ihb ih =>
    simp only [RStmt.deliverTo] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (have hy := Option.some.inj h
         subst hy
         rename_i hb
         have := List.length_erase_of_mem hb.2
         have := List.length_pos_of_mem hb.2
         simp only [RStmt.partQ, RStmt.partW, List.length_cons]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         have := ihb _ ‹_›
         simp only [RStmt.partQ, RStmt.partW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         have := ih y' hy'
         simp only [RStmt.partQ, RStmt.partW]
         omega)

/-- A step of a party does not raise the step weight of the residual. -/
theorem RStmt.stepW_stepWith (T te tq : ℕ) (cc : Bool) (r : Party H K) (a : Option LL.Val)
    (t : RStmt LL H K C) (ρ : Env LL) (q : List LL.Val) (aq : Party H K → List (DMsg LL H K))
    (y : RRes LL H K C)
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y) :
    ∀ tv, y.1.stepW T te tq tv ≤ t.stepW T te tq tv := by
  induction t generalizing ρ q aq y with
  | ite p x lam s₁ s₂ s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' (tv + 4)
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         have := selHon_length_le mal p s₁ s₂
         intro tv
         simp only [RStmt.stepW, RStmt.partW_ofC, RStmt.partQ_ofC, RStmt.stepW_ofC,
           List.length_nil]
         have := Nat.mul_le_mul_right (s₁.parties.length + s₂.parties.length)
           (show 9 ≤ 3 * T + 50 by omega)
         omega)
  | blk p x b lam alt un dv sv body s ihb ih =>
    simp only [RStmt.stepWith, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ihb _ _ _ y' hy' tv
         have := RStmt.partW_stepWith w corrupt pc untr ov mal cc r a body _ _ _ y' hy'
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' (tv + 4)
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         have := List.length_erase_le (l := dv) (a := r)
         intro tv
         simp only [RStmt.stepW]
         omega)
  | skip => simp [RStmt.stepWith] at h
  | letAt p x l e s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
  | comm x l p p' c s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         intro tv
         simp only [RStmt.stepW]
         omega)
  | sent x l p p' c v dl s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
  | input x l h s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
  | output x h s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         intro tv
         simp only [RStmt.stepW]
         omega)
  | relabel p x l k y s ih =>
    simp only [RStmt.stepWith, delayR] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)

/-- A delivery does not raise the step weight of the residual. -/
theorem RStmt.stepW_deliverTo (T te tq : ℕ) (a b : Party H K) (t : RStmt LL H K C)
    (y : RStmt LL H K C × CMsg LL H) (h : t.deliverTo a b = some y) :
    ∀ tv, y.1.stepW T te tq tv ≤ t.stepW T te tq tv := by
  induction t generalizing y with
  | skip => simp [RStmt.deliverTo] at h
  | letAt p x l e s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    intro tv
    have := ih y' hy'
    simp only [RStmt.stepW]
    grind
  | comm x l p q c s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    intro tv
    have := ih y' hy'
    simp only [RStmt.stepW]
    grind
  | sent x l p q c v dl s ih =>
    simp only [RStmt.deliverTo] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih y' hy'
         simp only [RStmt.stepW]
         grind)
      | (have hy := Option.some.inj h
         subst hy
         intro tv
         simp only [RStmt.stepW]
         omega)
  | input x l h s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    intro tv
    have := ih y' hy'
    simp only [RStmt.stepW]
    grind
  | output x h s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    intro tv
    have := ih y' hy'
    simp only [RStmt.stepW]
    grind
  | relabel p x l k z s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    intro tv
    have := ih y' hy'
    simp only [RStmt.stepW]
    grind
  | ite p x lam s₁ s₂ s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    intro tv
    have := ih y' hy'
    simp only [RStmt.stepW]
    grind
  | blk p x bb lam alt un dv sv body s ihb ih =>
    simp only [RStmt.deliverTo] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (have hy := Option.some.inj h
         subst hy
         rename_i hb
         have := List.length_erase_of_mem hb.2
         have := List.length_pos_of_mem hb.2
         intro tv
         simp only [RStmt.stepW, List.length_cons]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         intro tv
         have := ihb _ ‹_›
         have := RStmt.partW_deliverTo a b body _ ‹_›
         simp only [RStmt.stepW]
         grind)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih y' hy'
         simp only [RStmt.stepW]
         grind)

/-- The step weight bounds a delivery. -/
theorem RStmt.deliverTo_timedCost_le (T te tq : ℕ) (a b : Party H K) (t : RStmt LL H K C)
    (tv : ℕ) : RStmt.deliverTo.timedCost a b t ≤ t.stepW T te tq tv := by
  induction t generalizing tv with
  | ite p x lam s₁ s₂ s ih =>
    have := ih (tv + 4)
    simp only [RStmt.deliverTo.timedCost, RStmt.stepW]
    omega
  | blk p x bb lam alt un dv sv body s ihb ih =>
    have := ihb tv
    have := ih (tv + 4)
    have := List.erase.timedCost_le un b
    have := List.elem.timedCost_le b un
    simp only [RStmt.deliverTo.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega
  | skip => simp [RStmt.deliverTo.timedCost, RStmt.stepW]
  | _ =>
    have := ‹∀ tv, _ ≤ _› tv
    simp only [RStmt.deliverTo.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega

/-- The step weight bounds the search for the malicious sender of the next step of a party. -/
theorem RStmt.injFrom_timedCost_le {T : ℕ} (te tq : ℕ) (malCost : Party H K → ℕ)
    (hm : ∀ a, malCost a ≤ T) (r : Party H K) (t : RStmt LL H K C) (tv : ℕ) :
    RStmt.injFrom.timedCost mal malCost r t ≤ t.stepW T te tq tv := by
  induction t generalizing tv with
  | ite p x lam s₁ s₂ s ih =>
    have := ih (tv + 4)
    have hfl := List.length_filter_le (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)
    rw [List.length_append] at hfl
    have := List.filter.timedCost_le (fun x => decide (x ≠ p)) (fun _ => 1) (k := 1)
      (fun _ => le_rfl) (s₁.parties ++ s₂.parties)
    rw [List.length_append] at this
    have := List.foldr.timedCost_le (fun x IH => if ∀ y ∈ IH, x ≠ y then x :: IH else IH)
      (fun _ _ => 1) (k := 1) (fun _ _ => le_rfl) []
      (List.filter (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties))
    have := CStmt.parties_timedCost_le_partW s₁
    have := CStmt.parties_timedCost_le_partW s₂
    have := Nat.mul_le_mul_right (s₁.parties.length + s₂.parties.length)
      (show 20 ≤ 3 * T + 50 by omega)
    have := selTargets_length_le p s₁ s₂
    have := List.elem.timedCost_le r (selTargets p s₁ s₂)
    simp only [RStmt.injFrom.timedCost, RStmt.stepW, List.append.timedCost_eq]
    generalize List.foldr.timedCost (fun x IH => if ∀ y ∈ IH, x ≠ y then x :: IH else IH)
      (fun _ _ => 1) [] (List.filter (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)) = a₃ at *
    generalize List.filter.timedCost (fun x => decide (x ≠ p)) (fun _ => 1)
      (s₁.parties ++ s₂.parties) = a₂ at *
    repeat' split
    all_goals omega
  | blk p x bb lam alt un dv sv body s ihb ih =>
    have := ihb tv
    have := ih (tv + 4)
    have := RStmt.parties_timedCost_le_partW body
    have := RStmt.parties_length_le_partQ body
    have := List.elem.timedCost_le r dv
    have := List.elem.timedCost_le r un
    have := List.elem.timedCost_le r body.parties
    simp only [RStmt.injFrom.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega
  | skip => simp [RStmt.injFrom.timedCost, RStmt.stepW]
  | comm x l p q c s ih =>
    have := ih tv
    have := hm p
    have := hm q
    simp only [RStmt.injFrom.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega
  | _ =>
    have := ‹∀ tv, _ ≤ _› tv
    simp only [RStmt.injFrom.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega

/-- The step weight bounds the test whether the next step of a party is a reception. -/
theorem RStmt.recvNext_timedCost_le (T te tq : ℕ) (r : Party H K) (t : RStmt LL H K C)
    (tv : ℕ) : RStmt.recvNext.timedCost r t ≤ t.stepW T te tq tv := by
  induction t generalizing tv with
  | ite p x lam s₁ s₂ s ih =>
    have := ih (tv + 4)
    have hfl := List.length_filter_le (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)
    rw [List.length_append] at hfl
    have := List.filter.timedCost_le (fun x => decide (x ≠ p)) (fun _ => 1) (k := 1)
      (fun _ => le_rfl) (s₁.parties ++ s₂.parties)
    rw [List.length_append] at this
    have := List.foldr.timedCost_le (fun x IH => if ∀ y ∈ IH, x ≠ y then x :: IH else IH)
      (fun _ _ => 1) (k := 1) (fun _ _ => le_rfl) []
      (List.filter (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties))
    have := CStmt.parties_timedCost_le_partW s₁
    have := CStmt.parties_timedCost_le_partW s₂
    have := Nat.mul_le_mul_right (s₁.parties.length + s₂.parties.length)
      (show 20 ≤ 3 * T + 50 by omega)
    have := selTargets_length_le p s₁ s₂
    have := List.elem.timedCost_le r (selTargets p s₁ s₂)
    simp only [RStmt.recvNext.timedCost, RStmt.stepW, List.append.timedCost_eq]
    generalize List.foldr.timedCost (fun x IH => if ∀ y ∈ IH, x ≠ y then x :: IH else IH)
      (fun _ _ => 1) [] (List.filter (fun x => decide (x ≠ p)) (s₁.parties ++ s₂.parties)) = a₃ at *
    generalize List.filter.timedCost (fun x => decide (x ≠ p)) (fun _ => 1)
      (s₁.parties ++ s₂.parties) = a₂ at *
    repeat' split
    all_goals omega
  | blk p x bb lam alt un dv sv body s ihb ih =>
    have := ihb tv
    have := ih (tv + 4)
    have := RStmt.parties_timedCost_le_partW body
    have := RStmt.parties_length_le_partQ body
    have := List.elem.timedCost_le r dv
    have := List.elem.timedCost_le r un
    have := List.elem.timedCost_le r body.parties
    simp only [RStmt.recvNext.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega
  | skip => simp [RStmt.recvNext.timedCost, RStmt.stepW]
  | _ =>
    have := ‹∀ tv, _ ≤ _› tv
    simp only [RStmt.recvNext.timedCost, RStmt.stepW]
    repeat' split
    all_goals omega

omit [DecidableEq H] [DecidableEq K] in
/-- The observations of a selection have at most one entry per target. -/
theorem selMalObs_length_le (mal pc : Party H K → Bool) (p : Party H K) (m : CMsg LL H)
    (ts : List (Party H K)) : (selMalObs (C := C) mal pc p m ts).length ≤ ts.length := by
  induction ts with
  | nil => simp [selMalObs]
  | cons t ts ih =>
    rw [selMalObs] at ih
    rw [selMalObs, List.flatMap_cons, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- The step weight bounds the number of outputs of a step. -/
theorem RStmt.stepWith_outs_length_le (T te tq : ℕ) (cc : Bool) (r : Party H K)
    (a : Option LL.Val) (t : RStmt LL H K C) (ρ : Env LL) (q : List LL.Val)
    (aq : Party H K → List (DMsg LL H K)) (y : RRes LL H K C)
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y) :
    ∀ tv, y.2.2.2.2.length ≤ t.stepW T te tq tv := by
  induction t generalizing ρ q aq y with
  | ite p x lam s₁ s₂ s ih =>
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' (tv + 4)
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         have := selTargets_length_le p s₁ s₂
         have := selMalObs_length_le (LL := LL) (C := C) mal pc p (lam x, .inr ‹Bool›)
           (selTargets p s₁ s₂)
         intro tv
         simp only [RStmt.stepW]
         have := Nat.mul_le_mul_right (s₁.parties.length + s₂.parties.length)
           (show 1 ≤ 3 * T + 50 by omega)
         omega)
  | blk p x b lam alt un dv sv body s ihb ih =>
    simp only [RStmt.stepWith, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ihb _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' (tv + 4)
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         intro tv
         simp only [RStmt.stepW, recvObs]
         split <;> first | (simp; done) | (simp; omega))
  | skip => simp [RStmt.stepWith] at h
  | _ =>
    rename_i ih
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         simp only [RStmt.stepW, recvObs, relabelLeak, concLeak, choreoLeakOf]
         repeat' split
         all_goals first | (simp; done) | (simp; omega))
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         intro tv
         have := ih _ _ _ y' hy' tv
         simp only [RStmt.stepW]
         omega)
      | (have hy := Option.some.inj h
         subst hy
         intro tv
         simp only [RStmt.stepW, recvInjObs]
         repeat' split
         all_goals first | (simp; done) | (simp; omega))

/-- A step of a party does not lengthen its input queue or its adversary queues. -/
theorem RStmt.stepWith_queues_le (cc : Bool) (r : Party H K)
    (a : Option LL.Val) (t : RStmt LL H K C) (ρ : Env LL) (q : List LL.Val)
    (aq : Party H K → List (DMsg LL H K)) (y : RRes LL H K C)
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y) :
    y.2.2.1.length ≤ q.length ∧ ∀ p, (y.2.2.2.1 p).length ≤ (aq p).length := by
  induction t generalizing ρ q aq y with
  | skip => simp [RStmt.stepWith] at h
  | blk p x b lam alt un dv sv body s ihb ih =>
    simp only [RStmt.stepWith, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         first | exact ihb _ _ _ y' hy' | exact ih _ _ _ y' hy')
      | (have hy := Option.some.inj h
         subst hy
         exact ⟨le_rfl, fun _ => le_rfl⟩)
  | _ =>
    rename_i ih
    simp only [RStmt.stepWith, delayR, noAns] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨v', -, rfl⟩ := Option.map_eq_some_iff.1 h
         simp_all
         done)
      | (obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
         exact ih _ _ _ y' hy')
      | (have hy := Option.some.inj h
         subst hy
         refine ⟨le_rfl, fun p => ?_⟩
         simp only [Function.update_apply]
         split
         · subst_vars
           simp_all
         · exact le_rfl)
      | (have hy := Option.some.inj h
         subst hy
         exact ⟨le_rfl, fun _ => le_rfl⟩)

/-- A step of a party on a configuration does not raise the step weight of the residual and
does not lengthen a queue. -/
theorem CConf.stepWith_shape (cc : Bool) (r : Party H K) (a : Option LL.Val)
    (c c' : CConf LL H K C) (o : List (ConcOut LL H K C))
    (h : CConf.stepWith w corrupt pc untr ov mal cc r a c = some (c', o)) :
    (∀ T te tq tv, c'.term.stepW T te tq tv ≤ c.term.stepW T te tq tv) ∧
      (∀ ch, (c'.adq ch).length ≤ (c.adq ch).length) ∧
      (∀ h, (c'.inq h).length ≤ (c.inq h).length) := by
  simp only [CConf.stepWith] at h
  split at h
  · simp at h
  obtain ⟨y, hy, hyo⟩ := Option.map_eq_some_iff.1 h
  cases hyo
  have hq := RStmt.stepWith_queues_le w corrupt pc untr ov mal cc r a _ _ _ _ y hy
  refine ⟨fun T te tq tv => RStmt.stepW_stepWith w corrupt pc untr ov mal T te tq cc r a _ _ _ _ y
    hy tv, fun ch => ?_, fun h => ?_⟩
  · simp only [setRcvQ]
    split
    · have := hq.2 ch.1
      simp only [rcvQ] at this
      rename_i hc
      rw [← hc] at this
      exact this
    · exact le_rfl
  · rcases r with h' | k
    · simp only [setPartyQ, Function.update_apply]
      split
      · subst_vars
        exact hq.1
      · exact le_rfl
    · exact le_rfl

end Weights

/-! ### The `start` step -/

/-- The costed state of `asyncSim.timed`. -/
abbrev AsyncStT (LL : LocalLang) (H K C : Type) : Type :=
  ((RStmt LL H K C × ((Party H K → (Var → Option LL.Val) × (Var → ℕ)) × (Party H K → ℕ)) ×
      ((H → List LL.Val) × (H → ℕ)) × (Party H K × Party H K → List (DMsg LL H K)) ×
        (Party H K × Party H K → ℕ)) ×
    ((Var → Bool) × (Var → ℕ)) × Option (Party H K) × (Party H K → Bool) × (Party H K → ℕ)) ×
  Option (Option (Party H K) × List (ConcOut LL H K C))

/-- Bounds on the costed state: a read of the override set costs at most `T - 1`, a look-up in
the environment of a party at most `tv - 2`, a read of an adversary queue at most `tq - 2`, the
test whether a party is stuck at most `cs`, a read of an input queue at most `ci`, and the
adversary queues have length at most `L`. -/
def AsyncStT.Bounded (T tv tq cs ci L : ℕ) (sp : AsyncStT LL H K C) : Prop :=
  (∀ a, 1 + sp.1.2.1.2 a ≤ T) ∧ (∀ p a, 2 + sp.1.1.2.1.2 p + (sp.1.1.2.1.1 p).2 a ≤ tv) ∧
    (∀ q, 2 + sp.1.1.2.2.2.2 q ≤ tq) ∧ (∀ p, sp.1.2.2.2.2 p ≤ cs) ∧
    (∀ h, sp.1.1.2.2.1.2 h ≤ ci) ∧ (∀ q, (sp.1.1.2.2.2.1 q).length ≤ L)

/-- The shape of a costed state reached after `i` activations from the choreography `s`: the
residual has at most the step weight of `s`, and the adversary and input queues have length at
most `i`. -/
def AsyncStT.Shape (s : CStmt LL H K C) (i : ℕ) (sp : AsyncStT LL H K C) : Prop :=
  (∀ T te tq tv, sp.1.1.1.stepW T te tq tv ≤ s.stepW T te tq tv) ∧
    (∀ ch, (sp.1.1.2.2.2.1 ch).length ≤ i) ∧ (∀ h, (sp.1.1.2.2.1.1 h).length ≤ i)

/-- The coefficient of `T` in the step weight of a choreography (`CStmt.stepW_add`). -/
def CStmt.stepWT : CStmt LL H K C → ℕ
  | .skip => 0
  | .letAt _ _ _ _ s => 8 + s.stepWT
  | .comm _ _ _ _ _ s => 8 + s.stepWT
  | .input _ _ _ s => 8 + s.stepWT
  | .output _ _ s => 8 + s.stepWT
  | .relabel _ _ _ _ _ s => 8 + s.stepWT
  | .ite _ _ s₁ s₂ s =>
      8 + 3 * (s₁.parties.length + s₂.parties.length) + s₁.stepWT + s₂.stepWT + s.stepWT

/-- The coefficient of `tq` in the step weight of a choreography (`CStmt.stepW_add`). -/
def CStmt.stepWQ : CStmt LL H K C → ℕ
  | .skip => 0
  | .letAt _ _ _ _ s => 1 + s.stepWQ
  | .comm _ _ _ _ _ s => 1 + s.stepWQ
  | .input _ _ _ s => 1 + s.stepWQ
  | .output _ _ s => 1 + s.stepWQ
  | .relabel _ _ _ _ _ s => 1 + s.stepWQ
  | .ite _ _ s₁ s₂ s => 1 + s₁.stepWQ + s₂.stepWQ + s.stepWQ

/-- The step weight of a choreography is affine in the bound `T` of the cost parameters and in
the bound `tq` of a read of an adversary queue, with the coefficients `CStmt.stepWT` and
`CStmt.stepWQ`. -/
theorem CStmt.stepW_add (T te tq dT dq : ℕ) (c : CStmt LL H K C) (tv : ℕ) :
    c.stepW (T + dT) te (tq + dq) tv = c.stepW T te tq tv + c.stepWT * dT + c.stepWQ * dq := by
  induction c generalizing tv with
  | skip => simp [CStmt.stepW, CStmt.stepWT, CStmt.stepWQ]
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    simp only [CStmt.stepW, CStmt.stepWT, CStmt.stepWQ, ih₁, ih₂, ih]
    ring
  | _ => simp only [CStmt.stepW, CStmt.stepWT, CStmt.stepWQ, *]; ring

/-- The shape of a costed state with bounds on its cost companions, reached after `i`
activations from the choreography `s`: the shape `AsyncStT.Shape s i`, the companion of the
override set at most `1 + P`, the companion of each environment plus that of its entries at
most `R`, and the companions of the adversary queues, of the test whether a party is stuck and
of the input queues at most `3 * i + 2`. `P` bounds the read prices declared by the
activations received, `R` the cost of a look-up in the initial environment. -/
def AsyncStT.ShapeC (s : CStmt LL H K C) (R i P : ℕ) (sp : AsyncStT LL H K C) : Prop :=
  sp.Shape s i ∧ (∀ a, sp.1.2.1.2 a ≤ 1 + P) ∧
    (∀ p a, sp.1.1.2.1.2 p + (sp.1.1.2.1.1 p).2 a ≤ R) ∧
    (∀ q, sp.1.1.2.2.2.2 q ≤ 3 * i + 2) ∧ (∀ p, sp.1.2.2.2.2 p ≤ 3 * i + 2) ∧
    (∀ h, sp.1.1.2.2.1.2 h ≤ 3 * i + 2)

/-- The shape with companion bounds is monotone in the activation count and the price bound. -/
theorem AsyncStT.ShapeC.mono {s : CStmt LL H K C} {R i i' P P' : ℕ} {sp : AsyncStT LL H K C}
    (hs : sp.ShapeC s R i P) (hi : i ≤ i') (hP : P ≤ P') : sp.ShapeC s R i' P' := by
  obtain ⟨⟨hW, hA, hI⟩, hov, henv, hq, hst, hin⟩ := hs
  exact ⟨⟨hW, fun ch => (hA ch).trans hi, fun h => (hI h).trans hi⟩,
    fun a => (hov a).trans (by omega), henv, fun q => (hq q).trans (by omega),
    fun p => (hst p).trans (by omega), fun h => (hin h).trans (by omega)⟩

/-- **The shape with companion bounds bounds the costed state.** A costed state of
`AsyncStT.ShapeC s R i P` is `AsyncStT.Bounded` with `T = T₀ + P + 2` for every `T₀`,
`tv = R + 2`, `tq = 3 * i + 4`, `cs = ci = 3 * i + 2` and `L = i`. -/
theorem AsyncStT.ShapeC.bounded {s : CStmt LL H K C} {R i P : ℕ} {sp : AsyncStT LL H K C}
    (hs : sp.ShapeC s R i P) (T₀ : ℕ) :
    sp.Bounded (T₀ + P + 2) (R + 2) (3 * i + 4) (3 * i + 2) (3 * i + 2) i := by
  obtain ⟨⟨_, hA, _⟩, hov, henv, hq, hst, hin⟩ := hs
  exact ⟨fun a => by have := hov a; omega, fun p a => by have := henv p a; omega,
    fun q => by have := hq q; omega, hst, hin, hA⟩

/-- The declared read prices of the event `e` are at most `P`: every price `o.cost x` of an
activation `activate o`; every other event declares no price. This is the import of the event
counted by the potential of `asyncSim.start_shapeC`. -/
def ConcEv.PriceLe (P : ℕ) : ConcEv LL H K → Prop
  | .ev (.inr (.activate o)) => ∀ x, o.cost x ≤ P
  | _ => True

/-- A bound on the declared read prices of an event holds for every larger bound. -/
theorem ConcEv.PriceLe.mono {P Q : ℕ} {e : ConcEv LL H K} (h : e.PriceLe P) (hPQ : P ≤ Q) :
    e.PriceLe Q := by
  rcases e with (_ | _ | _ | o) | _ | _ | _ | _
  all_goals first | trivial | exact fun x => (h x).trans hPQ

section Start

variable (w : PartyCorruption H K) (corrupt : H → Bool) (corruptCost : H → ℕ)
  (malicious : H → Bool) (maliciousCost : H → ℕ) (pc : Party H K → Bool)
  (pcCost : Party H K → ℕ) (untr : Label H → Bool) (untrCost : Label H → ℕ)
  (mal : Party H K → Bool) (malCost : Party H K → ℕ) [DecidableEq H] [DecidableEq K]
  (s : CStmt LL H K C) (ρ : Env LL) (ρCost : Var → ℕ)
  (hAppend : List (ConcOut LL H K C) → List (ConcOut LL H K C) → List (ConcOut LL H K C))
  (hAppendCost : List (ConcOut LL H K C) → List (ConcOut LL H K C) → ℕ)
  (evalCost : LL.Op → List LL.Val → ℕ) (choosesCost leaksCost : Party H K → ℕ)
  (pubCost : Label H → ℕ) (toBoolCost : LL.Val → ℕ)

/-- **The `start` step from a bounded state.** With the cost parameters at most `T`, an
operation at most `te` and appends at most `t`, the `start` step of the costed simulator on
any event, from a costed state of `AsyncStT.Bounded T tv tq cs ci L`, costs at most
`20 * (W + T + tv + tq + cs + ci + L) + 100`, where `W` is the step weight
`RStmt.stepW T te tq tv` of its residual. The bound of each step of a party, delivery and
look-ahead on the residual is its step weight, and the outputs of a step, which the selection
of `selOuts` filters, number at most the step weight (`RStmt.stepWith_outs_length_le`). -/
theorem asyncSim.start_stepTime_le {T te tq tv cs ci L t : ℕ} (hc : ∀ a, corruptCost a ≤ T)
    (hmal : ∀ a, maliciousCost a ≤ T) (hp : ∀ a, pcCost a ≤ T) (hu : ∀ a, untrCost a ≤ T)
    (hm : ∀ a, malCost a ≤ T) (hv : ∀ a, ρCost a ≤ tv) (ht : ∀ a b, hAppendCost a b ≤ t)
    (he : ∀ a b, evalCost a b ≤ te) (hch : ∀ a, choosesCost a ≤ T) (hl : ∀ a, leaksCost a ≤ T)
    (hpu : ∀ a, pubCost a ≤ T) (hb : ∀ a, toBoolCost a ≤ T) (sp : AsyncStT LL H K C)
    (hs : sp.Bounded T tv tq cs ci L) (e : ConcEv LL H K) :
    SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).startCost sp e,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).start sp e) ≤
      20 * (sp.1.1.1.stepW T te tq tv + T + tv + tq + cs + ci + L) + 100 := by
  refine le_trans (asyncSim.start.treeHat.timeBound_timed w corrupt corruptCost malicious
    maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost sp e evalCost
    choosesCost leaksCost pubCost toBoolCost hc hmal hp hu hm hv ht he hch hl hpu hb) ?_
  obtain ⟨⟨⟨tr, ⟨envs, envC⟩, ⟨inq, inqC⟩, adq, adqC⟩, ⟨ov, ovC⟩, focus, stuck, stuckC⟩, pend⟩ := sp
  obtain ⟨hov, henv, hadq, hst, hinq, hlen⟩ := hs
  dsimp only at *
  have hW : ∀ p a', RStmt.stepWith.timedCost w corrupt corruptCost pc pcCost untr untrCost ov
      (fun a ↦ 1 + ovC a) mal malCost true p a' tr (envs p).1
      (fun a ↦ 1 + envC p + (1 + (envs p).2 a)) (partyQ inq p) (rcvQ adq p)
      (fun a ↦ 2 + adqC (a, p)) evalCost choosesCost leaksCost pubCost toBoolCost ≤
        tr.stepW T te tq tv := fun p a' =>
    RStmt.stepWith_timedCost_le w corrupt corruptCost pc pcCost untr untrCost ov _ mal malCost
      evalCost choosesCost leaksCost pubCost toBoolCost hc hp hu hov hm he hch hl hpu hb true p a'
      tr _ _ _ _ _ (fun x => by have := henv p x; omega) (fun q => hadq (q, p))
  have hI := fun p => RStmt.injFrom_timedCost_le mal te tq malCost hm p tr tv
  have hR := fun p => RStmt.recvNext_timedCost_le T te tq p tr tv
  have hD := fun a b => RStmt.deliverTo_timedCost_le T te tq a b tr tv
  rcases e with (⟨h, v⟩ | ⟨h, v⟩ | v | o) | p | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, m⟩
  all_goals dsimp only
  · omega
  · omega
  · rcases focus with _ | r
    · dsimp only
      omega
    have h1 := hW r (some v)
    have h2 := henv r default
    rcases r with h | k <;> dsimp only
    · have := hinq h
      omega
    · omega
  · omega
  · have h1 := hW p none
    have h2 := henv p default
    have h3 := hI p
    have h4 := hR p
    have h5 := hst p
    have hO : ∀ c' o, CConf.step w corrupt pc untr ov mal p none
        { term := tr, envs := fun a ↦ (envs a).1, inq := inq, adq := adq } = some (c', o) →
        ∀ f : ConcOut LL H K C → Bool, List.filter.timedCost f (fun _ => 1) o ≤
          5 * tr.stepW T te tq tv + 1 := by
      intro c' o hco f
      simp only [CConf.step, CConf.stepWith] at hco
      split at hco
      · simp at hco
      obtain ⟨y, hy, hyo⟩ := Option.map_eq_some_iff.1 hco
      have := RStmt.stepWith_outs_length_le w corrupt pc untr ov mal T te tq true p none tr _ _ _ y
        hy tv
      have := List.filter.timedCost_le f (fun _ => 1) (k := 1) (fun _ => le_rfl) o
      cases hyo
      omega
    generalize RStmt.injFrom mal p tr = oq at *
    generalize hco : CConf.step w corrupt pc untr ov mal p none
      { term := tr, envs := fun a ↦ (envs a).1, inq := inq, adq := adq } = co at *
    rcases oq with _ | q <;> rcases co with _ | ⟨c', o⟩ <;> rcases p with h | k <;> dsimp only
    all_goals first
      | omega
      | (have := hinq h; omega)
      | (have := hadq (q, Party.host h); have := hinq h; omega)
      | (have := hadq (q, Party.ideal k); omega)
      | (generalize hFe : List.filter.timedCost _ (fun _ => 1) o = F
         have := hFe ▸ hO c' o rfl _
         first | omega | (have := hinq h; omega))
  · have := hD a b
    omega
  · have := hD a b
    omega
  · have := hlen (a, b)
    have := hadq (a, b)
    omega
/-- **The `start` step keeps the shape.** From a costed state of `AsyncStT.Shape s i`, every
state the `start` step of the costed simulator returns has `AsyncStT.Shape s (i + 1)`: steps
and deliveries do not raise the step weight of the residual, a step of a party and the pop of
an injected selection (`CConf.injSel`) do not lengthen a queue, and an input or an injection
appends one entry. -/
theorem asyncSim.start_shape (i : ℕ) (sp : AsyncStT LL H K C) (hs : sp.Shape s i)
    (e : ConcEv LL H K) :
    SPTree.Timed.AllRet (fun y => AsyncStT.Shape s (i + 1) y.1)
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).start sp e) := by
  obtain ⟨⟨⟨tr, ⟨envs, envC⟩, ⟨inq, inqC⟩, adq, adqC⟩, ⟨ov, ovC⟩, focus, stuck, stuckC⟩, pend⟩ := sp
  obtain ⟨hW, hA, hI⟩ := hs
  dsimp only at *
  have hU : AsyncStT.Shape s (i + 1)
      ((((tr, (envs, envC), (inq, inqC), adq, adqC), (ov, ovC), focus, stuck, stuckC), pend)) :=
    ⟨hW, fun ch => (hA ch).trans (by omega), fun h => (hI h).trans (by omega)⟩
  have hstep : ∀ r a c' o, CConf.step w corrupt pc untr ov mal r a
      { term := tr, envs := fun a ↦ (envs a).1, inq := inq, adq := adq } = some (c', o) →
      (∀ T te tq tv, c'.term.stepW T te tq tv ≤ s.stepW T te tq tv) ∧
        (∀ ch, (c'.adq ch).length ≤ i + 1) ∧ (∀ h, (c'.inq h).length ≤ i + 1) := by
    intro r a c' o hco
    obtain ⟨h1, h2, h3⟩ := CConf.stepWith_shape w corrupt pc untr ov mal true r a _ c' o hco
    exact ⟨fun T te tq tv => (h1 T te tq tv).trans (hW T te tq tv),
      fun ch => (h2 ch).trans ((hA ch).trans (by omega)),
      fun h => (h3 h).trans ((hI h).trans (by omega))⟩
  have hdel : ∀ a b t' m, tr.deliverTo a b = some (t', m) →
      ∀ T te tq tv, t'.stepW T te tq tv ≤ s.stepW T te tq tv := fun a b t' m hd T te tq tv =>
    (RStmt.stepW_deliverTo T te tq a b tr (t', m) hd tv).trans (hW T te tq tv)
  have hsel : ∀ r q m ms, CConf.injSel mal r
      { term := tr, envs := fun a ↦ (envs a).1, inq := inq, adq := adq } = some (q, m, ms) →
      ms.length ≤ i := by
    intro r q m ms h
    simp only [CConf.injSel] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (obtain ⟨rfl, rfl, rfl⟩ := h
         have := hA (q, r)
         simp_all only [List.length_cons]
         omega)
  simp only [asyncSim.timed, asyncSim.start.treeHat.timed]
  rcases e with (⟨h, v⟩ | ⟨h, v⟩ | v | o) | p | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, m⟩
  all_goals dsimp only
  all_goals simp only [SPTree.Timed.AllRet]
  all_goals repeat' split
  all_goals first
    | exact hU
    | exact hstep _ _ _ _ ‹_›
    | (refine ⟨?_, fun ch => ?_, fun h' => ?_⟩
       · first | exact hW | exact hdel _ _ _ _ ‹_›
       · dsimp only
         first
         | exact (hA ch).trans (by omega)
         | (rw [Function.update_apply]
            split
            · rename_i hc
              subst hc
              first
              | (have := hsel _ _ _ _ ‹_›; omega)
              | (simp only [List.length_append, List.length_singleton]; have := hA (a, b); omega)
            · have := hA ch; omega)
       · dsimp only
         first
         | exact (hI h').trans (by omega)
         | (rw [Function.update_apply]
            split
            · rename_i hc
              subst hc
              simp only [List.length_append, List.length_singleton]
              have := hI h'
              omega
            · have := hI h'; omega))

/-- **The steps on an answer keep the shape.** The `resume` and `finish` steps of the costed
simulator return the costed configuration of the state. -/
theorem asyncSim.answer_shape (i : ℕ) (sp : AsyncStT LL H K C) (hs : sp.Shape s i)
    (o : List (ConcOut LL H K C)) :
    SPTree.Timed.AllRet (fun y => AsyncStT.Shape s (i + 1) y.1)
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr
          untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
          pubCost toBoolCost).resume sp o) ∧
    SPTree.Timed.AllRet (fun y => AsyncStT.Shape s (i + 1) y.1)
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr
          untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
          pubCost toBoolCost).finish sp o) := by
  have hU : ∀ pend, AsyncStT.Shape s (i + 1) (sp.1, pend) :=
    fun _ => ⟨hs.1, fun ch => (hs.2.1 ch).trans (by omega), fun h => (hs.2.2 h).trans (by omega)⟩
  simp only [asyncSim.timed, asyncSim.resume.treeHat.timed, asyncSim.finish.treeHat.timed]
  constructor
  all_goals simp only [SPTree.Timed.AllRet]
  all_goals split <;> exact hU _

/-- The initial costed state has the shape `AsyncStT.Shape s 0`. -/
theorem asyncSim.init_shape :
    AsyncStT.Shape s 0 (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr
        untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
        pubCost toBoolCost).init := by
  refine ⟨fun T te tq tv => ?_, fun _ => ?_, fun _ => ?_⟩
  · simp [asyncSim.timed, RStmt.stepW_ofC]
  all_goals simp [asyncSim.timed]

/-- **The `start` step keeps the companion bounds.** From a costed state of
`AsyncStT.ShapeC s R i P`, on an event whose declared read prices are at most `P' ≥ P`, every
state the `start` step of the costed simulator returns has `AsyncStT.ShapeC s R (i + 1) P'`:
an input or an injection raises the companion of a queue by at most `3`, an activation sets the
companion of the override set to `1` plus its declared price, and a step of a party resets the
companions of the queues and environments to `0`. -/
theorem asyncSim.start_shapeC (R i P P' : ℕ) (sp : AsyncStT LL H K C) (hs : sp.ShapeC s R i P)
    (e : ConcEv LL H K) (hP : P ≤ P') (he : e.PriceLe P') :
    SPTree.Timed.AllRet (fun y => AsyncStT.ShapeC s R (i + 1) P' y.1)
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).start sp e) := by
  have hsh := asyncSim.start_shape w corrupt corruptCost malicious maliciousCost pc pcCost untr
    untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
    toBoolCost i sp hs.1 e
  refine SPTree.Timed.allRet_mono (fun y h => ⟨h.1, h.2⟩) _ (SPTree.Timed.allRet_and hsh ?_)
  obtain ⟨⟨⟨tr, ⟨envs, envC⟩, ⟨inq, inqC⟩, adq, adqC⟩, ⟨ov, ovC⟩, focus, stuck, stuckC⟩, pend⟩ := sp
  obtain ⟨-, hov, henv, hq, hst, hin⟩ := hs
  dsimp only at *
  simp only [asyncSim.timed, asyncSim.start.treeHat.timed]
  rcases e with (⟨h, v⟩ | ⟨h, v⟩ | v | o) | p | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, m⟩
  all_goals dsimp only
  all_goals simp only [SPTree.Timed.AllRet]
  all_goals repeat' split
  all_goals refine ⟨fun a => ?_, fun p a => ?_, fun q => ?_, fun p => ?_, fun h => ?_⟩
  all_goals try dsimp only
  all_goals first
    | omega
    | (have := hov a; omega)
    | (have := henv p a; omega)
    | (have := hq q; omega)
    | (have := hst p; omega)
    | (have := hin h; omega)
    | (split <;> first
        | omega
        | (have := hq q; omega)
        | (have := hst p; omega)
        | (have := hin h; omega))
    | (have := (he : ∀ x, o.cost x ≤ P') a
       simp only [CostedOv.read.timedCost]
       omega)

/-- **The steps on an answer keep the companion bounds.** The `resume` and `finish` steps of
the costed simulator return the costed configuration of the state. -/
theorem asyncSim.answer_shapeC (R i P : ℕ) (sp : AsyncStT LL H K C) (hs : sp.ShapeC s R i P)
    (o : List (ConcOut LL H K C)) :
    SPTree.Timed.AllRet (fun y => AsyncStT.ShapeC s R (i + 1) P y.1)
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr
          untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
          pubCost toBoolCost).resume sp o) ∧
    SPTree.Timed.AllRet (fun y => AsyncStT.ShapeC s R (i + 1) P y.1)
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr
          untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
          pubCost toBoolCost).finish sp o) := by
  have hU : ∀ pend, AsyncStT.ShapeC s R (i + 1) P (sp.1, pend) :=
    fun _ => hs.mono (by omega) le_rfl
  simp only [asyncSim.timed, asyncSim.resume.treeHat.timed, asyncSim.finish.treeHat.timed]
  constructor
  all_goals simp only [SPTree.Timed.AllRet]
  all_goals split <;> exact hU _

/-- The initial costed state has the companion bounds `AsyncStT.ShapeC s R 0 0` when the
look-ups in the initial environment cost at most `R`. -/
theorem asyncSim.init_shapeC {R : ℕ} (hR : ∀ a, ρCost a ≤ R) :
    AsyncStT.ShapeC s R 0 0 (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc
        pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost
        leaksCost pubCost toBoolCost).init := by
  refine ⟨asyncSim.init_shape w corrupt corruptCost malicious maliciousCost pc pcCost untr
    untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
    toBoolCost, fun _ => ?_, fun _ a => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  all_goals simp [asyncSim.timed]
  exact hR a

/-- **The `start` step from the companion bounds.** With the cost parameters at most `T₀`, an
operation at most `te`, appends at most `t` and the look-ups in the initial environment at most
`R`, the `start` step of the costed simulator on any event, from a costed state of
`AsyncStT.ShapeC s R i P`, costs at most `a + b * (i + P)` with
`a = 20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100` and
`b = 20 * (s.stepWT + 3 * s.stepWQ + 10)`: `AsyncStT.ShapeC.bounded` and
`asyncSim.start_stepTime_le`, with the step weight of `s` affine in `T` and `tq`
(`CStmt.stepW_add`). -/
theorem asyncSim.start_stepTime_le_shapeC {T₀ te R t i P : ℕ} (hc : ∀ a, corruptCost a ≤ T₀)
    (hmal : ∀ a, maliciousCost a ≤ T₀) (hp : ∀ a, pcCost a ≤ T₀) (hu : ∀ a, untrCost a ≤ T₀)
    (hm : ∀ a, malCost a ≤ T₀) (hv : ∀ a, ρCost a ≤ R) (ht : ∀ a b, hAppendCost a b ≤ t)
    (he : ∀ a b, evalCost a b ≤ te) (hch : ∀ a, choosesCost a ≤ T₀) (hl : ∀ a, leaksCost a ≤ T₀)
    (hpu : ∀ a, pubCost a ≤ T₀) (hb : ∀ a, toBoolCost a ≤ T₀) (sp : AsyncStT LL H K C)
    (hs : sp.ShapeC s R i P) (e : ConcEv LL H K) :
    SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).startCost sp e,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).start sp e) ≤
      20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100 +
        20 * (s.stepWT + 3 * s.stepWQ + 10) * (i + P) := by
  have hT : ∀ {x : ℕ}, x ≤ T₀ → x ≤ T₀ + P + 2 := fun h => by omega
  have h1 := asyncSim.start_stepTime_le w corrupt corruptCost malicious maliciousCost pc pcCost
    untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
    pubCost toBoolCost (fun a => hT (hc a)) (fun a => hT (hmal a)) (fun a => hT (hp a))
    (fun a => hT (hu a)) (fun a => hT (hm a)) (fun a => (hv a).trans (by omega)) ht he
    (fun a => hT (hch a)) (fun a => hT (hl a)) (fun a => hT (hpu a)) (fun a => hT (hb a)) sp
    (hs.bounded T₀) e
  have h2 := hs.1.1 (T₀ + P + 2) te (3 * i + 4) (R + 2)
  have h3 := CStmt.stepW_add (T₀ + 2) te 4 P (3 * i) s (R + 2)
  rw [show T₀ + 2 + P = T₀ + P + 2 by omega, show 4 + 3 * i = 3 * i + 4 by omega] at h3
  have h4 : s.stepWT * P ≤ s.stepWT * (i + P) := Nat.mul_le_mul_left _ (by omega)
  have h5 : s.stepWQ * (3 * i) ≤ 3 * (s.stepWQ * (i + P)) := by
    rw [show s.stepWQ * (3 * i) = 3 * (s.stepWQ * i) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h6 : 20 * (s.stepWT + 3 * s.stepWQ + 10) * (i + P) =
      20 * (s.stepWT * (i + P)) + 60 * (s.stepWQ * (i + P)) + 200 * (i + P) := by ring
  omega

/-- **The potential clause of the `start` step.** With the potential `Φ = i + P` of a costed
state of `AsyncStT.ShapeC s R i P` and the import `1 + q` of an event whose declared read
prices are at most `q`, the `start` step costs at most `a + b * (Φ + 1 + q)` with the constants
`a`, `b` of `asyncSim.start_stepTime_le_shapeC`, and every state it returns has the companion
bounds with a potential at most `Φ + 1 + q`: the clause `start` of
`MultiHybrid.Timed.PotentialBound` with `h = 0`. -/
theorem asyncSim.start_potential {T₀ te R t i P : ℕ} (hc : ∀ a, corruptCost a ≤ T₀)
    (hmal : ∀ a, maliciousCost a ≤ T₀) (hp : ∀ a, pcCost a ≤ T₀) (hu : ∀ a, untrCost a ≤ T₀)
    (hm : ∀ a, malCost a ≤ T₀) (hv : ∀ a, ρCost a ≤ R) (ht : ∀ a b, hAppendCost a b ≤ t)
    (he : ∀ a b, evalCost a b ≤ te) (hch : ∀ a, choosesCost a ≤ T₀) (hl : ∀ a, leaksCost a ≤ T₀)
    (hpu : ∀ a, pubCost a ≤ T₀) (hb : ∀ a, toBoolCost a ≤ T₀) (sp : AsyncStT LL H K C)
    (hs : sp.ShapeC s R i P) (e : ConcEv LL H K) (q : ℕ) (hq : e.PriceLe q) :
    SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).startCost sp e,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).start sp e) ≤
      20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100 +
        20 * (s.stepWT + 3 * s.stepWQ + 10) * (i + P + (1 + q)) ∧
    SPTree.Timed.AllRet (fun y => ∃ i' P', AsyncStT.ShapeC s R i' P' y.1 ∧
        i' + P' ≤ i + P + (1 + q))
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).start sp e) := by
  refine ⟨(asyncSim.start_stepTime_le_shapeC w corrupt corruptCost malicious maliciousCost pc
    pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
    pubCost toBoolCost hc hmal hp hu hm hv ht he hch hl hpu hb sp hs e).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _), ?_⟩
  exact SPTree.Timed.allRet_mono (fun y h => ⟨i + 1, max P q, h, by omega⟩) _
    (asyncSim.start_shapeC w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost
      mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost toBoolCost
      R i P (max P q) sp hs e (le_max_left _ _) (hq.mono (le_max_right _ _)))

/-- **The potential clauses of the steps on an answer.** With the potential `Φ = i + P` of a
costed state of `AsyncStT.ShapeC s R i P` and the import `1 + o.length` of the answer `o`, the
`resume` and `finish` steps cost at most `(t + 5) + (tp + tm + 15) * (Φ + 1 + o.length)`, and every
state they return has the companion bounds with a potential at most `Φ + 1 + o.length`. -/
theorem asyncSim.answer_potential {tc tmal tp tu tm tv t R i P : ℕ}
    (hc : ∀ a, corruptCost a ≤ tc) (hmal : ∀ a, maliciousCost a ≤ tmal) (hp : ∀ a, pcCost a ≤ tp)
    (hu : ∀ a, untrCost a ≤ tu) (hm : ∀ a, malCost a ≤ tm) (hv : ∀ a, ρCost a ≤ tv)
    (ht : ∀ a b, hAppendCost a b ≤ t) (sp : AsyncStT LL H K C) (hs : sp.ShapeC s R i P)
    (o : List (ConcOut LL H K C)) :
    (SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).resumeCost sp o,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).resume sp o) ≤ t + 5 + (tp + tm + 15) * (i + P + (1 + o.length)) ∧
      SPTree.Timed.AllRet (fun y => ∃ i' P', AsyncStT.ShapeC s R i' P' y.1 ∧
          i' + P' ≤ i + P + (1 + o.length))
        ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).resume sp o)) ∧
    (SPTree.Timed.stepTime
      ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).finishCost sp o,
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).finish sp o) ≤ t + 5 + (tp + tm + 15) * (i + P + (1 + o.length)) ∧
      SPTree.Timed.AllRet (fun y => ∃ i' P', AsyncStT.ShapeC s R i' P' y.1 ∧
          i' + P' ≤ i + P + (1 + o.length))
        ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).finish sp o)) := by
  have hL : (tp + tm + 11 + 4) * o.length ≤ (tp + tm + 15) * (i + P + (1 + o.length)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hA := asyncSim.answer_shapeC w corrupt corruptCost malicious maliciousCost pc pcCost untr
    untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
    toBoolCost R i P sp hs o
  have hW : ∀ y : AsyncStT LL H K C × (IEv LL H K ⊕ List (ConcOut LL H K C)),
      AsyncStT.ShapeC s R (i + 1) P y.1 → ∃ i' P', AsyncStT.ShapeC s R i' P' y.1 ∧
        i' + P' ≤ i + P + (1 + o.length) := fun y h => ⟨i + 1, P, h, by omega⟩
  refine ⟨⟨(asyncSim.resume_stepTime_le w corrupt corruptCost malicious maliciousCost pc pcCost
    untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
    pubCost toBoolCost hc hmal hp hu hm hv ht sp o).trans (by omega),
    SPTree.Timed.allRet_mono hW _ hA.1⟩, ⟨(asyncSim.finish_stepTime_le w corrupt corruptCost
    malicious maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost
    evalCost choosesCost leaksCost pubCost toBoolCost hc hmal hp hu hm hv ht sp o).trans
    (by omega), SPTree.Timed.allRet_mono (fun y h => ⟨i + 1, P, h, by omega⟩) _ hA.2⟩⟩

end Start

end CatCrypt.SecureSynthesis
