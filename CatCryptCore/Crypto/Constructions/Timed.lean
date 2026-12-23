/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.CTRINDCPATimed
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
public import CatCryptCore.Crypto.FiatShamirROM.Timed
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic

/-!
# Costed forms of the oracle-tree combinators of the block-cipher constructions

Costed forms in the binder convention of `CatCryptCore.Tactics.DeriveTimed` (a costed form
`R.timed` and its erasure theorem `R.erase_timed`), each with a time bound:

* `OracleAdv.subst`, the substitution of programs for queries, a simulation with the
  one-point state: derived by `derive_timed`;
* `CTRINDCPA.liftAdv`, the relabelling of queries and answers: derived by `derive_timed`
  from its recursion over the adversary.

## Cost model

The registered costs of `CatCryptCore.Crypto.OracleAdversaryTimed`: one unit per `rand` and
per `query` node. A function argument into oracle trees comes with its cost companion, the
cost of computing the tree from its argument, as in the binder convention; a call of it costs
one more. The costed form of `liftAdv` charges the case analysis on each node of the adversary
and prices the read-back of an answer through `Option.map Prod.fst` from its code.

## Main definitions

* `OracleAdv.subst.timed`, `CTRINDCPA.liftAdv.timed`

## Main results

* `subst.erase_timed`, `liftAdv.erase_timed` — erasure
* `subst.timeBound_timed` — time `T + q * (t + 1)` for programs of time `t`
* `subst.timeBound_timed_of_isQueryBoundBy` — time `T + n` for programs of time `t d`, with
  the weights `t d + 1` of the queries summing to at most `n`
* `liftAdv.timeBound_timed` — time `6 * T + 1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

/-! ## Substitution -/

namespace OracleAdv

derive_timed subst

/-- An adversary of time `T` with at most `q` queries, each replaced by a program of time at
most `t` (its cost included), gives time at most `T + q * (t + 1)`: the call of the program
costs one unit. -/
theorem subst.timeBound_timed {D D₀ R R₀ α : Type} {impl : D → Timed D₀ R₀ R}
    {implCost : D → ℕ} {t : ℕ} (himpl : ∀ d, Timed.StepTimeBound (implCost d, impl d) t)
    {A : Timed D R α} {T q : ℕ} (hA : A.TimeBound T) (hq : A.erase.IsQueryBound q) :
    Timed.StepTimeBound (subst.timed impl implCost A) (T + q * (t + 1)) := by
  have hs := Timed.timeBound_simulate
    (fun (_ : Unit) d => Timed.delay (1 + implCost d)
      ((impl d).bind fun r => (0, Timed.ret (r, ()))))
    (t := t + 1) (fun _ d => by
      have h := himpl d
      have hb := Timed.timeBound_bind (n := 0)
        (f := fun r => (0, Timed.ret (r, ()))) h.2 fun _ => ⟨le_rfl, trivial⟩
      exact (Timed.stepTimeBound_delay (c := 1 + implCost d) hb).mono
        (by have := h.1; omega)) hA hq ()
  have h := Timed.stepTimeBound_delay (c := (Timed.simulate
      (fun (_ : Unit) d => Timed.delay (1 + implCost d)
        ((impl d).bind fun r => (0, Timed.ret (r, ())))) A ()).1)
    (Timed.timeBound_bind (n := 0) (f := fun x => (0, Timed.ret x.1)) hs.2
      fun _ => ⟨le_rfl, trivial⟩)
  exact h.mono (by have := hs.1; omega)

/-- **Substitution time with a cost per query.** If the program answering `d` has time at
most `t d` (its cost included), and the weights `t d + 1` of the queries of an adversary of
time `T` sum to at most `n` on every path, then the substituted adversary has time at most
`T + n`: the call of the program costs one unit. -/
theorem subst.timeBound_timed_of_isQueryBoundBy {D D₀ R R₀ α : Type}
    {impl : D → Timed D₀ R₀ R} {implCost : D → ℕ} {t : D → ℕ}
    (himpl : ∀ d, Timed.StepTimeBound (implCost d, impl d) (t d)) {A : Timed D R α}
    {T n : ℕ} (hA : A.TimeBound T) (hq : A.erase.IsQueryBoundBy (fun d => t d + 1) n) :
    Timed.StepTimeBound (subst.timed impl implCost A) (T + n) := by
  have hs := Timed.timeBound_simulate_of_isQueryBoundBy
    (fun (_ : Unit) d => Timed.delay (1 + implCost d)
      ((impl d).bind fun r => (0, Timed.ret (r, ()))))
    (fun d => t d + 1) (fun _ d => by
      have h := himpl d
      have hb := Timed.timeBound_bind (n := 0)
        (f := fun r => (0, Timed.ret (r, ()))) h.2 fun _ => ⟨le_rfl, trivial⟩
      exact (Timed.stepTimeBound_delay (c := 1 + implCost d) hb).mono
        (by have := h.1; omega)) hA hq ()
  have h := Timed.stepTimeBound_delay (c := (Timed.simulate
      (fun (_ : Unit) d => Timed.delay (1 + implCost d)
        ((impl d).bind fun r => (0, Timed.ret (r, ())))) A ()).1)
    (Timed.timeBound_bind (n := 0) (f := fun x => (0, Timed.ret x.1)) hs.2
      fun _ => ⟨le_rfl, trivial⟩)
  exact h.mono (by have := hs.1; omega)

end OracleAdv

/-! ## The nonce-based CTR lift -/

namespace Constructions.CTRINDCPA

/-- `liftAdv` asks each query `(n, M)` as `(n, (), M)` and drops the tag of each answer. -/
theorem liftAdv_eq_mapQueryAnswer {N B α : Type}
    (A : OracleAdv (N × List B) (Option (List B)) α) :
    liftAdv A = A.mapQueryAnswer (fun d => (d.1, (), d.2)) (Option.map Prod.fst) := by
  induction A with
  | ret a => rfl
  | rand p k ih => simp only [liftAdv, OracleAdv.mapQueryAnswer, ih]
  | query d k ih => simp only [liftAdv, OracleAdv.mapQueryAnswer, ih]

derive_timed liftAdv

/-- An adversary of time `T` gives a lift of time at most `6 * T + 1`: the derived costed form
charges, at each node of the adversary, the case analysis on the node and, at a query, the
read-back of the answer through `Option.map Prod.fst`. -/
theorem liftAdv.timeBound_timed {N B α : Type}
    {A : OracleAdv.Timed (N × List B) (Option (List B)) α} {T : ℕ} (hA : A.TimeBound T) :
    OracleAdv.Timed.StepTimeBound (liftAdv.timed A) (6 * T + 1) := by
  have key : ∀ x, 6 + x ≤ (1 + 5) * (1 + x) := fun x => by omega
  have h := OracleAdv.Timed.timeBound_fold (h := 5) (r := 1)
    (fun A (_ : Unit) => liftAdv.timed A) ?_ ?_ ?_ hA ()
  · exact h
  · intro a s
    exact ⟨by simp only [liftAdv.timed]; omega, trivial⟩
  · intro γ p c k s M hM0 hM hk
    rw [liftAdv.timed]
    simp only [OracleAdv.Timed.StepTimeBound, OracleAdv.Timed.TimeBound]
    refine ⟨by omega, by omega, fun b => ?_⟩
    have h1 := hM b
    have h2 := hk b ()
    have h4 := key (c b)
    exact ⟨by have := h2.1; omega, h2.2.mono (by omega)⟩
  · intro d c k s M hM0 hM hk
    rw [liftAdv.timed]
    simp only [OracleAdv.Timed.StepTimeBound, OracleAdv.Timed.TimeBound]
    refine ⟨by omega, by omega, fun b => ?_⟩
    have h1 := hM (Option.map Prod.fst b)
    have h2 := hk (Option.map Prod.fst b) ()
    have h4 := key (c (Option.map Prod.fst b))
    exact ⟨by have := h2.1; omega, h2.2.mono (by omega)⟩

end Constructions.CTRINDCPA

end CatCrypt.Crypto
