/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleGameUpToBad
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# The averaging lemma for eager tables

An oracle whose state has a slot per element of `ι`, each unset or holding a value of `X`, draws
the value of slot `j` uniformly at the first call that triggers `j`. CryptoVerif's replicated
groups draw such a value `x[i]` at the first call of instance `i`; the left sides of its
equivalences (`remove_invf`, `ow`) draw the table `x[0..n)` at once. This module proves that the
two agree: from a state where the slots of a list `js` without repetition are unset, the output
of a run is the output of the run from the state with the slots of `js` set to the entries of a
table drawn uniformly before the run (`OracleAdv.run_map_fst_eq_bind_run_setTab`), and for every
slot of a finite `ι` from a uniform table of `ι → X`
(`OracleAdv.run_map_fst_eq_bind_run_setTab_univ`).

The hypotheses are those of the rule for a single key
(`OracleAdv.run_map_fst_eq_bind_run_set_of_trigger`) at each slot: a triggering call from a
state where the slot is unset draws the value and continues from the set state, the other calls
commute with setting the slot and leave it unset; and setting two different slots commutes and
leaves the other slots as they were. The proof applies the single-key rule slot by slot and
splits the uniform table at the slot drawn (`PMF.uniformFintype_pi_eq_bind_update`).

## Main results

* `PMF.uniformFintype_pi_eq_bind_update` — a uniform table is a uniform table updated at a slot
  by a uniform value.
* `PMF.uniformFintype_pi_bind_eval` — averaging over a uniform table a function that reads the
  table at a slot only through its first argument.
* `OracleAdv.setTab`, `OracleAdv.setTab_update`, `OracleAdv.setTab_set` — the state with the
  slots of a list set to the entries of a table.
* `OracleAdv.run_map_fst_eq_bind_run_setTab`, `OracleAdv.run_map_fst_eq_bind_run_setTab_univ` —
  the averaging lemma: slots drawn lazily at their triggering calls and a table drawn eagerly.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace PMF

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- **A uniform table, split at a slot.** The uniform distribution on `ι → X` is a uniform value
`x` written at the slot `j` of an independent uniform table. -/
theorem uniformFintype_pi_eq_bind_update (j : ι) :
    PMF.uniformFintype (ι → X) =
      (PMF.uniformFintype X).bind fun x =>
        (PMF.uniformFintype (ι → X)).map fun t => Function.update t j x := by
  let e := Equiv.piSplitAt j fun _ : ι => X
  have hU : PMF.uniformFintype (ι → X) =
      (PMF.uniformFintype (X × ({i // i ≠ j} → X))).map e.symm :=
    (uniformFintype_map_equiv e.symm).symm
  have hupd : ∀ (x : X) (p : X × ({i // i ≠ j} → X)),
      Function.update (e.symm p) j x = e.symm (x, p.2) := by
    intro x p
    funext i
    by_cases h : i = j
    · subst h
      simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, h]
  conv_lhs => rw [hU, uniform_prod_eq_bind, PMF.map_bind]
  refine PMF.bind_congr_support _ _ _ fun x _ => ?_
  rw [hU, PMF.map_comp, uniform_prod_eq_bind]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hupd, PMF.bind_const]

/-- **Averaging over a uniform table at a slot.** When `G x t` does not read the table `t` at the
slot `j`, drawing a uniform table `t` and reading its entry at `j` as `x` is drawing `x` and the
table independently. -/
theorem uniformFintype_pi_bind_eval {β : Type} (j : ι) (G : X → (ι → X) → PMF β)
    (hG : ∀ x t y, G x (Function.update t j y) = G x t) :
    (PMF.uniformFintype (ι → X)).bind (fun t => G (t j) t) =
      (PMF.uniformFintype X).bind fun x => (PMF.uniformFintype (ι → X)).bind (G x) := by
  conv_lhs => rw [uniformFintype_pi_eq_bind_update j, PMF.bind_bind]
  refine PMF.bind_congr_support _ _ _ fun x _ => ?_
  simp only [PMF.bind_map, Function.comp_def, Function.update_self, hG]

end PMF

namespace CatCrypt.Crypto.OracleAdv

section Table

variable {σ D R α X ι : Type} [DecidableEq ι]

/-- The state `s` with the slots of `js` set by `set` to the entries of the table `t`. -/
def setTab (set : ι → X → σ → σ) (js : List ι) (t : ι → X) (s : σ) : σ :=
  js.foldr (fun j s => set j (t j) s) s

/-- Setting the slots of `js` reads the table at the slots of `js` only. -/
theorem setTab_update (set : ι → X → σ → σ) (j : ι) (y : X) :
    ∀ (js : List ι), j ∉ js → ∀ (t : ι → X) (s : σ),
      setTab set js (Function.update t j y) s = setTab set js t s
  | [], _, _, _ => rfl
  | j' :: js, hj, t, s => by
    simp only [List.mem_cons, not_or] at hj
    change set j' (Function.update t j y j') (setTab set js (Function.update t j y) s) =
      set j' (t j') (setTab set js t s)
    rw [Function.update_of_ne (Ne.symm hj.1)]
    exact congrArg _ (setTab_update set j y js hj.2 t s)

omit [DecidableEq ι] in
/-- Setting a slot outside `js` commutes with setting the slots of `js`. -/
theorem setTab_set (set : ι → X → σ → σ)
    (hcomm : ∀ j j' x x' s, j ≠ j' → set j x (set j' x' s) = set j' x' (set j x s))
    (j : ι) (x : X) :
    ∀ (js : List ι), j ∉ js → ∀ (t : ι → X) (s : σ),
      setTab set js t (set j x s) = set j x (setTab set js t s)
  | [], _, _, _ => rfl
  | j' :: js, hj, t, s => by
    simp only [List.mem_cons, not_or] at hj
    change set j' (t j') (setTab set js t (set j x s)) = set j x (set j' (t j') (setTab set js t s))
    rw [setTab_set set hcomm j x js hj.2 t s, hcomm j j' x (t j') _ hj.1]

variable [Fintype X] [Nonempty X]

/-- **The averaging lemma for eager tables.** Let the oracle `O` draw the value of a slot `j`
uniformly at the calls triggering `j` (`c j`) from a state where `j` is unset and continue as from
the state with `j` set, and let the other calls from such a state commute with setting `j` and
leave `j` unset; let setting two different slots commute and leave the other slots. From a state
where the slots of `js`, without repetition, are unset, the output of a run against `O` is the
output of the run from the state with the slots of `js` set to the entries of a uniform table
drawn before the run. -/
theorem run_map_fst_eq_bind_run_setTab [Fintype ι] (O : σ → D → PMF (R × σ))
    (get : σ → ι → Option X) (set : ι → X → σ → σ) (c : ι → σ → D → Prop)
    (hget : ∀ j j' x s, j' ≠ j → get (set j x s) j' = get s j')
    (hcomm : ∀ j j' x x' s, j ≠ j' → set j x (set j' x' s) = set j' x' (set j x s))
    (hc : ∀ j s d, get s j = none → c j s d →
      O s d = (PMF.uniformFintype X).bind fun x => O (set j x s) d)
    (hnc : ∀ j x s d, get s j = none → ¬ c j s d →
      O (set j x s) d = (O s d).map (Prod.map id (set j x)))
    (hP : ∀ j s d, get s j = none → ¬ c j s d → ∀ y ∈ (O s d).support, get y.2 j = none)
    (A : OracleAdv D R α) :
    ∀ (js : List ι), js.Nodup → ∀ s, (∀ j ∈ js, get s j = none) →
      (OracleAdv.run O A s).map Prod.fst =
        (PMF.uniformFintype (ι → X)).bind fun t =>
          (OracleAdv.run O A (setTab set js t s)).map Prod.fst
  | [], _, s, _ => by
    simp only [setTab, List.foldr_nil, PMF.bind_const]
  | j :: js, hnd, s, hs => by
    rw [List.nodup_cons] at hnd
    have hj : get s j = none := hs j List.mem_cons_self
    rw [run_map_fst_eq_bind_run_set_of_trigger (PMF.uniformFintype X) O (set j)
      (fun s => get s j = none) (c j) (hc j) (hnc j) (hP j) A s hj]
    have hrest : ∀ x : X, ∀ j' ∈ js, get (set j x s) j' = none := by
      intro x j' hj'
      rw [hget j j' x s (fun h => hnd.1 (h ▸ hj'))]
      exact hs j' (List.mem_cons_of_mem _ hj')
    simp only [fun x => run_map_fst_eq_bind_run_setTab O get set c hget hcomm hc hnc hP A js
      hnd.2 (set j x s) (hrest x), setTab_set set hcomm j _ js hnd.1]
    simp only [setTab, List.foldr_cons]
    exact (PMF.uniformFintype_pi_bind_eval j
      (fun x t => (OracleAdv.run O A (set j x (setTab set js t s))).map Prod.fst)
      (fun x t y => by rw [setTab_update set j y js hnd.1 t s])).symm

/-- **The averaging lemma for eager tables at every slot.** The form of
`run_map_fst_eq_bind_run_setTab` for all the slots of a finite type, unset in the start state:
the slots drawn lazily at their triggering calls give the outputs of the run from the state with
every slot set to the entry of a uniform table of `ι → X` drawn before the run. -/
theorem run_map_fst_eq_bind_run_setTab_univ [Fintype ι] (O : σ → D → PMF (R × σ))
    (get : σ → ι → Option X) (set : ι → X → σ → σ) (c : ι → σ → D → Prop)
    (hget : ∀ j j' x s, j' ≠ j → get (set j x s) j' = get s j')
    (hcomm : ∀ j j' x x' s, j ≠ j' → set j x (set j' x' s) = set j' x' (set j x s))
    (hc : ∀ j s d, get s j = none → c j s d →
      O s d = (PMF.uniformFintype X).bind fun x => O (set j x s) d)
    (hnc : ∀ j x s d, get s j = none → ¬ c j s d →
      O (set j x s) d = (O s d).map (Prod.map id (set j x)))
    (hP : ∀ j s d, get s j = none → ¬ c j s d → ∀ y ∈ (O s d).support, get y.2 j = none)
    (A : OracleAdv D R α) (s : σ) (hs : ∀ j, get s j = none) :
    (OracleAdv.run O A s).map Prod.fst =
      (PMF.uniformFintype (ι → X)).bind fun t =>
        (OracleAdv.run O A (setTab set (Finset.univ : Finset ι).toList t s)).map Prod.fst :=
  run_map_fst_eq_bind_run_setTab O get set c hget hcomm hc hnc hP A _
    (Finset.nodup_toList _) s fun j _ => hs j

end Table

end CatCrypt.Crypto.OracleAdv
