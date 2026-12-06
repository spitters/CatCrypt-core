/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCIndexed

/-!
# Indexed copies of a reactive system for an arbitrary index type

The copies `Sys.indexed` of a system over an index type `ι` are named by the rank of their
first activation: the relabelling `MultiHybrid.rank` sends the event `(i, e)` to `(k, e)`,
where `i` is the `k`-th index to be activated. An environment with `r` rounds activates ranks
below `r` only, so the bound of the realization is a sum over the ranks `k < r` (compare
`Realizes.sessions_rounds`), and `ι` need not be finite.

## Main definitions

* `MultiHybrid.rank`, `Sys.rankMix`: the relabelling by rank of first activation and the hybrid
  worlds over the ranks.

## Main results

* `loop_map_rounds`, `view_eq_of_stepMap_rounds`: a state map that commutes with the steps on
  an invariant indexed by the number of rounds left commutes with runs.
* `realizes_rankMix_zero`, `adv_rankMix_rounds`: the two ends of the hybrid over the ranks.
* `realizes_indexed_rounds`, `realizes_indexed_rounds_uniform`, `RealizesSim.indexed_rounds`:
  indexed copies for an arbitrary index type.
* `flagSys_indexed_not_zero`: copies of distinguishable systems are distinguishable.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Relational
open MultiHybrid
open scoped ENNReal

/-! ## Runs on an invariant indexed by the rounds left -/

section Rounds

variable {τ υ ζ E O : Type}

/-- A state map that commutes with single steps from the states of `Inv (n + 1)`, where a step
from a state of `Inv (n + 1)` reaches states of `Inv n` only, commutes with runs of `n` rounds
from the states of `Inv n`. -/
theorem loop_map_rounds (S : Sys τ E O) (S' : Sys υ E O) (f : τ → υ) (Z : Strat ζ E O)
    (Inv : ℕ → τ → Prop)
    (hpres : ∀ n t e, Inv (n + 1) t → ∃ (α : Type) (c : SPComp α) (g : α → τ × O),
      S.step t e = SPComp.bind c (fun a => SPComp.pure (g a)) ∧ ∀ a, Inv n (g a).1)
    (hstep : ∀ n t e, Inv (n + 1) t →
      SPComp.map (fun p => (f p.1, p.2)) (S.step t e) = S'.step (f t) e) :
    ∀ n (c : ζ × τ × Bool), Inv n c.2.1 →
      SPComp.map (fun c => (c.1, f c.2.1, c.2.2)) (loop S (fun _ => false) Z n c) =
        loop S' (fun _ => false) Z n (c.1, f c.2.1, c.2.2) := by
  intro n
  induction n with
  | zero => intro c _; simp [loop, SPComp.map]
  | succ n ih =>
    intro c hc
    simp only [loop, SPComp.map, SPComp.bind_assoc] at ih ⊢
    congr 1; funext a
    rw [← hstep n _ a.2 hc]
    obtain ⟨α, cc, g, hcc, hg⟩ := hpres n c.2.1 a.2 hc
    rw [hcc]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext x; congr 1; funext z
    exact ih _ (hg x)

/-- Two systems related by a state map `f` have the same view for the environment `Z` when
`f` sends the initial state to the initial state and commutes with single steps on an invariant
indexed by the number of rounds left, which holds initially at the number of rounds of `Z`. -/
theorem view_eq_of_stepMap_rounds (S : Sys τ E O) (S' : Sys υ E O) (f : τ → υ) (Z : Strat ζ E O)
    (Inv : ℕ → τ → Prop) (hInv : Inv Z.rounds S.init) (hinit : f S.init = S'.init)
    (hpres : ∀ n t e, Inv (n + 1) t → ∃ (α : Type) (c : SPComp α) (g : α → τ × O),
      S.step t e = SPComp.bind c (fun a => SPComp.pure (g a)) ∧ ∀ a, Inv n (g a).1)
    (hstep : ∀ n t e, Inv (n + 1) t →
      SPComp.map (fun p => (f p.1, p.2)) (S.step t e) = S'.step (f t) e) :
    view S Z = view S' Z := by
  unfold view run
  have h := loop_map_rounds S S' f Z Inv hpres hstep Z.rounds (Z.init, S.init, false) hInv
  have h2 : SPComp.map Prod.fst (loop S (fun _ => false) Z Z.rounds (Z.init, S.init, false)) =
      SPComp.map Prod.fst (SPComp.map (fun c => (c.1, f c.2.1, c.2.2))
        (loop S (fun _ => false) Z Z.rounds (Z.init, S.init, false))) := by
    simp [SPComp.map, SPComp.bind_assoc]
  rw [h2, h, hinit]

end Rounds

/-! ## Indexed copies for an arbitrary index type -/

section Rank

variable {ι τ τ' E O : Type} [DecidableEq ι]

/-- The relabelling by rank of first activation: the state is the list of the indices
activated so far, in the order of their first activation, and the event `(i, e)` becomes
`(k, e)` for `k` the position of `i` in that list, at its end when `i` is new. -/
noncomputable def MultiHybrid.rank (ι E O : Type) [DecidableEq ι] :
    MultiHybrid (List ι) (ι × E) O (ℕ × E) O where
  init := []
  fuel := 0
  start l e := SPComp.pure (if e.1 ∈ l then l else l ++ [e.1], .inl (l.idxOf e.1, e.2))
  resume l o := SPComp.pure (l, .inr o)
  finish l o := SPComp.pure (l, o)
  start_noFail _ _ := SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The hybrid world `n` over the ranks: the copies of rank below `n` run `X'`, the others run
`X`. -/
noncomputable def Sys.rankMix (ι : Type) [DecidableEq ι] (X' : Sys τ' E O) (X : Sys τ E O)
    (n : ℕ) : Sys (List ι × ((ℕ → τ') × (ℕ → τ))) (ι × E) O :=
  (MultiHybrid.rank ι E O).withSub (Sys.indexedMix (ι := ℕ) X' X (fun i : ℕ => i < n))

omit [DecidableEq ι] in
/-- A mixed family of systems idle at `g` is idle at every `(i, g)`. -/
theorem Sys.indexedMix_idleAt {κ : Type} [DecidableEq κ] {X' : Sys τ' E O} {X : Sys τ E O}
    (P : κ → Prop) [DecidablePred P] {g : E} {oX oX' : O} (hX : IdleAt X g oX)
    (hX' : IdleAt X' g oX') (i : κ) :
    IdleAt (Sys.indexedMix X' X P) (i, g) (if P i then oX' else oX) := by
  have hX : ∀ t, X.step t g = SPComp.pure (t, oX) := hX
  have hX' : ∀ t, X'.step t g = SPComp.pure (t, oX') := hX'
  intro s
  by_cases h : P i <;> simp [Sys.indexedMix, h, hX, hX', SPComp.map, SPComp.pure_bind]

/-- **One step of the hybrid over the ranks.** If `X` realizes `X'` with bound `b`, both idle
at `idle`, then the world `n` realizes the world `n + 1` with bound `b` at the environment
reduced through the relabelling and through the context of the copy of rank `n`. -/
theorem realizes_rankMix_hop {X' : Sys τ' E O} {X : Sys τ E O}
    (hX' : ∀ t e, SPComp.NoFail (X'.step t e)) (hX : ∀ t e, SPComp.NoFail (X.step t e))
    (idle : E) {oX oX' : O} (hXi : IdleAt X idle oX) (hX'i : IdleAt X' idle oX')
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (h : Realizes X X' b) (n : ℕ) :
    Realizes (Sys.rankMix ι X' X n) (Sys.rankMix ι X' X (n + 1))
      (fun ζ Z => b (RState ((ℕ → τ') × (ℕ → τ)) (RState (List ι) ζ (ℕ × E) O) E O)
        ((indexedCtx X' X (fun i : ℕ => i < n) hX' hX n).reduceEnv idle
          ((MultiHybrid.rank ι E O).reduceEnv (0, idle) Z))) := by
  have hop := realizes_indexedMix_hop hX' hX (fun i : ℕ => i < n) (fun i : ℕ => i < n + 1) n
    (by simp) (by simp) (fun i hi => by omega) idle hXi hX'i h
  intro ζ Z
  have ha := MultiHybrid.adv_withSub (MultiHybrid.rank ι E O) (0, idle) _ _
    (Sys.indexedMix X' X (fun i : ℕ => i < n)) (Sys.indexedMix X' X (fun i : ℕ => i < n + 1))
    (Sys.indexedMix_idleAt _ hXi hX'i 0) (Sys.indexedMix_idleAt _ hXi hX'i 0) Z
  unfold adv at ha
  unfold Sys.rankMix
  change Env.gap _ _ Z ≤ _
  rw [ha]
  exact hop _ _

/-- The values of a family on the ranks, after an update at the rank of `i` and the activation
of `i`, are the values on the ranks before, updated at `i`, when the family is constant from
the number of activated indices on. -/
theorem update_idxOf_activate {α : Type} (l : List ι) (i : ι) (g : ℕ → α) (d x : α)
    (hg : ∀ k, l.length ≤ k → g k = d) :
    (fun j => Function.update g (l.idxOf i) x ((if i ∈ l then l else l ++ [i]).idxOf j)) =
      Function.update (fun j => g (l.idxOf j)) i x := by
  funext j
  by_cases hi : i ∈ l <;> by_cases hj : j = i <;> by_cases hjl : j ∈ l <;>
    grind [Function.update_apply, List.idxOf_append_of_mem, List.idxOf_append_of_notMem,
      List.idxOf_lt_length_iff, List.idxOf_inj]

/-- A step of the relabelled mixed family on a rank that runs `X`. -/
theorem rank_withSub_indexedMix_step_real (X' : Sys τ' E O) (X : Sys τ E O) (P : ℕ → Prop)
    [DecidablePred P] (l : List ι) (s : (ℕ → τ') × (ℕ → τ)) (i : ι) (e : E)
    (hP : ¬ P (l.idxOf i)) :
    ((MultiHybrid.rank ι E O).withSub (Sys.indexedMix X' X P)).step (l, s) (i, e) =
      SPComp.bind (X.step (s.2 (l.idxOf i)) e) fun q => SPComp.pure
        ((if i ∈ l then l else l ++ [i], (s.1, Function.update s.2 (l.idxOf i) q.1)), q.2) := by
  rw [withSub_step_of_fuel_eq_zero _ _ rfl]
  simp [MultiHybrid.rank, Sys.indexedMix, hP, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- A step of the relabelled mixed family on a rank that runs `X'`. -/
theorem rank_withSub_indexedMix_step_ideal (X' : Sys τ' E O) (X : Sys τ E O) (P : ℕ → Prop)
    [DecidablePred P] (l : List ι) (s : (ℕ → τ') × (ℕ → τ)) (i : ι) (e : E)
    (hP : P (l.idxOf i)) :
    ((MultiHybrid.rank ι E O).withSub (Sys.indexedMix X' X P)).step (l, s) (i, e) =
      SPComp.bind (X'.step (s.1 (l.idxOf i)) e) fun q => SPComp.pure
        ((if i ∈ l then l else l ++ [i], (Function.update s.1 (l.idxOf i) q.1, s.2)), q.2) := by
  rw [withSub_step_of_fuel_eq_zero _ _ rfl]
  simp [MultiHybrid.rank, Sys.indexedMix, hP, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- A family constant from the number of activated indices on stays so after an update at the
rank of `i` and the activation of `i`. -/
theorem update_idxOf_const {α : Type} (l : List ι) (i : ι) (g : ℕ → α) (d x : α)
    (hg : ∀ k, l.length ≤ k → g k = d) (k : ℕ)
    (hk : (if i ∈ l then l else l ++ [i]).length ≤ k) :
    Function.update g (l.idxOf i) x k = d := by
  by_cases hi : i ∈ l <;>
    grind [Function.update_apply, List.idxOf_lt_length_iff, List.idxOf_le_length]

/-- The copies of `X` realize the world `0` over the ranks at distance `0`: on the states
whose copies of rank at least the number of activated indices are initial, the map
`(l, s) ↦ fun i => s.2 (l.idxOf i)` commutes with the steps. -/
theorem realizes_rankMix_zero (X' : Sys τ' E O) (X : Sys τ E O) :
    Realizes (X.indexed (ι := ι)) (Sys.rankMix ι X' X 0) (fun _ _ => 0) := by
  have h : Realizes (Sys.rankMix ι X' X 0) (X.indexed (ι := ι)) (fun _ _ => 0) := by
    refine realizes_zero_of_stepMap_on _ _
      (fun p => ∀ k, p.1.length ≤ k → p.2.2 k = X.init)
      (fun p i => p.2.2 (p.1.idxOf i)) (fun _ _ => rfl) rfl ?_ ?_
    · rintro ⟨l, s⟩ ⟨i, e⟩ hInv
      refine ⟨_, _, _, rank_withSub_indexedMix_step_real X' X _ l s i e (by simp), fun q => ?_⟩
      exact fun k hk => update_idxOf_const l i s.2 X.init q.1 hInv k hk
    · rintro ⟨l, s⟩ ⟨i, e⟩ hInv
      unfold Sys.rankMix
      rw [rank_withSub_indexedMix_step_real X' X _ l s i e (by simp)]
      simp only [Sys.indexed_step, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      congr 1; funext q
      rw [update_idxOf_activate l i s.2 X.init q.1 hInv]
  exact fun ζ => (h ζ).symm

/-- The world at the number of rounds of the environment has the view of the copies of `X'`:
with `n` rounds left at most `Z.input.rounds - n` indices are activated, so every rank
activated is below the number of rounds. -/
theorem adv_rankMix_rounds (X' : Sys τ' E O) (X : Sys τ E O) (ζ : Type)
    (Z : Env (Strat ζ (ι × E) O) ζ) :
    adv (Sys.rankMix ι X' X Z.input.rounds) (X'.indexed (ι := ι)) Z = 0 := by
  have hv : view (Sys.rankMix ι X' X Z.input.rounds) Z.input =
      view (X'.indexed (ι := ι)) Z.input := by
    refine view_eq_of_stepMap_rounds _ _ (fun p i => p.2.1 (p.1.idxOf i)) Z.input
      (fun n p => p.1.length + n ≤ Z.input.rounds ∧ ∀ k, p.1.length ≤ k → p.2.1 k = X'.init)
      ⟨by simp [Sys.rankMix, withSub, MultiHybrid.rank], fun _ _ => rfl⟩ rfl ?_ ?_
    · rintro n ⟨l, s⟩ ⟨i, e⟩ ⟨hlen, hInv⟩
      dsimp only at hlen hInv
      have hP : l.idxOf i < Z.input.rounds := by
        have := List.idxOf_le_length (a := i) (l := l)
        omega
      refine ⟨_, _, _, rank_withSub_indexedMix_step_ideal X' X _ l s i e hP, fun q => ⟨?_, ?_⟩⟩
      · by_cases hi : i ∈ l <;> simp [hi] <;> omega
      · exact fun k hk => update_idxOf_const l i s.1 X'.init q.1 hInv k hk
    · rintro n ⟨l, s⟩ ⟨i, e⟩ ⟨hlen, hInv⟩
      dsimp only at hlen hInv
      have hP : l.idxOf i < Z.input.rounds := by
        have := List.idxOf_le_length (a := i) (l := l)
        omega
      unfold Sys.rankMix
      rw [rank_withSub_indexedMix_step_ideal X' X _ l s i e hP]
      simp only [Sys.indexed_step, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      congr 1; funext q
      rw [update_idxOf_activate l i s.1 X'.init q.1 hInv]
  rw [adv_eq, hv, absDiff_self]

/-- **Realization of indexed copies, arbitrary index type.** If `X` realizes `X'` with bound
`b`, both lossless and idle at `idle`, then the copies of `X` over `ι` realize the copies of
`X'` with the sum, over the ranks `n` below the number of rounds of the environment, of `b` at
the environment reduced through the relabelling by rank and the context of the copy of rank
`n`. -/
theorem realizes_indexed_rounds {X' : Sys τ' E O} {X : Sys τ E O}
    (hX' : ∀ t e, SPComp.NoFail (X'.step t e)) (hX : ∀ t e, SPComp.NoFail (X.step t e))
    (idle : E) {oX oX' : O} (hXi : IdleAt X idle oX) (hX'i : IdleAt X' idle oX')
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (h : Realizes X X' b) :
    Realizes (X.indexed (ι := ι)) (X'.indexed (ι := ι))
      (fun ζ Z => ∑ n ∈ Finset.range Z.input.rounds,
        b (RState ((ℕ → τ') × (ℕ → τ)) (RState (List ι) ζ (ℕ × E) O) E O)
          ((indexedCtx X' X (fun i : ℕ => i < n) hX' hX n).reduceEnv idle
            ((MultiHybrid.rank ι E O).reduceEnv (0, idle) Z))) := by
  have hmid := Realizes.hybrid_rounds (τ := fun _ => List ι × ((ℕ → τ') × (ℕ → τ)))
    (fun n => Sys.rankMix ι X' X n) (X'.indexed (ι := ι))
    (fun n ζ Z => b (RState ((ℕ → τ') × (ℕ → τ)) (RState (List ι) ζ (ℕ × E) O) E O)
      ((indexedCtx X' X (fun i : ℕ => i < n) hX' hX n).reduceEnv idle
        ((MultiHybrid.rank ι E O).reduceEnv (0, idle) Z)))
    (fun _ _ => 0) (fun n => realizes_rankMix_hop hX' hX idle hXi hX'i h n)
    (fun ζ Z => (adv_rankMix_rounds X' X ζ Z).le)
  intro ζ Z
  have := ((realizes_rankMix_zero X' X).trans hmid) ζ Z
  simpa using this

/-- **Uniform bound.** If `X` realizes `X'` with a bound that is at most `ε` at every
environment, then the copies over `ι` realize each other with the number of rounds times
`ε`. -/
theorem realizes_indexed_rounds_uniform {X' : Sys τ' E O} {X : Sys τ E O}
    (hX' : ∀ t e, SPComp.NoFail (X'.step t e)) (hX : ∀ t e, SPComp.NoFail (X.step t e))
    (idle : E) {oX oX' : O} (hXi : IdleAt X idle oX) (hX'i : IdleAt X' idle oX')
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (h : Realizes X X' b) (ε : ℝ≥0∞)
    (hε : ∀ (ζ : Type) (Z : Env (Strat ζ E O) ζ), b ζ Z ≤ ε) :
    Realizes (X.indexed (ι := ι)) (X'.indexed (ι := ι))
      (fun _ Z => Z.input.rounds * ε) := fun ζ =>
  (realizes_indexed_rounds hX' hX idle hXi hX'i h ζ).mono fun Z =>
    (Finset.sum_le_card_nsmul _ _ ε fun _ _ => hε _ _).trans (by simp)

/-- **Realization behind the indexed simulator, arbitrary index type.** If `X` realizes `I`
behind the opaque multi-call simulator `S` with bound `b`, then the copies of `X` over `ι`
realize the copies of `I` behind `S.indexed`, with the bound of `realizes_indexed_rounds` for
`X` and `S` running with `I`. -/
theorem RealizesSim.indexed_rounds [Inhabited ι] {σ υ EG OG : Type} {V : PubView E O}
    {W : PubView EG OG} {X : Sys τ E O} {I : Sys υ EG OG} (S : MultiHybrid σ E O EG OG)
    (hS : S.Opaque V W) (hX : ∀ t e, SPComp.NoFail (X.step t e))
    (hSI : ∀ t e, SPComp.NoFail ((S.withSub I).step t e)) (idle : E) {oX oSI : O}
    (hXi : IdleAt X idle oX) (hSIi : IdleAt (S.withSub I) idle oSI)
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    (h : RealizesSim X I (Simulator.ofMultiHybrid S hS) b) :
    RealizesSim (X.indexed (ι := ι)) (I.indexed (ι := ι))
      (Simulator.ofMultiHybrid (S.indexed (ι := ι)) hS.indexed)
      (fun ζ Z => ∑ n ∈ Finset.range Z.input.rounds,
        b (RState ((ℕ → σ × υ) × (ℕ → τ)) (RState (List ι) ζ (ℕ × E) O) E O)
          ((indexedCtx (S.withSub I) X (fun i : ℕ => i < n) hSI hX n).reduceEnv idle
            ((MultiHybrid.rank ι E O).reduceEnv (0, idle) Z))) := by
  have h₁ := realizes_indexed_rounds (ι := ι) hSI hX idle hXi hSIi h
  have h₂ := realizes_indexed_withSub (ι := ι) S I
  exact fun ζ => ((h₁ ζ).triangle (h₂ ζ).symm).mono fun _ => by simp

end Rank

/-! ## Sanity checks of the indexed realization -/

section Flag

/-- The rank of an index already activated is its position. -/
example : ([3, 5] : List ℕ).idxOf 5 = 1 := by decide

/-- The rank of a new index is the number of indices activated. -/
example : ([3, 5] : List ℕ).idxOf 7 = 2 := by decide

/-- Copies of one system over an infinite index type, at distance `0`. -/
example {τ E O : Type} {X : Sys τ E O} (hX : ∀ t e, SPComp.NoFail (X.step t e)) (idle : E)
    {o : O} (hXi : IdleAt X idle o) :
    Realizes (X.indexed (ι := String)) (X.indexed (ι := String)) (fun _ _ => 0) := fun ζ =>
  (realizes_indexed_rounds (ι := String) hX hX idle hXi hXi (b := fun _ _ => 0)
    (fun _ => DistC.refl _) ζ).mono fun _ => by simp

/-- The system that answers the event `e` with `e && v`; it is idle at `false`. -/
noncomputable def flagSys (v : Bool) : Sys Unit Bool Bool where
  init := ()
  step _ e := SPComp.pure ((), e && v)

/-- Copies of distinguishable systems are not at distance `0`: the one-round environment that
sends `(0, true)` and accepts the answer `true` has gap `1`, so a bound of the indexed
realization depends on the environment. -/
theorem flagSys_indexed_not_zero :
    ¬ Realizes ((flagSys true).indexed (ι := ℕ)) ((flagSys false).indexed (ι := ℕ))
      (fun _ _ => 0) := by
  intro h
  let Z : Strat Bool (ℕ × Bool) Bool :=
    ⟨1, false, fun z => SPComp.pure (z, (0, true)), fun _ o => SPComp.pure o,
      fun _ => SPComp.pure_noFail _, fun _ _ => SPComp.pure_noFail _⟩
  have hg := h Bool ⟨Z, Heap.empty, SPComp.pure⟩
  have h1 : view ((flagSys true).indexed (ι := ℕ)) Z = SPComp.pure true := by
    simp [view, run, loop, Z, flagSys, SPComp.map, SPComp.pure_bind]
  have h0 : view ((flagSys false).indexed (ι := ℕ)) Z = SPComp.pure false := by
    simp [view, run, loop, Z, flagSys, SPComp.map, SPComp.pure_bind]
  simp only [Env.gap, h1, h0, SPComp.pure_bind, prTrue_pure] at hg
  simp [absDiff] at hg

end Flag

end CatCrypt.Crypto.UCTransparent
