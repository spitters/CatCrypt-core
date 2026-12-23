/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.KEM.Games
public import CatCryptCore.Crypto.KEM.FIPS203KEM
public import CatCryptCore.Crypto.PKE.FOTransformT
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# Oracle games with a random oracle drawn as their key

An oracle game in the random-oracle model whose random oracle is a function `f` drawn from a
distribution `ν` and fixed for the whole run. The adversary asks the game's oracle on the left
summand of its queries and the function `f` on the right summand. The acceptance of such a game is
the `ν`-average of the acceptance of the adversary with `f` fixed, so bounds proved for each fixed
function transfer to the random-oracle game by averaging.

## Main definitions

* `fixRO f B` — the adversary `B` with its random-oracle queries answered by `f`.
* `withFun O f` — the oracle `O` extended by the function `f` on the right summand.
* `fixedROGame ν ro O init` — the keyed game whose key `f ← ν` selects the oracle `O f` and the
  random oracle `ro f`.

## Main results

* `run_withFun` — a run against `withFun O f` is a run of `fixRO f B` against `O`.
* `fixedROGame_accept` — the acceptance of `fixedROGame` is the `ν`-average of the acceptance of
  `fixRO (ro f) B` against `O f`.
* `run_ro2Oracle_map_fst_eq_uniform` — lazy and eager sampling of two random oracles: a run against
  `ro2Oracle` from the empty tables has the output of a run against `fixedRO2 g j` for a uniform
  pair of functions `(g, j)`.
* `absDiff_tsum_mul_le` — the gap of two weighted sums is at most the weighted sum of the gaps.

## References

* M. Bellare, P. Rogaway, *The Security of Triple Encryption and a Framework for Code-Based
  Game-Playing Proofs*, EUROCRYPT 2006 (lazy sampling of a random oracle).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleFixedRO

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCTransparent (KeyedGame)
open CatCrypt.Crypto.KEM.Games (ro2Oracle)
open CatCrypt.Crypto.KEM.FIPS203 (fixedRO2)
open CatCrypt.Crypto.PKE.FOTransformT (extDist complete extDist_map_pair)
open scoped ENNReal

/-! ## An oracle game with a random oracle drawn as its key -/

section Generic

variable {F S Q A D R α : Type}

/-- The adversary with its random-oracle queries (right summand) answered by the function `f`. -/
def fixRO (f : D → R) : OracleAdv (Q ⊕ D) (A ⊕ R) α → OracleAdv Q A α
  | .ret a => .ret a
  | .rand p k => .rand p fun b => fixRO f (k b)
  | .query (.inl a) k => .query a fun x => fixRO f (k (.inl x))
  | .query (.inr d) k => fixRO f (k (.inr (f d)))

/-- The oracle `O` extended by the function `f` on the right summand. -/
noncomputable def withFun (O : S → Q → PMF (A × S)) (f : D → R) (s : S) :
    Q ⊕ D → PMF ((A ⊕ R) × S) :=
  Sum.elim (fun a => (O s a).map (Prod.map Sum.inl id)) fun d => PMF.pure (Sum.inr (f d), s)

/-- Running against the oracle extended by `f` is running the adversary with `f` fixed. -/
@[simp, grind =]
theorem run_withFun (O : S → Q → PMF (A × S)) (f : D → R) (B : OracleAdv (Q ⊕ D) (A ⊕ R) α)
    (s : S) : OracleAdv.run (withFun O f) B s = OracleAdv.run O (fixRO f B) s := by
  induction B generalizing s with
  | ret a => simp [fixRO]
  | rand p k ih => simp [fixRO, ih]
  | query d k ih =>
    cases d <;> simp [fixRO, ih, withFun, PMF.bind_map, Function.comp_def, PMF.pure_bind]

/-- The keyed game whose key `f` is drawn from `ν`, with the oracle `O f` on the left summand
and the function `ro f` on the right summand. -/
noncomputable def fixedROGame (ν : PMF F) (ro : F → D → R) (O : F → S → Q → PMF (A × S))
    (init : S) : KeyedGame (Q ⊕ D) (A ⊕ R) where
  Key := F
  State := S
  keyDist := ν
  oracle f := withFun (O f) (ro f)
  init := init

/-- The game with a random oracle as key accepts `B` with the average over the key `f` of the
acceptance of `B` with `ro f` fixed against `O f`. -/
theorem fixedROGame_accept (ν : PMF F) (ro : F → D → R) (O : F → S → Q → PMF (A × S))
    (init : S) (B : OracleAdv (Q ⊕ D) (A ⊕ R) Bool) :
    (fixedROGame ν ro O init).accept B =
      (ν.bind fun f => (OracleAdv.run (O f) (fixRO (ro f) B) init).map Prod.fst) true := by
  simp [KeyedGame.accept, fixedROGame, run_withFun]

/-- Two queries of the random oracle at one point return the same answer. -/
example [DecidableEq (A ⊕ R)] (ν : PMF F) (ro : F → D → R) (O : F → S → Q → PMF (A × S))
    (init : S) (d : D) :
    (fixedROGame ν ro O init).accept
      (.query (.inr d) fun a => .query (.inr d) fun b => .ret (decide (a = b))) = 1 := by
  simp [fixedROGame_accept, fixRO, PMF.pure_map]

end Generic

/-! ## Lazy and eager sampling of two random oracles -/

section LazyEager2

variable {M Hash K R Z C : Type} [Fintype M] [DecidableEq M] [Fintype Hash] [DecidableEq Hash]
  [Fintype Z] [DecidableEq Z] [Fintype C] [DecidableEq C] [Fintype K] [Nonempty K]
  [Fintype R] [Nonempty R]

/-- **Lazy and eager sampling of two random oracles from tables.** A run against `ro2Oracle` from
the tables `T` has the output distribution of a run against `fixedRO2 g j` for `g ← extDist T.1`
and `j ← extDist T.2`. -/
theorem run_ro2Oracle_map_fst_eq {β : Type}
    (X : OracleAdv ((M × Hash) ⊕ (Z × C)) ((K × R) ⊕ K) β)
    (T : (M × Hash → Option (K × R)) × (Z × C → Option K)) :
    (OracleAdv.run ro2Oracle X T).map Prod.fst =
      (extDist T.1).bind fun g => (extDist T.2).bind fun j =>
        (OracleAdv.run (fixedRO2 g j) X ()).map Prod.fst := by
  induction X generalizing T with
  | ret b => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
    rw [PMF.bind_comm]
    congr 1
    funext g
    exact PMF.bind_comm _ _ _
  | query d k ih =>
    obtain ⟨T1, T2⟩ := T
    simp only [OracleAdv.run_query, PMF.map_bind]
    cases d with
    | inl d =>
      simp only [fixedRO2, PMF.pure_bind]
      cases hT : T1 d with
      | some h =>
        simp only [ro2Oracle, roOracle, hT, PMF.pure_map, PMF.pure_bind, ih]
        simp only [extDist, PMF.bind_map, Function.comp_def, complete, hT, Option.getD_some]
      | none =>
        simp only [ro2Oracle, roOracle, hT, PMF.map_comp, PMF.bind_map, Function.comp_def, ih]
        have hp := extDist_map_pair T1 d hT
        symm
        calc _ = ((extDist T1).map fun g => (g d, g)).bind fun x => (extDist T2).bind fun j =>
              (OracleAdv.run (fixedRO2 x.2 j) (k (Sum.inl x.1)) ()).map Prod.fst := by
              simp only [PMF.bind_map, Function.comp_def]
          _ = _ := by
              rw [hp]
              simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    | inr d =>
      simp only [fixedRO2, PMF.pure_bind]
      cases hT : T2 d with
      | some h =>
        simp only [ro2Oracle, roOracle, hT, PMF.pure_map, PMF.pure_bind, ih]
        simp only [extDist, PMF.bind_map, Function.comp_def, complete, hT, Option.getD_some]
      | none =>
        simp only [ro2Oracle, roOracle, hT, PMF.map_comp, PMF.bind_map, Function.comp_def, ih]
        rw [PMF.bind_comm (PMF.uniformFintype K)]
        congr 1
        funext g
        have hp := extDist_map_pair T2 d hT
        symm
        calc _ = ((extDist T2).map fun j => (j d, j)).bind fun x =>
              (OracleAdv.run (fixedRO2 g x.2) (k (Sum.inr x.1)) ()).map Prod.fst := by
              simp only [PMF.bind_map, Function.comp_def]
          _ = _ := by
              rw [hp]
              simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- `extDist` of the empty table is the uniform distribution on functions. -/
theorem extDist_emptyTable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H] [Nonempty H] :
    extDist (emptyTable : D → Option H) = PMF.uniformFintype (D → H) := by
  have h : complete (emptyTable : D → Option H) = id := funext fun _ => funext fun _ => rfl
  rw [extDist, h, PMF.map_id]

/-- **Lazy and eager sampling of two random oracles.** A run against `ro2Oracle` from the empty
tables has the output distribution of a run against `fixedRO2 g j` for a uniform pair of
functions `(g, j)`. -/
theorem run_ro2Oracle_map_fst_eq_uniform {β : Type}
    (X : OracleAdv ((M × Hash) ⊕ (Z × C)) ((K × R) ⊕ K) β) :
    (OracleAdv.run ro2Oracle X (emptyTable, emptyTable)).map Prod.fst =
      (PMF.uniformFintype ((M × Hash → K × R) × (Z × C → K))).bind fun f =>
        (OracleAdv.run (fixedRO2 f.1 f.2) X ()).map Prod.fst := by
  rw [run_ro2Oracle_map_fst_eq, PMF.uniform_prod_eq_bind]
  simp only [extDist_emptyTable, PMF.bind_bind, PMF.bind_map, Function.comp_def]

end LazyEager2

/-! ## Averaging -/

/-- The gap of two weighted sums is at most the weighted sum of the gaps. -/
theorem absDiff_tsum_mul_le {ι : Type} (w a b : ι → ℝ≥0∞) :
    absDiff (∑' i, w i * a i) (∑' i, w i * b i) ≤ ∑' i, w i * absDiff (a i) (b i) := by
  have key : ∀ u v : ι → ℝ≥0∞,
      ∑' i, w i * u i - ∑' i, w i * v i ≤ ∑' i, w i * absDiff (u i) (v i) := by
    intro u v
    rw [tsub_le_iff_right, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    exact le_tsub_add.trans (add_le_add (le_sup_left : u i - v i ≤ absDiff (u i) (v i)) le_rfl)
  refine max_le (key a b) ((key b a).trans_eq (tsum_congr fun i => ?_))
  rw [absDiff_comm]

end CatCrypt.Crypto.OracleFixedRO
