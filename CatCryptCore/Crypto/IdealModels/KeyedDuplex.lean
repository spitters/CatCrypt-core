/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.KeyedSponge
public import CatCryptCore.Crypto.OracleQueryVec
public import CatCryptCore.Tactics.QueryBound

/-!
# The keyed duplex in the ideal permutation model

The duplex state is `R × C` for finite additive groups `R` (rate) and `C` (capacity). The
keyed duplex with key `k ∈ C` and public permutation `π` of `R × C` starts from the state
`(0, k)`. A restart query sets the state to `(0, k)`; an absorb query `b ∈ R` sets the state
`s` to `π (s + (b, 0))` and answers the new state plus `(0, k)`. Permutation queries in both
directions go to `π`.

The ideal duplex answers an absorb query with a lazily sampled uniform state for the path of
blocks absorbed since the last restart, and permutation queries with a uniform `π`.

## Main definitions

* `KDQuery R C`, `costAbs`, `costPub` — queries, and the number of absorb calls and of
  permutation queries
* `kdStep`, `kdRealGame A` — the keyed duplex and the real game
* `idealDuplex`, `kdIdealOracle`, `kdIdealGame A` — the ideal duplex and the ideal game
* `dStep`, `dPermGame B`, `dIdealGame B` — the duplex over a secret uniform permutation and
  the ideal duplex without permutation queries
* `kdEmReduction A` — the Even–Mansour adversary: absorb calls become forward construction
  queries at the Even–Mansour state, permutation queries pass through
* `pathImpl`, `pathAdv B` — absorb calls become block queries at the current reversed path
  and state
* `kdWithPerm π A` — `A` with its permutation queries answered by `π`

## Main results

* `dAdvantage_le` — the duplex over a secret uniform permutation against the ideal duplex,
  for `σ` absorb calls: `σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`
* `kdAdvantage_le` — when `c + c = 0` for all `c : C`, for every adversary with at most `σ`
  absorb calls and at most `p` permutation queries, the keyed duplex against the ideal
  duplex: `2σp / |C| + σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`

## Proof

With `κ = (0, k)` and `κ + κ = 0`, the state of the keyed duplex over `π` is the state of the
unkeyed duplex over the Even–Mansour permutation `x ↦ π (x + κ) + κ` plus `κ`, and the
answers are the Even–Mansour states (`run_kdEmReduction_real`). The Even–Mansour bound with
the key drawn from `C` (`emAdvantageOf_le`) costs `2σp / |C|`. For a fixed public
permutation, the duplex over a secret uniform permutation is the sponge block machinery of
`SpongePRF` run along the current path (`pathAdv`): random function versus permutation on
block inputs, then the flag coupling between the random function on inputs and the random
function on paths, whose invariant `FlagInv` with the `ParentState` of the current path and
state holds after restarts and absorb calls. The random function on paths is the ideal
duplex (`run_ghost_pathAdv`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels.KeyedDuplex

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.IdealModels
open CatCrypt.Crypto.IdealModels.Sponge CatCrypt.Crypto.IdealModels.EvenMansour
open CatCrypt.Crypto.IdealModels.KeyedSponge
open scoped ENNReal

variable {R C : Type}

/-! ## Queries and the keyed duplex -/

/-- A keyed-duplex query: `inl none` restarts, `inl (some b)` absorbs the rate block `b`,
`inr q` queries the public permutation. -/
abbrev KDQuery (R C : Type) := Option R ⊕ PermQuery (R × C)

/-- Absorb calls count one. -/
def costAbs : KDQuery R C → ℕ
  | .inl (some _) => 1
  | _ => 0

/-- Permutation queries count one. -/
def costPub : KDQuery R C → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Absorb calls of the duplex without permutation queries count one. -/
def costSome : Option R → ℕ
  | none => 0
  | some _ => 1

section Steps

variable [AddCommGroup R] [AddCommGroup C]

/-- One step of the keyed duplex with key `k` and permutation `π` from the state `s`: the
answer and the next state. -/
def kdStep (kπ : C × Equiv.Perm (R × C)) (s : R × C) : KDQuery R C → (R × C) × (R × C)
  | .inl none => (0, (0, kπ.1))
  | .inl (some b) => (kπ.2 (s + (b, 0)) + (0, kπ.1), kπ.2 (s + (b, 0)))
  | .inr q => (permAnswer kπ.2 q, s)

/-- One step of the unkeyed duplex over `f` from the state `s`: a restart sets the state to
`0`, absorbing `b` sets it to `f (s + (b, 0))` and answers it. -/
def dStep (f : R × C → R × C) (s : R × C) : Option R → (R × C) × (R × C)
  | none => (0, 0)
  | some b => (f (s + (b, 0)), f (s + (b, 0)))

/-- One step of the unkeyed duplex over `σ` with the public permutation `π`. -/
def hStep (σπ : Equiv.Perm (R × C) × Equiv.Perm (R × C)) (s : R × C) :
    KDQuery R C → (R × C) × (R × C)
  | .inl d => dStep σπ.1 s d
  | .inr q => (permAnswer σπ.2 q, s)

end Steps

/-! ## Games -/

section Games

variable [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R]
  [Fintype C] [Nonempty R] [Nonempty C]

/-- The real game: uniform key in `C` and uniform permutation, the keyed duplex starting from
`(0, k)`. -/
noncomputable def kdRealGame (A : OracleAdv (KDQuery R C) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype C).bind fun k =>
    (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleAdv.run (fun s q => PMF.pure (kdStep (k, π) s q)) A (0, k)).map Prod.fst)

/-- The ideal duplex: the state is the current reversed path and a lazy random function on
reversed paths. A restart empties the path and answers `0`; absorbing `b` extends the path
and answers the value of the random function on it. -/
noncomputable def idealDuplex (st : List R × (List R → Option (R × C))) :
    Option R → PMF ((R × C) × (List R × (List R → Option (R × C))))
  | none => PMF.pure (0, ([], st.2))
  | some b => (roOracle st.2 (b :: st.1)).map fun y => (y.1, (b :: st.1, y.2))

/-- The ideal duplex with the permutation `π` for permutation queries. -/
noncomputable def kdIdealOracle (π : Equiv.Perm (R × C))
    (st : List R × (List R → Option (R × C))) :
    KDQuery R C → PMF ((R × C) × (List R × (List R → Option (R × C))))
  | .inl d => idealDuplex st d
  | .inr q => PMF.pure (permAnswer π q, st)

/-- The ideal game: uniform permutation and the ideal duplex. -/
noncomputable def kdIdealGame (A : OracleAdv (KDQuery R C) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleAdv.run (kdIdealOracle π) A ([], emptyTable)).map Prod.fst)

/-- The hybrid game: the unkeyed duplex over a uniform permutation `σ` and an independent
uniform public permutation `π`. -/
noncomputable def kdHybGame (A : OracleAdv (KDQuery R C) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun σ =>
    (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleAdv.run (fun s q => PMF.pure (hStep (σ, π) s q)) A 0).map Prod.fst)

/-- The duplex over a secret uniform permutation. -/
noncomputable def dPermGame (B : OracleAdv (Option R) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun σ =>
    (OracleAdv.run (fun s d => PMF.pure (dStep (σ : R × C → R × C) s d)) B 0).map Prod.fst)

/-- The ideal duplex without permutation queries. -/
noncomputable def dIdealGame (B : OracleAdv (Option R) (R × C) Bool) : SPComp Bool :=
  liftPMF ((OracleAdv.run idealDuplex B ([], emptyTable)).map Prod.fst)

end Games

/-! ## The Even–Mansour step -/

section EvenMansourStep

variable [AddCommGroup R] [AddCommGroup C]

/-- The Even–Mansour program answering a keyed-duplex query from the Even–Mansour state
`s`. -/
def kdEmImpl (s : R × C) : KDQuery R C → OracleAdv (EMQuery (R × C)) (R × C) ((R × C) × (R × C))
  | .inl none => .ret (0, 0)
  | .inl (some b) => .query (.inl (.fwd (s + (b, 0)))) fun t => .ret (t, t)
  | .inr q => .query (.inr q) fun a => .ret (a, s)

/-- The Even–Mansour adversary built from a keyed-duplex adversary. -/
def kdEmReduction (A : OracleAdv (KDQuery R C) (R × C) Bool) :
    OracleAdv (EMQuery (R × C)) (R × C) Bool :=
  (OracleAdv.simulate kdEmImpl A 0).bind fun x => .ret x.1

theorem simOracle_kdEmImpl_real (k : C) (π : Equiv.Perm (R × C)) (hk : k + k = 0)
    (st : (R × C) × Unit) (q : KDQuery R C) :
    (OracleAdv.simOracle kdEmImpl (eagerOracle realAnswer (((0 : R), k), π)) st q).map
        (Prod.map id fun st => st.1 + ((0 : R), k)) =
      PMF.pure (kdStep (k, π) (st.1 + ((0 : R), k)) q) := by
  have hκ : ((0 : R), k) + ((0 : R), k) = 0 := by
    simp_all
  rcases q with (_ | b) | q
  · simp [OracleAdv.simOracle, kdEmImpl, kdStep, PMF.pure_map]
  · simp only [OracleAdv.simOracle, kdEmImpl, OracleAdv.run_query, eagerOracle, PMF.pure_bind,
      OracleAdv.run_ret, PMF.pure_map, realAnswer, permAnswer, emPerm_apply, kdStep]
    have h1 : st.1 + (b, 0) + ((0 : R), k) = st.1 + ((0 : R), k) + (b, 0) := add_right_comm _ _ _
    rw [h1]
    grind
  · simp [OracleAdv.simOracle, kdEmImpl, kdStep, eagerOracle, realAnswer, PMF.pure_map]

/-- The real Even–Mansour game of the reduction, with key `(0, k)` for uniform `k`, is the real
keyed-duplex game. -/
theorem emRealGameOf_kdEmReduction [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
    [Nonempty C] (hC : ∀ c : C, c + c = 0) (A : OracleAdv (KDQuery R C) (R × C) Bool) :
    emRealGameOf (fun k : C => ((0 : R), k)) (kdEmReduction A) = kdRealGame A := by
  unfold emRealGameOf kdRealGame
  congr 1
  refine congrArg _ (funext fun k => congrArg _ (funext fun π => ?_))
  rw [kdEmReduction, run_bind_ret_fst, OracleAdv.run_simulate, PMF.map_comp, PMF.map_comp]
  have h := OracleAdv.run_map_state _ (fun s q => PMF.pure (kdStep (k, π) s q))
    (fun st : (R × C) × Unit => st.1 + ((0 : R), k)) (simOracle_kdEmImpl_real k π (hC k)) A
    (0, ())
  have h0 : (0 : R × C) + ((0 : R), k) = ((0 : R), k) := zero_add _
  simp only [h0] at h
  rw [← h, PMF.map_comp]
  rfl

theorem simOracle_kdEmImpl_ideal (σ π : Equiv.Perm (R × C)) (st : (R × C) × Unit)
    (q : KDQuery R C) :
    (OracleAdv.simOracle kdEmImpl (eagerOracle idealAnswer (σ, π)) st q).map
        (Prod.map id Prod.fst) = PMF.pure (hStep (σ, π) st.1 q) := by
  rcases q with (_ | b) | q
  · simp [OracleAdv.simOracle, kdEmImpl, hStep, dStep, PMF.pure_map]
  · simp [OracleAdv.simOracle, kdEmImpl, hStep, dStep, eagerOracle, idealAnswer, permAnswer,
      PMF.pure_map]
  · simp [OracleAdv.simOracle, kdEmImpl, hStep, eagerOracle, idealAnswer, PMF.pure_map]

theorem emIdealGame_kdEmReduction [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
    (A : OracleAdv (KDQuery R C) (R × C) Bool) :
    emIdealGame (kdEmReduction A) = kdHybGame A := by
  unfold emIdealGame kdHybGame
  congr 1
  refine congrArg _ (funext fun σ => congrArg _ (funext fun π => ?_))
  rw [kdEmReduction, run_bind_ret_fst, OracleAdv.run_simulate, PMF.map_comp, PMF.map_comp]
  have h := OracleAdv.run_map_state _ (fun s q => PMF.pure (hStep (σ, π) s q))
    (Prod.fst : (R × C) × Unit → R × C) (simOracle_kdEmImpl_ideal σ π) A (0, ())
  rw [← h, PMF.map_comp]
  rfl

theorem isQueryBoundBy_kdEmReduction_costE (A : OracleAdv (KDQuery R C) (R × C) Bool) (σ : ℕ)
    (hA : A.IsQueryBoundBy costAbs σ) : (kdEmReduction A).IsQueryBoundBy costE σ := by
  have himpl : ∀ (s : R × C) (d : KDQuery R C),
      (kdEmImpl s d).IsQueryBoundBy costE (costAbs d) := fun s d => by
    rcases d with (_ | b) | q <;> query_bound [kdEmImpl, costAbs, costE]
  query_bound

theorem isQueryBoundBy_kdEmReduction_costP (A : OracleAdv (KDQuery R C) (R × C) Bool) (p : ℕ)
    (hA : A.IsQueryBoundBy costPub p) : (kdEmReduction A).IsQueryBoundBy costP p := by
  have himpl : ∀ (s : R × C) (d : KDQuery R C),
      (kdEmImpl s d).IsQueryBoundBy costP (costPub d) := fun s d => by
    rcases d with (_ | b) | q <;> query_bound [kdEmImpl, costPub, costP]
  query_bound

end EvenMansourStep

/-! ## The duplex over a secret permutation as block queries along the current path -/

section Path

variable [AddCommGroup R] [AddCommGroup C]

/-- The block program answering a duplex query from the current reversed path and state: a
restart returns to the empty path and the zero state, absorbing `b` asks the block query
`(b :: P, s)`. -/
def pathImpl (st : List R × (R × C)) :
    Option R → OracleAdv (BlockQuery R C) (R × C) ((R × C) × (List R × (R × C)))
  | none => .ret (0, ([], 0))
  | some b => .query (b :: st.1, st.2) fun t => .ret (t, (b :: st.1, t))

/-- The block adversary answering the duplex queries of `B` along the current path. -/
def pathAdv {α : Type} (B : OracleAdv (Option R) (R × C) α) : OracleAdv (BlockQuery R C) (R × C) α :=
  (OracleAdv.simulate pathImpl B ([], 0)).bind fun x => .ret x.1

theorem isQueryBound_pathAdv {α : Type} (B : OracleAdv (Option R) (R × C) α) (σ : ℕ)
    (hB : B.IsQueryBoundBy costSome σ) : (pathAdv B).IsQueryBound σ := by
  have himpl : ∀ (st : List R × (R × C)) (d : Option R),
      (pathImpl st d).IsQueryBound (costSome d) := fun st d => by
    cases d <;> query_bound [pathImpl, costSome]
  query_bound

/-- Against the stateless oracle answering `(Q, s)` with `f (blockInput (Q, s))`, the path
adversary has the output distribution of `B` against the duplex over `f`. -/
theorem run_pathAdv_eager {α : Type} (f : R × C → R × C) (B : OracleAdv (Option R) (R × C) α) :
    (OracleAdv.run (fun (_ : Unit) d => PMF.pure (f (blockInput d), ())) (pathAdv B) ()).map
        Prod.fst =
      (OracleAdv.run (fun s d => PMF.pure (dStep f s d)) B 0).map Prod.fst := by
  rw [pathAdv, run_bind_ret_fst, OracleAdv.run_simulate, PMF.map_comp, PMF.map_comp]
  have hO : ∀ (st : (List R × (R × C)) × Unit) (d : Option R),
      (OracleAdv.simOracle pathImpl (fun (_ : Unit) d => PMF.pure (f (blockInput d), ())) st d).map
        (Prod.map id fun st => st.1.2) = PMF.pure (dStep f st.1.2 d) := by
    intro st d
    cases d with
    | none => simp [OracleAdv.simOracle, pathImpl, dStep, PMF.pure_map]
    | some b => simp [OracleAdv.simOracle, pathImpl, dStep, blockInput, PMF.pure_map]
  have h := OracleAdv.run_map_state _ (fun s d => PMF.pure (dStep f s d))
    (fun st : (List R × (R × C)) × Unit => st.1.2) hO B (([], 0), ())
  rw [← h, PMF.map_comp]
  rfl

theorem run_ghost_pathAdv [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R]
    [Nonempty C] {α : Type} (B : OracleAdv (Option R) (R × C) α) :
    (OracleAdv.run (fun t (d : BlockQuery R C) => rfOracle t d.1) (pathAdv B) []).map Prod.fst =
      (OracleAdv.run idealDuplex B ([], emptyTable)).map Prod.fst := by
  rw [run_rfOracle_eq_roOracle, pathAdv, run_bind_ret_fst, OracleAdv.run_simulate, PMF.map_comp,
    PMF.map_comp]
  have hO : ∀ (st : (List R × (R × C)) × (List R → Option (R × C))) (d : Option R),
      (OracleAdv.simOracle pathImpl (fun L (d : BlockQuery R C) => roOracle L d.1) st d).map
        (Prod.map id fun st => (st.1.1, st.2)) = idealDuplex (st.1.1, st.2) d := by
    intro st d
    cases d with
    | none => simp [OracleAdv.simOracle, pathImpl, idealDuplex, PMF.pure_map]
    | some b =>
      simp only [OracleAdv.simOracle, pathImpl, idealDuplex, OracleAdv.run_query, OracleAdv.run_ret,
        PMF.map_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      rfl
  have h := OracleAdv.run_map_state _ idealDuplex
    (fun st : (List R × (R × C)) × (List R → Option (R × C)) => (st.1.1, st.2)) hO B
    (([], 0), emptyTable)
  rw [← h, PMF.map_comp]
  rfl

variable [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

omit [Nonempty R] [Nonempty C] in
theorem dPermGame_eq (B : OracleAdv (Option R) (R × C) Bool) :
    dPermGame B = idealPermGame (OracleAdv.mapQuery PermQuery.fwd
      (OracleAdv.mapQuery blockInput (pathAdv B))) := by
  unfold dPermGame idealPermGame
  congr 1
  refine congrArg _ (funext fun σ => ?_)
  rw [OracleAdv.run_mapQuery, OracleAdv.run_mapQuery,
    ← run_pathAdv_eager]
  rfl

/-- Every final state of the path adversary against the flagged ghost oracle satisfies
`FlagInv`. -/
theorem run_ghostFlag_pathAdv_inv {α : Type} (B : OracleAdv (Option R) (R × C) α) :
    ∀ y ∈ (OracleAdv.run Sponge.ghostFlag (pathAdv B) ([], false)).support, FlagInv y.2 := by
  have hJ0 : FlagInv (([] : List (Sponge.Entry R C)), false) :=
    ⟨⟨List.nodup_nil, by simp⟩, by simp⟩
  have hinv : ∀ (u : (List R × (R × C)) × (List (Sponge.Entry R C) × Bool)) (d : Option R),
      (FlagInv u.2 ∧ ParentState u.2.1 u.1.1 u.1.2) →
      ∀ x ∈ (OracleAdv.simOracle pathImpl Sponge.ghostFlag u d).support,
        FlagInv x.2.2 ∧ ParentState x.2.2.1 x.2.1.1 x.2.1.2 := by
    intro u d hu x hx
    cases d with
    | none =>
      simp only [OracleAdv.simOracle, pathImpl, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hu.1, Or.inl ⟨rfl, rfl⟩⟩
    | some b =>
      simp only [OracleAdv.simOracle, pathImpl, OracleAdv.run_query, OracleAdv.run_ret,
        PMF.support_map, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_image,
        Set.mem_singleton_iff] at hx
      obtain ⟨w, ⟨z, hz, rfl⟩, rfl⟩ := hx
      exact ghostFlag_support hu.1 hu.2 b z hz
  have hsim := OracleAdv.run_support_inv
    (OracleAdv.simOracle pathImpl (Sponge.ghostFlag (R := R) (C := C)))
    (fun u => FlagInv u.2 ∧ ParentState u.2.1 u.1.1 u.1.2)
    (fun s d x hs hx => hinv s d hs x hx) B (([], 0), ([], false))
    ⟨hJ0, Or.inl ⟨rfl, rfl⟩⟩
  intro y hy
  rw [pathAdv, OracleAdv.run_bind, OracleAdv.run_simulate, PMF.mem_support_bind_iff] at hy
  obtain ⟨z, hz, hy⟩ := hy
  rw [PMF.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact (hsim w hw).1

/-- **Identical until bad along the current path.** The lazy random function on block inputs
queried along the current path is distinguished from the ideal duplex with advantage at most
`σ(σ+1)/2 / |C|`. -/
theorem rfGame_pathAdv_advantage_le (B : OracleAdv (Option R) (R × C) Bool) (σ : ℕ)
    (hB : B.IsQueryBoundBy costSome σ) :
    Advantage (rfGame (OracleAdv.mapQuery blockInput (pathAdv B)))
      (dIdealGame B) ≤ ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C := by
  set P := pathAdv B
  set p₁ := OracleAdv.run Sponge.realFlag P ([], false)
  set p₂ := OracleAdv.run Sponge.ghostFlag P ([], false)
  have hagree : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := fun a t =>
    OracleAdv.run_apply_flag_false_eq _ _ Sponge.realFlag_apply_true_false
      Sponge.ghostFlag_apply_true_false (fun s d r t' => Sponge.realFlag_apply_false s d r t') P _ a t
  have hreal : prTrue (rfGame (OracleAdv.mapQuery blockInput P))
      Heap.empty = p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
    rw [rfGame, prTrue_liftPMF, OracleAdv.run_mapQuery,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have h : p₁.map (Prod.map id fun s => inputs s.1) =
        OracleAdv.run (fun t d => rfOracle t (blockInput d)) P [] :=
      OracleAdv.run_map_state Sponge.realFlag (fun t d => rfOracle t (blockInput d))
        (fun s => inputs s.1) Sponge.realFlag_map P ([], false)
    rw [← h, PMF.toOuterMeasure_map_apply]
    rfl
  have hideal : prTrue (dIdealGame B) Heap.empty =
      p₂.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
    rw [dIdealGame, prTrue_liftPMF, ← run_ghost_pathAdv,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have h : p₂.map (Prod.map id fun s => keys s.1) =
        OracleAdv.run (fun t (d : BlockQuery R C) => rfOracle t d.1) P [] :=
      OracleAdv.run_map_state Sponge.ghostFlag (fun t (d : BlockQuery R C) => rfOracle t d.1)
        (fun s => keys s.1) Sponge.ghostFlag_map P ([], false)
    rw [← h, PMF.toOuterMeasure_map_apply]
    rfl
  have hflag : p₂.toOuterMeasure {x | x.2.2 = true} ≤
      ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C := by
    have hinv := run_ghostFlag_pathAdv_inv B
    refine (PMF.toOuterMeasure_mono p₂ (t := {y | Bad y.2.1}) fun y hy => ?_).trans ?_
    · exact (hinv y hy.2).2 hy.1
    · have h := run_ghostFlag_bad_le P σ (isQueryBound_pathAdv B σ hB) [] false
        (by rintro (⟨e, he, -⟩ | ⟨e, he, -⟩) <;> simp at he)
      simp only [List.length_nil, zero_add, sum_range_add_one] at h
      exact h
  rw [Advantage, hreal, hideal]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · exact (Constructions.ECBCPRF.toOuterMeasure_le_add_flag p₁ p₂ hagree {true}).trans
      (add_le_add le_rfl hflag)
  · rw [← Constructions.ECBCPRF.toOuterMeasure_flag_eq p₁ p₂ hagree] at hflag
    exact (Constructions.ECBCPRF.toOuterMeasure_le_add_flag p₂ p₁ (fun a t => (hagree a t).symm)
      {true}).trans (add_le_add le_rfl hflag)

/-- **The duplex over a secret random permutation.** For every adversary with at most `σ`
absorb calls, the advantage in distinguishing the duplex over a uniformly random permutation
of `R × C` (not available to the adversary) from the ideal duplex is at most
`σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`. -/
theorem dAdvantage_le (B : OracleAdv (Option R) (R × C) Bool) (σ : ℕ)
    (hB : B.IsQueryBoundBy costSome σ) :
    Advantage (dPermGame B) (dIdealGame B) ≤
      ((σ * (σ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (R × C) +
        ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C := by
  rw [dPermGame_eq]
  refine (advantage_triangle _ (rfGame (OracleAdv.mapQuery blockInput
    (pathAdv B))) _).trans (add_le_add ?_ (rfGame_pathAdv_advantage_le B σ hB))
  rw [advantage_comm]
  exact rf_idealPerm_advantage_le _ σ
    (OracleAdv.isQueryBound_mapQuery _ (isQueryBound_pathAdv B σ hB))

end Path

/-! ## Answering permutation queries with a fixed permutation -/

section WithPerm

variable [AddCommGroup R] [AddCommGroup C]

/-- The program answering a keyed-duplex query with duplex queries only, the permutation
queries answered by `π`. -/
def kdPermImpl (π : Equiv.Perm (R × C)) : KDQuery R C → OracleAdv (Option R) (R × C) (R × C)
  | .inl d => .query d .ret
  | .inr q => .ret (permAnswer π q)

/-- `A` with its permutation queries answered by `π`. -/
def kdWithPerm (π : Equiv.Perm (R × C)) (A : OracleAdv (KDQuery R C) (R × C) Bool) :
    OracleAdv (Option R) (R × C) Bool :=
  OracleAdv.subst (kdPermImpl π) A

omit [AddCommGroup R] [AddCommGroup C] in
theorem isQueryBoundBy_kdWithPerm (π : Equiv.Perm (R × C))
    (A : OracleAdv (KDQuery R C) (R × C) Bool) (σ : ℕ) (hA : A.IsQueryBoundBy costAbs σ) :
    (kdWithPerm π A).IsQueryBoundBy costSome σ := by
  refine OracleAdv.isQueryBoundBy_subst costAbs costSome (fun d => ?_) hA
  rcases d with (_ | b) | q <;> query_bound [kdPermImpl, costAbs, costSome]

theorem run_hyb_kdWithPerm (σ π : Equiv.Perm (R × C)) (A : OracleAdv (KDQuery R C) (R × C) Bool) :
    (OracleAdv.run (fun s q => PMF.pure (hStep (σ, π) s q)) A 0).map Prod.fst =
      (OracleAdv.run (fun s d => PMF.pure (dStep (σ : R × C → R × C) s d)) (kdWithPerm π A) 0).map
        Prod.fst := by
  have hO : (fun s q => OracleAdv.run (fun s d => PMF.pure (dStep (σ : R × C → R × C) s d))
      (kdPermImpl π q) s) = fun s q => PMF.pure (hStep (σ, π) s q) := by
    funext s q
    rcases q with d | q <;> simp [kdPermImpl, hStep]
  rw [kdWithPerm, OracleAdv.run_subst, hO]

theorem run_ideal_kdWithPerm [DecidableEq R] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (π : Equiv.Perm (R × C)) (A : OracleAdv (KDQuery R C) (R × C) Bool) :
    (OracleAdv.run (kdIdealOracle π) A ([], emptyTable)).map Prod.fst =
      (OracleAdv.run idealDuplex (kdWithPerm π A) ([], emptyTable)).map Prod.fst := by
  have hO : (fun st q => OracleAdv.run idealDuplex (kdPermImpl π q) st) = kdIdealOracle π := by
    funext st q
    rcases q with d | q <;> simp [kdPermImpl, kdIdealOracle]
  rw [kdWithPerm, OracleAdv.run_subst, hO]

end WithPerm

/-! ## The keyed-duplex bound -/

section Bound

variable [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R]
  [Fintype C] [Nonempty R] [Nonempty C]

/-- **The keyed duplex in the ideal permutation model.** Let `c + c = 0` for all `c : C`. For
every adversary with at most `σ` absorb calls and at most `p` permutation queries (forward or
inverse), the advantage in distinguishing the keyed duplex with uniform key in `C`, whose
absorb calls answer the state plus `(0, k)`, and public uniform permutation from the ideal
duplex with the same public permutation is at most
`2σp / |C| + σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`. -/
theorem kdAdvantage_le (hC : ∀ c : C, c + c = 0) (A : OracleAdv (KDQuery R C) (R × C) Bool)
    (σ p : ℕ) (hσ : A.IsQueryBoundBy costAbs σ) (hp : A.IsQueryBoundBy costPub p) :
    Advantage (kdRealGame A) (kdIdealGame A) ≤
      ((2 * σ * p : ℕ) : ℝ≥0∞) / Fintype.card C +
        (((σ * (σ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (R × C) +
          ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C) := by
  refine (advantage_triangle _ (kdHybGame A) _).trans (add_le_add ?_ ?_)
  · rw [← emRealGameOf_kdEmReduction hC, ← emIdealGame_kdEmReduction]
    exact emAdvantageOf_le _ prod_zero_injective (kdEmReduction A) σ p
      (isQueryBoundBy_kdEmReduction_costE A σ hσ) (isQueryBoundBy_kdEmReduction_costP A p hp)
  · have hswap : kdHybGame A = liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
        (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun σ =>
          (OracleAdv.run (fun s d => PMF.pure (dStep (σ : R × C → R × C) s d))
            (kdWithPerm π A) 0).map Prod.fst) := by
      rw [kdHybGame, PMF.bind_comm]
      simp only [run_hyb_kdWithPerm]
    have hideal : kdIdealGame A = liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind
        fun π => (OracleAdv.run idealDuplex (kdWithPerm π A) ([], emptyTable)).map Prod.fst) := by
      rw [kdIdealGame]
      simp only [run_ideal_kdWithPerm]
    rw [hswap, hideal]
    refine advantage_liftPMF_bind_le _ _ _ _ fun π => ?_
    exact dAdvantage_le (kdWithPerm π A) σ (isQueryBoundBy_kdWithPerm π A σ hσ)

end Bound

end CatCrypt.Crypto.IdealModels.KeyedDuplex
