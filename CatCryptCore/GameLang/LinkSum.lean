/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkStop
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.AutoDispatchExt
import CatCryptCore.Tactics.DeriveReduction

/-!
# Indexed sums of keyed games

The indexed sum `KeyedGame.isum K` of a family `K i` of keyed games over a name type `ι` answers
a query `⟨i, q⟩` by the game `K i`. Its state is the dependent product over the names of the
component states, each with the key of its component, which the sum draws at the first query of
that name. The sum has no key of its own, so it is defined at every name type, finite or not.

Three laws relate the sum to its components.

* Replacement at one index: the advantage between `isum K` and `isum K'`, for families that
  agree outside the name `i`, is the advantage between `K i` and `K' i` of the reduction
  `isumRed i` that answers the queries of the other names itself.
* Split by a predicate `P` on names: a run against `isum K` is a run against the binary sum
  of the sum over the names satisfying `P` and the sum over the rest, through the state
  bijection `isumSplitSt P` and the relabelling `isumSplitQ P`, `isumJoinA P` of queries and
  answers. The statement is on runs from every state, so it holds under any judge of the final
  state.
* Footprint frame: a program whose queries name only components in `S` (`OracleAdv.QueriesIn
  S`) runs against `isum K` as its restriction `OracleAdv.restrictQueries` runs against the sum
  over `S`, and leaves the components outside `S` unchanged.

## Main definitions

* `KeyedGame.isum` — the indexed sum, with `lazyStep` the step of one component
* `isumSim`, `isumRed` — the reduction of an adversary of the sum to one component
* `isumSplitQ`, `isumJoinA`, `isumSplitSt` — the relabelling of a split
* `OracleAdv.QueriesIn`, `OracleAdv.restrictQueries` — the footprint of a program and its
  restriction to it

## Main results

* `KeyedGame.accept_isum`, `KeyedGame.advantage_isum`, `KeyedGame.advantage_isum_update` —
  replacement at one index
* `OracleAdv.run_isum_split`, `KeyedGame.accept_isum_split`,
  `KeyedGame.advantage_isum_split` — the split by a predicate
* `OracleAdv.run_isum_frame`, `OracleAdv.run_isum_frame_support` — the footprint frame
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## The indexed sum -/

section ISum

/-- **The step of a component with a lazily drawn key**: the key in the state, or a fresh one
drawn from the key distribution when the state has none, then the oracle at that key. -/
noncomputable def lazyStep {Q₀ A₀ : Type} (G : KeyedGame Q₀ A₀) (s : Option G.Key × G.State)
    (q : Q₀) : PMF (A₀ × (Option G.Key × G.State)) :=
  (s.1.elim G.keyDist PMF.pure).bind fun k => (G.oracle k s.2 q).map fun r => (r.1, (some k, r.2))

variable {ι : Type} [DecidableEq ι] {Q A : ι → Type}

/-- The state of the indexed sum: at each name, the key drawn so far and the state of that
component. -/
abbrev isumState (K : (i : ι) → KeyedGame (Q i) (A i)) : Type :=
  (i : ι) → Option (K i).Key × (K i).State

/-- The oracle of the indexed sum: a query `⟨i, q⟩` is a step of the component `i`. -/
noncomputable def isumOracle (K : (i : ι) → KeyedGame (Q i) (A i)) (s : isumState K)
    (d : Σ i, Q i) : PMF ((Σ i, A i) × isumState K) :=
  (lazyStep (K d.1) (s d.1) d.2).map fun r => (⟨d.1, r.1⟩, Function.update s d.1 r.2)

/-- **The indexed sum of keyed games**: the states of all components, with keys drawn at the
first query of each name, and each query answered by the component it names. -/
noncomputable abbrev _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.isum
    (K : (i : ι) → KeyedGame (Q i) (A i)) : KeyedGame (Σ i, Q i) (Σ i, A i) where
  Key := Unit
  State := isumState K
  keyDist := PMF.pure ()
  oracle _ := isumOracle K
  init i := (none, (K i).init)

omit [DecidableEq ι] in
/-- The restriction to the names satisfying `P` of an update at such a name is the update of
the restriction. -/
theorem restrict_update_of {F : ι → Type} [DecidableEq ι] {P : ι → Prop} (s : ∀ i, F i)
    (j : ι) (h : P j) (v : F j) :
    (fun l : {l // P l} => Function.update s j v l.1) =
      Function.update (fun l : {l // P l} => s l.1) ⟨j, h⟩ v :=
  Function.update_comp_eq_of_injective' s Subtype.val_injective ⟨j, h⟩ v

omit [DecidableEq ι] in
/-- The restriction to the names satisfying `P` of an update at another name is the
restriction. -/
theorem restrict_update_of_not {F : ι → Type} [DecidableEq ι] {P : ι → Prop} (s : ∀ i, F i)
    (j : ι) (h : ¬P j) (v : F j) :
    (fun l : {l // P l} => Function.update s j v l.1) = fun l : {l // P l} => s l.1 :=
  Function.update_comp_eq_of_forall_ne' s v fun l e => h (e ▸ l.2)

/-! ## Replacement at one index -/

/-- **The simulation of the names other than `i`**: run `B`, ask its queries at `i`, and answer
the queries of the other names by the steps of the family `L` from the state `r`. -/
noncomputable def isumSim {α : Type} (i : ι) (L : (j : {j // j ≠ i}) → KeyedGame (Q j) (A j)) :
    OracleAdv (Σ j, Q j) (Σ j, A j) α → isumState L → OracleAdv (Q i) (A i) α
  | .ret a, _ => .ret a
  | .rand p f, r => .rand p fun x => isumSim i L (f x) r
  | .query ⟨j, q⟩ f, r =>
    if h : j = i then .query (h ▸ q) fun a => isumSim i L (f ⟨i, a⟩) r
    else .rand (lazyStep (L ⟨j, h⟩) (r ⟨j, h⟩) q) fun x =>
      isumSim i L (f ⟨j, x.1⟩) (Function.update r ⟨j, h⟩ x.2)

/-- **The reduction of an adversary of the indexed sum to the component `i`**: the simulation
of the other names from their initial states. -/
noncomputable def isumRed {α : Type} (i : ι) (L : (j : {j // j ≠ i}) → KeyedGame (Q j) (A j))
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) α) : OracleAdv (Q i) (A i) α :=
  isumSim i L B fun j => (none, (L j).init)

time_cert_try derive_reduction isumRed

/-- A run of the indexed sum whose component `i` holds the key `k` is a run of the simulation
against `K i` at `k`. -/
theorem OracleAdv.run_isum_sim {α : Type} (K : (i : ι) → KeyedGame (Q i) (A i)) (i : ι)
    (k : (K i).Key) (B : OracleAdv (Σ j, Q j) (Σ j, A j) α) :
    ∀ s : isumState K, (s i).1 = some k →
      (OracleAdv.run ((KeyedGame.isum K).oracle ()) B s).map Prod.fst =
        (OracleAdv.run ((K i).oracle k) (isumSim i (fun j => K j.1) B fun j => s j.1)
          (s i).2).map Prod.fst := by
  induction B with
  | ret a => intro s _; simp [isumSim, PMF.pure_map]
  | rand p f ih =>
    intro s hs
    simp only [isumSim, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x s hs)
  | query d f ih =>
    intro s hs
    obtain ⟨j, q⟩ := d
    by_cases h : j = i
    · subst h
      simp only [OracleAdv.run_query, isumSim, dite_true, KeyedGame.isum, isumOracle, lazyStep, hs,
        Option.elim_some, PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine congrArg _ (funext fun r => ?_)
      simp only [Function.comp_apply]
      rw [ih _ _ (by simp), Function.update_self, restrict_update_of_not s j (fun e => e rfl)]
    · simp only [OracleAdv.run_query, isumSim, dite_eq_right h, OracleAdv.run_rand, KeyedGame.isum,
        isumOracle, PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun x => ?_)
      simp only [Function.comp_apply]
      rw [ih _ _ (by rw [Function.update_of_ne (Ne.symm h)]; exact hs),
        Function.update_of_ne (Ne.symm h), restrict_update_of s j h]

/-- A run of the indexed sum from a state without a key at `i` is the run from that state with
a key drawn for `i` first. -/
theorem OracleAdv.run_isum_lazy {α : Type} (K : (i : ι) → KeyedGame (Q i) (A i)) (i : ι)
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) α) :
    ∀ s : isumState K, (s i).1 = none →
      (OracleAdv.run ((KeyedGame.isum K).oracle ()) B s).map Prod.fst =
        (K i).keyDist.bind fun k =>
          (OracleAdv.run ((KeyedGame.isum K).oracle ()) B
            (Function.update s i (some k, (s i).2))).map Prod.fst := by
  induction B with
  | ret a => intro s _; simp [PMF.pure_map]
  | rand p f ih =>
    intro s hs
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm (K i).keyDist]
    exact congrArg _ (funext fun x => ih x s hs)
  | query d f ih =>
    intro s hs
    obtain ⟨j, q⟩ := d
    by_cases h : j = i
    · subst h
      simp only [OracleAdv.run_query, KeyedGame.isum, isumOracle, lazyStep, hs, Option.elim_none,
        Option.elim_some, Function.update_self, Function.update_idem, PMF.pure_bind, PMF.map_bind,
        PMF.bind_map, PMF.bind_bind, PMF.map_comp]
    · simp only [OracleAdv.run_query, KeyedGame.isum, isumOracle, PMF.map_bind, PMF.bind_map,
        Function.comp_def, Function.update_of_ne h]
      rw [PMF.bind_comm (K i).keyDist]
      refine congrArg _ (funext fun x => ?_)
      rw [ih _ _ (by rw [Function.update_of_ne (Ne.symm h)]; exact hs)]
      refine congrArg _ (funext fun k => ?_)
      rw [Function.update_of_ne (Ne.symm h), Function.update_comm h]

/-- **The acceptance of an indexed sum** is the acceptance in the component `i` of the
reduction that answers the other names itself. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.accept_isum
    (K : (i : ι) → KeyedGame (Q i) (A i)) (i : ι) (B : OracleAdv (Σ j, Q j) (Σ j, A j) Bool) :
    (KeyedGame.isum K).accept B = (K i).accept (isumRed i (fun j => K j.1) B) := by
  unfold KeyedGame.accept
  rw [show (KeyedGame.isum K).keyDist = PMF.pure () from rfl, PMF.pure_bind,
    OracleAdv.run_isum_lazy K i B _ rfl]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun k => ?_))
  rw [OracleAdv.run_isum_sim K i k B _ (by simp)]
  simp only [Function.update_self]
  rw [restrict_update_of_not _ i (fun e => e rfl)]
  rfl

/-- **Replacement at one index.** For two families that agree outside the name `i`, the
advantage between their indexed sums is the advantage between the components at `i` of the
reduction that answers the other names. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_isum
    (K K' : (i : ι) → KeyedGame (Q i) (A i)) (i : ι) (hK : ∀ j, j ≠ i → K' j = K j)
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) Bool) :
    KeyedGame.advantage (KeyedGame.isum K) (KeyedGame.isum K') B =
      KeyedGame.advantage (K i) (K' i) (isumRed i (fun j => K j.1) B) := by
  have hL : (fun j : {j // j ≠ i} => K' j.1) = fun j : {j // j ≠ i} => K j.1 :=
    funext fun (j : {j // j ≠ i}) => hK j.1 j.2
  unfold KeyedGame.advantage
  rw [KeyedGame.accept_isum K i, KeyedGame.accept_isum K' i, hL]

/-- **The indexed sum with the component `i` replaced by `G`**: the advantage is that of `K i`
and `G` at the reduction that answers the other names. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_isum_update
    (K : (i : ι) → KeyedGame (Q i) (A i)) (i : ι) (G : KeyedGame (Q i) (A i))
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) Bool) :
    KeyedGame.advantage (KeyedGame.isum K) (KeyedGame.isum (Function.update K i G)) B =
      KeyedGame.advantage (K i) G (isumRed i (fun j => K j.1) B) := by
  rw [KeyedGame.advantage_isum K (Function.update K i G) i
    (fun j hj => Function.update_of_ne hj G K), Function.update_self]

/-! ## The split by a predicate on names -/

variable (P : ι → Prop) [DecidablePred P]

/-- The query of a split sum: a query of a name satisfying `P` goes left, the others right. -/
def isumSplitQ : (Σ i, Q i) → (Σ j : {j // P j}, Q j.1) ⊕ (Σ j : {j // ¬P j}, Q j.1)
  | ⟨i, q⟩ => if h : P i then .inl ⟨⟨i, h⟩, q⟩ else .inr ⟨⟨i, h⟩, q⟩

/-- The answer of a split sum read as an answer of the indexed sum. -/
def isumJoinA : (Σ j : {j // P j}, A j.1) ⊕ (Σ j : {j // ¬P j}, A j.1) → Σ i, A i
  | .inl a => ⟨a.1.1, a.2⟩
  | .inr a => ⟨a.1.1, a.2⟩

/-- The state of a split sum: the components at the names satisfying `P` and the others. -/
def isumSplitSt (K : (i : ι) → KeyedGame (Q i) (A i)) (s : isumState K) :
    isumState (fun j : {j // P j} => K j.1) × isumState (fun j : {j // ¬P j} => K j.1) :=
  (fun j => s j.1, fun j => s j.1)

/-- **The split of a run.** A run against the indexed sum is, through the state bijection
`isumSplitSt P`, the run of the relabelled program against the binary sum of the sum over the
names satisfying `P` and the sum over the others. -/
theorem OracleAdv.run_isum_split {α : Type} (K : (i : ι) → KeyedGame (Q i) (A i))
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) α) (s : isumState K) :
    (OracleAdv.run ((KeyedGame.isum K).oracle ()) B s).map (Prod.map id (isumSplitSt P K)) =
      OracleAdv.run (((KeyedGame.isum fun j : {j // P j} => K j.1).sum
          (KeyedGame.isum fun j : {j // ¬P j} => K j.1)).oracle ((), ()))
        (B.mapQueryAnswer (isumSplitQ P) (isumJoinA P)) (isumSplitSt P K s) := by
  rw [OracleAdv.run_mapQueryAnswer]
  refine OracleAdv.run_map_state_of_inv _ _ (isumSplitSt P K) (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun s d _ => ?_) B s trivial
  obtain ⟨i, q⟩ := d
  by_cases h : P i
  · simp only [isumSplitQ, h, dite_true, KeyedGame.sum, KeyedGame.isum, isumOracle, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun r => ?_)
    simp only [Function.comp_apply, Prod.map, id, isumJoinA, isumSplitSt, restrict_update_of s i h,
      restrict_update_of_not s i (P := fun j => ¬P j) (not_not_intro h)]
  · simp only [isumSplitQ, h, dite_false, KeyedGame.sum, KeyedGame.isum, isumOracle, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun r => ?_)
    simp only [Function.comp_apply, Prod.map, id, isumJoinA, isumSplitSt,
      restrict_update_of_not s i h, restrict_update_of s i (P := fun j => ¬P j) h]

/-- **The acceptance of a split sum**: the acceptance of the indexed sum is that of the
relabelled program in the binary sum of the two parts. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.accept_isum_split
    (K : (i : ι) → KeyedGame (Q i) (A i)) (B : OracleAdv (Σ j, Q j) (Σ j, A j) Bool) :
    (KeyedGame.isum K).accept B =
      ((KeyedGame.isum fun j : {j // P j} => K j.1).sum
          (KeyedGame.isum fun j : {j // ¬P j} => K j.1)).accept
        (B.mapQueryAnswer (isumSplitQ P) (isumJoinA P)) := by
  have h := congrArg (PMF.map Prod.fst)
    (OracleAdv.run_isum_split P K B (KeyedGame.isum K).init)
  rw [PMF.map_comp] at h
  unfold KeyedGame.accept
  rw [show (KeyedGame.isum K).keyDist = PMF.pure () from rfl, PMF.pure_bind]
  change _ = (((PMF.pure ()).bind fun k => (PMF.pure ()).map fun g => (k, g)).bind fun kg => _) true
  rw [PMF.pure_bind, PMF.pure_map, PMF.pure_bind]
  exact congrArg (fun p : PMF Bool => p true) h

/-- **Replacement of the names outside `P`.** For two families that agree at the names
satisfying `P`, the advantage between their indexed sums is the advantage between the sums over
the other names of the reduction that answers the names satisfying `P`. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_isum_split
    (K K' : (i : ι) → KeyedGame (Q i) (A i)) (hK : ∀ j, P j → K' j = K j)
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) Bool) :
    KeyedGame.advantage (KeyedGame.isum K) (KeyedGame.isum K') B =
      KeyedGame.advantage (KeyedGame.isum fun j : {j // ¬P j} => K j.1)
        (KeyedGame.isum fun j : {j // ¬P j} => K' j.1)
        (sumRed (KeyedGame.isum fun j : {j // P j} => K j.1)
          (B.mapQueryAnswer (isumSplitQ P) (isumJoinA P))) := by
  have hL : (fun j : {j // P j} => K' j.1) = fun j : {j // P j} => K j.1 :=
    funext fun (j : {j // P j}) => hK j.1 j.2
  unfold KeyedGame.advantage
  rw [KeyedGame.accept_isum_split P K, KeyedGame.accept_isum_split P K', hL]
  exact KeyedGame.advantage_sum _ _ _ _

/-! ## The footprint frame -/

variable (S : ι → Prop) [DecidablePred S]

/-- **The footprint of a program**: every query of `p` names a component in `S`. -/
def _root_.CatCrypt.Crypto.OracleAdv.QueriesIn {R β : Type} :
    OracleAdv (Σ i, Q i) R β → Prop
  | .ret _ => True
  | .rand _ f => ∀ x, QueriesIn (f x)
  | .query d f => S d.1 ∧ ∀ r, QueriesIn (f r)

/-- **The restriction of a program to its footprint**: the program with each query asked of
the sum over `S`. -/
def _root_.CatCrypt.Crypto.OracleAdv.restrictQueries {β : Type} :
    (p : OracleAdv (Σ i, Q i) (Σ i, A i) β) → p.QueriesIn S →
      OracleAdv (Σ j : {j // S j}, Q j.1) (Σ j : {j // S j}, A j.1) β
  | .ret b, _ => .ret b
  | .rand p f, h => .rand p fun x => restrictQueries (f x) (h x)
  | .query d f, h => .query ⟨⟨d.1, h.1⟩, d.2⟩ fun a =>
      restrictQueries (f ⟨a.1.1, a.2⟩) (h.2 _)

/-- The state of the indexed sum with the components in `S` taken from `t`. -/
def isumMerge (K : (i : ι) → KeyedGame (Q i) (A i))
    (t : isumState fun j : {j // S j} => K j.1) (s : isumState K) : isumState K :=
  fun i => if hi : S i then t ⟨i, hi⟩ else s i

/-- **The footprint frame.** A program whose queries name only components in `S` runs against
the indexed sum as its restriction runs against the sum over `S`, and the components outside
`S` keep their values. -/
theorem OracleAdv.run_isum_frame {α : Type} (K : (i : ι) → KeyedGame (Q i) (A i))
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) α) (hB : B.QueriesIn S) (s : isumState K) :
    OracleAdv.run ((KeyedGame.isum K).oracle ()) B s =
      (OracleAdv.run ((KeyedGame.isum fun j : {j // S j} => K j.1).oracle ())
        (B.restrictQueries S hB) fun j => s j.1).map
          fun x => (x.1, isumMerge S K x.2 s) := by
  induction B generalizing s with
  | ret a =>
    simp only [OracleAdv.restrictQueries, OracleAdv.run_ret, PMF.pure_map]
    refine congrArg (fun t => PMF.pure (a, t)) (funext fun l => ?_)
    simp only [isumMerge]
    split_ifs <;> rfl
  | rand p f ih =>
    simp only [OracleAdv.restrictQueries, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x (hB x) s)
  | query d f ih =>
    obtain ⟨i, q⟩ := d
    simp only [OracleAdv.restrictQueries, OracleAdv.run_query, KeyedGame.isum, isumOracle,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun x => ?_)
    rw [ih _ (hB.2 _) (Function.update s i x.2), restrict_update_of s i hB.1]
    refine congrArg (fun g => PMF.map g _) (funext fun y => Prod.ext rfl (funext fun l => ?_))
    simp only [isumMerge]
    split_ifs with hl
    · rfl
    · exact Function.update_of_ne (fun e : l = i => hl (e ▸ hB.1)) _ _

omit [DecidablePred S] in
/-- A program whose queries name only components in `S` leaves the components outside `S`
unchanged. -/
theorem OracleAdv.run_isum_frame_support {α : Type} (K : (i : ι) → KeyedGame (Q i) (A i))
    (B : OracleAdv (Σ j, Q j) (Σ j, A j) α) (hB : B.QueriesIn S) (s : isumState K) :
    ∀ y ∈ (OracleAdv.run ((KeyedGame.isum K).oracle ()) B s).support, ∀ j, ¬S j →
      y.2 j = s j := by
  classical
  intro y hy j hj
  rw [OracleAdv.run_isum_frame S K B hB s, PMF.support_map] at hy
  obtain ⟨x, -, rfl⟩ := hy
  simp [isumMerge, hj]

end ISum

/-! ## Two names -/

example (Q A : Bool → Type) (K : (b : Bool) → KeyedGame (Q b) (A b))
    (G : KeyedGame (Q false) (A false))
    (B : OracleAdv (Σ b, Q b) (Σ b, A b) Bool) :
    KeyedGame.advantage (KeyedGame.isum K) (KeyedGame.isum (Function.update K false G)) B =
      KeyedGame.advantage (K false) G (isumRed false (fun j => K j.1) B) :=
  KeyedGame.advantage_isum_update K false G B

example (Q A : Bool → Type) (K : (b : Bool) → KeyedGame (Q b) (A b)) (q : Q true)
    (s : isumState K) :
    ∀ y ∈ (OracleAdv.run ((KeyedGame.isum K).oracle ())
        (.query ⟨true, q⟩ fun _ => .ret ()) s).support, y.2 false = s false :=
  fun y hy => OracleAdv.run_isum_frame_support (· = true) K (.query ⟨true, q⟩ fun _ => .ret ())
    ⟨rfl, fun _ => trivial⟩ s y hy false Bool.false_ne_true

end CatCrypt.GameLang
