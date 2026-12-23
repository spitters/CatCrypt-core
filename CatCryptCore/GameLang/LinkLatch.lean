/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkSum
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# The end of a game as a latch

The latch `latch K w dead` of a keyed game `K` is `K` seen through the protocol `latchProt w
dead`: it forwards queries to `K` until an answer `a` with `w a = some b`, and answers `dead b`
to every query after it without asking `K`. The end of the game (an abort or a win) is a latch
over a sum of components, and the replacement of one component under the latch is the
replacement in the indexed sum of the reduction through the latch.

## Main definitions

* `latchProt`, `latch` — the latch protocol and the latch of a keyed game
* `NoQuery`, `StopsAt` — programs without queries, and programs that ask nothing after an
  answer that ends the game
* `latchSumSim` — the simulator of the right summand of a binary sum under a shared end

## Main results

* `advantage_latch_isum_update` — replacement of one component under the latch
* `run_latch_dead` — an ended latch keeps its state
* `simRed_latch_stopsAt`, `isumRed_stopsAt` — no query after the end
* `accept_latch_latch` — the end is duplicable
* `accept_latch_sum` — the latch of a binary sum is the left game under `latchSumSim`
* `accept_latch_isum_split` — the latch commutes with the split of an indexed sum
* `run_latch_isum_split_flag` — the same, run by run, for the flag of a flagged indexed sum
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

section Latch

variable {Q R : Type}

/-- **The latch protocol**: it forwards queries until an answer `a` with `w a = some b`, and
answers `dead b` to every query after it. -/
def latchProt (w : R → Option Bool) (dead : Bool → R) : OProt (Option Bool) Q R Q R where
  init := none
  step d q :=
    match d with
    | some b => .ret (some b, dead b)
    | none => .query q fun a => .ret (w a, a)

/-- **The latch of a keyed game**: the game under `latchProt`. Its state is the end of the game
and the state of `K`. -/
noncomputable abbrev latch (K : KeyedGame Q R) (w : R → Option Bool) (dead : Bool → R) :
    KeyedGame Q R :=
  K.over (latchProt w dead)

/-- A program without queries. -/
def NoQuery {β : Type} : OracleAdv Q R β → Prop
  | .ret _ => True
  | .rand _ f => ∀ x, NoQuery (f x)
  | .query _ _ => False

/-- A program that asks nothing after an answer satisfying `w`. -/
def StopsAt (w : R → Bool) {β : Type} : OracleAdv Q R β → Prop
  | .ret _ => True
  | .rand _ f => ∀ x, StopsAt w (f x)
  | .query _ f => ∀ a, (w a = true → NoQuery (f a)) ∧ (w a = false → StopsAt w (f a))

/-- A program without queries asks nothing after any answer. -/
theorem NoQuery.stopsAt {w : R → Bool} {β : Type} {B : OracleAdv Q R β} (h : NoQuery B) :
    StopsAt w B := by
  induction B with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x (h x)
  | query q f ih => exact h.elim

/-- **Replacement of one component under the latch.** The advantage between the latches of two
indexed sums that differ at the name `i` is the advantage between the components at `i` of the
reduction through the latch and `isumRed`. -/
theorem advantage_latch_isum_update {ι : Type} [DecidableEq ι] {Qi Ai : ι → Type}
    (K : (i : ι) → KeyedGame (Qi i) (Ai i)) (i : ι) (G : KeyedGame (Qi i) (Ai i))
    (w : (Σ i, Ai i) → Option Bool) (dead : Bool → Σ i, Ai i)
    (B : OracleAdv (Σ j, Qi j) (Σ j, Ai j) Bool) :
    KeyedGame.advantage (latch (KeyedGame.isum K) w dead)
        (latch (KeyedGame.isum (Function.update K i G)) w dead) B =
      KeyedGame.advantage (K i) G
        (isumRed i (fun j => K j.1) ((latchProt w dead).simRed B)) := by
  rw [KeyedGame.advantage_over, KeyedGame.advantage_isum_update]

/-- The oracle of a latch that has not ended asks the game and records the end of its answer. -/
theorem simOracle_latch_none {S : Type} (w : R → Option Bool) (dead : Bool → R)
    (O : S → Q → PMF (R × S)) (s : S) (q : Q) :
    OracleAdv.simOracle (latchProt w dead).impl O (none, s) q =
      (O s q).map fun r => (r.1, (w r.1, r.2)) := by
  simp [OracleAdv.simOracle, OProt.impl, latchProt, OracleAdv.bind, PMF.map_bind, PMF.pure_map]
  rfl

/-- The oracle of an ended latch answers `dead b` and keeps its state. -/
theorem simOracle_latch_some {S : Type} (w : R → Option Bool) (dead : Bool → R)
    (O : S → Q → PMF (R × S)) (b : Bool) (s : S) (q : Q) :
    OracleAdv.simOracle (latchProt w dead).impl O (some b, s) q =
      PMF.pure (dead b, (some b, s)) := by
  simp only [OracleAdv.simOracle, OProt.impl, latchProt, OracleAdv.bind, OracleAdv.run_ret,
    PMF.pure_map]

/-- **An ended latch stays ended** and does not reach the game under it. -/
theorem run_latch_dead (K : KeyedGame Q R) (w : R → Option Bool) (dead : Bool → R) (k : K.Key)
    {β : Type} (B : OracleAdv Q R β) (b : Bool) (s : K.State) :
    ∀ y ∈ (OracleAdv.run ((latch K w dead).oracle k) B (some b, s)).support,
      y.2 = (some b, s) := by
  refine OracleAdv.run_support_inv (OracleAdv.simOracle (latchProt w dead).impl (K.oracle k))
    (fun t => t = (some b, s)) ?_ B _ rfl
  rintro t q x rfl hx
  rw [simOracle_latch_some, PMF.support_pure] at hx
  rw [hx]

/-- The simulation through an ended latch asks no query. -/
theorem noQuery_simulate_latch_some (w : R → Option Bool) (dead : Bool → R)
    (B : OracleAdv Q R Bool) (b : Bool) :
    NoQuery (((OracleAdv.simulate (latchProt w dead).impl B (some b)).bind
      fun x => .ret x.1)) := by
  induction B with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x
  | query q f ih =>
    simpa [OracleAdv.simulate, OProt.impl, latchProt, OracleAdv.bind] using ih (dead b)

/-- **The reduction through the latch asks nothing after the end.** -/
theorem simRed_latch_stopsAt (w : R → Option Bool) (dead : Bool → R)
    (B : OracleAdv Q R Bool) :
    StopsAt (fun a => (w a).isSome) ((latchProt w dead).simRed B) := by
  suffices h : ∀ d : Option Bool, d = none →
      StopsAt (fun a => (w a).isSome)
        ((OracleAdv.simulate (latchProt w dead).impl B d).bind fun x => .ret x.1) from
    h none rfl
  induction B with
  | ret a => intro d _; trivial
  | rand p f ih => intro d hd x; exact ih x d hd
  | query q f ih =>
    rintro d rfl
    simp only [OracleAdv.simulate, OProt.impl, latchProt, OracleAdv.bind, StopsAt]
    intro a
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
      rw [hb]
      exact noQuery_simulate_latch_some w dead (f a) b
    · exact ih a _ (Option.not_isSome_iff_eq_none.mp (by simpa using h))

/-- An adversary without queries is simulated without queries. -/
theorem noQuery_isumSim {ι : Type} [DecidableEq ι] {Qi Ai : ι → Type} {α : Type} (i : ι)
    (Lf : (j : {j // j ≠ i}) → KeyedGame (Qi j) (Ai j))
    (B : OracleAdv (Σ j, Qi j) (Σ j, Ai j) α) (hB : NoQuery B) (r : isumState Lf) :
    NoQuery (isumSim i Lf B r) := by
  induction B with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x (hB x)
  | query q f ih => exact hB.elim

/-- **`isumRed` keeps the stop**: when `B` asks nothing after an answer that ends the game, its
reduction to the component `i` asks nothing after such an answer of that component. -/
theorem isumRed_stopsAt {ι : Type} [DecidableEq ι] {Qi Ai : ι → Type} (i : ι)
    (Lf : (j : {j // j ≠ i}) → KeyedGame (Qi j) (Ai j)) (w : (Σ i, Ai i) → Bool)
    (B : OracleAdv (Σ j, Qi j) (Σ j, Ai j) Bool) (hB : StopsAt w B) :
    StopsAt (fun a : Ai i => w ⟨i, a⟩) (isumRed i Lf B) := by
  unfold isumRed
  generalize (fun j => (none, (Lf j).init) : isumState Lf) = r
  induction B generalizing r with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x (hB x) r
  | query d f ih =>
    obtain ⟨j, q⟩ := d
    by_cases h : j = i
    · subst h
      simp only [isumSim, dite_true]
      intro a
      exact ⟨fun hw => (noQuery_isumSim j Lf _ ((hB ⟨j, a⟩).1 hw) r),
        fun hw => ih _ ((hB ⟨j, a⟩).2 hw) r⟩
    · simp only [isumSim, dite_eq_right h]
      intro x
      cases hw : w ⟨j, x.1⟩
      · exact ih _ ((hB _).2 hw) _
      · exact NoQuery.stopsAt (noQuery_isumSim i Lf _ ((hB _).1 hw) _)

/-- **The end of the game is duplicable**: a second latch over a latch changes nothing. -/
theorem accept_latch_latch (K : KeyedGame Q R) (w : R → Option Bool) (dead : Bool → R)
    (B : OracleAdv Q R Bool) :
    (latch (latch K w dead) w dead).accept B = (latch K w dead).accept B := by
  have hrun : ∀ {S : Type} (O : S → Q → PMF (R × S)) (s : S),
      (OracleAdv.run (OracleAdv.simOracle (latchProt w dead).impl
          (OracleAdv.simOracle (latchProt w dead).impl O)) B (none, (none, s))).map Prod.fst =
        (OracleAdv.run (OracleAdv.simOracle (latchProt w dead).impl O) B (none, s)).map
          Prod.fst := by
    intro S O s
    have h := OracleAdv.run_map_state_of_inv
      (OracleAdv.simOracle (latchProt w dead).impl
        (OracleAdv.simOracle (latchProt w dead).impl O))
      (OracleAdv.simOracle (latchProt w dead).impl O)
      (Prod.snd : Option Bool × (Option Bool × S) → Option Bool × S)
      (fun t => t.1 = t.2.1) ?inv ?step B (none, (none, s)) rfl
    · rw [← h, PMF.map_comp]
      rfl
    case inv =>
      rintro ⟨d, d', s⟩ q (rfl : d = d') x hx
      cases d with
      | none =>
        rw [simOracle_latch_none, simOracle_latch_none, PMF.map_comp, PMF.support_map] at hx
        obtain ⟨r, -, rfl⟩ := hx
        rfl
      | some b =>
        rw [simOracle_latch_some, PMF.support_pure] at hx
        rw [hx]
    case step =>
      rintro ⟨d, d', s⟩ q (rfl : d = d')
      cases d with
      | none =>
        rw [simOracle_latch_none, simOracle_latch_none, PMF.map_comp, PMF.map_comp]
        rfl
      | some b =>
        rw [simOracle_latch_some, simOracle_latch_some, PMF.pure_map]
        rfl
  unfold KeyedGame.accept
  exact congrArg (fun p : PMF Bool => p true)
    (congrArg _ (funext fun k => hrun (K.oracle k) K.init))

variable {Q₁ R₁ Q₂ R₂ : Type}

/-- **The simulator of the right summand under a shared end**: it answers the queries of the
right game `K₂` itself, with a key drawn at its first query, asks the queries of the left game,
and ends at the first answer of either side that ends the game. -/
noncomputable def latchSumSim (K₂ : KeyedGame Q₂ R₂) (w : R₁ ⊕ R₂ → Option Bool)
    (dead : Bool → R₁ ⊕ R₂) :
    OProt ((Option K₂.Key × K₂.State) × Option Bool) (Q₁ ⊕ Q₂) (R₁ ⊕ R₂) Q₁ R₁ where
  init := ((none, K₂.init), none)
  step t q :=
    match t.2 with
    | some b => .ret (t, dead b)
    | none =>
      match q with
      | .inl q₁ => .query q₁ fun a => .ret ((t.1, w (.inl a)), .inl a)
      | .inr q₂ => .rand (lazyStep K₂ t.1 q₂) fun r => .ret ((r.2, w (.inr r.1)), .inr r.1)

/-- The state of the simulator of the right summand and of the left game, read from the state
of the latch of a sum and the key `k₂` of the right game. -/
def latchSumSt {S₁ S₂ K₂ : Type} (k₂ : K₂) (t : Option Bool × (S₁ × S₂)) :
    ((Option K₂ × S₂) × Option Bool) × S₁ :=
  (((some k₂, t.2.2), t.1), t.2.1)

/-- An ended simulator of the right summand answers `dead b` and keeps its state. -/
theorem simOracle_latchSumSim_some {S : Type} (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂) (O : S → Q₁ → PMF (R₁ × S))
    (u : Option K₂.Key × K₂.State) (b : Bool) (s : S) (q : Q₁ ⊕ Q₂) :
    OracleAdv.simOracle (latchSumSim K₂ w dead).impl O ((u, some b), s) q =
      PMF.pure (dead b, ((u, some b), s)) := by
  simp only [OracleAdv.simOracle, OProt.impl, latchSumSim, OracleAdv.bind, OracleAdv.run_ret,
    PMF.pure_map]

/-- The simulator of the right summand asks a left query of the left game. -/
theorem simOracle_latchSumSim_inl {S : Type} (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂) (O : S → Q₁ → PMF (R₁ × S))
    (u : Option K₂.Key × K₂.State) (s : S) (q : Q₁) :
    OracleAdv.simOracle (latchSumSim K₂ w dead).impl O ((u, none), s) (.inl q) =
      (O s q).map fun r => (.inl r.1, ((u, w (.inl r.1)), r.2)) := by
  simp [OracleAdv.simOracle, OProt.impl, latchSumSim, OracleAdv.bind, PMF.map_bind,
    PMF.pure_map]
  rfl

/-- The simulator of the right summand answers a right query by the lazy step of the right
game. -/
theorem simOracle_latchSumSim_inr {S : Type} (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂) (O : S → Q₁ → PMF (R₁ × S))
    (u : Option K₂.Key × K₂.State) (s : S) (q : Q₂) :
    OracleAdv.simOracle (latchSumSim K₂ w dead).impl O ((u, none), s) (.inr q) =
      (lazyStep K₂ u q).map fun r => (.inr r.1, ((r.2, w (.inr r.1)), s)) := by
  simp [OracleAdv.simOracle, OProt.impl, latchSumSim, OracleAdv.bind, PMF.map_bind,
    PMF.pure_map]
  rfl

/-- A run of the latch of a sum at the keys `(k₁, k₂)` is, through `latchSumSt k₂`, a run of
the left game at `k₁` under the simulator of the right summand holding `k₂`. -/
theorem run_latch_sum_st {α : Type} (K₁ : KeyedGame Q₁ R₁) (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂) (k₁ : K₁.Key) (k₂ : K₂.Key)
    (B : OracleAdv (Q₁ ⊕ Q₂) (R₁ ⊕ R₂) α) (t : Option Bool × (K₁.State × K₂.State)) :
    (OracleAdv.run (OracleAdv.simOracle (latchProt w dead).impl ((K₁.sum K₂).oracle (k₁, k₂)))
        B t).map (Prod.map id (latchSumSt k₂)) =
      OracleAdv.run (OracleAdv.simOracle (latchSumSim K₂ w dead).impl (K₁.oracle k₁)) B
        (latchSumSt k₂ t) := by
  refine OracleAdv.run_map_state_of_inv _ _ _ (fun _ => True) (fun _ _ _ _ _ => trivial) ?_ B
    t trivial
  rintro ⟨d, s₁, s₂⟩ q -
  cases d with
  | none =>
    rw [simOracle_latch_none]
    cases q with
    | inl q =>
      simp only [latchSumSt]
      rw [simOracle_latchSumSim_inl]
      simp [PMF.map_comp]
      rfl
    | inr q =>
      simp only [latchSumSt]
      rw [simOracle_latchSumSim_inr]
      simp [lazyStep, PMF.map_comp]
      rfl
  | some b =>
    rw [simOracle_latch_some, PMF.pure_map]
    simp only [latchSumSt]
    rw [simOracle_latchSumSim_some]
    rfl

/-- A run of the left game under the simulator of the right summand, from a state without a key
of the right game, is the run with that key drawn first. -/
theorem run_latchSumSim_lazy {α : Type} (K₁ : KeyedGame Q₁ R₁) (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂) (k₁ : K₁.Key)
    (B : OracleAdv (Q₁ ⊕ Q₂) (R₁ ⊕ R₂) α) :
    ∀ (u : K₂.State) (d : Option Bool) (s : K₁.State),
      (OracleAdv.run (OracleAdv.simOracle (latchSumSim K₂ w dead).impl (K₁.oracle k₁)) B
          (((none, u), d), s)).map Prod.fst =
        K₂.keyDist.bind fun k₂ =>
          (OracleAdv.run (OracleAdv.simOracle (latchSumSim K₂ w dead).impl (K₁.oracle k₁)) B
            (((some k₂, u), d), s)).map Prod.fst := by
  induction B with
  | ret a => intro u d s; simp [PMF.pure_map]
  | rand p f ih =>
    intro u d s
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm K₂.keyDist]
    exact congrArg _ (funext fun x => ih x u d s)
  | query q f ih =>
    intro u d s
    cases d with
    | some b =>
      simp only [OracleAdv.run_query, simOracle_latchSumSim_some, PMF.pure_bind]
      exact ih _ u (some b) s
    | none =>
      cases q with
      | inl q =>
        simp only [OracleAdv.run_query, simOracle_latchSumSim_inl, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        rw [PMF.bind_comm K₂.keyDist]
        exact congrArg _ (funext fun r => ih _ _ _ _)
      | inr q =>
        simp only [OracleAdv.run_query, simOracle_latchSumSim_inr, lazyStep, Option.elim_none,
          Option.elim_some, PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
          PMF.map_comp, Function.comp_def]

/-- **A run through the reduction of a protocol** is the run of the program against the composite
oracle `simOracle R.impl O'`, with the state of `R` dropped from the outcome. -/
theorem run_simRed_state {τ E O Q' A' U : Type} (R : OProt τ E O Q' A') (O' : U → Q' → PMF (A' × U))
    (B : OracleAdv E O Bool) (u : U) :
    OracleAdv.run O' (R.simRed B) u =
      (OracleAdv.run (OracleAdv.simOracle R.impl O') B (R.init, u)).map fun x => (x.1, x.2.2) := by
  unfold OProt.simRed
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

/-- A run of the left game under the simulator of the right summand, from a state without a key
of the right game, is the run with that key drawn first, as far as the result and the state of the
left game are concerned. -/
theorem run_latchSumSim_lazy_state {α : Type} (K₁ : KeyedGame Q₁ R₁) (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂) (k₁ : K₁.Key)
    (B : OracleAdv (Q₁ ⊕ Q₂) (R₁ ⊕ R₂) α) :
    ∀ (u : K₂.State) (d : Option Bool) (s : K₁.State),
      (OracleAdv.run (OracleAdv.simOracle (latchSumSim K₂ w dead).impl (K₁.oracle k₁)) B
          (((none, u), d), s)).map (fun x => (x.1, x.2.2)) =
        K₂.keyDist.bind fun k₂ =>
          (OracleAdv.run (OracleAdv.simOracle (latchSumSim K₂ w dead).impl (K₁.oracle k₁)) B
            (((some k₂, u), d), s)).map (fun x => (x.1, x.2.2)) := by
  induction B with
  | ret a => intro u d s; simp [PMF.pure_map]
  | rand p f ih =>
    intro u d s
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm K₂.keyDist]
    exact congrArg _ (funext fun x => ih x u d s)
  | query q f ih =>
    intro u d s
    cases d with
    | some b =>
      simp only [OracleAdv.run_query, simOracle_latchSumSim_some, PMF.pure_bind]
      exact ih _ u (some b) s
    | none =>
      cases q with
      | inl q =>
        simp only [OracleAdv.run_query, simOracle_latchSumSim_inl, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        rw [PMF.bind_comm K₂.keyDist]
        exact congrArg _ (funext fun r => ih _ _ _ _)
      | inr q =>
        simp only [OracleAdv.run_query, simOracle_latchSumSim_inr, lazyStep, Option.elim_none,
          Option.elim_some, PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
          PMF.map_comp, Function.comp_def]

/-- **The latch of a sum is the left summand under the simulator of the right one.** The
simulator holds the end of the game and asks the left game nothing after it, so the left game
needs no latch of its own. -/
theorem accept_latch_sum (K₁ : KeyedGame Q₁ R₁) (K₂ : KeyedGame Q₂ R₂)
    (w : R₁ ⊕ R₂ → Option Bool) (dead : Bool → R₁ ⊕ R₂)
    (B : OracleAdv (Q₁ ⊕ Q₂) (R₁ ⊕ R₂) Bool) :
    (latch (K₁.sum K₂) w dead).accept B = (K₁.over (latchSumSim K₂ w dead)).accept B := by
  unfold KeyedGame.accept
  change ((K₁.keyDist.bind fun k₁ => K₂.keyDist.map fun k₂ => (k₁, k₂)).bind fun kg =>
      (OracleAdv.run (OracleAdv.simOracle (latchProt w dead).impl ((K₁.sum K₂).oracle kg)) B
        (none, (K₁.init, K₂.init))).map Prod.fst) true =
    (K₁.keyDist.bind fun k₁ =>
      (OracleAdv.run (OracleAdv.simOracle (latchSumSim K₂ w dead).impl (K₁.oracle k₁)) B
        (((none, K₂.init), none), K₁.init)).map Prod.fst) true
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun k₁ => ?_))
  rw [run_latchSumSim_lazy]
  refine congrArg _ (funext fun k₂ => ?_)
  have h := congrArg (PMF.map Prod.fst)
    (run_latch_sum_st K₁ K₂ w dead k₁ k₂ B (none, (K₁.init, K₂.init)))
  rw [PMF.map_comp] at h
  exact h

/-- **Relabelling commutes with the reduction through the latch**, when the relabelled latch
reads its end through the relabelling of answers and its dead answers relabel to those of the
latch. -/
theorem mapQueryAnswer_simRed_latch {Q R Q' R' : Type} (g : Q → Q') (h : R' → R)
    (w : R → Option Bool) (dead : Bool → R) (dead' : Bool → R') (hd : ∀ b, h (dead' b) = dead b)
    (B : OracleAdv Q R Bool) :
    ((latchProt w dead).simRed B).mapQueryAnswer g h =
      (latchProt (fun a => w (h a)) dead').simRed (B.mapQueryAnswer g h) := by
  unfold OProt.simRed
  suffices H : ∀ d : Option Bool,
      ((OracleAdv.simulate (latchProt w dead).impl B d).bind fun x => .ret x.1).mapQueryAnswer
          g h =
        (OracleAdv.simulate (latchProt (fun a => w (h a)) dead').impl (B.mapQueryAnswer g h)
          d).bind fun x => .ret x.1 from H none
  induction B with
  | ret a => intro d; rfl
  | rand p f ih =>
    intro d
    simp only [OracleAdv.simulate, OracleAdv.bind, OracleAdv.mapQueryAnswer, ih]
  | query q f ih =>
    intro d
    cases d with
    | none =>
      simp only [OracleAdv.simulate, OProt.impl, latchProt, OracleAdv.bind,
        OracleAdv.mapQueryAnswer]
      exact congrArg _ (funext fun r => ih _ _)
    | some b =>
      simp only [OracleAdv.simulate, OProt.impl, latchProt, OracleAdv.bind,
        OracleAdv.mapQueryAnswer, hd]
      exact ih _ _

/-- **The latch commutes with the split of an indexed sum.** -/
theorem accept_latch_isum_split {ι : Type} [DecidableEq ι] {Qi Ai : ι → Type} (P : ι → Prop)
    [DecidablePred P] (K : (i : ι) → KeyedGame (Qi i) (Ai i)) (w : (Σ i, Ai i) → Option Bool)
    (dead : Bool → Σ i, Ai i)
    (dead' : Bool → (Σ j : {j // P j}, Ai j.1) ⊕ (Σ j : {j // ¬P j}, Ai j.1))
    (hd : ∀ b, isumJoinA P (dead' b) = dead b)
    (B : OracleAdv (Σ j, Qi j) (Σ j, Ai j) Bool) :
    (latch (KeyedGame.isum K) w dead).accept B =
      (latch ((KeyedGame.isum fun j : {j // P j} => K j.1).sum
          (KeyedGame.isum fun j : {j // ¬P j} => K j.1))
        (fun a => w (isumJoinA P a)) dead').accept
        (B.mapQueryAnswer (isumSplitQ P) (isumJoinA P)) := by
  rw [KeyedGame.accept_over, KeyedGame.accept_over, KeyedGame.accept_isum_split P K,
    mapQueryAnswer_simRed_latch _ _ w dead dead' hd]

/-- **The latch commutes with the split of a flagged indexed sum, run by run.** The result and the
flag of the run of the flagged sum under the reduction through the latch are those of the run of the
flagged sum over the names satisfying `P` under the simulator of the sum over the others
(`latchSumSim`), for the relabelled program. -/
theorem run_latch_isum_split_flag {ι : Type} [DecidableEq ι] {Qi Ai : ι → Type} (P : ι → Prop)
    [DecidablePred P] (K : (i : ι) → KeyedGame (Qi i) (Ai i))
    (badP : isumState (fun j : {j // P j} => K j.1) → (Σ j : {j // P j}, Qi j.1) → Bool)
    (w : (Σ i, Ai i) → Option Bool) (dead : Bool → Σ i, Ai i)
    (dead' : Bool → (Σ j : {j // P j}, Ai j.1) ⊕ (Σ j : {j // ¬P j}, Ai j.1))
    (hd : ∀ b, isumJoinA P (dead' b) = dead b) (X : OracleAdv (Σ j, Qi j) (Σ j, Ai j) Bool) :
    (OracleAdv.run (((KeyedGame.isum K).flagged (isumSplitBad P badP)).oracle ())
        ((latchProt w dead).simRed X) ((KeyedGame.isum K).init, false)).map
          (fun x => (x.1, x.2.2)) =
      (OracleAdv.run (((KeyedGame.isum fun j : {j // P j} => K j.1).flagged badP).oracle ())
        ((latchSumSim (KeyedGame.isum fun j : {j // ¬P j} => K j.1)
          (fun a => w (isumJoinA P a)) dead').simRed
            (X.mapQueryAnswer (isumSplitQ P) (isumJoinA P)))
        ((KeyedGame.isum fun j : {j // P j} => K j.1).flagged badP).init).map
          (fun x => (x.1, x.2.2)) := by
  have h1 := congrArg (PMF.map fun y => (y.1, y.2.1.2))
    (OracleAdv.run_isum_split_flag P K badP ((latchProt w dead).simRed X)
      ((KeyedGame.isum K).init, false))
  rw [PMF.map_comp] at h1
  refine h1.trans ?_
  rw [mapQueryAnswer_simRed_latch _ _ w dead dead' hd X, run_simRed_state, PMF.map_comp]
  have h2 := congrArg (PMF.map fun y => (y.1, y.2.2.2))
    (run_latch_sum_st ((KeyedGame.isum fun j : {j // P j} => K j.1).flagged badP)
      (KeyedGame.isum fun j : {j // ¬P j} => K j.1) (fun a => w (isumJoinA P a)) dead' () ()
      (X.mapQueryAnswer (isumSplitQ P) (isumJoinA P))
      (none, isumSplitStF P K ((KeyedGame.isum K).init, false)))
  rw [PMF.map_comp] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rw [run_simRed_state, PMF.map_comp]
    have hl := run_latchSumSim_lazy_state
      ((KeyedGame.isum fun j : {j // P j} => K j.1).flagged badP)
      (KeyedGame.isum fun j : {j // ¬P j} => K j.1) (fun a => w (isumJoinA P a)) dead' ()
      (X.mapQueryAnswer (isumSplitQ P) (isumJoinA P)) (KeyedGame.isum fun j : {j // ¬P j} =>
        K j.1).init none ((KeyedGame.isum fun j : {j // P j} => K j.1).flagged badP).init
    rw [show (KeyedGame.isum fun j : {j // ¬P j} => K j.1).keyDist = PMF.pure () from rfl,
      PMF.pure_bind] at hl
    have hl2 := congrArg (PMF.map fun y => (y.1, y.2.2)) hl
    rw [PMF.map_comp, PMF.map_comp] at hl2
    exact hl2.symm

end Latch

end CatCrypt.GameLang
