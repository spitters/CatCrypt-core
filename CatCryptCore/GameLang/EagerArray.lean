/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EagerTable
public import CatCryptCore.GameLang.EarlyTyped
public import CatCryptCore.GameLang.InstDecls
public import CatCryptCore.GameLang.Bridge
public import CatCryptCore.Crypto.OracleAdversaryStateMap

/-!
# Lazy arrays and eager tables through a cache oracle

CryptoVerif's games draw the value `x[i]` of a replicated group at the first call of instance `i`
and read it at later calls of other instances through `find`, so the drawn values live in the
arrays of the call variables, not in cells. The left sides of the equivalences `remove_invf` and
`ow` draw the table `x[0..n)` at once. This module relates the two forms at the level of keyed
games, through a third oracle, the **cache oracle**: its state has a slot per index, unset or
holding a value; a call that triggers an unset slot draws it, a call that triggers a set slot
reads it.

The lazy game runs as the cache oracle from a state with every slot unset, the eager game with
the table `t` as its extra key runs as the cache oracle from the state with the slots set to `t`,
each through a state map on an invariant, and the averaging lemma for eager tables
(`OracleAdv.run_map_fst_eq_bind_run_setTab_univ`) relates the two starts. The two keyed games
accept every adversary with the same probability (`KeyedGame.accept_eq_of_cacheTab`).

The cache oracle can be built from the eager game itself (`KeyedGame.cacheOracle`): a call of a
slot draws the slot from the cache (uniformly when unset), runs the eager game with the table read
off the cache, and marks the slot. The lazy and eager games then accept alike from facts about
single calls (`KeyedGame.accept_eq_of_stateSlots`, with the slot of a call read at the state, so
that a refused call has no slot): the eager game reads the table only at the slot
of the call and only while that slot is unused, a call marks its own slot used, and the lazy game
runs as the eager game, a call of an unused slot as the average over the value at that slot.
On games of the game language the table is a draw of the first activation, which the typed keyed
game writes into the memory at every call; the states are compared after erasing it
(`KeyedGame.eraseStates`), and the games realize one another with bound `0`
(`Pkg.realizes_of_stateSlots`).

## Main results

* `OracleAdv.run_map_fst_eq_of_stateMap` — the outputs of runs related by a state map on an
  invariant.
* `KeyedGame.accept_eq_of_cacheTab` — a lazy keyed game and an eager keyed game whose extra key
  is a uniform table accept every adversary alike when both run as one cache oracle.
* `KeyedGame.cacheDraw`, `KeyedGame.cacheFill`, `KeyedGame.cacheMark`, `KeyedGame.cacheOracle` —
  the cache oracle of an eager game.
* `KeyedGame.accept_eq_of_stateSlots`, `KeyedGame.accept_eq_of_lazySlots` — a lazy game and an
  eager game with a uniform table accept alike from the per-call facts: frame of the table, marks
  of the used slots, and the lazy call as the average of eager calls.
* `KeyedGame.eraseStates`, `KeyedGame.accept_eraseStates` — a keyed game with its states mapped
  after each call by a map erasing what the calls do not read, which accepts as the game.
* `Pkg.realizes_of_stateSlots`, `Pkg.realizes_of_lazySlots` — the games of a lazy game and of an
  eager game drawing a uniform table in their first activation realize one another with bound `0`
  from the per-call facts of their typed keyed games, the eager one with the table erased from
  its states.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace OracleAdv

/-- **Outputs through a state map.** When `f` sends the states of an invariant of `O` to states
of `O'` and commutes with the calls from them, the outputs of a run against `O` from an invariant
state are those of the run against `O'` from its image. -/
theorem run_map_fst_eq_of_stateMap {S S' D R α : Type} (O : S → D → PMF (R × S))
    (O' : S' → D → PMF (R × S')) (f : S → S') (Inv : S → Prop)
    (hInv : ∀ s d, Inv s → ∀ x ∈ (O s d).support, Inv x.2)
    (hO : ∀ s d, Inv s → (O s d).map (Prod.map id f) = O' (f s) d)
    (A : OracleAdv D R α) (s : S) (hs : Inv s) :
    (run O A s).map Prod.fst = (run O' A (f s)).map Prod.fst := by
  rw [← run_map_state_of_inv O O' f Inv hInv hO A s hs, PMF.map_comp]
  rfl

end OracleAdv

namespace UCTransparent.KeyedGame

variable {Q A σ ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- **A lazy array and an eager table through a cache oracle.** Let `O k` be an oracle per key of
the lazy game `L` whose state has slots of `ι` read by `get` and written by `set`, satisfying the
hypotheses of the averaging lemma (`OracleAdv.run_map_fst_eq_bind_run_setTab_univ`) at every key:
a call triggering an unset slot (`c k j`) draws it uniformly, the other calls from an unset slot
commute with setting it and leave it unset. Let the eager game `E` have the keys of `L` paired
with a uniform table of `ι → X` (`pair`). When `L` with key `k` runs as `O k` through the state
map `fL k` from a start with every slot unset, and `E` with key `pair k t` runs as `O k` through
`fE k t` from the start of `L` with the slots set to `t`, each on an invariant kept by the calls,
the two games accept every adversary with the same probability. -/
theorem accept_eq_of_cacheTab (L E : KeyedGame Q A) (pair : L.Key → (ι → X) → E.Key)
    (hkey : E.keyDist = L.keyDist.bind fun k => (PMF.uniformFintype (ι → X)).map (pair k))
    (O : L.Key → σ → Q → PMF (A × σ)) (get : σ → ι → Option X) (set : ι → X → σ → σ)
    (c : L.Key → ι → σ → Q → Prop)
    (hget : ∀ j j' x s, j' ≠ j → get (set j x s) j' = get s j')
    (hcomm : ∀ j j' x x' s, j ≠ j' → set j x (set j' x' s) = set j' x' (set j x s))
    (hc : ∀ k j s d, get s j = none → c k j s d →
      O k s d = (PMF.uniformFintype X).bind fun x => O k (set j x s) d)
    (hnc : ∀ k j x s d, get s j = none → ¬ c k j s d →
      O k (set j x s) d = (O k s d).map (Prod.map id (set j x)))
    (hP : ∀ k j s d, get s j = none → ¬ c k j s d → ∀ y ∈ (O k s d).support, get y.2 j = none)
    (fL : L.Key → L.State → σ) (InvL : L.Key → L.State → Prop) (hInvL : ∀ k, InvL k L.init)
    (hpresL : ∀ k s d, InvL k s → ∀ z ∈ (L.oracle k s d).support, InvL k z.2)
    (hstepL : ∀ k s d, InvL k s → (L.oracle k s d).map (Prod.map id (fL k)) = O k (fL k s) d)
    (hunset : ∀ k j, get (fL k L.init) j = none)
    (fE : L.Key → (ι → X) → E.State → σ) (InvE : L.Key → (ι → X) → E.State → Prop)
    (hInvE : ∀ k t, InvE k t E.init)
    (hpresE : ∀ k t s d, InvE k t s → ∀ z ∈ (E.oracle (pair k t) s d).support, InvE k t z.2)
    (hstepE : ∀ k t s d, InvE k t s →
      (E.oracle (pair k t) s d).map (Prod.map id (fE k t)) = O k (fE k t s) d)
    (hinitE : ∀ k t, fE k t E.init =
      OracleAdv.setTab set (Finset.univ : Finset ι).toList t (fL k L.init))
    (B : OracleAdv Q A Bool) :
    L.accept B = E.accept B := by
  unfold accept
  rw [hkey, PMF.bind_bind]
  congr 1
  refine PMF.bind_congr_support _ _ _ fun k _ => ?_
  rw [OracleAdv.run_map_fst_eq_of_stateMap (L.oracle k) (O k) (fL k) (InvL k) (hpresL k)
      (hstepL k) B L.init (hInvL k),
    OracleAdv.run_map_fst_eq_bind_run_setTab_univ (O k) get set (c k) hget hcomm (hc k) (hnc k)
      (hP k) B (fL k L.init) (hunset k), PMF.bind_map]
  refine PMF.bind_congr_support _ _ _ fun t _ => ?_
  rw [Function.comp_apply, OracleAdv.run_map_fst_eq_of_stateMap (E.oracle (pair k t)) (O k)
    (fE k t) (InvE k t) (hpresE k t) (hstepE k t) B E.init (hInvE k t), hinitE]


/-- **A keyed game with its states erased.** The keyed game `E` whose states are mapped by `er`
after each call, from the image of the initial state. -/
noncomputable def eraseStates (E : KeyedGame Q A) (er : E.State → E.State) : KeyedGame Q A where
  Key := E.Key
  State := E.State
  keyDist := E.keyDist
  oracle k s a := (E.oracle k s a).map (Prod.map id er)
  init := er E.init

/-- **Erasing what the calls do not read.** When the calls of `E` from the states of an invariant,
read through `er`, are those from the erased states, `E` and its erased game accept every
adversary with the same probability. -/
theorem accept_eraseStates (E : KeyedGame Q A) (er : E.State → E.State)
    (Inv : E.Key → E.State → Prop) (hInv₀ : ∀ k, Inv k E.init)
    (hpres : ∀ k s a, Inv k s → ∀ z ∈ (E.oracle k s a).support, Inv k z.2)
    (herase : ∀ k s a, Inv k s →
      (E.oracle k (er s) a).map (Prod.map id er) = (E.oracle k s a).map (Prod.map id er))
    (B : OracleAdv Q A Bool) :
    (E.eraseStates er).accept B = E.accept B := by
  unfold accept
  congr 1
  refine PMF.bind_congr_support _ _ _ fun k _ => ?_
  exact (OracleAdv.run_map_fst_eq_of_stateMap (E.oracle k) ((E.eraseStates er).oracle k) er
    (Inv k) (hpres k) (fun s a hs => (herase k s a hs).symm) B E.init (hInv₀ k)).symm

section Slots

variable {Q A ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- The draw of a slot of the cache: uniform when the slot is unset, its value when set. -/
noncomputable def cacheDraw (v : Option X) : PMF X :=
  v.elim (PMF.uniformFintype X) PMF.pure

/-- The table read off the cache, a fixed value at the unset slots. -/
noncomputable def cacheFill (p : ι → Option X) : ι → X :=
  fun j => (p j).getD (Classical.arbitrary X)

open scoped Classical in
/-- **The cache oracle of an eager game.** Its state is a state of the eager game `E` and a
cache with a slot per index. On a state of the invariant `Inv k`, a call of the slot `j`
(`slot`, read at the state of the game, so that a refused call has no slot) draws the value of
`j` from the cache (`cacheDraw`), runs `E` with the table read off
the cache updated at `j` by that value, and marks the slot `j` as set; a call of no slot runs `E`
with the table read off the cache. Off the invariant it answers `a₀` and keeps its state. -/
noncomputable def cacheOracle {K : Type} (E : KeyedGame Q A) (pair : K → (ι → X) → E.Key)
    (slot : E.State → Q → Option ι) (Inv : K → E.State → Prop) (a₀ : A) (k : K)
    (s : E.State × (ι → Option X)) (a : Q) : PMF (A × (E.State × (ι → Option X))) :=
  if Inv k s.1 then
    match slot s.1 a with
    | some j => (cacheDraw (s.2 j)).bind fun v =>
        (E.oracle (pair k (Function.update (cacheFill s.2) j v)) s.1 a).map fun z =>
          (z.1, (z.2, Function.update s.2 j (some (Classical.arbitrary X))))
    | none => (E.oracle (pair k (cacheFill s.2)) s.1 a).map fun z => (z.1, (z.2, s.2))
  else PMF.pure (a₀, s)

/-- The cache of the slots marked by `u`: each holds the fixed value, the others are unset. -/
noncomputable def cacheMark (u : ι → Bool) : ι → Option X :=
  fun j => if u j then some (Classical.arbitrary X) else none

omit [Fintype ι] [Fintype X] [Nonempty X] in
/-- The setting of the slots of `js` in the cache, read at a slot. -/
theorem setTab_cache_snd {St : Type} (t : ι → X) (s : St × (ι → Option X)) (j : ι) :
    ∀ js : List ι,
      (OracleAdv.setTab (fun j v (s : St × (ι → Option X)) => (s.1, Function.update s.2 j (some v)))
        js t s).2 j = if j ∈ js then some (t j) else s.2 j
  | [] => by simp [OracleAdv.setTab]
  | j' :: js => by
    have ih := setTab_cache_snd t s j js
    simp only [OracleAdv.setTab, List.foldr_cons] at ih ⊢
    by_cases h : j = j'
    · subst h
      simp
    · rw [Function.update_of_ne h, ih]
      simp [h]

omit [Fintype ι] [Fintype X] [Nonempty X] in
/-- The setting of the slots in the cache keeps the state of the game. -/
theorem setTab_cache_fst {St : Type} (t : ι → X) (s : St × (ι → Option X)) :
    ∀ js : List ι,
      (OracleAdv.setTab (fun j v (s : St × (ι → Option X)) => (s.1, Function.update s.2 j (some v)))
        js t s).1 = s.1
  | [] => rfl
  | _ :: js => setTab_cache_fst t s js

omit [Fintype ι] [Fintype X] in
/-- Updating at a slot the table read off a cache updated at that slot. -/
theorem update_cacheFill_update (p : ι → Option X) (j : ι) (x v : X) :
    Function.update (cacheFill (Function.update p j (some x))) j v =
      Function.update (cacheFill p) j v := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Function.update_of_ne h, cacheFill]

/-- **A lazy array and an eager table, call by call.** Let the calls of the eager game `E` with
the key `pair k t` read the table `t` only at the slot of the call (`slot`), and only while that
slot is unused (`hframe`), and let a call mark its slot used and leave the other marks (`hused`);
no slot is used at the start. Let the lazy game `L` run through the state map `gL k` as `E`: a
call of an unused slot as the average over a uniform value at that slot (`hlazy`), every other
call as `E` at any table (`hsame`), on invariants kept by the calls. Then the two games accept
every adversary with the same probability. The proof runs both as the cache oracle
(`cacheOracle`) and applies `KeyedGame.accept_eq_of_cacheTab`. -/
theorem accept_eq_of_stateSlots (L E : KeyedGame Q A) (pair : L.Key → (ι → X) → E.Key)
    (hkey : E.keyDist = L.keyDist.bind fun k => (PMF.uniformFintype (ι → X)).map (pair k))
    (slot : E.State → Q → Option ι) (used : E.State → ι → Bool) (Inv : L.Key → E.State → Prop)
    (a₀ : A)
    (hInv₀ : ∀ k, Inv k E.init)
    (hpres : ∀ k t s a, Inv k s → ∀ z ∈ (E.oracle (pair k t) s a).support, Inv k z.2)
    (hframe : ∀ k s a t t', Inv k s → (∀ j, slot s a = some j → used s j = false → t j = t' j) →
      E.oracle (pair k t) s a = E.oracle (pair k t') s a)
    (hused : ∀ k t s a, Inv k s → ∀ z ∈ (E.oracle (pair k t) s a).support, ∀ j,
      used z.2 j = (used s j || decide (slot s a = some j)))
    (hused₀ : ∀ j, used E.init j = false)
    (gL : L.Key → L.State → E.State) (InvL : L.Key → L.State → Prop) (hInvL₀ : ∀ k, InvL k L.init)
    (hpresL : ∀ k s a, InvL k s → ∀ z ∈ (L.oracle k s a).support, InvL k z.2)
    (hInvL : ∀ k s, InvL k s → Inv k (gL k s)) (hgL₀ : ∀ k, gL k L.init = E.init)
    (hlazy : ∀ k s a j t, InvL k s → slot (gL k s) a = some j → used (gL k s) j = false →
      (L.oracle k s a).map (Prod.map id (gL k)) =
        (PMF.uniformFintype X).bind fun v => E.oracle (pair k (Function.update t j v)) (gL k s) a)
    (hsame : ∀ k s a t, InvL k s → (∀ j, slot (gL k s) a = some j → used (gL k s) j = true) →
      (L.oracle k s a).map (Prod.map id (gL k)) = E.oracle (pair k t) (gL k s) a)
    (B : OracleAdv Q A Bool) :
    L.accept B = E.accept B := by
  classical
  refine accept_eq_of_cacheTab L E pair hkey (cacheOracle E pair slot Inv a₀)
    (fun s j => s.2 j) (fun j v s => (s.1, Function.update s.2 j (some v)))
    (fun k j s a => Inv k s.1 ∧ slot s.1 a = some j) ?_ ?_ ?_ ?_ ?_
    (fun k s => (gL k s, cacheMark (used (gL k s)))) InvL hInvL₀ hpresL ?_ ?_
    (fun _ t s => (s, fun j => some (if used s j then Classical.arbitrary X else t j)))
    (fun k _ s => Inv k s) (fun k _ => hInv₀ k) (fun k t => hpres k t) ?_ ?_ B
  · intro j j' x s h
    simp [Function.update_of_ne h]
  · intro j j' x x' s h
    simp only [Prod.mk.injEq, true_and]
    exact (Function.update_comm h _ _ _).symm
  · rintro k j s d hs ⟨hI, hsl⟩
    simp only [cacheOracle, hI, ite_true, hsl, Function.update_self, hs, cacheDraw,
      Option.elim_none, Option.elim_some, PMF.pure_bind, update_cacheFill_update,
      Function.update_idem]
  · intro k j x s d hs hn
    by_cases hI : Inv k s.1
    · cases hsl : slot s.1 d with
      | none =>
        simp only [cacheOracle, hI, ite_true, hsl, PMF.map_comp]
        rw [hframe k s.1 d (cacheFill (Function.update s.2 j (some x))) (cacheFill s.2) hI
          (by simp [hsl])]
        rfl
      | some j' =>
        have hj : j' ≠ j := fun h => hn ⟨hI, h ▸ hsl⟩
        simp only [cacheOracle, hI, ite_true, hsl, Function.update_of_ne hj, PMF.map_bind,
          PMF.map_comp]
        refine PMF.bind_congr_support _ _ _ fun v _ => ?_
        rw [hframe k s.1 d _ (Function.update (cacheFill s.2) j' v) hI (fun i hi _ => by
          rw [hsl] at hi
          cases hi
          simp)]
        congr 1
        funext z
        simp only [Function.comp_apply, Prod.map, id]
        rw [Function.update_comm hj.symm]
    · simp [cacheOracle, hI, PMF.pure_map]
  · intro k j s d hs hn y hy
    by_cases hI : Inv k s.1
    · cases hsl : slot s.1 d with
      | none =>
        simp only [cacheOracle, hI, ite_true, hsl, PMF.support_map, Set.mem_image] at hy
        obtain ⟨z, _, rfl⟩ := hy
        exact hs
      | some j' =>
        have hj : j' ≠ j := fun h => hn ⟨hI, h ▸ hsl⟩
        simp only [cacheOracle, hI, ite_true, hsl, PMF.support_bind, PMF.support_map,
          Set.mem_iUnion, Set.mem_image] at hy
        obtain ⟨v, _, z, _, rfl⟩ := hy
        simp [Function.update_of_ne hj.symm, hs]
    · simp only [cacheOracle, hI, ite_false, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hs
  · intro k s d hs
    have hcomp : PMF.map (Prod.map id fun s => (gL k s, cacheMark (used (gL k s)))) (L.oracle k s d)
        = ((L.oracle k s d).map (Prod.map id (gL k))).map
            (Prod.map id fun e => (e, (cacheMark (used e) : ι → Option X))) := by
      rw [PMF.map_comp]
      rfl
    have hmap : ∀ {α β : Type} (p : PMF α) (f g : α → β), (∀ a ∈ p.support, f a = g a) →
        p.map f = p.map g := fun p f g h => by
      simp only [PMF.map]
      exact PMF.bind_congr_support p _ _ fun a ha => by simp [h a ha]
    have hI := hInvL k s hs
    rw [hcomp]
    cases hsl : slot (gL k s) d with
    | none =>
      rw [hsame k s d (cacheFill (cacheMark (used (gL k s)))) hs (by simp [hsl])]
      simp only [cacheOracle, hI, ite_true, hsl]
      refine hmap _ _ _ fun z hz => ?_
      have hu := hused k _ _ d hI z hz
      simp only [hsl, reduceCtorEq, decide_false, Bool.or_false] at hu
      simp only [Prod.map, id, Prod.mk.injEq, true_and]
      funext i
      simp [cacheMark, hu]
    | some j =>
      cases hu : used (gL k s) j with
      | true =>
        rw [hsame k s d (Function.update (cacheFill (cacheMark (used (gL k s)))) j
          (Classical.arbitrary X)) hs (fun j' hj' => by rw [hsl] at hj'; cases hj'; exact hu)]
        simp only [cacheOracle, hI, ite_true, hsl, cacheMark, hu, cacheDraw, Option.elim_some,
          ite_true, PMF.pure_bind]
        refine hmap _ _ _ fun z hz => ?_
        have hz' := hused k _ _ d hI z hz
        simp only [Prod.map, id, Prod.mk.injEq, true_and]
        funext i
        by_cases h : i = j
        · subst h
          simp [cacheMark, hz', hsl]
        · simp [cacheMark, Function.update_of_ne h, hz', hsl, Ne.symm h]
      | false =>
        rw [hlazy k s d j (cacheFill (cacheMark (used (gL k s)))) hs hsl hu]
        simp only [cacheOracle, hI, ite_true, hsl, cacheMark, hu, cacheDraw, Bool.false_eq_true,
          ite_false, Option.elim_none, PMF.map_bind]
        refine PMF.bind_congr_support _ _ _ fun v _ => hmap _ _ _ fun z hz => ?_
        have hz' := hused k _ _ d hI z hz
        simp only [Prod.map, id, Prod.mk.injEq, true_and]
        funext i
        by_cases h : i = j
        · subst h
          simp [cacheMark, hz', hsl]
        · simp [cacheMark, Function.update_of_ne h, hz', hsl, Ne.symm h]
  · intro k j
    simp [hgL₀, hused₀, cacheMark]
  · intro k t s d hI
    have hmap : ∀ {α β : Type} (p : PMF α) (f g : α → β), (∀ a ∈ p.support, f a = g a) →
        p.map f = p.map g := fun p f g h => by
      simp only [PMF.map]
      exact PMF.bind_congr_support p _ _ fun a ha => by simp [h a ha]
    cases hsl : slot s d with
    | none =>
      simp only [cacheOracle, hI, ite_true, hsl]
      rw [hframe k s d (cacheFill _) t hI (by simp [hsl])]
      refine hmap _ _ _ fun z hz => ?_
      have hz' := hused k t s d hI z hz
      simp [Prod.map, hz', hsl]
    | some j =>
      simp only [cacheOracle, hI, ite_true, hsl, cacheDraw, Option.elim_some, PMF.pure_bind]
      rw [hframe k s d (Function.update (cacheFill _) j _) t hI (fun j' hj' hu => by
        rw [hsl] at hj'
        cases hj'
        simp only [Function.update_self, hu, Bool.false_eq_true, ite_false])]
      refine hmap _ _ _ fun z hz => ?_
      have hz' := hused k t s d hI z hz
      simp only [Prod.map, id, Prod.mk.injEq, true_and]
      funext i
      by_cases h : i = j
      · subst h
        simp [hz', hsl]
      · simp [Function.update_of_ne h, hz', hsl, Ne.symm h]
  · intro k t
    refine Prod.ext ?_ ?_
    · rw [setTab_cache_fst, hgL₀]
    · funext j
      rw [setTab_cache_snd]
      simp [hused₀]

/-- **A lazy array and an eager table, call by call, at slots read off the call.** The form of
`KeyedGame.accept_eq_of_stateSlots` whose slot of a call does not depend on the state. -/
theorem accept_eq_of_lazySlots (L E : KeyedGame Q A) (pair : L.Key → (ι → X) → E.Key)
    (hkey : E.keyDist = L.keyDist.bind fun k => (PMF.uniformFintype (ι → X)).map (pair k))
    (slot : Q → Option ι) (used : E.State → ι → Bool) (Inv : L.Key → E.State → Prop) (a₀ : A)
    (hInv₀ : ∀ k, Inv k E.init)
    (hpres : ∀ k t s a, Inv k s → ∀ z ∈ (E.oracle (pair k t) s a).support, Inv k z.2)
    (hframe : ∀ k s a t t', Inv k s → (∀ j, slot a = some j → used s j = false → t j = t' j) →
      E.oracle (pair k t) s a = E.oracle (pair k t') s a)
    (hused : ∀ k t s a, Inv k s → ∀ z ∈ (E.oracle (pair k t) s a).support, ∀ j,
      used z.2 j = (used s j || decide (slot a = some j)))
    (hused₀ : ∀ j, used E.init j = false)
    (gL : L.Key → L.State → E.State) (InvL : L.Key → L.State → Prop) (hInvL₀ : ∀ k, InvL k L.init)
    (hpresL : ∀ k s a, InvL k s → ∀ z ∈ (L.oracle k s a).support, InvL k z.2)
    (hInvL : ∀ k s, InvL k s → Inv k (gL k s)) (hgL₀ : ∀ k, gL k L.init = E.init)
    (hlazy : ∀ k s a j t, InvL k s → slot a = some j → used (gL k s) j = false →
      (L.oracle k s a).map (Prod.map id (gL k)) =
        (PMF.uniformFintype X).bind fun v => E.oracle (pair k (Function.update t j v)) (gL k s) a)
    (hsame : ∀ k s a t, InvL k s → (∀ j, slot a = some j → used (gL k s) j = true) →
      (L.oracle k s a).map (Prod.map id (gL k)) = E.oracle (pair k t) (gL k s) a)
    (B : OracleAdv Q A Bool) :
    L.accept B = E.accept B :=
  accept_eq_of_stateSlots L E pair hkey (fun _ a => slot a) used Inv a₀ hInv₀ hpres hframe hused
    hused₀ gL InvL hInvL₀ hpresL hInvL hgL₀ hlazy hsame B

end Slots

end UCTransparent.KeyedGame

end CatCrypt.Crypto

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- **A lazy array and an eager table, on games.** Let the game `Ge` draw in its first
activation the draws of `Gl` and a uniform table of `ι → X` (`pair`, `hkey`), and let the states
of its typed keyed game be compared through `er`, which erases what the calls do not read
(`herase`, on an invariant `InvR` of the raw states). When the erased typed keyed game of `Ge`
and the typed keyed game of `Gl` satisfy the per-call facts of
`KeyedGame.accept_eq_of_stateSlots` — the calls read the table only at their slot while it is
unused, mark their slot, and the calls of `Gl` are the average of the calls of `Ge` over the value
at the slot of an unused call and the calls of `Ge` otherwise — the games of `Gl` and `Ge` realize
one another with bound `0`. -/
theorem Pkg.realizes_of_stateSlots (Gl Ge : Game S I)
    (pair : TKey S Gl.init → (ι → X) → TKey S Ge.init)
    (hkey : tkeyDist Ge.init =
      (tkeyDist Gl.init).bind fun k => (PMF.uniformFintype (ι → X)).map (pair k))
    (er : CvConf (Ge.game ρ enc) → CvConf (Ge.game ρ enc))
    (InvR : TKey S Ge.init → CvConf (Ge.game ρ enc) → Prop)
    (hInvR₀ : ∀ k, InvR k (Ge.game ρ enc).sys.init)
    (hpresR : ∀ k s a, InvR k s → ∀ z ∈ ((Ge.keyedGame ρ enc).oracle k s a).support, InvR k z.2)
    (herase : ∀ k s a, InvR k s →
      ((Ge.keyedGame ρ enc).oracle k (er s) a).map (Prod.map id er) =
        ((Ge.keyedGame ρ enc).oracle k s a).map (Prod.map id er))
    (slot : CvConf (Ge.game ρ enc) → CvCall I → Option ι)
    (used : CvConf (Ge.game ρ enc) → ι → Bool)
    (Inv : TKey S Gl.init → CvConf (Ge.game ρ enc) → Prop) (a₀ : CvOut I)
    (hInv₀ : ∀ k, Inv k (er (Ge.game ρ enc).sys.init))
    (hpres : ∀ k t s a, Inv k s →
      ∀ z ∈ (((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) s a).support, Inv k z.2)
    (hframe : ∀ k s a t t', Inv k s → (∀ j, slot s a = some j → used s j = false → t j = t' j) →
      ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) s a =
        ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t') s a)
    (hused : ∀ k t s a, Inv k s →
      ∀ z ∈ (((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) s a).support, ∀ j,
        used z.2 j = (used s j || decide (slot s a = some j)))
    (hused₀ : ∀ j, used (er (Ge.game ρ enc).sys.init) j = false)
    (gL : TKey S Gl.init → CvConf (Gl.game ρ enc) → CvConf (Ge.game ρ enc))
    (InvL : TKey S Gl.init → CvConf (Gl.game ρ enc) → Prop)
    (hInvL₀ : ∀ k, InvL k (Gl.game ρ enc).sys.init)
    (hpresL : ∀ k s a, InvL k s → ∀ z ∈ ((Gl.keyedGame ρ enc).oracle k s a).support, InvL k z.2)
    (hInvL : ∀ k s, InvL k s → Inv k (gL k s))
    (hgL₀ : ∀ k, gL k (Gl.game ρ enc).sys.init = er (Ge.game ρ enc).sys.init)
    (hlazy : ∀ k s a j t, InvL k s → slot (gL k s) a = some j → used (gL k s) j = false →
      ((Gl.keyedGame ρ enc).oracle k s a).map (Prod.map id (gL k)) =
        (PMF.uniformFintype X).bind fun v =>
          ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k (Function.update t j v)) (gL k s) a)
    (hsame : ∀ k s a t, InvL k s → (∀ j, slot (gL k s) a = some j → used (gL k s) j = true) →
      ((Gl.keyedGame ρ enc).oracle k s a).map (Prod.map id (gL k)) =
        ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) (gL k s) a) :
    Realizes (Gl.game ρ enc).sys (Ge.game ρ enc).sys (fun _ _ => 0) ∧
      Realizes (Ge.game ρ enc).sys (Gl.game ρ enc).sys (fun _ _ => 0) := by
  have hacc : ∀ B, (Gl.keyedGame ρ enc).accept B = (Ge.keyedGame ρ enc).accept B := fun B =>
    (KeyedGame.accept_eq_of_stateSlots (Gl.keyedGame ρ enc) ((Ge.keyedGame ρ enc).eraseStates er)
      pair hkey slot used Inv a₀ hInv₀ hpres hframe hused hused₀ gL InvL hInvL₀ hpresL hInvL hgL₀
      hlazy hsame B).trans
      (KeyedGame.accept_eraseStates (Ge.keyedGame ρ enc) er InvR hInvR₀ hpresR herase B)
  obtain ⟨h₁, h₂⟩ := Gl.game_keyed ρ enc
  obtain ⟨h₃, h₄⟩ := Ge.game_keyed ρ enc
  obtain ⟨h₅, h₆⟩ := realizes_sys_of_accept_eq _ _ hacc OProt.oracle
  refine ⟨fun ζ => ?_, fun ζ => ?_⟩
  · simpa using ((h₁.trans h₅).trans h₄) ζ
  · simpa using ((h₃.trans h₆).trans h₂) ζ

/-- **A lazy array and an eager table, on games, at slots read off the call.** The form of
`Pkg.realizes_of_stateSlots` whose slot of a call does not depend on the state. -/
theorem Pkg.realizes_of_lazySlots (Gl Ge : Game S I)
    (pair : TKey S Gl.init → (ι → X) → TKey S Ge.init)
    (hkey : tkeyDist Ge.init =
      (tkeyDist Gl.init).bind fun k => (PMF.uniformFintype (ι → X)).map (pair k))
    (er : CvConf (Ge.game ρ enc) → CvConf (Ge.game ρ enc))
    (InvR : TKey S Ge.init → CvConf (Ge.game ρ enc) → Prop)
    (hInvR₀ : ∀ k, InvR k (Ge.game ρ enc).sys.init)
    (hpresR : ∀ k s a, InvR k s → ∀ z ∈ ((Ge.keyedGame ρ enc).oracle k s a).support, InvR k z.2)
    (herase : ∀ k s a, InvR k s →
      ((Ge.keyedGame ρ enc).oracle k (er s) a).map (Prod.map id er) =
        ((Ge.keyedGame ρ enc).oracle k s a).map (Prod.map id er))
    (slot : CvCall I → Option ι) (used : CvConf (Ge.game ρ enc) → ι → Bool)
    (Inv : TKey S Gl.init → CvConf (Ge.game ρ enc) → Prop) (a₀ : CvOut I)
    (hInv₀ : ∀ k, Inv k (er (Ge.game ρ enc).sys.init))
    (hpres : ∀ k t s a, Inv k s →
      ∀ z ∈ (((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) s a).support, Inv k z.2)
    (hframe : ∀ k s a t t', Inv k s → (∀ j, slot a = some j → used s j = false → t j = t' j) →
      ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) s a =
        ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t') s a)
    (hused : ∀ k t s a, Inv k s →
      ∀ z ∈ (((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) s a).support, ∀ j,
        used z.2 j = (used s j || decide (slot a = some j)))
    (hused₀ : ∀ j, used (er (Ge.game ρ enc).sys.init) j = false)
    (gL : TKey S Gl.init → CvConf (Gl.game ρ enc) → CvConf (Ge.game ρ enc))
    (InvL : TKey S Gl.init → CvConf (Gl.game ρ enc) → Prop)
    (hInvL₀ : ∀ k, InvL k (Gl.game ρ enc).sys.init)
    (hpresL : ∀ k s a, InvL k s → ∀ z ∈ ((Gl.keyedGame ρ enc).oracle k s a).support, InvL k z.2)
    (hInvL : ∀ k s, InvL k s → Inv k (gL k s))
    (hgL₀ : ∀ k, gL k (Gl.game ρ enc).sys.init = er (Ge.game ρ enc).sys.init)
    (hlazy : ∀ k s a j t, InvL k s → slot a = some j → used (gL k s) j = false →
      ((Gl.keyedGame ρ enc).oracle k s a).map (Prod.map id (gL k)) =
        (PMF.uniformFintype X).bind fun v =>
          ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k (Function.update t j v)) (gL k s) a)
    (hsame : ∀ k s a t, InvL k s → (∀ j, slot a = some j → used (gL k s) j = true) →
      ((Gl.keyedGame ρ enc).oracle k s a).map (Prod.map id (gL k)) =
        ((Ge.keyedGame ρ enc).eraseStates er).oracle (pair k t) (gL k s) a) :
    Realizes (Gl.game ρ enc).sys (Ge.game ρ enc).sys (fun _ _ => 0) ∧
      Realizes (Ge.game ρ enc).sys (Gl.game ρ enc).sys (fun _ _ => 0) :=
  Pkg.realizes_of_stateSlots ρ enc Gl Ge pair hkey er InvR hInvR₀ hpresR herase
    (fun _ a => slot a) used Inv a₀ hInv₀ hpres hframe hused hused₀ gL InvL hInvL₀ hpresL hInvL
    hgL₀ hlazy hsame

end CatCrypt.GameLang
