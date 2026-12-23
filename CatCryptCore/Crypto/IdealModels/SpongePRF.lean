/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.EvenMansour
public import CatCryptCore.Crypto.OracleGameUpToBad

/-!
# The sponge over a secret random permutation is a PRF

The sponge state is `R × C` for finite additive groups `R` (rate) and `C`
(capacity). Absorbing a block `m` into the state `s` with the permutation or
function `f` gives `f (s + (m, 0))`. The sponge function on nonempty messages,
encoded as `R × List R`, absorbs the blocks from the zero state and returns the
rate part of the final state.

## Main definitions

* `spongeState f s ms`, `spongeOut f s M` — the absorbed state and the output
* `walk`, `blockImpl`, `blockAdv A` — the absorb walk: a construction query becomes
  one block query `(Q, s)` per block, with `Q` the reversed prefix ending in the
  block and `s` the state reached before it
* `realBlock`, `ghostBlock`, `cond` — the lazy oracles on prefix tables used in the
  proof, and the condition under which they differ
* `spongePermGame A` — the sponge over a uniformly random permutation answers the
  construction queries of `A`

## Main results

* `spongePRF_advantage_le` — for an adversary whose construction queries have total
  length at most `σ` blocks, the advantage between the sponge over a uniformly
  random permutation (not available to the adversary) and a random function on
  messages is at most `σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`

## Proof

The random permutation is switched to a lazily sampled random function `g` on
`R × C` (`rf_idealPerm_advantage_le`). Table entries `(Q, (x, t))` record the
reversed prefix `Q`, the input `x` of `g` and the state `t = g x`. The real block
oracle looks up `x` among recorded inputs and is `rfOracle` on inputs; the ghost
block oracle looks up `Q` among recorded prefixes and is `rfOracle` on prefixes.
Flagged versions set the flag when the two lookups disagree and agree on every
transition into an unflagged state.

In the ghost world the intermediate answers of a walk are not used, so the ghost
game is the random function on messages (`roOracle_discard`). A table is `bad`
when a recorded state has capacity `0` or two states of distinct prefixes have equal
capacity. Along the walk, without `bad` the inputs of distinct prefixes differ and
the lookups agree; a fresh ghost state makes the table `bad` with probability at
most `(|T| + 1) / |C|`, which sums to `σ(σ+1)/2 / |C|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels.Sponge

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.IdealModels
open scoped ENNReal

variable {R C : Type}

/-! ## The sponge function -/

section Construction

variable [AddCommGroup R] [AddCommGroup C]

/-- The state after absorbing the blocks `ms` from the state `s` with `f`. -/
def spongeState (f : R × C → R × C) : R × C → List R → R × C
  | s, [] => s
  | s, m :: ms => spongeState f (f (s + (m, 0))) ms

/-- The sponge output on the nonempty message `M = M.1 :: M.2`: the rate part of
the state after absorbing it from `s`. -/
def spongeOut (f : R × C → R × C) (s : R × C) (M : R × List R) : R :=
  (spongeState f s (M.1 :: M.2)).1

/-- The number of blocks of a nonempty message. -/
def msgCost (M : R × List R) : ℕ := M.2.length + 1

/-- A block query `(Q, s)`: `Q` is the reversed prefix ending in the absorbed block and
`s` the state reached before it. -/
abbrev BlockQuery (R C : Type) := List R × (R × C)

/-- The input `s + (m, 0)` of a block query `(m :: P, s)`. -/
def blockInput (d : BlockQuery R C) : R × C := d.2 + (d.1.headD 0, 0)

/-- The absorb walk from the reversed prefix `P` and state `last`: one block query per
block of `ms`, returning the rate part of the last answer. -/
def walk : List R → List R → R × C → OracleAdv (BlockQuery R C) (R × C) R
  | _, [], last => .ret last.1
  | P, m :: ms, last => .query (m :: P, last) fun t => walk (m :: P) ms t

/-- A construction query `M` answered by the absorb walk from the zero state. -/
def blockImpl (M : R × List R) : OracleAdv (BlockQuery R C) (R × C) R :=
  walk [] (M.1 :: M.2) 0

/-- The adversary `A` with every construction query answered by the absorb walk. -/
def blockAdv {α : Type} (A : OracleAdv (R × List R) R α) : OracleAdv (BlockQuery R C) (R × C) α :=
  OracleAdv.subst blockImpl A

omit [AddCommGroup R] [AddCommGroup C] in
theorem isQueryBound_walk (P ms : List R) (last : R × C) :
    (walk P ms last).IsQueryBound ms.length := by
  induction ms generalizing P last with
  | nil => trivial
  | cons m ms ih => exact fun t => ih (m :: P) t

theorem isQueryBound_blockAdv {α : Type} (A : OracleAdv (R × List R) R α) (σ : ℕ)
    (hA : A.IsQueryBoundBy msgCost σ) : (blockAdv (C := C) A).IsQueryBound σ := by
  exact OracleAdv.isQueryBound_subst_of_isQueryBoundBy msgCost
    (fun M => isQueryBound_walk [] (M.1 :: M.2) 0) hA

/-- The walk against a stateless oracle answering `(Q, s)` with `f (blockInput (Q, s))`
returns the rate part of the absorbed state. -/
theorem run_walk_eager (f : R × C → R × C) (P ms : List R) (last : R × C) :
    OracleAdv.run (fun (_ : Unit) d => PMF.pure (f (blockInput d), ())) (walk P ms last) () =
      PMF.pure ((spongeState f last ms).1, ()) := by
  induction ms generalizing P last with
  | nil => rfl
  | cons m ms ih =>
    simp only [walk, OracleAdv.run_query, PMF.pure_bind, spongeState]
    exact ih (m :: P) _

/-- Against a stateless oracle answering `(Q, s)` with `f (blockInput (Q, s))`, the
block adversary has the output distribution of `A` against the sponge over `f`. -/
theorem run_blockAdv_eager {α : Type} (f : R × C → R × C) (A : OracleAdv (R × List R) R α) :
    (OracleAdv.run (fun (_ : Unit) d => PMF.pure (f (blockInput d), ())) (blockAdv A) ()).map
        Prod.fst =
      (OracleAdv.run (eagerOracle (fun g M => spongeOut g 0 M) f) A ()).map Prod.fst := by
  have hO : (fun s M => OracleAdv.run (fun (_ : Unit) d => PMF.pure (f (blockInput d), ()))
      (blockImpl M) s) = eagerOracle (fun g M => spongeOut g 0 M) f := by
    funext s M
    exact run_walk_eager f [] (M.1 :: M.2) 0
  rw [blockAdv, OracleAdv.run_subst, hO]

end Construction

/-! ## Discarded answers of the lazy random oracle -/

section Discard

variable {D K H S α : Type} [DecidableEq K] [Fintype H] [Nonempty H]

/-- Two adversaries are equivalent against the oracle `O` when they have the same output
distribution from every oracle state. -/
def AdvEquiv (O : S → D → PMF (H × S)) (A A' : OracleAdv D H α) : Prop :=
  ∀ s, (OracleAdv.run O A s).map Prod.fst = (OracleAdv.run O A' s).map Prod.fst

omit [DecidableEq K] [Fintype H] [Nonempty H] in
theorem AdvEquiv.trans {O : S → D → PMF (H × S)} {A A' A'' : OracleAdv D H α}
    (h₁ : AdvEquiv O A A') (h₂ : AdvEquiv O A' A'') : AdvEquiv O A A'' :=
  fun s => (h₁ s).trans (h₂ s)

omit [DecidableEq K] [Fintype H] [Nonempty H] in
theorem AdvEquiv.query {O : S → D → PMF (H × S)} (d : D) {k k' : H → OracleAdv D H α}
    (h : ∀ r, AdvEquiv O (k r) (k' r)) : AdvEquiv O (.query d k) (.query d k') := by
  intro s
  simp only [OracleAdv.run_query, PMF.map_bind]
  exact congrArg _ (funext fun x => h x.1 x.2)

theorem roOracle_of_some (L : K → Option H) (κ : K) (v : H) (h : L κ = some v) :
    roOracle L κ = PMF.pure (v, L) := by
  unfold roOracle; simp_all

theorem roOracle_of_none (L : K → Option H) (κ : K) (h : L κ = none) :
    roOracle L κ = (PMF.uniformFintype H).map fun v => (v, Function.update L κ (some v)) := by
  unfold roOracle; simp_all

/-- From a table undefined at `κ`, setting `κ` to a uniform value before a run of the lazy
random oracle does not change the output distribution. -/
theorem run_roOracle_update_uniform (g : D → K) (A : OracleAdv D H α) (L : K → Option H)
    (κ : K) (hκ : L κ = none) :
    ((PMF.uniformFintype H).bind fun h =>
        OracleAdv.run (fun L d => roOracle L (g d)) A (Function.update L κ (some h))).map
        Prod.fst =
      (OracleAdv.run (fun L d => roOracle L (g d)) A L).map Prod.fst := by
  rw [PMF.map_bind]
  refine (OracleAdv.run_map_fst_eq_bind_run_set_of_trigger _ _
    (fun h L => Function.update L κ (some h)) (fun L => L κ = none) (fun _ d => g d = κ)
    (fun L d hL hd => ?_) (fun h L d hL hd => ?_) (fun L d hL hd x hx => ?_) A L hκ).symm
  · have h1 : ∀ h, roOracle (Function.update L κ (some h)) κ =
        PMF.pure (h, Function.update L κ (some h)) := fun h =>
      roOracle_of_some _ _ _ (Function.update_self _ _ _)
    simp only [hd, h1, roOracle_of_none L κ hL]
    rfl
  · cases hL' : L (g d) with
    | some v =>
      rw [roOracle_of_some _ _ v (by rw [Function.update_of_ne hd, hL']),
        roOracle_of_some L _ v hL', PMF.pure_map]
      rfl
    | none =>
      rw [roOracle_of_none _ _ (by rw [Function.update_of_ne hd, hL']), roOracle_of_none L _ hL',
        PMF.map_comp]
      simp only [Function.comp_def, Prod.map_apply, id_eq, Function.update_comm hd]
  · cases hL' : L (g d) with
    | some v =>
      rw [roOracle_of_some L _ v hL', PMF.mem_support_pure_iff] at hx
      subst hx
      exact hL
    | none =>
      rw [roOracle_of_none L _ hL'] at hx
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      simpa only [Function.update_of_ne (Ne.symm hd)] using hL

/-- **A discarded query.** Against the lazy random oracle, a query whose answer is not
used does not change the output distribution. -/
theorem roOracle_discard (g : D → K) (d : D) (A : OracleAdv D H α) :
    AdvEquiv (fun L d => roOracle L (g d)) (.query d fun _ => A) A := by
  intro L
  rw [OracleAdv.run_query]
  cases hL : L (g d) with
  | some v => rw [roOracle_of_some L (g d) v hL, PMF.pure_bind]
  | none =>
    rw [roOracle_of_none L (g d) hL, PMF.bind_map]
    exact run_roOracle_update_uniform g A L (g d) hL

omit [Fintype H] [Nonempty H] in
theorem rfOracle_map_lookup [DecidableEq H] [Fintype H] [Nonempty H] (t : List (K × H)) (d : K) :
    (rfOracle t d).map (Prod.map id fun t k => List.lookup k t) =
      roOracle (fun k => List.lookup k t) d := by
  unfold rfOracle roOracle
  cases h : List.lookup d t with
  | some v => simp [h, PMF.pure_map]
  | none =>
    simp only [h, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
    congr 1
    funext v
    congr 1
    funext k
    by_cases hk : k = d
    · subst hk; simp
    · have hb : (k == d) = false := by simpa using hk
      grind

omit [Fintype H] [Nonempty H] in
theorem run_rfOracle_eq_roOracle [DecidableEq H] [Fintype H] [Nonempty H] (g : D → K)
    (A : OracleAdv D H α) :
    (OracleAdv.run (fun t d => rfOracle t (g d)) A []).map Prod.fst =
      (OracleAdv.run (fun L d => roOracle L (g d)) A emptyTable).map Prod.fst := by
  have h := OracleAdv.run_map_state (fun t d => rfOracle t (g d)) (fun L d => roOracle L (g d))
    (fun t k => List.lookup k t) (fun t d => rfOracle_map_lookup t (g d)) A []
  have he : (fun k => List.lookup k ([] : List (K × H))) = emptyTable := rfl
  rw [he] at h
  rw [← h, PMF.map_comp]
  rfl

omit [DecidableEq K] [Fintype H] [Nonempty H] in
/-- Returning the first component of the output of `X`. -/
theorem run_bind_ret_fst {β : Type} (O : S → D → PMF (H × S)) (X : OracleAdv D H (α × β))
    (s : S) :
    (OracleAdv.run O (X.bind fun x => .ret x.1) s).map Prod.fst =
      ((OracleAdv.run O X s).map Prod.fst).map Prod.fst := by
  rw [OracleAdv.run_bind, PMF.map_bind, PMF.map_comp]
  simp only [OracleAdv.run_ret, PMF.pure_map, Function.comp_def]
  exact PMF.bind_pure_comp _ _

end Discard

theorem uniformFintype_map_fst [Fintype R] [Nonempty R] [Fintype C] [Nonempty C] :
    (PMF.uniformFintype (R × C)).map Prod.fst = PMF.uniformFintype R := by
  have h : ∀ a : R, (PMF.uniformFintype C).map (fun _ => a) = PMF.pure a :=
    fun a => PMF.map_const _ _
  rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, h]
  simp_all

/-! ## The ghost world is the random function on messages -/

section Ghost

variable [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R]
  [Fintype C] [Nonempty R] [Nonempty C]

/-- A construction query answered by one block query at the reversed message. -/
def directImpl (M : R × List R) : OracleAdv (BlockQuery R C) (R × C) R :=
  .query ((M.1 :: M.2).reverse, 0) fun t => .ret t.1

omit [DecidableEq C] in
/-- The absorb walk followed by `cont` is equivalent, against the lazy random oracle on
prefixes, to one query at the full reversed prefix. -/
theorem walk_bind_equiv {β : Type} (P : List R) (m : R) (ms : List R) (last : R × C)
    (cont : R → OracleAdv (BlockQuery R C) (R × C) β) :
    AdvEquiv (fun L (d : BlockQuery R C) => roOracle L d.1) ((walk P (m :: ms) last).bind cont)
      (.query ((m :: ms).reverse ++ P, 0) fun t => cont t.1) := by
  induction ms generalizing P m last with
  | nil =>
    intro L
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rfl
  | cons m' ms ih =>
    have hk : (m :: m' :: ms).reverse ++ P = (m' :: ms).reverse ++ m :: P := by simp
    rw [hk]
    exact (AdvEquiv.query (m :: P, last) (k' := fun _ =>
      .query ((m' :: ms).reverse ++ m :: P, 0) fun t => cont t.1)
        fun t => ih (m :: P) m' t).trans
      (roOracle_discard (fun d : BlockQuery R C => d.1) _ _)

omit [DecidableEq C] in
/-- Against the lazy random oracle on prefixes, the block adversary is equivalent to `A`
with each construction query answered by one query at its reversed message. -/
theorem blockAdv_equiv_subst_directImpl {α : Type} (A : OracleAdv (R × List R) R α) :
    AdvEquiv (fun L (d : BlockQuery R C) => roOracle L d.1)
      (blockAdv A) (OracleAdv.subst directImpl A) := by
  induction A with
  | ret a => intro L; rfl
  | rand p k ih =>
    intro L
    simp only [blockAdv, OracleAdv.subst_rand, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b L)
  | query M k ih =>
    have h1 := walk_bind_equiv (C := C) [] M.1 M.2 0
      (fun r => OracleAdv.subst blockImpl (k r))
    rw [List.append_nil] at h1
    rw [blockAdv, OracleAdv.subst_query, OracleAdv.subst_query]
    exact h1.trans (AdvEquiv.query _ fun t => ih t.1)

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
  [Nonempty R] [Nonempty C] in
theorem reverse_cons_injective :
    Function.Injective fun M : R × List R => (M.1 :: M.2).reverse := by
  intro M M' h
  simp only [List.reverse_inj, List.cons.injEq] at h
  grind

/-- **The ghost world.** The block adversary against the lazy random function on
prefixes has the output distribution of `A` against the lazy random function on
messages. -/
theorem run_ghost_eq_rfOracle {α : Type} (A : OracleAdv (R × List R) R α) :
    (OracleAdv.run (fun t (d : BlockQuery R C) => rfOracle t d.1) (blockAdv A) []).map
        Prod.fst =
      (OracleAdv.run rfOracle A []).map Prod.fst := by
  rw [run_rfOracle_eq_roOracle, blockAdv_equiv_subst_directImpl A emptyTable,
    OracleAdv.run_subst, run_rfOracle_eq_roOracle (fun M => M) A]
  set f : (List R → Option (R × C)) → R × List R → Option R :=
    fun s M => (s (M.1 :: M.2).reverse).map Prod.fst with hf
  have hO : ∀ s M, (OracleAdv.run (fun L (d : BlockQuery R C) => roOracle L d.1)
      (directImpl M) s).map (Prod.map id f) = roOracle (f s) M := by
    intro s M
    simp only [directImpl, OracleAdv.run_query, OracleAdv.run_ret]
    cases hL : s (M.1 :: M.2).reverse with
    | some v =>
      have hfs : f s M = some v.1 := by
        show Option.map Prod.fst (s (M.1 :: M.2).reverse) = _
        rw [hL]; rfl
      rw [roOracle_of_some _ _ _ hL, roOracle_of_some _ _ _ hfs]
      simp [PMF.pure_map]
    | none =>
      have hfs : f s M = none := by
        show Option.map Prod.fst (s (M.1 :: M.2).reverse) = _
        rw [hL]; rfl
      rw [roOracle_of_none _ _ hL, roOracle_of_none _ _ hfs]
      conv_rhs => rw [← uniformFintype_map_fst (C := C), PMF.map_comp]
      rw [PMF.bind_map]
      simp only [Function.comp_def, PMF.map_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext v
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      congr 3
      funext M'
      by_cases hM : M' = M
      · subst hM
        simp [hf]
      · have hne : (M'.1 :: M'.2).reverse ≠ (M.1 :: M.2).reverse :=
          fun e => hM (reverse_cons_injective e)
        grind
  have h := OracleAdv.run_map_state _ _ f hO A emptyTable
  have he : f emptyTable = emptyTable := rfl
  rw [he] at h
  rw [← h, PMF.map_comp]
  rfl

end Ghost

/-! ## The lazy oracles on prefix tables -/

/-- `List.lookup` with the equality test of a `DecidableEq` instance. -/
def lk {D H : Type} [DecidableEq D] (d : D) (t : List (D × H)) : Option H := List.lookup d t

section Lazy

variable [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R]
  [Fintype C] [Nonempty R] [Nonempty C]

/-- A table entry `(Q, (x, t))`: a reversed prefix, the input of its last absorption and
the state reached. -/
abbrev Entry (R C : Type) := List R × ((R × C) × (R × C))

/-- The recorded inputs and states. -/
def inputs (T : List (Entry R C)) : List ((R × C) × (R × C)) := T.map Prod.snd

/-- The recorded prefixes and states. -/
def keys (T : List (Entry R C)) : List (List R × (R × C)) := T.map fun e => (e.1, e.2.2)

/-- Sample a uniform state for the block query `d` and record it. -/
noncomputable def freshRecord (T : List (Entry R C)) (d : BlockQuery R C) :
    PMF ((R × C) × List (Entry R C)) :=
  (PMF.uniformFintype (R × C)).map fun t => (t, (d.1, (blockInput d, t)) :: T)

/-- The lazy random function on inputs: a recorded input returns its state, otherwise a
uniform state is sampled and recorded with the prefix. -/
noncomputable def realBlock (T : List (Entry R C)) (d : BlockQuery R C) :
    PMF ((R × C) × List (Entry R C)) :=
  match lk (blockInput d) (inputs T) with
  | some t => PMF.pure (t, T)
  | none => freshRecord T d

/-- The lazy random function on prefixes: a recorded prefix returns its state, otherwise a
uniform state is sampled and recorded with the input. -/
noncomputable def ghostBlock (T : List (Entry R C)) (d : BlockQuery R C) :
    PMF ((R × C) × List (Entry R C)) :=
  match lk d.1 (keys T) with
  | some t => PMF.pure (t, T)
  | none => freshRecord T d

/-- The lookups of the prefix and of the input of `d` disagree: one is recorded and the
other is not, or both are recorded with different states. -/
def cond (T : List (Entry R C)) (d : BlockQuery R C) : Bool :=
  match lk d.1 (keys T), lk (blockInput d) (inputs T) with
  | some a, some b => decide (a ≠ b)
  | none, none => false
  | _, _ => true

theorem realBlock_eq_ghostBlock (T : List (Entry R C)) (d : BlockQuery R C)
    (h : cond T d = false) : realBlock T d = ghostBlock T d := by
  unfold cond at h
  unfold realBlock ghostBlock
  cases h1 : lk d.1 (keys T) <;> cases h2 : lk (blockInput d) (inputs T) <;>
    simp_all

/-- `realBlock` with a flag set by `cond`. -/
noncomputable def realFlag (s : List (Entry R C) × Bool) (d : BlockQuery R C) :
    PMF ((R × C) × (List (Entry R C) × Bool)) :=
  (realBlock s.1 d).map fun y => (y.1, (y.2, s.2 || cond s.1 d))

/-- `ghostBlock` with a flag set by `cond`. -/
noncomputable def ghostFlag (s : List (Entry R C) × Bool) (d : BlockQuery R C) :
    PMF ((R × C) × (List (Entry R C) × Bool)) :=
  (ghostBlock s.1 d).map fun y => (y.1, (y.2, s.2 || cond s.1 d))

theorem realFlag_apply_false (s : List (Entry R C) × Bool) (d : BlockQuery R C) (r : R × C)
    (T' : List (Entry R C)) : realFlag s d (r, (T', false)) = ghostFlag s d (r, (T', false)) := by
  cases h : cond s.1 d
  · rw [realFlag, ghostFlag, realBlock_eq_ghostBlock _ _ h]
  · simp [realFlag, ghostFlag, PMF.map_apply, h]

theorem realFlag_apply_true_false (T : List (Entry R C)) (d : BlockQuery R C) (r : R × C)
    (T' : List (Entry R C)) : realFlag (T, true) d (r, (T', false)) = 0 := by
  simp [realFlag, PMF.map_apply]

theorem ghostFlag_apply_true_false (T : List (Entry R C)) (d : BlockQuery R C) (r : R × C)
    (T' : List (Entry R C)) : ghostFlag (T, true) d (r, (T', false)) = 0 := by
  simp [ghostFlag, PMF.map_apply]

theorem realFlag_map (s : List (Entry R C) × Bool) (d : BlockQuery R C) :
    (realFlag s d).map (Prod.map id fun s => inputs s.1) = rfOracle (inputs s.1) (blockInput d) := by
  rw [realFlag, PMF.map_comp]
  unfold realBlock rfOracle
  cases h : lk (blockInput d) (inputs s.1) with
  | some t => simp only [lk] at h; simp [h, PMF.pure_map]
  | none =>
    simp only [lk, inputs] at h
    simp [h, freshRecord, PMF.map_comp, Function.comp_def, inputs]

theorem ghostFlag_map (s : List (Entry R C) × Bool) (d : BlockQuery R C) :
    (ghostFlag s d).map (Prod.map id fun s => keys s.1) = rfOracle (keys s.1) d.1 := by
  rw [ghostFlag, PMF.map_comp]
  unfold ghostBlock rfOracle
  cases h : lk d.1 (keys s.1) with
  | some t => simp only [lk] at h; simp [h, PMF.pure_map]
  | none =>
    simp only [lk, keys] at h
    simp [h, freshRecord, PMF.map_comp, Function.comp_def, keys]

end Lazy

/-! ## The bad event in the ghost world -/

section LookupLemmas

variable {D H : Type} [DecidableEq D]

theorem lk_mem {t : List (D × H)} {d : D} {h : H} (hl : lk d t = some h) : (d, h) ∈ t :=
  HashThenRF.mem_of_lookup_eq_some t d h hl

theorem lk_none {t : List (D × H)} {d : D} (hl : lk d t = none) : ∀ p ∈ t, p.1 ≠ d := by
  intro p hp he
  have := List.lookup_eq_none_iff.mp hl p hp
  subst he
  simp at this

end LookupLemmas

section Bad

variable [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C]

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq C] in
theorem lk_keys_some {T : List (Entry R C)} {Q : List R} {t : R × C}
    (h : lk Q (keys T) = some t) : ∃ x, (Q, (x, t)) ∈ T := by
  obtain ⟨e, he, hee⟩ := List.mem_map.mp (lk_mem h)
  obtain ⟨Q', x, t'⟩ := e
  simp only [Prod.mk.injEq] at hee
  obtain ⟨rfl, rfl⟩ := hee
  grind

omit [AddCommGroup R] [AddCommGroup C] in
theorem lk_inputs_some {T : List (Entry R C)} {x t : R × C}
    (h : lk x (inputs T) = some t) : ∃ Q, (Q, (x, t)) ∈ T := by
  obtain ⟨e, he, hee⟩ := List.mem_map.mp (lk_mem h)
  obtain ⟨Q, x', t'⟩ := e
  simp only at hee
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hee
  grind

/-- `Bad T`: a recorded state has capacity `0`, or two entries with distinct prefixes have
states of equal capacity. -/
def Bad (T : List (Entry R C)) : Prop :=
  (∃ e ∈ T, e.2.2.2 = 0) ∨ ∃ e ∈ T, ∃ e' ∈ T, e.1 ≠ e'.1 ∧ e.2.2.2 = e'.2.2.2

/-- `s` is the state reached on the reversed prefix `P`: the zero state for `P = []`, and
otherwise a state recorded for `P`. -/
def ParentState (T : List (Entry R C)) (P : List R) (s : R × C) : Prop :=
  (P = [] ∧ s = 0) ∨ ∃ x, (P, (x, s)) ∈ T

/-- The ghost table invariant: every prefix is recorded once, and an entry
`(m :: P, (x, t))` has input `x = s + (m, 0)` for the state `s` reached on `P`. -/
def GoodTable (T : List (Entry R C)) : Prop :=
  (T.map Prod.fst).Nodup ∧ ∀ e ∈ T, ∃ m P s, e.1 = m :: P ∧ ParentState T P s ∧ e.2.1 = s + (m, 0)

/-- The flagged ghost invariant: a good table, and a set flag implies `Bad`. -/
def FlagInv (s : List (Entry R C) × Bool) : Prop := GoodTable s.1 ∧ (s.2 = true → Bad s.1)

omit [AddCommGroup R] [DecidableEq R] [DecidableEq C] in
theorem bad_mono {T T' : List (Entry R C)} (h : ∀ e ∈ T, e ∈ T') (hb : Bad T) : Bad T' := by
  rcases hb with ⟨e, he, h0⟩ | ⟨e, he, e', he', hne, hc⟩
  · exact Or.inl ⟨e, h e he, h0⟩
  · unfold Bad; grind

omit [DecidableEq R] [DecidableEq C] in
theorem parentState_cons {T : List (Entry R C)} {P : List R} {s : R × C} (e : Entry R C)
    (h : ParentState T P s) : ParentState (e :: T) P s := by
  rcases h with h | ⟨x, hx⟩
  · exact Or.inl h
  · unfold ParentState; grind

omit [DecidableEq R] [DecidableEq C] in
theorem parentState_unique {T : List (Entry R C)} (hT : GoodTable T) {P : List R}
    {s s' : R × C} (h₁ : ParentState T P s) (h₂ : ParentState T P s') : s = s' := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨x, hx⟩ <;> rcases h₂ with ⟨hP, rfl⟩ | ⟨x', hx'⟩
  · rfl
  · obtain ⟨m, P', s'', he, -, -⟩ := hT.2 _ hx'
    simp at he
  · subst hP
    obtain ⟨m, P', s'', he, -, -⟩ := hT.2 _ hx
    simp at he
  · have := List.inj_on_of_nodup_map hT.1 hx hx' rfl
    simp only [Prod.mk.injEq] at this
    exact this.2.2

omit [DecidableEq C] in
/-- Without `Bad`, equal inputs come from the same prefix and block. -/
theorem input_eq {T : List (Entry R C)} (hT : GoodTable T) (hb : ¬Bad T) {P P' : List R}
    {s s' : R × C} (h₁ : ParentState T P s) (h₂ : ParentState T P' s') {m m' : R}
    (h : s + (m, 0) = s' + (m', 0)) : P = P' ∧ m = m' := by
  have h1 : s.1 + m = s'.1 + m' := by simpa using congrArg Prod.fst h
  have h2 : s.2 = s'.2 := by simpa using congrArg Prod.snd h
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨x, hx⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨x', hx'⟩
  · exact ⟨rfl, by simpa using h1⟩
  · exact absurd (Or.inl ⟨_, hx', by simpa using h2.symm⟩) hb
  · exact absurd (Or.inl ⟨_, hx, by simpa using h2⟩) hb
  · by_cases hPP : P = P'
    · subst hPP
      have hs := parentState_unique hT (Or.inr ⟨x, hx⟩) (Or.inr ⟨x', hx'⟩)
      subst hs
      exact ⟨rfl, add_left_cancel h1⟩
    · exact absurd (Or.inr ⟨_, hx, _, hx', hPP, h2⟩) hb

/-- **The lookups agree without `Bad`.** For a good table and a block query at a prefix
whose parent state is `s`, `cond` implies `Bad`. -/
theorem bad_of_cond {T : List (Entry R C)} (hT : GoodTable T) {P : List R} {s : R × C}
    (hP : ParentState T P s) (m : R) (hc : cond T (m :: P, s) = true) : Bad T := by
  by_contra hb
  have hin : blockInput ((m :: P, s) : BlockQuery R C) = s + (m, 0) := rfl
  unfold cond at hc
  cases h1 : lk (m :: P) (keys T) with
  | some a =>
    obtain ⟨x₀, hx₀⟩ := lk_keys_some h1
    obtain ⟨m₁, P₁, s₁, he, hP₁, hx⟩ := hT.2 _ hx₀
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hs := parentState_unique hT hP hP₁
    subst hs
    simp only at hx
    cases h2 : lk (blockInput ((m :: P, s) : BlockQuery R C)) (inputs T) with
    | none =>
      exact lk_none h2 (x₀, a) (List.mem_map.mpr ⟨_, hx₀, rfl⟩) (by rw [hx, hin])
    | some b =>
      rw [h1, h2] at hc
      obtain ⟨Q, hQ⟩ := lk_inputs_some h2
      obtain ⟨m₂, P₂, s₂, he₂, hP₂, hx₂⟩ := hT.2 _ hQ
      simp only at he₂ hx₂
      rw [hin] at hx₂
      obtain ⟨rfl, rfl⟩ := input_eq hT hb hP hP₂ hx₂
      subst he₂
      have := List.inj_on_of_nodup_map hT.1 hx₀ hQ rfl
      simp only [Prod.mk.injEq] at this
      simp [this.2.2] at hc
  | none =>
    cases h2 : lk (blockInput ((m :: P, s) : BlockQuery R C)) (inputs T) with
    | none =>
      rw [h1, h2] at hc
      simp at hc
    | some b =>
      obtain ⟨Q, hQ⟩ := lk_inputs_some h2
      obtain ⟨m₂, P₂, s₂, he₂, hP₂, hx₂⟩ := hT.2 _ hQ
      simp only at he₂ hx₂
      rw [hin] at hx₂
      obtain ⟨rfl, rfl⟩ := input_eq hT hb hP hP₂ hx₂
      exact lk_none h1 (Q, b) (List.mem_map.mpr ⟨_, hQ, rfl⟩) he₂

variable [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

omit [DecidableEq C] in
theorem ghostBlock_support {T : List (Entry R C)} (hT : GoodTable T) {P : List R} {s : R × C}
    (hP : ParentState T P s) (m : R) :
    ∀ y ∈ (ghostBlock T (m :: P, s)).support,
      GoodTable y.2 ∧ ParentState y.2 (m :: P) y.1 ∧ ∀ e ∈ T, e ∈ y.2 := by
  intro y hy
  unfold ghostBlock at hy
  cases h1 : lk (m :: P) (keys T) with
  | some t =>
    rw [h1, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨x, hx⟩ := lk_keys_some h1
    exact ⟨hT, Or.inr ⟨x, hx⟩, fun e he => he⟩
  | none =>
    rw [h1, freshRecord, PMF.support_map] at hy
    obtain ⟨t, -, rfl⟩ := hy
    refine ⟨⟨?_, ?_⟩, Or.inr ⟨_, List.mem_cons_self⟩, fun e he => List.mem_cons_of_mem _ he⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hT.1⟩
      obtain ⟨e, he, hee⟩ := List.mem_map.mp hmem
      exact lk_none h1 (e.1, e.2.2) (List.mem_map.mpr ⟨e, he, rfl⟩) hee
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨m, P, s, rfl, parentState_cons _ hP, rfl⟩
      · obtain ⟨m', P', s', h1', h2', h3'⟩ := hT.2 e he
        exact ⟨m', P', s', h1', parentState_cons _ h2', h3'⟩

theorem ghostFlag_support {s : List (Entry R C) × Bool} (hJ : FlagInv s) {P : List R}
    {last : R × C} (hP : ParentState s.1 P last) (m : R) :
    ∀ y ∈ (ghostFlag s (m :: P, last)).support, FlagInv y.2 ∧ ParentState y.2.1 (m :: P) y.1 := by
  intro y hy
  rw [ghostFlag, PMF.support_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hG, hP', hsub⟩ := ghostBlock_support hJ.1 hP m z hz
  refine ⟨⟨hG, fun hf => ?_⟩, hP'⟩
  simp only [Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · exact bad_mono hsub (hJ.2 hf)
  · exact bad_mono hsub (bad_of_cond hJ.1 hP m hf)

theorem run_ghostFlag_walk_inv (P ms : List R) (last : R × C) (s : List (Entry R C) × Bool)
    (hJ : FlagInv s) (hP : ParentState s.1 P last) :
    ∀ y ∈ (OracleAdv.run ghostFlag (walk P ms last) s).support, FlagInv y.2 := by
  induction ms generalizing P last s with
  | nil =>
    intro y hy
    simp only [walk, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hJ
  | cons m ms ih =>
    intro y hy
    simp only [walk, OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨hJ', hP'⟩ := ghostFlag_support hJ hP m z hz
    exact ih (m :: P) z.1 z.2 hJ' hP' y hy

/-- Every final state of the block adversary against the flagged ghost oracle satisfies
`FlagInv`. -/
theorem run_ghostFlag_blockAdv_inv {α : Type} (A : OracleAdv (R × List R) R α) :
    ∀ y ∈ (OracleAdv.run ghostFlag (blockAdv (C := C) A) ([], false)).support, FlagInv y.2 := by
  have hJ0 : FlagInv (([] : List (Entry R C)), false) :=
    ⟨⟨List.nodup_nil, by simp⟩, by simp⟩
  have hinv : ∀ (u : List (Entry R C) × Bool) (M : R × List R), FlagInv u →
      ∀ x ∈ (OracleAdv.run ghostFlag (blockImpl M) u).support, FlagInv x.2 :=
    fun u M hu x hx => run_ghostFlag_walk_inv [] _ 0 u hu (Or.inl ⟨rfl, rfl⟩) x hx
  have hsim := OracleAdv.run_support_inv
    (fun u M => OracleAdv.run (ghostFlag (R := R) (C := C)) (blockImpl M) u) FlagInv
    (fun s d x hs hx => hinv s d hs x hx) A
    ([], false) hJ0
  intro y hy
  rw [blockAdv, OracleAdv.run_subst] at hy
  exact hsim y hy

/-! ## The probability of the bad event -/

/-- The capacities that make a new state bad: `0` and the recorded capacities. -/
def capSet (T : List (Entry R C)) : Finset C := insert 0 (T.map fun e => e.2.2.2).toFinset

omit [AddCommGroup R] [DecidableEq R] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem card_capSet_le (T : List (Entry R C)) : (capSet T).card ≤ T.length + 1 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((List.toFinset_card_le _).trans (by simp)) 1)

omit [AddCommGroup R] [DecidableEq R] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem not_bad_cons {T : List (Entry R C)} (hb : ¬Bad T) (e : Entry R C)
    (he : e.2.2.2 ∉ capSet T) : ¬Bad (e :: T) := by
  have hmem : ∀ e' ∈ T, e'.2.2.2 ∈ capSet T := fun e' he' =>
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', he', rfl⟩))
  rintro (⟨e', he', h0⟩ | ⟨e₁, h₁, e₂, h₂, hne, hc⟩)
  · rcases List.mem_cons.mp he' with rfl | he'
    · exact he (by rw [h0]; exact Finset.mem_insert_self _ _)
    · exact hb (Or.inl ⟨e', he', h0⟩)
  · rcases List.mem_cons.mp h₁ with h1e | h1T <;> rcases List.mem_cons.mp h₂ with h2e | h2T
    · exact hne (by rw [h1e, h2e])
    · grind
    · grind
    · exact hb (Or.inr ⟨e₁, h1T, e₂, h2T, hne, hc⟩)

/-- **Birthday bound for the bad event.** From a table that is not bad, an adversary
asking at most `n` block queries against the flagged ghost oracle reaches a bad table
with probability at most `(∑ i < n, (|T| + i + 1)) / |C|`. -/
theorem run_ghostFlag_bad_le {α : Type} (B : OracleAdv (BlockQuery R C) (R × C) α) (n : ℕ)
    (hB : B.IsQueryBound n) (T : List (Entry R C)) (fl : Bool) (hT : ¬Bad T) :
    (OracleAdv.run ghostFlag B (T, fl)).toOuterMeasure {y | Bad y.2.1} ≤
      ((∑ i ∈ Finset.range n, (T.length + i + 1) : ℕ) : ℝ≥0∞) / Fintype.card C := by
  induction B generalizing n T fl with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply, ite_eq_right (by simpa using hT)]
    simp
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (OracleAdv.run ghostFlag (k b) (T, fl)).toOuterMeasure {y | Bad y.2.1}
        ≤ ∑' b, p b * (((∑ i ∈ Finset.range n, (T.length + i + 1) : ℕ) : ℝ≥0∞) /
            Fintype.card C) :=
          ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b n (hB b) T fl hT
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    cases n with
    | zero => exact hB.elim
    | succ n =>
    have hk : ∀ r, (k r).IsQueryBound n := hB
    rw [OracleAdv.run_query, ghostFlag, PMF.bind_map]
    unfold ghostBlock
    cases h1 : lk d.1 (keys T) with
    | some t =>
      simp only [PMF.pure_bind, Function.comp_apply]
      exact (ih t n (hk t) T _ hT).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ n)))) _)
    | none =>
      simp only [freshRecord, PMF.bind_map, Function.comp_def]
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      simp only [PMF.uniformFintype_apply]
      set N : ℝ≥0∞ := (Fintype.card (R × C) : ℝ≥0∞)
      set Bn : ℝ≥0∞ := ((∑ i ∈ Finset.range n, ((T.length + 1) + i + 1) : ℕ) : ℝ≥0∞) /
        Fintype.card C
      have hterm : ∀ t : R × C, (OracleAdv.run ghostFlag (k t)
          ((d.1, (blockInput d, t)) :: T, fl || cond T d)).toOuterMeasure {y | Bad y.2.1} ≤
          (if t.2 ∈ capSet T then 1 else 0) + Bn := by
        intro t
        by_cases ht : t.2 ∈ capSet T
        · rw [ite_eq_left ht]
          exact ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))).trans le_self_add
        · rw [ite_eq_right ht, zero_add]
          have h := ih t n (hk t) ((d.1, (blockInput d, t)) :: T) (fl || cond T d)
            (not_bad_cons hT _ ht)
          rwa [List.length_cons] at h
      have hN0 : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
      have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
      have hcard : (Finset.univ.filter fun t : R × C => t.2 ∈ capSet T).card =
          Fintype.card R * (capSet T).card := by
        rw [show (Finset.univ.filter fun t : R × C => t.2 ∈ capSet T) =
          Finset.univ ×ˢ capSet T by ext t; simp, Finset.card_product, Finset.card_univ]
      have hR0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
      have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
      have hfrac : N⁻¹ * ((Fintype.card R * (capSet T).card : ℕ) : ℝ≥0∞) ≤
          ((T.length + 1 : ℕ) : ℝ≥0∞) / Fintype.card C := by
        simp only [N, Fintype.card_prod, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inl hR0) (Or.inl (ENNReal.natCast_ne_top _)),
          show ((Fintype.card R : ℝ≥0∞))⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
            ((Fintype.card R : ℝ≥0∞) * ((capSet T).card : ℝ≥0∞)) =
            ((Fintype.card R : ℝ≥0∞))⁻¹ * (Fintype.card R : ℝ≥0∞) *
              ((Fintype.card C : ℝ≥0∞)⁻¹ * ((capSet T).card : ℝ≥0∞)) by ring,
          ENNReal.inv_mul_cancel hR0 (ENNReal.natCast_ne_top _), one_mul, ENNReal.div_eq_inv_mul]
        gcongr
        exact_mod_cast card_capSet_le T
      calc ∑ t : R × C, N⁻¹ * (OracleAdv.run ghostFlag (k t)
            ((d.1, (blockInput d, t)) :: T, fl || cond T d)).toOuterMeasure {y | Bad y.2.1}
          ≤ ∑ t : R × C, N⁻¹ * ((if t.2 ∈ capSet T then 1 else 0) + Bn) :=
            Finset.sum_le_sum fun t _ => by gcongr; exact hterm t
        _ = N⁻¹ * ((Fintype.card R * (capSet T).card : ℕ) : ℝ≥0∞) + Bn := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc,
              ENNReal.inv_mul_cancel hN0 hNt, one_mul, hcard]
        _ ≤ ((T.length + 1 : ℕ) : ℝ≥0∞) / Fintype.card C + Bn := by gcongr
        _ = _ := by
            rw [ENNReal.div_add_div_same, Finset.sum_range_succ']
            congr 1
            push_cast
            rw [add_comm]
            congr 1
            · grind
            · ring

omit [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem sum_range_add_one (n : ℕ) : ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) / 2 := by
  have h : ∑ i ∈ Finset.range n, (i + 1) = ∑ i ∈ Finset.range (n + 1), i := by
    rw [Finset.sum_range_succ']
    simp
  rw [h, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

end Bad

/-! ## The PRF bound -/

section Bound

variable [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R]
  [Fintype C] [Nonempty R] [Nonempty C]

/-- The sponge over a uniformly random permutation of `R × C` answers the construction
queries of `A`; the permutation is not available to `A`. -/
noncomputable def spongePermGame (A : OracleAdv (R × List R) R Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleAdv.run (eagerOracle (fun g M => spongeOut g 0 M) ⇑π) A ()).map Prod.fst)

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R]
  [Fintype C] [Nonempty R] [Nonempty C] in
theorem advantage_comm (G₀ G₁ : SPComp Bool) : Advantage G₀ G₁ = Advantage G₁ G₀ :=
  max_comm _ _

omit [Nonempty R] [Nonempty C] in
theorem spongePermGame_eq (A : OracleAdv (R × List R) R Bool) :
    spongePermGame (C := C) A =
      idealPermGame (OracleAdv.mapQuery PermQuery.fwd
        (OracleAdv.mapQuery blockInput (blockAdv (C := C) A))) := by
  unfold spongePermGame idealPermGame
  congr 1
  refine congrArg _ (funext fun π => ?_)
  rw [OracleAdv.run_mapQuery, OracleAdv.run_mapQuery,
    ← run_blockAdv_eager]
  rfl

/-- **Identical until bad.** The lazy random function on inputs, queried by the absorb
walk, is distinguished from the lazy random function on messages with advantage at most
`σ(σ+1)/2 / |C|`. -/
theorem rfGame_blockAdv_advantage_le (A : OracleAdv (R × List R) R Bool) (σ : ℕ)
    (hA : A.IsQueryBoundBy msgCost σ) :
    Advantage (rfGame (OracleAdv.mapQuery blockInput (blockAdv (C := C) A)))
      (rfGame A) ≤ ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C := by
  set B := blockAdv (C := C) A
  set p₁ := OracleAdv.run realFlag B ([], false)
  set p₂ := OracleAdv.run ghostFlag B ([], false)
  have hagree : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := fun a t =>
    OracleAdv.run_apply_flag_false_eq _ _ realFlag_apply_true_false ghostFlag_apply_true_false
      (fun s d r t' => realFlag_apply_false s d r t') B _ a t
  have hreal : prTrue (rfGame (OracleAdv.mapQuery blockInput B))
      Heap.empty = p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
    rw [rfGame, prTrue_liftPMF, OracleAdv.run_mapQuery,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have h : p₁.map (Prod.map id fun s => inputs s.1) =
        OracleAdv.run (fun t d => rfOracle t (blockInput d)) B [] :=
      OracleAdv.run_map_state realFlag (fun t d => rfOracle t (blockInput d))
        (fun s => inputs s.1) realFlag_map B ([], false)
    rw [← h, PMF.toOuterMeasure_map_apply]
    rfl
  have hideal : prTrue (rfGame A) Heap.empty = p₂.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
    rw [rfGame, prTrue_liftPMF, ← run_ghost_eq_rfOracle (C := C),
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have h : p₂.map (Prod.map id fun s => keys s.1) =
        OracleAdv.run (fun t (d : BlockQuery R C) => rfOracle t d.1) B [] :=
      OracleAdv.run_map_state ghostFlag (fun t (d : BlockQuery R C) => rfOracle t d.1)
        (fun s => keys s.1) ghostFlag_map B ([], false)
    rw [← h, PMF.toOuterMeasure_map_apply]
    rfl
  have hflag : p₂.toOuterMeasure {x | x.2.2 = true} ≤
      ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C := by
    have hinv := run_ghostFlag_blockAdv_inv (C := C) A
    refine (PMF.toOuterMeasure_mono p₂ (t := {y | Bad y.2.1}) fun y hy => ?_).trans ?_
    · exact (hinv y hy.2).2 hy.1
    · have h := run_ghostFlag_bad_le B σ (isQueryBound_blockAdv A σ hA) [] false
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

/-- **The sponge over a random permutation is a PRF.** For every adversary whose
construction queries have total length at most `σ` blocks, the advantage in distinguishing
the sponge over a uniformly random permutation of `R × C` from a random function on
nonempty messages is at most `σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`. -/
theorem spongePRF_advantage_le (A : OracleAdv (R × List R) R Bool) (σ : ℕ)
    (hA : A.IsQueryBoundBy msgCost σ) :
    Advantage (spongePermGame (C := C) A) (rfGame A) ≤
      ((σ * (σ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (R × C) +
        ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C := by
  rw [spongePermGame_eq]
  refine (advantage_triangle _ (rfGame (OracleAdv.mapQuery blockInput
    (blockAdv (C := C) A))) _).trans (add_le_add ?_ (rfGame_blockAdv_advantage_le A σ hA))
  rw [advantage_comm]
  exact rf_idealPerm_advantage_le _ σ
    (OracleAdv.isQueryBound_mapQuery _ (isQueryBound_blockAdv A σ hA))

end Bound

end CatCrypt.Crypto.IdealModels.Sponge
