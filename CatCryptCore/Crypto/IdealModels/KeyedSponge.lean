/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.SpongePRF

/-!
# The inner-keyed sponge is a PRF in the ideal permutation model

The inner-keyed sponge with key `k ∈ C` and public permutation `π` of `R × C` absorbs a
nonempty message from the state `(0, k)` and returns the rate part of the final state
(Chang–Dworkin–Hong–Kelsey–Nandi 2012; Andreeva–Daemen–Mennink–Van Assche 2015).

The adversary asks construction queries `inl M` and permutation queries `inr q` in both
directions. Answers lie in `R × C`; a construction answer is the output with capacity
`0`. In the real game `k` and `π` are uniform. In the ideal game the construction is a
lazily sampled random function on messages and `π` is uniform.

## Main definitions

* `iksAnswer`, `iksRealGame A` — the inner-keyed sponge and the real game
* `iksIdealOracle`, `iksIdealGame A` — the ideal game
* `costC`, `costPerm` — the number of absorbed blocks and of permutation queries
* `emReduction A` — the Even–Mansour adversary: the absorb walk of a construction query
  becomes forward construction queries, permutation queries pass through
* `withPerm π A` — `A` with its permutation queries answered by `π`

## Main results

* `iksAdvantage_le` — when `c + c = 0` for all `c : C`, for every adversary whose
  construction queries have total length at most `σ` blocks and that asks at most `p`
  permutation queries, the advantage is at most
  `2σp / |C| + σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`

## Proof

When `c + c = 0`, the inner-keyed sponge over `π` is the sponge from `0` over the
Even–Mansour permutation `x ↦ π (x + (0, k)) + (0, k)` (`spongeState_emPerm`). The
Even–Mansour bound with the key drawn from `C` (`emAdvantageOf_le`) replaces this
permutation by an independent uniform permutation `σ`, at cost `2σp / |C|`. For each
fixed `π`, the adversary `withPerm π A` asks construction queries only, and
`spongePRF_advantage_le` bounds its advantage against the sponge over `σ`; averaging over
`π` keeps the bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels.KeyedSponge

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.IdealModels
open CatCrypt.Crypto.IdealModels.Sponge CatCrypt.Crypto.IdealModels.EvenMansour
open scoped ENNReal

/-! ## Deterministic simulation -/

section Simulation

variable {D D' R R' α : Type}

/-- An adversary with its queries replaced by programs, run against a stateless oracle,
when every program `impl d` returns `g d` deterministically, is `A` run against the oracle
answering `g`. -/
theorem run_subst_det (O : Unit → D' → PMF (R' × Unit))
    (impl : D → OracleAdv D' R' R) (g : D → R)
    (himpl : ∀ d, OracleAdv.run O (impl d) () = PMF.pure (g d, ()))
    (A : OracleAdv D R α) :
    OracleAdv.run O (OracleAdv.subst impl A) () =
      OracleAdv.run (fun (_ : Unit) d => PMF.pure (g d, ())) A () := by
  rw [OracleAdv.run_subst]
  congr 1
  funext s d
  exact himpl d

theorem isQueryBoundBy_mapQuery_walk {C : Type} [AddCommGroup R] [AddCommGroup C]
    (c : BlockQuery R C → D') (cost : D' → ℕ) (w : ℕ) (hc : ∀ d, cost (c d) = w)
    (P ms : List R) (last : R × C) :
    (OracleAdv.mapQuery c (walk P ms last)).IsQueryBoundBy cost
      (ms.length * w) := by
  induction ms generalizing P last with
  | nil => trivial
  | cons m ms ih =>
    refine ⟨by rw [hc, List.length_cons, Nat.succ_mul]; exact Nat.le_add_left _ _, fun t => ?_⟩
    rw [hc, List.length_cons, Nat.succ_mul, Nat.add_sub_cancel]
    simp_all

end Simulation

/-! ## Averaging over a shared random object -/

/-- A pointwise advantage bound for games indexed by `a` bounds the advantage of the
games averaged over the same distribution of `a`. -/
theorem advantage_liftPMF_bind_le {α : Type} (μ : PMF α) (P Q : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, Advantage (liftPMF (P a)) (liftPMF (Q a)) ≤ ε) :
    Advantage (liftPMF (μ.bind P)) (liftPMF (μ.bind Q)) ≤ ε := by
  have h' : ∀ a, P a true ≤ Q a true + ε ∧ Q a true ≤ P a true + ε := by
    intro a
    have ha := h a
    rw [Advantage, prTrue_liftPMF, prTrue_liftPMF] at ha
    exact ⟨tsub_le_iff_left.mp (le_max_left _ _ |>.trans ha),
      tsub_le_iff_left.mp (le_max_right _ _ |>.trans ha)⟩
  have hsum : ∀ (f g : α → PMF Bool), (∀ a, f a true ≤ g a true + ε) →
      (μ.bind f) true ≤ (μ.bind g) true + ε := by
    intro f g hfg
    rw [PMF.bind_apply, PMF.bind_apply]
    calc ∑' a, μ a * f a true ≤ ∑' a, μ a * (g a true + ε) :=
          ENNReal.tsum_le_tsum fun a => by gcongr; exact hfg a
      _ = ∑' a, μ a * g a true + ε := by
          simp only [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Advantage, prTrue_liftPMF, prTrue_liftPMF]
  exact max_le (tsub_le_iff_left.mpr (hsum P Q fun a => (h' a).1))
    (tsub_le_iff_left.mpr (hsum Q P fun a => (h' a).2))

/-! ## Games -/

variable {R C : Type} [AddCommGroup R] [AddCommGroup C]

/-- A construction query `inl M` or a permutation query `inr q`. -/
abbrev KSQuery (R C : Type) := (R × List R) ⊕ PermQuery (R × C)

/-- Construction queries cost their number of blocks. -/
def costC : KSQuery R C → ℕ
  | .inl M => msgCost M
  | .inr _ => 0

/-- Permutation queries count one. -/
def costPerm : KSQuery R C → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The answers of the inner-keyed sponge with key `k` and permutation `π`. -/
def iksAnswer (kπ : C × Equiv.Perm (R × C)) : KSQuery R C → R × C
  | .inl M => (spongeOut kπ.2 (0, kπ.1) M, 0)
  | .inr q => permAnswer kπ.2 q

/-- The answers with the sponge over `σ` from `0` and the permutation `π`. -/
def hybAnswer (σπ : Equiv.Perm (R × C) × Equiv.Perm (R × C)) : KSQuery R C → R × C
  | .inl M => (spongeOut σπ.1 0 M, 0)
  | .inr q => permAnswer σπ.2 q

variable [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

/-- The real game: uniform key in `C` and uniform permutation. -/
noncomputable def iksRealGame (A : OracleAdv (KSQuery R C) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype C).bind fun k =>
    (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleAdv.run (eagerOracle iksAnswer (k, π)) A ()).map Prod.fst)

/-- The ideal oracle: a lazy random function on messages and the permutation `π`. -/
noncomputable def iksIdealOracle (π : Equiv.Perm (R × C)) (t : List ((R × List R) × R)) :
    KSQuery R C → PMF ((R × C) × List ((R × List R) × R))
  | .inl M => (rfOracle t M).map fun y => ((y.1, 0), y.2)
  | .inr q => PMF.pure (permAnswer π q, t)

/-- The ideal game: uniform permutation and a lazy random function on messages. -/
noncomputable def iksIdealGame (A : OracleAdv (KSQuery R C) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleAdv.run (iksIdealOracle π) A []).map Prod.fst)

/-! ## The Even–Mansour step -/

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
/-- With `κ + κ = 0`, the sponge over the Even–Mansour permutation with key `κ` from
`s + κ` is the sponge over `π` from `s`, shifted by `κ`. -/
theorem spongeState_emPerm (π : Equiv.Perm (R × C)) (κ : R × C) (hκ : κ + κ = 0)
    (s : R × C) (ms : List R) :
    spongeState (emPerm π κ) (s + κ) ms = spongeState π s ms + κ := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [spongeState, emPerm_apply]
    have h : s + κ + (m, 0) + κ = s + (m, 0) := by
      calc s + κ + (m, 0) + κ = s + (m, 0) + (κ + κ) := by abel
        _ = s + (m, 0) := by rw [hκ, add_zero]
    rw [h, ih]

/-- The Even–Mansour program answering a query of the keyed-sponge adversary. -/
def emImpl : KSQuery R C → OracleAdv (EMQuery (R × C)) (R × C) (R × C)
  | .inl M =>
    (OracleAdv.mapQuery (fun d => Sum.inl (PermQuery.fwd (blockInput d)))
      (walk [] (M.1 :: M.2) 0)).bind fun x => .ret (x, 0)
  | .inr q => .query (.inr q) fun a => .ret a

/-- The Even–Mansour adversary built from a keyed-sponge adversary. -/
def emReduction (A : OracleAdv (KSQuery R C) (R × C) Bool) :
    OracleAdv (EMQuery (R × C)) (R × C) Bool :=
  OracleAdv.subst emImpl A

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem run_emImpl (a : (R × C) × Equiv.Perm (R × C)) (d : KSQuery R C) :
    OracleAdv.run (eagerOracle realAnswer a) (emImpl d) () =
      PMF.pure ((match d with
        | .inl M => ((spongeState (emPerm a.2 a.1) 0 (M.1 :: M.2)).1, 0)
        | .inr q => permAnswer a.2 q), ()) := by
  cases d with
  | inl M =>
    simp only [emImpl, OracleAdv.run_bind, OracleAdv.run_mapQuery]
    have h := run_walk_eager (emPerm a.2 a.1) [] (M.1 :: M.2) 0
    have he : (fun (s : Unit) (d : BlockQuery R C) =>
        eagerOracle realAnswer a s (Sum.inl (PermQuery.fwd (blockInput d)))) =
        fun _ d => PMF.pure (emPerm a.2 a.1 (blockInput d), ()) := rfl
    rw [he, h, PMF.pure_bind]
    rfl
  | inr q => simp [emImpl, eagerOracle, realAnswer]

omit [Nonempty R] in
/-- The real Even–Mansour game of the reduction, with key `(0, k)` for uniform `k`, is the
real keyed-sponge game. -/
theorem emRealGameOf_emReduction (hC : ∀ c : C, c + c = 0)
    (A : OracleAdv (KSQuery R C) (R × C) Bool) :
    emRealGameOf (fun k : C => ((0 : R), k)) (emReduction A) = iksRealGame A := by
  unfold emRealGameOf iksRealGame
  congr 1
  refine congrArg _ (funext fun k => congrArg _ (funext fun π => ?_))
  have hκ : ((0 : R), k) + ((0 : R), k) = 0 := by
    simp_all
  rw [emReduction, run_subst_det _ emImpl _ (run_emImpl _)]
  congr 2
  funext _ d
  cases d with
  | inl M =>
    simp only [iksAnswer, eagerOracle, spongeOut]
    have h0 : (0 : R × C) = ((0 : R), k) + ((0 : R), k) := hκ.symm
    rw [h0, spongeState_emPerm π _ hκ]
    simp
  | inr q => rfl

omit [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R]
  [Nonempty C] in
theorem prod_zero_injective : Function.Injective fun k : C => ((0 : R), k) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- The hybrid game: the sponge over a uniform permutation `σ` and an independent
uniform permutation `π`. -/
noncomputable def hybGame (A : OracleAdv (KSQuery R C) (R × C) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun σ =>
    (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
      (OracleAdv.run (eagerOracle hybAnswer (σ, π)) A ()).map Prod.fst)

omit [Nonempty R] [Nonempty C] in
theorem emIdealGame_emReduction (A : OracleAdv (KSQuery R C) (R × C) Bool) :
    emIdealGame (emReduction A) = hybGame A := by
  unfold emIdealGame hybGame
  congr 1
  refine congrArg _ (funext fun σ => congrArg _ (funext fun π => ?_))
  have himpl : ∀ d, OracleAdv.run (eagerOracle idealAnswer (σ, π)) (emImpl d) () =
      PMF.pure (hybAnswer (σ, π) d, ()) := by
    intro d
    cases d with
    | inl M =>
      simp only [emImpl, OracleAdv.run_bind, OracleAdv.run_mapQuery]
      have h := run_walk_eager (σ : R × C → R × C) [] (M.1 :: M.2) 0
      have he : (fun (s : Unit) (d : BlockQuery R C) =>
          eagerOracle idealAnswer (σ, π) s (Sum.inl (PermQuery.fwd (blockInput d)))) =
          fun _ d => PMF.pure (σ (blockInput d), ()) := rfl
      rw [he, h, PMF.pure_bind]
      rfl
    | inr q => simp [emImpl, eagerOracle, idealAnswer, hybAnswer]
  rw [emReduction, run_subst_det _ emImpl _ himpl]
  rfl

/-! ## Answering permutation queries with a fixed permutation -/

/-- The program answering a query of the keyed-sponge adversary with construction queries
only, the permutation queries answered by `π`. -/
def permImpl (π : Equiv.Perm (R × C)) : KSQuery R C → OracleAdv (R × List R) R (R × C)
  | .inl M => .query M fun r => .ret (r, 0)
  | .inr q => .ret (permAnswer π q)

/-- `A` with its permutation queries answered by `π`. -/
def withPerm (π : Equiv.Perm (R × C)) (A : OracleAdv (KSQuery R C) (R × C) Bool) :
    OracleAdv (R × List R) R Bool :=
  OracleAdv.subst (permImpl π) A

omit [AddCommGroup R] [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R]
  [Nonempty C] in
theorem isQueryBoundBy_withPerm (π : Equiv.Perm (R × C))
    (A : OracleAdv (KSQuery R C) (R × C) Bool) (σ : ℕ) (hA : A.IsQueryBoundBy costC σ) :
    (withPerm π A).IsQueryBoundBy msgCost σ := by
  refine OracleAdv.isQueryBoundBy_subst costC msgCost (fun d => ?_) hA
  cases d with
  | inl M => exact ⟨le_rfl, fun _ => trivial⟩
  | inr q => trivial

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem run_hyb_withPerm (σ π : Equiv.Perm (R × C)) (A : OracleAdv (KSQuery R C) (R × C) Bool) :
    (OracleAdv.run (eagerOracle hybAnswer (σ, π)) A ()).map Prod.fst =
      (OracleAdv.run (eagerOracle (fun g M => spongeOut g 0 M) (σ : R × C → R × C))
        (withPerm π A) ()).map Prod.fst := by
  have himpl : ∀ d, OracleAdv.run (eagerOracle (fun g M => spongeOut g 0 M) (σ : R × C → R × C))
      (permImpl π d) () = PMF.pure (hybAnswer (σ, π) d, ()) := by
    intro d
    cases d with
    | inl M => simp [permImpl, eagerOracle, hybAnswer, PMF.pure_bind]
    | inr q => rfl
  rw [withPerm, run_subst_det _ (permImpl π) _ himpl]
  rfl

omit [AddCommGroup R] [DecidableEq C] [Fintype C] [Nonempty C] in
theorem run_ideal_withPerm (π : Equiv.Perm (R × C)) (A : OracleAdv (KSQuery R C) (R × C) Bool) :
    (OracleAdv.run (iksIdealOracle π) A []).map Prod.fst =
      (OracleAdv.run rfOracle (withPerm π A) []).map Prod.fst := by
  have hO : (fun s d => OracleAdv.run rfOracle (permImpl π d) s) = iksIdealOracle π := by
    funext s d
    cases d with
    | inl M =>
      simp only [permImpl, OracleAdv.run_query, OracleAdv.run_ret, iksIdealOracle]
      rw [← PMF.bind_pure_comp]
      rfl
    | inr q => simp [permImpl, iksIdealOracle]
  rw [withPerm, OracleAdv.run_subst, hO]

/-! ## The bound -/

/-- **The inner-keyed sponge is a PRF in the ideal permutation model.** Let `c + c = 0`
for all `c : C`. For every adversary whose construction queries have total length at most
`σ` blocks and that asks at most `p` permutation queries (forward or inverse), the
advantage in distinguishing the inner-keyed sponge with uniform key in `C` and public
uniform permutation from a random function on messages with the same public permutation
is at most `2σp / |C| + σ(σ-1)/2 / |R × C| + σ(σ+1)/2 / |C|`. -/
theorem iksAdvantage_le (hC : ∀ c : C, c + c = 0) (A : OracleAdv (KSQuery R C) (R × C) Bool)
    (σ p : ℕ) (hσ : A.IsQueryBoundBy costC σ) (hp : A.IsQueryBoundBy costPerm p) :
    Advantage (iksRealGame A) (iksIdealGame A) ≤
      ((2 * σ * p : ℕ) : ℝ≥0∞) / Fintype.card C +
        (((σ * (σ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (R × C) +
          ((σ * (σ + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card C) := by
  have hE : (emReduction A).IsQueryBoundBy costE σ := by
    refine OracleAdv.isQueryBoundBy_subst costC costE (fun d => ?_) hσ
    cases d with
    | inl M =>
      have h := OracleAdv.isQueryBoundBy_bind (b := 0)
        (isQueryBoundBy_mapQuery_walk
          (fun d : BlockQuery R C => (Sum.inl (PermQuery.fwd (blockInput d)) : EMQuery (R × C)))
          costE 1 (fun _ => rfl) [] (M.1 :: M.2) (0 : R × C))
        (f := fun x : R => (OracleAdv.ret (x, (0 : C)) :
          OracleAdv (EMQuery (R × C)) (R × C) (R × C))) fun _ => trivial
      simp only [List.length_cons, Nat.mul_one, Nat.add_zero] at h
      exact h
    | inr q => exact ⟨le_rfl, fun _ => trivial⟩
  have hP : (emReduction A).IsQueryBoundBy costP p := by
    refine OracleAdv.isQueryBoundBy_subst costPerm costP (fun d => ?_) hp
    cases d with
    | inl M =>
      have h := OracleAdv.isQueryBoundBy_bind (b := 0)
        (isQueryBoundBy_mapQuery_walk
          (fun d : BlockQuery R C => (Sum.inl (PermQuery.fwd (blockInput d)) : EMQuery (R × C)))
          costP 0 (fun _ => rfl) [] (M.1 :: M.2) (0 : R × C))
        (f := fun x : R => (OracleAdv.ret (x, (0 : C)) :
          OracleAdv (EMQuery (R × C)) (R × C) (R × C))) fun _ => trivial
      simp only [Nat.mul_zero, Nat.add_zero] at h
      exact h
    | inr q => exact ⟨le_rfl, fun _ => trivial⟩
  refine (advantage_triangle _ (hybGame A) _).trans (add_le_add ?_ ?_)
  · rw [← emRealGameOf_emReduction hC, ← emIdealGame_emReduction]
    exact emAdvantageOf_le _ prod_zero_injective (emReduction A) σ p hE hP
  · have hswap : hybGame A = liftPMF ((PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
        (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun σ =>
          (OracleAdv.run (eagerOracle (fun g M => spongeOut g 0 M) (σ : R × C → R × C))
            (withPerm π A) ()).map Prod.fst) := by
      rw [hybGame, PMF.bind_comm]
      simp only [run_hyb_withPerm]
    rw [hswap, iksIdealGame]
    refine advantage_liftPMF_bind_le _ _ _ _ fun π => ?_
    rw [run_ideal_withPerm]
    exact spongePRF_advantage_le (withPerm π A) σ (isQueryBoundBy_withPerm π A σ hσ)

end CatCrypt.Crypto.IdealModels.KeyedSponge
