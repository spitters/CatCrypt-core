/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QROM.StratLazy

/-!
# The coins of a compressed challenger as a table

A compressed challenger of read and write programs with coins (`coinCmpSys`) draws a fresh
coin from a law `ν` at every activation and runs the step of the compressed challenger of the
program at that coin. Against an environment with at most `N` activations it has the view of
the compressed challenger of the program at a coin table drawn before the run (`tabSig`), whose
state counts the rounds and whose round `j` uses the entry `j` of the table, averaged over
tables of independent draws from `ν`. With `view_cmpSys_eq_avg` the view is an average over
the table and a uniform function of the views against the classical challenger `chalRW`.

## Main definitions

* `rwMap` — the program with its result mapped by a function
* `coinCmpSys` — the compressed challenger with a fresh coin per activation
* `tabSig` — the program at a coin table, with a round counter in the state
* `tabLaw`, `coinTabWeight` — the law of a table of independent draws

## Main results

* `exec_rwMap` — the run of a mapped program is the run followed by the map
* `sampleLaw_tabLaw_update` — redrawing one entry of a table keeps its law
* `qloop_tabSig_congr` — the run from round `j` depends on the entries of the table from `j` on
* `viewAcc_coinCmpSys_eq_avg_tab` — fresh coins against an average over coin tables
* `viewAcc_coinCmpSys_eq_avg` — the average over coin tables and uniform functions of the views
  against the classical challenger
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)

noncomputable section

namespace CatCrypt.Quantum.QROM

section Map

variable {m n : ℕ}

/-- The program with its result mapped by `f`. -/
def rwMap {α β : Type} (f : α → β) : RWProg m n α → RWProg m n β
  | .ret r => .ret (f r)
  | .read x k => .read x fun v => rwMap f (k v)
  | .write x v k => .write x v (rwMap f k)

/-- The run of a mapped program on a register is the run of the program followed by the map. -/
theorem exec_rwMap [NeZero n] {Y : Type} [Fintype Y] {α β : Type}
    (rd : Fin m → SubInstrument Y Y (Fin (n + 1))) (wr : Fin m → Fin n → SubInstrument Y Y Unit)
    (f : α → β) (p : RWProg m n α) :
    (rwMap f p).exec rd wr = (p.exec rd wr).bind fun r => SubInstrument.pure (f r) := by
  induction p with
  | ret r => simp [rwMap, RWProg.exec]
  | read x k ih => simp [rwMap, RWProg.exec, ih, SubInstrument.bind_assoc]
  | write x v k ih => simp [rwMap, RWProg.exec, ih, SubInstrument.bind_assoc]

end Map

section Table

variable {N : ℕ} {W : Type} [Fintype W]

/-- The law of a coin table of independent draws from `ν`. -/
def tabLaw (ν : W → ℝ≥0) (R : Fin (N + 1) → W) : ℝ≥0 := ∏ j, ν (R j)

/-- The law of a coin table has total mass one. -/
theorem tabLaw_sum (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1) : ∑ R, tabLaw (N := N) ν R = 1 := by
  simp [tabLaw, ← Fintype.prod_sum, hν]

/-- The weight of a coin table under independent draws from `ν`. -/
def coinTabWeight (ν : W → ℝ≥0) (R : Fin (N + 1) → W) : ℝ≥0∞ := ∏ j, (ν (R j) : ℝ≥0∞)

omit [Fintype W] in
/-- The weight of a coin table is its law. -/
theorem coinTabWeight_eq (ν : W → ℝ≥0) (R : Fin (N + 1) → W) :
    coinTabWeight ν R = (tabLaw ν R : ℝ≥0∞) := by
  simp [coinTabWeight, tabLaw]

omit [Fintype W] in
/-- Setting one entry of a table and multiplying by the weight of the old entry exchanges the
two entries in the weight. -/
theorem tabLaw_update_mul (ν : W → ℝ≥0) (R : Fin (N + 1) → W) (j : Fin (N + 1)) (x : W) :
    tabLaw ν (Function.update R j x) * ν (R j) = tabLaw ν R * ν x := by
  simp only [tabLaw]
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j (fun i => ν (R i))]
  have hp : ∏ i ∈ {j}ᶜ, ν (Function.update R j x i) = ∏ i ∈ {j}ᶜ, ν (R i) :=
    Finset.prod_congr rfl fun i hi => by simp_all
  rw [Function.update_self, hp]
  ring

/-- Redrawing the entry `j` of a table, as a sum: the average over tables of the average over
`ω` of `F` at the table updated at `j` to `ω` is the average of `F`. -/
theorem sum_tabLaw_update {M : Type} [AddCommMonoid M] [Module ℂ M] (ν : W → ℝ≥0)
    (hν : ∑ ω, ν ω = 1) (j : Fin (N + 1)) (F : (Fin (N + 1) → W) → M) :
    ∑ R, (((tabLaw ν R : ℝ) : ℂ)) • ∑ ω, (((ν ω : ℝ) : ℂ)) • F (Function.update R j ω) =
      ∑ R, (((tabLaw ν R : ℝ) : ℂ)) • F R := by
  simp only [Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (fun R ω => ((((tabLaw ν R : ℝ) : ℂ)) * (((ν ω : ℝ) : ℂ))) •
    F (Function.update R j ω))]
  let e : ((Fin (N + 1) → W) × W) ≃ ((Fin (N + 1) → W) × W) :=
    ⟨fun p => (Function.update p.1 j p.2, p.1 j), fun p => (Function.update p.1 j p.2, p.1 j),
      fun p => by simp, fun p => by simp⟩
  rw [Fintype.sum_equiv e _ (fun q => ((((tabLaw ν q.1 : ℝ) : ℂ)) * (((ν q.2 : ℝ) : ℂ))) • F q.1)
    (fun p => ?_)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp only [← Finset.sum_smul, ← Finset.mul_sum, ← Complex.ofReal_sum, ← NNReal.coe_sum, hν,
      NNReal.coe_one, Complex.ofReal_one, mul_one]
  · have h := congrArg (fun x : ℝ≥0 => ((x : ℝ) : ℂ)) (tabLaw_update_mul ν p.1 j p.2)
    simp only [NNReal.coe_mul, Complex.ofReal_mul] at h
    simp only [e, Equiv.coe_fn_mk, h]

/-- **Redrawing one entry of a table keeps its law.** -/
theorem sampleLaw_tabLaw_update {A B β : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1) (j : Fin (N + 1))
    (K : (Fin (N + 1) → W) → SubInstrument A B β) :
    ((sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind fun R =>
        (sampleLaw ν hν).bind fun ω => K (Function.update R j ω)) =
      (sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind K := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  simp only [SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype,
    sampleLaw_branch, map_smul]
  exact sum_tabLaw_update ν hν j fun R => (K R).branch b ρ

end Table

section Sys

variable {m n w c a : ℕ} [NeZero n] {σ ζ W : Type} [Fintype W]

/-- **The compressed challenger of a signer program with coins**: every step draws a coin
from `ν` and runs the step of the compressed challenger of the program at that coin. -/
def coinCmpSys (s₀ : σ) (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1)
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a)) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step s e := (sampleLaw ν hν).bind fun ω =>
    (cmpSys (w := w) s₀ fun s y => sig s y ω).step s e

/-- The signer program at the coin table `R`: the state carries the number of rounds, the
round `j` uses the coin `R j`. -/
def tabSig {N : ℕ} (sig : σ → Fin c → W → RWProg m n (σ × Fin a)) (R : Fin (N + 1) → W)
    (t : σ × Fin (N + 1)) (y : Fin c) : RWProg m n ((σ × Fin (N + 1)) × Fin a) :=
  rwMap (fun r => ((r.1, ⟨min (t.2.val + 1) N, by omega⟩), r.2)) (sig t.1 y (R t.2))

/-- A step of the challenger with coins draws a coin and runs the step at that coin (an
unfolding lemma of `coinCmpSys`). -/
theorem coinCmpSys_step (s₀ : σ) (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1)
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a)) (s : σ) (e : QROMEvent c) :
    (coinCmpSys (w := w) s₀ ν hν sig).step s e =
      (sampleLaw ν hν).bind fun ω => (cmpSys (w := w) s₀ fun s y => sig s y ω).step s e := rfl

/-- A query of the compressed challenger applies the compressed oracle and keeps the state (an
unfolding lemma of `cmpSys`). -/
theorem cmpSys_step_query {τ : Type} (t₀ t : τ) (sig : τ → Fin c → RWProg m n (τ × Fin a)) :
    (cmpSys (w := w) t₀ sig).step t .query =
      (cmpQuery m n w).bind fun _ => SubInstrument.pure (t, .done) := rfl

/-- A round of the compressed challenger runs the signer program on the database register (an
unfolding lemma of `cmpSys`). -/
theorem cmpSys_step_round {τ : Type} (t₀ t : τ) (sig : τ → Fin c → RWProg m n (τ × Fin a))
    (y : Fin c) :
    (cmpSys (w := w) t₀ sig).step t (.round y) =
      ((sig t y).exec (fun x => frameLeft (readOp x) (Fin (m * n * w)))
        (fun x v => frameLeft (writeOp x v) (Fin (m * n * w)))).bind fun r =>
          SubInstrument.pure (r.1, .answer r.2) := rfl

omit [Fintype W] in
/-- A round of the compressed challenger at the coin table `R` runs the program at the coin
`R j` and advances the round counter. -/
theorem cmpSys_tabSig_step_round {N : ℕ} (t₀ : σ × Fin (N + 1))
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a)) (R : Fin (N + 1) → W) (s : σ)
    (j : Fin (N + 1)) (y : Fin c) :
    (cmpSys (w := w) t₀ (tabSig sig R)).step (s, j) (.round y) =
      ((sig s y (R j)).exec (fun x => frameLeft (readOp x) (Fin (m * n * w)))
        (fun x v => frameLeft (writeOp x v) (Fin (m * n * w)))).bind fun r =>
          SubInstrument.pure ((r.1, ⟨min (j.val + 1) N, by omega⟩), .answer r.2) := by
  simp only [cmpSys_step_round, tabSig, exec_rwMap, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]

omit [Fintype W] in
/-- **The run from round `j` depends on the entries of the table from `j` on**: two tables that
agree at the entries `j` to `j + k - 1` give the same run of `k` activations. -/
theorem qloop_tabSig_congr {N : ℕ} (t₀ : σ × Fin (N + 1))
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (R R' : Fin (N + 1) → W) :
    ∀ k z s (j : Fin (N + 1)), (∀ i : Fin (N + 1), j ≤ i → i.val < j.val + k → R i = R' i) →
      qloop (cmpSys (w := w) t₀ (tabSig sig R)) Z k (z, (s, j)) =
        qloop (cmpSys (w := w) t₀ (tabSig sig R')) Z k (z, (s, j)) := by
  intro k
  induction k with
  | zero => intro z s j _; rfl
  | succ k ih =>
    intro z s j h
    simp only [qloop]
    refine congrArg (SubInstrument.bind _) (funext fun e => ?_)
    rcases e with ⟨z', e⟩
    cases e with
    | query =>
      have hk : ∀ z'', qloop (cmpSys (w := w) t₀ (tabSig sig R)) Z k (z'', (s, j)) =
          qloop (cmpSys (w := w) t₀ (tabSig sig R')) Z k (z'', (s, j)) :=
        fun z'' => ih z'' s j fun i h1 h2 => h i h1 (by omega)
      simp only [cmpSys_step_query, SubInstrument.bind_assoc, SubInstrument.pure_bind, hk]
    | round y =>
      have hj : R j = R' j := h j le_rfl (by omega)
      have hk : ∀ z'' s', qloop (cmpSys (w := w) t₀ (tabSig sig R)) Z k
            (z'', (s', ⟨min (j.val + 1) N, by omega⟩)) =
          qloop (cmpSys (w := w) t₀ (tabSig sig R')) Z k
            (z'', (s', ⟨min (j.val + 1) N, by omega⟩)) := by
        intro z'' s'
        refine ih z'' s' _ fun i h1 h2 => h i ?_ ?_
        · simp only [Fin.le_def] at h1 ⊢; omega
        · simp only [Fin.le_def] at h1; grind
      simp only [cmpSys_tabSig_step_round, hj, SubInstrument.bind_assoc,
        SubInstrument.pure_bind, hk]

/-- **Coins as a table, for runs.** From the state `s`, with the round counter at `j` and at
most `N + 1 - j` activations, the run against the challenger with a fresh coin per step is the
average over coin tables of the run against the challenger of the program at the table. -/
theorem qloop_coinCmpSys_bind {N : ℕ} (s₀ : σ) (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1)
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) {Y β : Type} [Fintype Y]
    (K : ζ → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m)) Y β) :
    ∀ k z s (j : Fin (N + 1)), j.val + k ≤ N + 1 →
      (qloop (coinCmpSys (w := w) s₀ ν hν sig) Z k (z, s)).bind (fun q => K q.1) =
        (sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind fun R =>
          (qloop (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) Z k
            (z, (s, j))).bind fun q => K q.1 := by
  intro k
  induction k with
  | zero => intro z s j _; simp [qloop, sampleLaw_bind_const]
  | succ k ih =>
    intro z s j hj
    simp only [qloop, SubInstrument.bind_assoc]
    refine Eq.trans ?_ (sampleLaw_bind_comm _ _ _ _).symm
    refine congrArg (SubInstrument.bind _) (funext fun e => ?_)
    rcases e with ⟨z', e⟩
    cases e with
    | query =>
      have hk : ∀ z'', (qloop (coinCmpSys (w := w) s₀ ν hν sig) Z k (z'', s)).bind
          (fun q => K q.1) = (sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind fun R =>
            (qloop (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) Z k
              (z'', (s, j))).bind fun q => K q.1 :=
        fun z'' => ih z'' s j (by omega)
      simp only [coinCmpSys_step, cmpSys_step_query, SubInstrument.bind_assoc,
        SubInstrument.pure_bind, sampleLaw_bind_const, hk]
      rw [sampleLaw_bind_comm]
      refine congrArg (SubInstrument.bind _) (funext fun _ => ?_)
      rw [sampleLaw_bind_comm]
    | round y =>
      have hk : ∀ z'' s', (qloop (coinCmpSys (w := w) s₀ ν hν sig) Z k (z'', s')).bind
          (fun q => K q.1) = (sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind fun R =>
            (qloop (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) Z k
              (z'', (s', ⟨min (j.val + 1) N, by omega⟩))).bind fun q => K q.1 :=
        fun z'' s' => ih z'' s' _ (by simp only; omega)
      have hc : ∀ (R : Fin (N + 1) → W) (ω : W) z'' s',
          qloop (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig (Function.update R j ω)))
            Z k (z'', (s', ⟨min (j.val + 1) N, by omega⟩)) =
          qloop (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R))
            Z k (z'', (s', ⟨min (j.val + 1) N, by omega⟩)) :=
        fun R ω z'' s' => qloop_tabSig_congr _ sig Z _ _ k z'' s' _ fun i h1 h2 =>
          Function.update_of_ne (fun he => by subst he; simp only [Fin.le_def] at h1; omega) _ _
      simp only [cmpSys_tabSig_step_round]
      simp only [coinCmpSys_step, cmpSys_step_round, SubInstrument.bind_assoc,
        SubInstrument.pure_bind, hk]
      refine Eq.trans ?_ (sampleLaw_tabLaw_update ν hν j _)
      simp only [Function.update_self, hc]
      rw [sampleLaw_bind_comm (μ := tabLaw ν)]
      refine congrArg (SubInstrument.bind _) (funext fun ω => ?_)
      rw [sampleLaw_bind_comm]
      refine congrArg (SubInstrument.bind _) (funext fun r => ?_)
      rw [sampleLaw_bind_comm]

/-- **Coins as a table.** For an environment with at most `N` activations the challenger
with a fresh coin per step has the view of the compressed challenger of the program at a coin
table, averaged over the table. -/
theorem viewAcc_coinCmpSys_eq_avg_tab {N : ℕ} (s₀ : σ) (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1)
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (hN : G.strat.rounds ≤ N) :
    viewAcc (coinCmpSys (w := w) s₀ ν hν sig) G =
      ∑ R : Fin (N + 1) → W, coinTabWeight ν R *
        viewAcc (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) G := by
  have hi1 : (coinCmpSys (w := w) s₀ ν hν sig).init = s₀ := rfl
  have hr1 : (coinCmpSys (w := w) s₀ ν hν sig).initReg = dbEmptyIdx m n := rfl
  have hi2 : ∀ R : Fin (N + 1) → W,
      (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)).init = (s₀, 0) := fun _ => rfl
  have hr2 : ∀ R : Fin (N + 1) → W,
      (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)).initReg = dbEmptyIdx m n :=
    fun _ => rfl
  have hq : qview (coinCmpSys (w := w) s₀ ν hν sig) G.strat =
      (sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind fun R =>
        qview (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) G.strat := by
    unfold qview
    simp only [hi1, hr1, hi2, hr2]
    rw [qloop_coinCmpSys_bind s₀ ν hν sig G.strat
      (fun z => discardRight.bind fun _ => SubInstrument.pure z) G.strat.rounds G.strat.init s₀
      (0 : Fin (N + 1)) (by simp only [Fin.val_zero]; omega)]
    exact (sampleLaw_bind_comm _ _ _ _).symm
  have h2 : CPComp.qbind ((sampleLaw (tabLaw ν) (tabLaw_sum ν hν)).bind fun R =>
        qview (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) G.strat) G.post =
      CPComp.qbind (sampleLaw (tabLaw ν) (tabLaw_sum ν hν)) fun R =>
        CPComp.qbind (qview (cmpSys (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R)) G.strat)
          G.post := by
    simp only [CPComp.qbind, SubInstrument.bind_assoc]
  unfold viewAcc
  rw [hq, h2, prTrue_sampleLaw_bind]
  simp only [coinTabWeight_eq]

/-- **The challenger with coins as an average of classical challengers**: over the coin table
and a uniform function. -/
theorem viewAcc_coinCmpSys_eq_avg {N : ℕ} (s₀ : σ) (ν : W → ℝ≥0) (hν : ∑ ω, ν ω = 1)
    (sig : σ → Fin c → W → RWProg m n (σ × Fin a))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (hN : G.strat.rounds ≤ N) :
    viewAcc (coinCmpSys (w := w) s₀ ν hν sig) G =
      ∑ R : Fin (N + 1) → W, coinTabWeight ν R * ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ *
        viewAcc (chalRW (w := w) (s₀, (0 : Fin (N + 1))) (tabSig sig R) H) G := by
  rw [viewAcc_coinCmpSys_eq_avg_tab s₀ ν hν sig G hN]
  simp only [view_cmpSys_eq_avg]

end Sys

end CatCrypt.Quantum.QROM
