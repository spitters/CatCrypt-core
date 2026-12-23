/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SDist
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.UCDSL

/-!
# A plain-model commitment cannot be simulated (Canetti–Fischlin)

Canetti and Fischlin (CRYPTO 2001) show that no protocol UC-realises the commitment
functionality `F_COM` without setup. This file proves the core of their argument for
non-interactive commitments with a deterministic opening check: a simulator that has to produce
the commitment before it learns the value can open it to the value only with probability at most
`1/|Val|`. The Pedersen commitment of `CatCryptCore.Crypto.Commitment.PedersenUC` escapes this
bound through its CRS trapdoor.

## The two experiments

* A `PlainCommitment` is a commit/open scheme with no CRS (`commit v r`,
  `openCheck c v r`).
* `realGame` samples a uniform value `v` and randomness `r`, commits and checks the honest
  opening. By `Correct`, it accepts with probability `1`.
* A `PlainSimulator` draws coins `ω` from a finite type once; its commitment `scommit ω` is a
  function of the coins only, and its opening `sopen ω v` a function of the coins and the
  value `v` revealed afterwards.
* `idealGame π S` samples a uniform `v`, runs the simulator and checks its opening of its
  commitment against `v`.

## The bound

Because `openCheck c · ·` binds `c` to at most one value (`PerfectBinding`), the ideal
experiment accepts with probability at most `1/|Val|` (`ideal_prTrue_le`), so the statistical
distance between the two experiments is at least `1 - 1/|Val|` for every simulator
(`sdist_real_ideal_ge`), and no simulator reaches a distance below it
(`no_plain_model_uc_commitment`). The statement concerns these two experiments; it is not
stated over a UC emulation judgment.

## Scope

* **Perfect binding.** Computational binding would add a reduction term.
* **Straight-line simulators with finite coins** (`PlainSimulator.Coins` finite): the
  simulator draws its coins once, and `scommit` and `sopen` are functions of them.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Commitment.PlainModelImpossibility

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

variable {Val Cmt Rand : Type}

/-! ## Plain-model commitment schemes -/

/-- A non-interactive commitment scheme in the **plain model**: no CRS, no
    trapdoor. `commit v r` produces a commitment to `v` using randomness `r`;
    `openCheck c v r` verifies an opening of `c` to `v` with randomness `r`. -/
structure PlainCommitment (Val Cmt Rand : Type) where
  /-- Commit to `v` with randomness `r`. -/
  commit : Val → Rand → Cmt
  /-- Verify an opening of `c` to value `v` with randomness `r`. -/
  openCheck : Cmt → Val → Rand → Bool

/-- Correctness: honest commitments verify against their own randomness. -/
def PlainCommitment.Correct (π : PlainCommitment Val Cmt Rand) : Prop :=
  ∀ v r, π.openCheck (π.commit v r) v r = true

/-- **Perfect binding**: a commitment `c` opens to at most one value, regardless
    of the openings' randomness. -/
def PlainCommitment.PerfectBinding (π : PlainCommitment Val Cmt Rand) : Prop :=
  ∀ c v₁ r₁ v₂ r₂,
    π.openCheck c v₁ r₁ = true → π.openCheck c v₂ r₂ = true → v₁ = v₂

/-- A finite-randomness UC simulator for the commitment interface. It samples its
    coins `ω : Coins` once; `scommit ω` is the commitment sent in the commit phase
    (**a function of the coins, not of the value**), and `sopen ω v` is the
    opening produced once the value `v` is revealed. -/
structure PlainSimulator (Val Cmt Rand : Type) where
  /-- The simulator's coin space. -/
  Coins : Type
  /-- The coin space is finite. -/
  fin : Fintype Coins
  /-- The coin space is nonempty. -/
  ne : Nonempty Coins
  /-- Commit-phase output: independent of the value. -/
  scommit : Coins → Cmt
  /-- Open-phase output: a function of coins and the revealed value. -/
  sopen : Coins → Val → Rand

/-! ## The real and ideal experiments -/

variable [Fintype Val] [Nonempty Val] [Fintype Rand] [Nonempty Rand]

/-- Real experiment: sample a uniform value `v`, commit with the scheme using fresh
    randomness `r`, and check the honest opening. Accepts with probability `1`. -/
noncomputable def realGame (π : PlainCommitment Val Cmt Rand) : SPComp Bool :=
  SPComp.bind (SPComp.sample Val) (fun v =>
    SPComp.bind (SPComp.sample Rand) (fun r =>
      SPComp.pure (π.openCheck (π.commit v r) v r)))

/-- Ideal experiment: sample a uniform value `v`, run the simulator on fresh
    coins `ω` to get a commitment `scommit ω` (chosen with no access to `v`) and
    an opening `sopen ω v`, and check that opening against `v`. -/
noncomputable def idealGame (π : PlainCommitment Val Cmt Rand)
    (S : PlainSimulator Val Cmt Rand) : SPComp Bool :=
  haveI := S.fin; haveI := S.ne
  SPComp.bind (SPComp.sample Val) (fun v =>
    SPComp.bind (SPComp.sample S.Coins) (fun ω =>
      SPComp.pure (π.openCheck (S.scommit ω) v (S.sopen ω v))))

/-! ## Probability helpers -/

/-- The probability that `pure b` returns `true`. -/
theorem prTrue_pure (b : Bool) (h : Heap) :
    prTrue (SPComp.pure b) h = if b = true then 1 else 0 := by
  classical
  unfold prTrue SPComp.pure
  simp only [SDistr.pure_apply_some]
  cases b with
  | false => simp
  | true =>
    simp only [Prod.mk.injEq, true_and, ite_true]
    rw [tsum_eq_single h (fun h' hh' => ite_eq_right (fun heq => hh' heq.symm))]
    simp_all

/-- The uniform weights over a finite nonempty type sum to `1`. -/
theorem sum_inv_card (α : Type) [Fintype α] [Nonempty α] :
    ∑ _x : α, ((Fintype.card α : ℝ≥0∞))⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ENNReal.mul_inv_cancel ?_ (ENNReal.natCast_ne_top _)
  exact_mod_cast (Fintype.card_pos).ne'

/-! ## The perfect-binding guessing bound -/

omit [Nonempty Val] [Fintype Rand] [Nonempty Rand] in
/-- **Perfect binding forces a subsingleton support.** For a fixed commitment `c`
    and any opening strategy `g`, at most one value `v` has `openCheck c v (g v)`
    valid. -/
theorem card_openings_le_one (π : PlainCommitment Val Cmt Rand)
    (hbind : π.PerfectBinding) (c : Cmt) (g : Val → Rand) :
    (Finset.univ.filter (fun v => π.openCheck c v (g v) = true)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hbind c a (g a) b (g b) ha hb

omit [Nonempty Val] [Fintype Rand] [Nonempty Rand] in
/-- The indicator sum of successful openings over all values is at most `1`. -/
theorem sum_indicator_le_one (π : PlainCommitment Val Cmt Rand)
    (hbind : π.PerfectBinding) (c : Cmt) (g : Val → Rand) :
    ∑ v : Val, (if π.openCheck c v (g v) = true then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  classical
  rw [Finset.sum_boole]
  calc ((Finset.univ.filter (fun v => π.openCheck c v (g v) = true)).card : ℝ≥0∞)
      ≤ ((1 : ℕ) : ℝ≥0∞) := by exact_mod_cast card_openings_le_one π hbind c g
    _ = 1 := by norm_num

/-! ## Acceptance probabilities of the two experiments -/

/-- The real experiment accepts with probability exactly `1` (honest openings
    always verify). -/
theorem real_prTrue (π : PlainCommitment Val Cmt Rand) (hcorr : π.Correct) :
    prTrue (realGame π) Heap.empty = 1 := by
  unfold realGame
  rw [prTrue_bind_sample]
  have hinner : ∀ v : Val,
      prTrue (SPComp.bind (SPComp.sample Rand)
        (fun r => SPComp.pure (π.openCheck (π.commit v r) v r))) Heap.empty = 1 := by
    intro v
    rw [prTrue_bind_sample]
    have hone : ∀ r : Rand,
        prTrue (SPComp.pure (π.openCheck (π.commit v r) v r)) Heap.empty = 1 := by
      intro r; rw [prTrue_pure, hcorr v r, ite_eq_left rfl]
    simp_rw [hone, mul_one]
    solve_by_elim [sum_inv_card, prTrue_pure, sum_indicator_le_one, card_openings_le_one]
  simp_rw [hinner, mul_one]
  solve_by_elim [sum_inv_card, prTrue_pure, sum_indicator_le_one, card_openings_le_one]

omit [Fintype Rand] [Nonempty Rand] in
/-- The guessing bound, stated over an ambient finite coin type so that the
    computation's `SPComp.sample Coins` uses a single instance throughout (the
    field-projection `S.fin`/`S.ne` vs. `haveI`-local mismatch otherwise defeats
    `rw`/`simp` matching). `ideal_prTrue_le` bridges to `idealGame` by defeq. -/
theorem ideal_prTrue_le_aux {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (π : PlainCommitment Val Cmt Rand) (hbind : π.PerfectBinding)
    (scommit : Coins → Cmt) (sopen : Coins → Val → Rand) :
    prTrue (SPComp.bind (SPComp.sample Val) (fun v =>
      SPComp.bind (SPComp.sample Coins) (fun ω =>
        SPComp.pure (π.openCheck (scommit ω) v (sopen ω v))))) Heap.empty
      ≤ (Fintype.card Val : ℝ≥0∞)⁻¹ := by
  rw [prTrue_bind_sample]
  have hinner : ∀ v : Val,
      prTrue (SPComp.bind (SPComp.sample Coins)
        (fun ω => SPComp.pure (π.openCheck (scommit ω) v (sopen ω v)))) Heap.empty
        = ∑ ω : Coins, (Fintype.card Coins : ℝ≥0∞)⁻¹ *
            (if π.openCheck (scommit ω) v (sopen ω v) = true then (1 : ℝ≥0∞) else 0) := by
    intro v; rw [prTrue_bind_sample]; simp_rw [prTrue_pure]
  trans (∑ x : Val, (Fintype.card Val : ℝ≥0∞)⁻¹ *
      ∑ ω : Coins, (Fintype.card Coins : ℝ≥0∞)⁻¹ *
        (if π.openCheck (scommit ω) x (sopen ω x) = true then (1 : ℝ≥0∞) else 0))
  · exact le_of_eq (Finset.sum_congr rfl (fun x _ => by rw [hinner x]))
  -- Goal: ∑ v, (card Val)⁻¹ * (∑ ω, (card Coins)⁻¹ * ind v ω) ≤ (card Val)⁻¹
  rw [← Finset.mul_sum]
  refine le_trans ?_ (le_of_eq (mul_one _))
  gcongr
  -- ∑ v, ∑ ω, (card Coins)⁻¹ * ind v ω ≤ 1
  rw [Finset.sum_comm]
  have hstep : ∀ ω : Coins,
      (∑ v : Val, (Fintype.card Coins : ℝ≥0∞)⁻¹ *
        (if π.openCheck (scommit ω) v (sopen ω v) = true then (1 : ℝ≥0∞) else 0))
        ≤ (Fintype.card Coins : ℝ≥0∞)⁻¹ := by
    intro ω
    rw [← Finset.mul_sum]
    refine le_trans ?_ (le_of_eq (mul_one _))
    gcongr
    solve_by_elim [sum_indicator_le_one, card_openings_le_one, prTrue_pure, sum_inv_card, real_prTrue]
  calc ∑ ω : Coins, ∑ v : Val, (Fintype.card Coins : ℝ≥0∞)⁻¹ *
          (if π.openCheck (scommit ω) v (sopen ω v) = true then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _ω : Coins, (Fintype.card Coins : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum (fun ω _ => hstep ω)
    _ = 1 := sum_inv_card Coins

omit [Fintype Rand] [Nonempty Rand] in
/-- **The guessing bound.** The ideal experiment — the simulator's commitment
    fixed before the value is revealed — accepts with probability at most
    `1/|Val|`. -/
theorem ideal_prTrue_le (π : PlainCommitment Val Cmt Rand)
    (hbind : π.PerfectBinding) (S : PlainSimulator Val Cmt Rand) :
    prTrue (idealGame π S) Heap.empty ≤ (Fintype.card Val : ℝ≥0∞)⁻¹ := by
  solve_by_elim [ideal_prTrue_le_aux, sum_indicator_le_one, card_openings_le_one, sum_inv_card, real_prTrue,
    prTrue_pure]

/-! ## The impossibility -/

/-- The statistical distance between the real and ideal experiments is at least
    the guessing gap `1 - 1/|Val|`, for **every** simulator. Selecting the
    identity distinguisher (`SPComp.pure`) already witnesses the gap. -/
theorem sdist_real_ideal_ge (π : PlainCommitment Val Cmt Rand)
    (hcorr : π.Correct) (hbind : π.PerfectBinding) (S : PlainSimulator Val Cmt Rand) :
    (1 : ℝ≥0∞) - (Fintype.card Val : ℝ≥0∞)⁻¹ ≤
      sdist (fun _ : Unit => realGame π) (fun _ : Unit => idealGame π S) := by
  set p := prTrue (idealGame π S) Heap.empty with hp_def
  have hp : p ≤ (Fintype.card Val : ℝ≥0∞)⁻¹ := ideal_prTrue_le π hbind S
  have hreal : prTrue (realGame π) Heap.empty = 1 := real_prTrue π hcorr
  have hcard_le : (Fintype.card Val : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  -- The pure distinguisher at input `()` and empty heap already realises the gap.
  have hkey :
      absDiff (prTrue (SPComp.bind (realGame π) SPComp.pure) Heap.empty)
              (prTrue (SPComp.bind (idealGame π S) SPComp.pure) Heap.empty)
        ≤ sdist (fun _ : Unit => realGame π) (fun _ : Unit => idealGame π S) := by
    unfold sdist
    exact le_iSup_of_le SPComp.pure
      (le_iSup_of_le () (le_iSup_of_le Heap.empty le_rfl))
  simp only [SPComp.bind_pure] at hkey
  rw [hreal, ← hp_def] at hkey
  have habs : absDiff (1 : ℝ≥0∞) p = 1 - p := by
    unfold absDiff
    rw [tsub_eq_zero_of_le (le_trans hp hcard_le)]
    (clear hp_def; simp_all)
  rw [habs] at hkey
  exact le_trans (tsub_le_tsub_left hp 1) hkey

/-- **No plain-model UC commitment.** For a correct, perfectly binding plain-model commitment
    scheme and every `ε` below the guessing gap `1 - 1/|Val|`, no straight-line simulator with
    finite coins brings the real and the ideal experiment within statistical distance `ε`. -/
theorem no_plain_model_uc_commitment (π : PlainCommitment Val Cmt Rand)
    (hcorr : π.Correct) (hbind : π.PerfectBinding)
    (ε : ℝ≥0∞) (hε : ε < 1 - (Fintype.card Val : ℝ≥0∞)⁻¹) :
    ¬ ∃ S : PlainSimulator Val Cmt Rand,
        sdist (fun _ : Unit => realGame π) (fun _ : Unit => idealGame π S) ≤ ε := by
  rintro ⟨S, hS⟩
  exact absurd (le_trans (sdist_real_ideal_ge π hcorr hbind S) hS) (not_le.mpr hε)

end CatCrypt.Crypto.Commitment.PlainModelImpossibility
