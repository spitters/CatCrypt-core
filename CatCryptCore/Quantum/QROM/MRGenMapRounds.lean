/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.MRGenClassicalPrefix

/-!
# Relabelled rounds of a general multi-round adversary

A general multi-round QROM adversary `A` with rounds over the outcomes `Fin c` and the answers
`Fin a` is turned into an adversary with rounds over `Fin c'` and `Fin a'`: round `j` asks
`g y` of the outcome `y` of round `j` of `A` and applies the answer unitary of `A` at
`h y b` to the answer `b`. This is the quantum counterpart of `Combiner.mapQA`.

The transformed adversary has the work register `w * a'`. Its round `j` measures the
projectors `∑_{g y = y'} P y` of round `j` of `A` and adds the answer into the appended
register `Fin a'`; the first operation of the next segment measures `P y ⊗ |b⟩⟨b|`, applies
the answer unitary of `A` at `h y b` and resets the appended register to `|0⟩`.

## Main definitions

* `fiberProj R g y'` — the projector `∑_{g y = y'} R.P y`
* `coarseRound R g` — the round `R` measured through `g`, with trivial answers
* `mapCorr e R h` — the measurement of `P y ⊗ |b⟩⟨b|` followed by `ans (h y b) ⊗ |0⟩⟨b|`
* `mapRounds g h A` — the adversary `A` with its rounds relabelled by `g` and `h`

## Main results

* `liftsAt_roundU_mapCorr` — the relabelled round followed by the correction acts as the
  round of `A` at `fun y => h y (f (g y))` on the states `B ⊗ |0⟩⟨0|`
* `prOutMRGen_mapRounds` — `prOutMRGen (mapRounds g h A) H f = prOutMRGen A H F` with
  `F y = h y (f (g y))`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.UnitaryChannel

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The round measured through a map of outcomes -/

section Coarse

variable {d c c' a : ℕ}

/-- The projector `∑_{g y = y'} R.P y` onto the outcomes of `R` that `g` sends to `y'`. -/
def fiberProj (R : ClassicalRound d c a) (g : Fin c → Fin c') (y' : Fin c') :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ y, if g y = y' then R.P y else 0

/-- `P y * fiberProj R g y'` is `P y` when `g y = y'` and `0` otherwise. -/
theorem P_mul_fiberProj (R : ClassicalRound d c a) (g : Fin c → Fin c') (y : Fin c)
    (y' : Fin c') : R.P y * fiberProj R g y' = if g y = y' then R.P y else 0 := by
  rw [fiberProj, Finset.mul_sum, Finset.sum_eq_single y]
  · split_ifs <;> simp [R.P_mul_self]
  · intro z _ hz
    split_ifs <;> simp [R.P_orth y z (Ne.symm hz)]
  · simp

/-- `fiberProj R g y' * P y` is `P y` when `g y = y'` and `0` otherwise. -/
theorem fiberProj_mul_P (R : ClassicalRound d c a) (g : Fin c → Fin c') (y : Fin c)
    (y' : Fin c') : fiberProj R g y' * R.P y = if g y = y' then R.P y else 0 := by
  rw [fiberProj, Finset.sum_mul, Finset.sum_eq_single y]
  · split_ifs <;> simp [R.P_mul_self]
  · intro z _ hz
    split_ifs <;> simp [R.P_orth z y hz]
  · simp

/-- The round `R` measured through `g`: the projectors `fiberProj R g` and trivial answers. -/
def coarseRound (R : ClassicalRound d c a) (g : Fin c → Fin c') {a' : ℕ} :
    ClassicalRound d c' a' where
  P := fiberProj R g
  P_conjTranspose y' := by
    simp [fiberProj, conjTranspose_sum, apply_ite conjTranspose, R.P_conjTranspose]
  P_mul_self y' := by
    rw [fiberProj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [← fiberProj, P_mul_fiberProj, ite_eq_left hy]
    · simp
  P_orth y₁ y₂ h := by
    rw [fiberProj, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · grind only [P_mul_fiberProj]
    · simp
  P_sum := by
    simp only [fiberProj]
    rw [Finset.sum_comm]
    simp [R.P_sum]
  ans _ := 1

end Coarse

/-! ## The correction after a relabelled round -/

section Corr

variable {d c c' a a' D : ℕ}

/-- The shift round `xorRound e R` on `σ ⊗ |0⟩⟨0|` leaves the branch `P y σ P y` next to
`|f y⟩⟨f y|`. -/
theorem roundU_xorRound_kr_ancProj_zero [NeZero a'] (e : Fin (d * a') ≃ Fin D)
    (R : ClassicalRound d c' a') (f : Fin c' → Fin a') (σ : Matrix (Fin d) (Fin d) ℂ) :
    (roundU (xorRound e R) f).branch () (kr e σ (ancProj 0)) =
      ∑ y, kr e (R.P y * σ * R.P y) (ancProj (f y)) := by
  rw [roundU_branch]
  refine Finset.sum_congr rfl fun y _ => ?_
  change kr e 1 (ancShift (f y)) * kr e (R.P y) 1 * kr e σ (ancProj 0) *
    (kr e 1 (ancShift (f y)) * kr e (R.P y) 1)ᴴ = _
  rw [kr_mul, kr_conjTranspose, kr_mul, kr_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, R.P_conjTranspose]
  rw [ancShift_mul_ancProj_zero_mul_conjTranspose, ancUnit_self]

/-- `(|0⟩⟨b|)ᴴ |0⟩⟨b| = |b⟩⟨b|`. -/
theorem ancUnit_zero_conjTranspose_mul [NeZero a'] (b : Fin a') :
    (ancUnit 0 b)ᴴ * ancUnit 0 b = ancProj b := by
  ext i j
  simp [ancUnit, ancProj, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, ite_and,
    Finset.sum_ite_eq']
  grind

/-- `|0⟩⟨b| |b'⟩⟨b'| (|0⟩⟨b|)ᴴ` is `|0⟩⟨0|` at `b' = b` and `0` otherwise. -/
theorem ancUnit_zero_mul_ancProj_mul [NeZero a'] (b b' : Fin a') :
    ancUnit 0 b * ancProj b' * (ancUnit 0 b)ᴴ = if b' = b then ancProj 0 else 0 := by
  rw [ancUnit_mul_ancProj]
  split_ifs
  · ext i j
    simp [ancUnit, ancProj, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, ite_and,
      Finset.sum_ite_eq']
    grind
  · simp

/-- An answer unitary after its projector: `(U P)ᴴ (U P) = P`. -/
theorem ans_mul_P_conjTranspose_mul (R : ClassicalRound d c a) (k : Fin a) (y : Fin c) :
    ((R.ans k : Matrix (Fin d) (Fin d) ℂ) * R.P y)ᴴ * ((R.ans k : Matrix (Fin d) (Fin d) ℂ) *
      R.P y) = R.P y := by
  rw [conjTranspose_mul, R.P_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (R.P y),
    ← star_eq_conjTranspose, UnitaryGroup.star_mul_self, one_mul, R.P_mul_self]

/-- The Kraus operators `ans (h y b) P y ⊗ |0⟩⟨b|` of the correction. -/
def mapCorrK [NeZero a'] (e : Fin (d * a') ≃ Fin D) (R : ClassicalRound d c a)
    (h : Fin c → Fin a' → Fin a) (p : Fin c × Fin a') : Matrix (Fin D) (Fin D) ℂ :=
  kr e ((R.ans (h p.1 p.2) : Matrix (Fin d) (Fin d) ℂ) * R.P p.1) (ancUnit 0 p.2)

/-- The Kraus operators of the correction form a complete family. -/
theorem mapCorrK_complete [NeZero a'] (e : Fin (d * a') ≃ Fin D) (R : ClassicalRound d c a)
    (h : Fin c → Fin a' → Fin a) :
    ∑ p, (mapCorrK e R h p)ᴴ * mapCorrK e R h p = 1 := by
  simp only [mapCorrK, kr_conjTranspose, kr_mul, ans_mul_P_conjTranspose_mul,
    ancUnit_zero_conjTranspose_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [← kr_sum_right, sum_ancProj, ← kr_sum_left, R.P_sum, kr_one]

/-- The correction: measure `P y ⊗ |b⟩⟨b|`, apply `ans (h y b)` and reset the answer register
to `|0⟩`. -/
def mapCorr [NeZero a'] (e : Fin (d * a') ≃ Fin D) (R : ClassicalRound d c a)
    (h : Fin c → Fin a' → Fin a) : CPComp D Unit :=
  (CPComp.ofKraus (mapCorrK e R h) (mapCorrK_complete e R h)).qbind fun _ => CPComp.qpure ()

/-- The correction is trace preserving. -/
theorem isTP_mapCorr [NeZero a'] (e : Fin (d * a') ≃ Fin D) (R : ClassicalRound d c a)
    (h : Fin c → Fin a' → Fin a) : IsTP ((mapCorr e R h).toQComp.branch ()) :=
  isTP_ofKraus_qbind _ _ _ fun _ => isTP_qpure_unit

/-- The correction applies its Kraus operators. -/
theorem mapCorr_branch [NeZero a'] (e : Fin (d * a') ≃ Fin D) (R : ClassicalRound d c a)
    (h : Fin c → Fin a' → Fin a) (ρ : Matrix (Fin D) (Fin D) ℂ) :
    (mapCorr e R h).toQComp.branch () ρ = ∑ p, mapCorrK e R h p * ρ * (mapCorrK e R h p)ᴴ := by
  rw [mapCorr, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype]
  simp [CPComp.toQComp_qpure, qpure_branch_apply, CPComp.toQComp_ofKraus, QComp.ofKraus_branch]

/-- **The relabelled round.** On `B ⊗ |0⟩⟨0|`, the round of `R` measured through `g` with the
answer `f` added into the answer register, followed by the correction, acts as the round `R`
at `fun y => h y (f (g y))`. -/
theorem liftsAt_roundU_mapCorr [NeZero a'] (e : Fin (d * a') ≃ Fin D) (R : ClassicalRound d c a)
    (g : Fin c → Fin c') (h : Fin c → Fin a' → Fin a) (f : Fin c' → Fin a') :
    LiftsAt e 0 (roundU R fun y => h y (f (g y)))
      (QComp.qbind (roundU (xorRound e (coarseRound R g (a' := a'))) f) fun _ =>
        (mapCorr e R h).toQComp) := by
  intro u B
  cases u
  rw [qbind_unit_branch, roundU_xorRound_kr_ancProj_zero, mapCorr_branch, roundU_branch,
    kr_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hterm : ∀ (b : Fin a') (y' : Fin c'),
      mapCorrK e R h (y, b) * kr e (fiberProj R g y' * B * fiberProj R g y') (ancProj (f y')) *
        (mapCorrK e R h (y, b))ᴴ =
      if g y = y' ∧ f y' = b then
        kr e (((R.ans (h y b) : Matrix (Fin d) (Fin d) ℂ) * R.P y) * B *
          ((R.ans (h y b) : Matrix (Fin d) (Fin d) ℂ) * R.P y)ᴴ) (ancProj 0)
      else 0 := by
    intro b y'
    simp only [mapCorrK, kr_conjTranspose, kr_mul, ancUnit_zero_mul_ancProj_mul]
    by_cases hg : g y = y'
    · have h1 : ∀ X, R.P y * (fiberProj R g y' * X) = R.P y * X := fun X => by
        rw [← Matrix.mul_assoc, P_mul_fiberProj, ite_eq_left hg]
      have h2 : ∀ X, fiberProj R g y' * (R.P y * X) = R.P y * X := fun X => by
        rw [← Matrix.mul_assoc, fiberProj_mul_P, ite_eq_left hg]
      by_cases hb : f y' = b
      · simp only [hg, hb, and_self, ite_true, conjTranspose_mul, R.P_conjTranspose,
          Matrix.mul_assoc, h1, h2]
      · simp [hb, kr_zero_right]
    · have h1 : ∀ X, R.P y * (fiberProj R g y' * X) = 0 := fun X => by
        rw [← Matrix.mul_assoc, P_mul_fiberProj, ite_eq_right hg, Matrix.zero_mul]
      simp [hg, Matrix.mul_assoc, h1, kr_zero_left]
  simp only [Finset.mul_sum, Finset.sum_mul, coarseRound, hterm]
  rw [Finset.sum_eq_single (f (g y)), Finset.sum_eq_single (g y)]
  · simp
  · intro y' _ hy'
    simp [Ne.symm hy']
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun y' _ => ?_
    grind
  · simp

end Corr

/-! ## Chains with a correction before each segment -/

section Chain

variable {d D c a c' a' q : ℕ}

/-- A step before the first local operation of an oracle chain comes out of the chain. -/
theorem chainG_cons_qbind (O : QComp D Unit) (q₀ : ℕ) (X V₀ : QComp D Unit)
    (Vt : Fin q₀ → QComp D Unit) :
    chainG O q₀ (Fin.cons (QComp.qbind X fun _ => V₀) Vt) =
      QComp.qbind X fun _ => chainG O q₀ (Fin.cons V₀ Vt) := by
  cases q₀ with
  | zero => rfl
  | succ q₀ => simp only [chainG, Fin.cons_zero, Fin.tail_cons, QComp.qbind_assoc]

/-- A step before the first local operation of a multi-round chain comes out of the chain. -/
theorem mrChainG_cons_qbind (O : QComp D Unit) (f : Fin c → Fin a) (k q₀ : ℕ)
    (X V₀ : QComp D Unit) (Vt : Fin q₀ → QComp D Unit) (tail : Fin k → Fin (q + 1) → QComp D Unit)
    (R : Fin k → ClassicalRound D c a) :
    mrChainG O f k q₀ (Fin.cons (QComp.qbind X fun _ => V₀) Vt) tail R =
      QComp.qbind X fun _ => mrChainG O f k q₀ (Fin.cons V₀ Vt) tail R := by
  cases k with
  | zero => exact chainG_cons_qbind O q₀ X V₀ Vt
  | succ k => rw [mrChainG, mrChainG, chainG_cons_qbind, QComp.qbind_assoc]

/-- **Chains with corrected rounds.** When the oracle, the local operations and, for each
round, the round `R' j` followed by the step `X j` act on the states `B ⊗ |0⟩⟨0|` as their
counterparts, the chain whose segment `j + 1` starts with `X j` acts as the chain of the
rounds `R`. -/
theorem liftsAt_mrChainG_corr [NeZero a'] {e : Fin (d * a') ≃ Fin D} {O : QComp d Unit}
    {O' : QComp D Unit}
    (hO : LiftsAt e 0 O O') (F : Fin c → Fin a) (f : Fin c' → Fin a') :
    ∀ (k q₀ : ℕ) (head : Fin (q₀ + 1) → QComp d Unit) (head' : Fin (q₀ + 1) → QComp D Unit)
      (tail : Fin k → Fin (q + 1) → QComp d Unit) (tail' : Fin k → Fin (q + 1) → QComp D Unit)
      (R : Fin k → ClassicalRound d c a) (R' : Fin k → ClassicalRound D c' a')
      (X : Fin k → QComp D Unit),
      (∀ i, LiftsAt e 0 (head i) (head' i)) → (∀ j i, LiftsAt e 0 (tail j i) (tail' j i)) →
      (∀ j, LiftsAt e 0 (roundU (R j) F) (QComp.qbind (roundU (R' j) f) fun _ => X j)) →
      LiftsAt e 0 (mrChainG O F k q₀ head tail R)
        (mrChainG O' f k q₀ head'
          (fun j => Fin.cons (QComp.qbind (X j) fun _ => tail' j 0) (Fin.tail (tail' j))) R') := by
  intro k
  induction k with
  | zero =>
    intro q₀ head head' _ _ _ _ _ hh _ _
    exact liftsAt_chainG hO q₀ head head' hh
  | succ k ih =>
    intro q₀ head head' tail tail' R R' X hh ht hR
    rw [mrChainG, mrChainG]
    refine liftsAt_qbind (liftsAt_chainG hO q₀ head head' hh) fun _ => ?_
    rw [mrChainG_cons_qbind, ← QComp.qbind_assoc]
    refine liftsAt_qbind (hR 0) fun _ => ?_
    have := ih q (tail 0) (tail' 0) (Fin.tail tail) (Fin.tail tail') (Fin.tail R) (Fin.tail R')
      (Fin.tail X) (ht 0) (fun j => ht j.succ) fun j => hR j.succ
    rw [Fin.cons_self_tail]
    exact this

end Chain

/-! ## The relabelled adversary -/

section MapRounds

variable {m n w q k c a c' a' : ℕ} [NeZero a']

/-- The local operations of `mapRounds g h A`: those of `A` tensored with the identity on the
answer register, with the correction of round `j` before the first operation of segment
`j + 1`. -/
def mapSeg (h : Fin c → Fin a' → Fin a) (A : QAdvMRGen m n w q k c a) :
    Fin (k + 1) → Fin (q + 1) → CPComp (m * n * (w * a')) Unit :=
  Fin.cases (fun i => liftCh (ancE m n w a') (A.seg 0 i) (A.seg_tp 0 i)) fun j =>
    Fin.cons ((mapCorr (ancE m n w a') (A.rounds j) h).qbind fun _ =>
        liftCh (ancE m n w a') (A.seg j.succ 0) (A.seg_tp j.succ 0)) fun l =>
      liftCh (ancE m n w a') (A.seg j.succ l.succ) (A.seg_tp j.succ l.succ)

/-- Every local operation of `mapRounds g h A` is trace preserving. -/
theorem isTP_mapSeg (h : Fin c → Fin a' → Fin a) (A : QAdvMRGen m n w q k c a)
    (j : Fin (k + 1)) (i : Fin (q + 1)) : IsTP ((mapSeg h A j i).toQComp.branch ()) := by
  cases j using Fin.cases with
  | zero => exact isTP_liftCh _ _ _
  | succ j =>
    cases i using Fin.cases with
    | zero => exact isTP_qbind_unit (isTP_mapCorr _ _ _) fun _ => isTP_liftCh _ _ _
    | succ l => exact isTP_liftCh _ _ _

/-- The adversary `A` with relabelled rounds: round `j` asks `g y` of the outcome `y` of
round `j` of `A` and applies the answer unitary of `A` at `h y b` to the answer `b`. The
work register gains the answer register `Fin a'`, initially `|0⟩`, and the final projector is
that of `A` tensored with the identity. -/
def mapRounds (g : Fin c → Fin c') (h : Fin c → Fin a' → Fin a) (A : QAdvMRGen m n w q k c a) :
    QAdvMRGen m n (w * a') q k c' a' where
  seg := mapSeg h A
  seg_tp := isTP_mapSeg h A
  rounds j := xorRound (ancE m n w a') (coarseRound (A.rounds j) g)
  init := krDensity (ancE m n w a') A.init 0
  final := blockDiag (ancE m n w a') fun _ => A.final
  final_conjTranspose := blockDiag_conjTranspose _ _ fun _ => A.final_conjTranspose
  final_mul_self := by
    rw [blockDiag_mul_blockDiag]
    simp only [QAdvMRGen.final_mul_self]

/-- **Acceptance of the relabelled adversary.** At every oracle `H` and round function `f`,
`mapRounds g h A` accepts with the probability of `A` at the round function
`fun y => h y (f (g y))`. -/
theorem prOutMRGen_mapRounds [NeZero n] (g : Fin c → Fin c') (h : Fin c → Fin a' → Fin a)
    (A : QAdvMRGen m n w q k c a) (H : Fin m → Fin n) (f : Fin c' → Fin a') :
    prOutMRGen (mapRounds g h A) H f = prOutMRGen A H fun y => h y (f (g y)) := by
  have hO : LiftsAt (ancE m n w a') 0 (oracleQ m n w H) (oracleQ m n (w * a') H) := by
    have hOU : oracleU m n (w * a') H = liftU (ancE m n w a') (oracleU m n w H) :=
      Subtype.ext (oracleU_lift H)
    rw [oracleQ, oracleQ, hOU]
    exact (liftsQ_unitaryChannel _ _).liftsAt 0
  have htail : (fun j i => (Fin.tail (mapRounds g h A).seg j i).toQComp) = fun j =>
      Fin.cons (QComp.qbind (mapCorr (ancE m n w a') (A.rounds j) h).toQComp fun _ =>
          (liftCh (ancE m n w a') (A.seg j.succ 0) (A.seg_tp j.succ 0)).toQComp)
        (Fin.tail fun i =>
          (liftCh (ancE m n w a') (A.seg j.succ i) (A.seg_tp j.succ i)).toQComp) := by
    funext j i
    cases i using Fin.cases with
    | zero => exact CPComp.toQComp_qbind _ _
    | succ l => rfl
  have hchain := liftsAt_mrChainG_corr hO (fun y => h y (f (g y))) f k q
    (fun i => (A.seg 0 i).toQComp) (fun i => ((mapRounds g h A).seg 0 i).toQComp)
    (fun j i => (Fin.tail A.seg j i).toQComp)
    (fun j i => (liftCh (ancE m n w a') (A.seg j.succ i) (A.seg_tp j.succ i)).toQComp)
    A.rounds (mapRounds g h A).rounds (fun j => (mapCorr _ (A.rounds j) h).toQComp)
    (fun i => (liftsQ_liftCh _ _ _).liftsAt 0) (fun j i => (liftsQ_liftCh _ _ _).liftsAt 0)
    fun j => liftsAt_roundU_mapCorr _ _ g h f
  have hmeas : LiftsAt (ancE m n w a') 0 A.measure (mapRounds g h A).measure :=
    liftsAt_measProj _ (fun _ => A.final) (fun _ => A.final_conjTranspose)
      (fun _ => A.final_mul_self) _ _ 0
  unfold prOutMRGen prTrue_Q runMRGen
  rw [qbind_unit_branch, qbind_unit_branch, htail,
    show (mapRounds g h A).init.val = kr (ancE m n w a') A.init.val (ancProj 0) from rfl, hchain,
    hmeas, trace_kr, trace_ancProj, mul_one]

end MapRounds

end CatCrypt.Quantum.QROM
