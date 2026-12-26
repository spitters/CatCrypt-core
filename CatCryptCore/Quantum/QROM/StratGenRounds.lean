/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStratNF
public import CatCryptCore.Quantum.QROM.MRGenClassicalPrefix
public import CatCryptCore.Quantum.QROM.OracleRegisterProbe

/-!
# An environment with an acceptance measurement as a multi-round adversary

An environment `G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)` with control states
encoded by `eζ : ζ ≃ Fin N` and at most `T` activations is simulated by a general multi-round
adversary `stratGenR eζ G T` with one query per segment and `T` classical rounds. Its register
is the register of `G` beside a parked query register, a classical slot and an output bit. The
slot holds the control state of `G`, a flag that marks a pending round, the request of the
round and its answer (the slot of `stratGen`). Activation `t` of `G` is started by
operation `0` of segment `t`; a query activation asks the query of segment `t` and a dummy
round on the request `0`, a round activation asks its query on the parked register and its
round on the request slot. The output bit marks the branches on which a step of `G` loses
trace; the last operation applies the acceptance measurement of `G` to the output bit and
clears the bit on those branches, so the acceptance probabilities agree.

The internals of the construction are in the namespace `StratGenRounds`; the names in the two
lists below other than `stratGenR`, `stratGenR_final` and `prOutMRGen_stratGenR` are in it.

## Main definitions

* `stratRLayout` — the placement of the register of `G`, the parked register, the slot and the
  output bit in the register `Fin (m * n * (2 * stratW m n w c a N))`
* `rFinR`, `rStartR`, `orcR`, `rObsR`, `rRndR`, `stepR`, `runR` — the run of the adversary on the
  register of the environment and the slot
* `stJ`, `stageR`, `parkR`, `unparkR`, `roundR`, `segR`, `initR` — the operations, the round and
  the initial state of the adversary
* `liveForm`, `DeadAt` — the live part of a state and a part at a fixed output bit
* `stratGenR` — the general multi-round adversary of an environment

## Main results

* `oracleU_stratRLayout`, `winBitProj_stratRLayout` — the oracle and the output projector in
  this placement
* `rStartR_cloop`, `runR_cloop` — the run on the register of the environment is the run of the
  environment against the fixed challenger
* `segR_liveForm`, `roundR_liveForm` — a segment and a round on a live part
* `stratGenR_final` — the final projector of `stratGenR` is `winBitProj`
* `prOutMRGen_stratGenR` — `stratGenR eζ G T` accepts with the acceptance probability of `G`
  against the fixed challenger
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.ReactiveUC

noncomputable section

namespace CatCrypt.Quantum.QROM

namespace StratGenRounds

/-! ## The register -/

section Layout

variable {m n w : ℕ}

/-- The rearrangement `((w, p), (r, b)) ↦ (b, ((w, r), p))` of the work register, the parked
register, the slot and the output bit. -/
def stratRPerm (w p s : ℕ) :
    (Fin w × Fin p) × (Fin s × Fin 2) ≃ Fin 2 × ((Fin w × Fin s) × Fin p) where
  toFun x := (x.2.2, ((x.1.1, x.2.1), x.1.2))
  invFun y := ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The work register of `stratGenR`: the work register `w (m n)` of an environment with its
parked register, beside the slot and the output bit `s 2`, is the register `2 (w s (m n))`,
the output bit first. -/
def stratRWork (m n w s : ℕ) : Fin (w * (m * n) * (s * 2)) ≃ Fin (2 * (w * s * (m * n))) :=
  (finProdEquiv _ _).symm.trans <|
    (((finProdEquiv _ _).symm.prodCongr (finProdEquiv _ _).symm).trans
      (stratRPerm w (m * n) s)).trans <|
      ((Equiv.refl _).prodCongr
        (((finProdEquiv _ _).prodCongr (Equiv.refl _)).trans (finProdEquiv _ _))).trans
        (finProdEquiv _ _)

/-- The index equivalence of the register of `stratGenR` for a slot `Fin s`: the register
`(m n) (w (m n))` of an environment with its parked query register, beside the slot and the
output bit `Fin (s * 2)`, is the register `(m n) (2 (w s (m n)))`; the query register stays
first and the work register is placed by `stratRWork`. -/
def stratRLayout (m n w s : ℕ) :
    Fin (m * n * (w * (m * n)) * (s * 2)) ≃ Fin (m * n * (2 * (w * s * (m * n)))) :=
  (finProdEquiv _ _).symm.trans <|
    (((finProdEquiv _ _).symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans <|
      ((Equiv.refl _).prodCongr ((finProdEquiv _ _).trans (stratRWork m n w s))).trans
        (finProdEquiv _ _)

/-- The projector of the slot and output bit `Fin (s * 2)` onto the output bit `1`. -/
def bitOne (s : ℕ) : Matrix (Fin (s * 2)) (Fin (s * 2)) ℂ :=
  kr (Equiv.refl _) (1 : Matrix (Fin s) (Fin s) ℂ) (Matrix.diagonal (indS 2 {1}))

/-- Placing a slot beside a product on the query register and the rest is placing it in the
work register. -/
theorem kr_stratRLayout_kron {s : ℕ} (A : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)
    (Y : Matrix (Fin (w * (m * n))) (Fin (w * (m * n))) ℂ)
    (C : Matrix (Fin (s * 2)) (Fin (s * 2)) ℂ) :
    kr (stratRLayout m n w s) (A ⊗ₖ Y) C = A ⊗ₖ kr (stratRWork m n w s) Y C := by
  ext i j
  simp [kr, stratRLayout, TensorProduct.kronecker_apply]
  ring

variable [NeZero n]

/-- The oracle on the register of `stratGenR` acts on the register of the environment with its
parked register and leaves the slot and the output bit. -/
theorem oracleU_stratRLayout {s : ℕ} (H : Fin m → Fin n) :
    (oracleU m n (2 * (w * s * (m * n))) H : Matrix _ _ ℂ) =
      kr (stratRLayout m n w s) (oracleU m n (w * (m * n)) H) 1 := by
  rw [oracleU_val, oracleU_val, kr_stratRLayout_kron, kr_one]

omit [NeZero n] in
/-- The output projector in the placement of `stratRLayout` is the projector of the slot and the
output bit onto the output bit `1`. -/
theorem winBitProj_stratRLayout (s : ℕ) :
    winBitProj m n (w * s * (m * n)) = kr (stratRLayout m n w s) 1 (bitOne s) := by
  ext i j
  obtain ⟨⟨qi, xi⟩, rfl⟩ := (finProdEquiv _ _).surjective i
  obtain ⟨⟨bi, yi⟩, rfl⟩ := (finProdEquiv _ _).surjective xi
  obtain ⟨⟨zi, pi⟩, rfl⟩ := (finProdEquiv _ _).surjective yi
  obtain ⟨⟨ui, ri⟩, rfl⟩ := (finProdEquiv _ _).surjective zi
  obtain ⟨⟨qj, xj⟩, rfl⟩ := (finProdEquiv _ _).surjective j
  obtain ⟨⟨bj, yj⟩, rfl⟩ := (finProdEquiv _ _).surjective xj
  obtain ⟨⟨zj, pj⟩, rfl⟩ := (finProdEquiv _ _).surjective yj
  obtain ⟨⟨uj, rj⟩, rfl⟩ := (finProdEquiv _ _).surjective zj
  simp [winBitProj, bitOne, kr, stratRLayout, stratRWork, stratRPerm,
    TensorProduct.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply]
  grind

end Layout

/-! ## The run on the register of the environment -/

section Small

variable {m n w c a N : ℕ} {ζ : Type}

/-- The finishing part of segment `t` from slot value `r`: the answer of a pending round is
observed when `0 < t ≤ Z.rounds` and the flag of `r` is set. -/
def rFinR (eζ : ζ ≃ Fin N) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (t : ℕ)
    (r : Fin (N * 2 * (c * a))) : CPComp (m * n * w) ζ :=
  if 0 < t ∧ t ≤ Z.rounds ∧ ((stratSlotE N c a).symm r).2.1 = 1 then
    Z.obs (eζ.symm ((stratSlotE N c a).symm r).1) (.answer ((stratSlotE N c a).symm r).2.2.2)
  else CPComp.qpure (eζ.symm ((stratSlotE N c a).symm r).1)

/-- The starting part of segment `t` from control state `z`: an activation of `Z` when
`t < Z.rounds`, a query clearing the flag and a round setting it with its request; past the
rounds the flag is set with request `0`. -/
def rStartR [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (t : ℕ) (z : ζ) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  if t < Z.rounds then
    CPComp.qbind (Z.next z) fun pe => match pe.2 with
      | .query => CPComp.qpure (stratSlotE N c a (eζ pe.1, 0, 0, 0))
      | .round y => CPComp.qpure (stratSlotE N c a (eζ pe.1, 1, y, 0))
  else CPComp.qpure (stratSlotE N c a (eζ z, 1, 0, 0))

/-- The oracle step at slot value `r`: the oracle of `H` when the flag is clear and nothing
when it is set; the slot value is kept. -/
def orcR [NeZero n] (H : Fin m → Fin n) (r : Fin (N * 2 * (c * a))) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  if ((stratSlotE N c a).symm r).2.1 = 1 then CPComp.qpure r
  else CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure r

/-- The observation of the end of a query in segment `t` at slot value `r`, when
`t < Z.rounds` and the flag of `r` is clear. -/
def rObsR [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (t : ℕ) (r : Fin (N * 2 * (c * a))) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  if t < Z.rounds ∧ ((stratSlotE N c a).symm r).2.1 = 0 then
    CPComp.qbind (Z.obs (eζ.symm ((stratSlotE N c a).symm r).1) .done) fun z =>
      CPComp.qpure (stratSlotE N c a (eζ z, 0, 0, 0))
  else CPComp.qpure r

/-- The classical round on the slot: the answer field is shifted by `f` of the request. -/
def rRndR (f : Fin c → Fin a) (r : Fin (N * 2 * (c * a))) : Fin (N * 2 * (c * a)) :=
  stratSlotE N c a (((stratSlotE N c a).symm r).1, ((stratSlotE N c a).symm r).2.1,
    ((stratSlotE N c a).symm r).2.2.1,
    ((stratSlotE N c a).symm r).2.2.2 + f ((stratSlotE N c a).symm r).2.2.1)

/-- Segment `t` on the register of the environment: finish, start, oracle step, observe. -/
def stepR [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (H : Fin m → Fin n) (t : ℕ)
    (r : Fin (N * 2 * (c * a))) : CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  CPComp.qbind (rFinR eζ Z t r) fun z => CPComp.qbind (rStartR eζ Z t z) fun r₁ =>
    CPComp.qbind (orcR (w := w) H r₁) (rObsR eζ Z t)

/-- The segments `t₀, …, t₀ + k` with a classical round between two consecutive ones. -/
def runR [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (H : Fin m → Fin n)
    (f : Fin c → Fin a) : ℕ → ℕ → Fin (N * 2 * (c * a)) → CPComp (m * n * w) (Fin (N * 2 * (c * a)))
  | t₀, 0, r => stepR eζ Z H t₀ r
  | t₀, k + 1, r => CPComp.qbind (stepR eζ Z H t₀ r) fun r' => runR eζ Z H f (t₀ + 1) k (rRndR f r')

variable [NeZero n] [NeZero c] [NeZero a]

/-- A segment after its finishing part, the round and the finishing part of the next segment are
one activation of `Z` against the fixed challenger when `t < Z.rounds`, and nothing otherwise. -/
theorem rStartR_cloop (eζ : ζ ≃ Fin N) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (H : Fin m → Fin n) (f : Fin c → Fin a) (t : ℕ) (z : ζ) :
    CPComp.qbind (rStartR eζ Z t z) (fun r₁ => CPComp.qbind (orcR (w := w) H r₁) fun r₂ =>
        CPComp.qbind (rObsR eζ Z t r₂) fun r₃ => rFinR eζ Z (t + 1) (rRndR f r₃)) =
      if t < Z.rounds then
        CPComp.qbind (cloop (chalStep (w := w) (fun _ : Unit => H) (fun _ => f) (fun _ _ => ()))
          Z 1 (z, ())) fun p => CPComp.qpure p.1
      else CPComp.qpure z := by
  split_ifs with ht
  · simp only [rStartR, ht, ↓reduceIte, cloop, CPComp.qbind_assoc]
    congr 1
    funext pe
    rcases pe with ⟨z', _ | y⟩
    · simp [chalStep, orcR, rObsR, rFinR, rRndR, ht, CPComp.qbind_assoc, CPComp.qpure_qbind]
    · simp [chalStep, orcR, rObsR, rFinR, rRndR, ht, CPComp.qpure_qbind, CPComp.qbind_qpure]
  · simp [rStartR, orcR, rObsR, rFinR, rRndR, ht, CPComp.qpure_qbind]

/-- **The run is the run of the environment.** Segments `t₀, …, t₀ + k`, the round and the
finishing part of the next segment are the finishing part of segment `t₀` followed by the
activations of `Z` from `min t₀ Z.rounds` to `min (t₀ + k + 1) Z.rounds`. -/
theorem runR_cloop (eζ : ζ ≃ Fin N) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (H : Fin m → Fin n) (f : Fin c → Fin a) :
    ∀ (k t₀ : ℕ) (r : Fin (N * 2 * (c * a))),
      CPComp.qbind (runR (w := w) eζ Z H f t₀ k r)
          (fun r' => rFinR eζ Z (t₀ + k + 1) (rRndR f r')) =
        CPComp.qbind (rFinR eζ Z t₀ r) fun z =>
          CPComp.qbind (cloop (chalStep (w := w) (fun _ : Unit => H) (fun _ => f) (fun _ _ => ()))
            Z (min (t₀ + k + 1) Z.rounds - min t₀ Z.rounds) (z, ())) fun p => CPComp.qpure p.1 := by
  intro k
  induction k with
  | zero =>
    intro t₀ r
    simp only [runR, stepR, CPComp.qbind_assoc, Nat.add_zero]
    congr 1
    funext z
    rw [rStartR_cloop]
    split_ifs with ht
    · rw [show min (t₀ + 1) Z.rounds - min t₀ Z.rounds = 1 by omega]
    · rw [show min (t₀ + 1) Z.rounds - min t₀ Z.rounds = 0 by omega]
      simp [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro t₀ r
    have e : t₀ + (k + 1) + 1 = t₀ + 1 + k + 1 := by omega
    simp only [runR, CPComp.qbind_assoc, e, ih, stepR]
    congr 1
    funext z
    have h := congrArg (fun C => CPComp.qbind C fun z' =>
      CPComp.qbind (cloop (chalStep (w := w) (fun _ : Unit => H) (fun _ => f) (fun _ _ => ()))
        Z (min (t₀ + 1 + k + 1) Z.rounds - min (t₀ + 1) Z.rounds) (z', ()))
        fun p => CPComp.qpure p.1) (rStartR_cloop eζ Z H f t₀ z)
    simp only [CPComp.qbind_assoc] at h
    rw [h]
    split_ifs with ht
    · rw [show min (t₀ + 1 + k + 1) Z.rounds - min t₀ Z.rounds =
          1 + (min (t₀ + 1 + k + 1) Z.rounds - min (t₀ + 1) Z.rounds) by omega,
        cloop_add, CPComp.qbind_assoc, CPComp.qbind_assoc]
      simp only [CPComp.qpure_qbind]
    · rw [CPComp.qpure_qbind, show min (t₀ + 1 + k + 1) Z.rounds - min (t₀ + 1) Z.rounds =
          min (t₀ + 1 + k + 1) Z.rounds - min t₀ Z.rounds by omega]

end Small

/-! ## The operations of the adversary -/

section Big

variable {m n w c a N : ℕ} {ζ : Type}

/-- The slot value `r` with output bit `b`. -/
def rx {s : ℕ} (r : Fin s) (b : Fin 2) : Fin (s * 2) := finProdEquiv s 2 (r, b)

/-- The slot value of a slot with output bit. -/
def slotOf {s : ℕ} (e : Fin (s * 2)) : Fin s := ((finProdEquiv s 2).symm e).1

/-- The output bit of a slot with output bit. -/
def bitOf {s : ℕ} (e : Fin (s * 2)) : Fin 2 := ((finProdEquiv s 2).symm e).2

/-- The Kraus family of a stage: at output bit `0` the lifted Kraus operators of `Gl e`, at output
bit `1` the identity at Kraus index `i₀`, moving the slot to `δ e`. -/
def stJ {s : ℕ} (Gl : Fin (s * 2) → CPComp (m * n * w) (Fin (s * 2)))
    (δ : Fin (s * 2) → Fin (s * 2)) (i₀ : Fin (m * n * w * (m * n * w))) (e o : Fin (s * 2))
    (i : Fin (m * n * w * (m * n * w))) :
    Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ :=
  if bitOf e = 0 then liftSubJ m n w Gl e o i else if o = δ e ∧ i = i₀ then 1 else 0

/-- The Kraus family of a stage satisfies the side condition of `slotStage`. -/
theorem stJ_posSemidef {s : ℕ} (Gl : Fin (s * 2) → CPComp (m * n * w) (Fin (s * 2)))
    (δ : Fin (s * 2) → Fin (s * 2)) (i₀ : Fin (m * n * w * (m * n * w))) (e : Fin (s * 2)) :
    (1 - ∑ o, ∑ i, (stJ Gl δ i₀ e o i)ᴴ * stJ Gl δ i₀ e o i).PosSemidef := by
  by_cases h : bitOf e = 0
  · simp only [stJ, h, ↓reduceIte]
    exact liftSubJ_posSemidef m n w Gl e
  · have h1 : ∑ o, ∑ i, (stJ Gl δ i₀ e o i)ᴴ * stJ Gl δ i₀ e o i = 1 := by
      simp [stJ, h, apply_ite conjTranspose, ite_and]
    rw [h1, sub_self]
    exact PosSemidef.zero

/-- A stage of the adversary on its register: `stJ Gl δ i₀` on the slot with output bit, the
defect going to the slot value `junk`. -/
def stageR {s : ℕ} (Gl : Fin (s * 2) → CPComp (m * n * w) (Fin (s * 2)))
    (δ : Fin (s * 2) → Fin (s * 2)) (i₀ : Fin (m * n * w * (m * n * w))) (junk : Fin (s * 2)) :
    CPComp (m * n * (2 * (w * s * (m * n)))) Unit :=
  slotStage (stratRLayout m n w s) junk (stJ Gl δ i₀) (fun _ o => o) (stJ_posSemidef Gl δ i₀)

/-- The predicate of a parked query: output bit `0` and the flag set. -/
def parkP (e : Fin (N * 2 * (c * a) * 2)) : Prop :=
  bitOf e = 0 ∧ ((stratSlotE N c a).symm (slotOf e)).2.1 = 1

instance : DecidablePred (parkP (N := N) (c := c) (a := a)) := fun _ => by
  unfold parkP; infer_instance

/-- The first operation of the dummy query at the slot values satisfying `parkP`. -/
def parkR [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2)) :
    CPComp (m * n * (2 * stratW m n w c a N)) Unit :=
  slotStage (stratRLayout m n w (N * 2 * (c * a))) junk
    (flagJ parkP (preOp (trivR (m * n * w)) fun _ => 0) 0) (fun r _ => r)
    (flagJ_posSemidef _ _ _ (preOp_complete _ _))

/-- The second operation of the dummy query at the slot values satisfying `parkP`. -/
def unparkR [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2)) :
    CPComp (m * n * (2 * stratW m n w c a N)) Unit :=
  slotStage (stratRLayout m n w (N * 2 * (c * a))) junk
    (flagJ parkP (postOp (trivR (m * n * w)) fun _ _ => 0) 0) (fun r _ => r)
    (flagJ_posSemidef _ _ _ (postOp_complete _ _))

/-- The projector of the slot onto the request `y`. -/
def reqP (y : Fin c) : Matrix (Fin (N * 2 * (c * a) * 2)) (Fin (N * 2 * (c * a) * 2)) ℂ :=
  Matrix.diagonal fun e => if ((stratSlotE N c a).symm (slotOf e)).2.2.1 = y then 1 else 0

/-- The shift of the answer field of the slot by `x`. -/
def ansShiftE [NeZero a] (x : Fin a) : Equiv.Perm (Fin (N * 2 * (c * a))) :=
  ((stratSlotE N c a).symm.trans ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    ((Equiv.refl _).prodCongr (Equiv.addRight x))))).trans (stratSlotE N c a)

/-- The shift of the answer field of the slot by `x`, keeping the output bit. -/
def ansPermR [NeZero a] (x : Fin a) : Equiv.Perm (Fin (N * 2 * (c * a) * 2)) :=
  ((finProdEquiv _ 2).symm.trans ((ansShiftE x).prodCongr (Equiv.refl _))).trans
    (finProdEquiv _ 2)

/-- The classical round of the adversary: the request field of the slot is measured and the
answer `x` shifts the answer field. -/
def roundR [NeZero a] : ClassicalRound (m * n * (2 * stratW m n w c a N)) c a where
  P y := kr (stratRLayout m n w (N * 2 * (c * a))) 1 (reqP y)
  P_conjTranspose y := by
    rw [kr_conjTranspose, conjTranspose_one, reqP, Matrix.diagonal_conjTranspose]
    congr 2
    funext e
    split_ifs <;> simp_all
  P_mul_self y := by
    rw [kr_mul, one_mul, reqP, Matrix.diagonal_mul_diagonal]
    congr 2
    funext e
    split_ifs <;> simp_all
  P_orth y y' h := by
    rw [kr_mul, reqP, reqP, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [kr, TensorProduct.kronecker_apply, Matrix.diagonal_apply]
    grind
  P_sum := by
    rw [← kr_sum_right, show ∑ y, reqP (N := N) (c := c) (a := a) y = 1 by
      ext i j; simp [reqP, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply], kr_one]
  ans x := ⟨kr (stratRLayout m n w (N * 2 * (c * a))) 1 ((ansPermR x)⁻¹.permMatrix ℂ),
    kr_mem_unitaryGroup _ (one_mem _) (permMatrix_mem_unitaryGroup _)⟩

end Big

/-! ## The adversary -/

section Adv

variable {m n w c a N : ℕ} {ζ : Type}

/-- The query factor of a register carrying a density matrix is nonzero. -/
theorem neZero_left_of_densityMatrix (ρ : DensityMatrix (m * n * w)) : NeZero m :=
  ⟨fun h => by have h1 := pos_of_densityMatrix ρ; simp [h] at h1⟩

/-- The answer factor of a register carrying a density matrix is nonzero. -/
theorem neZero_mid_of_densityMatrix (ρ : DensityMatrix (m * n * w)) : NeZero n :=
  ⟨fun h => by have h1 := pos_of_densityMatrix ρ; simp [h] at h1⟩

/-- The Kraus index `0` of a register carrying a density matrix. -/
def krIdx {d : ℕ} (ρ : DensityMatrix d) : Fin (d * d) :=
  ⟨0, Nat.mul_pos (pos_of_densityMatrix ρ) (pos_of_densityMatrix ρ)⟩

/-- The starting slot value: the initial control state, the flag clear, request and answer `0`. -/
def r0R [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) : Fin (N * 2 * (c * a)) :=
  stratSlotE N c a (eζ Z.init, 0, 0, 0)

/-- The first stage of segment `t` at a slot with output bit: `rFinR`, then `rStartR`. -/
def gl0R [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (t : ℕ) (e : Fin (N * 2 * (c * a) * 2)) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a) * 2)) :=
  CPComp.qbind (rFinR eζ Z t (slotOf e)) fun z =>
    CPComp.qbind (rStartR eζ Z t z) fun r => CPComp.qpure (rx r 0)

/-- The observing stage of segment `t` at a slot with output bit: `rObsR`. -/
def glObsR [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (t : ℕ) (e : Fin (N * 2 * (c * a) * 2)) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a) * 2)) :=
  CPComp.qbind (rObsR eζ Z t (slotOf e)) fun r => CPComp.qpure (rx r 0)

/-- The last operation at a slot with output bit: the acceptance measurement `post` of the control
state, its outcome written to the output bit. -/
def glPostR (eζ : ζ ≃ Fin N) (post : ζ → CPComp (m * n * w) Bool)
    (e : Fin (N * 2 * (c * a) * 2)) : CPComp (m * n * w) (Fin (N * 2 * (c * a) * 2)) :=
  CPComp.qbind (post (eζ.symm ((stratSlotE N c a).symm (slotOf e)).1)) fun b =>
    CPComp.qpure (rx (slotOf e) (if b then 1 else 0))

/-- The local operations of `stratGenR`: operation `0` of segment `t` finishes the pending round
and starts activation `t`, then parks a dummy query; operation `1` unparks and observes the end of
a query; the last operation of segment `T` writes the acceptance of the environment to the output
bit. -/
def segR [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (t : Fin (T + 1)) (j : Fin 2) :
    CPComp (m * n * (2 * stratW m n w c a N)) Unit :=
  if j = 0 then
    compCh (stageR (m := m) (n := n) (w := w) (gl0R eζ G.strat t) id i₀ (rx (r0R eζ G.strat) 1))
      (parkR (rx (r0R eζ G.strat) 1))
  else if (t : ℕ) = T then
    compCh (unparkR (rx (r0R eζ G.strat) 1))
      (compCh (stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
          (rx (r0R eζ G.strat) 1))
        (stageR (m := m) (n := n) (w := w) (glPostR eζ G.post) (fun e => rx (slotOf e) 0) i₀
          (rx (r0R eζ G.strat) 0)))
  else
    compCh (unparkR (rx (r0R eζ G.strat) 1))
      (stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀ (rx (r0R eζ G.strat) 1))

/-- The local operations of `stratGenR` are trace preserving. -/
theorem isTP_segR [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (t : Fin (T + 1)) (j : Fin 2) :
    IsTP ((segR eζ G T i₀ t j).toQComp.branch ()) := by
  unfold segR
  split_ifs
  · exact isTP_compCh (isTP_slotStage _ _ _ _ _) (isTP_slotStage _ _ _ _ _)
  · exact isTP_compCh (isTP_slotStage _ _ _ _ _)
      (isTP_compCh (isTP_slotStage _ _ _ _ _) (isTP_slotStage _ _ _ _ _))
  · exact isTP_compCh (isTP_slotStage _ _ _ _ _) (isTP_slotStage _ _ _ _ _)

/-- The initial state of `stratGenR`: the initial state of the environment, the parked register
at `0`, the starting slot value and the output bit `0`. -/
def initR [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    DensityMatrix (m * n * (2 * stratW m n w c a N)) where
  val := kr (stratRLayout m n w (N * 2 * (c * a))) (liftInit (c := m * n) G.init).val
    (ancProj (rx (r0R eζ G.strat) 0))
  psd := kr_posSemidef _ (liftInit (c := m * n) G.init).psd (ancProj_posSemidef _)
  tr_one := by rw [trace_kr, (liftInit (c := m * n) G.init).tr_one, trace_ancProj, one_mul]

/-- A live block: `A` beside the parked register at `0`, at slot value `r` with output bit `0`. -/
def liveBlk [NeZero m] [NeZero n] (r : Fin (N * 2 * (c * a)))
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    Matrix (Fin (m * n * (2 * stratW m n w c a N))) (Fin (m * n * (2 * stratW m n w c a N))) ℂ :=
  kr (stratRLayout m n w (N * 2 * (c * a))) (kr (ancE m n w (m * n)) A (ancProj 0))
    (single (rx r 0) (rx r 0) 1)

/-- The live part of a state of `stratGenR`: the branches of `F` on `ρ`, beside the parked
register at `0`, with the slot at the outcome and the output bit `0`. -/
def liveForm [NeZero m] [NeZero n] (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
    (ρ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    Matrix (Fin (m * n * (2 * stratW m n w c a N))) (Fin (m * n * (2 * stratW m n w c a N))) ℂ :=
  ∑ r, liveBlk r (F.toQComp.branch r ρ)

/-- A state of `stratGenR` at output bit `b`, block diagonal in the slot. -/
def DeadAt (b : Fin 2)
    (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ) : Prop :=
  ∃ Y : Fin (N * 2 * (c * a)) →
      Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ,
    X = ∑ r, kr (stratRLayout m n w (N * 2 * (c * a))) (Y r) (single (rx r b) (rx r b) 1)

/-- The zero state is at every output bit. -/
theorem deadAt_zero (b : Fin 2) :
    DeadAt (m := m) (n := n) (w := w) (c := c) (a := a) (N := N) b 0 :=
  ⟨fun _ => 0, by simp [kr_zero_left]⟩

/-- A sum of two states at output bit `b` is at output bit `b`. -/
theorem DeadAt.add {b : Fin 2} {X Y : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ} (hX : DeadAt b X) (hY : DeadAt b Y) :
    DeadAt b (X + Y) := by
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨B, rfl⟩ := hY
  exact ⟨fun r => A r + B r, by simp only [kr_add_left, Finset.sum_add_distrib]⟩

/-- A finite sum of states at output bit `b` is at output bit `b`. -/
theorem DeadAt.sum {ι : Type} [Fintype ι] {b : Fin 2}
    (X : ι → Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ) (hX : ∀ i, DeadAt b (X i)) :
    DeadAt b (∑ i, X i) :=
  Finset.sum_induction _ (DeadAt b) (fun _ _ => DeadAt.add) (deadAt_zero b) (fun i _ => hX i)

/-- A block at slot value `r` and output bit `b` is at output bit `b`. -/
theorem deadAt_kr (b : Fin 2) (r : Fin (N * 2 * (c * a)))
    (Y : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ) :
    DeadAt b (kr (stratRLayout m n w (N * 2 * (c * a))) Y (single (rx r b) (rx r b) 1)) := by
  refine ⟨fun r' => if r' = r then Y else 0, ?_⟩
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ h
    simp [h, kr_zero_left]
  · simp

/-- A linear map sending each block at output bit `b` to a state at output bit `b'` sends a
state at output bit `b` to a state at output bit `b'`. -/
theorem DeadAt.map {b b' : Fin 2}
    (M : Matrix (Fin (m * n * (2 * stratW m n w c a N))) (Fin (m * n * (2 * stratW m n w c a N))) ℂ
      →ₗ[ℂ] Matrix (Fin (m * n * (2 * stratW m n w c a N)))
        (Fin (m * n * (2 * stratW m n w c a N))) ℂ)
    (hM : ∀ r Y, DeadAt b' (M (kr (stratRLayout m n w (N * 2 * (c * a))) Y
      (single (rx r b) (rx r b) 1))))
    {X : Matrix (Fin (m * n * (2 * stratW m n w c a N))) (Fin (m * n * (2 * stratW m n w c a N))) ℂ}
    (hX : DeadAt b X) : DeadAt b' (M X) := by
  obtain ⟨Y, rfl⟩ := hX
  rw [map_sum]
  exact DeadAt.sum _ fun r => hM r (Y r)

/-- The output bit of `rx r b` is `b`. -/
@[simp] theorem bitOf_rx {s : ℕ} (r : Fin s) (b : Fin 2) : bitOf (rx r b) = b := by
  simp [bitOf, rx]

/-- The slot value of `rx r b` is `r`. -/
@[simp] theorem slotOf_rx {s : ℕ} (r : Fin s) (b : Fin 2) : slotOf (rx r b) = r := by
  simp [slotOf, rx]

/-- `rx` is injective. -/
@[simp] theorem rx_inj {s : ℕ} (r r' : Fin s) (b b' : Fin 2) :
    rx r b = rx r' b' ↔ r = r' ∧ b = b' := by
  simp [rx]

/-- A sum over slots with output bit is a sum over slot values and output bits. -/
theorem sum_rx {s : ℕ} {β : Type} [AddCommMonoid β] (g : Fin (s * 2) → β) :
    ∑ e, g e = ∑ r, ∑ b, g (rx r b) := by
  rw [← (finProdEquiv s 2).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Writing the outcome of `C` with output bit `0`: the branch at `rx r' b`. -/
theorem branch_qbind_rx {s : ℕ} (C : CPComp (m * n * w) (Fin s)) (r' : Fin s) (b : Fin 2)
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (CPComp.qbind C fun r => CPComp.qpure (rx r 0)).toQComp.branch (rx r' b) A =
      if b = 0 then C.toQComp.branch r' A else 0 := by
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype]
  by_cases hb : b = 0 <;> simp [hb, CPComp.toQComp_qpure, qpure_branch_apply]

/-- A stage moves a block at output bit `1` to the slot value `δ e`. -/
theorem stageR_branch_dead {s : ℕ} (Gl : Fin (s * 2) → CPComp (m * n * w) (Fin (s * 2)))
    (δ : Fin (s * 2) → Fin (s * 2)) (i₀ : Fin (m * n * w * (m * n * w))) (junk : Fin (s * 2))
    (Y : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ) (e : Fin (s * 2))
    (he : bitOf e = 1) :
    (stageR Gl δ i₀ junk).toQComp.branch () (kr (stratRLayout m n w s) Y (single e e 1)) =
      kr (stratRLayout m n w s) Y (single (δ e) (δ e) 1) := by
  have h1 : ∑ o, ∑ i, (stJ Gl δ i₀ e o i)ᴴ * stJ Gl δ i₀ e o i = 1 := by
    simp [stJ, he, apply_ite conjTranspose, ite_and]
  rw [stageR, slotStage_branch, ctrlDefect_slotStageK _ _ _ h1]
  simp only [stJ, he, Fin.isValue, one_ne_zero, ↓reduceIte, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero,
    conjTranspose_zero, mul_zero, kr_zero_left, add_zero]
  rw [Finset.sum_eq_single (δ e)] <;> simp +contextual [kr_zero_left]

/-- A stage whose operation at a slot with output bit `0` is `K` of the slot value followed by
writing the outcome with output bit `0`, on a live block. -/
theorem stageR_branch_live {s : ℕ} (K : Fin s → CPComp (m * n * w) (Fin s))
    (δ : Fin (s * 2) → Fin (s * 2)) (i₀ : Fin (m * n * w * (m * n * w))) (junk : Fin (s * 2))
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (P : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)
    (r : Fin s) :
    ∃ D, (stageR (fun e => CPComp.qbind (K (slotOf e)) fun r' => CPComp.qpure (rx r' 0)) δ i₀
        junk).toQComp.branch ()
        (kr (stratRLayout m n w s) (kr (ancE m n w (m * n)) A P) (single (rx r 0) (rx r 0) 1)) =
      ∑ r', kr (stratRLayout m n w s) (kr (ancE m n w (m * n)) ((K r).toQComp.branch r' A) P)
          (single (rx r' 0) (rx r' 0) 1) +
        kr (stratRLayout m n w s) D (single junk junk 1) := by
  rw [stageR, slotStage_branch]
  refine ⟨?D, ?_⟩
  swap
  · simp only [stJ, bitOf_rx, ↓reduceIte, liftSubJ_branch]
    congr 1
    · rw [sum_rx]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Fin.sum_univ_two, branch_qbind_rx, branch_qbind_rx]
      simp [kr_zero_left]
    · rfl

/-- The first dummy-query operation leaves a block at a slot where `parkP` fails. -/
theorem parkR_branch_of_not [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (e : Fin (N * 2 * (c * a) * 2)) (h : ¬ parkP e) :
    (parkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1)) =
      kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1) := by
  rw [parkR, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (preOp_complete _ _) e)]
  simp [flagJ, h, kr_zero_left]

/-- The first dummy-query operation at a slot satisfying `parkP` is `gadPre`. -/
theorem parkR_branch_of [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (e : Fin (N * 2 * (c * a) * 2)) (h : parkP e) :
    (parkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1)) =
      kr (stratRLayout m n w (N * 2 * (c * a)))
        ((gadPre (trivR (m * n * w)) fun _ => 0).toQComp.branch () ρ) (single e e 1) := by
  rw [parkR, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (preOp_complete _ _) e),
    gadPre, krausCh_branch]
  simp [flagJ, h, kr_zero_left]

/-- The second dummy-query operation leaves a block at a slot where `parkP` fails. -/
theorem unparkR_branch_of_not [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (e : Fin (N * 2 * (c * a) * 2)) (h : ¬ parkP e) :
    (unparkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1)) =
      kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1) := by
  rw [unparkR, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (postOp_complete _ _) e)]
  simp [flagJ, h, kr_zero_left]

/-- The second dummy-query operation at a slot satisfying `parkP` is `gadPost`. -/
theorem unparkR_branch_of [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (e : Fin (N * 2 * (c * a) * 2)) (h : parkP e) :
    (unparkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1)) =
      kr (stratRLayout m n w (N * 2 * (c * a)))
        ((gadPost (trivR (m * n * w)) fun _ _ => 0).toQComp.branch () ρ) (single e e 1) := by
  rw [unparkR, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (postOp_complete _ _) e),
    gadPost, krausCh_branch]
  simp [flagJ, h, kr_zero_left]

/-- The oracle on the register of `stratGenR` on a block at a slot with output bit. -/
theorem oracleQ_stratR [NeZero n] (H : Fin m → Fin n)
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (e : Fin (N * 2 * (c * a) * 2)) :
    (oracleQ m n (2 * stratW m n w c a N) H).branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) ρ (single e e 1)) =
      kr (stratRLayout m n w (N * 2 * (c * a))) ((oracleQ m n (w * (m * n)) H).branch () ρ)
        (single e e 1) := by
  simp only [oracleQ, unitaryChannel_branch_apply, oracleU_stratRLayout, kr_conjTranspose, kr_mul,
    conjTranspose_one, one_mul, mul_one]

/-- **The query unit of `stratGenR`.** Parking, the oracle and unparking act on a live block at
slot value `r` as the oracle step `orcR` at `r`. -/
theorem query_live [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2)) (H : Fin m → Fin n)
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (r : Fin (N * 2 * (c * a))) :
    (unparkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
        ((oracleQ m n (2 * stratW m n w c a N) H).branch ()
          ((parkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
            (kr (stratRLayout m n w (N * 2 * (c * a))) (kr (ancE m n w (m * n)) A (ancProj 0))
              (single (rx r 0) (rx r 0) 1)))) =
      kr (stratRLayout m n w (N * 2 * (c * a)))
        (kr (ancE m n w (m * n)) ((orcR (w := w) H r).toQComp.branch r A) (ancProj 0))
        (single (rx r 0) (rx r 0) 1) := by
  by_cases h : ((stratSlotE N c a).symm r).2.1 = 1
  · have hp : parkP (rx r 0) := ⟨by simp, by simpa using h⟩
    have hG := gadget_branch (trivR (m * n * w)) (fun _ => 0) (fun _ _ => 0) H A
    rw [qbind_unit_branch, qbind_unit_branch, roundU_trivR, qpure_branch_apply] at hG
    simp only [↓reduceIte] at hG
    rw [parkR_branch_of _ _ _ hp, oracleQ_stratR, unparkR_branch_of _ _ _ hp, hG]
    simp [orcR, h, qpure_branch_apply]
  · have hp : ¬ parkP (rx r 0) := fun hp => h (by simpa [parkP] using hp)
    rw [parkR_branch_of_not _ _ _ hp, oracleQ_stratR, oracleQ_ancE,
      unparkR_branch_of_not _ _ _ hp]
    simp [orcR, h, qbind_unit_branch, qpure_branch_apply]
    rfl

/-- The query unit keeps a block at output bit `1` at output bit `1`. -/
theorem query_dead [NeZero m] [NeZero n] (junk : Fin (N * 2 * (c * a) * 2)) (H : Fin m → Fin n)
    (r : Fin (N * 2 * (c * a)))
    (Y : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ) :
    DeadAt 1 ((unparkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
        ((oracleQ m n (2 * stratW m n w c a N) H).branch ()
          ((parkR (m := m) (n := n) (w := w) junk).toQComp.branch ()
            (kr (stratRLayout m n w (N * 2 * (c * a))) Y (single (rx r 1) (rx r 1) 1))))) := by
  have hp : ¬ parkP (rx r 1) := fun hp => by simp [parkP] at hp
  rw [parkR_branch_of_not _ _ _ hp, oracleQ_stratR, unparkR_branch_of_not _ _ _ hp]
  exact deadAt_kr 1 r _

/-- The unfolding lemma of `liveForm`. -/
theorem liveForm_eq [NeZero m] [NeZero n] (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
    (ρ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    liveForm F ρ = ∑ r, liveBlk r (F.toQComp.branch r ρ) :=
  rfl

/-- A live block of a sum is the sum of the live blocks. -/
theorem liveBlk_sum [NeZero m] [NeZero n] {ι : Type} [Fintype ι] (r : Fin (N * 2 * (c * a)))
    (A : ι → Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    liveBlk r (∑ i, A i) = ∑ i, liveBlk r (A i) := by
  simp only [liveBlk, kr_sum_left]

/-- The oracle step keeps the slot value. -/
theorem orcR_branch_ne [NeZero n] (H : Fin m → Fin n) (r r' : Fin (N * 2 * (c * a)))
    (h : r' ≠ r) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (orcR (w := w) H r).toQComp.branch r' A = 0 := by
  unfold orcR
  split_ifs <;> simp [qbind_unit_branch, qpure_branch_apply, h]

/-- The branch of a segment of the run: the start, the oracle step at its outcome, and the
observation. -/
theorem stepR_branch [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (H : Fin m → Fin n) (t : ℕ)
    (r r₂ : Fin (N * 2 * (c * a))) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (stepR eζ Z H t r).toQComp.branch r₂ A = ∑ r₁, (rObsR eζ Z t r₁).toQComp.branch r₂
      ((orcR (w := w) H r₁).toQComp.branch r₁
        ((CPComp.qbind (rFinR eζ Z t r) (rStartR eζ Z t)).toQComp.branch r₁ A)) := by
  have h : stepR eζ Z H t r = CPComp.qbind (CPComp.qbind (rFinR eζ Z t r) (rStartR eζ Z t))
      fun r₁ => CPComp.qbind (orcR (w := w) H r₁) (rObsR eζ Z t) := by
    simp only [stepR, CPComp.qbind_assoc]
  rw [h, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, Finset.sum_eq_single r₁]
  · intro r₃ _ h3
    rw [orcR_branch_ne H r₁ r₃ h3, map_zero]
  · simp

/-- The first stage of a segment written as a run followed by writing the outcome with output
bit `0`. -/
theorem gl0R_eq [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (t : ℕ) :
    gl0R eζ Z t = fun e => CPComp.qbind (CPComp.qbind (rFinR eζ Z t (slotOf e)) (rStartR eζ Z t))
      fun r => CPComp.qpure (rx r 0) := by
  funext e
  simp only [gl0R, CPComp.qbind_assoc]

/-- Segment `t` up to its observing stage keeps a block at output bit `1` at output bit `1`. -/
theorem segR_dead [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (H : Fin m → Fin n) (t : Fin (T + 1))
    (r : Fin (N * 2 * (c * a)))
    (Y : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ) :
    DeadAt 1 ((stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
        (rx (r0R eζ G.strat) 1)).toQComp.branch ()
        ((unparkR (w := w) (rx (r0R eζ G.strat) 1)).toQComp.branch ()
      ((oracleQ m n (2 * stratW m n w c a N) H).branch () ((segR eζ G T i₀ t 0).toQComp.branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) Y (single (rx r 1) (rx r 1) 1)))))) := by
  simp only [segR, ↓reduceIte, compCh_branch]
  rw [stageR_branch_dead _ _ _ _ _ _ (bitOf_rx r 1)]
  refine DeadAt.map _ (fun r' Y' => ?_) (query_dead _ H r _)
  rw [stageR_branch_dead _ _ _ _ _ _ (bitOf_rx r' 1)]
  exact deadAt_kr 1 r' Y'

/-- Segment `t` up to its observing stage on a live block. -/
theorem segR_live_one [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (H : Fin m → Fin n) (t : Fin (T + 1))
    (r : Fin (N * 2 * (c * a))) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    ∃ X', DeadAt 1 X' ∧
      (stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
        (rx (r0R eζ G.strat) 1)).toQComp.branch ()
        ((unparkR (w := w) (rx (r0R eζ G.strat) 1)).toQComp.branch ()
          ((oracleQ m n (2 * stratW m n w c a N) H).branch ()
            ((segR eζ G T i₀ t 0).toQComp.branch () (liveBlk r A)))) =
      ∑ r₂, liveBlk r₂ ((stepR eζ G.strat H t r).toQComp.branch r₂ A) + X' := by
  have hg : glObsR eζ G.strat t = fun e => CPComp.qbind (rObsR eζ G.strat t (slotOf e)) fun r' =>
      CPComp.qpure (rx r' 0) := rfl
  simp only [segR, ↓reduceIte, compCh_branch]
  rw [gl0R_eq, hg]
  obtain ⟨D, hD⟩ := stageR_branch_live (m := m) (n := n) (w := w)
    (fun r => CPComp.qbind (rFinR eζ G.strat t r) (rStartR eζ G.strat t)) id i₀
    (rx (r0R eζ G.strat) 1) A (ancProj 0) r
  rw [liveBlk, hD, map_add, map_add, map_add, map_sum, map_sum, map_sum]
  simp only [query_live]
  have hObs := fun r₁ => stageR_branch_live (m := m) (n := n) (w := w) (rObsR eζ G.strat t) id i₀
    (rx (r0R eζ G.strat) 1) ((orcR (w := w) H r₁).toQComp.branch r₁
      ((CPComp.qbind (rFinR eζ G.strat t r) (rStartR eζ G.strat t)).toQComp.branch r₁ A))
    (ancProj 0) r₁
  choose E hE using hObs
  rw [map_add, map_sum]
  simp only [hE]
  refine ⟨?X, ?_, ?_⟩
  case refine_2 =>
    rw [Finset.sum_add_distrib, Finset.sum_comm, add_assoc]
    congr 1
    · simp only [stepR_branch, liveBlk, kr_sum_left]
    · rfl
  case refine_1 =>
    refine (DeadAt.sum _ fun r₁ => deadAt_kr 1 _ _).add (DeadAt.map _ (fun r' Y' => ?_)
      (query_dead _ H _ _))
    rw [stageR_branch_dead _ _ _ _ _ _ (bitOf_rx r' 1)]
    exact deadAt_kr 1 r' Y'

/-- Segment `t` of `stratGenR` up to its observing stage, on a live part and a part at output
bit `1`, is the live part of `stepR t` and a part at output bit `1`. -/
theorem segR_liveForm [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (H : Fin m → Fin n) (t : Fin (T + 1))
    (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
    (ρ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ)
    (hX : DeadAt 1 X) :
    ∃ X', DeadAt 1 X' ∧
      (stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
        (rx (r0R eζ G.strat) 1)).toQComp.branch ()
        ((unparkR (w := w) (rx (r0R eζ G.strat) 1)).toQComp.branch ()
          ((oracleQ m n (2 * stratW m n w c a N) H).branch ()
            ((segR eζ G T i₀ t 0).toQComp.branch () (liveForm F ρ + X)))) =
      liveForm (CPComp.qbind F (stepR eζ G.strat H t)) ρ + X' := by
  rw [liveForm_eq, map_add, map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  choose X' hX' heq using fun r => segR_live_one eζ G T i₀ H t r (F.toQComp.branch r ρ)
  simp only [heq]
  refine ⟨∑ r, X' r + _, (DeadAt.sum _ hX').add
    (DeadAt.map ((stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
        (rx (r0R eζ G.strat) 1)).toQComp.branch () ∘ₗ
      ((unparkR (w := w) (rx (r0R eζ G.strat) 1)).toQComp.branch () ∘ₗ
      ((oracleQ m n (2 * stratW m n w c a N) H).branch () ∘ₗ
        (segR eζ G T i₀ t 0).toQComp.branch ())))
      (fun r Y => segR_dead eζ G T i₀ H t r Y) hX), ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_comm, liveForm_eq, ← add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, liveBlk_sum]

/-- The request projector on a block at slot `e`. -/
theorem reqP_mul_single (y : Fin c) (e : Fin (N * 2 * (c * a) * 2)) :
    reqP y * single e e (1 : ℂ) =
      if ((stratSlotE N c a).symm (slotOf e)).2.2.1 = y then single e e 1 else 0 := by
  ext i j
  split_ifs with h <;> simp [reqP, Matrix.diagonal_mul, Matrix.single_apply] <;> grind

/-- The request projector on a block at slot `e`, on the right. -/
theorem single_mul_reqP (y : Fin c) (e : Fin (N * 2 * (c * a) * 2)) :
    single e e (1 : ℂ) * reqP y =
      if ((stratSlotE N c a).symm (slotOf e)).2.2.1 = y then single e e 1 else 0 := by
  ext i j
  split_ifs with h <;> simp [reqP, Matrix.mul_diagonal, Matrix.single_apply] <;> grind

/-- Conjugating a block at slot `e` by a permutation matrix moves it. -/
theorem permMatrix_conj_single {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : Fin k) :
    σ.permMatrix ℂ * single e e (1 : ℂ) * (σ.permMatrix ℂ)ᴴ = single (σ.symm e) (σ.symm e) 1 := by
  ext i j
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.single_apply,
    ite_and, Finset.sum_ite]
  grind

/-- The request projector is self-adjoint. -/
theorem reqP_conjTranspose (y : Fin c) : (reqP (N := N) (a := a) y)ᴴ = reqP y := by
  rw [reqP, Matrix.diagonal_conjTranspose]
  congr 2
  funext e
  split_ifs <;> simp_all

/-- The slot factor of the round on a block at slot `e`, for the request `y` and answer `x`. -/
theorem roundR_slot [NeZero a] (x : Fin a) (y : Fin c) (e : Fin (N * 2 * (c * a) * 2)) :
    (ansPermR x)⁻¹.permMatrix ℂ * reqP y * single e e (1 : ℂ) *
        ((reqP y)ᴴ * (ansPermR x).permMatrix ℂ) =
      if ((stratSlotE N c a).symm (slotOf e)).2.2.1 = y then
        single (ansPermR x e) (ansPermR x e) 1 else 0 := by
  rw [reqP_conjTranspose, Matrix.mul_assoc _ (reqP y), reqP_mul_single]
  split_ifs with h
  · rw [← Matrix.mul_assoc _ (reqP y), Matrix.mul_assoc _ (single e e 1), single_mul_reqP]
    simpa [h] using permMatrix_conj_single (ansPermR x)⁻¹ e
  · simp

/-- `ansPermR x` shifts the answer field of the slot value and keeps the output bit. -/
@[simp] theorem ansPermR_rx [NeZero a] (x : Fin a) (r : Fin (N * 2 * (c * a))) (b : Fin 2) :
    ansPermR x (rx r b) = rx (ansShiftE x r) b := by
  simp [ansPermR, rx]

/-- The round of `stratGenR` moves a block at slot value `r` to `rRndR f r`. -/
theorem roundR_branch_rx [NeZero a] (f : Fin c → Fin a)
    (Y : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) (b : Fin 2) :
    (roundU (roundR (m := m) (n := n) (w := w)) f).branch ()
        (kr (stratRLayout m n w (N * 2 * (c * a))) Y (single (rx r b) (rx r b) 1)) =
      kr (stratRLayout m n w (N * 2 * (c * a))) Y
        (single (rx (rRndR f r) b) (rx (rRndR f r) b) 1) := by
  rw [roundU_branch, Finset.sum_eq_single ((stratSlotE N c a).symm r).2.2.1]
  · simp [roundR, Matrix.conjTranspose_mul, kr_conjTranspose, kr_mul, roundR_slot, rRndR, ansShiftE]
    rfl
  · intro y _ hy
    simp [roundR, Matrix.conjTranspose_mul, kr_conjTranspose, kr_mul, roundR_slot, Ne.symm hy,
      kr_zero_right]
  · simp

/-- The round of `stratGenR` on a live part and a part at output bit `1` is the live part of
`rRndR f` and a part at output bit `1`. -/
theorem roundR_liveForm [NeZero m] [NeZero n] [NeZero a] (f : Fin c → Fin a)
    (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
    (ρ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ)
    (hX : DeadAt 1 X) :
    ∃ X', DeadAt 1 X' ∧ (roundU roundR f).branch () (liveForm F ρ + X) =
      liveForm (CPComp.qbind F fun r => CPComp.qpure (rRndR f r)) ρ + X' := by
  rw [liveForm_eq, map_add, map_sum]
  refine ⟨_, DeadAt.map ((roundU roundR f).branch ())
    (fun r Y => by rw [roundR_branch_rx]; exact deadAt_kr 1 _ _) hX, ?_⟩
  congr 1
  simp only [liveBlk, roundR_branch_rx]
  rw [liveForm_eq]
  simp only [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, CPComp.toQComp_qpure,
    qpure_branch_apply, liveBlk_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (rRndR f r)]
  · simp [liveBlk]
  · intro r' _ h
    simp [liveBlk, h, kr_zero_left]
  · simp

/-- The second operation of a segment `t < T` is the dummy-query end and the observing stage. -/
theorem segR_one_branch_of_ne
    [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (t : Fin (T + 1)) (ht : (t : ℕ) ≠ T)
    (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ) :
    (segR eζ G T i₀ t 1).toQComp.branch () X =
      (stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
        (rx (r0R eζ G.strat) 1)).toQComp.branch ()
        ((unparkR (w := w) (rx (r0R eζ G.strat) 1)).toQComp.branch () X) := by
  simp only [segR, ht, ↓reduceIte, compCh_branch, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]

/-- The second operation of the segment `T` ends with the acceptance stage. -/
theorem segR_one_branch_of_eq
    [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (t : Fin (T + 1)) (ht : (t : ℕ) = T)
    (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ) :
    (segR eζ G T i₀ t 1).toQComp.branch () X =
      (stageR (m := m) (n := n) (w := w) (glPostR eζ G.post) (fun e => rx (slotOf e) 0) i₀
        (rx (r0R eζ G.strat) 0)).toQComp.branch ()
      ((stageR (m := m) (n := n) (w := w) (glObsR eζ G.strat t) id i₀
        (rx (r0R eζ G.strat) 1)).toQComp.branch ()
        ((unparkR (w := w) (rx (r0R eζ G.strat) 1)).toQComp.branch () X)) := by
  simp only [segR, ht, ↓reduceIte, compCh_branch, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]

/-- A stage on a block at output bit `0`: the branches of the operation at the slot, and a defect
at `junk`. -/
theorem stageR_branch_bit0 {s : ℕ} (Gl : Fin (s * 2) → CPComp (m * n * w) (Fin (s * 2)))
    (δ : Fin (s * 2) → Fin (s * 2)) (i₀ : Fin (m * n * w * (m * n * w))) (junk : Fin (s * 2))
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (P : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)
    (e : Fin (s * 2)) (he : bitOf e = 0) :
    ∃ D, (stageR Gl δ i₀ junk).toQComp.branch ()
        (kr (stratRLayout m n w s) (kr (ancE m n w (m * n)) A P) (single e e 1)) =
      ∑ e', kr (stratRLayout m n w s) (kr (ancE m n w (m * n)) ((Gl e).toQComp.branch e' A) P)
          (single e' e' 1) +
        kr (stratRLayout m n w s) D (single junk junk 1) := by
  rw [stageR, slotStage_branch]
  refine ⟨?D, ?_⟩
  swap
  · simp only [stJ, he, ↓reduceIte, liftSubJ_branch]
    rfl

/-- The output-bit projector on the slot with output bit, on a block at `e`. -/
theorem trace_bitOne_single {s : ℕ} (e : Fin (s * 2)) :
    (bitOne s * single e e (1 : ℂ) * (bitOne s)ᴴ).trace = if bitOf e = 1 then 1 else 0 := by
  have hd : bitOne s = Matrix.diagonal (fun e => if bitOf e = 1 then 1 else 0) := by
    ext i j
    obtain ⟨⟨r, b⟩, rfl⟩ := (finProdEquiv s 2).surjective i
    obtain ⟨⟨r', b'⟩, rfl⟩ := (finProdEquiv s 2).surjective j
    simp [bitOne, kr, Matrix.diagonal_apply, TensorProduct.kronecker_apply, Matrix.one_apply, indS,
      bitOf]
    grind
  rw [hd, Matrix.trace, Finset.sum_eq_single e]
  · simp [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
  · intro x _ hx
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply, Ne.symm hx]
  · simp

/-- The output projector on a block at slot `e` keeps its trace at output bit `1`. -/
theorem trace_win_kr (Y : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (e : Fin (N * 2 * (c * a) * 2)) :
    (winBitProj m n (stratW m n w c a N) *
        kr (stratRLayout m n w (N * 2 * (c * a))) Y (single e e 1) *
        (winBitProj m n (stratW m n w c a N))ᴴ).trace = if bitOf e = 1 then Y.trace else 0 := by
  rw [winBitProj_stratRLayout]
  simp only [kr_conjTranspose, conjTranspose_one, kr_mul, one_mul, mul_one, trace_kr,
    trace_bitOne_single]
  split_ifs <;> simp

/-- A state at output bit `0` has no weight on the output projector. -/
theorem trace_win_deadAt_zero {Y : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ} (hY : DeadAt 0 Y) :
    (winBitProj m n (stratW m n w c a N) * Y * (winBitProj m n (stratW m n w c a N))ᴴ).trace =
      0 := by
  obtain ⟨Y, rfl⟩ := hY
  simp [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, trace_win_kr]

/-- The acceptance stage on a live block accepts with the acceptance measurement of the control
state of the block. -/
theorem postStage_live
    [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (i₀ : Fin (m * n * w * (m * n * w))) (r : Fin (N * 2 * (c * a)))
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (winBitProj m n (stratW m n w c a N) *
        (stageR (m := m) (n := n) (w := w) (glPostR eζ G.post) (fun e => rx (slotOf e) 0) i₀
          (rx (r0R eζ G.strat) 0)).toQComp.branch () (liveBlk r A) *
        (winBitProj m n (stratW m n w c a N))ᴴ).trace =
      ((G.post (eζ.symm ((stratSlotE N c a).symm r).1)).toQComp.branch true A).trace := by
  obtain ⟨D, hD⟩ := stageR_branch_bit0 (m := m) (n := n) (w := w) (glPostR eζ G.post)
    (fun e => rx (slotOf e) 0) i₀ (rx (r0R eζ G.strat) 0) A (ancProj 0) (rx r 0) (bitOf_rx r 0)
  rw [liveBlk, hD, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Finset.mul_sum,
    Finset.sum_mul, Matrix.trace_sum]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [trace_win_kr, bitOf_rx, h01, ite_false, add_zero]
  rw [sum_rx]
  simp only [Fin.sum_univ_two, bitOf_rx, h01, ite_false, ite_true, zero_add, trace_kr,
    trace_ancProj, mul_one]
  simp [glPostR, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, CPComp.toQComp_qpure,
    qpure_branch_apply, apply_ite Matrix.trace]

/-- The segment `T` on a live part and a part at output bit `1`, followed by the output projector,
accepts with the acceptance measurement after `stepR T`. -/
theorem segR_last
    [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (H : Fin m → Fin n) (t : Fin (T + 1))
    (ht : (t : ℕ) = T) (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
    (ρ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
      (Fin (m * n * (2 * stratW m n w c a N))) ℂ) (hX : DeadAt 1 X) :
    (winBitProj m n (stratW m n w c a N) *
        (segR eζ G T i₀ t 1).toQComp.branch () ((oracleQ m n (2 * stratW m n w c a N) H).branch ()
          ((segR eζ G T i₀ t 0).toQComp.branch () (liveForm F ρ + X))) *
        (winBitProj m n (stratW m n w c a N))ᴴ).trace =
      ∑ r, ((G.post (eζ.symm ((stratSlotE N c a).symm r).1)).toQComp.branch true
        ((CPComp.qbind F (stepR eζ G.strat H t)).toQComp.branch r ρ)).trace := by
  rw [segR_one_branch_of_eq eζ G T i₀ t ht]
  obtain ⟨X', hX', heq⟩ := segR_liveForm eζ G T i₀ H t F ρ X hX
  rw [heq, liveForm_eq, map_add, map_sum, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [trace_win_deadAt_zero (DeadAt.map _ (fun r Y => by
      rw [stageR_branch_dead _ _ _ _ _ _ (bitOf_rx r 1)]
      simpa using deadAt_kr 0 r Y) hX'), add_zero]
  simp only [postStage_live]

/-- The segments `t₀, …, T` of `stratGenR` with `roundR` between consecutive ones, on a live part
and a part at output bit `1`, followed by the output projector, accept with the acceptance
measurement after `runR` from `t₀`. -/
theorem mrChainG_segR_trace
    [NeZero m] [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ)
    (i₀ : Fin (m * n * w * (m * n * w))) (H : Fin m → Fin n) (f : Fin c → Fin a) :
    ∀ (k t₀ : ℕ) (head : Fin 2 → QComp (m * n * (2 * stratW m n w c a N)) Unit)
      (tail : Fin k → Fin 2 → QComp (m * n * (2 * stratW m n w c a N)) Unit)
      (R : Fin k → ClassicalRound (m * n * (2 * stratW m n w c a N)) c a)
      (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
      (ρ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
      (X : Matrix (Fin (m * n * (2 * stratW m n w c a N)))
        (Fin (m * n * (2 * stratW m n w c a N))) ℂ),
      t₀ + k = T →
      (∀ (t : Fin (T + 1)), (t : ℕ) = t₀ → ∀ i, head i = (segR eζ G T i₀ t i).toQComp) →
      (∀ (j : Fin k) (t : Fin (T + 1)), (t : ℕ) = t₀ + 1 + j → ∀ i,
        tail j i = (segR eζ G T i₀ t i).toQComp) →
      (∀ j, R j = roundR) → DeadAt 1 X →
      (winBitProj m n (stratW m n w c a N) *
          (mrChainG (oracleQ m n (2 * stratW m n w c a N) H) f k 1 head tail R).branch ()
            (liveForm F ρ + X) * (winBitProj m n (stratW m n w c a N))ᴴ).trace =
        ∑ r, ((G.post (eζ.symm ((stratSlotE N c a).symm r).1)).toQComp.branch true
          ((CPComp.qbind F (runR eζ G.strat H f t₀ k)).toQComp.branch r ρ)).trace := by
  intro k
  induction k with
  | zero =>
    intro t₀ head tail R F ρ X hk hhead _ _ hX
    have ht : t₀ < T + 1 := by omega
    simp only [mrChainG, chainG, qbind_unit_branch, Fin.tail,
      hhead ⟨t₀, ht⟩ rfl, runR]
    exact segR_last eζ G T i₀ H ⟨t₀, ht⟩ (by simp only; omega) F ρ X hX
  | succ k ih =>
    intro t₀ head tail R F ρ X hk hhead htail hR hX
    have ht : t₀ < T + 1 := by omega
    have hne : ((⟨t₀, ht⟩ : Fin (T + 1)) : ℕ) ≠ T := by simp only; omega
    simp only [mrChainG, chainG, qbind_unit_branch, Fin.tail, hhead ⟨t₀, ht⟩ rfl, hR]
    have h1 : segR eζ G T i₀ ⟨t₀, ht⟩ (Fin.succ 0) = segR eζ G T i₀ ⟨t₀, ht⟩ 1 := rfl
    rw [h1, segR_one_branch_of_ne eζ G T i₀ _ hne]
    obtain ⟨X₁, hX₁, e₁⟩ := segR_liveForm eζ G T i₀ H ⟨t₀, ht⟩ F ρ X hX
    rw [e₁]
    obtain ⟨X₂, hX₂, e₂⟩ := roundR_liveForm f
      (CPComp.qbind F (stepR eζ G.strat H (⟨t₀, ht⟩ : Fin (T + 1)))) ρ X₁ hX₁
    rw [e₂, ih (t₀ + 1) (tail 0) (Fin.tail tail) (Fin.tail R) _ ρ X₂ (by omega)
      (fun t h i => htail 0 t (by simpa using h) i)
      (fun j t h i => htail j.succ t (by simp only [Fin.val_succ] at h ⊢; omega) i)
      (fun j => hR j.succ) hX₂]
    simp only [runR, CPComp.qbind_assoc, CPComp.qpure_qbind]

end Adv

end StratGenRounds

open StratGenRounds

section Adv

variable {m n w c a N : ℕ} {ζ : Type}

/-- The general multi-round adversary of an environment `G` with an acceptance measurement,
control states encoded by `eζ`, for `T` rounds: segment `t` holds one query and is followed by
round `t`; the last operation writes the acceptance of `G` to the output bit. -/
def stratGenR [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ) :
    QAdvMRGen m n (2 * stratW m n w c a N) 1 T c a :=
  haveI := neZero_left_of_densityMatrix G.init
  haveI := neZero_mid_of_densityMatrix G.init
  { seg := segR eζ G T (krIdx G.init)
    seg_tp := isTP_segR eζ G T (krIdx G.init)
    rounds := fun _ => roundR
    init := initR eζ G
    final := winBitProj m n (stratW m n w c a N)
    final_conjTranspose := winBitProj_conjTranspose _ _ _
    final_mul_self := winBitProj_mul_self _ _ _ }

/-- The final projector of `stratGenR` is the projector onto output bit `1` (the unfolding lemma
of the field `final`). -/
theorem stratGenR_final [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ) :
    (stratGenR eζ G T).final = winBitProj m n (stratW m n w c a N) :=
  rfl

/-- **The adversary of an environment.** `stratGenR eζ G T` accepts with the acceptance
probability of `G` against the fixed challenger, for every function and every round function. -/
theorem prOutMRGen_stratGenR [NeZero n] [NeZero c] [NeZero a] (eζ : ζ ≃ Fin N)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (T : ℕ) (hT : G.strat.rounds ≤ T)
    (H : Fin m → Fin n) (f : Fin c → Fin a) :
    prOutMRGen (stratGenR eζ G T) H f = viewAcc (fixedSys (w := w) H f) G := by
  have := neZero_left_of_densityMatrix G.init
  have hinit : (stratGenR eζ G T).init.val =
      liveForm (CPComp.qpure (r0R eζ G.strat)) G.init.val + 0 := by
    rw [add_zero, liveForm_eq, Finset.sum_eq_single (r0R eζ G.strat)]
    · simp [stratGenR, initR, liftInit, liveBlk, CPComp.toQComp_qpure, qpure_branch_apply,
        ancProj, Matrix.diagonal_single]
    · intro r _ hr
      simp [CPComp.toQComp_qpure, qpure_branch_apply, hr, liveBlk, kr_zero_left]
    · simp
  have hchain := mrChainG_segR_trace eζ G T (krIdx G.init) H f T 0
    (fun i => ((stratGenR eζ G T).seg 0 i).toQComp)
    (fun j i => (Fin.tail (stratGenR eζ G T).seg j i).toQComp) (stratGenR eζ G T).rounds
    (CPComp.qpure (r0R eζ G.strat)) G.init.val 0 (by omega)
    (fun t h i => by rw [show t = 0 from Fin.ext h]; rfl)
    (fun j t h i => by rw [show t = j.succ from Fin.ext (by simp only [Fin.val_succ]; omega)]; rfl)
    (fun _ => rfl) (deadAt_zero 1)
  have hview : CPComp.qbind (qview (fixedSys (w := w) H f) G.strat) G.post =
      CPComp.qbind (runR eζ G.strat H f 0 T (r0R eζ G.strat))
        fun r => G.post (eζ.symm ((stratSlotE N c a).symm r).1) := by
    rw [qview_eq_cloop (fixedSys (w := w) H f)
      (chalStep (w := w) (fun _ : Unit => H) (fun _ => f) (fun _ _ => ())) (fun _ _ => rfl)]
    have hrun := runR_cloop eζ G.strat H f T 0 (r0R eζ G.strat)
    have hfin0 : rFinR eζ G.strat 0 (r0R eζ G.strat) = CPComp.qpure G.strat.init := by
      simp [rFinR, r0R]
    have hfinT : ∀ x, rFinR eζ G.strat (0 + T + 1) (rRndR f x) =
        CPComp.qpure (eζ.symm ((stratSlotE N c a).symm x).1) := by
      intro x
      simp [rFinR, rRndR]
      omega
    have hmin : min (0 + T + 1) G.strat.rounds - min 0 G.strat.rounds = G.strat.rounds := by
      omega
    simp only [hfin0, hfinT, hmin, CPComp.qpure_qbind] at hrun
    rw [← hrun, CPComp.qbind_assoc]
    simp only [CPComp.qpure_qbind]
  rw [prOutMRGen_eq_ofReal, viewAcc, hview, QAdvMRGen.measure, measProj_branch_true, hinit,
    stratGenR_final, hchain]
  rw [CPComp.qpure_qbind, CPComp.prTrue_def, prTrue_Q, CPComp.toQComp_qbind, qbind_branch_apply,
    tsum_fintype, Matrix.trace_sum]

end Adv

end CatCrypt.Quantum.QROM
