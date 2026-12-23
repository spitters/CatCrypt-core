/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRHLReactive
public import CatCryptCore.Quantum.QOTPInsecure
public import CatCryptCore.Quantum.QRealizesMemReset

/-!
# The insecure quantum one-time pad through the step judgement

The realization `qotpInsecure_realizesSimQ` of the confidential quantum channel with Pauli
tampering by the quantum one-time pad over an insecure quantum channel, behind the simulator
`eprSim` that holds halves of EPR pairs, proved by two step judgements and
`QRealizesSimQ.of_zigzag`, without an induction over runs.

The real world is simulated by `insRealPad`, the real world with an unused register `B` beside
its buffer, along `appendIntertwiner`, which prepares `B` in a basis state (`insReal_step_pad`).
The ideal world behind the simulator, with private register buffer `Q` and simulator register `B`,
is simulated by `insRealPad` along `bellIntertwiner`, under the
invariant `eprInv` that the ideal phase and the simulator phase agree (`epr_step`). In the phase
`sent` the intertwiner measures `Q × B` in the Bell basis and takes the outcome as the key; in
every phase it resets `Q × B`. The Bell measurement acts on the private register alone, so it
commutes with every operation of the environment on the interface register. The square after
`send` is teleportation of the message from `Q` to the interface register under the Pauli
operator of the outcome (`send_teleport`); the square at `deliver` is the four-point identity of
the Pauli operators (`deliver_teleport`). Every square holds with equality, so the potentials are
`0`.

## Main definitions

* `QOTPInsecure.appendIntertwiner`, `QOTPInsecure.bellIntertwiner`
* `QOTPInsecure.insRealPad`, `QOTPInsecure.eprInv`

## Main results

* `QOTPInsecure.insReal_step_pad`, `QOTPInsecure.epr_step`
* `QOTPInsecure.send_teleport`, `QOTPInsecure.deliver_teleport`
* `QOTPInsecure.qotpInsecure_realizesSimQ_of_stepSim`

## References

* [C. H. Bennett, G. Brassard, C. Crépeau, R. Jozsa, A. Peres, W. K. Wootters, Teleporting an
  unknown quantum state via dual classical and Einstein-Podolsky-Rosen channels,
  Phys. Rev. Lett. 70, 1993]
* [D. Unruh, Universally composable quantum multi-party computation, EUROCRYPT 2010]
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QOTPInsecure

open _root_.Quantum
open Matrix
open CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_branch frameLeft_bind frameLeft_pure)
open CatCrypt.Quantum.QOTPReactive (Key amp Reg keyH keyOp unitaryOp swapOp)
open CatCrypt.Quantum.PauliTwirl (pauli pauliN piOp piOp_apply pauliFin conjTranspose_mul_pauliFin)

/-! ## An unused register beside the private register -/

section Append

variable {H B : Type} [Fintype H] [DecidableEq H] [Fintype B] [DecidableEq B] {d : ℕ}

/-- The preparation of the basis state `b₀` of a register `B` beside the private register
`H`. -/
def appendPriv (b₀ : B) : SubInstrument (Fin d × H) (Fin d × (H × B)) Unit :=
  (appendBasis b₀ : SubInstrument (Fin d × H) ((Fin d × H) × B) Unit).bind fun _ =>
    isoOp (Equiv.prodAssoc (Fin d) H B)

/-- The entries of the preparation beside the private register. -/
theorem appendPriv_branch_apply (b₀ : B) (ρ : Matrix (Fin d × H) (Fin d × H) ℂ)
    (x y : Fin d × (H × B)) :
    (appendPriv b₀).branch () ρ x y =
      if x.2.2 = b₀ ∧ y.2.2 = b₀ then ρ (x.1, x.2.1) (y.1, y.2.1) else 0 := by
  simp [appendPriv, bind_unit_branch, isoOp_branch, appendBasis_branch_apply]

/-- The preparation beside the private register commutes with an operation of the environment,
branch by branch. -/
theorem appendPriv_frame_envPlace (b₀ : B) (K : Type) [Fintype K] {α : Type}
    (w : SubInstrument (Fin d × K) (Fin d × K) α) (a : α)
    (ρ : Matrix ((Fin d × H) × K) ((Fin d × H) × K) ℂ) :
    ((appendPriv (d := d) (H := H) b₀).frame K).branch () ((envPlace H w).branch a ρ) =
      (envPlace (H × B) w).branch a (((appendPriv b₀).frame K).branch () ρ) := by
  ext x y
  simp only [envPlace, relabel_branch, reindexMap_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, submatrix_apply, appendPriv_branch_apply]
  split_ifs with h
  · refine congrArg (fun M => (w.branch a) M ((midSwap (Fin d) K (H × B)).symm x).1
      ((midSwap (Fin d) K (H × B)).symm y).1) ?_
    ext u v
    simp [midSwap, MatrixMap.amplify_apply, appendPriv_branch_apply, h]
  · symm
    calc _ = (w.branch a) 0 ((midSwap (Fin d) K (H × B)).symm x).1
          ((midSwap (Fin d) K (H × B)).symm y).1 := by
          refine congrArg (fun M => (w.branch a) M ((midSwap (Fin d) K (H × B)).symm x).1
            ((midSwap (Fin d) K (H × B)).symm y).1) ?_
          ext u v
          simp [midSwap, MatrixMap.amplify_apply, appendPriv_branch_apply]
          tauto
      _ = 0 := by simp

/-- The intertwiner that prepares the basis state `b₀` of an unused register `B` beside the
private register and keeps the state. -/
def appendIntertwiner (b₀ : B) (τ : Type) (d : ℕ) : QIntertwiner H (H × B) τ τ d where
  map t := (appendPriv b₀).bind fun _ => SubInstrument.pure t
  comm_env K _ α w t := by
    simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
      SubInstrument.pure_bind]
    refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
    rw [bind_branch_apply, bind_unit_branch, bind_branch_apply]
    refine tsum_congr fun a => ?_
    rw [bind_unit_branch, appendPriv_frame_envPlace]
  total t := by
    simp only [appendPriv, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      QIntertwiner.discard_prodAssoc, appendBasis_bind_discardRight_eq]

/-- A step on `Fin d × H` followed by the preparation beside the private register is the
preparation followed by the step placed on `Fin d × (H × B)`. -/
theorem appendPriv_square {β : Type} (b₀ : B) (w : SubInstrument (Fin d × H) (Fin d × H) β) :
    (w.bind fun p => (appendPriv b₀).bind fun _ => SubInstrument.pure p) =
      (appendPriv b₀).bind fun _ => placeLeft H B w := by
  have h := isoOp_bind_relabel (Equiv.prodAssoc (Fin d) H B) (w.frame B) SubInstrument.pure
  rw [SubInstrument.bind_pure] at h
  simp only [appendPriv, placeLeft, SubInstrument.bind_assoc, h, appendBasis_bind_frame_comm]

end Append

/-! ## The real world with an unused register -/

variable {n : ℕ}

/-- The real world with the unused register `B` beside its buffer. -/
def insRealPad (n : ℕ) : QSys (Reg n × Reg n) (Phase n) Event Out (2 ^ n) where
  init := .idle
  initReg := (reg₀ n, reg₀ n)
  step t e := placeLeft (Reg n) (Reg n) (realStep n t e)

/-- The real world is simulated by the real world with the unused register. -/
theorem insReal_step_pad (n : ℕ) :
    QStepSim (insReal n) (insRealPad n) (appendIntertwiner (reg₀ n) (Phase n) (2 ^ n))
      (fun _ => Set.univ) fun _ => 0 := by
  refine QStepSim.of_eq ?_ fun t e => ?_
  · simp only [appendIntertwiner, insReal, insRealPad, appendPriv, appendBasis_pair,
      SubInstrument.bind_assoc]
  · simpa only [appendIntertwiner, insReal, insRealPad, SubInstrument.bind_assoc,
      SubInstrument.pure_bind] using appendPriv_square (reg₀ n) (realStep n t e)

/-! ## Placements -/

section Place

variable {H M : Type} [Fintype H] [Fintype M] {d : ℕ} {α β : Type}

/-- Placing a sequencing on the left factor places its parts. -/
theorem placeLeft_bind (p : SubInstrument (Fin d × H) (Fin d × H) α)
    (k : α → SubInstrument (Fin d × H) (Fin d × H) β) :
    placeLeft H M (p.bind k) = (placeLeft H M p).bind fun a => placeLeft H M (k a) := by
  simp only [placeLeft, SubInstrument.frame_bind, relabel_bind]

/-- Placing `pure` on the left factor is `pure`. -/
theorem placeLeft_pure (a : α) :
    placeLeft H M (SubInstrument.pure a : SubInstrument (Fin d × H) (Fin d × H) α) =
      SubInstrument.pure a := by
  simp only [placeLeft, SubInstrument.frame_pure, relabel_pure]

/-- Placing a sequencing on the right factor places its parts. -/
theorem placeRight_bind (p : SubInstrument (Fin d × M) (Fin d × M) α)
    (k : α → SubInstrument (Fin d × M) (Fin d × M) β) :
    placeRight H M (p.bind k) = (placeRight H M p).bind fun a => placeRight H M (k a) := by
  simp only [placeRight, SubInstrument.frame_bind, relabel_bind]

/-- Placing `pure` on the right factor is `pure`. -/
theorem placeRight_pure (a : α) :
    placeRight H M (SubInstrument.pure a : SubInstrument (Fin d × M) (Fin d × M) α) =
      SubInstrument.pure a := by
  simp only [placeRight, SubInstrument.frame_pure, relabel_pure]

end Place

/-! ## The Bell intertwiner -/

/-- The reset of a register `H` on the right factor is the reset of the private register. -/
theorem frameLeft_resetH_eq_rstPriv {A H : Type} [Fintype A] [DecidableEq A] [Fintype H]
    [DecidableEq H] (h₀ : H) : frameLeft (ReactiveUC.resetH h₀) A = rstPriv h₀ := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  ext x y
  simp [frameLeft_branch, MatrixMap.amplifyLeft_apply, ReactiveUC.resetH, relabel_branch,
    reindexMap_apply, rstPriv_branch_apply]

/-- The reset of the buffer and the simulator register to their initial basis states. -/
abbrev rstQB (n : ℕ) : SubInstrument (Reg n × Reg n) (Reg n × Reg n) Unit :=
  ReactiveUC.resetH (reg₀ n, reg₀ n)

/-- The Bell measurement followed by the trace is the trace. -/
theorem sum_trace_bellProj (X : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) :
    ∑ j : Key n, (bellProj j * X * bellProj j).trace = X.trace := by
  simp only [Matrix.trace_mul_cycle (bellProj _), bellProj_mul_self, ← Matrix.trace_sum,
    ← Finset.sum_mul, sum_bellProj, one_mul]

/-- The Bell measurement of the private register followed by discarding it is discarding it. -/
theorem frameLeft_bellOp_total :
    (frameLeft (bellOp n) (Fin (2 ^ n))).bind (fun _ =>
      (discardRight : SubInstrument (Fin (2 ^ n) × (Reg n × Reg n)) (Fin (2 ^ n))
        (Reg n × Reg n)).bind fun _ => SubInstrument.pure ()) =
      (discardRight : SubInstrument (Fin (2 ^ n) × (Reg n × Reg n)) (Fin (2 ^ n))
        (Reg n × Reg n)).bind fun _ => SubInstrument.pure () := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  rw [bind_branch_apply, tsum_fintype]
  simp only [discardRight_bind_branch, SubInstrument.branch_pure_self, LinearMap.id_apply]
  ext i i'
  simp only [Matrix.sum_apply, MatrixMap.traceRight_apply, frameLeft_branch,
    MatrixMap.amplifyLeft_apply, bellOp_apply]
  simpa only [Matrix.trace, Matrix.diag_apply, submatrix_apply] using
    sum_trace_bellProj (ρ.submatrix (fun x => (i, x)) fun x => (i', x))

/-- The local map of the Bell intertwiner at the simulator phase: in the phase `sent` the Bell
measurement of the buffer and the simulator register, whose outcome is the key; in every phase
the reset of both registers. -/
def measQ (n : ℕ) : IPhase → SubInstrument (Reg n × Reg n) (Reg n × Reg n) (Phase n)
  | .idle => (rstQB n).bind fun _ => SubInstrument.pure .idle
  | .sent => (bellOp n).bind fun j => (rstQB n).bind fun _ => SubInstrument.pure (.sent j)
  | .done => (rstQB n).bind fun _ => SubInstrument.pure .done

/-- The Bell intertwiner from the ideal world behind the EPR simulator to the real world with
the unused register. -/
def bellIntertwiner (n : ℕ) :
    QIntertwiner (Reg n × Reg n) (Reg n × Reg n) (IPhase × IPhase) (Phase n) (2 ^ n) :=
  QIntertwiner.ofLocal (fun c => measQ n c.2) fun c => by
    rcases c with ⟨_, _ | _ | _⟩ <;>
      simp only [measQ, frameLeft_bind, frameLeft_pure, frameLeft_resetH_eq_rstPriv, rstPriv,
        SubInstrument.bind_assoc, SubInstrument.pure_bind, appendBasis_bind_discardRight_eq,
        frameLeft_bellOp_total]

/-- The invariant of the ideal world behind the simulator: the two phases agree. -/
def eprInv (n : ℕ) : IPhase × IPhase → Set (Reg n × Reg n) := fun c => {_x | c.1 = c.2}

/-! ## Entries -/

section Entries

variable {H M : Type} [Fintype H] [Fintype M] {d : ℕ} {α : Type}

/-- Unfolding lemma: the entries of an operation placed on the left factor. -/
theorem placeLeft_branch_apply (w : SubInstrument (Fin d × H) (Fin d × H) α) (a : α)
    (ρ : Matrix (Fin d × (H × M)) (Fin d × (H × M)) ℂ) (x y : Fin d × (H × M)) :
    (placeLeft H M w).branch a ρ x y =
      w.branch a (ρ.submatrix (fun z => (z.1, (z.2, x.2.2))) fun z => (z.1, (z.2, y.2.2)))
        (x.1, x.2.1) (y.1, y.2.1) := rfl

/-- Unfolding lemma: the entries of an operation placed on the right factor. -/
theorem placeRight_branch_apply (s : SubInstrument (Fin d × M) (Fin d × M) α) (a : α)
    (ρ : Matrix (Fin d × (H × M)) (Fin d × (H × M)) ℂ) (x y : Fin d × (H × M)) :
    (placeRight H M s).branch a ρ x y =
      s.branch a (ρ.submatrix (fun z => (z.1, (x.2.1, z.2))) fun z => (z.1, (y.2.1, z.2)))
        (x.1, x.2.2) (y.1, y.2.2) := rfl

/-- Unfolding lemma: the entries of an operation on the right factor of a product. -/
theorem frameLeft_branch_apply {L : Type} [Fintype L] (q : SubInstrument H H α) (a : α)
    (ρ : Matrix (L × H) (L × H) ℂ) (x y : L × H) :
    (frameLeft q L).branch a ρ x y =
      q.branch a (ρ.submatrix (fun z => (x.1, z)) fun z => (y.1, z)) x.2 y.2 := rfl

/-- The entries of a unitary. -/
theorem unitaryOp_branch_apply [DecidableEq H] (U : Matrix H H ℂ) (hU : Uᴴ * U = 1)
    (X : Matrix H H ℂ) (a b : H) :
    (unitaryOp U hU).branch () X a b = ∑ u, ∑ u', U a u * X u u' * star (U b u') := by
  simp only [unitaryOp, DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply,
    Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_comm

/-- The branch of a subinstrument followed by an operation with one outcome that returns the
outcome of the first. -/
theorem bind_unit_pure_branch {A C : Type} [Fintype A] [Fintype C] (s : SubInstrument A C α)
    (r : α → SubInstrument C C Unit) (c : α) (ρ : Matrix A A ℂ) :
    (s.bind fun u => (r u).bind fun _ => SubInstrument.pure u).branch c ρ =
      (r c).branch () (s.branch c ρ) := by
  classical
  rw [bind_branch_apply, tsum_eq_single c fun i hi => by
    rw [bind_unit_branch, SubInstrument.branch_pure_of_ne (Ne.symm hi)]; rfl]
  rw [bind_unit_branch, SubInstrument.branch_pure_self]
  rfl

end Entries

/-- The one-qubit Pauli operators are symmetric up to a sign that cancels in pairs. -/
theorem pauliZ_mul_transpose (a b x y x' y' : Fin 2) :
    pauliZ a b x y * pauliZ a b x' y' = pauliZ a b y x * pauliZ a b y' x' := by
  revert a b x y x' y'
  decide

/-- The Pauli operators on `Fin (2 ^ n)` are symmetric up to a sign that cancels in pairs. -/
theorem pauliFin_mul_transpose (k : Key n) (x y x' y' : Fin (2 ^ n)) :
    pauliFin k x y * pauliFin k x' y' = pauliFin k y x * pauliFin k y' x' := by
  simp only [pauliFin, submatrix_apply, pauliN, piOp_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [pauli_eq_cast]
  exact_mod_cast pauliZ_mul_transpose _ _ _ _ _ _

/-- The trace after a Bell projection on both sides. -/
theorem sum_bellProj_conj_diag (j : Key n) (X : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) :
    ∑ g, (bellProj j * X * bellProj j) g g = ∑ z, ∑ z', bellProj j z z' * X z' z := by
  change (bellProj j * X * bellProj j).trace = _
  rw [Matrix.trace_mul_cycle, bellProj_mul_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- The entries after the swap into the buffer and the EPR pairs. -/
theorem swap_epr_apply
    (ρ : Matrix (Fin (2 ^ n) × (Reg n × Reg n)) (Fin (2 ^ n) × (Reg n × Reg n)) ℂ)
    (x y : Fin (2 ^ n) × (Reg n × Reg n)) :
    ((placeRight (Reg n) (Reg n) (eprOp n)).branch ()
      ((placeLeft (Reg n) (Reg n) (swapOp (Reg n))).branch () ρ)) x y =
      if x.1 = x.2.2 ∧ y.1 = y.2.2 then
        ((2 : ℂ) ^ n)⁻¹ * ∑ g : Reg n × Reg n, ρ (x.2.1, g) (y.2.1, g)
      else 0 := by
  simp [placeRight_branch_apply, eprOp_apply, Matrix.trace, placeLeft_branch_apply, swapOp_apply]

/-- The entries after the reset and the key sampling. -/
theorem rst_key_apply (j : Key n)
    (ρ : Matrix (Fin (2 ^ n) × (Reg n × Reg n)) (Fin (2 ^ n) × (Reg n × Reg n)) ℂ)
    (x y : Fin (2 ^ n) × (Reg n × Reg n)) :
    ((placeLeft (Reg n) (Reg n) (keyOp n)).branch j
      ((rstPriv (reg₀ n, reg₀ n)).branch () ρ)) x y =
      amp n * amp n * if x.2 = (reg₀ n, reg₀ n) ∧ y.2 = (reg₀ n, reg₀ n) then
        ∑ g : Reg n × Reg n, ρ (x.1, g) (y.1, g)
      else 0 := by
  simp only [placeLeft_branch_apply, keyOp_branch_apply, rstPriv_branch_apply, Matrix.smul_apply,
    submatrix_apply, smul_eq_mul]

/-- **The square after `send`.** The swap into the buffer, the EPR pairs and the Bell measurement
of the buffer against the simulator register, followed by the reset, are the reset followed by the
key sampling and the encryption: the Bell measurement teleports the message to the interface
register under the Pauli operator of its outcome. -/
theorem send_teleport (n : ℕ) :
    ((placeLeft (Reg n) (Reg n) (swapOp (Reg n))).bind fun _ =>
      (placeRight (Reg n) (Reg n) (eprOp n)).bind fun _ =>
        (frameLeft (bellOp n) (Fin (2 ^ n))).bind fun j =>
          (frameLeft (rstQB n) (Fin (2 ^ n))).bind fun _ => SubInstrument.pure j) =
    (frameLeft (rstQB n) (Fin (2 ^ n))).bind fun _ =>
      (placeLeft (Reg n) (Reg n) (keyOp n)).bind fun k =>
        (placeLeft (Reg n) (Reg n) (encI k)).bind fun _ => SubInstrument.pure k := by
  refine DSubInstrument.ext <| funext fun j => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_unit_branch, bind_unit_pure_branch, bind_unit_branch,
    bind_unit_pure_branch, frameLeft_resetH_eq_rstPriv]
  ext x y
  rw [rstPriv_branch_apply, placeLeft_branch_apply, frame_unitaryOp_apply]
  simp only [frameLeft_branch_apply, bellOp_apply, submatrix_apply, rst_key_apply,
    sum_bellProj_conj_diag, swap_epr_apply]
  by_cases hc : x.2 = (reg₀ n, reg₀ n) ∧ y.2 = (reg₀ n, reg₀ n)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
    simp only [hc, and_self, ite_true, mul_ite, mul_zero, Fintype.sum_prod_type, ite_and,
      Finset.sum_ite_eq, Finset.mem_univ, star_pauliFin, bellProj, of_apply]
    conv_lhs => enter [2, a']; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    have ht := pauliFin_mul_transpose j a x.1 a' y.1
    simp only [amp, inv_pow]
    linear_combination ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ *
      (∑ u, ∑ v, ρ (a, u, v) (a', u, v)) * ht
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
    simp only [Prod.mk.eta, hc, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]

/-- A Bell projection on both sides, summed over the measured pair. -/
theorem sum_bell_sandwich (j : Key n) (z z' : Reg n × Reg n) (u v r : ℂ) :
    ∑ a, ∑ b, u * (bellProj j (a, b) z * r * bellProj j z' (a, b)) * v =
      u * v * r * bellProj j z' z := by
  have hP : ∑ c : Reg n × Reg n, bellProj j z' c * bellProj j c z = bellProj j z' z := by
    have := congrFun (congrFun (bellProj_mul_self j) z') z
    rwa [Matrix.mul_apply] at this
  rw [← hP, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The square at `deliver`.** The Bell measurement of the interface register against the
simulator register, the Pauli correction of the buffer and the delivery, followed by the reset, are
the Bell measurement of the buffer against the simulator register and the reset, followed by the
decryption under its outcome. -/
theorem deliver_teleport (n : ℕ) :
    ((placeRight (Reg n) (Reg n) (bellOp n)).bind fun j =>
      (placeLeft (Reg n) (Reg n) (errQ j)).bind fun _ =>
        (placeLeft (Reg n) (Reg n) (swapOp (Reg n))).bind fun _ =>
          frameLeft (rstQB n) (Fin (2 ^ n))) =
    (frameLeft (bellOp n) (Fin (2 ^ n))).bind fun j =>
      (frameLeft (rstQB n) (Fin (2 ^ n))).bind fun _ => placeLeft (Reg n) (Reg n) (decI j) := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  rw [matrix_eq_sum_single ρ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [bind_branch_apply, bind_branch_apply, tsum_fintype, tsum_fintype]
  simp only [bind_unit_branch, frameLeft_resetH_eq_rstPriv]
  ext x y
  simp only [Matrix.sum_apply, rstPriv_branch_apply, placeLeft_branch_apply, frame_unitaryOp_apply,
    frameLeft_branch_apply, bellOp_apply, submatrix_apply, swapOp_apply, unitaryOp_branch_apply,
    placeRight_branch_apply, Matrix.mul_apply, single_apply, conjTranspose_apply, star_pauliFin,
    Prod.mk.eta, Prod.swap]
  by_cases hc : x.2 = (reg₀ n, reg₀ n) ∧ y.2 = (reg₀ n, reg₀ n)
  · simp only [hc, and_self, ite_true, Prod.ext_iff, Fintype.sum_prod_type, ite_and, mul_ite,
      mul_zero]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_mul, Finset.mul_sum]
    simp only [sum_bell_sandwich]
    simp only [bellProj, of_apply, star_pauliFin]
    have h4 := pauliFin_four_point x.1 y.1 p.2.1 p'.2.1 p.1 p'.1 p.2.2 p'.2.2
    calc _ = ((2 : ℂ) ^ n)⁻¹ * ρ p p' * ∑ k : Key n, pauliFin k x.1 p.2.1 *
            pauliFin k y.1 p'.2.1 * pauliFin k p.1 p.2.2 * pauliFin k p'.1 p'.2.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ((2 : ℂ) ^ n)⁻¹ * ρ p p' * ∑ k : Key n, pauliFin k p.2.1 p.2.2 *
            pauliFin k p'.2.1 p'.2.2 * pauliFin k x.1 p.1 * pauliFin k y.1 p'.1 := by
          rw [h4]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          linear_combination (((2 : ℂ) ^ n)⁻¹ * ρ p p' * pauliFin k p.2.1 p.2.2 *
            pauliFin k p'.2.1 p'.2.2) * pauliFin_mul_transpose k x.1 p.1 y.1 p'.1
  · simp only [hc, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]

/-- The squares at the reachable states. -/
theorem epr_square (n : ℕ) (a : IPhase) (e : Event) :
    (((eprSim n).attachQ (confIdeal n)).step (a, a) e).bind (fun p =>
      ((bellIntertwiner n).map p.1).bind fun u => SubInstrument.pure (u, p.2)) =
      ((bellIntertwiner n).map (a, a)).bind fun u => (insRealPad n).step u e := by
  cases a <;> cases e <;>
    simp only [QSimQ.attachQ_step, eprSim, confIdeal, simPre, simPost, confStep,
      bellIntertwiner, QIntertwiner.ofLocal, measQ, insRealPad, realStep, placeLeft_bind,
      placeLeft_pure, placeRight_bind, placeRight_pure, frameLeft_bind, frameLeft_pure,
      SubInstrument.bind_assoc, SubInstrument.pure_bind]
  case idle.send =>
    have h := congrArg (fun X => X.bind fun j => SubInstrument.pure (Phase.sent j, Out.sent))
      (send_teleport n)
    simpa only [SubInstrument.bind_assoc, SubInstrument.pure_bind] using h
  case sent.deliver =>
    have h := congrArg
      (fun X => X.bind fun _ => SubInstrument.pure ((Phase.done : Phase n), Out.received))
      (deliver_teleport n)
    simpa only [SubInstrument.bind_assoc, SubInstrument.pure_bind] using h

/-- Sequencing into a continuation that maps every input to `S''` maps any support to `S''`. -/
theorem mapsSupp_bind_univ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {α β : Type}
    {s : SubInstrument A B α} {k : α → SubInstrument B C β} {S : Set A} {S'' : β → Set C}
    (hk : ∀ a, MapsSupp (k a) Set.univ S'') : MapsSupp (s.bind k) S S'' :=
  mapsSupp_bind (S' := fun _ => Set.univ) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) hk

/-- The distance relative to an empty set of basis states is `0`. -/
theorem sidistOn_of_eq_empty {A B : Type} [Fintype A] [Fintype B] {α : Type} {S : Set A}
    (hS : S = ∅) (p q : SubInstrument A B α) : sidistOn S p q = 0 := by
  subst hS
  refine le_antisymm (iSup_le fun r => iSup_le fun ρ => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun hsupp => iSup_le fun ψ => ?_) bot_le
  have hρ : ρ = 0 := by
    ext x y
    by_contra h
    exact (hsupp x y h).1
  subst hρ
  simp [accept, absDiff_self]

/-- **The step judgement of the insecure pad.** The ideal world behind the EPR simulator is
simulated by the real world with the unused register along the Bell intertwiner, with the
invariant that the two phases agree. -/
theorem epr_step (n : ℕ) :
    QStepSim ((eprSim n).attachQ (confIdeal n)) (insRealPad n) (bellIntertwiner n) (eprInv n)
      fun _ => 0 where
  init := by
    simp only [QSimQ.attachQ, eprSim, confIdeal, insRealPad, bellIntertwiner,
      QIntertwiner.ofLocal, measQ, frameLeft_bind, frameLeft_pure, frameLeft_resetH_eq_rstPriv,
      rstPriv, SubInstrument.bind_assoc, appendBasis_bind_discardRight_eq]
  init_mem := rfl
  preserves := by
    rintro ⟨a, b⟩ e
    by_cases hab : a = b
    · subst hab
      cases a <;> cases e <;>
        simp only [QSimQ.attachQ_step, eprSim, confIdeal, simPre, simPost, confStep,
          placeLeft_bind, placeLeft_pure, placeRight_bind, placeRight_pure,
          SubInstrument.bind_assoc, SubInstrument.pure_bind] <;>
        repeat' (first | exact mapsSupp_pure_of fun _ _ => rfl |
          (apply mapsSupp_bind_univ; intro _))
    · intro c M hM x y hxy
      have h0 : M = 0 := by
        ext u v
        by_contra h
        exact hab (hM u v h).1
      simp [h0] at hxy
  step t e := by
    obtain ⟨a, b⟩ := t
    by_cases hab : a = b
    · subst hab
      rw [epr_square]
      simp [sidistOn_self]
    · rw [sidistOn_of_eq_empty (by ext x; simp [eprInv, hab])]
      simp

/-- **The insecure quantum one-time pad through the judgement**: the statement of
`qotpInsecure_realizesSimQ`, from the step judgements `insReal_step_pad` and `epr_step`. -/
theorem qotpInsecure_realizesSimQ_of_stepSim (n : ℕ) :
    QRealizesSimQ (insReal n) (confIdeal n) (eprSim n) 0 := by
  have h := QRealizesSimQ.of_zigzag (QStepSim.refl (insReal n)) (insReal_step_pad n) (epr_step n)
  simpa using h

end CatCrypt.Quantum.QOTPInsecure
