/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.ProtocolAdaptive
public import CatCryptCore.Quantum.QRealizesUpToBad
public import CatCryptCore.Quantum.QRHLReactive

/-!
# The stopped run of the reading challenger against a random function

For a signer without `write`, the flag at the end of the run of an environment with quantum memory
against the reading challenger `signSys`, stopped at a classical flag `bad` on the signer state
(`qFlagQ`), is the average over a uniformly random function `H` of the flag at the end of the
stopped run against the classical challenger `rndSys H` with fresh coins
(`qFlagQ_signSys_eq_sample`). The mass of the flag against the reading challenger is therefore at
most the average of the masses against the classical challengers (`flagMass_qFlagQ_signSys_le`).

The proof follows the one for the view (`qview_signSys_eq_sample`) on the stopped runs on the
register `(Fin d × DB) × K` of an environment with memory `K`. An operation with one outcome that
intertwines the operations of two stopped runs intertwines the runs (`gstop_intertwine`).
Decompression of the database, and dephasing of the database for a signer without `write`,
act on the database alone and so intertwine the operations of the environment
(`frameLeft_frame_envPlace`). From the database of `H`, the decompressed run is the classical run
against `H` with the database inserted (`insReg`, `qFlagQ_rndSys_eq`).

## Main definitions

* `insReg` — discarding the one-point register and preparing a basis state

## Main results

* `gstop_intertwine` — intertwining of stopped runs
* `frameLeft_frame_envPlace`, `insReg_frame_envPlace` — operations on the private register
  intertwine the operations of an environment with memory
* `decompL_frame_qstopQ`, `dephase_frame_qstopQ`, `insReg_frame_qstopQ` — decompression,
  dephasing and insertion of the database of `H` carried through the stopped runs
* `qFlagQ_rndSys_eq` — the stopped run against the classical challenger of `H` as the stopped run
  of the decompressed reading challenger from the database of `H`
* `qFlagQ_signSys_eq_sample` — the stopped run against the reading challenger samples a random
  function
* `flagMass_qFlagQ_signSys_le` — the mass of the flag is at most its average over random functions

## References

* [Zhandry — How to Record Quantum Queries, and Applications to Quantum Indifferentiability,
  CRYPTO 2019]
* [Barbosa, Barthe, Doczkal, Don, Fehr, Grégoire, Huang, Hülsing, Lee, Wu — Fixing and
  Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium, CRYPTO 2023, ePrint
  2023/246], Section 4
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft frame_bind_frameLeft_comm)

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Intertwining of stopped runs -/

section Intertwine

variable {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] {τ ζ E O : Type}

/-- An operation `U` that intertwines `X₁` and `X₂` intertwines them before every continuation. -/
theorem intertwine_bind {α C β : Type} [Fintype C] (U : SubInstrument Y₁ Y₂ Unit)
    {X₁ : SubInstrument Y₁ Y₁ α} {X₂ : SubInstrument Y₂ Y₂ α}
    (h : U.bind (fun _ => X₂) = X₁.bind fun r => U.bind fun _ => SubInstrument.pure r)
    (f : α → SubInstrument Y₂ C β) :
    U.bind (fun _ => X₂.bind f) = X₁.bind fun r => U.bind fun _ => f r := by
  rw [← SubInstrument.bind_assoc, h]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- **Intertwining of stopped runs.** If `U` intertwines the event choices, the steps and the
observations of two stopped runs, it intertwines the stopped runs. -/
theorem gstop_intertwine (U : SubInstrument Y₁ Y₂ Unit)
    (nx₁ : ζ → SubInstrument Y₁ Y₁ (ζ × E)) (nx₂ : ζ → SubInstrument Y₂ Y₂ (ζ × E))
    (st₁ : τ → E → SubInstrument Y₁ Y₁ (τ × O)) (st₂ : τ → E → SubInstrument Y₂ Y₂ (τ × O))
    (ob₁ : ζ → O → SubInstrument Y₁ Y₁ ζ) (ob₂ : ζ → O → SubInstrument Y₂ Y₂ ζ)
    (bad : τ → Bool)
    (hnx : ∀ z, U.bind (fun _ => nx₂ z) =
      (nx₁ z).bind fun r => U.bind fun _ => SubInstrument.pure r)
    (hst : ∀ t e, U.bind (fun _ => st₂ t e) =
      (st₁ t e).bind fun r => U.bind fun _ => SubInstrument.pure r)
    (hob : ∀ z o, U.bind (fun _ => ob₂ z o) =
      (ob₁ z o).bind fun r => U.bind fun _ => SubInstrument.pure r) :
    ∀ (k : ℕ) (c : ζ × τ) {C β : Type} [Fintype C] (g : ζ × τ → SubInstrument Y₂ C β),
      U.bind (fun _ => (gstop nx₂ st₂ ob₂ bad k c).bind g) =
        (gstop nx₁ st₁ ob₁ bad k c).bind fun c' => U.bind fun _ => g c' := by
  intro k
  induction k with
  | zero => intro c C β _ g; simp only [gstop, SubInstrument.pure_bind]
  | succ k ih =>
    intro c C β _ g
    simp only [gstop, SubInstrument.bind_assoc]
    rw [intertwine_bind U (hnx c.1)]
    refine congrArg (SubInstrument.bind _) (funext fun a => ?_)
    rw [intertwine_bind U (hst c.2 a.2)]
    refine congrArg (SubInstrument.bind _) (funext fun p => ?_)
    split
    · simp only [SubInstrument.pure_bind]
    · simp only [SubInstrument.bind_assoc]
      rw [intertwine_bind U (hob a.1 p.2)]
      exact congrArg (SubInstrument.bind _) (funext fun z => ih (z, p.1) g)

omit [Fintype Y₁] in
/-- Framing preserves intertwining. -/
theorem frame_intertwine {A B : Type} [Fintype A] [Fintype B] {α : Type}
    (U : SubInstrument A B Unit) {X : SubInstrument B B α} {X' : SubInstrument A A α}
    (h : U.bind (fun _ => X) = X'.bind fun r => U.bind fun _ => SubInstrument.pure r)
    (W : Type) [Fintype W] :
    (U.frame W).bind (fun _ => X.frame W) =
      (X'.frame W).bind fun r => (U.frame W).bind fun _ => SubInstrument.pure r := by
  have h' := congrArg (fun V => V.frame W) h
  simpa only [SubInstrument.frame_bind, SubInstrument.frame_pure] using h'

end Intertwine

/-! ## Operations on the private register beside an environment with memory -/

section Local

variable {d : ℕ} {DB K : Type} [Fintype DB] [DecidableEq DB] [Fintype K] [DecidableEq K]

omit [DecidableEq DB] [DecidableEq K] in
/-- An operation on the private register, framed by the memory register, is the operation on
the private register beside `Fin d × K`. -/
theorem frameLeft_frame_eq_relabel {γ : Type} (q : SubInstrument DB DB γ) :
    (frameLeft q (Fin d)).frame K =
      relabel (midSwap (Fin d) K DB) (frameLeft q (Fin d × K)) := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  ext x y
  rfl

omit [DecidableEq DB] [DecidableEq K] in
/-- An operation with one outcome on the private register intertwines every operation of an
environment with memory. -/
theorem frameLeft_frame_envPlace {α : Type} (q : SubInstrument DB DB Unit)
    (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    ((frameLeft q (Fin d)).frame K).bind (fun _ => envPlace DB w) =
      (envPlace DB w).bind fun r =>
        ((frameLeft q (Fin d)).frame K).bind fun _ => SubInstrument.pure r := by
  have h := congrArg (relabel (midSwap (Fin d) K DB)) (frame_bind_frameLeft_comm w q)
  simp only [relabel_bind, relabel_pure] at h
  have h' := congrArg (fun X => X.bind fun ab => SubInstrument.pure ab.1) h
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at h'
  rw [envPlace, frameLeft_frame_eq_relabel]
  simpa only [SubInstrument.bind_pure] using h'.symm

variable (DB) in
/-- Discarding the one-point register and preparing the basis state `D` of `DB`. -/
def insReg {A : Type} [Fintype A] [DecidableEq A] (D : DB) :
    SubInstrument (A × Unit) (A × DB) Unit :=
  discardRight.bind fun _ => appendBasis D

omit [DecidableEq K] in
/-- The entries of the insertion of a basis state, framed by the memory register. -/
theorem insReg_frame_branch_apply {A : Type} [Fintype A] [DecidableEq A] (D : DB)
    (ρ : Matrix ((A × Unit) × K) ((A × Unit) × K) ℂ) (x y : (A × DB) × K) :
    ((insReg DB (A := A) D).frame K).branch () ρ x y =
      if x.1.2 = D ∧ y.1.2 = D then ρ ((x.1.1, ()), x.2) ((y.1.1, ()), y.2) else 0 := by
  rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, insReg, bind_unit_branch_apply,
    appendBasis_branch_apply, discardRight_branch_apply]
  rfl

omit [DecidableEq K] in
/-- The insertion of a basis state of the private register intertwines every operation of an
environment with memory. -/
theorem insReg_frame_envPlace {α : Type} (D : DB) (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    ((insReg DB (A := Fin d) D).frame K).bind (fun _ => envPlace DB w) =
      (envPlace Unit w).bind fun r =>
        ((insReg DB (A := Fin d) D).frame K).bind fun _ => SubInstrument.pure r := by
  have key : ∀ x (ρ : Matrix ((Fin d × Unit) × K) ((Fin d × Unit) × K) ℂ),
      (envPlace DB w).branch x (((insReg DB (A := Fin d) D).frame K).branch () ρ) =
        ((insReg DB (A := Fin d) D).frame K).branch () ((envPlace Unit w).branch x ρ) := by
    intro x ρ
    ext p q
    rw [insReg_frame_branch_apply]
    generalize hM : ((insReg DB (A := Fin d) D).frame K).branch () ρ = M
    simp only [envPlace, relabel_branch, reindexMap_apply, DSubInstrument.branch_frame_apply,
      MatrixMap.amplify_apply, submatrix_apply]
    split_ifs with h
    · refine congrArg (fun M' => (w.branch x) M' (p.1.1, p.2) (q.1.1, q.2)) ?_
      ext u v
      simp only [submatrix_apply, ← hM, insReg_frame_branch_apply]
      simp [midSwap, h]
    · rw [show (M.submatrix _ _).submatrix _ _ = 0 from ?_, map_zero]
      · rfl
      ext u v
      simp only [submatrix_apply, ← hM, insReg_frame_branch_apply]
      simp [midSwap]
      grind
  have gen : ∀ {C β : Type} [Fintype C] (f : α → SubInstrument ((Fin d × DB) × K) C β),
      ((insReg DB (A := Fin d) D).frame K).bind (fun _ => (envPlace DB w).bind f) =
        (envPlace Unit w).bind fun r => ((insReg DB (A := Fin d) D).frame K).bind fun _ => f r := by
    intro C β _ f
    refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
    rw [bind_unit_branch_apply, SubInstrument.bind, DSubInstrument.branch_bind_apply,
      SubInstrument.bind, DSubInstrument.branch_bind_apply]
    refine tsum_congr fun x => ?_
    rw [key, bind_unit_branch_apply]
  simpa only [SubInstrument.bind_pure] using gen SubInstrument.pure

/-- Discarding the one-point register before a relabelled subinstrument is discarding it after
the subinstrument. -/
theorem discardRight_unit_relabel {A C α β : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (X : SubInstrument (A × Unit) (A × Unit) α) (f : α → SubInstrument A C β) :
    (discardRight : SubInstrument (A × Unit) A Unit).bind
        (fun _ => (relabel (Equiv.prodPUnit A) X).bind f) =
      X.bind fun r => (discardRight : SubInstrument (A × Unit) A Unit).bind fun _ => f r := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch_apply, SubInstrument.bind, DSubInstrument.branch_bind_apply,
    SubInstrument.bind, DSubInstrument.branch_bind_apply]
  refine tsum_congr fun x => ?_
  rw [bind_unit_branch_apply, relabel_branch]
  congr 1
  ext u v
  rw [reindexMap_apply, discardRight_branch_apply, discardRight_branch_apply]
  rfl

end Local

/-! ## Stopped runs of the reading challenger -/

section Stopped

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω K : Type} [Fintype Ω] [Fintype K] [DecidableEq K]

/-- A step of the reading challenger is the step of the decompressed reading challenger
conjugated by decompression. -/
theorem signSys_step_decConj (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) (s : σ)
    (e : QROMEvent c) :
    DecConj ((purSignSys (w := w) s₀ sig).step s e) ((signSys (w := w) s₀ sig).step s e) := by
  rcases e with _ | y
  · exact DecConj.bind query_decConj fun _ => decConj_pure _
  · exact DecConj.bind (execP_decConj _) fun _ => decConj_pure _

/-- For a signer without `write`, a step of the decompressed reading challenger commutes with
dephasing the database. -/
theorem purSignSys_step_dephComm (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (s : σ) (e : QROMEvent c) :
    DephComm (Fin (m * n * w)) _ ((purSignSys (w := w) s₀ sig).step s e) := by
  rcases e with _ | y
  · exact DephComm.bind stdQuery_dephComm fun _ => DephComm.pure _
  · exact DephComm.bind (execP_dephComm _ (hro _ _)) fun _ => DephComm.pure _

omit [DecidableEq K] in
/-- Decompression of the database carries the stopped run against the reading challenger to the
stopped run against the decompressed reading challenger. -/
theorem decompL_frame_qstopQ (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (bad : σ → Bool) (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ) {C β : Type} [Fintype C]
      (g : ζ × σ → SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C β),
      ((decompL m n w).frame K).bind (fun _ => (qstopQ (signSys s₀ sig) bad Z k q).bind g) =
        (qstopQ (purSignSys s₀ sig) bad Z k q).bind fun q' =>
          ((decompL m n w).frame K).bind fun _ => g q' := by
  refine gstop_intertwine _ _ _ _ _ _ _ bad (fun _ => frameLeft_frame_envPlace _ _)
    (fun t e => frame_intertwine _ ?_ K) (fun _ _ => frameLeft_frame_envPlace _ _)
  have h := signSys_step_decConj (w := w) s₀ sig t e
  unfold DecConj at h
  rw [h, decompL_bind_decompL]

omit [DecidableEq K] in
/-- For a signer without `write`, dephasing the database commutes with the stopped run against
the decompressed reading challenger. -/
theorem dephase_frame_qstopQ (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ) {C β : Type} [Fintype C]
      (g : ζ × σ → SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C β),
      ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind
          (fun _ => (qstopQ (purSignSys s₀ sig) bad Z k q).bind g) =
        (qstopQ (purSignSys s₀ sig) bad Z k q).bind fun q' =>
          ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind fun _ =>
            g q' :=
  gstop_intertwine _ _ _ _ _ _ _ bad (fun _ => frameLeft_frame_envPlace _ _)
    (fun t e => frame_intertwine _ (purSignSys_step_dephComm s₀ sig hro t e) K)
    (fun _ _ => frameLeft_frame_envPlace _ _)

/-- For a signer without `write`, a step of the decompressed reading challenger after inserting
the database of `H` is the step of the classical challenger of `H` before it. -/
theorem insReg_purSignSys_step (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (t : σ) (e : QROMEvent c) :
    (insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).bind
        (fun _ => (purSignSys (w := w) s₀ sig).step t e) =
      ((rndSys (w := w) H s₀ sig).step t e).bind fun r =>
        (insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).bind fun _ =>
          SubInstrument.pure r := by
  unfold insReg
  rw [SubInstrument.bind_assoc]
  simp only [purSignSys_step_sim s₀ sig hro H t e, discardRight_unit_relabel,
    SubInstrument.bind_assoc]

omit [DecidableEq K] in
/-- For a signer without `write`, inserting the database of `H` carries the stopped run against
the decompressed reading challenger to the stopped run against the classical challenger of
`H`. -/
theorem insReg_frame_qstopQ (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ) {C β : Type} [Fintype C]
      (g : ζ × σ → SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C β),
      ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).frame K).bind
          (fun _ => (qstopQ (purSignSys s₀ sig) bad Z k q).bind g) =
        (qstopQ (rndSys H s₀ sig) bad Z k q).bind fun q' =>
          ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).frame K).bind
            fun _ => g q' :=
  gstop_intertwine _ _ _ _ _ _ _ bad (fun _ => insReg_frame_envPlace _ _)
    (fun t e => frame_intertwine _ (insReg_purSignSys_step s₀ sig hro H t e) K)
    (fun _ _ => insReg_frame_envPlace _ _)

omit [NeZero n] in
/-- Inserting a basis state of the private register before the final discards changes nothing. -/
theorem insReg_frame_discards (D : Fin ((n + 1) ^ m)) (b : Bool) :
    ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) D).frame K).bind
        (fun _ => (discardRight : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K)
            (Fin (m * n * w) × Fin ((n + 1) ^ m)) K).bind fun _ =>
          (discardRight : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
            (Fin (m * n * w)) _).bind fun _ =>
            (SubInstrument.pure b : CPComp (m * n * w) Bool)) =
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure b := by
  rw [frame_bind_discardRight]
  unfold insReg
  simp only [SubInstrument.bind_assoc, appendBasis_bind_discardRight]

/-- Decompressing the database before the final discards changes nothing. -/
theorem decompL_frame_discards (b : Bool) :
    ((decompL m n w).frame K).bind
        (fun _ => (discardRight : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K)
            (Fin (m * n * w) × Fin ((n + 1) ^ m)) K).bind fun _ =>
          (discardRight : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
            (Fin (m * n * w)) _).bind fun _ =>
            (SubInstrument.pure b : CPComp (m * n * w) Bool)) =
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure b := by
  rw [frame_bind_discardRight, decompL_bind_discardRight]

omit [NeZero n] in
/-- Dephasing the database before the final discards changes nothing. -/
theorem dephase_frame_discards (b : Bool) :
    ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind
        (fun _ => (discardRight : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K)
            (Fin (m * n * w) × Fin ((n + 1) ^ m)) K).bind fun _ =>
          (discardRight : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
            (Fin (m * n * w)) _).bind fun _ =>
            (SubInstrument.pure b : CPComp (m * n * w) Bool)) =
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure b := by
  rw [frame_bind_discardRight, dephase_bind_discardRight]

omit [NeZero n] in
/-- Preparing the one-point register and the memory and inserting the basis state `D` is
preparing `D` and the memory. -/
theorem appendBasis_insReg_frame {C β : Type} [Fintype C] (D : Fin ((n + 1) ^ m)) (k₀ : K)
    (X : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C β) :
    (appendBasis ()).bind (fun _ => (appendBasis k₀).bind fun _ =>
      ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) D).frame K).bind fun _ => X) =
      (appendBasis D).bind fun _ => (appendBasis k₀).bind fun _ => X := by
  rw [appendBasis_bind_frame_comm]
  unfold insReg
  simp only [SubInstrument.bind_assoc, appendBasis_bind_discardRight]

/-- For a signer without `write`, the flag at the end of the stopped run against the classical
challenger of `H` is the flag at the end of the stopped run against the decompressed reading
challenger from the database of `H`. -/
theorem qFlagQ_rndSys_eq (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qFlagQ (rndSys (w := w) H s₀ sig) bad Z =
      (appendBasis (dbOf m n H)).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
        (qstopQ (purSignSys (w := w) s₀ sig) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
          discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure (bad q.2) := by
  rw [← appendBasis_insReg_frame, insReg_frame_qstopQ s₀ sig hro H bad Z]
  simp only [insReg_frame_discards]
  rfl

/-- **The reading challenger samples a random function, for stopped runs.** For a signer without
`write`, the flag at the end of the run of an environment with memory against the reading
challenger, stopped at the flag `bad` of the signer state, is the flag at the end of the stopped
run against the classical challenger of a uniformly random function with fresh coins. -/
theorem qFlagQ_signSys_eq_sample (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qFlagQ (signSys (w := w) s₀ sig) bad Z =
      (CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind fun H =>
        qFlagQ (rndSys (w := w) H s₀ sig) bad Z := by
  simp only [qFlagQ_rndSys_eq s₀ sig hro _ bad Z]
  calc qFlagQ (signSys (w := w) s₀ sig) bad Z
      = (appendBasis (dbEmptyIdx m n)).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (signSys (w := w) s₀ sig) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
            discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (bad q.2) : CPComp (m * n * w) Bool) := rfl
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ => ((decompL m n w).frame K).bind fun _ =>
          (qstopQ (signSys (w := w) s₀ sig) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
            discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (bad q.2) : CPComp (m * n * w) Bool) := by
        rw [appendBasis_bind_frame, decompL_bind_decompL]
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (purSignSys (w := w) s₀ sig) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
            discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (bad q.2) : CPComp (m * n * w) Bool) := by
        rw [decompL_frame_qstopQ]
        simp only [decompL_frame_discards]
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ =>
          ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind fun _ =>
          (qstopQ (purSignSys (w := w) s₀ sig) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
            discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (bad q.2) : CPComp (m * n * w) Bool) := by
        rw [dephase_frame_qstopQ s₀ sig hro]
        simp only [dephase_frame_discards]
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          discardRight.bind fun r => (appendBasis r).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (purSignSys (w := w) s₀ sig) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
            discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (bad q.2) : CPComp (m * n * w) Bool) := by
        rw [appendBasis_bind_frame, frameLeft_dephase_eq]
        simp only [SubInstrument.bind_assoc]
    _ = _ := appendBasis_decompL_discardRight _

/-- For a signer without `write`, the mass of the flag at the end of the stopped run against the
reading challenger is at most its average over uniform functions `H` against the classical
challenger of `H`. -/
theorem flagMass_qFlagQ_signSys_le (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    flagMass (qFlagQ (signSys (w := w) s₀ sig) bad Z) ≤
      ∑ H : Fin m → Fin n,
        ((n : ℝ≥0∞) ^ m)⁻¹ * flagMass (qFlagQ (rndSys (w := w) H s₀ sig) bad Z) := by
  refine flagMass_le _ fun r ρ hρ htr => ?_
  have hb : ((qFlagQ (signSys (w := w) s₀ sig) bad Z).frame (Fin r)).branch true ρ =
      ∑ H : Fin m → Fin n, (((((n : ℝ≥0∞) ^ m)⁻¹).toReal : ℝ) : ℂ) •
        ((qFlagQ (rndSys (w := w) H s₀ sig) bad Z).frame (Fin r)).branch true ρ := by
    rw [qFlagQ_signSys_eq_sample s₀ sig hro, SubInstrument.frame_bind, bind_branch_apply,
      tsum_fintype]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hs : ((CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).frame (Fin r)).branch H ρ =
        (((((n : ℝ≥0∞) ^ m)⁻¹).toReal : ℝ) : ℂ) • ρ := by
      ext p q
      rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, sample_branch_apply]
      simp [Prob.SDistr.uniform_apply_some]
    rw [hs, map_smul]
  rw [hb, Matrix.trace_sum, Complex.re_sum]
  refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) _ _).trans ?_
  refine Finset.sum_le_sum fun H _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simp [NeZero.ne n])]
  gcongr
  exact ofReal_le_flagMass _ r hρ htr

end Stopped

end CatCrypt.Quantum.QROM
