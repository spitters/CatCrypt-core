/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FiatShamir
public import CatCryptCore.Quantum.QROM.FiatShamirSigma
public import CatCryptCore.Quantum.QROM.SigGame
public import CatCryptCore.Quantum.QROM.FSAborts
public import CatCryptCore.Quantum.QROM.QOwcpaAuxMeasured
public import CatCryptCore.Quantum.QROM.PreChainU
public import CatCryptCore.ForMathlib.ENNRealAverage
public import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Fiat–Shamir with explanations in the quantum random-oracle model

The Fiat–Shamir step of Aardal, Basso, Riepel, *The Algebraic Isogeny Model*
(EUROCRYPT 2026), Lemma C.3 with Theorem 5.10, and the chain from signing queries to the
extractor for Fiat–Shamir with aborts with `|Msg| · T` hints. The Fiat–Shamir step
concerns a Σ-protocol without unique responses whose prover fixes, with each random-oracle
query, an explanation of the queried commitment. One accepted transcript with a valid
explanation gives a witness unless the challenge is the one bad challenge determined by the
commitment and the explanation. The extraction is straight-line, so the bound is linear in
the advantage.

## Main definitions

* `SigmaQExpl`: a Σ-protocol on the register `Fin (m * n * w)` with an explanation read from
  the work register per query slot, the bad challenge `bad` and the extractor `ext`.
* `explQV`: its verifier.
* `SigmaQExpl.withDefault`, `SigmaQExpl.withDefault_inv_eq_false`: the protocol with a
  default explanation per statement, and the absence of failing explanations at a point the
  default explains.
* `IsAlgebraicAt`, `IsAlgebraic`: the prover leaves the explanation of a slot unchanged after
  the slot, and the state at a slot carries a valid explanation of the point of the slot.
* `explTranscript`, `explEv`: the interactive game of `fsInteractive` with the final
  register measured in the computational basis, and the probability of an event of its
  transcript.
* `explExtractor`: the reduction to the relation, a `QRelAdv`.
* `MRAlgebraicAt`: an algebraic multi-round adversary.

## Main results

* `prTrue_fsInteractive_eq_explEv`, `explEv_invalid_eq_zero`, `explEv_bad_le_inv`,
  `explEv_le_add_add`: the hops of the interactive game, the absence of invalid explanations, the
  bad challenge and the union bound.
* `prTrue_fsInteractive_le_explEv`: the interactive game accepts with probability at most the
  success probability of the extractor plus `1/n`.
* `fiatShamir_expl_at`, `fiatShamir_expl_qrom`: the Fiat–Shamir success probability is at most
  `(2q + 1)² (relAdvantage + 1/n)`.
* `relAdvantage_le_mapWit`: a witness map that sends solutions to solutions transfers the
  advantage.
* `fsG2_le_fsG3h_add`, `fsG3h_eq_qNMAProgAdvantage`, `fsAborts_qcma_to_nma_hint_at`: the step
  from signing queries to none for `FSAborts` with the signing oracle answered from
  `|Msg| T κ` hints, the hint-HVZK advantage `hintTabZKAdvantage` of the table distinguisher
  `fsProgWin` in place of zero HVZK distance (Aardal, Basso, Riepel, Theorem C.1).
* `prNMA_eq_sum_prOutAt`, `prNMA_le_expl`, `fsAborts_qcma_expl_hint_at`: the no-message forger
  in the shape of `fiatShamir_expl_at`, and the chain from signing queries to the extractor,
  under a protocol with explanations for the moved forger and algebraic moved forgers.
* `moveBase`, `movedWork`, `moveAcc_eq`: the register of the moved forger and its work register.
* `MRAlgebraicAt.mrhFixed`, `isAlgebraicAt_toQAdv`, `isAlgebraic_fsNMAh`: the flattening of an
  algebraic multi-round signing adversary is algebraic, and so is its moved no-message forger.

The prefix unitaries `preChainU`, the readings `liftEx` and `CommExpl`, `mergeChain_prop` and
`prTrue_preChain_toQAdv` come from `CatCryptCore.Quantum.QROM.PreChainU`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct

noncomputable section

namespace CatCrypt.Quantum.QROM

section ExplTrace

variable {d : ℕ}

/-- A classification measurement followed by a Boolean relabelling has, at the outcome
`true`, the trace against the diagonal projector of the relabelled classification. -/
theorem trace_clsMeas_qpure_true {α : Type} [Fintype α] [DecidableEq α] (cls : Fin d → α)
    (f : α → Bool) (σ : Matrix (Fin d) (Fin d) ℂ) :
    ((QComp.qbind (Measurement.projectiveMeasure (clsMeas cls)) fun a =>
        QComp.qpure (f a)).branch true σ).trace = (diagB (fun k => f (cls k)) * σ).trace := by
  rw [qbind_branch_apply, tsum_fintype, Matrix.trace_sum]
  simp only [qpure_branch_apply, clsMeas_branch, apply_ite Matrix.trace, Matrix.trace_zero,
    trace_diagB_conj, trace_diagB_mul]
  have key : ∀ s : Fin d → ℂ,
      (∑ x, if true = f x then ∑ k, if decide (cls k = x) = true then s k else 0 else 0) =
        ∑ k, if f (cls k) = true then s k else 0 := by
    intro s
    have h : ∀ x, (if true = f x then ∑ k, if decide (cls k = x) = true then s k else 0 else 0) =
        ∑ k, if true = f x then (if decide (cls k = x) = true then s k else 0) else 0 := fun x => by
      split_ifs <;> simp
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : f (cls k) = true
    · have hk' : true = f (cls k) := hk.symm
      simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single (cls k)]
      · simp [hk']
      · intro x _ hx
        simp [hx.symm]
      · simp
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : cls k = x
      · subst h1
        simp [Ne.symm hk]
      · simp [h1]
  exact key (fun k => σ k k)

/-- Binds whose continuations have equal traces have equal traces. -/
theorem trace_qbind_congr {α β : Type} [Finite α] (I : QComp d α) (f g : α → QComp d β)
    (b : β) (h : ∀ a σ, ((f a).branch b σ).trace = ((g a).branch b σ).trace)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((QComp.qbind I f).branch b ρ).trace = ((QComp.qbind I g).branch b ρ).trace := by
  have := Fintype.ofFinite α
  simp only [qbind_branch_apply, tsum_fintype, Matrix.trace_sum, h]

/-- Binds whose continuations have ordered real traces on positive states have ordered real
traces. -/
theorem trace_re_qbind_mono {α β : Type} [Finite α] (I : QComp d α) (f g : α → QComp d β)
    (b : β) (h : ∀ a σ, σ.PosSemidef → ((f a).branch b σ).trace.re ≤ ((g a).branch b σ).trace.re)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    ((QComp.qbind I f).branch b ρ).trace.re ≤ ((QComp.qbind I g).branch b ρ).trace.re := by
  have := Fintype.ofFinite α
  rw [trace_re_qbind_branch, trace_re_qbind_branch]
  exact Finset.sum_le_sum fun a _ => h a _ (I.branch_psd a ρ hρ)

/-- The trace of a bind after a uniform draw is the average of the traces. -/
theorem trace_qbind_uniformQ {α β : Type} [Fintype α] [Nonempty α] (f : α → QComp d β) (b : β)
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    ((QComp.qbind (uniformQ α) f).branch b σ).trace =
      (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a, ((f a).branch b σ).trace := by
  simp only [qbind_branch_apply, tsum_fintype, uniformQ_branch_apply, map_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]

/-- A uniform draw whose outcome is not used leaves the trace unchanged. -/
theorem trace_qbind_uniformQ_const {α β : Type} [Fintype α] [Nonempty α] (P : QComp d β)
    (b : β) (σ : Matrix (Fin d) (Fin d) ℂ) :
    ((QComp.qbind (uniformQ α) fun _ => P).branch b σ).trace = (P.branch b σ).trace := by
  rw [trace_qbind_uniformQ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_all

/-- Conjugation by a unitary commuting with `D` keeps the trace against `D`. -/
theorem trace_mul_unitary_conj (D σ : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (h : Commute (U : Matrix (Fin d) (Fin d) ℂ) D) :
    (D * ((U : Matrix (Fin d) (Fin d) ℂ) * σ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)).trace =
      (D * σ).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc (D * σ),
    show (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2,
    Matrix.mul_one]

/-- The diagonal projector of a function of a classification is the sum of the projectors of
the classes on which the function holds. -/
theorem diagB_comp_eq_sum {α : Type} [Fintype α] [DecidableEq α] (cls : Fin d → α)
    (g : α → Bool) :
    diagB (fun k => g (cls k)) = ∑ a ∈ Finset.univ.filter (fun a => g a = true),
      diagB (fun k => decide (cls k = a)) := by
  ext i j
  simp only [diagB, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, Finset.sum_ite_eq]

/-- Comparison of the real traces against two diagonal projectors, for a positive matrix
whose diagonal vanishes where the first projector selects and the second does not. -/
theorem trace_diagB_mul_re_le (f g : Fin d → Bool) (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.PosSemidef) (h : ∀ k, f k = true → g k = false → M k k = 0) :
    (diagB f * M).trace.re ≤ (diagB g * M).trace.re := by
  rw [trace_diagB_mul, trace_diagB_mul, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ (M k k).re := (Complex.nonneg_iff.mp hM.diag_nonneg).1
  cases hf : f k <;> cases hg : g k <;> simp_all

/-- `chainU` commutes with a matrix that commutes with the oracle and with every unitary. -/
theorem chainU_commute (D : Matrix (Fin d) (Fin d) ℂ) (g : Matrix.unitaryGroup (Fin d) ℂ)
    (hg : Commute (g : Matrix (Fin d) (Fin d) ℂ) D) :
    ∀ (q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ i, Commute (U i : Matrix (Fin d) (Fin d) ℂ) D) →
        Commute (chainU g q U : Matrix (Fin d) (Fin d) ℂ) D
  | 0, U, hU => hU 0
  | q + 1, U, hU => by
    simp only [chainU, Submonoid.coe_mul]
    exact ((chainU_commute D g hg q (Fin.tail U) fun i => hU i.succ).mul_left hg).mul_left (hU 0)

/-- `sufU` commutes with a matrix that commutes with both oracles and with the unitaries after
the slot. -/
theorem sufU_commute (D : Matrix (Fin d) (Fin d) ℂ) (g r : Matrix.unitaryGroup (Fin d) ℂ)
    (hg : Commute (g : Matrix (Fin d) (Fin d) ℂ) D)
    (hr : Commute (r : Matrix (Fin d) (Fin d) ℂ) D) :
    ∀ (j q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ i : Fin (q + 1), j < (i : ℕ) → Commute (U i : Matrix (Fin d) (Fin d) ℂ) D) →
        Commute (sufU g r j q U : Matrix (Fin d) (Fin d) ℂ) D
  | 0, 0, _, _ => by simp only [sufU, OneMemClass.coe_one]; exact Commute.one_left D
  | 0, q + 1, U, hU => by
    simp only [sufU, Submonoid.coe_mul]
    exact (chainU_commute D g hg q (Fin.tail U) fun i => hU i.succ (Nat.succ_pos _)).mul_left hr
  | _ + 1, 0, _, _ => by simp only [sufU, OneMemClass.coe_one]; exact Commute.one_left D
  | j + 1, q + 1, U, hU =>
    sufU_commute D g r hg hr j q (Fin.tail U) fun i hi =>
      hU i.succ (by simp only [Fin.val_succ]; omega)

end ExplTrace

section ExplReg

variable {m n w : ℕ}

/-- A diagonal projector of a function of the work register is the identity on the query
register tensored with a diagonal projector. -/
theorem diagB_wPart_eq_kronecker (f : Fin w → Bool) :
    diagB (fun k : Fin (m * n * w) => f (wPart k)) =
      (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) ⊗ₖ diagB f := by
  ext i j
  rw [TensorProduct.kronecker_apply]
  simp only [diagB, wPart, Matrix.diagonal_apply, Matrix.one_apply]
  obtain ⟨⟨x, z⟩, rfl⟩ := (finProdEquiv (m * n) w).surjective i
  obtain ⟨⟨x', z'⟩, rfl⟩ := (finProdEquiv (m * n) w).surjective j
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hz : z = z' <;> grind

/-- The oracle commutes with a diagonal projector of a function of the work register. -/
theorem oracleU_commute_diagB_wPart [NeZero n] (H : Fin m → Fin n) (f : Fin w → Bool) :
    Commute (oracleU m n w H : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
      (diagB fun k : Fin (m * n * w) => f (wPart k)) := by
  rw [oracleU_val, diagB_wPart_eq_kronecker]
  change _ * _ = _ * _
  rw [kronecker_mul_kronecker, kronecker_mul_kronecker]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- The diagonal entries of a branch of the commitment measurement. -/
theorem measX_branch_diag (x : Fin m) (σ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (k : Fin (m * n * w)) :
    (measX m n w).branch x σ k k = if xPart m n w k = x then σ k k else 0 := by
  rw [measX_branch, projS_singleton_eq_diagB, diagB_conjTranspose]
  simp only [diagB, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp_all

/-- The commitment measurement keeps the trace against a diagonal projector. -/
theorem sum_trace_diagB_measX (g : Fin (m * n * w) → Bool)
    (σ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    ∑ x, (diagB g * (measX m n w).branch x σ).trace = (diagB g * σ).trace := by
  simp only [trace_diagB_mul, measX_branch_diag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

end ExplReg

section Expl

variable {Stmt Wit : Type} {rel : Stmt → Wit → Prop} {Resp Expl : Type} {m n w q : ℕ}

/-- A Σ-protocol for `rel` on the register `Fin (m * n * w)` with explanations. The basis
state `k` encodes the response `resp k`, read from the whole register, and the work register
value `u` encodes, for the query slot `j`, the explanation `expl j u` of the commitment queried
at that slot (the slot `q` is the final output). An
accepted transcript with a valid explanation gives a witness through `ext` unless its
challenge is `bad st x e`. Responses need not be unique. -/
structure SigmaQExpl (Stmt Wit : Type) (rel : Stmt → Wit → Prop) (Resp Expl : Type)
    (m n w : ℕ) where
  /-- The response encoded by the basis state. -/
  resp : Fin (m * n * w) → Resp
  /-- The explanation of the slot `j` encoded by the work register. -/
  expl : ℕ → Fin w → Expl
  /-- The verifier's test of a transcript for a statement. -/
  verify : Stmt → Fin m → Fin n → Resp → Bool
  /-- The explanation is valid for the commitment. -/
  explains : Stmt → Fin m → Expl → Bool
  /-- The one challenge at which extraction may fail. -/
  bad : Stmt → Fin m → Expl → Option (Fin n)
  /-- The extractor on one transcript and an explanation of its commitment. -/
  ext : Stmt → Fin m → Expl → Fin n → Resp → Wit
  /-- Soundness of the extractor outside the bad challenge. -/
  ext_sound : ∀ st x θ z e, verify st x θ z = true → explains st x e = true →
    bad st x e ≠ some θ → rel st (ext st x e θ z)

variable (S : SigmaQExpl Stmt Wit rel Resp Expl m n w)

/-- The protocol `S` with the default explanation `e0 st` at every statement `st`: an
explanation is valid when it or `e0 st` explains the commitment under `S`, and the bad
challenge and the extractor are those of `S` at the explanation if it is valid and at `e0 st`
otherwise. Responses, explanations of the work register and the verifier are those of `S`. -/
def SigmaQExpl.withDefault (e0 : Stmt → Expl) : SigmaQExpl Stmt Wit rel Resp Expl m n w where
  resp := S.resp
  expl := S.expl
  verify := S.verify
  explains st x e := S.explains st x e || S.explains st x (e0 st)
  bad st x e := if S.explains st x e then S.bad st x e else S.bad st x (e0 st)
  ext st x e := if S.explains st x e then S.ext st x e else S.ext st x (e0 st)
  ext_sound st x θ z e hv he hb := by
    by_cases h : S.explains st x e = true
    · simp only [h, ite_true] at hb ⊢
      exact S.ext_sound st x θ z e hv h hb
    · have h0 : S.explains st x (e0 st) = true := by
        simp_all
      simp only [h, ite_false, Bool.false_eq_true] at hb ⊢
      exact S.ext_sound st x θ z (e0 st) hv h0 hb

variable [Fintype Resp] [DecidableEq Resp] [Fintype Expl] [DecidableEq Expl] [NeZero n]

/-- The verifier of the statement `st`: `V(x, θ)` projects onto the basis states whose
response is accepted. -/
def explQV (st : Stmt) : QVerifier m n w :=
  QVerifier.ofPred fun x θ k => S.verify st x θ (S.resp k)

/-- A transcript of the interactive game: commitment, challenge, explanation, response. -/
abbrev ExplTr (m n : ℕ) (Expl Resp : Type) : Type := Fin m × Fin n × Expl × Resp

/-- The transcript is accepted. -/
def SigmaQExpl.evAcc (st : Stmt) (τ : ExplTr m n Expl Resp) : Bool :=
  S.verify st τ.1 τ.2.1 τ.2.2.2

open Classical in
/-- The commitment `x` has an accepted transcript for some challenge and response. -/
def SigmaQExpl.live (st : Stmt) (x : Fin m) : Bool :=
  decide (∃ θ z, S.verify st x θ z = true)

omit [DecidableEq Resp] [Fintype Expl] [DecidableEq Expl] [NeZero n] in
/-- **Default point.** If the default explanation `e0 st` explains the commitment `x` whenever
`x` has an accepted transcript, then no explanation fails the test of `withDefault` at `x`.
At `x = 0` this is the hypothesis the dummy point of a moved or routed prover needs. -/
theorem SigmaQExpl.withDefault_inv_eq_false (e0 : Stmt → Expl) (st : Stmt) (x : Fin m)
    (h : S.live st x = true → S.explains st x (e0 st) = true) (e : Expl) :
    ((S.withDefault e0).live st x && !(S.withDefault e0).explains st x e) = false := by
  have hl : (S.withDefault e0).live st x = S.live st x := rfl
  rw [hl]
  cases hx : S.live st x
  · rfl
  · simp [SigmaQExpl.withDefault, h hx]

/-- The commitment of the transcript has an accepted transcript and its explanation is not
valid. -/
def SigmaQExpl.evInvalid (st : Stmt) (τ : ExplTr m n Expl Resp) : Bool :=
  S.live st τ.1 && !S.explains st τ.1 τ.2.2.1

/-- The challenge of the transcript is the bad challenge of its commitment and explanation. -/
def SigmaQExpl.evBad (st : Stmt) (τ : ExplTr m n Expl Resp) : Bool :=
  decide (S.bad st τ.1 τ.2.2.1 = some τ.2.1)

open Classical in
/-- The extractor's output on the transcript is a witness. -/
def SigmaQExpl.evRel (st : Stmt) (τ : ExplTr m n Expl Resp) : Bool :=
  decide (rel st (S.ext st τ.1 τ.2.2.1 τ.2.1 τ.2.2.2))

/-- **Algebraic prover at an explanation reading** (quantum algebraic isogeny model,
[ABR26] Remark 3.1). The register `Fin w` holds, for each slot `j`, the explanation `ex j`
of the commitment queried at that slot (the slot `q` is the final output). The unitaries
after the slot `j` commute with the reading of `ex j`, so the explanation is fixed at the
query; and for every oracle the state at the slot `j` has no weight on a basis state `k` whose
point `pt j k` and explanation `e` satisfy the failure test `inv (pt j k) e`. The point of a
basis state is its query point at a query slot and its output point at the final slot. -/
structure IsAlgebraicAt {E : Type} [DecidableEq E] (pt : ℕ → Fin (m * n * w) → Fin m)
    (ex : ℕ → Fin w → E) (inv : Fin m → E → Bool) (A : QAdv m n w q) : Prop where
  /-- Later unitaries read the explanation of an earlier slot and do not change it. -/
  fixed : ∀ (j j' : Fin (q + 1)) (e : E), j < j' →
    (A.U j').val * diagB (fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) =
      diagB (fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) * (A.U j').val
  /-- The explanation at a slot passes the test. -/
  valid : ∀ (H : Fin m → Fin n) (j : Fin (q + 1)),
    prTrue_Q (QComp.qbind (preChain (oracleQ m n w H) j q A.U) fun _ =>
      measProj (diagB fun k : Fin (m * n * w) => inv (pt j k) (ex j (wPart k)))
        (diagB_conjTranspose _) (diagB_mul_self _)) A.init = 0

/-- **Algebraic prover** for the protocol `S` at the statement `st`: `IsAlgebraicAt` at the
explanations of `S`, with the failure test "the query point has an accepted transcript and
the explanation does not explain it". A point without accepted transcripts needs no
explanation. -/
abbrev IsAlgebraic (st : Stmt) (A : QAdv m n w q) : Prop :=
  IsAlgebraicAt (fun _ => xPart m n w) S.expl (fun x e => S.live st x && !S.explains st x e) A

/-- The interactive game of `fsInteractive` with the final register measured in the
computational basis: the transcript holds the measured commitment, the challenge, the
explanation of the measured slot and the response. -/
def explTranscript (A : QAdv m n w q) (H : Fin m → Fin n) :
    QComp (m * n * w) (ExplTr m n Expl Resp) :=
  QComp.qbind (uniformQ (Option (Fin q × Bool))) fun t =>
    QComp.qbind (measChain (oracleQ m n w H) (measXChal m n w)
        (fun c => oracleQ m n w (Function.update H c.1 c.2))
        (fun c => oracleQ m n w (mrOracleAt H c.2 t c.1)) (mrSlot t) q A.U) fun c =>
      QComp.qbind (measX m n w) fun _ =>
        QComp.qbind (Measurement.projectiveMeasure (clsMeas fun k : Fin (m * n * w) =>
          (S.expl (mrSlot t) (wPart k), S.resp k))) fun er =>
            QComp.qpure (c.1, c.2, er.1, er.2)

/-- The probability of the event `ev` of the transcript. -/
def explEv (A : QAdv m n w q) (H : Fin m → Fin n) (ev : ExplTr m n Expl Resp → Bool) : ℝ≥0∞ :=
  prTrue_Q (QComp.qbind (explTranscript S A H) fun τ => QComp.qpure (ev τ)) A.init

/-- The slot of a simulator index is at most `q`. -/
theorem mrSlot_le (t : Option (Fin q × Bool)) : mrSlot t ≤ q := by
  rcases t with _ | ⟨i, b⟩
  · exact le_rfl
  · exact i.2.le

/-- `explTranscript` with the commitment phase split at the measurement of the commitment. -/
theorem explTranscript_eq_split (A : QAdv m n w q) (H : Fin m → Fin n) :
    explTranscript S A H =
      QComp.qbind (uniformQ (Option (Fin q × Bool))) fun t =>
        QComp.qbind (preChain (oracleQ m n w H) (mrSlot t) q A.U) fun _ =>
          QComp.qbind (measX m n w) fun x => QComp.qbind (uniformQ (Fin n)) fun θ =>
            QComp.qbind (UnitaryChannel.unitaryChannel (fsSufU A H t x θ)) fun _ =>
              QComp.qbind (measX m n w) fun _ =>
                QComp.qbind (Measurement.projectiveMeasure (clsMeas fun k : Fin (m * n * w) =>
                  (S.expl (mrSlot t) (wPart k), S.resp k))) fun er =>
                    QComp.qpure (x, θ, er.1, er.2) := by
  unfold explTranscript
  refine congrArg _ (funext fun t => ?_)
  simp only [oracleQ, measChain_eq_split, measXChal, fsSufU, QComp.qbind_assoc,
    QComp.qpure_qbind]

omit [DecidableEq Resp] [Fintype Expl] in
/-- The suffix unitary of the slot commutes with the reading of a function of the
explanation at the slot. -/
theorem fsSufU_commute_slot [Finite Expl] (st : Stmt) (A : QAdv m n w q) (hA : IsAlgebraic S st A)
    (H : Fin m → Fin n) (t : Option (Fin q × Bool)) (x : Fin m) (θ : Fin n) (g : Expl → Bool) :
    Commute (fsSufU A H t x θ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
      (diagB fun k : Fin (m * n * w) => g (S.expl (mrSlot t) (wPart k))) := by
  have := Fintype.ofFinite Expl
  have hD := diagB_comp_eq_sum (fun k : Fin (m * n * w) => S.expl (mrSlot t) (wPart k)) g
  unfold fsSufU
  refine sufU_commute _ _ _ (oracleU_commute_diagB_wPart _ (fun z => g (S.expl (mrSlot t) z)))
    (oracleU_commute_diagB_wPart _ (fun z => g (S.expl (mrSlot t) z))) _ _ _ fun i hi => ?_
  rw [hD]
  refine Commute.sum_right _ _ _ fun e _ => ?_
  exact hA.fixed ⟨mrSlot t, Nat.lt_succ_of_le (mrSlot_le t)⟩ i e hi

/-- The tail of the interactive game reads the explanation at the slot. -/
theorem explTail_trace (st : Stmt) (A : QAdv m n w q) (hA : IsAlgebraic S st A)
    (H : Fin m → Fin n) (t : Option (Fin q × Bool)) (x : Fin m) (θ : Fin n) (g : Expl → Bool)
    (σ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    ((QComp.qbind (UnitaryChannel.unitaryChannel (fsSufU A H t x θ)) fun _ =>
      QComp.qbind (measX m n w) fun _ =>
        QComp.qbind (Measurement.projectiveMeasure (clsMeas fun k : Fin (m * n * w) =>
          (S.expl (mrSlot t) (wPart k), S.resp k))) fun er =>
            QComp.qpure (g er.1)).branch true σ).trace =
      (diagB (fun k : Fin (m * n * w) => g (S.expl (mrSlot t) (wPart k))) * σ).trace := by
  have h1 : ∀ τ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ,
      ((QComp.qbind (measX m n w) fun _ =>
        QComp.qbind (Measurement.projectiveMeasure (clsMeas fun k : Fin (m * n * w) =>
          (S.expl (mrSlot t) (wPart k), S.resp k))) fun er =>
            QComp.qpure (g er.1)).branch true τ).trace =
      ∑ x, (diagB (fun k : Fin (m * n * w) => g (S.expl (mrSlot t) (wPart k))) *
        (measX m n w).branch x τ).trace := by
    intro τ
    rw [qbind_branch_apply, tsum_fintype, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun x _ => trace_clsMeas_qpure_true
      (fun k : Fin (m * n * w) => (S.expl (mrSlot t) (wPart k), S.resp k)) (fun a => g a.1) _
  rw [qbind_branch_apply, tsum_fintype, Fintype.sum_unique, unitaryChannel_branch_apply, h1,
    sum_trace_diagB_measX]
  exact trace_mul_unitary_conj _ σ _ (fsSufU_commute_slot S st A hA H t x θ g)

/-- The trace of an event of the transcript that does not read the response, as the average over
the slot and the challenge of the diagonal reading of the explanation at the slot. -/
theorem explEv_trace_slot (st : Stmt) (A : QAdv m n w q) (hA : IsAlgebraic S st A)
    (H : Fin m → Fin n) (F : Fin m → Fin n → Expl → Bool) (ev : ExplTr m n Expl Resp → Bool)
    (hev : ∀ τ, ev τ = F τ.1 τ.2.1 τ.2.2.1) :
    ((QComp.qbind (explTranscript S A H) fun τ => QComp.qpure (ev τ)).branch true
      A.init.val).trace =
      (((Fintype.card (Option (Fin q × Bool)) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ t : Option (Fin q × Bool), ∑ x,
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ θ,
          (diagB (fun k : Fin (m * n * w) => F x θ (S.expl (mrSlot t) (wPart k))) *
            (measX m n w).branch x
              ((preChain (oracleQ m n w H) (mrSlot t) q A.U).branch () A.init.val)).trace := by
  rw [explTranscript_eq_split]
  simp only [QComp.qbind_assoc, QComp.qpure_qbind, hev]
  rw [trace_qbind_uniformQ]
  refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  rw [qbind_branch_apply, tsum_fintype, Fintype.sum_unique, qbind_branch_apply, tsum_fintype,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_qbind_uniformQ, Fintype.card_fin]
  refine congrArg _ (Finset.sum_congr rfl fun θ _ => ?_)
  exact explTail_trace S st A hA H t x θ (F x θ) _

/-- A bound on the average over the slot of the diagonal readings bounds the event. -/
theorem explEv_le_of_slot (st : Stmt) (A : QAdv m n w q) (hA : IsAlgebraic S st A)
    (H : Fin m → Fin n) (F : Fin m → Fin n → Expl → Bool) (ev : ExplTr m n Expl Resp → Bool)
    (hev : ∀ τ, ev τ = F τ.1 τ.2.1 τ.2.2.1) (c : ℝ)
    (hc : ∀ t : Option (Fin q × Bool), ∑ x, ∑ θ,
      (diagB (fun k : Fin (m * n * w) => F x θ (S.expl (mrSlot t) (wPart k))) *
        (measX m n w).branch x
          ((preChain (oracleQ m n w H) (mrSlot t) q A.U).branch () A.init.val)).trace.re ≤
        n * c) :
    explEv S A H ev ≤ ENNReal.ofReal c := by
  unfold explEv prTrue_Q
  rw [explEv_trace_slot S st A hA H F ev hev]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Complex.re_ofReal_mul]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hT : (Fintype.card (Option (Fin q × Bool)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => c) fun t _ => ?_)
    (by positivity)).trans ?_
  · rw [← Finset.mul_sum]
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * c) := by gcongr; exact hc t
      _ = c := by field_simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]

omit [NeZero n] in
/-- The reading of an explanation test at the slot, against the commitment measurement, is
at most the reading with the commitment taken from the register. -/
theorem explSlot_sum_le {Expl : Type} (E : Fin m → Expl → Bool)
    (e : Fin w → Expl)
    (σ : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (hσ : σ.PosSemidef) :
    ∑ x, (diagB (fun k : Fin (m * n * w) => E x (e (wPart k))) *
        (measX m n w).branch x σ).trace.re ≤
      (diagB (fun k : Fin (m * n * w) => E (xPart m n w k) (e (wPart k))) * σ).trace.re := by
  have h := congrArg Complex.re
    (sum_trace_diagB_measX (fun k : Fin (m * n * w) => E (xPart m n w k) (e (wPart k))) σ)
  rw [Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_le_sum fun x _ => trace_diagB_mul_re_le _ _ _
    ((measX m n w).branch_psd x σ hσ) fun k hf hg => ?_
  rw [measX_branch_diag]
  split_ifs with hx
  · subst hx
    simp_all
  · rfl

omit [DecidableEq Resp] [Fintype Expl] in
/-- The explanations at the slot of an algebraic prover are valid: the reading of the invalid
ones has no weight. -/
theorem explValid_re (st : Stmt) (A : QAdv m n w q) (hA : IsAlgebraic S st A)
    (H : Fin m → Fin n) (t : Option (Fin q × Bool)) :
    (diagB (fun k : Fin (m * n * w) =>
        (S.live st (xPart m n w k) &&
          !S.explains st (xPart m n w k) (S.expl (mrSlot t) (wPart k)))) *
      (preChain (oracleQ m n w H) (mrSlot t) q A.U).branch () A.init.val).trace.re ≤ 0 := by
  have h := hA.valid H ⟨mrSlot t, Nat.lt_succ_of_le (mrSlot_le t)⟩
  unfold prTrue_Q at h
  rw [qbind_branch_apply, tsum_fintype, Fintype.sum_unique, trace_measProj_true] at h
  exact ENNReal.ofReal_eq_zero.mp h

omit [NeZero n] in
/-- At most one challenge per basis state selects a function of the explanation. -/
theorem explBad_count {Expl : Type} (b : Expl → Option (Fin n)) (e : Fin w → Expl)
    (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (hM : M.PosSemidef) :
    ∑ θ : Fin n, (diagB (fun k : Fin (m * n * w) => decide (b (e (wPart k)) = some θ)) *
      M).trace.re ≤ M.trace.re := by
  simp only [trace_diagB_mul, Complex.re_sum]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ (M k k).re := (Complex.nonneg_iff.mp hM.diag_nonneg).1
  rcases hb : b (e (wPart k)) with _ | θ0 <;> simp [h0, apply_ite Complex.re]

/-- The preparation of the run is a sub-state. -/
theorem explPre_trace_le (A : QAdv m n w q) (H : Fin m → Fin n) (j : ℕ) :
    ((preChain (oracleQ m n w H) j q A.U).branch () A.init.val).trace.re ≤ 1 := by
  have h := (preChain (oracleQ m n w H) j q A.U).branch_stp A.init.val A.init.psd
  rw [tsum_fintype, Fintype.sum_unique, A.init.tr_one] at h
  simpa using h

/-- The interactive game accepts with the probability that the transcript is accepted: the
verifier projector is diagonal, so the final measurement refines it. Proof follows core
`fsInteractive_eq_split`, `clsMeas_qbind_qpure`, `clsMeas_bool_eq_measProj`. -/
theorem prTrue_fsInteractive_eq_explEv (st : Stmt) (A : QAdv m n w q) (H : Fin m → Fin n) :
    prTrue_Q (fsInteractive A (explQV S st) H) A.init = explEv S A H (S.evAcc st) := by
  unfold explEv fsInteractive explTranscript prTrue_Q
  simp only [QComp.qbind_assoc, QComp.qpure_qbind]
  refine congrArg (fun z : ℂ => ENNReal.ofReal z.re) ?_
  refine trace_qbind_congr _ _ _ true (fun t σ => ?_) _
  refine trace_qbind_congr _ _ _ true (fun c σ' => ?_) _
  refine trace_qbind_congr _ _ _ true (fun _ σ'' => ?_) _
  exact (trace_measProj_true _ _ _ σ'').trans
    (trace_clsMeas_qpure_true (fun k => (S.expl (mrSlot t) (wPart k), S.resp k))
      (fun a => S.evAcc st (c.1, c.2, a.1, a.2)) σ'').symm

/-- An algebraic prover has a valid explanation in its transcript: the reading of
the explanation of the measured slot commutes with the suffix of the run (`fixed`, and the
oracle and the commitment measurement act on other registers), so it is the reading at the
slot, where `valid` applies. -/
theorem explEv_invalid_eq_zero (st : Stmt) (A : QAdv m n w q) (H : Fin m → Fin n)
    (hA : IsAlgebraic S st A) : explEv S A H (S.evInvalid st) = 0 := by
  refine le_antisymm ((explEv_le_of_slot S st A hA H
    (fun x _ e => S.live st x && !S.explains st x e)
    (S.evInvalid st) (fun τ => rfl) 0 fun t => ?_).trans (by simp)) bot_le
  have h1 := explSlot_sum_le (E := fun x e => S.live st x && !S.explains st x e)
    (S.expl (mrSlot t)) _
    ((preChain (oracleQ m n w H) (mrSlot t) q A.U).branch_psd () _ A.init.psd)
  have h2 := explValid_re S st A hA H t
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (h1.trans h2)

/-- The challenge is the bad one with probability at most `1/n`: by `fixed` the explanation
is read before the uniform challenge is drawn. Proof follows core
`sum_prInt_le_inv_of_unique_challenge`, generalised from a function of the commitment to a
function of the commitment and a register fixed at the query. -/
theorem explEv_bad_le_inv (st : Stmt) (A : QAdv m n w q) (H : Fin m → Fin n)
    (hA : IsAlgebraic S st A) : explEv S A H (S.evBad st) ≤ (n : ℝ≥0∞)⁻¹ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine (explEv_le_of_slot S st A hA H (fun x θ e => decide (S.bad st x e = some θ))
    (S.evBad st) (fun τ => rfl) (n : ℝ)⁻¹ fun t => ?_).trans (le_of_eq ?_)
  · have hσ := (preChain (oracleQ m n w H) (mrSlot t) q A.U).branch_psd () _ A.init.psd
    have h3 := congrArg Complex.re (sum_trace_diagB_measX (fun _ => true)
      ((preChain (oracleQ m n w H) (mrSlot t) q A.U).branch () A.init.val))
    simp only [diagB_true, one_mul, Complex.re_sum] at h3
    calc _ ≤ ∑ x, (((measX m n w).branch x
            ((preChain (oracleQ m n w H) (mrSlot t) q A.U).branch () A.init.val))).trace.re :=
          Finset.sum_le_sum fun x _ =>
            explBad_count (S.bad st x) (S.expl (mrSlot t)) _ ((measX m n w).branch_psd x _ hσ)
      _ ≤ 1 := h3.le.trans (explPre_trace_le A H (mrSlot t))
      _ = n * (n : ℝ)⁻¹ := by field_simp
  · rw [ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]

/-- Union bound for events of the transcript. Proof follows core `prTrue_Q_qbind_eq_sum`. -/
theorem explEv_le_add_add (A : QAdv m n w q) (H : Fin m → Fin n)
    (a b c d : ExplTr m n Expl Resp → Bool)
    (h : ∀ τ, a τ = true → b τ = true ∨ c τ = true ∨ d τ = true) :
    explEv S A H a ≤ explEv S A H b + explEv S A H c + explEv S A H d := by
  unfold explEv
  rw [prTrue_Q_qbind_eq_sum, prTrue_Q_qbind_eq_sum, prTrue_Q_qbind_eq_sum,
    prTrue_Q_qbind_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  simp only [qpure_branch_apply]
  generalize ((explTranscript S A H).branch τ A.init.val) = M
  rcases ha : a τ with _ | _
  · simp
  · rcases h τ ha with hb | hc | hd
    · simp only [hb, ↓reduceIte, Bool.true_eq]
      sum_atoms_le
    · simp only [hc, ↓reduceIte, Bool.true_eq]
      sum_atoms_le
    · simp only [hd, ↓reduceIte, Bool.true_eq]
      sum_atoms_le

/-- **Straight-line extraction from the interactive game** (Aardal, Basso, Riepel,
Theorem 5.10 at the record): for an algebraic prover the interactive game accepts with
probability at most the probability that the extractor's output is a witness, plus `1/n`. -/
theorem prTrue_fsInteractive_le_explEv (st : Stmt) (A : QAdv m n w q) (H : Fin m → Fin n)
    (hA : IsAlgebraic S st A) :
    prTrue_Q (fsInteractive A (explQV S st) H) A.init ≤
      explEv S A H (S.evRel st) + (n : ℝ≥0∞)⁻¹ := by
  have himp : ∀ τ, S.evAcc st τ = true →
      S.evRel st τ = true ∨ S.evInvalid st τ = true ∨ S.evBad st τ = true := by
    intro τ hv
    unfold SigmaQExpl.evAcc at hv
    unfold SigmaQExpl.evRel SigmaQExpl.evInvalid SigmaQExpl.evBad
    by_cases he : S.explains st τ.1 τ.2.2.1 = true
    · by_cases hb : S.bad st τ.1 τ.2.2.1 = some τ.2.1
      · right; right; simpa using hb
      · left; simpa using S.ext_sound st τ.1 τ.2.1 τ.2.2.2 τ.2.2.1 hv he hb
    · have hl : S.live st τ.1 = true := by
        simp only [SigmaQExpl.live, decide_eq_true_eq]
        exact ⟨_, _, hv⟩
      right; left; simp [hl, he]
  have hU := explEv_le_add_add S A H _ _ _ _ himp
  rw [explEv_invalid_eq_zero S st A H hA, add_zero] at hU
  rw [prTrue_fsInteractive_eq_explEv]
  exact hU.trans (add_le_add le_rfl (explEv_bad_le_inv S st A H hA))

/-- **Fiat–Shamir with explanations at one statement** (Lemma C.3 with Theorem 5.10): over a
uniform oracle, the probability that an algebraic `q`-query prover outputs an accepted
commitment is at most `(2q + 1)²` times the averaged success probability of the extractor
plus `1/n`. -/
theorem fiatShamir_expl_at (st : Stmt) (A : QAdv m n w q) (hA : IsAlgebraic S st A) :
    (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        ∑ H : Fin m → Fin n, ∑ x, prOutAt (A.withVerifier (explQV S st) x (H x)) H x ≤
      ((2 * q + 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
          ∑ H : Fin m → Fin n, explEv S A H (S.evRel st) + (n : ℝ≥0∞)⁻¹) := by
  refine (fiatShamir_random_oracle_interactive A (explQV S st)).trans ?_
  gcongr
  have h : ∀ H : Fin m → Fin n, prTrue_Q (fsInteractive A (explQV S st) H) A.init ≤
      explEv S A H (S.evRel st) + (n : ℝ≥0∞)⁻¹ :=
    fun H => prTrue_fsInteractive_le_explEv S st A H hA
  calc (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        ∑ H : Fin m → Fin n, prTrue_Q (fsInteractive A (explQV S st) H) A.init
      ≤ (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        ∑ H : Fin m → Fin n, (explEv S A H (S.evRel st) + (n : ℝ≥0∞)⁻¹) := by
        gcongr with H _
        exact h H
    _ = _ := ENNReal.inv_card_mul_sum_add_const _ _

/-- The reduction to the relation: a uniform oracle, the interactive run of `A st` with a
uniform slot and challenge, the measurement of the final register, and `ext` on the
transcript. It runs `A st` once and does not rewind. -/
def explExtractor (A : Stmt → QAdv m n w q) : QRelAdv Stmt Wit (m * n * w) where
  init st := (A st).init
  run st := QComp.qbind (uniformQ (Fin m → Fin n)) fun H =>
    QComp.qbind (explTranscript S (A st) H) fun τ =>
      QComp.qpure (S.ext st τ.1 τ.2.2.1 τ.2.1 τ.2.2.2)

time_cert_try derive_timed explExtractor

open Classical in
/-- **Fiat–Shamir with explanations in the quantum random-oracle model.** For every statement
distribution `gen` on a uniform index and every family of algebraic `q`-query provers, the
Fiat–Shamir success probability is at most `(2q + 1)²` times the probability that
`explExtractor S A` outputs a witness, plus `1/n`. No unique responses and no rewinding. -/
theorem fiatShamir_expl_qrom {ι : Type} [Fintype ι] [Nonempty ι] (gen : ι → Stmt)
    (A : Stmt → QAdv m n w q) (hA : ∀ i, IsAlgebraic S (gen i) (A (gen i))) :
    fsAdvantageV (explQV S) gen A ≤
      ((2 * q + 1 : ℕ) : ℝ≥0∞) ^ 2 *
        (relAdvantage rel gen (explExtractor S A) + (n : ℝ≥0∞)⁻¹) := by
  have hE : ∀ st, prTrue_Q (QComp.qbind ((explExtractor S A).run st) fun s =>
      QComp.qpure (decide (rel st s))) ((explExtractor S A).init st) =
        (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
          ∑ H : Fin m → Fin n, explEv S (A st) H (S.evRel st) := by
    intro st
    simp only [explExtractor, QComp.qbind_assoc, QComp.qpure_qbind]
    exact prTrue_Q_uniformQ_bind _ _
  have hAt := fun i => fiatShamir_expl_at S (gen i) (A (gen i)) (hA i)
  unfold fsAdvantageV relAdvantage
  simp only [hE]
  calc _ ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ((2 * q + 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
          ∑ H : Fin m → Fin n, explEv S (A (gen i)) H (S.evRel (gen i)) + (n : ℝ≥0∞)⁻¹) := by
        exact mul_le_mul_right (Finset.sum_le_sum fun i _ => hAt i) _
    _ = _ := by
        rw [← Finset.mul_sum, mul_left_comm, ENNReal.inv_card_mul_sum_add_const]

end Expl

section WitMap
variable {Stmt Wit Wit' : Type} {d : ℕ}

/-- The witness-finding program `B` followed by the map `f` on its output. -/
def QRelAdv.mapWit (f : Wit → Wit') (B : QRelAdv Stmt Wit d) : QRelAdv Stmt Wit' d where
  init := B.init
  run st := QComp.qbind (B.run st) fun s => QComp.qpure (f s)

time_cert_try derive_timed QRelAdv.mapWit

/-- A map sending witnesses of `rel` to witnesses of `rel'` transfers the advantage. -/
theorem relAdvantage_le_mapWit [Finite Wit] {ι : Type} [Fintype ι] (rel : Stmt → Wit → Prop)
    (rel' : Stmt → Wit' → Prop) (gen : ι → Stmt) (f : Wit → Wit')
    (hf : ∀ st s, rel st s → rel' st (f s)) (B : QRelAdv Stmt Wit d) :
    relAdvantage rel gen B ≤ relAdvantage rel' gen (B.mapWit f) := by
  have := Fintype.ofFinite Wit
  unfold relAdvantage QRelAdv.mapWit
  gcongr with i
  rw [QComp.qbind_assoc]
  simp only [QComp.qpure_qbind]
  exact prTrue_Q_qbind_decide_mono _ _ _
    (fun s h => by simpa using hf _ _ (by simpa using h)) _
end WitMap

section HintedGames

open CatCrypt.Crypto.FiatShamirROM

variable {κ : ℕ} {Msg : Type} {T m n c a wd q k : ℕ}

/-- The outputs of all pairs simulated from the hint table `h` and the challenges `e`: the
`κ` attempts of the pair `y` read the hints `h y` and the challenges `e y`. -/
def pairsHintOut (P : Sigma) (x : P.Stmt) (h : Msg × Fin T → Fin κ → P.SimRand)
    (e : Msg × Fin T → Fin κ → P.Ch) : Msg × Fin T → Option (P.Com × P.Ch × P.Resp) :=
  fun y => pairSimOut P x fun i => (h y i, e y i)

variable [Fintype Msg] [DecidableEq Msg]

/-- The average of a table distinguisher `g` over the real outputs of all pairs at the key
`(x, w)`, on uniform pair coins. -/
def realTabAvg (P : Sigma) (x : P.Stmt) (w : P.Wit)
    (g : (Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ u : Msg × Fin T → Fin κ → P.Rand × P.Ch,
    (Fintype.card (Msg × Fin T → Fin κ → P.Rand × P.Ch) : ℝ≥0∞)⁻¹ * g (pairsOut P x w u)

/-- The average of a table distinguisher `g` over the outputs simulated from the hint tables
`hs ω` on uniform coins `ω` and uniform challenges. -/
def hintTabAvg {Ω : Type} [Fintype Ω] (P : Sigma) (x : P.Stmt)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand)
    (g : (Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ e : Msg × Fin T → Fin κ → P.Ch,
    (Fintype.card (Msg × Fin T → Fin κ → P.Ch) : ℝ≥0∞)⁻¹ * g (pairsHintOut P x (hs ω) e)

/-- The hint-HVZK advantage at the key `(x, w)` of the table distinguisher `g`: its average
over real tables less its average over tables simulated from the hints. -/
def hintTabZKAdvantage {Ω : Type} [Fintype Ω] (P : Sigma) (x : P.Stmt) (w : P.Wit)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand)
    (g : (Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) : ℝ≥0∞ :=
  realTabAvg (κ := κ) P x w g - hintTabAvg P x hs g

variable [NeZero n] [NeZero c]

/-- Hinted G3: the programmed game of the tables simulated from the hints. -/
def fsG3h {Ω : Type} [Fintype Ω] (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand) : ℝ≥0∞ :=
  hintTabAvg P x hs (fsProgWin (κ := κ) P recom eX eY eQ eA A x)

/-- G2 to hinted G3: the gap is the hint-HVZK advantage of the distinguisher that runs the
programmed game on its table. -/
theorem fsG2_le_fsG3h_add {Ω : Type} [Fintype Ω] (P : Sigma)
    (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt) (w : P.Wit)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand) :
    fsG2 (κ := κ) P recom eX eY eQ eA A x w ≤ fsG3h P recom eX eY eQ eA A x hs +
      hintTabZKAdvantage P x w hs (fsProgWin (κ := κ) P recom eX eY eQ eA A x) := by
  unfold fsG2 fsG3h hintTabZKAdvantage realTabAvg
  exact le_add_tsub

omit [Fintype Msg] in
/-- The programmed game of the outputs simulated at the coins `s` is the no-message winning
probability of `fsNMA` at `s`: at the forgeries outside the accepted points the programmed
oracle is `H` (`accTab_eq_none`), and the routed adversary sees the programmed oracle
(`prOut_routeAdv`). -/
theorem fsProgWin_sim_eq_prNMA [NeZero m] (P : Sigma)
    (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (s : Msg × Fin T → Fin κ → P.SimRand × P.Ch) :
    fsProgWin (κ := κ) P recom eX eY eQ eA A x (fun y => pairSimOut P x (s y)) =
      prNMA (fsAbortSig P κ Msg recom) eX eY x (fsNMA (κ := κ) P recom eX eY eQ eA A x s) := by
  unfold prNMA fsProgWin
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 1
  unfold prWinProg
  set o : Msg × Fin T → Option (P.Com × P.Ch × P.Resp) := fun y => pairSimOut P x (s y) with ho
  change prOut _ (progOracle (accTab P eX eY eQ o) H) = _
  rw [← prOut_routeAdv, ← routeAdv_withFinalB]
  congr 2
  funext i
  set S := fsAbortSig P κ Msg recom with hS
  set j := routeBase (accTab P eX eY eQ o) i with hj
  have hf : (fsNMA (κ := κ) P recom eX eY eQ eA A x s).forge i =
      if notAccFinal (κ := κ) P recom eX eY eQ A x o j &&
        decide (∀ r, (eQ.symm (roundOutcomes m n c j r)).1 ≠ (A.forge j).1)
      then some (A.forge j) else none := rfl
  unfold nmaTest
  rw [hf]
  cases hn : notAccFinal (κ := κ) P recom eX eY eQ A x o j
  · simp
  · have hp : prog1 (accRow P eX eY eQ o) H (forgePoint S eX A x j) =
        H (forgePoint S eX A x j) := by
      change (accTab P eX eY eQ o (forgePoint S eX A x j)).getD _ = _
      rw [accTab_eq_none]
      · rfl
      · simpa [notAccFinal] using hn
    rw [hp]
    by_cases hd : ∀ r, (eQ.symm (roundOutcomes m n c j r)).1 ≠ (A.forge j).1 <;>
      simp [hd, forgeTest, QROMSig.verifyH, hashOf, forgePoint]

/-- The no-message reduction with hints: on the coins `ω` and the challenges `e`, `fsNMA` at
the simulator coins that pair the hints `hs ω` with `e`. -/
def fsNMAh [NeZero m] {Ω : Type} (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand) (ωe : Ω × (Msg × Fin T → Fin κ → P.Ch)) :
    QNMAAdv m n (ancW c k wd * (2 * (m * n))) (flatQ q k q) Msg (P.Ch × P.Resp) :=
  fsNMA (κ := κ) P recom eX eY eQ eA A x fun y i => (hs ωe.1 y i, ωe.2 y i)

/-- Hinted G3 is the no-message advantage of `fsNMAh` on uniform coins and challenges. -/
theorem fsG3h_eq_qNMAProgAdvantage [NeZero m] {Ω : Type} [Fintype Ω] (P : Sigma)
    (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand) :
    fsG3h P recom eX eY eQ eA A x hs =
      qNMAProgAdvantage (fsAbortSig P κ Msg recom) eX eY x
        (fsNMAh P recom eX eY eQ eA A x hs) := by
  unfold fsG3h hintTabAvg qNMAProgAdvantage
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_assoc]
  congr 2
  exact fsProgWin_sim_eq_prNMA P recom eX eY eQ eA A x _

/-- **CMA to NMA for Fiat–Shamir with aborts with hints, at the key `(x, w)`.** The winning
probability of `A` is at most the no-message advantage of `fsNMAh`, plus the hint-HVZK
advantage of the table distinguisher `fsProgWin … A x`, plus the hops G0* → G1
(`k T κ² ε`), the bad event of G1 (`T κ ε`) and the reprogramming hop G1 → G2
(`2 (flatQ q k q + 1) √(T κ (ρ ⊔ ε))`). The signing oracle is answered from the `|Msg| T κ`
hints `hs ω`. -/
theorem fsAborts_qcma_to_nma_hint_at [NeZero m] {Ω : Type} [Fintype Ω] (P : Sigma)
    (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt) (w : P.Wit)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand) :
    ∑ R : Msg × Fin T → Fin κ → P.Rand,
        (Fintype.card (Msg × Fin T → Fin κ → P.Rand) : ℝ≥0∞)⁻¹ *
          ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
            prForge (fsAbortSig P κ Msg recom) eX eY eQ eA A (x, (x, w)) H R ≤
      qNMAProgAdvantage (fsAbortSig P κ Msg recom) eX eY x
          (fsNMAh P recom eX eY eQ eA A x hs) +
        hintTabZKAdvantage P x w hs (fsProgWin (κ := κ) P recom eX eY eQ eA A x) +
        (k * (T * κ ^ 2 * P.commitDistAt x w) + T * κ * P.commitDistAt x w +
          2 * ((flatQ q k q + 1 : ℕ) : ℝ≥0∞) *
            ((T : ℝ≥0∞) * (κ * (P.rejCommitDistAt x w ⊔ P.commitDistAt x w))) ^ (1 / 2 : ℝ)) := by
  have h1 := CatCrypt.Crypto.le_add_of_absDiff_le
    (fsG0s_fsG1_le (κ := κ) P recom eX eY eQ eA A x w)
  have h2 := fsG1_le_fsG1nb_add (κ := κ) P recom eX eY eQ eA A x w
  have h3 := CatCrypt.Crypto.le_add_of_absDiff_le
    (fsG1nb_fsG2_le (κ := κ) P recom eX eY eQ eA A x w)
  have h4 := fsG2_le_fsG3h_add P recom eX eY eQ eA A x w hs
  rw [fsG3h_eq_qNMAProgAdvantage] at h4
  rw [fsG0_eq_fsG0s]
  exact (h1.trans (add_le_add (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl)) le_rfl))
    le_rfl)).trans_eq (by ring)

end HintedGames

section NMAShape

open CatCrypt.Crypto.FiatShamirROM

variable {m n w q : ℕ} {Msg PK SK Sig X Y : Type}

/-- The verification point of the forgery of a basis state, `0` for no forgery. -/
def nmaPoint [NeZero m] (S : QROMSig Msg PK SK Sig X Y) (eX : X ≃ Fin m) (pk : PK)
    (B : QNMAAdv m n w q Msg Sig) : Fin (m * n * w) → Fin m :=
  fun i => (B.forge i).elim 0 fun f => eX (S.point pk f.1 f.2)

/-- The verification test of the forgery of a basis state at the encoded hash value `θ`,
`false` for no forgery. -/
def nmaCheck (S : QROMSig Msg PK SK Sig X Y) (eY : Y ≃ Fin n) (pk : PK)
    (B : QNMAAdv m n w q Msg Sig) : Fin (m * n * w) → Fin n → Bool :=
  fun i θ => (B.forge i).elim false fun f => S.check pk f.1 f.2 (eY.symm θ)

/-- The no-message winning probability in the shape of `fiatShamir_random_oracle`: the
adversary with the verification point of its forgery moved into an ancilla
(`prOut_withFinalB_eq_sum_prOutAt`), tested at `(x, H x)` and summed over `x`. -/
theorem prNMA_eq_sum_prOutAt [NeZero m] [NeZero n] (S : QROMSig Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (pk : PK) (B : QNMAAdv m n w q Msg Sig) :
    prNMA S eX eY pk B =
      (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * ∑ H : Fin m → Fin n, ∑ x,
        prOutAt ((moveAdv B.adv (nmaPoint S eX pk B)).withVerifier
          (QVerifier.ofPred (moveAcc (nmaPoint S eX pk B) (nmaCheck S eY pk B))) x (H x)) H x := by
  unfold prNMA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← prOut_withFinalB_eq_sum_prOutAt]
  congr 3
  funext i
  unfold nmaTest nmaCheck nmaPoint
  cases B.forge i <;> rfl

end NMAShape

section NMAExpl

open CatCrypt.Crypto.FiatShamirROM

variable {Stmt Wit : Type} {rel : Stmt → Wit → Prop} {Resp Expl : Type} [Fintype Resp]
  [DecidableEq Resp] [Fintype Expl] [DecidableEq Expl] {m n w q : ℕ} [NeZero m] [NeZero n]

/-- **No-message forgery to the relation with explanations at one statement** (Aardal, Basso,
Riepel, Lemma C.3 with Theorem 5.10, at a no-message forger): if the protocol `E` at `st`
accepts exactly the moved forgeries of `B` that verify, and the moved forger is algebraic, the
no-message winning probability is at most `(2q + 1)²` times the averaged success probability
of the extractor plus `1/n`. -/
theorem prNMA_le_expl {Msg PK SK Sig X Y : Type} (S : QROMSig Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (pk : PK) (B : QNMAAdv m n w q Msg Sig)
    (E : SigmaQExpl Stmt Wit rel Resp Expl m n (w * m)) (st : Stmt)
    (hV : ∀ x θ j, E.verify st x θ (E.resp j) =
      moveAcc (nmaPoint S eX pk B) (nmaCheck S eY pk B) x θ j)
    (hA : IsAlgebraic E st (moveAdv B.adv (nmaPoint S eX pk B))) :
    prNMA S eX eY pk B ≤ ((2 * q + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      ((Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        ∑ H : Fin m → Fin n, explEv E (moveAdv B.adv (nmaPoint S eX pk B)) H (E.evRel st) +
          (n : ℝ≥0∞)⁻¹) := by
  have hQ : QVerifier.ofPred (moveAcc (nmaPoint S eX pk B) (nmaCheck S eY pk B)) =
      explQV E st := by
    unfold explQV
    congr
    funext x θ j
    exact (hV x θ j).symm
  rw [prNMA_eq_sum_prOutAt, hQ]
  exact fiatShamir_expl_at E st _ hA

end NMAExpl

open CatCrypt.Crypto.FiatShamirROM

section Moved

variable {m n w v : ℕ}

/-- The basis index of the register of `F` recovered from a basis index of `moveAdv F p`: the
index `k` read by `moveAcc`. -/
def moveBase (j : Fin (m * n * (w * m))) : Fin (m * n * w) :=
  let u := (regIdx m n w).symm j
  oracleIndex m n w ((u.2, u.1.1.2), u.1.2)

/-- The work register `Fin v` of the flattened forger read from the work register of the moved
routed forger: the ancilla `Fin m` of `moveAdv` and the router ancilla dropped. -/
def movedWork (u : Fin (v * (2 * (m * n)) * m)) : Fin v :=
  ((finProdEquiv v (2 * (m * n))).symm ((finProdEquiv (v * (2 * (m * n))) m).symm u).1).1

/-- The unfolding lemma of `moveAcc`: it reads the point and the test at `moveBase`. -/
theorem moveAcc_eq (p : Fin (m * n * w) → Fin m) (g : Fin (m * n * w) → Fin n → Bool)
    (x : Fin m) (θ : Fin n) (j : Fin (m * n * (w * m))) :
    moveAcc p g x θ j = (decide (x = p (moveBase j)) && g (moveBase j) θ) := by
  rfl

/-- `routeBase` keeps the work register `Fin v`: the router acts on the query registers and its
ancilla only. -/
theorem wPart_routeBase (p : Fin m → Option (Fin n)) (i : Fin (m * n * (v * (2 * (m * n))))) :
    wPart (routeBase p i) = ((finProdEquiv v (2 * (m * n))).symm (wPart i)).1 := by
  obtain ⟨u, rfl⟩ := (ancRegIdx (m := m) (n := n) (w := v) (routeAncE m n)).surjective i
  have h1 : (routePerm (n := n) (w := v) (fun x => (p x).isSome)).symm
      (ancRegIdx (routeAncE m n) u) =
        ancRegIdx (routeAncE m n) (routeFun (fun x => (p x).isSome) u) := by
    rw [Equiv.symm_apply_eq, routePerm_ancRegIdx, routeFun_involutive _ u]
  have h2 : (routeFun (n := n) (w := v) (fun x => (p x).isSome) u).1.2 = u.1.2 := by
    unfold routeFun
    split_ifs <;> rfl
  have h4 : wPart (ancRegIdx (routeAncE m n) u) =
      finProdEquiv v (2 * (m * n)) (u.1.2, routeAncE m n u.2) := by
    simp [ancRegIdx, wPart_oracleIndex]
  unfold routeBase
  rw [h1, Equiv.symm_apply_apply, wPart_oracleIndex, h2, h4, Equiv.symm_apply_apply]

/-- `moveBase` keeps the work register of `F`: the work register of the moved register is the
pair of it and the ancilla `Fin m`. -/
theorem wPart_moveBase (j : Fin (m * n * (w * m))) :
    wPart (moveBase j) = ((finProdEquiv w m).symm (wPart j)).1 := by
  obtain ⟨⟨t, z⟩, rfl⟩ := (regIdx m n w).surjective j
  have h : wPart (regIdx m n w (t, z)) = finProdEquiv w m (t.2, z) := by
    rcases t with ⟨⟨a, b⟩, c⟩
    apply Fin.ext
    simp only [wPart, finProdEquiv, regIdx, oracleIndex, ancE, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.coe_trans, Equiv.coe_refl, Prod.map_apply, Function.comp_apply,
      id_eq, finCongr_apply, finProdFinEquiv_symm_apply, Fin.coe_modNat, Fin.val_cast,
      finProdFinEquiv_apply_val]
    have hz := z.isLt
    have hc := c.isLt
    have e : (z : ℕ) + m * (c + w * (b + n * a)) = (z + m * c) + w * m * (b + n * a) := by
      ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
  unfold moveBase
  rw [Equiv.symm_apply_apply, wPart_oracleIndex, h, Equiv.symm_apply_apply]

/-- The explanation register `movedWork` of the moved routed forger is the work register that
`routeBase` and `moveBase` recover: the work register of the flattened forger. -/
theorem wPart_routeBase_moveBase (p : Fin m → Option (Fin n))
    (j : Fin (m * n * (v * (2 * (m * n)) * m))) :
    wPart (routeBase p (moveBase j)) = movedWork (wPart j) := by
  rw [wPart_routeBase, wPart_moveBase]
  rfl

end Moved

section AlgebraicMoved

open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel

variable {d : ℕ}

variable {m n w q : ℕ}

/-- The first work component of the moved register is the work register of `F`. -/
theorem wPart_regIdx_fst (t : (Fin m × Fin n) × Fin w) (z : Fin m) :
    ((finProdEquiv w m).symm (wPart (regIdx m n w (t, z)))).1 = t.2 := by
  rw [← wPart_moveBase]
  simp [moveBase, wPart_oracleIndex]

/-- `movePerm` keeps the first work component. -/
theorem wPart_movePerm_fst [NeZero m] (p : Fin (m * n * w) → Fin m) (k : Fin (m * n * (w * m))) :
    ((finProdEquiv w m).symm (wPart (movePerm p k))).1 = ((finProdEquiv w m).symm (wPart k)).1 := by
  obtain ⟨⟨t, z⟩, rfl⟩ := (regIdx m n w).surjective k
  rw [movePerm_regIdx, wPart_regIdx_fst, wPart_regIdx_fst]
  rfl

/-- The trace form of the clause `valid` of an algebraic prover. -/
theorem isAlgebraicAt_valid_re [NeZero n] {E : Type} [DecidableEq E]
    {pt : ℕ → Fin (m * n * w) → Fin m} {ex : ℕ → Fin w → E} {inv : Fin m → E → Bool}
    {A : QAdv m n w q} (hA : IsAlgebraicAt pt ex inv A) (H : Fin m → Fin n) (j : Fin (q + 1)) :
    (diagB (fun k => inv (pt j k) (ex j (wPart k))) *
      ((preChainU (oracleU m n w H) j q A.U : Matrix _ _ ℂ) * A.init.val *
        (preChainU (oracleU m n w H) j q A.U : Matrix _ _ ℂ)ᴴ)).trace.re ≤ 0 := by
  have h := hA.valid H j
  rw [prTrue_preChain_measProj] at h
  exact ENNReal.ofReal_eq_zero.mp h

/-- **Algebraic moved prover.** If `F` is algebraic with the query point at the query slots
and the point `p` at the final slot, then `moveAdv F p` is algebraic with the query point at
every slot and the explanations read from the first work component. -/
theorem isAlgebraicAt_moveAdv [NeZero m] [NeZero n] {E : Type} [DecidableEq E]
    {pt : ℕ → Fin (m * n * w) → Fin m} {ex : ℕ → Fin w → E} {inv : Fin m → E → Bool}
    {F : QAdv m n w q} (hF : IsAlgebraicAt pt ex inv F) (p : Fin (m * n * w) → Fin m)
    (hpt : ∀ j < q, pt j = xPart m n w) (hq : pt q = p) :
    IsAlgebraicAt (fun _ => xPart m n (w * m)) (fun j u => ex j ((finProdEquiv w m).symm u).1)
      inv (moveAdv F p) := by
  refine ⟨fun j j' e hjj' => ?_, fun H j => ?_⟩
  · have hD := diagB_wPart_fst_eq_kr (m := m) (n := n) (c := m) (fun z => decide (ex j z = e))
    have hlift : (liftU (ancE m n w m) (F.U j') : Matrix _ _ ℂ) *
        kr (ancE m n w m) (diagB fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) 1 =
        kr (ancE m n w m) (diagB fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) 1 *
          (liftU (ancE m n w m) (F.U j') : Matrix _ _ ℂ) := by
      rw [liftU_val, kr_mul, kr_mul, hF.fixed j j' e hjj', Matrix.mul_one]
    have hperm := permUnitary_mul_diagB_comm (movePerm p)
      (fun k : Fin (m * n * (w * m)) => decide (ex j ((finProdEquiv w m).symm (wPart k)).1 = e))
      (fun k => by rw [wPart_movePerm_fst])
    rw [show (moveAdv F p).U j' = postU (permUnitary (movePerm p)) (liftU (ancE m n w m) ∘ F.U) j'
      from rfl]
    rw [hD] at hperm ⊢
    unfold postU
    split_ifs
    · rw [Submonoid.coe_mul, Function.comp_apply, Matrix.mul_assoc, hlift, ← Matrix.mul_assoc,
        hperm, Matrix.mul_assoc]
    · exact hlift
  · rw [prTrue_preChain_measProj]
    refine ENNReal.ofReal_eq_zero.mpr ?_
    have hU : (preChainU (oracleU m n (w * m) H) j q (moveAdv F p).U : Matrix _ _ ℂ) =
        (if q ≤ (j : ℕ) then (permUnitary (movePerm p) : Matrix _ _ ℂ) else 1) *
          kr (ancE m n w m) (preChainU (oracleU m n w H) j q F.U) 1 := by
      rw [show (moveAdv F p).U = postU (permUnitary (movePerm p)) (liftU (ancE m n w m) ∘ F.U)
        from rfl, preChainU_postU,
        preChainU_liftU (ancE m n w m) (oracleU m n w H) _ (oracleU_lift H)]
    have hst : ∀ V : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ,
        kr (ancE m n w m) V 1 * (moveAdv F p).init.val * (kr (ancE m n w m) V 1)ᴴ =
          kr (ancE m n w m) (V * F.init.val * Vᴴ) (ancProj 0) := by
      intro V
      rw [show (moveAdv F p).init.val = kr (ancE m n w m) F.init.val (ancProj 0) from rfl,
        kr_conjTranspose, kr_mul, kr_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hre := isAlgebraicAt_valid_re hF H j
    rw [hU]
    by_cases hj : (j : ℕ) < q
    · simp only [show ¬ q ≤ (j : ℕ) by omega, ↓reduceIte]
      rw [Matrix.one_mul, hst]
      refine trace_diagB_mul_kr_re_nonpos _ _
        (F.init.psd.mul_mul_conjTranspose_same _) _ _ hre (fun k a ha hg => ?_)
      have ha0 : a = 0 := by
        by_contra h
        exact ha (by simp [ancProj, h])
      subst ha0
      obtain ⟨t, rfl⟩ := (oracleIndex m n w).surjective k
      have hidx : ancE m n w m (finProdEquiv (m * n * w) m (oracleIndex m n w t, 0)) =
          regIdx m n w (t, 0) := rfl
      rw [hidx, xPart_regIdx, wPart_regIdx_fst] at hg
      rw [hpt j hj, xPart_oracleIndex, wPart_oracleIndex]
      exact hg
    · have hjq : (j : ℕ) = q := by omega
      simp only [show q ≤ (j : ℕ) by omega, ↓reduceIte]
      rw [show ∀ (P K ρ : Matrix (Fin (m * n * (w * m))) (Fin (m * n * (w * m))) ℂ),
          P * K * ρ * (P * K)ᴴ = P * (K * ρ * Kᴴ) * Pᴴ from fun P K ρ => by
            simp only [conjTranspose_mul, Matrix.mul_assoc]]
      rw [trace_diagB_mul_permUnitary_conj, hst]
      refine trace_diagB_mul_kr_re_nonpos _ _
        (F.init.psd.mul_mul_conjTranspose_same _) _ _ hre (fun k a ha hg => ?_)
      have ha0 : a = 0 := by
        by_contra h
        exact ha (by simp [ancProj, h])
      subst ha0
      obtain ⟨t, rfl⟩ := (oracleIndex m n w).surjective k
      have hidx : ancE m n w m (finProdEquiv (m * n * w) m (oracleIndex m n w t, 0)) =
          regIdx m n w (t, 0) := rfl
      rw [Function.comp_apply, hidx, movePerm_regIdx, xPart_regIdx, wPart_regIdx_fst] at hg
      rw [hjq] at hg ⊢
      rw [hq, wPart_oracleIndex]
      simpa [movePermAux] using hg

/-- The router keeps the first work component. -/
theorem wPart_routePerm_fst (G : Fin m → Bool) (k : Fin (m * n * (w * (2 * (m * n))))) :
    ((finProdEquiv w (2 * (m * n))).symm (wPart (routePerm (n := n) (w := w) G k))).1 =
      ((finProdEquiv w (2 * (m * n))).symm (wPart k)).1 := by
  obtain ⟨u, rfl⟩ := (ancRegIdx (m := m) (n := n) (w := w) (routeAncE m n)).surjective k
  rw [routePerm_ancRegIdx, wPart_ancRegIdx_fst, wPart_ancRegIdx_fst]
  unfold routeFun
  split_ifs <;> rfl

/-- The oracle on the register with the router ancilla keeps the first work component. -/
theorem wPart_oraclePerm_fst [NeZero n] (f : Fin m → Fin n)
    (k : Fin (m * n * (w * (2 * (m * n))))) :
    ((finProdEquiv w (2 * (m * n))).symm (wPart (oraclePerm m n (w * (2 * (m * n))) f k))).1 =
      ((finProdEquiv w (2 * (m * n))).symm (wPart k)).1 := by
  obtain ⟨⟨⟨⟨x, y⟩, z⟩, b⟩, rfl⟩ :=
    (ancRegIdx (m := m) (n := n) (w := w) (routeAncE m n)).surjective k
  rw [oraclePerm_ancRegIdx, wPart_ancRegIdx_fst, wPart_ancRegIdx_fst]

/-- `routeBase` after the router at an index `ancRegIdx` is the register of `F`. -/
theorem oracleIndex_eq_routeBase_routePerm [NeZero n] (p : Fin m → Option (Fin n))
    (u : RouteCoord m n w) :
    routeBase p (routePerm (fun x => (p x).isSome) (ancRegIdx (routeAncE m n) u)) =
      oracleIndex m n w u.1 := by
  simp [routeBase]

/-- The index of the pair of a register index and a router ancilla index. -/
theorem ancE_finProdEquiv_routeAncE (t : (Fin m × Fin n) × Fin w) (b : Bool × (Fin m × Fin n)) :
    ancE m n w (2 * (m * n)) (finProdEquiv (m * n * w) (2 * (m * n))
      (oracleIndex m n w t, routeAncE m n b)) = ancRegIdx (routeAncE m n) (t, b) := by
  rw [← ancE_symm_ancRegIdx, Equiv.apply_symm_apply]

/-- The routed query unitary is the oracle between `routeIn` and the router. -/
theorem permUnitary_routeQuery_val [NeZero n] (p : Fin m → Option (Fin n)) (H : Fin m → Fin n) :
    (permUnitary (routeQuery (w := w) p H) :
        Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ) =
      (permUnitary (routeIn (w := w) p) :
        Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ) *
        (oracleU m n (w * (2 * (m * n))) H :
          Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ) *
        permUnitary (routePerm (n := n) (w := w) (fun x => (p x).isSome)) := by
  rw [oracleU_eq_permUnitary, ← Submonoid.coe_mul, ← Submonoid.coe_mul, permUnitary_mul,
    permUnitary_mul]
  rfl

/-- The state of the routed adversary after the prefix of its run with the oracle `H` is the
router conjugate of the state of `F` after the prefix with the programmed oracle, with the
router ancilla in `routeAncState`. -/
theorem routeAdv_preChainU_state [NeZero m] [NeZero n] (F : QAdv m n w q)
    (p : Fin m → Option (Fin n)) (H : Fin m → Fin n) (j : ℕ) :
    (preChainU (oracleU m n _ H) j q (routeAdv F p).U : Matrix _ _ ℂ) * (routeAdv F p).init.val *
        (preChainU (oracleU m n _ H) j q (routeAdv F p).U : Matrix _ _ ℂ)ᴴ =
      (permUnitary (routePerm (n := n) (w := w) (fun x => (p x).isSome)) : Matrix _ _ ℂ) *
        kr (ancE m n w (2 * (m * n)))
          ((preChainU (oracleU m n w (progOracle p H)) j q F.U : Matrix _ _ ℂ) * F.init.val *
            (preChainU (oracleU m n w (progOracle p H)) j q F.U : Matrix _ _ ℂ)ᴴ)
          (routeAncState m n) *
        (permUnitary (routePerm (n := n) (w := w) (fun x => (p x).isSome)) : Matrix _ _ ℂ)ᴴ := by
  set PR : Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ :=
    (permUnitary (routePerm (n := n) (w := w) (fun x => (p x).isSome))).1 with hPR
  set PB : Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ :=
    (permUnitary (routeIn (w := w) p)).1 with hPB
  set e := ancE m n w (2 * (m * n)) with he
  set C : Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ :=
    (preChainU (permUnitary (routeQuery (w := w) p H)) j q (liftU e ∘ F.U) :
      Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ)
    with hCdef
  set R' : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ :=
    (preChainU (oracleU m n w (progOracle p H)) j q F.U :
      Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) with hR'
  have hrun : (preChainU (oracleU m n _ H) j q (routeAdv F p).U : Matrix _ _ ℂ) = PR * C * PB :=
    preChainU_sandwich _ _ PR PB (permUnitary_routeQuery_val p H) j q (liftU e ∘ F.U)
      (routeAdv F p).U fun _ => rfl
  have hC : C * kr e F.init.val (routeAncState m n) =
      kr e (R' * F.init.val) (routeAncState m n) :=
    preChainU_routeQuery_kr p H j q F.U _
  have hCr : ∀ X, kr e X (routeAncState m n) * Cᴴ = kr e (X * R'ᴴ) (routeAncState m n) := by
    intro X
    have h := congrArg conjTranspose (preChainU_routeQuery_kr (w := w) p H j q F.U Xᴴ)
    rwa [conjTranspose_mul, kr_conjTranspose, kr_conjTranspose, conjTranspose_conjTranspose,
      routeAncState_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at h
  have c2 : ∀ X : Matrix _ _ ℂ, PB * (PBᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hPB, permUnitary_mul_conjTranspose, Matrix.one_mul]
  rw [hrun]
  change PR * C * PB * (PBᴴ * kr e F.init.val (routeAncState m n) * PB) * (PR * C * PB)ᴴ = _
  simp only [conjTranspose_mul, Matrix.mul_assoc, c2]
  have hCr' : ∀ X, kr e X (routeAncState m n) * (Cᴴ * PRᴴ) =
      kr e (X * R'ᴴ) (routeAncState m n) * PRᴴ := fun X => by
    rw [← Matrix.mul_assoc, hCr]
  rw [← Matrix.mul_assoc C, hC, hCr']
  simp only [Matrix.mul_assoc]

/-- **Algebraic routed prover.** If `F` is algebraic against every oracle with the query point
at the query slots, and the failure test fails at the point `0`, then `routeAdv F p` is
algebraic with the query point at the query slots, a final point `pt'` that is the final
point of `F` read through `routeBase` or `0`, and the explanations read from the first work
component. A programmed query point is swapped into the router ancilla, so the query register
holds `0`. -/
theorem isAlgebraicAt_routeAdv [NeZero m] [NeZero n] {E : Type} [DecidableEq E]
    {pt : ℕ → Fin (m * n * w) → Fin m} {ex : ℕ → Fin w → E} {inv : Fin m → E → Bool}
    {F : QAdv m n w q} (hF : IsAlgebraicAt pt ex inv F) (p : Fin m → Option (Fin n))
    (h0 : ∀ e, inv 0 e = false) (hpt : ∀ j < q, pt j = xPart m n w)
    (pt' : Fin (m * n * (w * (2 * (m * n)))) → Fin m)
    (hq : ∀ i, pt' i = pt q (routeBase p i) ∨ pt' i = 0) :
    IsAlgebraicAt (fun j => if j < q then xPart m n (w * (2 * (m * n))) else pt')
      (fun j u => ex j ((finProdEquiv w (2 * (m * n))).symm u).1) inv (routeAdv F p) := by
  refine ⟨fun j j' e hjj' => ?_, fun H j => ?_⟩
  · have hD := diagB_wPart_fst_eq_kr (m := m) (n := n) (c := 2 * (m * n))
      (fun z => decide (ex j z = e))
    have hlift : (liftU (ancE m n w (2 * (m * n))) (F.U j') : Matrix _ _ ℂ) *
        kr (ancE m n w (2 * (m * n)))
          (diagB fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) 1 =
        kr (ancE m n w (2 * (m * n)))
          (diagB fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) 1 *
          (liftU (ancE m n w (2 * (m * n))) (F.U j') : Matrix _ _ ℂ) := by
      rw [liftU_val, kr_mul, kr_mul, hF.fixed j j' e hjj', Matrix.mul_one]
    have hperm1 := permUnitary_mul_diagB_comm (routePerm (n := n) (w := w) (fun x => (p x).isSome))
      (fun k : Fin (m * n * (w * (2 * (m * n)))) =>
        decide (ex j ((finProdEquiv w (2 * (m * n))).symm (wPart k)).1 = e))
      (fun k => by rw [wPart_routePerm_fst])
    have hperm2 := permUnitary_mul_diagB_comm (routeIn (w := w) p)
      (fun k : Fin (m * n * (w * (2 * (m * n)))) =>
        decide (ex j ((finProdEquiv w (2 * (m * n))).symm (wPart k)).1 = e))
      (fun k => by
        rw [show routeIn (w := w) p = oraclePerm m n (w * (2 * (m * n))) (fun x => (p x).getD 0) *
          routePerm (n := n) (w := w) (fun x => (p x).isSome) from rfl, Equiv.Perm.mul_apply,
          wPart_oraclePerm_fst, wPart_routePerm_fst])
    rw [show (routeAdv F p).U j' = permUnitary (routePerm (n := n) (w := w)
        (fun x => (p x).isSome)) * liftU (ancE m n w (2 * (m * n))) (F.U j') *
        permUnitary (routeIn (w := w) p) from rfl, Submonoid.coe_mul, Submonoid.coe_mul]
    rw [hD] at hperm1 hperm2 ⊢
    have key : ∀ PR L PB D : Matrix (Fin (m * n * (w * (2 * (m * n)))))
        (Fin (m * n * (w * (2 * (m * n))))) ℂ,
        PR * D = D * PR → L * D = D * L → PB * D = D * PB →
          PR * L * PB * D = D * (PR * L * PB) := by
      intro PR L PB D h1 h2 h3
      calc PR * L * PB * D = PR * L * (D * PB) := by rw [Matrix.mul_assoc (PR * L), h3]
        _ = PR * (L * D) * PB := by simp only [Matrix.mul_assoc]
        _ = PR * (D * L) * PB := by rw [h2]
        _ = (PR * D) * L * PB := by simp only [Matrix.mul_assoc]
        _ = D * (PR * L * PB) := by rw [h1]; simp only [Matrix.mul_assoc]
    exact key _ _ _ _ hperm1 hlift hperm2
  · rw [prTrue_preChain_measProj, routeAdv_preChainU_state, trace_diagB_mul_permUnitary_conj]
    refine ENNReal.ofReal_eq_zero.mpr ?_
    refine trace_diagB_mul_kr_re_nonpos _ _ (F.init.psd.mul_mul_conjTranspose_same _) _ _
      (isAlgebraicAt_valid_re hF (progOracle p H) j) (fun k a ha hg => ?_)
    obtain ⟨t, rfl⟩ := (oracleIndex m n w).surjective k
    obtain ⟨⟨b1, b2⟩, rfl⟩ := (routeAncE m n).surjective a
    have hb : b1 = false ∧ b2.1 = 0 := by
      have h1 := ha
      simp only [routeAncState_apply] at h1
      by_contra hn
      exact h1 (ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hn)
    obtain ⟨rfl, hb2⟩ := hb
    rw [Function.comp_apply, ancE_finProdEquiv_routeAncE, wPart_routePerm_fst,
      wPart_ancRegIdx_fst] at hg
    rw [wPart_oracleIndex]
    split_ifs at hg with hj
    · rw [routePerm_ancRegIdx, xPart_ancRegIdx] at hg
      rw [hpt j hj, xPart_oracleIndex]
      unfold routeFun at hg
      by_cases hP : (p t.1.1).isSome
      · simp [hP, hb2, h0] at hg
      · simpa [hP] using hg
    · have hjq : (j : ℕ) = q := by omega
      rcases hq (routePerm (fun x => (p x).isSome)
        (ancRegIdx (routeAncE m n) (t, (false, b2)))) with h | h
      · rw [oracleIndex_eq_routeBase_routePerm] at h
        rw [h, hjq] at hg
        rw [hjq]
        exact hg
      · rw [h, h0] at hg
        exact absurd hg (by simp)

/-! ### The flattened signing adversary -/

/-- **Algebraic multi-round adversary.** The reading `ex` of the explanations on the work
register of `A`: the unitary `i` of the segment `s` commutes with the readings of the slots
before `s q + i`, and the projectors and answers of the round `s` (a deferred measurement in
the flattening) with the readings of the slots before `(s + 1) q`; for every round table `f`
and every oracle, the state of the multi-round run cut after the unitary of each query slot `j`
(`mrPrefixU`) has no weight on a basis state failing the test `inv` at its query point and its
explanation `ex j`, and the state of the flattened run `toQAdv A f` at the final slot has no
weight on a basis state failing the test at its point `pt` and its explanation. -/
structure MRAlgebraicAt [NeZero n] {c : ℕ} [NeZero c] {E : Type} [DecidableEq E] {w q k a : ℕ}
    (pt : ℕ → Fin (m * n * ancW c k w) → Fin m) (ex : ℕ → Fin w → E) (inv : Fin m → E → Bool)
    (A : QAdvMR m n w q k c a) : Prop where
  /-- The segment unitaries. -/
  seg : ∀ (s : Fin (k + 1)) (i : Fin (q + 1)),
    CommExpl ex ((s : ℕ) * q + i) (A.seg s i).1
  /-- The round projectors. -/
  roundP : ∀ (s : Fin k) (y : Fin c), CommExpl ex (((s : ℕ) + 1) * q) ((A.rounds s).P y)
  /-- The round answers. -/
  roundAns : ∀ (s : Fin k) (b : Fin a),
    CommExpl ex (((s : ℕ) + 1) * q) ((A.rounds s).ans b).1
  /-- The explanation at a query slot of the multi-round run, cut after the unitary at that
  slot (`mrPrefixU`), passes the test at the query point. -/
  valid : ∀ (f : Fin c → Fin a) (H : Fin m → Fin n) (j : Fin (flatQ q k q)),
    prTrue_Q (QComp.qbind (mrPrefixU (oracleQ m n w H) f k q (A.seg 0) (Fin.tail A.seg) A.rounds j)
      fun _ => measProj (diagB fun u : Fin (m * n * w) => inv (xPart m n w u) (ex j (wPart u)))
        (diagB_conjTranspose _) (diagB_mul_self _)) A.init = 0
  /-- The explanation at the final slot of the flattened run passes the test at its point. -/
  validFinal : ∀ (f : Fin c → Fin a) (H : Fin m → Fin n),
    prTrue_Q (QComp.qbind
      (preChain (oracleQ m n (ancW c k w) H) (flatQ q k q) (flatQ q k q) (toQAdv A f).U)
      fun _ => measProj (diagB fun k' : Fin (m * n * ancW c k w) =>
          inv (pt (flatQ q k q) k') (liftEx c k ex (flatQ q k q) (wPart k')))
        (diagB_conjTranspose _) (diagB_mul_self _)) (toQAdv A f).init = 0

/-- The head-tail form of an algebraic multi-round adversary satisfies `MRHFixed`. -/
theorem MRAlgebraicAt.mrhFixed [NeZero n] {c : ℕ} [NeZero c] {E : Type} [DecidableEq E]
    {w q k a : ℕ}
    {pt : ℕ → Fin (m * n * ancW c k w) → Fin m} {ex : ℕ → Fin w → E} {inv : Fin m → E → Bool}
    {A : QAdvMR m n w q k c a} (h : MRAlgebraicAt pt ex inv A) : MRHFixed ex A.toMRH where
  head i := commExpl_of_eq (by simp) (h.seg 0 i)
  tail s i := commExpl_of_eq (by rw [Fin.val_succ]; ring) (h.seg s.succ i)
  roundP s y := commExpl_of_eq (by ring) (h.roundP s y)
  roundAns s b := commExpl_of_eq (by ring) (h.roundAns s b)

/-- **The flattening of an algebraic multi-round adversary is algebraic**: at every round table
`f`, `toQAdv A f` satisfies `IsAlgebraicAt` at the reading `ex` lifted through the `k`
ancillas, with `flatQ q k q` query slots, when the point `pt` of each query slot is the query
point. The validity at a query slot is `MRAlgebraicAt.valid` through
`prTrue_preChain_toQAdv`. -/
theorem isAlgebraicAt_toQAdv [NeZero n] {c : ℕ} [NeZero c] {E : Type} [DecidableEq E] {w q k a : ℕ}
    {pt : ℕ → Fin (m * n * ancW c k w) → Fin m} {ex : ℕ → Fin w → E} {inv : Fin m → E → Bool}
    {A : QAdvMR m n w q k c a} (hA : MRAlgebraicAt pt ex inv A)
    (hpt : ∀ j : ℕ, j < flatQ q k q → pt j = xPart m n (ancW c k w)) (f : Fin c → Fin a) :
    IsAlgebraicAt pt (liftEx c k ex) inv (toQAdv A f) := by
  refine ⟨fun j j' e hjj' => flatten_commExpl f k A.toMRH ex hA.mrhFixed j' j hjj' e,
    fun H j => ?_⟩
  by_cases hj : (j : ℕ) < flatQ q k q
  · rw [hpt j hj]
    exact (prTrue_preChain_toQAdv A H f _ _ (liftK_diagB_xPart_liftEx c inv k ex j)
      ⟨j, hj⟩).trans (hA.valid f H ⟨j, hj⟩)
  · obtain rfl : j = Fin.last _ := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    exact hA.validFinal f H

end AlgebraicMoved

section FSAbortsAlgebraic

variable {m n w q : ℕ} [NeZero n]

/-- The points of the flattened signing adversary of `fsAbortSig` at the simulated outputs `o`:
the query point at each query slot; at the final slot, the verification point of the forgery
(`forgePoint`) where the no-message forger `fsNMA` keeps the forgery (its point is not an
accepted point of `o` and its message is not a round outcome), and the dummy point `0`
elsewhere. -/
def fsForgePt (κ : ℕ) [NeZero m] {Msg : Type} [Fintype Msg] [DecidableEq Msg] {T c a wd q k : ℕ}
    (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (o : Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) :
    ℕ → Fin (m * n * ancW c k wd) → Fin m :=
  fun j => if j < flatQ q k q then xPart m n (ancW c k wd)
    else fun i => if notAccFinal (κ := κ) P recom eX eY eQ A x o i &&
        decide (∀ r, (eQ.symm (roundOutcomes m n c i r)).1 ≠ (A.forge i).1)
      then forgePoint (fsAbortSig P κ Msg recom) eX A x i else 0

/-- **The moved no-message forger of an algebraic signing adversary is algebraic.** If the
signing adversary `A.run x` is algebraic (`MRAlgebraicAt`) at the points `fsForgePt`, a reading
`ex` of its work register and the test of `E`, the explanations of `E` are `ex` read through the
ancillas and `movedWork`, and no explanation fails the test of `E` at the dummy point `0`, then
the moved forger of `fsNMAh … ωe` is algebraic for `E`: `isAlgebraicAt_toQAdv`, then
`isAlgebraicAt_routeAdv`, then `isAlgebraicAt_moveAdv`. -/
theorem isAlgebraic_fsNMAh [NeZero m] {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    {κ T c a wd q k : ℕ} [NeZero c] {Ω : Type} (P : Sigma)
    (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand) (ωe : Ω × (Msg × Fin T → Fin κ → P.Ch))
    {Stmt Wit : Type} {rel : Stmt → Wit → Prop} {Rsp Expl : Type} [Fintype Rsp] [DecidableEq Expl]
    (E : SigmaQExpl Stmt Wit rel Rsp Expl m n (ancW c k wd * (2 * (m * n)) * m)) (st : Stmt)
    (ex : ℕ → Fin wd → Expl) (hE : ∀ j u, E.expl j u = liftEx c k ex j (movedWork u))
    (h0 : ∀ e, (E.live st 0 && !E.explains st 0 e) = false)
    (hA : MRAlgebraicAt (fsForgePt κ P recom eX eY eQ A x
      (fun y => pairSimOut P x fun i => (hs ωe.1 y i, ωe.2 y i))) ex
      (fun x' e => E.live st x' && !E.explains st x' e) (A.run x)) :
    IsAlgebraic E st (moveAdv (fsNMAh P recom eX eY eQ eA A x hs ωe).adv
      (nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe))) := by
  have h1 := isAlgebraicAt_toQAdv hA (fun j hj => by simp [fsForgePt, hj])
    (outTab P eQ eA fun y => pairSimOut P x fun i => (hs ωe.1 y i, ωe.2 y i))
  have hq : ∀ i, nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe) i =
      fsForgePt κ P recom eX eY eQ A x (fun y => pairSimOut P x fun i => (hs ωe.1 y i, ωe.2 y i))
        (flatQ q k q)
        (routeBase (accTab P eX eY eQ fun y => pairSimOut P x fun i => (hs ωe.1 y i, ωe.2 y i)) i) ∨
      nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe) i = 0 := by
    intro i
    left
    unfold nmaPoint fsNMAh fsNMA fsForgePt
    dsimp only
    split_ifs <;> simp_all [forgePoint]
  have h2 := isAlgebraicAt_routeAdv h1
    (accTab P eX eY eQ fun y => pairSimOut P x fun i => (hs ωe.1 y i, ωe.2 y i)) h0
    (fun j hj => by simp [fsForgePt, hj])
    (nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe)) hq
  have h3 := isAlgebraicAt_moveAdv h2
    (nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe))
    (fun j hj => by simp [hj]) (by simp)
  have hEx : E.expl = fun j u => liftEx c k ex j (movedWork u) :=
    funext fun j => funext fun u => hE j u
  unfold CatCrypt.Quantum.QROM.IsAlgebraic
  rw [hEx]
  exact h3

/-- **CMA to the relation with explanations for Fiat–Shamir with aborts with hints, at the key
`(x, w)`** (Aardal, Basso, Riepel, Theorem C.1 with Lemma C.3): with a protocol with
explanations `E ωe` for each no-message forger `fsNMAh … ωe` that accepts exactly its moved
forgeries (`hV`), whose explanations are a reading `ex` of the work register of the signing
adversary (`hE`) and whose test passes at the dummy point `0` (`h0`), and a signing adversary
algebraic at `ex` (`hA`), the winning probability of `A` is at most the average over `ωe` of
`(2 q' + 1)²` times the extractor's success plus `1/n`, with `q' = flatQ q k q`, plus the
hint-HVZK advantage and the reprogramming terms of `fsAborts_qcma_to_nma_hint_at`. -/
theorem fsAborts_qcma_expl_hint_at [NeZero m] {Msg : Type}
    [Fintype Msg] [DecidableEq Msg] {κ T c a wd q k : ℕ} [NeZero c] {Ω : Type} [Fintype Ω]
    (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt) (w : P.Wit)
    (hs : Ω → Msg × Fin T → Fin κ → P.SimRand)
    {Stmt Wit : Type} {rel : Stmt → Wit → Prop} {Rsp Expl : Type} [Fintype Rsp]
    [DecidableEq Rsp] [Fintype Expl] [DecidableEq Expl]
    (E : Ω × (Msg × Fin T → Fin κ → P.Ch) →
      SigmaQExpl Stmt Wit rel Rsp Expl m n (ancW c k wd * (2 * (m * n)) * m)) (st : Stmt)
    (hV : ∀ ωe x' θ j, (E ωe).verify st x' θ ((E ωe).resp j) =
      moveAcc (nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe))
        (nmaCheck (fsAbortSig P κ Msg recom) eY x (fsNMAh P recom eX eY eQ eA A x hs ωe))
        x' θ j)
    (ex : ℕ → Fin wd → Expl)
    (hE : ∀ ωe j u, (E ωe).expl j u = liftEx c k ex j (movedWork u))
    (h0 : ∀ ωe e, ((E ωe).live st 0 && !(E ωe).explains st 0 e) = false)
    (hA : ∀ ωe, MRAlgebraicAt (fsForgePt κ P recom eX eY eQ A x
      (fun y => pairSimOut P x fun i => (hs ωe.1 y i, ωe.2 y i))) ex
      (fun x' e => (E ωe).live st x' && !(E ωe).explains st x' e) (A.run x)) :
    ∑ R : Msg × Fin T → Fin κ → P.Rand,
        (Fintype.card (Msg × Fin T → Fin κ → P.Rand) : ℝ≥0∞)⁻¹ *
          ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
            prForge (fsAbortSig P κ Msg recom) eX eY eQ eA A (x, (x, w)) H R ≤
      ∑ ωe, (Fintype.card (Ω × (Msg × Fin T → Fin κ → P.Ch)) : ℝ≥0∞)⁻¹ *
          (((2 * flatQ q k q + 1 : ℕ) : ℝ≥0∞) ^ 2 *
            ((Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
              ∑ H : Fin m → Fin n, explEv (E ωe) (moveAdv (fsNMAh P recom eX eY eQ eA A x hs ωe).adv
                (nmaPoint (fsAbortSig P κ Msg recom) eX x (fsNMAh P recom eX eY eQ eA A x hs ωe)))
                H ((E ωe).evRel st) + (n : ℝ≥0∞)⁻¹)) +
        hintTabZKAdvantage P x w hs (fsProgWin (κ := κ) P recom eX eY eQ eA A x) +
        (k * (T * κ ^ 2 * P.commitDistAt x w) + T * κ * P.commitDistAt x w +
          2 * ((flatQ q k q + 1 : ℕ) : ℝ≥0∞) *
            ((T : ℝ≥0∞) * (κ * (P.rejCommitDistAt x w ⊔ P.commitDistAt x w))) ^ (1 / 2 : ℝ)) := by
  refine (fsAborts_qcma_to_nma_hint_at P recom eX eY eQ eA A x w hs).trans ?_
  gcongr
  unfold qNMAProgAdvantage
  gcongr with ωe
  exact prNMA_le_expl _ eX eY x _ (E ωe) st (hV ωe)
    (isAlgebraic_fsNMAh P recom eX eY eQ eA A x hs ωe (E ωe) st ex (hE ωe) (h0 ωe) (hA ωe))

end FSAbortsAlgebraic

end CatCrypt.Quantum.QROM
