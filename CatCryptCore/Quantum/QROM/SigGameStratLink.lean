/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStrat
public import CatCryptCore.Quantum.QROM.ProtocolAdaptive
public import CatCryptCore.Quantum.QROM.SigAdvNormalForm

/-!
# The strategy game of a forger without signing rounds

A general forger without signing rounds (`QAdvMRGen m n w q 0 c a` at each public key) is an
environment of the QROM interface (`QAdvMRGen.toStrat`) that reads its forgery by its last local
operation, a measurement of the computational basis `basisMeas` and the forgery of the measured
basis state (`forgeRead`). Its winning probability in the strategy game with no signing call is
its acceptance probability for the diagonal final test of the verifier, and its strategy
advantage at `k = 0` is the average of these acceptance probabilities over the key pair and the
oracle.

The classical challenger `rndSys` of a signer that runs its attempts in `signerRound` is the
challenger with fresh coins `coinSys` when the attempt of each message has the result law of a
function of uniform coins (`rndSys_signerRound_eq_coinSys`).

A measurement of the computational basis followed by a classical test `g` accepts with the
probability of the projector `diagB g` (`trace_basisMeas_test`, `trace_measureCP_withFinalB`):
the two instruments differ on their post-measurement states but have the same acceptance trace.

## Main definitions

* `basisMeas` — the measurement of the computational basis
* `forgeRead` — the forgery read after the run of a multi-round adversary

## Main results

* `cloop_loggedStrat_progStrat` — on an instruction list of queries the log stays empty
* `prForgeStrat_zero_eq_prOutMRGen` — the strategy game without signing calls is the
  acceptance probability of the diagonal final test of the verifier
* `qEUFCMAStrat_zero_eq_avg` — the strategy advantage at `k = 0` as an average of those
  probabilities
* `SignProg.runC_map` — the classical run of a mapped signer program
* `rndSys_signerRound_eq_coinSys` — the reading challenger of a signer with fresh coins is the
  challenger with fresh coins
* `prForgeGen_zero`, `qEUFCMAStrat_zero_eq_gen` — without signing rounds the game of a general
  forger is its strategy game
* `protoAttProg_expect`, `rndSys_protoSigner_eq_freshSys` — the protocol signer with fresh coins
  is the challenger of `protoSig` with fresh coins
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Measurements of the computational basis -/

section Basis

variable {d : ℕ}

variable (d) in
/-- The measurement of the computational basis: the outcome `b` projects onto the basis state
`b`. -/
def basisMeas : CPComp d (Fin d) :=
  CPComp.ofKraus (fun b => diagB fun i => decide (i = b)) (by
    simp only [diagB_conjTranspose, diagB_mul_self]
    exact sum_diagB_eq_one id)

/-- A measurement of the computational basis followed by the classical test `g` accepts with
the trace of the diagonal entries on which `g` holds. -/
theorem trace_basisMeas_test (g : Fin d → Bool) (M : Matrix (Fin d) (Fin d) ℂ) :
    ((CPComp.qbind (basisMeas d) fun b => CPComp.qpure (g b)).toQComp.branch true M).trace =
      ∑ i, if g i then M i i else 0 := by
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype]
  simp only [CPComp.toQComp_qpure, qpure_branch_apply, basisMeas, CPComp.toQComp_ofKraus,
    QComp.ofKraus_branch]
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : g b <;> simp [hb, trace_diagB_conj]

/-- The acceptance probability of a bind depends on its continuations only through the traces
of their accepting branches. -/
theorem prTrue_qbind_congr_trace {α : Type} (C : CPComp d α) (F G : α → CPComp d Bool)
    (h : ∀ x M, ((F x).toQComp.branch true M).trace = ((G x).toQComp.branch true M).trace)
    (ρ : DensityMatrix d) : (CPComp.qbind C F).prTrue ρ = (CPComp.qbind C G).prTrue ρ := by
  rw [← CPComp.bind_eq_qbind, ← CPComp.bind_eq_qbind, CPComp.prTrue_bind, CPComp.prTrue_bind]
  simp only [h]

/-- The accepting branch of a one-outcome operation followed by a test is the accepting branch
of the test on the output of the operation. -/
theorem branch_qbind_unit (U : CPComp d Unit) (K : Unit → CPComp d Bool)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    (CPComp.qbind U K).toQComp.branch true M =
      (K ()).toQComp.branch true (U.toQComp.branch () M) := by
  rw [CPComp.toQComp_qbind, qbind_unit_branch]

end Basis

/-! ## Instruction lists of queries -/

section Query

variable {d c a : ℕ}

/-- Every instruction of a segment is a query instruction. -/
theorem segInstrs_query : ∀ (q : ℕ) (U : Fin (q + 1) → CPComp d Unit),
    ∀ i ∈ segInstrs (c := c) (a := a) q U, ∃ V, i = MRInstr.query V
  | 0, _ => by simp [segInstrs]
  | q + 1, U => by
    intro i hi
    simp only [segInstrs, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨_, rfl⟩
    · exact segInstrs_query q _ i hi

/-- On an instruction list of queries the logged environment keeps its log: its run is the run
of the instruction list, with the log beside the final state. -/
theorem cloop_loggedStrat_progStrat {τ : Type} (st : τ → QROMEvent c → CPComp d (τ × QROMOut a))
    (l₀ : List (MRInstr d c a)) :
    ∀ (n : ℕ) (l : List (MRInstr d c a)), (∀ i ∈ l, ∃ V, i = MRInstr.query V) →
      ∀ (lg : List (Fin c)) (t : τ),
        cloop st (loggedStrat (progStrat l₀)) n ((l, lg), t) =
          CPComp.qbind (cloop st (progStrat l₀) n (l, t)) fun p =>
            CPComp.qpure ((p.1, lg), p.2) := by
  have hN : ∀ s, (loggedStrat (progStrat l₀)).next s = CPComp.qbind (progNext s.1) fun p =>
      CPComp.qpure ((p.1, logEvent s.2 p.2), p.2) := fun _ => rfl
  have hO : ∀ s o, (loggedStrat (progStrat l₀)).obs s o =
      CPComp.qbind (progObs s.1 o) fun z => CPComp.qpure (z, s.2) := fun _ _ => rfl
  have hPN : (progStrat l₀).next = progNext := rfl
  have hPO : (progStrat l₀).obs = progObs := rfl
  intro n
  induction n with
  | zero => intro l _ lg t; simp only [cloop, CPComp.qpure_qbind]
  | succ n ih =>
    intro l hl lg t
    cases l with
    | nil =>
      have ih' := ih [] (by simp)
      simp only [cloop, hN, hO, hPN, hPO, progNext, progObs, logEvent, ih', CPComp.qbind_assoc,
        CPComp.qpure_qbind]
    | cons i l =>
      obtain ⟨V, rfl⟩ := hl i List.mem_cons_self
      have ih' := ih l fun j hj => hl j (List.mem_cons_of_mem _ hj)
      simp only [cloop, hN, hO, hPN, hPO, progNext, progObs, logEvent, ih', CPComp.qbind_assoc,
        CPComp.qpure_qbind]

variable {m n w : ℕ} [NeZero n]

/-- Against the fixed challenger, the logged environment of an instruction list of queries
accepts with the probability of the instruction list whose acceptance measurement reads the
empty log. -/
theorem viewAcc_fixedSys_loggedStrat (H : Fin m → Fin n) (f : Fin c → Fin a)
    (l₀ : List (MRInstr (m * n * w) c a)) (hl : ∀ i ∈ l₀, ∃ V, i = MRInstr.query V)
    (ρ : DensityMatrix (m * n * w))
    (post : List (MRInstr (m * n * w) c a) × List (Fin c) → CPComp (m * n * w) Bool) :
    viewAcc (fixedSys (w := w) H f) (QStratAcc.mk (loggedStrat (progStrat l₀)) ρ post) =
      viewAcc (fixedSys (w := w) H f) (QStratAcc.mk (progStrat l₀) ρ fun z => post (z, [])) := by
  unfold viewAcc
  rw [qview_eq_cloop _ _ (fun _ _ => rfl), qview_eq_cloop _ _ (fun _ _ => rfl)]
  rw [show (loggedStrat (progStrat l₀)).init = (l₀, []) from rfl,
    show (loggedStrat (progStrat l₀)).rounds = (progStrat l₀).rounds from rfl,
    cloop_loggedStrat_progStrat _ _ _ _ hl]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  rfl

end Query

/-! ## Forgers without signing rounds -/

section Zero

variable {m n w q k c a T : ℕ} [NeZero m] [NeZero n] {Msg PK SK Sig X Y : Type}

omit [NeZero m] [NeZero n] in
/-- The accepting branch of the diagonal final measurement of `B.withFinalB g` has the trace of
the diagonal entries on which `g` holds. -/
theorem trace_measureCP_withFinalB (B : QAdvMRGen m n w q k c a) (g : Fin (m * n * w) → Bool)
    (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    ((B.withFinalB g).measureCP.toQComp.branch true M).trace = ∑ i, if g i then M i i else 0 := by
  rw [QAdvMRGen.measureCP, CPComp.toQComp_mk']
  exact trace_diagB_conj g M

omit [NeZero m] [NeZero n] in
/-- The forgery read after the run of `B`: its last local operation, the measurement of the
computational basis and the forgery `frg` of the measured basis state. -/
def forgeRead (B : QAdvMRGen m n w q k c a) (frg : Fin (m * n * w) → Msg × Sig) :
    CPComp (m * n * w) (Msg × Sig) :=
  CPComp.qbind (mrLast k (B.seg 0) (Fin.tail B.seg)) fun _ =>
    CPComp.qbind (basisMeas _) fun b => CPComp.qpure (frg b)

variable [DecidableEq Msg]

omit [NeZero m] in
/-- **The strategy game without signing calls.** A forger without rounds that reads its forgery
by `forgeRead` wins the strategy game with no signing call with the acceptance probability of
its run, with the answer `none` at every round, for the diagonal final test of the verifier. -/
theorem prForgeStrat_zero_eq_prOutMRGen (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : PK → QAdvMRGen m n w q 0 c a) (frg : Fin (m * n * w) → Msg × Sig) (ks : PK × SK)
    (H : Fin m → Fin n) :
    prForgeStrat S eX eY eQ eA (fun pk => (A pk).toStrat.strat) (fun pk => (A pk).init)
        (fun pk _ => forgeRead (A pk) frg) 0 ks H =
      prOutMRGen ((A ks.1).withFinalB fun b => S.verify (hashOf eX eY H) ks.1 (frg b).1 (frg b).2)
        H (fun _ => eA none) := by
  have hl := segInstrs_query (c := c) (a := a) q ((A ks.1).seg 0)
  rw [prForgeStrat_zero, prOutMRGen_eq_view]
  refine Eq.trans (viewAcc_fixedSys_loggedStrat H _ _ hl _ _) ?_
  unfold viewAcc
  refine prTrue_qbind_congr_trace _ _ _ (fun z M => ?_) _
  simp only [forgeRead, QAdvMRGen.toStrat, CPComp.qbind_assoc, CPComp.qpure_qbind]
  simp only [branch_qbind_unit, trace_basisMeas_test, trace_measureCP_withFinalB]
  simp [forgeWins]
  rfl

omit [NeZero m] in
/-- The strategy advantage of a forger without rounds, with no signing call, is the average
over the key pair and the oracle of the acceptance probability of the diagonal final test of
the verifier. -/
theorem qEUFCMAStrat_zero_eq_avg (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : PK → QAdvMRGen m n w q 0 c a) (frg : Fin (m * n * w) → Msg × Sig) :
    qEUFCMAStrat S eX eY eQ eA (fun pk => (A pk).toStrat.strat) (fun pk => (A pk).init)
        (fun pk _ => forgeRead (A pk) frg) 0 =
      ∑' ks, S.keygen ks * ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        prOutMRGen ((A ks.1).withFinalB fun b =>
          S.verify (hashOf eX eY H) ks.1 (frg b).1 (frg b).2) H (fun _ => eA none) := by
  simp only [qEUFCMAStrat, prForgeStrat_zero_eq_prOutMRGen]

end Zero

/-! ## The game of a general forger without signing rounds -/

section Gen

variable {m n w q c a T : ℕ} [NeZero n] {Msg PK SK Sig X Y : Type}

/-- Without rounds a diagonal final test `G` accepts with the sum of the real parts of the
diagonal entries on which `G` holds of the state after the queries; the round function does not
enter. -/
theorem prOutMRGen_withFinalB_zero (B : QAdvMRGen m n w q 0 c a) (G : Fin (m * n * w) → Bool)
    (H : Fin m → Fin n) (f : Fin c → Fin a) :
    prOutMRGen (B.withFinalB G) H f = ENNReal.ofReal (∑ i, if G i then
      (((chainG (oracleQ m n w H) q fun i => (B.seg 0 i).toQComp).branch () B.init.val) i i).re
        else 0) := by
  simp [prOutMRGen_eq_ofReal, mrChainG, QAdvMRGen.measure, QAdvMRGen.withFinalB,
    measProj_branch_true, trace_diagB_conj, Complex.re_sum, apply_ite]

variable [DecidableEq Msg] [Fintype Msg]

/-- **A general forger without signing rounds.** Its winning probability at a key pair, an oracle
table and a coin table is the acceptance probability of its run, with the answer `none` at every
round, for the diagonal final test of the verifier. -/
theorem prForgeGen_zero (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a) (A : QSigAdvGen m n w q 0 c a Msg PK Sig)
    (ks : PK × SK) (H : Fin m → Fin n) (R : Msg × Fin T → S.Coins) :
    prForgeGen S eX eY eQ eA A ks H R =
      prOutMRGen ((A.run ks.1).withFinalB fun b =>
        S.verify (hashOf eX eY H) ks.1 (A.forge b).1 (A.forge b).2) H (fun _ => eA none) := by
  have hpsd : ((chainG (oracleQ m n w H) q fun i => ((A.run ks.1).seg 0 i).toQComp).branch ()
      (A.run ks.1).init.val).PosSemidef :=
    QComp.branch_psd _ _ _ (A.run ks.1).init.psd
  simp only [prForgeGen, prOutAvoidMRGen_zero, prOutMRGen_withFinalB_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg fun μ _ => Finset.sum_nonneg fun i _ =>
    ite_nonneg (re_diag_nonneg hpsd i) le_rfl, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_and]

/-- **The strategy advantage of a general forger without signing rounds** is its EUF-CMA
advantage: the strategy of its run, read by `forgeRead`, with no signing call. -/
theorem qEUFCMAStrat_zero_eq_gen (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdvGen m n w q 0 c a Msg PK Sig) :
    qEUFCMAStrat S eX eY eQ eA (fun pk => (A.run pk).toStrat.strat) (fun pk => (A.run pk).init)
        (fun pk _ => forgeRead (A.run pk) A.forge) 0 = qEUFCMAAdvantageGen S eX eY eQ eA A := by
  have hc : (Fintype.card (Msg × Fin T → S.Coins) : ℝ≥0∞) *
      (Fintype.card (Msg × Fin T → S.Coins) : ℝ≥0∞)⁻¹ = 1 := by
    simp [ENNReal.mul_inv_cancel]
  simp only [qEUFCMAStrat_zero_eq_avg, qEUFCMAAdvantageGen, prForgeGen_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  refine tsum_congr fun ks => ?_
  rw [← mul_assoc (Fintype.card (Msg × Fin T → S.Coins) : ℝ≥0∞), hc, one_mul]

end Gen

/-! ## The reading challenger with fresh coins -/

section Link

variable {m n w c a : ℕ} {Ω : Type} [Fintype Ω]

/-- The classical run of a mapped program is the run of the program followed by the map. -/
theorem SignProg.runC_map {d : ℕ} {α β : Type} (f : α → β) (p : SignProg m n Ω α) :
    ∀ H : Fin m → Fin n, (p.map f).runC (d := d) H =
      CPComp.qbind (p.runC H) fun x => CPComp.qpure (f x) := by
  induction p with
  | ret x => intro H; simp [SignProg.map, SignProg.runC, CPComp.qpure_qbind]
  | read x k ih => intro H; simp [SignProg.map, SignProg.runC, ih]
  | write x v k ih => intro H; simp [SignProg.map, SignProg.runC, ih]
  | attempt μ hμ pt k ih =>
    intro H
    simp [SignProg.map, SignProg.runC, ih, CPComp.qbind, _root_.Quantum.SubInstrument.bind_assoc]

variable [NeZero n]

/-- **The reading challenger of a signer with fresh coins is the challenger with fresh coins.**
When the attempt of each message has the result law of `out μ ω` at a uniform `ω`, the
classical challenger `rndSys` of the signer that runs the attempts in `signerRound` is
`coinSys` of `out`. -/
theorem rndSys_signerRound_eq_coinSys {Co β Msg : Type} [Fintype Co] [Nonempty Co] {T : ℕ}
    (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (att : Msg → SignProg m n Ω (Option β)) (out : Msg → Co → Option β)
    (hout : ∀ μ g, (att μ).expect g H = ∑ ω, (cardLaw Co ω : ℝ≥0∞) * g (out μ ω)) (k : ℕ) :
    rndSys (w := w) H ((fun _ => none), k)
        (fun s y => signerRound eQ eA (fun μ f => (att μ).map f) .ret none s y) =
      coinSys (w := w) H eQ eA out k := by
  unfold rndSys coinSys
  congr 1
  funext s e
  congr 1
  cases e with
  | query => rfl
  | round y =>
    simp only [coinStep, signerRound]
    split
    · simp [SignProg.runC, CPComp.qpure_qbind]
    · split
      · simp [SignProg.runC, CPComp.qpure_qbind]
      · rw [SignProg.runC_map, CPComp.qbind_assoc]
        simp only [CPComp.qpure_qbind]
        exact runC_bind_eq_sampleLaw _ H (out _) (hout _) _

end Link

/-! ## The signer of a protocol with fresh coins -/

section Proto

variable {m n w c a T : ℕ} [NeZero n] (G : Protocol)

omit [NeZero n] in
/-- The values of the honest attempt against the hash of `H` solve their defining equations:
each entry is the hash at its point. -/
theorem honestVals_hashOf_eq (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (H : Fin m → Fin n)
    (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (e : Fin G.μ → G.Ch) (i : Fin G.μ) :
    G.honestVals (fun z => some (hashOf eX eY H z)) x w' μ r e i = hashOf eX eY H
      (G.key x w' μ r (G.honestVals (fun z => some (hashOf eX eY H z)) x w' μ r e) i) :=
  effVal_eq _ _ (G.key_causal x w' μ r) e i

omit [NeZero n] in
/-- Against the hash of `H` the values of the honest attempt do not depend on the default
values. -/
theorem honestVals_hashOf_congr (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (H : Fin m → Fin n)
    (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (e e' : Fin G.μ → G.Ch) :
    G.honestVals (fun z => some (hashOf eX eY H z)) x w' μ r e =
      G.honestVals (fun z => some (hashOf eX eY H z)) x w' μ r e' :=
  effVec_unique _ _ (G.key_causal x w' μ r) e' _ fun i =>
    honestVals_hashOf_eq G eX eY H x w' μ r e i

omit [NeZero n] in
/-- Setting the entry `idx` to the hash at its point keeps the defining equations of the entries
up to `idx`, when they hold below `idx`. -/
theorem update_hashOf_eq (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (H : Fin m → Fin n) (v : Fin G.μ → G.Ch) (idx : Fin G.μ)
    (hv : ∀ i : Fin G.μ, i.val < idx.val → v i = hashOf eX eY H (G.key x w' μ r v i))
    (i : Fin G.μ) (hi : i.val ≤ idx.val) :
    Function.update v idx (hashOf eX eY H (G.key x w' μ r v idx)) i = hashOf eX eY H
      (G.key x w' μ r (Function.update v idx (hashOf eX eY H (G.key x w' μ r v idx))) i) := by
  have hk : G.key x w' μ r (Function.update v idx (hashOf eX eY H (G.key x w' μ r v idx))) i =
      G.key x w' μ r v i := by
    exact G.key_causal x w' μ r _ _ i fun j hj => by grind [Function.update_of_ne, Fin.lt_def]
  rw [hk]
  rcases eq_or_ne i idx with rfl | h <;>
    grind [Function.update_self, Function.update_of_ne, Fin.ext_iff]

omit [NeZero n] in
/-- The reads of `entriesS` against `H`, from values whose entries before the remaining `j` are
the hash at their points, end in the values of the honest attempt against the hash of `H`. -/
theorem entriesS_expect (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α : Type} (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α)
    (g : α → ℝ≥0∞) (H : Fin m → Fin n) :
    ∀ (j : ℕ) (v : Fin G.μ → G.Ch), j ≤ G.μ →
      (∀ i : Fin G.μ, i.val < G.μ - j → v i = hashOf eX eY H (G.key x w' μ r v i)) →
        (entriesS G x w' μ r eX eY k j v).expect g H =
          (k (G.honestVals (fun z => some (hashOf eX eY H z)) x w' μ r v)).expect g H := by
  intro j
  induction j with
  | zero =>
    intro v _ hv
    have hvv : v = G.honestVals (fun z => some (hashOf eX eY H z)) x w' μ r v :=
      effVec_unique _ _ (G.key_causal x w' μ r) v v fun i => hv i (by omega)
    simp only [entriesS]
    rw [← hvv]
  | succ j ih =>
    intro v hj hv
    have hlt : G.μ - (j + 1) < G.μ := by omega
    have h := ih _ (by omega) fun i hi => update_hashOf_eq G x w' μ r eX eY H v
      ⟨G.μ - (j + 1), hlt⟩ (fun i' hi' => hv i' (by omega)) i (by simp; omega)
    simp only [entriesS, hlt, ↓reduceDIte, SignProg.expect]
    exact h.trans (by rw [honestVals_hashOf_congr G eX eY H x w' μ r _ v])

variable [NeZero G.μ]

omit [NeZero n] in
/-- **The attempt of the protocol signer has the result law of the signer with fresh coins.**
Run classically against `H`, `protoAttProg` returns the answer of `Protocol.signFn` at the hash
of `H` and uniform coins. -/
theorem protoAttProg_expect (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (g : Option G.Sig → ℝ≥0∞) (H : Fin m → Fin n) :
    (protoAttProg G x w' eX eY μ).expect g H =
      ∑ r, (cardLaw G.Rand r : ℝ≥0∞) * g (G.signFn (hashOf eX eY H) x w' μ r) := by
  simp only [protoAttProg, SignProg.expect]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [entriesS_expect G x w' μ r eX eY _ g H (G.μ - 1) _ (by omega) ?_]
  · simp [SignProg.expect, Protocol.signFn, honestVals_hashOf_congr G eX eY H x w' μ r _
      fun _ => Classical.arbitrary G.Ch]
  · intro i hi
    have := NeZero.pos G.μ
    exact update_hashOf_eq G x w' μ r eX eY H (vals₀ G) 0 (fun i' hi' => by simp at hi') i
      (by simp only [Fin.val_zero]; omega)

/-- **The reading challenger of the protocol signer is the challenger of `protoSig` with fresh
coins**: the classical challenger `rndSys` of `protoSigner` at `H` is `freshSys` of
`protoSig G` at the key pair `(x, w')`. -/
theorem rndSys_protoSigner_eq_freshSys (H : Fin m → Fin n) (x : G.Stmt) (w' : G.Wit)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (eA : Option G.Sig ≃ Fin a) (k : ℕ) :
    rndSys (w := w) H ((fun _ => none), k) (protoSigner G x w' eX eY eQ eA) =
      freshSys (w := w) H (protoSig G) eX eY eQ eA (x, w') k :=
  rndSys_signerRound_eq_coinSys H eQ eA _ _
    (fun μ g => protoAttProg_expect G x w' eX eY μ g H) k

end Proto

end CatCrypt.Quantum.QROM
