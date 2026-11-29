/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.AdaptiveReprogram
public import CatCryptCore.Quantum.QSysIndep
public import CatCryptCore.Quantum.QROM.FSAborts
public import CatCryptCore.Quantum.QROM.SigGame

/-!
# Fiat–Shamir with aborts with adaptive programming of the oracle

The abort probability `abortProbAt x w` of a Σ-protocol at the pair `(x, w)` is the
probability, over uniform prover randomness and a uniform challenge, that the response is
rejected; `attemptsAt κ x w = ∑_{i<κ} (abortProbAt x w)^i` is the expected number of executed
attempts of the `κ`-attempt signer, at most `κ` (`attemptsAt_le`) and at most `(1 − p)⁻¹` for
every bound `p` of the abort probability (`attemptsAt_le_inv`).

An adaptive signer programs the oracle at the attempts it executes only. The commitments of
the executed rejected attempts, `rejCom`, are the attempts before the first accepted one, all
`κ` when every attempt is rejected. A commitment `a` is among them with probability at most
`attemptsAt κ x w · commitDistAt x w` (`sum_mem_rejCom_le`): attempt `ℓ` is executed with
probability `p^ℓ` and has commitment `a` with probability at most `commitDistAt`. In
particular, both for the accepted outputs and for the output `none` (`rejected_mem_le`).

The challengers of the CMA-to-NMA step are compressed challengers whose signer keeps a record
of the rounds signed so far and the number of signing calls left (`SignerState`): a repeated
round is answered from the record and a round after the last call by `none`. Sign
(`fsSignSys`) reads the oracle at its attempt points and Prog (`fsProgSys`) programs fresh
uniform challenges there; both run the signer program `fsSigner`. Trans (`fsTransSys`) runs the
attempts at fresh challenges without reading the oracle and programs it at the accepted
transcript only; Sim (`fsSimSys`) does the same with simulated attempts. Sign and Prog differ by
at most `k κ · 2 √((T' + k κ) ε)` for an environment with `T'` activations (`fsSignToProg_le`),
and Trans and Sim are the same system under zero HVZK distance (`fsTransSys_eq_fsSimSys`).

## Main definitions

* `Sigma.abortProbAt` — the probability that one attempt is rejected
* `Sigma.attemptsAt` — the expected number of executed attempts of the `κ`-attempt signer
* `rejCom` — the commitments of the executed rejected attempts
* `cardLaw` — the uniform weights on a finite type
* `fsAttProg`, `fsSigner` — the attempts and the rounds of the signer as signer programs
* `SignerState`, `signerRound` — the state and the round of an adaptive signer
* `progOut`, `outStep` — programming at an accepted transcript, and the step of a challenger
  whose rounds draw coins and program their output
* `fsSignSys`, `fsProgSys`, `fsTransSys`, `fsSimSys` — the challengers Sign, Prog, Trans and
  Sim

## Main results

* `Sigma.attemptsAt_le`, `Sigma.attemptsAt_le_inv` — the two bounds of `attemptsAt`
* `sum_mem_rejCom_le` — a commitment is among the executed rejected ones with probability at
  most `attemptsAt κ x w · commitDistAt x w`
* `rejected_mem_le` — the same bound jointly with an accepted output and with the output `none`
* `fsAttProg_ops_le`, `fsAttProg_yields`, `fsAttProg_sparse`, `sum_cardLaw_point_le` — the
  operations, the results and the sparsity of the attempts
* `fsSignToProg_le` — Sign to Prog
* `sampleLaw_bind_comp_eq` — sampling depends only on the law of the function of the sample
  that the continuation reads
* `fsTransSys_eq_fsSimSys` — Trans = Sim

## References

* [Barbosa, Barthe, Doczkal, Don, Fehr, Grégoire, Huang, Hülsing, Lee, Wu — Fixing and
  Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium, CRYPTO 2023, ePrint
  2023/246], Lemma 5 and Section 4
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Crypto.FiatShamirROM.Sigma

variable (P : Sigma)

/-- The abort probability of `P` at the pair `(x, w)`: the fraction of prover
    randomness–challenge pairs whose response is rejected. -/
def abortProbAt (x : P.Stmt) (w : P.Wit) : ℝ≥0∞ :=
  (∑ u : P.Rand × P.Ch, if P.accept (P.respond x w u.1 u.2) = false then (1 : ℝ≥0∞) else 0) /
    (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞)

/-- The expected number of executed attempts of the `κ`-attempt signer at the pair `(x, w)`:
    attempt `i` is executed when the `i` attempts before it are rejected. -/
def attemptsAt (κ : ℕ) (x : P.Stmt) (w : P.Wit) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range κ, P.abortProbAt x w ^ i

variable {P}

/-- The number of rejected pairs is the abort probability times the number of pairs. -/
theorem abortProbAt_mul_card (x : P.Stmt) (w : P.Wit) :
    P.abortProbAt x w * (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞) =
      ∑ u : P.Rand × P.Ch, if P.accept (P.respond x w u.1 u.2) = false then (1 : ℝ≥0∞) else 0 :=
  ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- The abort probability is at most `1`. -/
theorem abortProbAt_le_one (x : P.Stmt) (w : P.Wit) : P.abortProbAt x w ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  calc _ ≤ ∑ _u : P.Rand × P.Ch, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun u _ => by split_ifs <;> simp
    _ = _ := by simp

/-- The expected number of executed attempts is at most `κ`. -/
theorem attemptsAt_le (κ : ℕ) (x : P.Stmt) (w : P.Wit) : P.attemptsAt κ x w ≤ κ := by
  calc P.attemptsAt κ x w ≤ ∑ _i ∈ Finset.range κ, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ zero_le (abortProbAt_le_one x w)
    _ = κ := by simp

/-- The expected number of executed attempts is at most `(1 − p)⁻¹` for every bound `p` of the
    abort probability. -/
theorem attemptsAt_le_inv (κ : ℕ) (x : P.Stmt) (w : P.Wit) {p : ℝ≥0∞}
    (hp : P.abortProbAt x w ≤ p) : P.attemptsAt κ x w ≤ (1 - p)⁻¹ := by
  calc P.attemptsAt κ x w ≤ ∑' i, P.abortProbAt x w ^ i := ENNReal.sum_le_tsum _
    _ = (1 - P.abortProbAt x w)⁻¹ := ENNReal.tsum_geometric _
    _ ≤ (1 - p)⁻¹ := ENNReal.inv_le_inv.mpr (tsub_le_tsub_left hp 1)

/-- The recursion of the expected number of attempts: one attempt, and with the abort
    probability the remaining `κ` attempts. -/
theorem attemptsAt_succ (κ : ℕ) (x : P.Stmt) (w : P.Wit) :
    P.attemptsAt (κ + 1) x w = 1 + P.abortProbAt x w * P.attemptsAt κ x w := by
  unfold attemptsAt
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp [pow_succ']

end CatCrypt.Crypto.FiatShamirROM.Sigma

namespace CatCrypt.Quantum.QROM

open CatCrypt.Crypto.FiatShamirROM

section Rejected

variable (P : Sigma)

/-- The commitments of the executed rejected attempts: the attempts before the first accepted
    one, all `κ` attempts when every attempt is rejected. The attempts after the accepted one
    are not executed. -/
def rejCom (x : P.Stmt) (w : P.Wit) : {κ : ℕ} → (Fin κ → P.Rand × P.Ch) → Finset P.Com
  | 0, _ => ∅
  | _ + 1, u => if (fsAttempt P x w (u 0).1 (u 0).2).isSome then ∅
    else insert (P.commit x w (u 0).1) (rejCom x w (Fin.tail u))

variable {P}

/-- `rejCom` of a vector with first entry `u0` and tail `v`. -/
theorem rejCom_cons (x : P.Stmt) (w : P.Wit) {κ : ℕ} (u0 : P.Rand × P.Ch)
    (v : Fin κ → P.Rand × P.Ch) :
    rejCom P x w (Fin.cons u0 v : Fin (κ + 1) → P.Rand × P.Ch) =
      if (fsAttempt P x w u0.1 u0.2).isSome then ∅
      else insert (P.commit x w u0.1) (rejCom P x w v) := by
  simp [rejCom]

/-- **The executed rejected commitments.** Among `κ` uniform attempts, the number with an
    executed rejected attempt of commitment `a` is at most `attemptsAt κ x w · commitDistAt x w`
    times the number of all. -/
theorem sum_mem_rejCom_le (x : P.Stmt) (w : P.Wit) (a : P.Com) : ∀ κ : ℕ,
    (∑ u : Fin κ → P.Rand × P.Ch, if a ∈ rejCom P x w u then (1 : ℝ≥0∞) else 0) ≤
      P.attemptsAt κ x w * P.commitDistAt x w * ∑ _u : Fin κ → P.Rand × P.Ch, (1 : ℝ≥0∞)
  | 0 => by simp [rejCom]
  | κ + 1 => by
    have ih := sum_mem_rejCom_le x w a κ
    set N := ∑ _v : Fin κ → P.Rand × P.Ch, (1 : ℝ≥0∞) with hN
    set C := ∑ v : Fin κ → P.Rand × P.Ch, (if a ∈ rejCom P x w v then (1 : ℝ≥0∞) else 0)
      with hC
    have hpt : ∀ u0 : P.Rand × P.Ch,
        ∑ v : Fin κ → P.Rand × P.Ch,
          (if a ∈ rejCom P x w (Fin.cons u0 v : Fin (κ + 1) → P.Rand × P.Ch) then
            (1 : ℝ≥0∞) else 0) ≤
          (if P.commit x w u0.1 = a then 1 else 0) * N +
            (if P.accept (P.respond x w u0.1 u0.2) = false then 1 else 0) * C := by
      intro u0
      simp only [rejCom_cons]
      cases h : fsAttempt P x w u0.1 u0.2 with
      | some t =>
        simp only [Option.isSome_some, ↓reduceIte, Finset.notMem_empty, Finset.sum_const_zero,
          ite_mul, one_mul, zero_mul, zero_le]
      | none =>
        rw [(fsAttempt_eq_none_iff _ _ _ _).mp h]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, one_mul, hN, hC,
          Finset.mul_sum, mul_one, Finset.mem_insert]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp_all
    rw [sum_fin_succ_cons, sum_fin_succ_cons (fun _ => (1 : ℝ≥0∞))]
    calc _ ≤ ∑ u0 : P.Rand × P.Ch, ((if P.commit x w u0.1 = a then 1 else 0) * N +
          (if P.accept (P.respond x w u0.1 u0.2) = false then 1 else 0) * C) :=
          Finset.sum_le_sum fun u0 _ => hpt u0
      _ = (∑ u0 : P.Rand × P.Ch, if P.commit x w u0.1 = a then (1 : ℝ≥0∞) else 0) * N +
          (∑ u0 : P.Rand × P.Ch,
            if P.accept (P.respond x w u0.1 u0.2) = false then (1 : ℝ≥0∞) else 0) * C := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
      _ ≤ P.commitDistAt x w * (∑ _u0 : P.Rand × P.Ch, (1 : ℝ≥0∞)) * N +
          P.abortProbAt x w * (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞) *
            (P.attemptsAt κ x w * P.commitDistAt x w * N) := by
          rw [Sigma.abortProbAt_mul_card]
          gcongr
          exact P.sum_commit_le x w a
      _ = P.attemptsAt (κ + 1) x w * P.commitDistAt x w *
          ∑ _u0 : P.Rand × P.Ch, N := by
          rw [Sigma.attemptsAt_succ]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          ring

/-- **The executed rejected commitments, jointly with the output** (BBD+23, the sets `S'` of
    Lemma 5). Among `κ` uniform attempts, the number with an accepted output and an executed
    rejected attempt of commitment `a`, and the number with the output `none` and such an
    attempt, are each at most `attemptsAt κ x w · commitDistAt x w` times the number of all. -/
theorem rejected_mem_le (x : P.Stmt) (w : P.Wit) (a : P.Com) (κ : ℕ) :
    (∑ u : Fin κ → P.Rand × P.Ch,
        (if (pairOut P x w u).isSome then (1 : ℝ≥0∞) else 0) *
          (if a ∈ rejCom P x w u then 1 else 0)) ≤
        P.attemptsAt κ x w * P.commitDistAt x w * ∑ _u : Fin κ → P.Rand × P.Ch, (1 : ℝ≥0∞) ∧
    (∑ u : Fin κ → P.Rand × P.Ch,
        (if pairOut P x w u = none then (1 : ℝ≥0∞) else 0) *
          (if a ∈ rejCom P x w u then 1 else 0)) ≤
        P.attemptsAt κ x w * P.commitDistAt x w * ∑ _u : Fin κ → P.Rand × P.Ch, (1 : ℝ≥0∞) := by
  refine ⟨le_trans ?_ (sum_mem_rejCom_le x w a κ), le_trans ?_ (sum_mem_rejCom_le x w a κ)⟩ <;>
    exact Finset.sum_le_sum fun u _ => by split_ifs <;> simp

end Rejected

/-! ## The adaptive challengers -/

section Challengers

open CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft)

open CatCrypt.Quantum _root_.Quantum
open scoped NNReal

variable {m n wd c a T : ℕ} [NeZero n] {Msg : Type}

/-- The uniform law on a finite type, as weights. -/
def cardLaw (Ω : Type) [Fintype Ω] : Ω → ℝ≥0 := fun _ => (Fintype.card Ω : ℝ≥0)⁻¹

/-- The uniform weights on a nonempty finite type sum to `1`. -/
theorem cardLaw_sum (Ω : Type) [Fintype Ω] [Nonempty Ω] : ∑ ω, cardLaw Ω ω = 1 := by
  simp [cardLaw]

variable (P : Sigma)

/-- The `i` remaining attempts of the Fiat–Shamir-with-aborts signer on the message `μ` as a
    signer program: an attempt draws the prover randomness `r`, obtains the value `v` of the
    oracle at the point `(μ, commit r)` encoded by `eX`, and continues with `k` at the
    transcript of challenge `eY.symm v` if its response is accepted, with the next attempt
    otherwise; after `i` rejected attempts it continues with `k none`. -/
def fsAttProg (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (μ : Msg) {α : Type} (k : Option (P.Ch × P.Resp) → SignProg m n P.Rand α) :
    ℕ → SignProg m n P.Rand α
  | 0 => k none
  | i + 1 => .attempt (cardLaw P.Rand) (cardLaw_sum P.Rand) (fun r => eX (μ, P.commit x w r))
      fun r v => if P.accept (P.respond x w r (eY.symm v)) then
          k (some (eY.symm v, P.respond x w r (eY.symm v)))
        else fsAttProg x w eX eY μ k i

/-- The state of an adaptive signer: the answers of the rounds signed so far and the number
    of signing calls left. -/
abbrev SignerState (c a : ℕ) := (Fin c → Option (Fin a)) × ℕ

/-- A round of an adaptive signer: a repeated round is answered from the record, a round after
    the last signing call is answered by `none`, and a fresh round runs `prog` on the decoded
    message, records its answer and decrements the number of calls left. -/
def signerRound {Ω β : Type} (eQ : Msg × Fin T ≃ Fin c) (eA : β ≃ Fin a)
    (prog : Msg → (β → (SignerState c a × Fin a)) → Ω) (ret : SignerState c a × Fin a → Ω)
    (none' : β) (s : SignerState c a) (y : Fin c) : Ω :=
  match s.1 y with
  | some b => ret (s, b)
  | none => if s.2 = 0 then ret (s, eA none') else
      prog (eQ.symm y).1 fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o)

/-- The Fiat–Shamir-with-aborts signer of the key `(x, w)` with `κ` attempts as a signer
    program over the compressed oracle. -/
def fsSigner (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a) (κ : ℕ)
    (s : SignerState c a) (y : Fin c) : SignProg m n P.Rand (SignerState c a × Fin a) :=
  signerRound eQ eA (fun μ f => fsAttProg P x w eX eY μ (fun o => .ret (f o)) κ) .ret none s y

/-- **Sign.** The compressed challenger whose Fiat–Shamir-with-aborts signer reads the oracle
    at its attempt points, with `k` signing calls. -/
def fsSignSys (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a) (κ k : ℕ) :
    QSys (Fin ((n + 1) ^ m)) (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * wd) :=
  signSys ((fun _ => none), k) (fsSigner P x w eX eY eQ eA κ)

/-- **Prog.** The compressed challenger whose Fiat–Shamir-with-aborts signer programs the
    oracle at its attempt points with fresh uniform challenges, with `k` signing calls. -/
def fsProgSys (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a) (κ k : ℕ) :
    QSys (Fin ((n + 1) ^ m)) (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * wd) :=
  progSys ((fun _ => none), k) (fsSigner P x w eX eY eQ eA κ)

/-- Programming the oracle at the accepted transcript of an output: the point `(μ, a)` encoded
    by `eX` is set to the challenge encoded by `eY`; nothing for the output `none`. -/
def progOut (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (μ : Msg) :
    Option (P.Com × P.Ch × P.Resp) →
      SubInstrument (Fin (m * n * wd) × Fin ((n + 1) ^ m)) (Fin (m * n * wd) × Fin ((n + 1) ^ m))
        Unit
  | some t => frameLeft (writeOp (eX (μ, t.1)) (eY t.2.1)) (Fin (m * n * wd))
  | none => SubInstrument.pure ()

/-- The step of a compressed challenger whose fresh rounds draw coins `ω` uniformly, output
    `out μ ω` and program the oracle at its accepted transcript only. -/
def outStep {Ω : Type} [Fintype Ω] [Nonempty Ω] (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (out : Ω → Option (P.Com × P.Ch × P.Resp)) (s : SignerState c a) :
    QROMEvent c → SubInstrument (Fin (m * n * wd) × Fin ((n + 1) ^ m))
      (Fin (m * n * wd) × Fin ((n + 1) ^ m)) (SignerState c a × QROMOut a)
  | .query => (cmpQuery m n wd).bind fun _ => SubInstrument.pure (s, .done)
  | .round y => signerRound eQ eA
      (fun μ f => (sampleLaw (cardLaw Ω) (cardLaw_sum Ω)).bind fun ω =>
        (progOut P eX eY μ (out ω)).bind fun _ =>
          SubInstrument.pure ((f ((out ω).map fun t => t.2)).1,
            .answer (f ((out ω).map fun t => t.2)).2))
      (fun r => SubInstrument.pure (r.1, .answer r.2)) none s y

/-- **Trans.** The compressed challenger whose signer runs the `κ` attempts at fresh uniform
    challenges without reading the oracle and programs it at the accepted transcript only. -/
def fsTransSys (κ : ℕ) (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a) (k : ℕ) :
    QSys (Fin ((n + 1) ^ m)) (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * wd) where
  init := ((fun _ => none), k)
  initReg := dbEmptyIdx m n
  step := outStep P eX eY eQ eA (Ω := Fin κ → P.Rand × P.Ch) (pairOut P x w)

/-- **Sim.** The compressed challenger whose signer runs `κ` simulated attempts and programs the
    oracle at the accepted simulated transcript only; it does not use the witness. -/
def fsSimSys (κ : ℕ) (x : P.Stmt) (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a) (k : ℕ) :
    QSys (Fin ((n + 1) ^ m)) (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * wd) where
  init := ((fun _ => none), k)
  initReg := dbEmptyIdx m n
  step := outStep P eX eY eQ eA (Ω := Fin κ → P.SimRand × P.Ch) (pairSimOut P x)

variable {P}

omit [NeZero n] in
/-- The attempts of `fsAttProg` add at most one operation each. -/
theorem fsAttProg_ops_le (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (μ : Msg) {α : Type} (k : Option (P.Ch × P.Resp) → SignProg m n P.Rand α)
    (hk : ∀ o, (k o).ops = 0) : ∀ i, (fsAttProg P x w eX eY μ k i).ops ≤ i
  | 0 => by simp [fsAttProg, hk]
  | i + 1 => by
    have ih := fsAttProg_ops_le x w eX eY μ k hk i
    simp only [fsAttProg, SignProg.ops, add_le_add_iff_right]
    refine Finset.sup_le fun p _ => ?_
    split_ifs
    · simp [hk]
    · exact ih

omit [NeZero n] in
/-- A value yielded by `fsAttProg` is yielded by its continuation at some output. -/
theorem fsAttProg_yields (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (μ : Msg) {α : Type} (k : Option (P.Ch × P.Resp) → SignProg m n P.Rand α)
    (b : α) : ∀ i, (fsAttProg P x w eX eY μ k i).Yields b → ∃ o, (k o).Yields b
  | 0 => fun h => ⟨none, h⟩
  | i + 1 => fun h => by
    obtain ⟨r, v, h⟩ := h
    by_cases hacc : P.accept (P.respond x w r (eY.symm v))
    · dsimp only at h
      rw [ite_eq_left hacc] at h
      exact ⟨_, h⟩
    · dsimp only at h
      rw [ite_eq_right hacc] at h
      exact fsAttProg_yields x w eX eY μ k b i h

/-- Every attempt point of the signer at the key `(x, w)` has probability at most the
    commitment distance. -/
theorem sum_cardLaw_point_le (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m) (μ : Msg)
    (z : Fin m) :
    ∑ r, (cardLaw P.Rand r : ℝ) * (if eX (μ, P.commit x w r) = z then 1 else 0) ≤
      (P.commitDistAt x w).toNNReal := by
  classical
  set a' := (eX.symm z).2 with ha'
  have hpt : ∀ r, (if eX (μ, P.commit x w r) = z then (1 : ℝ≥0) else 0) ≤
      if P.commit x w r = a' then 1 else 0 := fun r => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by rw [ha', ← h1, Equiv.symm_apply_apply]) h2
    · exact zero_le
    · exact le_rfl
  have hμ : (PMF.uniformFintype P.Rand).toOuterMeasure {r | P.commit x w r = a'} =
      ∑ r : P.Rand, ((cardLaw P.Rand r : ℝ≥0) : ℝ≥0∞) *
        ((if P.commit x w r = a' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : P.commit x w r = a' <;> simp [cardLaw, h,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := P.Rand)))]
  have hle : ((∑ r, cardLaw P.Rand r * (if eX (μ, P.commit x w r) = z then (1 : ℝ≥0) else 0) :
      ℝ≥0) : ℝ≥0∞) ≤ P.commitDistAt x w := by
    refine le_trans ?_ (le_iSup (fun a : P.Com =>
      (PMF.uniformFintype P.Rand).toOuterMeasure {r | P.commit x w r = a}) a')
    rw [hμ, ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [ENNReal.coe_mul]
    gcongr
    exact hpt r
  have htop : P.commitDistAt x w ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun a => ?_)
    rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe (PMF.uniformFintype P.Rand)]
    exact ENNReal.tsum_le_tsum fun r => Set.indicator_le_self _ _ r
  have h2 := ENNReal.toNNReal_mono htop hle
  rw [ENNReal.toNNReal_coe] at h2
  have h3 := NNReal.coe_le_coe.mpr h2
  push_cast at h3
  convert h3 using 2 with r <;> first | rfl | (split_ifs <;> simp)

omit [NeZero n] in
/-- The attempts of `fsAttProg` are sparse at the commitment distance. -/
theorem fsAttProg_sparse (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (μ : Msg) {α : Type} (k : Option (P.Ch × P.Resp) → SignProg m n P.Rand α)
    (hk : ∀ o, (k o).Sparse (P.commitDistAt x w).toNNReal) :
    ∀ i, (fsAttProg P x w eX eY μ k i).Sparse (P.commitDistAt x w).toNNReal
  | 0 => hk none
  | i + 1 => ⟨sum_cardLaw_point_le x w eX μ, fun r v => by
      have ih := fsAttProg_sparse x w eX eY μ k hk i
      dsimp only
      split_ifs
      · exact hk _
      · exact ih⟩

/-- **Sign to Prog for Fiat–Shamir with aborts** (BBD+23, Lemma 3 summed over the attempts).
    For an environment with `T'` activations, the acceptance probabilities against Sign and
    Prog with `k` signing calls of `κ` attempts differ by at most `k κ · 2 √((T' + k κ) ε)`,
    `ε = commitDistAt x w`. -/
theorem fsSignToProg_le {ζ : Type} (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (κ k : ℕ) (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * wd)) :
    absDiff (viewAcc (fsSignSys (wd := wd) P x w eX eY eQ eA κ k) G)
        (viewAcc (fsProgSys (wd := wd) P x w eX eY eQ eA κ k) G) ≤
      ((κ * k : ℕ) : ℝ≥0∞) * reprogCost (P.commitDistAt x w).toNNReal (G.strat.rounds + κ * k) := by
  refine signToProg_le (w := wd) _ _ _ ?_ (fun s : SignerState c a => κ * s.2) ?_ G
  · intro s y
    unfold fsSigner signerRound
    split
    · exact trivial
    · split_ifs
      · exact trivial
      · refine fsAttProg_sparse x w eX eY _ _ (fun _ => ?_) κ
        exact trivial
  · intro s y r hr
    rcases hs : s.1 y with _ | b
    · by_cases h0 : s.2 = 0
      · simp only [fsSigner, signerRound, hs, h0, ↓reduceIte, SignProg.Yields] at hr ⊢
        subst hr
        simp [SignProg.ops, h0]
      · simp only [fsSigner, signerRound, hs, h0, ↓reduceIte] at hr ⊢
        obtain ⟨o, ho⟩ := fsAttProg_yields x w eX eY _ _ r κ hr
        simp only [SignProg.Yields] at ho
        subst ho
        have hops := fsAttProg_ops_le x w eX eY (eQ.symm y).1
          (fun o => SignProg.ret (((Function.update s.1 y (some (eA o)), s.2 - 1), eA o)))
          (fun _ => rfl) κ
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hj] at hops ⊢
        simp only [Nat.succ_sub_one]
        grind
    · simp only [fsSigner, signerRound, hs, SignProg.Yields] at hr ⊢
      subst hr
      simp [SignProg.ops]

/-- Drawing from two laws and running a family on a function of the sample gives the same
    subinstrument when the two functions of the samples have the same law. -/
theorem sampleLaw_bind_comp_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {Ω Ω' γ β : Type} [Fintype Ω] [Fintype Ω'] (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (μ' : Ω' → ℝ≥0) (hμ' : ∑ ω, μ' ω = 1) (f : Ω → γ) (f' : Ω' → γ)
    (hlaw : ∀ g : γ → ℝ≥0∞, ∑ ω, (μ ω : ℝ≥0∞) * g (f ω) = ∑ ω, (μ' ω : ℝ≥0∞) * g (f' ω))
    (K : γ → SubInstrument A B β) :
    (sampleLaw μ hμ).bind (fun ω => K (f ω)) = (sampleLaw μ' hμ').bind (fun ω => K (f' ω)) := by
  classical
  have hfib : ∀ o, ∑ ω ∈ Finset.univ.filter (fun ω => f ω = o), μ ω =
      ∑ ω ∈ Finset.univ.filter (fun ω => f' ω = o), μ' ω := by
    intro o
    have h := hlaw fun o' => if o' = o then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_ite, Finset.sum_ite] at h
    simp only [Finset.sum_const_zero, add_zero] at h
    exact_mod_cast h
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  simp only [SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype,
    sampleLaw_branch, map_smul]
  set t := Finset.univ.image f ∪ Finset.univ.image f' with ht
  have hsplit : ∀ {Ω₀ : Type} [Fintype Ω₀] (ν : Ω₀ → ℝ≥0) (f₀ : Ω₀ → γ),
      (∀ ω, f₀ ω ∈ t) →
      ∑ ω, (((ν ω : ℝ) : ℂ)) • (K (f₀ ω)).branch b ρ =
        ∑ o ∈ t, (((∑ ω ∈ Finset.univ.filter (fun ω => f₀ ω = o), ν ω : ℝ≥0) : ℝ) : ℂ) •
          (K o).branch b ρ := by
    intro Ω₀ _ ν f₀ hmap
    rw [← Finset.sum_fiberwise_of_maps_to (g := f₀) (t := t) (fun ω _ => hmap ω)]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [NNReal.coe_sum, Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
  rw [hsplit μ f (fun ω => by simp [ht]), hsplit μ' f' (fun ω => by simp [ht])]
  simp only [hfib]

variable (P) in
/-- **Trans = Sim** under zero HVZK distance at the key: the challenger whose signer runs the
    honest attempts at fresh challenges and the challenger whose signer runs the simulated
    attempts are the same system, since the outputs of one signing call have the same law
    (`fsAborts_attempts_sim_eq`). -/
theorem fsTransSys_eq_fsSimSys {x : P.Stmt} {w : P.Wit} (hzk : P.hvzkDistAt x w = 0) (κ : ℕ)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a) (k : ℕ) :
    fsTransSys (wd := wd) P κ x w eX eY eQ eA k = fsSimSys P κ x eX eY eQ eA k := by
  have hlaw : ∀ g : Option (P.Com × P.Ch × P.Resp) → ℝ≥0∞,
      ∑ u, (cardLaw (Fin κ → P.Rand × P.Ch) u : ℝ≥0∞) * g (pairOut P x w u) =
        ∑ u, (cardLaw (Fin κ → P.SimRand × P.Ch) u : ℝ≥0∞) * g (pairSimOut P x u) := by
    intro g
    have h := fsAborts_attempts_sim_eq hzk κ g
    simp only [cardLaw,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin κ → P.Rand × P.Ch))),
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr
        (Fintype.card_ne_zero (α := Fin κ → P.SimRand × P.Ch))), ENNReal.coe_natCast]
    exact h
  unfold fsTransSys fsSimSys
  congr 1
  funext s e
  cases e with
  | query => rfl
  | round y =>
    unfold outStep
    dsimp only
    congr 1
    funext μ f
    have h := sampleLaw_bind_comp_eq (A := Fin (m * n * wd) × Fin ((n + 1) ^ m))
      (B := Fin (m * n * wd) × Fin ((n + 1) ^ m)) _ (cardLaw_sum _) _ (cardLaw_sum _) _ _ hlaw
      fun o => (progOut (wd := wd) P eX eY μ o).bind fun _ =>
        SubInstrument.pure ((f (o.map fun t => t.2)).1, QROMOut.answer (f (o.map fun t => t.2)).2)
    exact h

end Challengers

end CatCrypt.Quantum.QROM
