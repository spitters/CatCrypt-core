/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FSAbortsLossy
public import CatCryptCore.Quantum.QROM.FSAbortsAdaptive
public import CatCryptCore.Quantum.QROM.QSearch

/-!
# Fiat–Shamir with aborts: the key hop after CMA to NMA

The CMA-to-NMA step of Fiat–Shamir with aborts (`fsAborts_qcma_to_nma`) yields the no-message
adversary `fsNMA … x`, which depends on the statement `x`. The key hop of this module replaces
the real statement distribution by another one for such a statement-dependent family: the
distinguisher `B_keyQ` runs `B_lossyQ` with the family evaluated at its input statement.

At the second distribution the no-message advantage is bounded in two ways: by the lossy
bound on a set `G` of good statements plus the mass outside `G`, and by a search game with
superposition access to a hash, into which accepted forgeries map (SelfTargetMSIS for
lattice instances). The guessing probability of the commitment given rejection is at most the
commitment distance divided by the abort probability.

## Main definitions

* `B_keyQ` — the distinguisher without oracle access of the key hop for a statement-dependent
  no-message adversary
* `qSearchROAdv` — the success probability in a search game whose winning relation reads a
  uniform hash to which the algorithm has superposition access

## Main results

* `qStdAcc_B_keyQ` — the acceptance probability of `B_keyQ` is the no-message advantage
* `nma_key_hop_le` — the key hop: the expected no-message advantage under `D₀` is at most
  `qDistAdv D₀ D₁ (B_keyQ …)` plus the expected advantage under `D₁`
* `fsAborts_nma_lossy_good_le` — the lossy bound `(2q + 1)² ε_ls` on the good set plus the
  probability of leaving it
* `sdExp_qNMA_le_qSearchRO` — a no-message forger whose accepted forgeries map to winning
  answers is a search algorithm with at least its success probability
* `fsAborts_qcma_key_hop` — CMA to NMA followed by the key hop, generic in the Σ-protocol
* `Sigma.rejCommitDistAt_mul_abortProbAt_le`, `Sigma.rejCommitDistAt_le_div` — the guessing
  probability of the commitment given rejection is at most `commitDistAt / abortProbAt`

## References

* [Kiltz, Lyubashevsky, Schaffner — A Concrete Treatment of Fiat-Shamir Signatures in the
  Quantum Random-Oracle Model, EUROCRYPT 2018]
* [Barbosa et al. — Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and
  Dilithium, CRYPTO 2023]
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Crypto.FiatShamirROM.Sigma

variable {P : Sigma}

/-- The guessing probability of the commitment given rejection, times the abort probability,
    is at most the commitment distance. -/
theorem rejCommitDistAt_mul_abortProbAt_le (x : P.Stmt) (w : P.Wit) :
    P.rejCommitDistAt x w * P.abortProbAt x w ≤ P.commitDistAt x w := by
  set D := ∑ u : P.Rand × P.Ch,
    if P.accept (P.respond x w u.1 u.2) = false then (1 : ℝ≥0∞) else 0 with hD
  have hab : P.abortProbAt x w = D / (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞) := rfl
  by_cases hD0 : D = 0
  · have h0 : P.abortProbAt x w = 0 := by
      rw [hab, hD0, ENNReal.zero_div]
    simp [h0]
  have hDtop : D ≠ ⊤ := ENNReal.sum_ne_top.mpr fun u _ => by split_ifs <;> simp
  have hCh : (Fintype.card P.Ch : ℝ≥0∞) ≠ 0 := by
    intro h0
    have : IsEmpty P.Ch := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    exact hD0 (by simp [hD])
  rw [hab]
  unfold rejCommitDistAt
  rw [← hD, ENNReal.iSup_mul]
  refine iSup_le fun a => ?_
  set c := ∑ r : P.Rand, if P.commit x w r = a then (1 : ℝ≥0∞) else 0 with hc
  set N := ∑ u : P.Rand × P.Ch, if P.accept (P.respond x w u.1 u.2) = false ∧
      P.commit x w u.1 = a then (1 : ℝ≥0∞) else 0 with hNdef
  have hN : N ≤ c * Fintype.card P.Ch := by
    calc N ≤ ∑ u : P.Rand × P.Ch, if P.commit x w u.1 = a then (1 : ℝ≥0∞) else 0 :=
          Finset.sum_le_sum fun u _ => by split_ifs <;> simp_all
      _ = c * Fintype.card P.Ch := by
          rw [hc, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
  have hcd : c / Fintype.card P.Rand ≤ P.commitDistAt x w := by
    refine le_iSup_of_le a (le_of_eq ?_)
    rw [PMF.toOuterMeasure_uniformFintype_apply, hc]
    simp [Fintype.card_subtype, Finset.sum_boole]
  calc N / D * (D / (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞))
      = N / (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc D⁻¹,
          ENNReal.inv_mul_cancel hD0 hDtop, one_mul]
    _ ≤ c * Fintype.card P.Ch / (Fintype.card (P.Rand × P.Ch) : ℝ≥0∞) := by gcongr
    _ = c / Fintype.card P.Rand := by
        rw [Fintype.card_prod, Nat.cast_mul,
          ENNReal.mul_div_mul_right _ _ hCh (ENNReal.natCast_ne_top _)]
    _ ≤ P.commitDistAt x w := hcd

/-- The guessing probability of the commitment given rejection is at most the commitment
    distance divided by the abort probability. -/
theorem rejCommitDistAt_le_div (x : P.Stmt) (w : P.Wit) (h : P.abortProbAt x w ≠ 0) :
    P.rejCommitDistAt x w ≤ P.commitDistAt x w / P.abortProbAt x w :=
  (ENNReal.le_div_iff_mul_le (Or.inl h)
    (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top (abortProbAt_le_one x w)))).mpr
    (rejCommitDistAt_mul_abortProbAt_le x w)

end CatCrypt.Crypto.FiatShamirROM.Sigma

namespace CatCrypt.Quantum.QROM

open CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum CatCrypt.Prob

section KeyHop

variable {m n w q κ : ℕ} {Msg PK SK Sig X Y : Type} [NeZero m] [NeZero n]

omit [NeZero m] in
/-- The no-message winning probability is at most `1`. -/
theorem prNMA_le_one (S : QROMSig Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (pk : PK) (B : QNMAAdv m n w q Msg Sig) : prNMA S eX eY pk B ≤ 1 := by
  unfold prNMA
  calc _ ≤ ∑ _H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * 1 := by
        gcongr with H
        exact prOut_le_one _ _
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact ENNReal.mul_inv_le_one _

omit [NeZero m] in
/-- The no-message advantage is at most `1`. -/
theorem qNMAProgAdvantage_le_one {Ω : Type} [Fintype Ω] (S : QROMSig Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (pk : PK) (B : Ω → QNMAAdv m n w q Msg Sig) :
    qNMAProgAdvantage S eX eY pk B ≤ 1 := by
  unfold qNMAProgAdvantage
  calc _ ≤ ∑ _ω : Ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ * 1 := by
        gcongr with ω
        exact prNMA_le_one _ _ _ _ _
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact ENNReal.mul_inv_le_one _

/-- The distinguisher of the key hop for a no-message adversary `B pk` that depends on the
    public key: on the public key `pk` it runs `B_lossyQ` with the family `B pk`. It has no
    oracle access. -/
def B_keyQ (S : QROMSig Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (PD : PolyData (Fin m) (Fin n)) (K : ℕ) {Ω : Type} (B : PK → Ω → QNMAAdv m n w q Msg Sig) :
    QStdDist (Ω × (Fin K → PD.F)) PK m n w :=
  fun pk c => B_lossyQ S eX eY PD K (B pk) pk c

/-- For `K ≥ 2 (q + 1)` the acceptance probability of `B_keyQ` at `pk` is the no-message
    advantage of `B pk` at `pk`. -/
theorem qStdAcc_B_keyQ {Ω : Type} [Fintype Ω] (S : QROMSig Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (PD : PolyData (Fin m) (Fin n)) {K : ℕ}
    (hK : 2 * (q + 1) ≤ K) (B : PK → Ω → QNMAAdv m n w q Msg Sig) (pk : PK) :
    qStdAcc (B_keyQ S eX eY PD K B) pk = qNMAProgAdvantage S eX eY pk (B pk) :=
  qStdAcc_B_lossyQ S eX eY PD hK (B pk) pk

/-- The key hop: the expected no-message advantage of the statement-dependent adversary under
    `D₀` is at most the advantage of `B_keyQ` in distinguishing `D₀` from `D₁`, plus the
    expected advantage under `D₁`. -/
theorem nma_key_hop_le {Ω : Type} [Fintype Ω] (S : QROMSig Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (PD : PolyData (Fin m) (Fin n)) {K : ℕ}
    (hK : 2 * (q + 1) ≤ K) (B : PK → Ω → QNMAAdv m n w q Msg Sig) (D₀ D₁ : SDistr PK) :
    sdExp D₀ (fun x => qNMAProgAdvantage S eX eY x (B x)) ≤
      qDistAdv D₀ D₁ (B_keyQ S eX eY PD K B) +
        sdExp D₁ (fun x => qNMAProgAdvantage S eX eY x (B x)) := by
  have hE : qStdAcc (B_keyQ S eX eY PD K B) = fun x => qNMAProgAdvantage S eX eY x (B x) :=
    funext (qStdAcc_B_keyQ S eX eY PD hK B)
  have h := (absDiff_le_iff.mp (le_refl (qDistAdv D₀ D₁ (B_keyQ S eX eY PD K B)))).1
  rw [qDistAdv, hE] at h
  rw [qDistAdv, hE, add_comm]
  exact h

open Classical in
/-- The lossy bound with a set `G` of good statements: under `D₁` the expected no-message
    advantage is at most `(2q + 1)² ε_ls` plus the probability that the statement is not in
    `G`; the lossiness hypothesis is required on `G` only. -/
theorem fsAborts_nma_lossy_good_le {Ω : Type} [Fintype Ω] (P : Sigma)
    (recom : P.Stmt → P.Ch → P.Resp → P.Com) (D₁ : SDistr P.Stmt) (G : Set P.Stmt)
    (ε_ls : ℝ≥0∞)
    (hls : ∀ x ∈ G, ∀ a,
      ((Finset.univ.filter fun e : P.Ch => ∃ z, P.verify x a e z = true).card : ℝ≥0∞) ≤
        ε_ls * Fintype.card P.Ch)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n)
    (B : P.Stmt → Ω → QNMAAdv m n w q Msg (P.Ch × P.Resp)) :
    sdExp D₁ (fun x => qNMAProgAdvantage (fsAbortSig P κ Msg recom) eX eY x (B x)) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0∞) ^ 2 * ε_ls + sdExp D₁ (fun x => if x ∈ G then 0 else 1) := by
  set c : ℝ≥0∞ := ((2 * q + 1 : ℕ) : ℝ≥0∞) ^ 2 * ε_ls with hc
  have hpt : ∀ x, qNMAProgAdvantage (fsAbortSig P κ Msg recom) eX eY x (B x) ≤
      c + (if x ∈ G then 0 else 1) := by
    intro x
    by_cases hx : x ∈ G
    · simp only [hx, ↓reduceIte, add_zero]
      exact fsAborts_nma_le_lossy P recom x ε_ls (hls x hx) eX eY (B x)
    · simp only [hx, ↓reduceIte]
      exact (qNMAProgAdvantage_le_one _ eX eY x (B x)).trans le_add_self
  have hmass : ∑' x, D₁ (some x) * c ≤ c := by
    calc ∑' x, D₁ (some x) * c = (∑' x, D₁ (some x)) * c := ENNReal.tsum_mul_right
      _ ≤ 1 * c := by
          gcongr
          exact (tsum_comp_le_tsum_of_injective (Option.some_injective _) _).trans_eq
            D₁.tsum_coe
      _ = c := one_mul _
  unfold sdExp
  calc ∑' x, D₁ (some x) * qNMAProgAdvantage (fsAbortSig P κ Msg recom) eX eY x (B x)
      ≤ ∑' x, D₁ (some x) * (c + (if x ∈ G then 0 else 1)) :=
        tsum_le_tsum fun x => by gcongr; exact hpt x
    _ = ∑' x, D₁ (some x) * c + ∑' x, D₁ (some x) * (if x ∈ G then 0 else 1) := by
        simp only [mul_add]
        exact tsum_add
    _ ≤ c + ∑' x, D₁ (some x) * (if x ∈ G then 0 else 1) := by
        gcongr

/-- The success probability in a search game whose winning relation reads a hash: on the
    instance `i` from `gen`, uniform coins `ω` and a uniform hash `H`, the algorithm
    `B i ω` runs with superposition access to `H` and the basis state `j` of its register is
    read as the answer `out i ω j`; it wins when the answer is present and `win i H` holds of
    it. -/
def qSearchROAdv {I Ans Ω : Type} [Fintype Ω] (gen : SDistr I)
    (win : I → (Fin m → Fin n) → Ans → Bool) (B : I → Ω → QAdv m n w q)
    (out : I → Ω → Fin (m * n * w) → Option Ans) : ℝ≥0∞ :=
  sdExp gen fun i => ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ *
    ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
      prOut ((B i ω).withFinalB fun j => (out i ω j).elim false (win i H)) H

omit [NeZero m] in
/-- A no-message forger whose accepted forgeries map to winning answers is a search algorithm:
    the expected no-message advantage at the statements of the instances is at most the success
    probability of the forger's runs in the search game, the forgery mapped by `ans`. -/
theorem sdExp_qNMA_le_qSearchRO {I Ans Ω : Type} [Fintype Ω] (S : QROMSig Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (gen : SDistr I) (stmt : I → PK)
    (win : I → (Fin m → Fin n) → Ans → Bool) (ans : I → Msg × Sig → Ans)
    (hwin : ∀ i H f, S.verifyH (hashOf eX eY H) (stmt i) f.1 f.2 = true →
      win i H (ans i f) = true)
    (B : PK → Ω → QNMAAdv m n w q Msg Sig) :
    sdExp gen (fun i => qNMAProgAdvantage S eX eY (stmt i) (B (stmt i))) ≤
      qSearchROAdv gen win (fun i ω => (B (stmt i) ω).adv)
        (fun i ω j => ((B (stmt i) ω).forge j).map (ans i)) := by
  unfold qSearchROAdv sdExp
  refine tsum_le_tsum fun i => ?_
  gcongr
  dsimp only
  unfold qNMAProgAdvantage prNMA
  gcongr with ω _ H _
  rw [prOut_withFinalB_eq_prOutW, prOut_withFinalB_eq_prOutW]
  refine ENNReal.ofReal_le_ofReal (prOutW_mono _ (fun j => ?_) H)
  cases hf : (B (stmt i) ω).forge j with
  | none => simp [nmaTest, hf]
  | some f =>
    by_cases hv : S.verifyH (hashOf eX eY H) (stmt i) f.1 f.2 = true
    · simp [nmaTest, hf, hv, hwin i H f hv]
    · simp [nmaTest, hf, hv]
      grind

/-- The expectation of a function of the public key over the key pairs of `fsAbortSig` is its
    expectation over the statement distribution of `P.gen`. -/
theorem sum_fsAbortSig_keygen_mul (P : Sigma) [Fintype P.Stmt] [Fintype P.Wit]
    (recom : P.Stmt → P.Ch → P.Resp → P.Com) (f : P.Stmt → ℝ≥0∞) :
    ∑ ks, (fsAbortSig P κ Msg recom).keygen ks * f ks.1 =
      sdExp (P.gen.map fun xw => some xw.1) f := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  have hk : (fsAbortSig P κ Msg recom).keygen = P.gen.map fun xw => (xw.1, xw) := rfl
  rw [hk]
  refine (tsum_map_mul' P.gen (fun xw => (xw.1, xw)) (fun ks => f ks.1)).trans ?_
  have ho : sdExp (P.gen.map fun xw => some xw.1) f =
      ∑' o : Option P.Stmt, (P.gen.map fun xw => some xw.1) o * o.elim 0 f := by
    unfold sdExp
    simp_all
  rw [ho]
  exact (tsum_map_mul' P.gen (fun xw => some xw.1) (fun o => o.elim 0 f)).symm

/-- CMA to NMA followed by the key hop, generic in the Σ-protocol: the quantum EUF-CMA advantage
    against Fiat–Shamir with aborts is at most the advantage of `B_keyQ` in distinguishing the
    statement distribution of `P.gen` from `D₁`, plus the expected no-message advantage of
    `fsNMA` under `D₁`, plus the per-key statistical terms of `fsAborts_qcma_to_nma`. -/
theorem fsAborts_qcma_key_hop {T c a wd k : ℕ} [NeZero c] [Fintype Msg] [DecidableEq Msg]
    (P : Sigma) [Fintype P.Stmt] [Fintype P.Wit]
    (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp))
    (hzk : ∀ xw ∈ P.gen.support, P.hvzkDistAt xw.1 xw.2 = 0)
    (PD : PolyData (Fin m) (Fin n)) {K : ℕ} (hK : 2 * (flatQ q k q + 1) ≤ K)
    (D₁ : SDistr P.Stmt) :
    qEUFCMAAdvantage (fsAbortSig P κ Msg recom) eX eY eQ eA A ≤
      qDistAdv (P.gen.map fun xw => some xw.1) D₁
          (B_keyQ (fsAbortSig P κ Msg recom) eX eY PD K
            fun x => fsNMA (κ := κ) P recom eX eY eQ eA A x) +
        sdExp D₁ (fun x => qNMAProgAdvantage (fsAbortSig P κ Msg recom) eX eY x
          (fsNMA (κ := κ) P recom eX eY eQ eA A x)) +
        ∑ ks, (fsAbortSig P κ Msg recom).keygen ks *
          min 1 (k * (T * κ ^ 2 * P.commitDistAt ks.2.1 ks.2.2) +
            T * κ * P.commitDistAt ks.2.1 ks.2.2 +
            2 * ((flatQ q k q + 1 : ℕ) : ℝ≥0∞) *
              ((T : ℝ≥0∞) * (κ * (P.rejCommitDistAt ks.2.1 ks.2.2 ⊔
                P.commitDistAt ks.2.1 ks.2.2))) ^ (1 / 2 : ℝ)) := by
  have h1 := fsAborts_qcma_to_nma (κ := κ) P recom eX eY eQ eA A hzk
  have hK2 := nma_key_hop_le (fsAbortSig P κ Msg recom) eX eY PD hK
    (fun x => fsNMA (κ := κ) P recom eX eY eQ eA A x) (P.gen.map fun xw => some xw.1) D₁
  refine h1.trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  gcongr
  calc _ = sdExp (P.gen.map fun xw => some xw.1) (fun x => qNMAProgAdvantage
        (fsAbortSig P κ Msg recom) eX eY x (fsNMA (κ := κ) P recom eX eY eQ eA A x)) :=
        sum_fsAbortSig_keygen_mul P recom fun x => qNMAProgAdvantage
          (fsAbortSig P κ Msg recom) eX eY x (fsNMA (κ := κ) P recom eX eY eQ eA A x)
    _ ≤ _ := hK2

end KeyHop

end CatCrypt.Quantum.QROM
