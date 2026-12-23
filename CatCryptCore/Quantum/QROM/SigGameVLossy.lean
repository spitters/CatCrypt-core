/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameV
public import CatCryptCore.Quantum.QROM.QSearch
public import CatCryptCore.Quantum.QROM.FindToGuessGeneral

/-!
# The lossy-key hop for key-only adversaries

A key-only adversary (no signing round) against a scheme `QROMSigV` wins at a public key with
the probability `koAcc`, averaged over a uniform oracle; its advantage
`qEUFCMAAdvantageV` is the average of `koAcc` under the public-key marginal `pkDist` of key
generation (`qEUFCMAAdvantageV_ko`).

The lossy-key hop replaces that marginal by another public-key distribution `D₁`. Its
distinguisher `lossyDistV` has no oracle access: it draws the coefficients of a polynomial of
degree `< K` over the field of a `PolyData`, runs the adversary against the polynomial table and
evaluates the winning test itself. When the verifier depends on at most `V` points of the hash
(`QROMSigV.ReadsV`), the run with its test depends on at most `2 (q + V)` points of the oracle
(`prOutC_withFinalB_dependsOn`), so for `2 (q + V) ≤ K` the acceptance probability of
`lossyDistV` at every public key is `koAcc` (`qStdAcc_lossyDistV`).

When the keys of `D₁` with a secret key carry at most three quarters of their weight under
`pkDist`, and the other keys bound `koAcc` by `s`, the advantage is at most
`4 (s + qDistAdv)` (`le_four_mul_of_lossy`).

## Main definitions

* `QROMSigV.pkDist` — the public-key marginal of key generation
* `koQAdv`, `koTest`, `koAcc` — the key-only adversary as a single run, its winning test and
  its winning probability at a public key
* `QROMSigV.ReadsV` — the verifier depends on at most `V` points of the hash
* `lossyDistV` — the distinguisher without oracle access of the lossy-key hop

## Main results

* `qEUFCMAAdvantageV_ko` — the key-only advantage is the `pkDist`-average of `koAcc`
* `prOutC_withFinalB_dependsOn` — a test depending on `V` points after `q` queries depends on
  `2 (q + V)` points
* `protoSig_readsV` — the verifier of a Fiat–Shamir protocol depends on its `G.V` points
* `qStdAcc_lossyDistV` — the acceptance probability of `lossyDistV` is `koAcc`
* `qEUFCMAAdvantageV_le_lossy` — the key-only advantage is at most `qDistAdv` of
  `lossyDistV` plus the average of `koAcc` under `D₁`
* `le_four_mul_of_lossy` — the factor `4` when at most three
  quarters of the weight of `D₁` lies on keys with a secret key

## References

* [Zhandry — Secure Identity-Based Encryption in the Quantum Random Oracle Model,
  CRYPTO 2012], Theorem 6.1
* [Baum et al. — FAEST v3.0 specification], Lemma 10.50
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Quantum CatCrypt.Prob CatCrypt.Crypto.FiatShamirROM

/-! ## The key-only game -/

section KeyOnly

variable {m n w q c a T : ℕ} {Msg PK SK Sig X Y : Type}

/-- The public-key marginal of key generation. -/
def QROMSigV.pkDist (S : QROMSigV Msg PK SK Sig X Y) : SDistr PK :=
  S.keygen.map fun ks => some ks.1

/-- The key-only adversary at the public key `pk` as a single run. It has no signing round, so
the table of round answers, here constant, is not read. -/
def koQAdv [NeZero c] (eA : Option Sig ≃ Fin a) (A : QSigAdv m n w q 0 c a T Msg PK Sig)
    (pk : PK) : QAdv m n (ancW c 0 w) (flatQ q 0 q) :=
  toQAdv (A.run pk) fun _ => eA none

/-- The winning test of a key-only adversary at the public key `pk` and the oracle table `H`:
the forgery of the basis state verifies under `H`. -/
def koTest [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (A : QSigAdv m n w q 0 c a T Msg PK Sig) (pk : PK)
    (H : Fin m → Fin n) : Fin (m * n * ancW c 0 w) → Bool :=
  fun i => S.verify (hashOf eX eY H) pk (A.forge i).1 (A.forge i).2 &&
    decide (∀ j, (eQ.symm (roundOutcomes m n c i j)).1 ≠ (A.forge i).1)

/-- The winning probability of a key-only adversary at the public key `pk`, averaged over a
uniform oracle table. -/
def koAcc [DecidableEq Msg] [NeZero n] [NeZero c] (S : QROMSigV Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdv m n w q 0 c a T Msg PK Sig) (pk : PK) : ℝ≥0∞ :=
  ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
    prOut ((koQAdv eA A pk).withFinalB (koTest S eX eY eQ A pk H)) H

/-- An expectation over key pairs of a function of the public key is its expectation under the
public-key marginal. -/
theorem tsum_keygen_eq_sdExp (S : QROMSigV Msg PK SK Sig X Y) (g : PK → ℝ≥0∞) :
    ∑' ks, S.keygen ks * g ks.1 = sdExp S.pkDist g := by
  unfold sdExp QROMSigV.pkDist
  simp only [PMF.map_apply, Option.some.injEq]
  simp_rw [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [tsum_comm]
  refine tsum_congr fun ks => ?_
  rw [tsum_eq_single ks.1 (fun b hb => by grind)]
  grind

variable [DecidableEq Msg] [NeZero n] [NeZero c]

/-- Without signing rounds the winning probability does not read the secret key or the coin
table: it is the acceptance probability of `koQAdv` with the test `koTest`. -/
theorem prForgeV_ko (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a) (A : QSigAdv m n w q 0 c a T Msg PK Sig)
    (ks : PK × SK) (H : Fin m → Fin n) (R : Msg × Fin T → S.Coins) :
    prForgeV S eX eY eQ eA A ks H R =
      prOut ((koQAdv eA A ks.1).withFinalB (koTest S eX eY eQ A ks.1 H)) H := by
  rfl

/-- **The key-only advantage** is the average of `koAcc` under the public-key marginal. -/
theorem qEUFCMAAdvantageV_ko [Fintype Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdv m n w q 0 c a T Msg PK Sig) :
    qEUFCMAAdvantageV S eX eY eQ eA A = sdExp S.pkDist (koAcc S eX eY eQ eA A) := by
  rw [← tsum_keygen_eq_sdExp]
  unfold qEUFCMAAdvantageV
  refine tsum_congr fun ks => ?_
  congr 1
  simp only [prForgeV_ko, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold koAcc
  rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

end KeyOnly

/-! ## Verifiers that depend on `V` points of the hash -/

section Reads

variable {m n : ℕ} {Msg PK SK Sig X Y : Type}

/-- The verifier depends on at most `V` points of the hash: at every public key, message and
signature, verification under `hashOf eX eY H`, as a function of `H`, is a finite sum of
functions each reading `H` at most at `V` points. -/
def QROMSigV.ReadsV (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (V : ℕ) : Prop :=
  ∀ pk μ σ, DependsOnAtMost V
    (fun H : Fin m → Fin n => if S.verify (hashOf eX eY H) pk μ σ then (1 : ℂ) else 0)

/-- A function of the values `readVals` reads at `V` chained points depends on at most `V`
points of the oracle. -/
theorem dependsOn_readVals (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (key : List G.Ch → G.Key) :
    ∀ (V : ℕ) (acc : List G.Ch) (F : List G.Ch → ℂ),
      DependsOnAtMost V (fun H : Fin m → Fin n => F (G.readVals (hashOf eX eY H) key V acc)) := by
  intro V
  induction V with
  | zero => exact fun acc F => DependsOnAtMost.const 0 (F acc)
  | succ V ih =>
    intro acc F
    have e : (fun H : Fin m → Fin n => F (G.readVals (hashOf eX eY H) key (V + 1) acc)) =
        fun H => ∑ y : Fin n, (if H (eX (key acc)) = y then (1 : ℂ) else 0) *
          F (G.readVals (hashOf eX eY H) key V (acc ++ [eY.symm y])) := by
      funext H
      simp [Protocol.readVals, hashOf, ite_mul]
    rw [e]
    refine DependsOnAtMost.sum_apply _ _ fun y _ => ?_
    have hind : DependsOnAtMost 1
        (fun H : Fin m → Fin n => if H (eX (key acc)) = y then (1 : ℂ) else 0) :=
      DependsOnAtMost.of_localOn (S := {eX (key acc)}) (by simp) fun H H' hH => by
        simp [hH _ (Finset.mem_singleton_self _)]
    exact hind.mul (ih _ _) (by omega)

/-- The verifier of the scheme of a Fiat–Shamir protocol depends on its `G.V` points. -/
theorem protoSig_readsV (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) :
    (protoSig G).ReadsV eX eY G.V := by
  intro x μ σ
  simpa only [protoSig_verify] using
    dependsOn_readVals G eX eY (G.vkey x μ σ) G.V [] fun l => if G.verify x μ σ l then 1 else 0

variable {w q : ℕ} [NeZero n]

/-- The acceptance probability of `q` queries followed by a test whose indicator at every
basis state depends on at most `V` points depends on at most `2 (q + V)` points. -/
theorem prOutC_withFinalB_dependsOn (A : QAdv m n w q)
    (g : (Fin m → Fin n) → Fin (m * n * w) → Bool) {V : ℕ}
    (hg : ∀ i, DependsOnAtMost V (fun H => if g H i then (1 : ℂ) else 0)) :
    DependsOnAtMost (2 * (q + V)) (fun H => prOutC (A.withFinalB (g H)) H) := by
  have hF : EntriesDependOnAtMost V (fun H => diagB (g H)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [diagB] using hg i
    · simpa [diagB, Matrix.diagonal_apply_ne _ hij] using DependsOnAtMost.const V (0 : ℂ)
  have hR : EntriesDependOnAtMost q (fun H : Fin m → Fin n => runOp A H) :=
    chainOp_entries_dependsOn _ (oracleU_entries_dependsOn m n w) q A.U
  have hX : EntriesDependOnAtMost (q + V) (fun H => diagB (g H) * runOp A H) :=
    hF.mul hR (by omega)
  exact ((hX.mul (EntriesDependOnAtMost.const 0 A.init.val) (r := q + V) (by omega)).mul
    hX.conjTranspose (by omega)).trace

end Reads

/-! ## The hop -/

section Hop

variable {m n w q c a T : ℕ} {Msg PK SK Sig X Y : Type} [DecidableEq Msg] [NeZero m] [NeZero n]
  [NeZero c]

/-- The distinguisher of the lossy-key hop: on the public key `pk` and the coefficients `cf`,
the key-only adversary run against the table of the polynomial with coefficients `cf` of
degree `< K`, followed by the projector onto the basis states whose forgery verifies under that
table. It has no oracle access. -/
def lossyDistV (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a) (PD : PolyData (Fin m) (Fin n))
    (K : ℕ) (A : QSigAdv m n w q 0 c a T Msg PK Sig) :
    QStdDist (Fin K → PD.F) PK m n (ancW c 0 w) :=
  fun pk cf => absorbOracle ((koQAdv eA A pk).withFinalB
    (koTest S eX eY eQ A pk (PD.table K cf))) (PD.table K cf)

omit [NeZero m] in
/-- For a verifier reading `V` chained points, the winning probability of a key-only adversary
as a function of the oracle is invariant under every `K`-wise independent weight with
`2 (q + V) ≤ K`. -/
theorem kWiseInvariant_koTest (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdv m n w q 0 c a T Msg PK Sig) {V K : ℕ} (hS : S.ReadsV eX eY V)
    (hK : 2 * (q + V) ≤ K) (pk : PK) :
    KWiseInvariant K
      (fun H => prOut ((koQAdv eA A pk).withFinalB (koTest S eX eY eQ A pk H)) H) := by
  have hg : ∀ i, DependsOnAtMost V
      (fun H => if koTest S eX eY eQ A pk H i then (1 : ℂ) else 0) := by
    intro i
    by_cases hc : ∀ j, (eQ.symm (roundOutcomes m n c i j)).1 ≠ (A.forge i).1
    · simpa [koTest, hc] using hS pk (A.forge i).1 (A.forge i).2
    · grind [koTest, DependsOnAtMost.zero, Fin]
  have e : (fun H => prOut ((koQAdv eA A pk).withFinalB (koTest S eX eY eQ A pk H)) H) =
      fun H => ENNReal.ofReal (prOutC ((koQAdv eA A pk).withFinalB
        (koTest S eX eY eQ A pk H)) H).re :=
    funext fun H => prOut_eq_ofReal_re _ H
  rw [e]
  exact (KWiseInvariant.of_dependsOn (prOutC_withFinalB_dependsOn _ _ hg)
    fun H => prOutC_re_nonneg _ _).mono hK

/-- For `2 (q + V) ≤ K` the acceptance probability of `lossyDistV` at the public key `pk` is
the winning probability `koAcc` at `pk`. -/
theorem qStdAcc_lossyDistV (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (PD : PolyData (Fin m) (Fin n)) (A : QSigAdv m n w q 0 c a T Msg PK Sig) {V K : ℕ}
    (hS : S.ReadsV eX eY V) (hK : 2 * (q + V) ≤ K) (pk : PK) :
    qStdAcc (lossyDistV S eX eY eQ eA PD K A) pk = koAcc S eX eY eQ eA A pk := by
  unfold qStdAcc lossyDistV prOut0 koAcc
  simp only [prOut_absorbOracle]
  exact (kWiseInvariant_koTest S eX eY eQ eA A hS hK pk).push (PD.table K) (PD.kWise K)

/-- **The lossy-key hop**: the key-only advantage is at most the advantage of `lossyDistV` in
distinguishing the public-key marginal from `D₁`, plus the average of `koAcc` under `D₁`. -/
theorem qEUFCMAAdvantageV_le_lossy [Fintype Msg] (S : QROMSigV Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (PD : PolyData (Fin m) (Fin n)) (A : QSigAdv m n w q 0 c a T Msg PK Sig) (D₁ : SDistr PK)
    {V K : ℕ} (hS : S.ReadsV eX eY V) (hK : 2 * (q + V) ≤ K) :
    qEUFCMAAdvantageV S eX eY eQ eA A ≤
      qDistAdv S.pkDist D₁ (lossyDistV S eX eY eQ eA PD K A) +
        sdExp D₁ (koAcc S eX eY eQ eA A) := by
  have hE : qStdAcc (lossyDistV S eX eY eQ eA PD K A) = koAcc S eX eY eQ eA A :=
    funext (qStdAcc_lossyDistV S eX eY eQ eA PD A hS hK)
  have h := (absDiff_le_iff.mp (le_refl (qDistAdv S.pkDist D₁
    (lossyDistV S eX eY eQ eA PD K A)))).1
  rw [qDistAdv, hE] at h
  rw [qEUFCMAAdvantageV_ko, qDistAdv, hE, add_comm]
  exact h

end Hop

/-! ## Keys with a secret key carry at most three quarters of the weight -/

section Four

variable {X : Type}

/-- If `D₁` puts at most three quarters of the weight of `D₀` on each point outside `L`, `f` is
at most `s` on `L` and at most `1` everywhere, and the average of `f` under `D₀` exceeds the one
under `D₁` by at most `δ`, then the average under `D₀` is at most `4 (s + δ)`. -/
theorem le_four_mul_of_lossy (D₀ D₁ : SDistr X) (f : X → ℝ≥0∞) (hf : ∀ x, f x ≤ 1)
    (L : X → Prop) (s δ : ℝ≥0∞) (hD : ∀ x, ¬ L x → 4 * D₁ (some x) ≤ 3 * D₀ (some x))
    (hL : ∀ x, L x → f x ≤ s) (hhop : sdExp D₀ f ≤ δ + sdExp D₁ f) :
    sdExp D₀ f ≤ 4 * (s + δ) := by
  have hmass : ∀ D : SDistr X, ∑' x, D (some x) ≤ 1 := fun D =>
    (tsum_comp_le_tsum_of_injective (Option.some_injective X) D).trans_eq (PMF.tsum_coe D)
  have hfin : sdExp D₀ f ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc sdExp D₀ f ≤ ∑' x, D₀ (some x) * 1 := tsum_le_tsum fun x => by gcongr; exact hf x
      _ ≤ 1 := by simpa using hmass D₀
  have hp : ∀ x, 4 * (D₁ (some x) * f x) ≤ 3 * (D₀ (some x) * f x) + 4 * s * D₁ (some x) := by
    intro x
    by_cases hx : L x
    · calc 4 * (D₁ (some x) * f x) ≤ 4 * (D₁ (some x) * s) := by gcongr; exact hL x hx
        _ = 4 * s * D₁ (some x) := by ring
        _ ≤ _ := le_add_self
    · calc 4 * (D₁ (some x) * f x) = (4 * D₁ (some x)) * f x := by ring
        _ ≤ (3 * D₀ (some x)) * f x := by
          exact mul_le_mul' (hD x hx) le_rfl
        _ = 3 * (D₀ (some x) * f x) := by ring
        _ ≤ _ := le_self_add
  have h1 : 4 * sdExp D₁ f ≤ 3 * sdExp D₀ f + 4 * s := by
    calc 4 * sdExp D₁ f = ∑' x, 4 * (D₁ (some x) * f x) := by
          unfold sdExp; rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' x, (3 * (D₀ (some x) * f x) + 4 * s * D₁ (some x)) :=
          tsum_le_tsum hp
      _ = 3 * sdExp D₀ f + 4 * s * ∑' x, D₁ (some x) := by
          unfold sdExp
          rw [tsum_add, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
      _ ≤ 3 * sdExp D₀ f + 4 * s * 1 := by gcongr; exact hmass D₁
      _ = _ := by rw [mul_one]
  have h3 : 3 * sdExp D₀ f ≠ ⊤ := ENNReal.mul_ne_top (by simp) hfin
  have h4 : 4 * sdExp D₀ f ≤ 4 * (s + δ) + 3 * sdExp D₀ f := by
    calc 4 * sdExp D₀ f ≤ 4 * (δ + sdExp D₁ f) := by gcongr
      _ = 4 * δ + 4 * sdExp D₁ f := by ring
      _ ≤ 4 * δ + (3 * sdExp D₀ f + 4 * s) := by gcongr
      _ = _ := by ring
  have h5 : sdExp D₀ f + 3 * sdExp D₀ f ≤ 4 * (s + δ) + 3 * sdExp D₀ f := by
    calc _ = 4 * sdExp D₀ f := by ring
      _ ≤ _ := h4
  exact (ENNReal.add_le_add_iff_right h3).1 h5

end Four

end CatCrypt.Quantum.QROM
