/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.MLKEM512QROMNumeric
public import CatCryptCore.Crypto.MLKEM.MLKEMRankInstance

/-!
# The FIPS 203 KEM in the quantum random-oracle model at every parameter set

The quantum IND-CCA bound of the FIPS 203 Fujisaki–Okamoto KEM over a K-PKE with
post-processed ciphertexts, \`mapCiphertext (toScheme P) f g\`, under quantum module-LWE
and extended module-LWE without oracle access. The three facts that depend on the
parameter set enter as numeric hypotheses: the correctness error \`corrWorst ≤ δ\`, the
decryption condition \`hcoin\` (every message decrypts under some coins) and the
coin-collision weight \`collWeight ≤ ε\`. All three are information-theoretic
properties of the fixed scheme.

## Main definitions

* \`failWorst S ks\` — the largest failure probability over messages of \`S\` under the
  key pair \`ks\`.
* \`qindccaBound q k W_true W_false δ ε ζ\` — the numeric shape of the bound.
* \`qMLWEParamBound\` — two module-LWE and two extended module-LWE advantages of the
  reductions \`qRedPoly\`, plus \`|M|⁻¹\` and \`δ\`.

## Main results

* \`qindcca_mapCiphertext_le\` — the bound over a parameter record \`P\` and a
  ciphertext map \`f\` with inverse-side map \`g\`.
* \`qindcca_rank_le\` — the bound at the FIPS 203 parameters \`(k, η₁, η₂, d_u, d_v)\`:
  the K-PKE \`compScheme k η₁ η₂ d_u d_v\`, the rank-\`k\` record \`paramsOfRankEta k η₁ η₂\`
  with ciphertexts compressed at \`d_u\`, \`d_v\` bits.

The ML-KEM-512 bound \`MLKEM512QROMNumeric.mlkem512_qindcca_fips_two_pow\` is an
instance of \`qindcca_rank_le\` at \`(2, 3, 2, 10, 4)\`, checked by the example at the end
of this module.

## The model

The K-PKE idealisations are those of \`MLKEM512QROM\`: the random oracle \`G\` returns
the key with the whole pseudorandom block of the encryption noise, the key-generation
noise and the matrix are drawn uniformly. The polynomial-oracle data \`PG\`, \`PJ\`,
\`PH\`, \`PT\` are arguments; \`PolyData.nonempty_galois\` supplies them over
\`GaloisField 2 N\` once \`N\` bounds the bit length of every table domain.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Crypto.MLKEM.MLKEMQROMParamSet

open CatCrypt.Quantum CatCrypt.Quantum.QROM
open CatCrypt.Crypto.PKE.Games (Scheme)
open CatCrypt.Crypto.MLKEM.FIPS203QROMQuantumMLWE (qINDCCA_le_qOwcpaAux_numeric_coll)
open CompressedPKE (mapCiphertext)
open MLWE_PKE_Basic (PK SK CT)
open MLWE_PKE_Scheme (toScheme)
open MLKEM512FailureBound (card_badVals_kemBad_div_le sum_kemSample_mul_fst)
open MLKEM512QROMFinal (corrErr_le_corrWorst)

/-! ## The worst-case failure probability of a key pair -/

section Fail

variable {m₁ m₂ n : ℕ} {PK' SK' M C R K Hash Z : Type} [Fintype R] [Nonempty R]
  [DecidableEq Hash] [DecidableEq M]
  (S : Scheme PK' SK' M C R) (hpk : PK' → Hash) (eG : (M × Hash) ≃ Fin m₁)
  (eKR : (K × R) ≃ Fin n)

/-- The largest failure probability over messages, over uniform coins, of \`S\` under
the key pair \`ks\`. Its key-weighted sum is the correctness error \`corrWorst\`. -/
def failWorst (ks : PK' × SK') : ℝ≥0∞ :=
  ⨆ m, S.failProb ks.1 ks.2 m

set_option linter.unusedFintypeInType false in
/-- \`failWorst\` bounds the bad fraction at every point of the \`G\`-table: the
failure-bound hypothesis \`hlam\` of the coin hop. -/
theorem card_badVals_div_le_failWorst [Fintype K] [Nonempty K] (pk : PK') (sk : SK')
    (x : Fin m₁) :
    ((badVals (kemBad S hpk eG eKR pk sk) x).card : ℝ≥0∞) / (n : ℝ≥0∞) ≤
      failWorst S (pk, sk) :=
  (card_badVals_kemBad_div_le S hpk eG eKR pk sk x).trans (le_iSup _ _)

omit [DecidableEq Hash] [DecidableEq M] in
/-- The \`kemSample\`-weighted failure term at \`failWorst\` is the correctness error
\`corrWorst\` of the scheme. -/
theorem sum_kemSample_failWorst [Fintype PK'] [Fintype SK'] [Fintype M] [Nonempty M]
    [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [NeZero n] :
    ∑ i : KEMInput PK' SK' Z M K m₁ m₂ n, kemSample S i * failWorst S i.1 = S.corrWorst := by
  rw [sum_kemSample_mul_fst, Scheme.corrWorst, tsum_fintype]
  rfl

end Fail

/-! ## The numeric shape of the bound -/

/-- The quantum IND-CCA bound of the FIPS 203 KEM through the coin hop: with
\`q' = flatQ q k q\`, \`q'' = flatQ (q + 4) k q\`, the module-LWE terms \`W_true\`,
\`W_false\`, the correctness error \`δ\`, the collision term \`ε\` and \`ζ = |Z|⁻¹\`,

\`4 √(4 q'² (W_true + δ)) + (8 q' √δ + (δ + ε) + 8 q' √δ)
  + 4 √(4 q'² (W_false + δ)) + 2 (8 q' √ζ + 8 q'' √δ + δ + 8 q' √δ)\`. -/
def qindccaBound (q k : ℕ) (Wt Wf δ ε ζ : ℝ≥0∞) : ℝ≥0∞ :=
  (4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) * (Wt + δ))) ^ (1 / 2 : ℝ) +
      (8 * (flatQ q k q : ℝ≥0∞) * δ ^ (1 / 2 : ℝ) + (δ + ε) +
        8 * (flatQ q k q : ℝ≥0∞) * δ ^ (1 / 2 : ℝ)) +
      4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) * (Wf + δ))) ^ (1 / 2 : ℝ)) +
    2 * (8 * (flatQ q k q : ℝ≥0∞) * ζ ^ (1 / 2 : ℝ) +
      (8 * (flatQ (q + 4) k q : ℝ≥0∞) * δ ^ (1 / 2 : ℝ) + δ +
        8 * (flatQ q k q : ℝ≥0∞) * δ ^ (1 / 2 : ℝ)))

/-- \`qindccaBound\` is monotone in the module-LWE terms, the correctness error and the
collision term. -/
theorem qindccaBound_mono (q k : ℕ) {Wt Wf δ ε Wt' Wf' δ' ε' : ℝ≥0∞} (ζ : ℝ≥0∞)
    (ht : Wt ≤ Wt') (hf : Wf ≤ Wf') (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    qindccaBound q k Wt Wf δ ε ζ ≤ qindccaBound q k Wt' Wf' δ' ε' ζ := by
  unfold qindccaBound
  gcongr

/-! ## The bound over a post-processed MLWE K-PKE -/

section Generic

variable {m₁ m₂ n w q k c a : ℕ} {C K Hash Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [Fintype K] [Nonempty K] [Fintype C] [DecidableEq C] [DecidableEq Hash]
  (P : MLWE_PKE_Scheme.Params) (f : CT P.toBasic → C) (g : C → CT P.toBasic)
  (hpk : PK P.toBasic → Hash) (eG : (P.PT × Hash) ≃ Fin m₁) (eJ : (Z × C) ≃ Fin m₂)
  (eKR : (K × P.Seed) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a) [NeZero n] [NeZero c]

open scoped Classical in
/-- The module-LWE term of the bound at challenge bit \`b\`: two module-LWE and two
extended module-LWE advantages of the reductions \`qRedPoly\` with polynomial oracles
\`PG\`, \`PJ\`, \`PH\`, \`PT\`, applied to \`indRed eG (owRedQuery A b)\`, plus \`|M|⁻¹\` and
the correctness error \`δ\`. -/
def qMLWEParamBound (PG : PolyData (Fin m₁) (Fin n)) (PJ : PolyData (Fin m₂) (Fin n))
    (PH : PolyData C K) (PT : PolyData C (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK P.toBasic) C K) (b : Bool) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  qMLWE P.toBasic (qRedPoly P.toBasic (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC eKa
      PG PJ PH PT id
      (qRedEnc (mapCiphertext (toScheme P) f g) (indRed eG (owRedQuery A b)) true)) +
    qMLWEExt P.toBasic (qRedPoly P.toBasic (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC
      eKa PG PJ PH PT (fun x => (x.1, x.2.1))
      (qRedExt P.toBasic f (indRed eG (owRedQuery A b)) true)) +
    qMLWEExt P.toBasic (qRedPoly P.toBasic (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC
      eKa PG PJ PH PT (fun x => (x.1, x.2.1))
      (qRedExt P.toBasic f (indRed eG (owRedQuery A b)) false)) +
    qMLWE P.toBasic (qRedPoly P.toBasic (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC eKa
      PG PJ PH PT id
      (qRedEnc (mapCiphertext (toScheme P) f g) (indRed eG (owRedQuery A b)) false)) +
    (Fintype.card P.PT : ℝ≥0∞)⁻¹ + δ

open scoped Classical in
/-- The winning probability of \`owRedQuery A b\` in the one-wayness game with oracle
access is at most \`qMLWEParamBound\` at every bound \`δ\` on the correctness error. -/
theorem qOwcpaAux_owRedQuery_le [NeZero (flatQ q k q)] (PG : PolyData (Fin m₁) (Fin n))
    (PJ : PolyData (Fin m₂) (Fin n)) (PH : PolyData C K) (PT : PolyData C (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK P.toBasic) C K) (b : Bool) (δ : ℝ≥0∞)
    (hcorr : (mapCiphertext (toScheme P) f g).corrWorst ≤ δ) :
    qOwcpaAux (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC eKa (owRedQuery A b) ≤
      qMLWEParamBound P f g hpk eG eJ eKR eC eKa PG PJ PH PT A b δ := by
  refine (qOwcpaAux_le_qIndcpaAux _ hpk eG eJ eKR eC eKa (owRedQuery A b)).trans ?_
  unfold qMLWEParamBound
  gcongr
  · have hind := qIndcpaAux_le_qMLWE_mapCiphertext P f g hpk eG eJ eKR eC eKa
      (indRed eG (owRedQuery A b))
    rw [qMLWEAux_eq_qMLWE_qRedPoly P.toBasic _ hpk eG eJ eKR eC eKa PG PJ PH PT,
      qMLWEAux_eq_qMLWE_qRedPoly P.toBasic _ hpk eG eJ eKR eC eKa PG PJ PH PT,
      qMLWEExtAux_eq_qMLWEExt_qRedPoly P.toBasic _ hpk eG eJ eKR eC eKa PG PJ PH PT,
      qMLWEExtAux_eq_qMLWEExt_qRedPoly P.toBasic _ hpk eG eJ eKR eC eKa PG PJ PH PT] at hind
    exact hind
  · exact (corrErr_le_corrWorst _).trans hcorr

variable [NeZero a] [NeZero (flatQ q k q)] [NeZero (m₁ + m₂)]

set_option linter.unusedFintypeInType false in
open scoped Classical in
/-- **The FIPS 203 Fujisaki–Okamoto KEM over a post-processed MLWE K-PKE in the quantum
random-oracle model, under quantum module-LWE and extended module-LWE.** For the K-PKE
\`S = mapCiphertext (toScheme P) f g\`, every quantum adversary \`A\` with \`k\`
decapsulation rounds, every polynomial-oracle data \`PG\`, \`PJ\`, \`PH\`, \`PT\`, a bound
\`δ\` on the correctness error \`corrWorst\`, a bound \`ε\` on the coin-collision weight
and the decryption condition \`hcoin\`, the advantage is at most
\`qindccaBound q k W_true W_false δ ε |Z|⁻¹\` with
\`W_b = qMLWEParamBound … (nfKEM A) b δ\`. -/
theorem qindcca_mapCiphertext_le (PG : PolyData (Fin m₁) (Fin n))
    (PJ : PolyData (Fin m₂) (Fin n)) (PH : PolyData C K) (PT : PolyData C (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK P.toBasic) C K) (δ ε : ℝ≥0∞)
    (hcorr : (mapCiphertext (toScheme P) f g).corrWorst ≤ δ)
    (hcoin : ∀ pk sk, (mapCiphertext (toScheme P) f g).keygen (pk, sk) ≠ 0 → ∀ m, ∃ ρ,
      (mapCiphertext (toScheme P) f g).dec sk
        ((mapCiphertext (toScheme P) f g).enc pk m ρ) = some m)
    (hcoll : collWeight (mapCiphertext (toScheme P) f g) ≤ ε) :
    qINDCCAAdvantage (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC eKa A ≤
      qindccaBound q k (qMLWEParamBound P f g hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) true δ)
        (qMLWEParamBound P f g hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) false δ) δ ε
        (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  rw [← qINDCCAAdvantage_nfKEM]
  have hchain := qINDCCA_le_qOwcpaAux_numeric_coll
    (mapCiphertext (toScheme P) f g) hpk eG eJ eKR eC eKa (nfKEM A) hcoin
    (failWorst (mapCiphertext (toScheme P) f g))
    (fun pk sk _ x => card_badVals_div_le_failWorst _ hpk eG eKR pk sk x) ε hcoll
    (2 * (w * nfX c a k)) (nfKEM_hw w c a k (m₁ + m₂))
    (fun _ _ _ => nfAns (m₁ + m₂) n c a k w) (nfKEM_hseg A) (nfKEM_hrounds A) (nfKEM_hinit A)
  have hΔ := deltaStar_le_Lambda (mapCiphertext (toScheme P) f g) hpk eG eKR (Z := Z)
    (m₂ := m₂) (failWorst (mapCiphertext (toScheme P) f g))
    (fun pk sk _ x => card_badVals_div_le_failWorst _ hpk eG eKR pk sk x)
  rw [sum_kemSample_failWorst] at hchain hΔ
  have hT := qOwcpaAux_owRedQuery_le P f g hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) true δ hcorr
  have hF := qOwcpaAux_owRedQuery_le P f g hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) false δ hcorr
  refine hchain.trans ?_
  unfold qindccaBound
  gcongr
  all_goals exact hΔ.trans hcorr

end Generic

/-! ## The FIPS 203 parameter sets -/

section Rank

open MLKEMRankInstance (paramsOfRankEta)
open CompressedPKE (CompressedCT compressCT decompressCT)

variable {m₁ m₂ n w q k c a : ℕ} {K Hash Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [Fintype K] [Nonempty K] [DecidableEq Hash]

open scoped Classical in
/-- **The FIPS 203 Fujisaki–Okamoto KEM in the quantum random-oracle model at the
parameter set \`(rk, η₁, η₂, du, dv)\`, under quantum module-LWE and extended
module-LWE.** The K-PKE is \`compScheme rk η₁ η₂ du dv\`: module rank \`rk\`, noise
parameters \`η₁\`, \`η₂\` and ciphertexts compressed at \`du\`, \`dv\` bits. With \`δ\` a bound
on its correctness error, \`ε\` a bound on its coin-collision weight and \`hcoin\` its
decryption condition, the advantage of every quantum adversary \`A\` with \`k\`
decapsulation rounds is at most \`qindccaBound q k W_true W_false δ ε |Z|⁻¹\` with
\`W_b = qMLWEParamBound … (nfKEM A) b δ\`. -/
theorem qindcca_rank_le (rk η₁ η₂ du dv : ℕ)
    (hpk : PK (paramsOfRankEta rk η₁ η₂).toBasic → Hash)
    (eG : ((paramsOfRankEta rk η₁ η₂).PT × Hash) ≃ Fin m₁)
    (eJ : (Z × CompressedCT rk du dv) ≃ Fin m₂)
    (eKR : (K × (paramsOfRankEta rk η₁ η₂).Seed) ≃ Fin n)
    (eC : CompressedCT rk du dv ≃ Fin c) (eKa : K ≃ Fin a)
    [NeZero n] [NeZero c] [NeZero a] [NeZero (flatQ q k q)] [NeZero (m₁ + m₂)]
    (PG : PolyData (Fin m₁) (Fin n)) (PJ : PolyData (Fin m₂) (Fin n))
    (PH : PolyData (CompressedCT rk du dv) K) (PT : PolyData (CompressedCT rk du dv) (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK (paramsOfRankEta rk η₁ η₂).toBasic)
      (CompressedCT rk du dv) K) (δ ε : ℝ≥0∞)
    (hcorr : (mapCiphertext (toScheme (paramsOfRankEta rk η₁ η₂)) (compressCT rk du dv)
      (decompressCT rk du dv)).corrWorst ≤ δ)
    (hcoin : ∀ pk sk, (mapCiphertext (toScheme (paramsOfRankEta rk η₁ η₂))
        (compressCT rk du dv) (decompressCT rk du dv)).keygen (pk, sk) ≠ 0 → ∀ m, ∃ ρ,
      (mapCiphertext (toScheme (paramsOfRankEta rk η₁ η₂)) (compressCT rk du dv)
        (decompressCT rk du dv)).dec sk
        ((mapCiphertext (toScheme (paramsOfRankEta rk η₁ η₂)) (compressCT rk du dv)
          (decompressCT rk du dv)).enc pk m ρ) = some m)
    (hcoll : collWeight (mapCiphertext (toScheme (paramsOfRankEta rk η₁ η₂))
      (compressCT rk du dv) (decompressCT rk du dv)) ≤ ε) :
    qINDCCAAdvantage (mapCiphertext (toScheme (paramsOfRankEta rk η₁ η₂)) (compressCT rk du dv)
        (decompressCT rk du dv)) hpk eG eJ eKR eC eKa A ≤
      qindccaBound q k
        (qMLWEParamBound (paramsOfRankEta rk η₁ η₂) (compressCT rk du dv) (decompressCT rk du dv)
          hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) true δ)
        (qMLWEParamBound (paramsOfRankEta rk η₁ η₂) (compressCT rk du dv) (decompressCT rk du dv)
          hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) false δ) δ ε
        (Fintype.card Z : ℝ≥0∞)⁻¹ :=
  qindcca_mapCiphertext_le _ _ _ hpk eG eJ eKR eC eKa PG PJ PH PT A δ ε hcorr hcoin hcoll

end Rank

/-! ## ML-KEM-512 as an instance -/

section MLKEM512

open MLKEM512Instance (mlkem512Params)
open CompressedPKE (MLKEM512CT mlkem512CompressedScheme)
open MLKEM512QROMFinal (qMLWEWorstBound Bytes32 polyG polyJ polyH polyT card_bytes32)
open MLKEM512QROMNumeric (collWeight_le_two_pow)

variable {m₁ m₂ n w q k c a : ℕ}

open scoped Classical in
/-- \`MLKEM512QROMNumeric.mlkem512_qindcca_fips_two_pow\` from \`qindcca_rank_le\` at
\`(2, 3, 2, 10, 4)\`, with \`δ = corrWorst\`, the coin condition
\`MLKEM512Hypotheses.mlkem512_hcoin\` and the collision term \`(2 ^ 137)⁻¹\`. -/
theorem mlkem512_qindcca_of_rank (hpk : PK mlkem512Params.toBasic → Bytes32)
    (eG : (mlkem512Params.PT × Bytes32) ≃ Fin m₁) (eJ : (Bytes32 × MLKEM512CT) ≃ Fin m₂)
    (eKR : (Bytes32 × mlkem512Params.Seed) ≃ Fin n) (eC : MLKEM512CT ≃ Fin c)
    (eKa : Bytes32 ≃ Fin a) [NeZero n] [NeZero c] [NeZero a] [NeZero (flatQ q k q)]
    [NeZero (m₁ + m₂)]
    (A : KEMQAdv m₁ m₂ n w q k c a (PK mlkem512Params.toBasic) MLKEM512CT Bytes32) :
    qINDCCAAdvantage mlkem512CompressedScheme hpk eG eJ eKR eC eKa A ≤
      (4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) *
          (qMLWEWorstBound hpk eG eJ eKR eC eKa (polyG eG eKR) (polyJ eJ eKR) polyH
              (polyT eKR) (nfKEM A) true +
            mlkem512CompressedScheme.corrWorst))) ^ (1 / 2 : ℝ) +
        (8 * (flatQ q k q : ℝ≥0∞) * mlkem512CompressedScheme.corrWorst ^ (1 / 2 : ℝ) +
          (mlkem512CompressedScheme.corrWorst + (2 ^ 137 : ℝ≥0∞)⁻¹) +
          8 * (flatQ q k q : ℝ≥0∞) * mlkem512CompressedScheme.corrWorst ^ (1 / 2 : ℝ)) +
        4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) *
          (qMLWEWorstBound hpk eG eJ eKR eC eKa (polyG eG eKR) (polyJ eJ eKR) polyH
              (polyT eKR) (nfKEM A) false +
            mlkem512CompressedScheme.corrWorst))) ^ (1 / 2 : ℝ)) +
      2 * (8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
        (8 * (flatQ (q + 4) k q : ℝ≥0∞) * mlkem512CompressedScheme.corrWorst ^ (1 / 2 : ℝ) +
          mlkem512CompressedScheme.corrWorst +
          8 * (flatQ q k q : ℝ≥0∞) * mlkem512CompressedScheme.corrWorst ^ (1 / 2 : ℝ))) := by
  have h := qindcca_rank_le 2 3 2 10 4 hpk eG eJ eKR eC eKa (polyG eG eKR) (polyJ eJ eKR) polyH
    (polyT eKR) A mlkem512CompressedScheme.corrWorst _ le_rfl MLKEM512Hypotheses.mlkem512_hcoin
    collWeight_le_two_pow
  unfold qindccaBound at h
  rwa [card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at h

end MLKEM512

end CatCrypt.Crypto.MLKEM.MLKEMQROMParamSet

end

end
