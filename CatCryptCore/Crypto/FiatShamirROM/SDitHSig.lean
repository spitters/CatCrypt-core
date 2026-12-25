/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHFlag
public import CatCryptCore.Crypto.FiatShamirROM.SDitHRel

/-!
# The VOLE-in-the-head signature of the relaxed syndrome decoding relation

The seven-round VOLE-in-the-head signature (`Params7`) at the relaxed regular syndrome
decoding relation `sdithRel` of SDitH v2, over the VOLE layer of Baum et al. (`baumLayer`)
with its slope decomposition `baumSlopes`. The parameters `SDitHVoleParams` collect the
data of the instance that the relation and the layer leave open: the key distribution, the
small VOLEs (their number `t + 1`, the leaf positions `e` in a field `G` and the elements
`bv` of `K`), the number `lam` of rows of each mask, the batch commitment and the leaf
expansion, the consistency hash, the decoding of the third challenge, the counters, the salts
and the digests.

The relation-side hypotheses of `Params7.eufcma_le7_noFlag` hold at every instance:
arithmetic soundness is `sdith_arithSound` and the batching error `1/|K|` is
`sdith_batchErr`. The remaining hypotheses concern the hash, the third challenge, the batch
commitment and the privacy of the layer, and stay hypotheses of `sdith_eufcma_le`.

The base field `F`, the extension `K`, the number of small VOLEs and the parameters of the
regular syndrome decoding instance are parameters; SDitH v2 takes `F = 𝔽₂` and degree
`D = 4`.

## Main definitions

* `SDitHVoleParams`, `SDitHVoleParams.toParams7` — the parameters of the instance and its
  seven-round signature
* `SDitHVoleParams.slopes`, `SDitHVoleParams.laws` — the slope decomposition of its layer
  and its laws

## Main statements

* `sdith_eufcma_le` — EUF-CMA of the instance
* `SDitHVoleParams.accFixed_of_isSome` — a batch commitment whose openings are never
  rejected satisfies `AccFixed`

## References

* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023.
* T. Feneuil, M. Rivain, *Threshold computation in the head: improved framework for
  post-quantum signatures and zero-knowledge arguments*, ePrint 2023/1573.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FiatShamirROM.MPCitH
open scoped ENNReal Matrix

variable (F K : Type) [Field F] [Field K] [Algebra F K] (m W D b : ℕ)

/-- The parameters of the VOLE-in-the-head signature of the relaxed syndrome decoding
relation over `W` blocks of `D` factors of length `b` with `m` syndrome rows: the key
distribution, the `t + 1` small VOLEs of the layer of Baum et al. with leaf positions `e`
in `G` and elements `bv` of `K`, the `lam` rows of each mask with their combination
`β`, the batch commitment and the leaf expansion, and the challenge, counter, salt and digest
data of `Params7`. -/
structure SDitHVoleParams : Type 1 where
  /-- The key distribution. -/
  gen : PMF (RSDMat F m W D b × RSDWit F W D b)
  /-- The field of the leaf positions. -/
  G : Type
  [fieldG : Field G]
  [algGK : Algebra G K]
  /-- The number of small VOLEs, less one. -/
  t : ℕ
  /-- The leaf indices of each small VOLE. -/
  X : Fin (t + 1) → Type
  [finX : ∀ j, Fintype (X j)]
  [decX : ∀ j, DecidableEq (X j)]
  [neX : ∀ j, Nonempty (X j)]
  /-- The positions of the leaves. -/
  e : ∀ j, X j → G
  /-- The positions of distinct leaves are distinct. -/
  e_inj : ∀ j, Function.Injective (e j)
  /-- The elements of `K` combining the small VOLEs. -/
  bv : Fin (t + 1) → K
  /-- The combining elements are linearly independent over `G`. -/
  bv_indep : LinearIndependent G bv
  /-- The number of rows of each mask. -/
  lam : ℕ
  /-- The combination of the rows of a mask. -/
  β : Fin lam → K
  /-- The batch commitment. -/
  B : BAVC X
  /-- The number of rows of the consistency hash, which is also the number of pad rows. -/
  kc : ℕ
  /-- The leaf string of a leaf seed. -/
  expand : B.Leaf → Fin (baumN (W * (D * b)) (D - 1) lam kc) → F
  /-- First challenges. -/
  C1 : Type
  [finC1 : Fintype C1]
  [neC1 : Nonempty C1]
  [decC1 : DecidableEq C1]
  /-- The block of the consistency hash of a first challenge on the witness and mask rows;
  the hash is the identity on the pad rows. -/
  hash₀ : C1 → Matrix (Fin kc) (Fin (W * (D * b) + (D - 1) * lam)) F
  /-- Third challenges. -/
  C3 : Type
  [finC3 : Fintype C3]
  [neC3 : Nonempty C3]
  [decC3 : DecidableEq C3]
  /-- The hidden leaves of a third challenge. -/
  decode : C3 → Hid X
  /-- The acceptance test of a third challenge. -/
  acc : C3 → Bool
  /-- The number of counters. -/
  nCtr : ℕ
  /-- Salts. -/
  Salt : Type
  [finSalt : Fintype Salt]
  [neSalt : Nonempty Salt]
  [decSalt : DecidableEq Salt]
  /-- Digests. -/
  Dig : Type
  [finDig : Fintype Dig]
  [neDig : Nonempty Dig]
  [decDig : DecidableEq Dig]

attribute [instance] SDitHVoleParams.fieldG SDitHVoleParams.algGK SDitHVoleParams.finX
  SDitHVoleParams.decX SDitHVoleParams.neX SDitHVoleParams.finC1 SDitHVoleParams.neC1
  SDitHVoleParams.decC1 SDitHVoleParams.finC3 SDitHVoleParams.neC3 SDitHVoleParams.decC3
  SDitHVoleParams.finSalt SDitHVoleParams.neSalt SDitHVoleParams.decSalt
  SDitHVoleParams.finDig SDitHVoleParams.neDig SDitHVoleParams.decDig

namespace SDitHVoleParams

variable {F K m W D b} [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]
  (Q : SDitHVoleParams F K m W D b)

/-- The VOLE layer of Baum et al. of the instance. -/
noncomputable abbrev layer : VoleLayer F K (W * (D * b)) (D - 1) :=
  baumLayer (F := F) (K := K) Q.X Q.e Q.bv (W * (D * b)) (D - 1) Q.lam Q.kc Q.β Q.e_inj
    Q.bv_indep

/-- The consistency hash of a first challenge: the block `hash₀ c1` on the witness and mask
rows and the identity on the `kc` pad rows, embedded in `K`. -/
noncomputable def hash (c1 : Q.C1) :
    Matrix (Fin Q.kc) (Fin (baumN (W * (D * b)) (D - 1) Q.lam Q.kc)) K :=
  ((Matrix.fromCols (Q.hash₀ c1) 1).submatrix id finSumFinEquiv.symm).map (algebraMap F K)

/-- The seven-round signature of the instance: the relaxed syndrome decoding relation over
the VOLE layer of Baum et al. -/
noncomputable def toParams7 : Params7 F K where
  R := sdithRel F K m W D b Q.gen
  L := Q.layer
  B := Q.B
  expand := Q.expand
  C1 := Q.C1
  kc := Q.kc
  hash := Q.hash
  C3 := Q.C3
  decode := Q.decode
  acc := Q.acc
  nCtr := Q.nCtr
  Salt := Q.Salt
  Dig := Q.Dig

/-- The slope decomposition of the layer of the instance, `baumSlopes`. -/
noncomputable def slopes : Q.toParams7.L.Slopes :=
  baumSlopes (F := F) (K := K) Q.X Q.e Q.bv (W * (D * b)) (D - 1) Q.lam Q.kc Q.β Q.e_inj
    Q.bv_indep

/-- The laws of the instance: the hash is `εH`-almost universal, the batching error is
`1/|K|` (`sdith_batchErr`), and a third challenge passes at a given element with probability
at most `εΔ`. -/
theorem laws {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN (W * (D * b)) (D - 1) Q.lam Q.kc) → K, z ≠ 0 →
      (PMF.uniformFintype Q.C1).toOuterMeasure {c1 | Q.hash c1 *ᵥ z = 0} ≤ εH)
    (hΔ : ∀ δ : K, (PMF.uniformFintype Q.C3).toOuterMeasure
      {c3 | Q.acc c3 = true ∧ baumDelta Q.X Q.e Q.bv (Q.decode c3) = δ} ≤ εΔ) :
    Q.toParams7.Laws εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ where
  hash_univ := hH
  batch := sdith_batchErr F K m W D b Q.gen
  delta_pt := hΔ

/-- A batch commitment whose openings are never rejected satisfies `AccFixed`; the batch
`AboVC.batch` of independent all-but-one commitments is one. -/
theorem accFixed_of_isSome (h : ∀ r i, (Q.B.openAt r i).isSome = true) :
    Q.toParams7.AccFixed := by
  intro r r' i
  exact (h r i).trans (h r' i).symm

end SDitHVoleParams

variable {F K m W D b} [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]

/-- **EUF-CMA of the VOLE-in-the-head signature of the relaxed syndrome decoding relation.**
For an `εH`-almost universal consistency hash, a third challenge that passes at a given
element with probability at most `εΔ`, an acceptance of the openings that does not depend on
the root, and a layer that is private at every key, the EUF-CMA advantage of every adversary
is at most the relation advantage of the straight-line reduction, the extraction terms with
batching error `1/|K|`, the key terms and the hybrid terms of the signing queries
(`Params7.eufcma_le7_noFlag`). -/
theorem sdith_eufcma_le (Q : SDitHVoleParams F K m W D b) (M : Type) [DecidableEq M]
    {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN (W * (D * b)) (D - 1) Q.lam Q.kc) → K, z ≠ 0 →
      (PMF.uniformFintype Q.C1).toOuterMeasure {c1 | Q.hash c1 *ᵥ z = 0} ≤ εH)
    (hΔ : ∀ δ : K, (PMF.uniformFintype Q.C3).toOuterMeasure
      {c3 | Q.acc c3 = true ∧ baumDelta Q.X Q.e Q.bv (Q.decode c3) = δ} ≤ εΔ)
    (hAcc : Q.toParams7.AccFixed) (hP : ∀ x ∈ Q.gen.support, Q.toParams7.Private x)
    {N qH qS : ℕ}
    (hN : qH + (Q.toParams7.protocol M).V + (Q.toParams7.protocol M).μ * qS ≤ N)
    (A : (Q.toParams7.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (Q.toParams7.protocol M).relAdvantage (fun y w => Q.toParams7.R.stmt w = y)
        (slReductionCls (Q.toParams7.logExtractor M Q.slopes
          (sdith_arithSound F K m W D b Q.gen) (Q.laws hH hΔ) N) A) +
      (Q.toParams7.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS +
        Q.toParams7.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, Q.toParams7.hybTermNF M k A :=
  Q.toParams7.eufcma_le7_noFlag M (sdith_arithSound F K m W D b Q.gen) Q.slopes
    (Q.laws hH hΔ) hAcc hP hN A

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
