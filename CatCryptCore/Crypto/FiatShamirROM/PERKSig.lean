/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHFlag
public import CatCryptCore.Crypto.FiatShamirROM.PERKRel

/-!
# The PERK signature as a seven-round VOLE-in-the-head signature

The seven-round VOLE-in-the-head signature `Params7` at the permuted kernel relation
`perkRel` and the VOLE layer `baumLayer` of Baum et al., and its EUF-CMA bound
`perk_eufcma_le`, the bound `Params7.eufcma_le7_noFlag` at these parameters. The relation
discharges arithmetic soundness (`perk_arithSound`) and the batching error `1/|K|`
(`perk_batchErr`); the layer has the slope decomposition `baumSlopes`.

The parameters that the specification fixes numerically stay parameters. In the round-2
specification of PERK (version 2.1.1, Section 5, Tables 1 to 4) the field of the permuted kernel
problem has `q = 2048` elements, the VOLE field `K` is `𝔽_{2^ρ}` with
`ρ ∈ {132, 198, 264}` for the categories 1, 3 and 5, the small VOLE fields are `𝔽_{2^µ}` with
`µ ∈ {8, …, 13}`, and the number of vectors `τ` is 11 or 16 (category 1), 16 or 24
(category 3) and 22 or 32 (category 5) for the short and fast sets. The file evaluates none of
them.

Differences from the specification, beyond those of `perkRel`: the layer has one small VOLE
field `G` for all vectors, while the specification uses two sizes `µ₀`, `µ₁`; the batch
commitment `B`, the consistency hash and the decoding of the third challenge are parameters
(the specification's one-tree GGM commitment with grinding is one instance of `B`).

## Main definitions

* `PERKSig.Spec` — the data of the signature beyond the relation and the layer
* `PERKSig.Spec.params` — the seven-round parameters at `perkRel` and `baumLayer`

## Main statements

* `PERKSig.Spec.perk_laws` — the challenge laws, with the batching error of the relation
* `PERKSig.Spec.perk_eufcma_le` — EUF-CMA of the signature

## References

* N. Aaraj et al., *PERK specifications*, version 2.1.1, NIST additional signatures, round 2.
* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FiatShamirROM.MPCitH (PolyRel perkRel perk_arithSound perk_batchErr
  PerkPub PerkIdx)
open scoped ENNReal Matrix

namespace PERKSig

/-- The data of the PERK signature beyond the relation and the layer: the key distribution,
the `τ₁ + 1` vectors of leaves with their positions `e` in the small VOLE field `G` and the
basis `basis` of `K` over `G`, the `lam` rows of a mask and their combination `β`, the batch
commitment and the expansion of its leaves, the challenges, the consistency hash, the decoding
and acceptance of the third challenge, the counters, the salts and the digests. -/
structure Spec (F K : Type) [Field F] [Field K] [Algebra F K] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K] (D b r t : ℕ) [NeZero b] : Type 1 where
  /-- The distribution of the public data and the secret permutation. -/
  gen : PMF (PerkPub F D b r t × Equiv.Perm (PerkIdx D b))
  /-- One less than the number of vectors. -/
  τ₁ : ℕ
  /-- The leaf indices of each vector. -/
  X : Fin (τ₁ + 1) → Type
  [finX : ∀ j, Fintype (X j)]
  [decX : ∀ j, DecidableEq (X j)]
  [neX : ∀ j, Nonempty (X j)]
  /-- The small VOLE field. -/
  G : Type
  [fieldG : Field G]
  [algG : Algebra G K]
  /-- The position of a leaf in the small VOLE field. -/
  e : ∀ j, X j → G
  /-- The positions of each vector are distinct. -/
  e_inj : ∀ j, Function.Injective (e j)
  /-- The elements of `K` that combine the small VOLEs. -/
  basis : Fin (τ₁ + 1) → K
  /-- They are linearly independent over `G`. -/
  basis_li : LinearIndependent G basis
  /-- The number of rows of a mask. -/
  lam : ℕ
  /-- The combination of the rows of a mask. -/
  β : Fin lam → K
  /-- The batch commitment. -/
  B : BAVC X
  /-- The number of rows of the consistency hash, which is also the number of pad rows. -/
  kc : ℕ
  /-- The leaf string of a leaf seed. -/
  expand : B.Leaf →
    Fin (baumN (perkRel F K D b r t gen).n ((perkRel F K D b r t gen).d - 1) lam kc) → F
  /-- First challenges. -/
  C1 : Type
  [finC1 : Fintype C1]
  [neC1 : Nonempty C1]
  [decC1 : DecidableEq C1]
  /-- The block of the consistency hash of a first challenge on the witness and mask rows;
  the hash is the identity on the pad rows. -/
  hash₀ : C1 → Matrix (Fin kc)
    (Fin ((perkRel F K D b r t gen).n + ((perkRel F K D b r t gen).d - 1) * lam)) F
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

attribute [instance] Spec.finX Spec.decX Spec.neX Spec.fieldG Spec.algG Spec.finC1 Spec.neC1
  Spec.decC1 Spec.finC3 Spec.neC3 Spec.decC3 Spec.finSalt Spec.neSalt Spec.decSalt Spec.finDig
  Spec.neDig Spec.decDig

namespace Spec

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [DecidableEq F]
  [Fintype K] [DecidableEq K] {D b r t : ℕ} [NeZero b] (S : Spec F K D b r t)

/-- The permuted kernel relation at the key distribution of the data. -/
noncomputable abbrev rel : PolyRel F K := perkRel F K D b r t S.gen

/-- The VOLE layer of Baum et al. with the witness rows and the `d - 1` masks of the
relation. -/
noncomputable abbrev layer : VoleLayer F K S.rel.n (S.rel.d - 1) :=
  baumLayer S.X S.e S.basis S.rel.n (S.rel.d - 1) S.lam S.kc S.β S.e_inj S.basis_li

/-- The slope decomposition of the layer. -/
noncomputable abbrev slopes : S.layer.Slopes :=
  baumSlopes S.X S.e S.basis S.rel.n (S.rel.d - 1) S.lam S.kc S.β S.e_inj S.basis_li

/-- The consistency hash of a first challenge: the block `hash₀ c1` on the witness and mask
rows and the identity on the `kc` pad rows, embedded in `K`. -/
noncomputable def hash (c1 : S.C1) :
    Matrix (Fin S.kc) (Fin (baumN S.rel.n (S.rel.d - 1) S.lam S.kc)) K :=
  ((Matrix.fromCols (S.hash₀ c1) 1).submatrix id finSumFinEquiv.symm).map (algebraMap F K)

/-- **The seven-round parameters of PERK**: the relation `perkRel`, the layer `baumLayer` and
the remaining data of `S`. -/
noncomputable def params : Params7 F K where
  R := S.rel
  L := S.layer
  B := S.B
  expand := S.expand
  C1 := S.C1
  kc := S.kc
  hash := S.hash
  C3 := S.C3
  decode := S.decode
  acc := S.acc
  nCtr := S.nCtr
  Salt := S.Salt
  Dig := S.Dig

/-- **The challenge laws of PERK.** An `εH`-almost universal consistency hash and a third
challenge that passes at a given element with probability at most `εΔ` give the laws with the
batching error `1/|K|` of the relation. -/
theorem perk_laws {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN S.rel.n (S.rel.d - 1) S.lam S.kc) → K, z ≠ 0 →
      (PMF.uniformFintype S.C1).toOuterMeasure {c1 | S.hash c1 *ᵥ z = 0} ≤ εH)
    (hΔ : ∀ δ : K, (PMF.uniformFintype S.C3).toOuterMeasure
      {c3 | S.acc c3 = true ∧ baumDelta S.X S.e S.basis (S.decode c3) = δ} ≤ εΔ) :
    S.params.Laws εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ :=
  ⟨hH, perk_batchErr K S.gen, hΔ⟩

/-- **EUF-CMA of PERK.** For every adversary, the EUF-CMA advantage is at most the advantage of
the reduction `slReductionCls` with the extractor of the layer against the permuted kernel
relation, the extraction and key terms, and the hybrid terms of the signing queries. The
acceptance of an opening does not depend on the root (`AccFixed`), and the layer is private at
every key (`Private`). -/
theorem perk_eufcma_le (M : Type) [DecidableEq M] {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN S.rel.n (S.rel.d - 1) S.lam S.kc) → K, z ≠ 0 →
      (PMF.uniformFintype S.C1).toOuterMeasure {c1 | S.hash c1 *ᵥ z = 0} ≤ εH)
    (hΔ : ∀ δ : K, (PMF.uniformFintype S.C3).toOuterMeasure
      {c3 | S.acc c3 = true ∧ baumDelta S.X S.e S.basis (S.decode c3) = δ} ≤ εΔ)
    (hAcc : S.params.AccFixed) (hP : ∀ x ∈ S.gen.support, S.params.Private x)
    {N qH qS : ℕ}
    (hN : qH + (S.params.protocol M).V + (S.params.protocol M).μ * qS ≤ N)
    (A : (S.params.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (S.params.protocol M).relAdvantage (fun y w => S.params.R.stmt w = y)
        (slReductionCls (S.params.logExtractor M S.slopes (perk_arithSound K S.gen)
          (S.perk_laws hH hΔ) N) A) +
      (S.params.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS + S.params.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, S.params.hybTermNF M k A :=
  S.params.eufcma_le7_noFlag M (perk_arithSound K S.gen) S.slopes (S.perk_laws hH hΔ) hAcc hP
    hN A

end Spec

end PERKSig

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
