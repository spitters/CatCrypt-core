/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.VOLEitH.BavcTreeAccept
public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHPrivate

/-!
# The FAEST v3 one-tree commitment as a batch commitment of the VOLE layer

The one-tree batch all-but-one vector commitment of FAEST v3 (specification v3.0, Fig. 5.4,
5.5) is a `BAVC` record: roots are node seeds, leaves are `(sd, x₁)` pairs, openings are the
padded co-path seeds, and an opening is rejected when the co-path has more than `T_open`
nodes. The rejection reads only the shape and the hidden leaves, so the acceptance of an
opening does not depend on the root (`Params7.AccFixed`), and the EUF-CMA bounds of the
SDitH and PERK instances hold at this commitment without that hypothesis.

## Main definitions

* `oneTreeBAVC` — the FAEST v3 one-tree commitment of a GGM tree of shape `S`.

## Main statements

* `oneTreeBAVC_isSome_openAt_eq` — its acceptance does not depend on the root.
* `acc_bound_of_openOk` — the third-challenge bound at an acceptance test that implies the
  `T_open` check follows from the bound at that check.
* `SDitHVoleParams.accFixed_of_oneTree`, `PERKSig.Spec.accFixed_of_oneTree` — `AccFixed`
  for an instance whose commitment is the one-tree commitment.
* `sdith_eufcma_le_oneTree`, `PERKSig.Spec.perk_eufcma_le_oneTree` — EUF-CMA of the two
  instances at the one-tree commitment, with the third-challenge bound stated for the `T_open`
  check of the opening at the decoded hidden leaves.

## References

* FAEST specification v3.0, §5.1-5.4.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FAEST.GgmTreeV3 (GgmPrg)
open CatCrypt.Crypto.FAEST.BavcTreeV3 (BavcShape)
open scoped ENNReal Matrix

section OneTree

variable {τ : ℕ} {X : Fin τ → Type} (P : GgmPrg) [DecidableEq P.Sd] [DecidableEq P.X1]
  (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)

/-- The FAEST v3 one-tree commitment of the GGM tree of shape `S` with PRGs `P` at the IV
`iv`: the root is a node seed, the leaves are the `(sd, x₁)` pairs of the leaf PRG, the
opening is `BAVC.Open` with its `⊥` outcome, and the leaves are recomputed by
`BAVC.Reconstruct`, with `zero` at a leaf whose seed is not recomputed. -/
def oneTreeBAVC : BAVC X where
  Root := P.Seed
  Leaf := P.Sd × P.X1
  Open := Fin S.tOpen → P.Seed
  leaf := FAEST.BavcTreeV3.leafAt P iv S
  openAt r I := FAEST.BavcTreeV3.openAt P iv zero S r I
  recon := FAEST.BavcTreeV3.reconAt P iv zero S
  recon_openAt := FAEST.BavcTreeV3.reconAt_openAt P iv zero S

/-- The acceptance of an opening of the one-tree commitment does not depend on the root. -/
theorem oneTreeBAVC_isSome_openAt_eq (r r' : (oneTreeBAVC P iv zero S).Root) (i : Hid X) :
    ((oneTreeBAVC P iv zero S).openAt r i).isSome =
      ((oneTreeBAVC P iv zero S).openAt r' i).isSome :=
  FAEST.BavcTreeV3.isSome_openAt_eq P iv zero S r r' i

/-- A batch commitment equal to the one-tree commitment has an acceptance that does not depend
on the root. -/
theorem isSome_openAt_eq_of_eq_oneTree {B : BAVC X} (hB : B = oneTreeBAVC P iv zero S)
    (r r' : B.Root) (i : Hid X) : (B.openAt r i).isSome = (B.openAt r' i).isSome := by
  subst hB
  exact oneTreeBAVC_isSome_openAt_eq P iv zero S r r' i

/-- An acceptance test of third challenges that implies the `T_open` check of the one-tree
opening at the decoded hidden leaves: a bound on the third challenges whose opening passes the
check and whose value `Δ` is `δ` bounds those that pass the test. -/
theorem acc_bound_of_openOk {C3 V : Type} [Fintype C3] [Nonempty C3] (acc : C3 → Bool)
    (decode : C3 → Hid X) (Δ : C3 → V)
    (hAcc : ∀ c3, acc c3 = true → FAEST.BavcTreeV3.openOk S (decode c3) = true)
    {εΔ : ℝ≥0∞}
    (hΔ : ∀ δ : V, (PMF.uniformFintype C3).toOuterMeasure
      {c3 | FAEST.BavcTreeV3.openOk S (decode c3) = true ∧ Δ c3 = δ} ≤ εΔ) (δ : V) :
    (PMF.uniformFintype C3).toOuterMeasure {c3 | acc c3 = true ∧ Δ c3 = δ} ≤ εΔ :=
  le_trans (MeasureTheory.measure_mono (show {c3 | acc c3 = true ∧ Δ c3 = δ} ⊆
    {c3 | FAEST.BavcTreeV3.openOk S (decode c3) = true ∧ Δ c3 = δ} from
      fun c3 hc => ⟨hAcc c3 hc.1, hc.2⟩)) (hΔ δ)

end OneTree

namespace SDitHVoleParams

variable {F K : Type} [Field F] [Field K] [Algebra F K] {m W D b : ℕ}
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]

/-- An SDitH instance whose batch commitment is the one-tree commitment satisfies
`AccFixed`. -/
theorem accFixed_of_oneTree (Q : SDitHVoleParams F K m W D b) (P : GgmPrg) [DecidableEq P.Sd]
    [DecidableEq P.X1] (iv : P.Iv) (zero : P.Seed) (S : BavcShape (Q.t + 1) Q.X)
    (hB : Q.B = oneTreeBAVC P iv zero S) : Q.toParams7.AccFixed :=
  isSome_openAt_eq_of_eq_oneTree P iv zero S hB

end SDitHVoleParams

open CatCrypt.Crypto.FiatShamirROM.MPCitH in
/-- **EUF-CMA of the VOLE-in-the-head signature of the relaxed syndrome decoding relation at the
FAEST v3 one-tree commitment** (`sdith_eufcma_le'`), with `AccFixed` discharged by
`SDitHVoleParams.accFixed_of_oneTree`. -/
theorem sdith_eufcma_le_oneTree {F K : Type} [Field F] [Field K] [Algebra F K] {m W D b : ℕ}
    [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]
    (Q : SDitHVoleParams F K m W D b) (M : Type) [DecidableEq M]
    (P : GgmPrg) [DecidableEq P.Sd] [DecidableEq P.X1] (iv : P.Iv) (zero : P.Seed)
    (S : BavcShape (Q.t + 1) Q.X) (hB : Q.B = oneTreeBAVC P iv zero S)
    {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN (W * (D * b)) (D - 1) Q.lam Q.kc) → K, z ≠ 0 →
      (PMF.uniformFintype Q.C1).toOuterMeasure {c1 | Q.hash c1 *ᵥ z = 0} ≤ εH)
    (hAcc : ∀ c3, Q.acc c3 = true → FAEST.BavcTreeV3.openOk S (Q.decode c3) = true)
    (hΔ : ∀ δ : K, (PMF.uniformFintype Q.C3).toOuterMeasure
      {c3 | FAEST.BavcTreeV3.openOk S (Q.decode c3) = true ∧
        baumDelta Q.X Q.e Q.bv (Q.decode c3) = δ} ≤ εΔ)
    (hβ : Submodule.span F (Set.range Q.β) = ⊤)
    {N qH qS : ℕ}
    (hN : qH + (Q.toParams7.protocol M).V + (Q.toParams7.protocol M).μ * qS ≤ N)
    (A : (Q.toParams7.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (Q.toParams7.protocol M).relAdvantage (fun y w => Q.toParams7.R.stmt w = y)
        (slReductionCls (Q.toParams7.logExtractor M Q.slopes
          (sdith_arithSound F K m W D b Q.gen)
          (Q.laws hH (acc_bound_of_openOk S Q.acc Q.decode _ hAcc hΔ))
          N) A) +
      (Q.toParams7.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS +
        Q.toParams7.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, Q.toParams7.hybTermNF M k A :=
  sdith_eufcma_le' Q M hH (acc_bound_of_openOk S Q.acc Q.decode _ hAcc hΔ)
    (Q.accFixed_of_oneTree P iv zero S hB) hβ hN A

namespace PERKSig.Spec

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [DecidableEq F]
  [Fintype K] [DecidableEq K] {D b r t : ℕ} [NeZero b] (S : Spec F K D b r t)

/-- A PERK instance whose batch commitment is the one-tree commitment satisfies `AccFixed`. -/
theorem accFixed_of_oneTree (P : GgmPrg) [DecidableEq P.Sd] [DecidableEq P.X1] (iv : P.Iv)
    (zero : P.Seed) (T : BavcShape (S.τ₁ + 1) S.X) (hB : S.B = oneTreeBAVC P iv zero T) :
    S.params.AccFixed :=
  isSome_openAt_eq_of_eq_oneTree P iv zero T hB

/-- **EUF-CMA of PERK at the FAEST v3 one-tree commitment** (`perk_eufcma_le'`), with
`AccFixed` discharged by `accFixed_of_oneTree`. -/
theorem perk_eufcma_le_oneTree (M : Type) [DecidableEq M]
    (P : GgmPrg) [DecidableEq P.Sd] [DecidableEq P.X1] (iv : P.Iv) (zero : P.Seed)
    (T : BavcShape (S.τ₁ + 1) S.X) (hB : S.B = oneTreeBAVC P iv zero T)
    {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN S.rel.n (S.rel.d - 1) S.lam S.kc) → K, z ≠ 0 →
      (PMF.uniformFintype S.C1).toOuterMeasure {c1 | S.hash c1 *ᵥ z = 0} ≤ εH)
    (hAcc : ∀ c3, S.acc c3 = true → FAEST.BavcTreeV3.openOk T (S.decode c3) = true)
    (hΔ : ∀ δ : K, (PMF.uniformFintype S.C3).toOuterMeasure
      {c3 | FAEST.BavcTreeV3.openOk T (S.decode c3) = true ∧
        baumDelta S.X S.e S.basis (S.decode c3) = δ} ≤ εΔ)
    (hβ : Submodule.span F (Set.range S.β) = ⊤)
    {N qH qS : ℕ}
    (hN : qH + (S.params.protocol M).V + (S.params.protocol M).μ * qS ≤ N)
    (A : (S.params.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (S.params.protocol M).relAdvantage (fun y w => S.params.R.stmt w = y)
        (slReductionCls (S.params.logExtractor M S.slopes
          (MPCitH.perk_arithSound K S.gen)
          (S.perk_laws hH (acc_bound_of_openOk T S.acc S.decode _ hAcc hΔ))
          N) A) +
      (S.params.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS + S.params.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, S.params.hybTermNF M k A :=
  S.perk_eufcma_le' M hH (acc_bound_of_openOk T S.acc S.decode _ hAcc hΔ)
    (S.accFixed_of_oneTree P iv zero T hB) hβ hN A

end PERKSig.Spec

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
