/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.KDL
public import CatCryptCore.Crypto.Assumptions.DLGroupParam
public import CatCryptCore.Crypto.FiatShamirROM.DHGroupParam
public import CatCryptCore.Examples.CyclicGroupRingPow

/-!
# A `CyclicGroupRing` as a `GroupParam`

A prime-order cyclic group `G` given by `CyclicGroupRing G` whose generator `CGR.gen` is not
the identity is a Diffie–Hellman group over the exponents: the public value of `a` is
`gen ^ a` (`CyclicGroup.elemPow`), a bijection, and the exponents form the finite field
`expField` (the finite domain `KDL.expCommRing` as a field). Through
`GroupParam.ofDHGroup` it is a `GroupParam`, so the Σ-protocols and Fiat–Shamir results over
`GroupParam` apply to the groups of the algebraic-group-model proofs, which are stated over
`CyclicGroupRing`.

## Main definitions

* `CyclicGroupRing.expField hgen`: the field of exponents.
* `CyclicGroupRing.toDHGroup hgen`: the Diffie–Hellman group `DHGroup CGR.Exp G`.
* `CyclicGroupRing.toGroupParam hgen`: `GroupParam.ofDHGroup (toDHGroup hgen)`.

## Main results

* `toGroupParam_exp`, `toGroupParam_groupExp`, `toGroupParam_groupMul`,
  `toGroupParam_generator`, `toGroupParam_identity`: exponentiation, the group law, the
  generator and the identity of `toGroupParam hgen` are those of `CGR`.
* `DL_Advantage_toGroupParam`: the DL advantage over `toGroupParam hgen` of the lift of a
  `PMF` adversary `B` is its DL advantage `KDL.DL_Advantage B`.
* `kDLChallenge_eq_toGroupParam`: the `D`-DL challenge is the list of `g ^ (χ ^ i)` for the
  exponentiation of `toGroupParam hgen`.

## References

* G. Fuchsbauer, E. Kiltz, J. Loss, *The Algebraic Group Model and its Applications*,
  CRYPTO 2018, Definition 2.4. <https://eprint.iacr.org/2017/620>
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Examples.OT.CyclicGroupRing

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions.KDL
open CatCrypt.Crypto.PAKE.DHExtract CatCryptCore.Examples.CyclicGroupDDH
open scoped ENNReal

variable {G : Type} [CGR : CyclicGroupRing G]

/-- The discrete logarithm of the generator is a nonzero exponent when the generator is not the
identity. -/
theorem dlog_gen_ne_zero (hgen : CGR.gen ≠ CGR.one) :
    (CGR.pow_bij.2 CGR.gen).choose ≠ CGR.expZero := by
  intro h
  apply hgen
  rw [← (CGR.pow_bij.2 CGR.gen).choose_spec, h, CGR.pow_zero]

/-- Exponentiation of the generator, `a ↦ gen ^ a`, is bijective when the generator is not the
identity. -/
theorem elemPow_gen_bij (hgen : CGR.gen ≠ CGR.one) :
    Function.Bijective (CyclicGroup.elemPow CGR.gen) := by
  have hb := CGR.expMul_bij _ (dlog_gen_ne_zero hgen)
  exact CGR.pow_bij.comp hb

/-- A generator other than the identity has a nonzero exponent, so the exponents are
nontrivial. -/
theorem expNontrivial (hgen : CGR.gen ≠ CGR.one) : Nontrivial CGR.Exp :=
  ⟨⟨_, _, dlog_gen_ne_zero hgen⟩⟩

variable (G) [DecidableEq G] [DecidableEq CGR.Exp]

/-- The field of exponents: the finite domain `KDL.expCommRing` as a field
(`Fintype.fieldOfDomain`). -/
noncomputable abbrev expField (hgen : CGR.gen ≠ CGR.one) : Field CGR.Exp :=
  letI := expCommRing (G := G)
  haveI := expNontrivial hgen
  haveI := expIsDomain (G := G)
  Fintype.fieldOfDomain CGR.Exp

/-- The Diffie–Hellman group of `CGR` over the field `expField`: public value `gen ^ a`,
exponentiation `elemPow` and group operation `CGR.mul`. -/
noncomputable def toDHGroup (hgen : CGR.gen ≠ CGR.one) :
    @DHGroup CGR.Exp G (expField G hgen) :=
  letI := expField G hgen
  { pub := Equiv.ofBijective _ (elemPow_gen_bij hgen)
    exp := CyclicGroup.elemPow
    exp_pub := fun a b => (elemPow_mul CGR.gen a b).symm
    mul := CGR.mul
    mul_pub := fun a b => (elemPow_add CGR.gen a b).symm }

/-- The group parameters of `CGR`: `GroupParam.ofDHGroup` at `toDHGroup hgen`. -/
noncomputable def toGroupParam (hgen : CGR.gen ≠ CGR.one) : GroupParam :=
  letI := expField G hgen
  GroupParam.ofDHGroup (toDHGroup G hgen)

variable (hgen : CGR.gen ≠ CGR.one)

/-- Generator exponentiation of `toGroupParam hgen` is `a ↦ gen ^ a` (unfolding lemma). -/
@[simp, grind =] theorem toGroupParam_exp (a : CGR.Exp) :
    (toGroupParam G hgen).exp a = CyclicGroup.elemPow CGR.gen a := rfl

/-- Exponentiation of `toGroupParam hgen` is `CyclicGroup.elemPow` (unfolding lemma). -/
@[simp, grind =] theorem toGroupParam_groupExp (x : G) (a : CGR.Exp) :
    (toGroupParam G hgen).groupExp x a = CyclicGroup.elemPow x a := rfl

/-- The group law of `toGroupParam hgen` is `CGR.mul` (unfolding lemma). -/
@[simp, grind =] theorem toGroupParam_groupMul (x y : G) :
    (toGroupParam G hgen).groupMul x y = CGR.mul x y := rfl

/-- The generator of `toGroupParam hgen` is `CGR.gen`. -/
@[simp, grind =] theorem toGroupParam_generator :
    (toGroupParam G hgen).generator = CGR.gen := by
  change CyclicGroup.elemPow CGR.gen expOne = CGR.gen
  obtain ⟨e, he⟩ := CGR.pow_bij.2 CGR.gen
  rw [← he, CyclicGroup.elemPow_pow, expMul_expOne]

/-- The identity of `toGroupParam hgen` is `CGR.one`. -/
@[simp, grind =] theorem toGroupParam_identity :
    (toGroupParam G hgen).identity = CGR.one :=
  elemPow_zero CGR.gen

/-- The scalar addition of `toGroupParam hgen` is `CGR.expAdd` (unfolding lemma). -/
@[simp, grind =] theorem toGroupParam_scalarAdd (a b : CGR.Exp) :
    (toGroupParam G hgen).scalarAdd a b = CGR.expAdd a b := rfl

/-- The scalar multiplication of `toGroupParam hgen` is `CGR.expMul` (unfolding lemma). -/
@[simp, grind =] theorem toGroupParam_scalarMul (a b : CGR.Exp) :
    (toGroupParam G hgen).scalarMul a b = CGR.expMul a b := rfl

/-- The DL game over `toGroupParam hgen` with the lift of a `PMF` adversary `B` is the DL game
`KDL.DL_Game B`. -/
theorem dlGame_toGroupParam (B : G → PMF CGR.Exp) :
    (toGroupParam G hgen).dlGame (fun x => liftPMF (B x)) = DL_Game B := by
  have hinj : ∀ y χ : CGR.Exp, ((toGroupParam G hgen).exp y == (toGroupParam G hgen).exp χ) =
      decide (y = χ) := by
    intro y χ
    grind only [GroupParam.exp_inj_iff]
  rw [DL_Game_eq]
  change SPComp.bind (SPComp.sample CGR.Exp) (fun w => SPComp.bind
    (liftPMF (B (CyclicGroup.elemPow CGR.gen w))) fun w' =>
      SPComp.pure ((toGroupParam G hgen).exp w' == (toGroupParam G hgen).exp w)) = _
  simp only [hinj, sample_eq_liftPMF, liftPMF_bind_pure, liftPMF_bind_liftPMF]

/-- **DL correspondence.** The DL advantage over `toGroupParam hgen` of the lift of a `PMF`
adversary `B` is its DL advantage over `CGR`. -/
theorem DL_Advantage_toGroupParam (B : G → PMF CGR.Exp) :
    (toGroupParam G hgen).DL_Advantage (fun x => liftPMF (B x)) = DL_Advantage B := by
  rw [GroupParam.DL_Advantage, dlGame_toGroupParam, DL_Advantage]

/-- **`D`-DL correspondence.** The `D`-DL challenge is the list of the powers `g ^ (χ ^ i)` of
the generator of `toGroupParam hgen`, `i ≤ D` (unfolding lemma of `kDLChallenge`). -/
theorem kDLChallenge_eq_toGroupParam (D : ℕ) (χ : CGR.Exp) :
    kDLChallenge G D χ = (List.range (D + 1)).map fun i => (toGroupParam G hgen).exp (expPow χ i) :=
  rfl

end CatCrypt.Examples.OT.CyclicGroupRing
