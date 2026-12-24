/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.EllipticCurve.Isogeny

/-!
# Vélu's theorem for general finite kernels, as a proposition

Vélu's theorem: every finite subgroup `K` of the points of an elliptic curve over a field `F` is
the kernel of a separable isogeny of degree `|K|`. This module states it as the proposition
`GeneralVelu F` in the vocabulary of `CatCryptCore.ForMathlib.EllipticCurve.Isogeny`. It is an
assumption: it is not proved here, and its users take it as a hypothesis. The cases proved in
`CatCryptCore.ForMathlib.EllipticCurve.Velu` are the kernels of order two and four.

## Main definitions

* `GeneralVelu F`: every finite subgroup of the points of an elliptic curve over `F` is the
  kernel of a separable isogeny to an elliptic curve, of degree the order of the subgroup.

## Main results

* `GeneralVelu.exists_isogeny`: the isogeny of a finite subgroup, under `GeneralVelu F`.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A-B 273 (1971),
  238–241.
* L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, Thm 12.16.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.EllipticCurve

variable (F : Type*) [Field F] [DecidableEq F]

/-- Vélu's theorem over `F` (Vélu 1971): every finite subgroup `K` of the points of an elliptic
curve `W` over `F` is the kernel of a separable isogeny from `W` to an elliptic curve, whose
degree is the order of `K`. This proposition is an assumption and is not proved here; it
enters as a hypothesis of the theorems that use it. -/
def GeneralVelu : Prop :=
  ∀ (W : WeierstrassCurve.Affine F) [W.IsElliptic] (K : AddSubgroup W.Point) [Finite K],
    ∃ (W' : WeierstrassCurve.Affine F) (_ : W'.IsElliptic) (φ : Isogeny W W'),
      φ.IsSeparable ∧ φ.kernel = K ∧ φ.degree = Nat.card K

variable {F}

/-- Under `GeneralVelu F`, the separable isogeny with kernel a given finite subgroup. -/
theorem GeneralVelu.exists_isogeny (hV : GeneralVelu F) (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (K : AddSubgroup W.Point) [Finite K] :
    ∃ (W' : WeierstrassCurve.Affine F) (_ : W'.IsElliptic) (φ : Isogeny W W'),
      φ.IsSeparable ∧ φ.kernel = K ∧ φ.degree = Nat.card K :=
  hV W K

end CatCrypt.EllipticCurve
