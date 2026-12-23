/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.X3DHSquareGDH
public import CatCryptCore.GameLang.Lib.NMGDH

/-!
# Rerandomisation of public values in a prime-order group

A rerandomiser (`GapDHRerand`) of the public values of a prime-order group `D : DHGroup S W`
whose key pairs are `(g^s, g^s)` for a uniform exponent `s`: the offset `r` is a uniform
exponent, the rerandomised value of `X` is `X · g^r`, and the Diffie-Hellman value of
`X · g^r` and `Y · g^t` is unblinded as `Z · Y^{-r} · X^{-t} · g^{-r t}`, with the group
operations only. `dhGroupRerand` is the rerandomiser of any `GapDHDef` whose `cdh` maps
`g^a, g^b` to `g^{ab}`, and `gapDHDefRerand` its instance at the gap Diffie-Hellman problem
`gapDHDef D` of the group, the input of the `n x m` GDH reduction `NMDH.nmRed`.

## Main definitions

* `dhGroupRerand` — the rerandomiser of a prime-order group.
* `gapDHDefRerand` — the rerandomiser of `gapDHDef D`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.X3DHSquareGDH

open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.PAKE.DHExtract CatCrypt.GameLang.Lib.NMDH

variable {S W : Type} [Field S] [Fintype S] [SampleableType W] (D : DHGroup S W)

/-- A uniform exponent shifted by a constant is a uniform exponent. -/
theorem uniformFintype_map_add (x : S) :
    (PMF.uniformFintype S).map (fun r => x + r) = PMF.uniformFintype S := by
  ext y
  simp only [PMF.map_apply, PMF.uniformFintype_apply]
  rw [tsum_eq_single (y - x)] <;> grind

/-- **The rerandomiser of a prime-order group**: offsets are uniform exponents `r`, the
rerandomised value of `X` is `X · g^r`, and the unblinding of `Z` is
`Z · Y^{-r} · X^{-t} · g^{-r t}`. -/
noncomputable def dhGroupRerand (G : GapDHDef W)
    (hc : ∀ a b, G.cdh (D.pub a) (D.pub b) = D.pub (a * b)) :
    GapDHRerand G ((PMF.uniformFintype S).map fun s => (D.pub s, D.pub s)) where
  R := S
  rer X := (PMF.uniformFintype S).map fun r => (r, D.mul X (D.pub r))
  unblind r t X Yc z :=
    D.mul z (D.mul (D.exp Yc (-r)) (D.mul (D.exp X (-t)) (D.pub (-(r * t)))))
  rer_pub := by
    intro X _
    obtain ⟨x, rfl⟩ := D.pub.surjective X
    simp only [PMF.map_comp, Function.comp_def, D.mul_pub]
    conv_rhs => rw [← uniformFintype_map_add x]
    rw [PMF.map_comp]
    rfl
  unblind_cdh := by
    intro X Yc c hc' d hd
    simp only [PMF.support_map, Set.mem_image] at hc' hd
    obtain ⟨r, -, rfl⟩ := hc'
    obtain ⟨t, -, rfl⟩ := hd
    obtain ⟨x, rfl⟩ := D.pub.surjective X
    obtain ⟨y, rfl⟩ := D.pub.surjective Yc
    simp only [D.mul_pub, hc, D.exp_pub]
    congr 1
    ring

/-- **The rerandomiser of the gap Diffie-Hellman problem** of the group `D`. -/
noncomputable def gapDHDefRerand :
    GapDHRerand (gapDHDef D) ((PMF.uniformFintype S).map fun s => (D.pub s, D.pub s)) :=
  dhGroupRerand D (gapDHDef D) (cdh_pub D)

end CatCrypt.Crypto.AKE.X3DHSquareGDH
