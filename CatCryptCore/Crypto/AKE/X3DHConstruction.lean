/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.X3DHSquareGDH
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# X3DH as a construction

The statement of `X3DHSquareGDH.x3dh_realizesSim_gapDH` in the form of
`CatCryptCore.Crypto.UCConstruction`: the real X3DH protocol constructs the authenticated key
exchange `F_AKE` behind the simulator `x3dhSim`, and what it assumes is data, a multiset of
reductions to gap Diffie–Hellman. The command `#demands` prints it.

For a finite set of parties `P`, the demand at an environment that names only parties of `P` has
one reduction `gdhRed G a b` for each pair `(a, b)` of `P`. At the other environments it is the
statistical term `∞`, so the statement is trivial there.

## Main definitions

* `gapDHAssumption`: the gap Diffie–Hellman problem of a group, as a family of one assumption.
* `x3dhDemand`: the demand of X3DH.
* `x3dh_construction`: X3DH constructs `F_AKE` behind `x3dhSim`.

## Main results

* `x3dhDemand_bound`: the bound of the demand is `gdhBound`.

Search words: X3DH, construction, demand, gap Diffie–Hellman, F_AKE, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.X3DHConstruction

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareHops
open CatCrypt.Crypto.AKE.X3DHSquareGDH CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The gap Diffie–Hellman problem of the group `G`, as a family of one assumption. -/
noncomputable def gapDHAssumption : Unit → Assumption :=
  fun _ => ⟨GapDH_Adversary W, GapDH_Advantage (gapDHDef G)⟩

open Classical in
/-- **The demand of X3DH** for the finite set of parties `P`: at an environment whose oracle
reduction names only parties of `P`, the gap Diffie–Hellman reduction `gdhRed G a b` for each pair
`(a, b)` of `P`; at the other environments the statistical term `∞`. -/
noncomputable def x3dhDemand (P : Finset PartyId) :
    Demand (gapDHAssumption G) (OEv W) (OOut S W K) := fun c =>
  let B := (OProt.oracle (Q := OEv W) (A := OOut S W K)).reduction c.2
  if NamesIn P B then (P ×ˢ P).val.map fun ab => .prim () (gdhRed G ab.1 ab.2 B)
  else {.stat ⊤}

/-- The bound of the demand of X3DH is the bound `gdhBound` of `x3dh_realizesSim_gapDH`. -/
theorem x3dhDemand_bound (P : Finset PartyId) (ζ : Type)
    (Z : Env (Strat ζ (OEv W) (OOut S W K)) ζ) :
    (x3dhDemand (K := K) G P).bound ζ Z =
      gdhBound G P ((OProt.oracle (Q := OEv W) (A := OOut S W K)).reduction Z) := by
  simp only [Demand.bound, x3dhDemand, gdhBound]
  split
  · rw [Multiset.map_map, ← Finset.sum_product']
    rfl
  · simp

/-- **X3DH constructs `F_AKE` under gap Diffie–Hellman** (genuine UC). Ideal functionality:
`F_AKE (SPComp.sample K) true`. Real world: the X3DH protocol of the algorithms `x3dhAlg G`.
Simulator: `x3dhSim G`. Demand: `x3dhDemand G P`, for every finite set of parties `P`. -/
construction x3dh_construction (P : Finset PartyId) :
    x3dhRealOf (K := K) (x3dhAlg G) realizes F_AKE (SPComp.sample K) true behind x3dhSim G
    under gapDHAssumption G demands x3dhDemand G P :=
  (funext₂ (x3dhDemand_bound (K := K) G P)).symm ▸ x3dh_realizesSim_gapDH G P

/-! ## The demand -/

/--
info: demand of x3dh_construction at the environment Z:
assumptions:
  gapDHAssumption G ()
    reduction: gdhRed G ab.1 ab.2 (OProt.oracle.reduction Z)
    if: NamesIn P (OProt.oracle.reduction Z)
    for each: ab ∈ (P ×ˢ P).val
statistical terms:
  ∞
    unless: NamesIn P (OProt.oracle.reduction Z)
-/
#guard_msgs in
#demands x3dh_construction

end CatCrypt.Crypto.AKE.X3DHConstruction
