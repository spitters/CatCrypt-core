/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PAKE.CPaceBadReductions
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# CPace as a construction

The statement of `CPaceBadReductions.cpace_realizesSim_concrete` in the form of
`CatCryptCore.Crypto.UCConstruction`: the real CPace protocol constructs the password-based key
exchange `F_lePAKE` behind the simulator `cpaceSim`. Its assumptions are the strong
simultaneous Diffie–Hellman problem and gap Diffie–Hellman; the demand has two copies of the
strong SDH reduction of double matches, the gap Diffie–Hellman reduction of passive sessions, and
one statistical term.

## Main definitions

* `CPaceHard`, `cpaceAssumption`: the two assumptions of CPace.
* `cpaceDemand`: the demand of CPace.
* `cpace_construction`: CPace constructs `F_lePAKE` behind `cpaceSim`.

## Main results

* `cpaceDemand_bound`: the bound of the demand is `cpaceConcreteBound`.

Search words: CPace, PAKE, construction, demand, strong SDH, gap Diffie–Hellman, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PAKE.CPaceConstruction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FPAKE
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.PAKE.CPaceSquare
open CatCrypt.Crypto.PAKE.CPaceHops CatCrypt.Crypto.PAKE.CPaceBad
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.CPaceBadReductions CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {S W Pw K : Type} [Field S] [Fintype S] [DecidableEq S] [SampleableType W]
  [Fintype Pw] [DecidableEq Pw] [Inhabited Pw] [Fintype K] [Nonempty K] [Inhabited K]
  (G : DHGroup S W)

/-- The names of the assumptions of CPace. -/
inductive CPaceHard where
  /-- The strong simultaneous Diffie–Hellman problem. -/
  | ssdh
  /-- Gap Diffie–Hellman. -/
  | gapDH

/-- The assumptions of CPace over the group `G`: the strong simultaneous Diffie–Hellman problem,
whose error is the winning probability of `ssdhGame`, and gap Diffie–Hellman, whose adversaries
are lifted to the universe of the strong SDH adversaries. -/
noncomputable def cpaceAssumption : CPaceHard → Assumption.{1}
  | .ssdh => ⟨SSDHAdversary W, fun B => ssdhGame G B true⟩
  | .gapDH => ⟨ULift.{1} (GapDH_Adversary W),
      fun B => GapDH_Advantage (AKE.X3DHSquareGDH.gapDHDef G) B.down⟩

/-- **The demand of CPace**: at an environment with `q` activations whose oracle reduction is
`B`, two copies of the strong SDH reduction `ssdhReduction G (matchWrap (dmAdv G B))`, the gap
Diffie–Hellman reduction `psAdv G B`, and the statistical term of the unqueried matches, the
collision of `H1`, the zero secrets and the new-message collision. -/
noncomputable def cpaceDemand :
    Demand (cpaceAssumption G) (OEv Pw W) (OOut W K) := fun c =>
  let B := (OProt.oracle (Q := OEv Pw W) (A := OOut W K)).reduction c.2
  let q := c.2.input.rounds
  {.prim .ssdh (ssdhReduction G (CPaceH1.matchWrap (dmAdv G B))),
    .prim .ssdh (ssdhReduction G (CPaceH1.matchWrap (dmAdv G B))),
    .prim .gapDH ⟨psAdv G B⟩,
    .stat (2 * ((Fintype.card Pw : ℝ≥0∞) * (((4 * q : ℕ) : ℝ≥0∞) * (Fintype.card Sˣ : ℝ≥0∞)⁻¹)) +
      ((Fintype.card Pw ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card Sˣ +
      (7 + 12 * q) * (Fintype.card S : ℝ≥0∞)⁻¹)}

/-- The bound of the demand of CPace is the bound `cpaceConcreteBound` of
`cpace_realizesSim_concrete`. -/
theorem cpaceDemand_bound (ζ : Type) (Z : Env (Strat ζ (OEv Pw W) (OOut W K)) ζ) :
    (cpaceDemand (K := K) G).bound ζ Z =
      cpaceConcreteBound G Z.input.rounds
        ((OProt.oracle (Q := OEv Pw W) (A := OOut W K)).reduction Z) := by
  simp only [Demand.bound, cpaceDemand, cpaceConcreteBound, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
    Challenge.err_stat, two_mul, add_assoc]
  rfl

/-- **CPace constructs `F_lePAKE` under strong SDH and gap Diffie–Hellman** (UC). Ideal
functionality: `F_lePAKE (SPComp.sample K)`. Real world: the CPace protocol `cpaceReal G`.
Simulator: `cpaceSim G`. Demand: `cpaceDemand G`. -/
construction cpace_construction :
    cpaceReal G (K := K) realizes F_lePAKE (Pw := Pw) (SPComp.sample K) behind cpaceSim G
    under cpaceAssumption G demands cpaceDemand G :=
  (funext₂ (cpaceDemand_bound (Pw := Pw) (K := K) G)).symm ▸ cpace_realizesSim_concrete G

/-! ## The demand -/

/--
info: demand of cpace_construction at the environment Z:
assumptions:
  cpaceAssumption G CPaceHard.ssdh
    reduction: ssdhReduction G (CPaceH1.matchWrap (dmAdv G (OProt.oracle.reduction Z)))
  cpaceAssumption G CPaceHard.ssdh
    reduction: ssdhReduction G (CPaceH1.matchWrap (dmAdv G (OProt.oracle.reduction Z)))
  cpaceAssumption G CPaceHard.gapDH
    reduction: { down := psAdv G (OProt.oracle.reduction Z) }
statistical terms:
  2 * (↑(Fintype.card Pw) * (↑(4 * Z.input.rounds) * (↑(Fintype.card Sˣ))⁻¹)) +
    ↑(Fintype.card Pw ^ 2) / ↑(Fintype.card Sˣ) +
  (7 + 12 * ↑Z.input.rounds) * (↑(Fintype.card S))⁻¹
-/
#guard_msgs in
#demands cpace_construction

end CatCrypt.Crypto.PAKE.CPaceConstruction
