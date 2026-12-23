/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareFinal
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# PKINIT as a construction

The statement of `PKINIT.pkinit_realizesSim_gapDH` in the form of
`CatCryptCore.Crypto.UCConstruction`: PKINIT in DH mode with the key derivation of RFC 8636
constructs the authenticated key exchange `F_AKE` behind the simulator `pkinitSim`. Its
assumptions are unforgeability of the client and of the KDC signatures, gap Diffie–Hellman, and
one-time INT-CTXT and one-time IND-CPA security of the reply-key AEAD; the demand lists the
reductions to each and the collision term.

## Main definitions

* `PkinitHard`, `pkinitAssumption`: the assumptions of PKINIT.
* `pkinitDemand`: the demand of PKINIT.
* `pkinit_construction`: PKINIT constructs `F_AKE` behind `pkinitSim`.

## Main results

* `pkinitDemand_bound`: the bound of the demand is the bound of `pkinit_realizesSim_gapDH`.

Search words: PKINIT, Kerberos, construction, demand, EUF-CMA, gap Diffie–Hellman, INT-CTXT,
IND-CPA, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT.PKINITConstruction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD OTCPAAdversary OTCTXTAdversary otcpaAdvantage
  otctxtAdvantage)
open CatCrypt.Crypto.PKINIT CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]

/-- The names of the assumptions of PKINIT. -/
inductive PkinitHard where
  /-- Unforgeability of the client signatures. -/
  | eufcmaC
  /-- Unforgeability of the KDC signatures. -/
  | eufcmaK
  /-- Gap Diffie–Hellman in the group of the key shares. -/
  | gapDH
  /-- One-time INT-CTXT of the reply-key AEAD against adversaries of `q` decryption queries. -/
  | otctxt (q : ℕ)
  /-- One-time IND-CPA of the reply-key AEAD. -/
  | otcpa

/-- The assumptions of PKINIT over the group `G` and the algorithms `A`: EUF-CMA of the client
and of the KDC signature schemes, gap Diffie–Hellman in `G`, whose adversaries are lifted to the
universe of the forgers, and one-time INT-CTXT and IND-CPA of the reply-key AEAD. -/
noncomputable def pkinitAssumption (G : DHGroup S W) (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct) :
    PkinitHard → Assumption.{1}
  | .eufcmaC => ⟨EUFCMAAdversary M VK SK Sig, eufcmaAdvantage A.sigC.toSigScheme⟩
  | .eufcmaK => ⟨EUFCMAAdversary M VK SK Sig, eufcmaAdvantage A.sigK.toSigScheme⟩
  | .gapDH => ⟨ULift.{1} (GapDH_Adversary W), fun B => GapDH_Advantage (gapDHDef G) B.down⟩
  | .otctxt q => ⟨OTCTXTAdversary Unit (Sec × N × PartyId) Ct q,
      otctxtAdvantage A.replyAEAD⟩
  | .otcpa => ⟨OTCPAAdversary Unit (Sec × N × PartyId) Ct, otcpaAdvantage A.replyAEAD⟩

variable (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

open Classical in
/-- **The demand of PKINIT** for the finite set of parties `P`: at an environment whose oracle
reduction starts sessions only with peers of `P`, the client and the KDC forger of each party
of `P` (the statistical term `∞` at the others); the two gap Diffie–Hellman reductions and the
collision term; and, for each of the first `q` reply-key sessions, where `q` is the number of
activations of the environment, the two one-time INT-CTXT and the two one-time IND-CPA
reductions. -/
noncomputable def pkinitDemand (P : Finset PartyId) :
    Demand (pkinitAssumption G (pkinitDHAlg G A₀)) (POEv W N Tm M Sig Ct)
      (POOut W N VK SK Sig Sec Ct) := fun c =>
  let B := (OProt.oracle (Q := POEv W N Tm M Sig Ct)
    (A := POOut W N VK SK Sig Sec Ct)).reduction c.2
  let q := c.2.input.rounds
  let hB := OProt.isQueryBound_oracle_reduction c.2
  (if PeersIn P B then
      P.val.map (fun p =>
        .prim .eufcmaC (toEUFAdversary (pkinitCliForgeRed (pkinitDHAlg G A₀) p B))) +
      P.val.map (fun p =>
        .prim .eufcmaK (toEUFAdversary (pkinitKdcForgeRed (pkinitDHAlg G A₀) p B)))
    else {.stat ⊤}) +
  ({.prim .gapDH ⟨pkinitGdhRed G A₀ B⟩, .prim .gapDH ⟨pkinitGdhRedSim G A₀ B⟩} +
    {.stat (2 * (q * ((q + 1 : ℕ) * (Fintype.card S : ℝ≥0∞)⁻¹)))}) +
  ((Multiset.range q).map (fun j =>
      .prim (.otctxt q) (slotCtxtRed (pkinitDHAlg G A₀) q j B hB)) +
    (Multiset.range q).map (fun j =>
      .prim (.otctxt q) (slotSimCtxtRed (pkinitDHAlg G A₀) q j B hB)) +
    (Multiset.range q).map (fun j => .prim .otcpa (slotLorRed (pkinitDHAlg G A₀) j B)) +
    (Multiset.range q).map (fun j => .prim .otcpa (slotSimLorRed (pkinitDHAlg G A₀) j B)))

/-- The bound of the demand of PKINIT is the bound of `pkinit_realizesSim_gapDH`. -/
theorem pkinitDemand_bound (P : Finset PartyId) (ζ : Type)
    (Z : Env (Strat ζ (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct)) ζ) :
    (pkinitDemand G A₀ P).bound ζ Z =
      pkinitSigBound (pkinitDHAlg G A₀) P
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitGdhBound G A₀ Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitSlotDistBound (pkinitDHAlg G A₀) Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z)
          (OProt.isQueryBound_oracle_reduction Z) := by
  simp only [Demand.bound, pkinitDemand, pkinitSigBound, pkinitGdhBound, pkinitSlotDistBound,
    Multiset.map_add, Multiset.sum_add]
  congr 2
  · split
    · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
      rfl
    · simp
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton, Challenge.err_stat]
    rfl
  · simp only [Multiset.map_map]
    rfl
  · simp only [Multiset.map_map]
    rfl

/-- **PKINIT constructs `F_AKE` under EUF-CMA, gap Diffie–Hellman and the reply-key AEAD** (UC).
Ideal functionality: `F_AKE (SPComp.sample Sec) true`. Real world: `pkinitRealOf (pkinitDHAlg G
A₀)`, signed Diffie–Hellman over `G` with the key derivation of RFC 8636, for injective
encodings and a correct encryption of EncASRepPart. Simulator: `pkinitSim (pkinitDHAlg G A₀)`.
Demand: `pkinitDemand G A₀ P`, for every finite set of parties `P`. -/
construction pkinit_construction (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀))
    (henc : ∀ k cf p, A₀.decPart k (A₀.encPart k cf p) = some p) (P : Finset PartyId) :
    pkinitRealOf (pkinitDHAlg G A₀) realizes F_AKE (SPComp.sample Sec) true
    behind pkinitSim (pkinitDHAlg G A₀)
    under pkinitAssumption G (pkinitDHAlg G A₀) demands pkinitDemand G A₀ P :=
  (funext₂ (pkinitDemand_bound G A₀ P)).symm ▸ pkinit_realizesSim_gapDH G A₀ hR hM hS henc P

/-! ## The demand -/

/--
info: demand of pkinit_construction at the environment Z:
assumptions:
  pkinitAssumption G (pkinitDHAlg G A₀) PkinitHard.eufcmaC
    reduction: toEUFAdversary (pkinitCliForgeRed (pkinitDHAlg G A₀) p (OProt.oracle.reduction Z))
    if: PeersIn P (OProt.oracle.reduction Z)
    for each: p ∈ P.val
  pkinitAssumption G (pkinitDHAlg G A₀) PkinitHard.eufcmaK
    reduction: toEUFAdversary (pkinitKdcForgeRed (pkinitDHAlg G A₀) p (OProt.oracle.reduction Z))
    if: PeersIn P (OProt.oracle.reduction Z)
    for each: p ∈ P.val
  pkinitAssumption G (pkinitDHAlg G A₀) PkinitHard.gapDH
    reduction: { down := pkinitGdhRed G A₀ (OProt.oracle.reduction Z) }
  pkinitAssumption G (pkinitDHAlg G A₀) PkinitHard.gapDH
    reduction: { down := pkinitGdhRedSim G A₀ (OProt.oracle.reduction Z) }
  pkinitAssumption G (pkinitDHAlg G A₀) (PkinitHard.otctxt Z.input.rounds)
    reduction: slotCtxtRed (pkinitDHAlg G A₀) Z.input.rounds j (OProt.oracle.reduction Z) ⋯
    for each: j ∈ Multiset.range Z.input.rounds
  pkinitAssumption G (pkinitDHAlg G A₀) (PkinitHard.otctxt Z.input.rounds)
    reduction: slotSimCtxtRed (pkinitDHAlg G A₀) Z.input.rounds j (OProt.oracle.reduction Z) ⋯
    for each: j ∈ Multiset.range Z.input.rounds
  pkinitAssumption G (pkinitDHAlg G A₀) PkinitHard.otcpa
    reduction: slotLorRed (pkinitDHAlg G A₀) j (OProt.oracle.reduction Z)
    for each: j ∈ Multiset.range Z.input.rounds
  pkinitAssumption G (pkinitDHAlg G A₀) PkinitHard.otcpa
    reduction: slotSimLorRed (pkinitDHAlg G A₀) j (OProt.oracle.reduction Z)
    for each: j ∈ Multiset.range Z.input.rounds
statistical terms:
  ∞
    unless: PeersIn P (OProt.oracle.reduction Z)
  2 * (↑Z.input.rounds * (↑(Z.input.rounds + 1) * (↑(Fintype.card S))⁻¹))
-/
#guard_msgs in
#demands pkinit_construction

end CatCrypt.Crypto.PKINIT.PKINITConstruction
