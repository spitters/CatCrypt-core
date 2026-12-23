/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# The TLS 1.3 handshake as a construction

The statement of `TLSSquareGDH.tls_realizesSim_gapDH` in the form of
`CatCryptCore.Crypto.UCConstruction`: the signed ephemeral Diffie–Hellman handshake of TLS 1.3
constructs the unilaterally authenticated key exchange `F_AKEImp … srvImp` behind the simulator
`tlsSim`. Its assumptions are unforgeability of the server signatures and gap Diffie–Hellman, and
the demand lists the reductions to each and the collision term.

## Main definitions

* `TLSHard`, `tlsAssumption`: the two assumptions of the handshake.
* `tlsDemand`: the demand of the handshake.
* `tls_construction`: the handshake constructs `F_AKEImp … srvImp` behind `tlsSim`.

## Main results

* `tlsDemand_bound`: the bound of the demand is the bound of `tls_realizesSim_gapDH`.

Search words: TLS 1.3, handshake, construction, demand, EUF-CMA, gap Diffie–Hellman, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSConstruction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut subView)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareSigned (tlsSigBound advantage_real_filt_le)
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef symEq)
open CatCrypt.Crypto.OracleGameUpToBad
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.TLSSquareGDH CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- The names of the assumptions of the TLS 1.3 handshake. -/
inductive TLSHard where
  /-- Unforgeability of the server signatures. -/
  | eufcma
  /-- Gap Diffie–Hellman in the group of the key shares. -/
  | gapDH

/-- The assumptions of the TLS 1.3 handshake: EUF-CMA of the signature scheme `Sg`, and gap
Diffie–Hellman in the group `G`, whose adversaries are lifted to the universe of the forgers. -/
noncomputable def tlsAssumption : TLSHard → Assumption.{1}
  | .eufcma => ⟨EUFCMAAdversary Tr VK SK Sig, eufcmaAdvantage Sg.toSigScheme⟩
  | .gapDH => ⟨ULift.{1} (GapDH_Adversary W), fun B => GapDH_Advantage (gapDHDef G) B.down⟩

open Classical in
/-- **The demand of the TLS 1.3 handshake** for the finite set of servers `P`: one forger for each
server of `P`, at an environment whose oracle reduction names only servers of `P` (the statistical
term `∞` at the others); one gap Diffie–Hellman reduction for each activation of the environment;
and the collision term. -/
noncomputable def tlsDemand (P : Finset PartyId) :
    Demand (tlsAssumption G Sg) (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) := fun c =>
  let B := (OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction c.2
  (if TLSSquareSigned.SrvNamesIn P B then
      P.val.map fun p =>
        .prim .eufcma (toEUFAdversary (TLSSquareSigned.tlsForgeRed (tlsDHAlg G Sg trs) p B))
    else {.stat ⊤}) +
  (Multiset.range c.2.input.rounds).map (fun i => .prim .gapDH ⟨tlsGdhRed G Sg trs i B⟩) +
  {.stat (tlsCollBound S c.2.input.rounds)}

/-- The bound of the demand of the handshake is the bound of `tls_realizesSim_gapDH`. -/
theorem tlsDemand_bound (P : Finset PartyId) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    (tlsDemand G Sg trs P).bound ζ Z =
      tlsSigBound (tlsDHAlg G Sg trs) P
          ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z) +
        tlsGdhBound G Sg trs Z.input.rounds
          ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z) +
        tlsCollBound S Z.input.rounds := by
  simp only [Demand.bound, tlsDemand, tlsSigBound, tlsGdhBound, Multiset.map_add,
    Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton, Challenge.err_stat,
    Multiset.map_map]
  congr 2
  split
  · rw [Multiset.map_map]
    rfl
  · simp

/-- **The TLS 1.3 handshake constructs the unilaterally authenticated key exchange** (genuine UC).
Ideal functionality: `F_AKEImp (SPComp.sample (TKey Sec)) srvImp true`. Real world: signed
ephemeral Diffie–Hellman over `G` with key confirmation, for injective transcript operations.
Simulator: `tlsSim`. Demand: `tlsDemand G Sg trs P`, for every finite set of servers `P`. -/
construction tls_construction (hT : TrInj trs) (P : Finset PartyId) :
    tlsRealOf (tlsDHAlg G Sg trs) realizes F_AKEImp (SPComp.sample (TKey Sec)) srvImp true
    behind tlsSim (tlsDHAlg G Sg trs)
    under tlsAssumption G Sg demands tlsDemand G Sg trs P :=
  (funext₂ (tlsDemand_bound G Sg trs P)).symm ▸ tls_realizesSim_gapDH G Sg trs hT P

/-! ## The demand -/

/--
info: demand of tls_construction at the environment Z:
assumptions:
  tlsAssumption G Sg TLSHard.eufcma
    reduction: toEUFAdversary (TLSSquareSigned.tlsForgeRed (tlsDHAlg G Sg trs) p (OProt.oracle.reduction Z))
    if: TLSSquareSigned.SrvNamesIn P (OProt.oracle.reduction Z)
    for each: p ∈ P.val
  tlsAssumption G Sg TLSHard.gapDH
    reduction: { down := tlsGdhRed G Sg trs i (OProt.oracle.reduction Z) }
    for each: i ∈ Multiset.range Z.input.rounds
statistical terms:
  ∞
    unless: TLSSquareSigned.SrvNamesIn P (OProt.oracle.reduction Z)
  tlsCollBound S Z.input.rounds
-/
#guard_msgs in
#demands tls_construction

end CatCrypt.Crypto.AKE.TLSConstruction
