/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLor
public import CatCryptCore.Crypto.PKINIT.SquareBad
public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3

/-!
# PKINIT against the key-exchange functionality: the composition

The composition of the PKINIT square in DH mode with the key derivation of RFC 8636: PKINIT over
a group `G` realizes the authenticated key exchange `F_AKE (SPComp.sample Sec) true` behind the
simulator `pkinitSim`, with a bound made of EUF-CMA advantages, two gap Diffie–Hellman
advantages, a collision term, one-time INT-CTXT advantages and one-time IND-CPA advantages of
the reply-key AEAD.

**The content step.** The bound of the distance of the slot worlds,
`pkinit_slot_sim_le_of_content`, takes the equality of the right worlds
`linkSlotLor A q` and `linkSlotSimLor A q` at a `q`-query adversary as a hypothesis; the theorems
of this file supply it by `pkinitDH_h3`.

## Main definitions

* `pkinitSlotDistBound`: the bound of the distance of the slot worlds.
* `pkinitGdhBound`: the two gap Diffie–Hellman advantages and the collision terms.

## Main results

* `pkinit_filt_advantage_le`: the advantage between the filtered and the simulated game.
* `pkinit_filt_realizesSim_gapDH`: the filtered protocol realizes `F_AKE` behind `pkinitSim`.
* `pkinit_realizesSim_oracleGame`: the real protocol, in oracle-game form.
* `pkinit_realizesSim_gapDH`: PKINIT realizes `F_AKE` behind `pkinitSim`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD OTCPAAdversary otcpaAdvantage otctxtAdvantage)
open scoped ENNReal

/-! ## The distance of the slot worlds -/

section Dist

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The bound of the distance of the slot worlds** at a `q`-query adversary `B`: the one-time
INT-CTXT advantages of `slotCtxtRed` and `slotSimCtxtRed` and the one-time IND-CPA advantages of
`slotLorRed` and `slotSimLorRed`, each summed over the first `q` reply-key sessions. -/
noncomputable def pkinitSlotDistBound (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range q, otctxtAdvantage A.replyAEAD (slotCtxtRed A q j B hB) +
    ∑ j ∈ Finset.range q, otctxtAdvantage A.replyAEAD (slotSimCtxtRed A q j B hB) +
    ∑ j ∈ Finset.range q, otcpaAdvantage A.replyAEAD (slotLorRed A j B) +
    ∑ j ∈ Finset.range q, otcpaAdvantage A.replyAEAD (slotSimLorRed A j B)

end Dist

/-! ## The composition -/

section Final

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]
  (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The gap Diffie–Hellman bound of the two slot worlds** at an oracle adversary `B` with at
most `n` queries: the gap Diffie–Hellman advantages of `pkinitGdhRed G A₀ B` and
`pkinitGdhRedSim G A₀ B`, and twice the collision term `n (n + 1) / |S|`. -/
noncomputable def pkinitGdhBound (n : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) : ℝ≥0∞ :=
  GapDH_Advantage (gapDHDef G) (pkinitGdhRed G A₀ B) +
    GapDH_Advantage (gapDHDef G) (pkinitGdhRedSim G A₀ B) +
    2 * (n * ((n + 1 : ℕ) * (Fintype.card S : ℝ≥0∞)⁻¹))

/-- **The filtered and the simulated PKINIT game under gap Diffie–Hellman and the reply-key
AEAD.** For PKINIT over `G` with the key derivation of RFC 8636, injective encodings, a correct
encryption of EncASRepPart, the advantage of an `n`-query
adversary `B` between the filtered and the simulated game is at most `pkinitGdhBound` plus
`pkinitSlotDistBound`. -/
theorem pkinit_filt_advantage_le (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀))
    (henc : ∀ k cf p, A₀.decPart k (A₀.encPart k cf p) = some p) (n : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound n) :
    KeyedGame.advantage (pkinitFiltGameK lazyKDF (pkinitDHAlg G A₀))
        (pkinitSimGame (pkinitDHAlg G A₀)) B ≤
      pkinitGdhBound G A₀ n B + pkinitSlotDistBound (pkinitDHAlg G A₀) n B hB := by
  have h₀ := pkinit_filt_advantage_le_badGame (pkinitDHAlg G A₀) B
  have h₁ := slotBadProb_le_gapDH G A₀ hR hM hS n B hB
  have h₂ := pkinit_slot_sim_le_of_content (pkinitDHAlg G A₀) hM hR henc n B hB
    (pkinitDH_h3 G A₀ hM hR n B hB)
  have h₃ := slotSimBadProb_le_gapDH G A₀ hR hM hS n B hB
  refine h₀.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans (le_of_eq ?_))
  unfold pkinitGdhBound pkinitSlotDistBound
  ring

/-- **The filtered PKINIT protocol realizes `F_AKE` behind `pkinitSim` under gap
Diffie–Hellman** (genuine UC). Ideal functionality: `F_AKE (SPComp.sample Sec) true`,
authenticated key exchange with uniform keys and unlinked delivery. Real world: the filtered
protocol over the group `G` with the key derivation of RFC 8636. Simulator: `pkinitSim`. For
every environment `Z`, the distance is at most `pkinitGdhBound` plus `pkinitSlotDistBound` at the
oracle reduction of `Z`, which makes `Z.input.rounds` queries. -/
theorem pkinit_filt_realizesSim_gapDH (hR : ReqInj (pkinitDHAlg G A₀))
    (hM : A₀.mode = .rfc8636) (hS : ShareInj (pkinitDHAlg G A₀))
    (henc : ∀ k cf p, A₀.decPart k (A₀.encPart k cf p) = some p) :
    RealizesSim (pkinitFiltOfK (lazyKDF (D := KInp W M) (K := Sec)) (pkinitDHAlg G A₀))
      (F_AKE (SPComp.sample Sec) true) (pkinitSim (pkinitDHAlg G A₀))
      (fun _ Z =>
        pkinitGdhBound G A₀ Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitSlotDistBound (pkinitDHAlg G A₀) Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z)
          (OProt.isQueryBound_oracle_reduction Z)) :=
  fun ζ Z => (pkinit_filt_realizesSim_oracleGame (pkinitDHAlg G A₀) ζ Z).trans
    (pkinit_filt_advantage_le G A₀ hR hM hS henc _ _
      (OProt.isQueryBound_oracle_reduction Z))

omit [SampleableType W] [DecidableEq Ct] [Inhabited Sec] [Inhabited N] in
/-- **The real PKINIT protocol realizes `F_AKE` behind `pkinitSim`, in oracle-game form**
(genuine UC). For every finite set of parties `P` and every environment `Z`, the distance is at
most `pkinitSigBound A P` at the oracle reduction of `Z` plus the advantage of the reduction
between the filtered game and the simulated game. -/
theorem pkinit_realizesSim_oracleGame (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
    (P : Finset PartyId) :
    RealizesSim (pkinitRealOf A) (F_AKE (SPComp.sample Sec) true) (pkinitSim A)
      (fun _ Z =>
        pkinitSigBound A P
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        KeyedGame.advantage (pkinitFiltGameK lazyKDF A) (pkinitSimGame A)
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z)) :=
  Realizes.trans
    (fun _ Z => (Realizes.ofOracleGame OProt.oracle (pkinitRealGameK lazyKDF A)
      (pkinitFiltGameK lazyKDF A) _ Z).trans (advantage_real_filt_le_sigBound A P _))
    (pkinit_filt_realizesSim_oracleGame A)

/-- **PKINIT in DH mode with the key derivation of RFC 8636 realizes the authenticated key
exchange behind `pkinitSim`** (genuine UC). Ideal functionality: `F_AKE (SPComp.sample Sec)
true`. Real world: the real protocol `pkinitRealOf (pkinitDHAlg G A₀)`, signed Diffie–Hellman
over `G` with EncASRepPart sealed under the reply key. Simulator: `pkinitSim`. For injective
encodings, a correct encryption of EncASRepPart, every finite set of
parties `P` and every environment `Z`, the distance is at most the EUF-CMA bound
`pkinitSigBound` plus `pkinitGdhBound` plus `pkinitSlotDistBound` at the oracle reduction of
`Z`. -/
theorem pkinit_realizesSim_gapDH (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀))
    (henc : ∀ k cf p, A₀.decPart k (A₀.encPart k cf p) = some p)
    (P : Finset PartyId) :
    RealizesSim (pkinitRealOf (pkinitDHAlg G A₀)) (F_AKE (SPComp.sample Sec) true)
      (pkinitSim (pkinitDHAlg G A₀))
      (fun _ Z =>
        pkinitSigBound (pkinitDHAlg G A₀) P
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitGdhBound G A₀ Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z) +
        pkinitSlotDistBound (pkinitDHAlg G A₀) Z.input.rounds
          ((OProt.oracle (Q := POEv W N Tm M Sig Ct)
            (A := POOut W N VK SK Sig Sec Ct)).reduction Z)
          (OProt.isQueryBound_oracle_reduction Z)) :=
  fun ζ Z => (pkinit_realizesSim_oracleGame (pkinitDHAlg G A₀) P ζ Z).trans (by
    dsimp only
    rw [add_assoc]
    gcongr
    exact pkinit_filt_advantage_le G A₀ hR hM hS henc _ _
      (OProt.isQueryBound_oracle_reduction Z))

end Final

end CatCrypt.Crypto.PKINIT
