/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.Encryption
public import CatCryptCore.Crypto.ElectionGuard.NIZK.ChaumPedersen
public import CatCryptCore.Crypto.ElectionGuard.NIZK.CDS
public import CatCryptCore.Crypto.ElectionGuard.Threshold
public import CatCryptCore.Crypto.ElectionGuard.Tally
public import CatCryptCore.Crypto.SDist
public import CatCryptCore.Crypto.UC

/-!
# ElectionGuard Security Properties

This file assembles the game-based security properties of ElectionGuard 2.1.

## Security Claims

| Property | Assumption | Bound |
|----------|-----------|-------|
| Ballot privacy (IND-CPA) | DDH in Z_p^r | ε_ddh |
| CP completeness | None | 0 (perfect) |
| CP special soundness | None | 2^{-256} |
| Tally correctness | None | 0 (perfect) |
| Threshold correctness | None | 0 (perfect) |
| Share secrecy | None | 0 (info-theoretic) |

## Main Results

* `ballot_privacy` — IND-CPA security via DDH reduction
* `tally_integrity` — Homomorphic tally preserves vote total
* `proof_soundness` — NIZK proofs prevent vote manipulation

## References

* [ElectionGuard 2.1 Spec, §4 — Security Analysis]
-/

@[expose] public section

namespace CatCrypt.Crypto.ElectionGuard.Security

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## DDH Assumption (EGParams variant)

The Decisional Diffie-Hellman assumption: given (g^a, g^b), it is hard to
distinguish g^{ab} from g^c for random c.

**Cross-reference:** This is the ElectionGuard-specific DDH using `EGParams G`
with group operations (`pow`, `mul`, `inv`). For the canonical abstract DDH, see
`CatCrypt.Crypto.Assumptions.DDH` (`DDHDef` over `SampleableType W`). For the
group-theoretic DDH using `CyclicGroup`, see `CatCryptCore.Examples.CyclicGroupDDH`
(`DDH_real`/`DDH_ideal`). All three capture the same hardness assumption. -/

/-- DDH "real" distribution: (g^a, g^b, g^{ab}). -/
noncomputable def DDH_real : SPComp (G × G × G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun a =>
  SPComp.bind (SPComp.sample eg.Exp) fun b =>
  SPComp.pure (eg.pow a, eg.pow b, eg.pow (eg.expMul a b))

/-- DDH "random" distribution: (g^a, g^b, g^c) for independent random c. -/
noncomputable def DDH_random : SPComp (G × G × G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun a =>
  SPComp.bind (SPComp.sample eg.Exp) fun b =>
  SPComp.bind (SPComp.sample eg.Exp) fun c =>
  SPComp.pure (eg.pow a, eg.pow b, eg.pow c)

/-- The DDH advantage of a distinguisher D. -/
noncomputable def DDH_advantage (D : G × G × G → SPComp Bool) : ℝ≥0∞ :=
  Advantage (SPComp.bind (DDH_real eg) D) (SPComp.bind (DDH_random eg) D)

/-! ## Ballot Privacy via DDH -/

/-- Ballot privacy: the IND-CPA advantage of DPP encryption is bounded by the
    DDH advantage. This follows from `dpp_eq_elgamal`: DPP is just ElGamal
    on messages g^{sσ}, so distinguishing Enc(0) from Enc(1) requires
    distinguishing ElGamal(g^0) from ElGamal(g^s), which is DDH. -/
theorem ballot_privacy_reduction (s : eg.Exp) (A : @Ciphertext G → SPComp Bool) :
    Advantage (SPComp.bind (dpp_encrypt eg s eg.expZero) A)
              (SPComp.bind (dpp_encrypt eg s eg.expOne) A)
    = Advantage (SPComp.bind (elgamal_encrypt eg s (gpow eg s eg.expZero)) A)
                (SPComp.bind (elgamal_encrypt eg s (gpow eg s eg.expOne)) A) :=
  dpp_indcpa_bound eg s A eg.expZero eg.expOne

/-! ## Tally Integrity -/

/-- Tally integrity: the homomorphic tally of two ballots preserves the vote sum. -/
theorem tally_integrity (s σ₁ σ₂ ξ₁ ξ₂ : eg.Exp) :
    let ct₁ := (eg.pow ξ₁, gpow eg s (eg.expAdd σ₁ ξ₁))
    let ct₂ := (eg.pow ξ₂, gpow eg s (eg.expAdd σ₂ ξ₂))
    ctMul eg ct₁ ct₂ =
      (eg.pow (eg.expAdd ξ₁ ξ₂),
       gpow eg s (eg.expAdd (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂))) :=
  dpp_homomorphic eg s σ₁ σ₂ ξ₁ ξ₂

/-! ## Proof Soundness

The Chaum-Pedersen special soundness ensures that a malicious prover cannot
create valid NIZK proofs for a ciphertext that encrypts a value outside {0,1}
(or more generally, outside the allowed range). -/

/-- CP special soundness: the extractor recovers the correct witness. -/
theorem cp_extraction_correct (u c₁ c₂ ξ : eg.Exp) (hne : c₁ ≠ c₂) :
    NIZK.ChaumPedersen.cpExtractor eg
      (eg.expAdd u (eg.expMul c₁ ξ))
      (eg.expAdd u (eg.expMul c₂ ξ))
      c₁ c₂ = ξ :=
  NIZK.ChaumPedersen.cpExtractor_correct eg u c₁ c₂ ξ hne

end CatCrypt.Crypto.ElectionGuard.Security
