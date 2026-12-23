/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ACME.FullSecurity
public import CatCryptCore.Crypto.TLS.Bertie.Spec

/-!
# Witness of the ACME forgery bound

`acme_end_to_end` with ECDSA P-256 and SHA-256 (the algorithm ES256 that RFC 8555 §6.2 requires
of every server) as both the CA and the account signature scheme, at the libcrux-specs functions
of `ecdsaP256PSig`; domains, subject keys, certificates and account signatures are byte arrays,
and challenge tokens are 128-bit strings (RFC 8555 §8.1 asks for at least 128 bits of entropy).
The signed content is `tlsCVContent` of SHA-256 of the concatenation of domain and key, the
message encoding of `ecdsaP256PSig`. The adversary `acmeOneOrderAdv` sends one order with the
zero token and outputs the certificate it receives. The term of the bound that is not the
advantage of a reduction is `1 / 2 ^ 128`.

## Main definitions

* `acmeES256` — ECDSA P-256 over the requests `(domain, key)`
* `acmeOneOrderAdv` — the adversary with one order query

## Main results

* `acme_end_to_end_witness` — the bound of `acme_end_to_end` at `acmeES256` and
  `acmeOneOrderAdv`, with its remainder below `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ACME.FullSecurity

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.ACME.Scheme CatCrypt.Crypto.ACME.Reduction
open CatCrypt.Crypto.TLS.Bertie.Spec (ecdsaP256PSig)
open scoped ENNReal

/-- ECDSA P-256 with SHA-256 over requests `(domain, key)` of byte arrays, signing the
concatenation of domain and key. -/
noncomputable def acmeES256 :
    SigScheme (Array Int × Array Int) (Array Int) (Array Int) (Array Int) :=
  (ecdsaP256PSig fun m : Array Int × Array Int => m.1 ++ m.2).toSigScheme

/-- The adversary that sends one order for the empty domain and key with the zero token and
outputs the certificate it receives, or the empty array when none is issued. -/
def acmeOneOrderAdv :
    ACMEAdversary (Array Int) (Array Int) (BitVec 128) (Array Int) (Array Int) (Array Int)
      (Array Int) where
  run _ := .query (.order #[] #[] 0) fun a => .pure ((#[], #[]), a.2.getD #[])

/-- **`acme_end_to_end` at `acmeES256` and `acmeOneOrderAdv`**, one order query and 128-bit
tokens, with the remainder `1 / 2 ^ 128` below `1`. -/
theorem acme_end_to_end_witness :
    acmeForgeAdvantage acmeES256 acmeES256 acmeOneOrderAdv ≤
      eufcmaAdvantage acmeES256 (acmeCAReduction acmeES256 acmeOneOrderAdv) +
        eufcmaAdvantage acmeES256 (acmeAcctReduction acmeES256 acmeES256 acmeOneOrderAdv) +
        ((1 : ℕ) : ℝ≥0∞) / Fintype.card (BitVec 128) ∧
      ((1 : ℕ) : ℝ≥0∞) / Fintype.card (BitVec 128) < 1 := by
  refine ⟨acme_end_to_end acmeES256 acmeES256 acmeOneOrderAdv 1 (fun _ => ?_) ?_, ?_⟩
  · simp [acmeOneOrderAdv, QueryCostLe, ACMEQuery.orderCost]
  · exact liftPMF_isPure _
  · simp only [Nat.cast_one, one_div, ENNReal.inv_lt_one, Nat.one_lt_cast]
    exact Fintype.one_lt_card_iff.2 ⟨0, 1, by decide⟩

end CatCrypt.Crypto.ACME.FullSecurity
