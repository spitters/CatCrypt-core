/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ACME.Reduction
public import CatCryptCore.Crypto.UCConcrete
public import CatCryptCore.Crypto.UCDSL

/-!
# ACME — Unforgeability and Concrete UC Security

Connects the forgery bound of `Reduction.lean` to the relying-party game pair of
`Security.lean` and to concrete UC emulation.

**Bound**: for every adversary `A` with at most `q` order queries,
`eufcmaAdvantage ca (acmeCAReduction acct A) +
eufcmaAdvantage acct (acmeAcctReduction ca acct A) + q / |T|`.
**Security notion**: unforgeability of certificates for domains whose
challenges the adversary never answered.

## Main results

* `acme_end_to_end` — the forgery bound
* `acmeVerifyGameAdvBoundC` — the relying-party pair as a `GameAdvBoundC`
* `acmeUCFromGameC` — concrete UC emulation as an instance of `UCFromGameC`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ACME.FullSecurity

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.ACME.Scheme CatCrypt.Crypto.ACME.Security CatCrypt.Crypto.ACME.Reduction
open CatCrypt.Crypto.UCDSL CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {D K T CPK CSK Cert APK ASK ASig : Type}
  [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D] [DecidableEq K]
  [Inhabited D] [Inhabited K] [Inhabited ASig]

/-- **End-to-end ACME unforgeability, per adversary**: for heap-independent CA
    key generation and every adversary `A` with at most `q` order queries, the
    forgery advantage is at most the EUF-CMA advantages of the explicit
    reductions `acmeCAReduction acct A` and `acmeAcctReduction ca acct A` plus
    `q / |T|`. -/
theorem acme_end_to_end (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert) (q : ℕ)
    (hq : ∀ pks, QueryCostLe ACMEQuery.orderCost (A.run pks) q)
    (hca : SPComp.IsPure ca.keygen) :
    acmeForgeAdvantage ca acct A ≤
      eufcmaAdvantage ca (acmeCAReduction acct A) +
        eufcmaAdvantage acct (acmeAcctReduction ca acct A) + q / Fintype.card T :=
  acme_forge_advantage_le ca acct A q hq hca

/-- The relying-party game bound: the two EUF-CMA advantages and the
    token-guessing term of `acme_forge_advantage_le`. -/
noncomputable def acmeGameBound (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert)
    (q : ℕ) : Unit → (Bool → SPComp Bool) → ℝ≥0∞ :=
  fun _ _ => eufcmaAdvantage ca (acmeCAReduction acct A) +
    eufcmaAdvantage acct (acmeAcctReduction ca acct A) + q / Fintype.card T

/-- Every distinguisher's advantage on the relying-party pair is at most
    `acmeGameBound ca acct A q`, from `acme_verify_advantage_le` and
    `acme_forge_advantage_le`. -/
theorem acmeVerifyGameAdvBoundC (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert) (q : ℕ)
    (hq : ∀ pks, QueryCostLe ACMEQuery.orderCost (A.run pks) q)
    (hca : SPComp.IsPure ca.keygen) :
    GameAdvBoundC (acmeVerifyReal ca acct A) (acmeVerifyIdeal ca acct A)
      (acmeGameBound ca acct A q) :=
  ⟨fun _ D' => (acme_verify_advantage_le ca acct A D').trans
    (acme_forge_advantage_le ca acct A q hq hca)⟩

/-- **ACME concrete UC security** as an instance of `UCFromGameC`: for heap-independent CA key
    generation, a heap-independent forgery experiment and an adversary `A` with at most `q`
    order queries, the real relying party UC-emulates the ideal CA functionality with simulator
    the adversary and, for adversary `A'` and environment `Z`, the bound `acmeGameBound ca acct A q`
    at `envReduction A' Z`: the EUF-CMA advantages of `acmeCAReduction acct A` and
    `acmeAcctReduction ca acct A` plus `q / |T|`. -/
theorem acmeUCFromGameC (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert) (q : ℕ)
    (hq : ∀ pks, QueryCostLe ACMEQuery.orderCost (A.run pks) q)
    (hca : SPComp.IsPure ca.keygen) (hRun : SPComp.IsPure (acmeRun ca acct A)) (V : Type) :
    UCFromGameC (acmeVerifyReal ca acct A) (acmeVerifyIdeal ca acct A) V
      (acmeGameBound ca acct A q) :=
  haveI := acmeVerifyGameAdvBoundC ca acct A q hq hca
  haveI : PureGame (acmeVerifyReal ca acct A) :=
    ⟨fun _ => SPComp.bind_isPure hRun fun _ => SPComp.pure_isPure _⟩
  haveI : PureGame (acmeVerifyIdeal ca acct A) :=
    ⟨fun _ => SPComp.bind_isPure hRun fun _ => SPComp.pure_isPure _⟩
  inferInstance

end CatCrypt.Crypto.ACME.FullSecurity
