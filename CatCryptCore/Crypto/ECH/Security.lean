/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ECH.Scheme

/-!
# Encrypted Client Hello (ECH): client-hello privacy from HPKE

The client-hello privacy experiment `Scheme.echGame` is the IND-CCA experiment of HPKE Base
mode on `Scheme.echReduction E.encode A`, so the HPKE Base mode bound `hpke_base_indcca`
(Alwen–Blanchet–Hauck–Kiltz–Lipp–Riepel, EUROCRYPT 2021) bounds the advantage of every ECH
adversary by the advantages of explicit reductions against the KEM, the key schedule and the
one-time AEAD.

## Main definitions

* `hpkeBaseBound S B` — the bound of `hpke_base_indcca` at the HPKE adversary `B`

## Main results

* `ech_advantage_le` — for a KEM correct for every random-oracle function and every
  client-hello privacy adversary `A`,
  `echAdvantage E A ≤ hpkeBaseBound E.hpke (echReduction E.encode A)`

## References

* E. Rescorla, K. Oku, N. Sullivan, C. A. Wood, *TLS Encrypted Client Hello*,
  draft-ietf-tls-esni.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ECH.Security

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.HPKE.BaseCCA
open CatCrypt.Crypto.ECH.Scheme
open scoped ENNReal

variable {PK SK K C D H Kd AD I M CT : Type} [DecidableEq D] [Fintype H] [Nonempty H]
  [DecidableEq C] [DecidableEq AD] [DecidableEq CT]

/-- The HPKE Base mode bound of `hpke_base_indcca` for the HPKE adversary `B`: the KEM
IND-CCA advantages of `kemReduction S B b`, the key-schedule advantages of
`schedReduction S B b` and the one-time INT-CTXT advantages of `ctxtReduction S B b` for
both challenge bits `b`, and the one-time IND-CPA advantage of `cpaReduction S B`. -/
noncomputable def hpkeBaseBound [Fintype K] [Nonempty K] [Fintype Kd] [Nonempty Kd]
    (S : HPKEBase PK SK K C D H Kd AD M CT) {qH qD : ℕ}
    (B : HPKEAdversary PK C D H AD M CT qH qD) : ℝ≥0∞ :=
  romINDCCAAdvantage S.kem (kemReduction S B true) +
    schedAdvantage S.sched (schedReduction S B true) +
    otctxtAdvantage S.aead (ctxtReduction S B true) +
    otcpaAdvantage S.aead (cpaReduction S B) +
    otctxtAdvantage S.aead (ctxtReduction S B false) +
    schedAdvantage S.sched (schedReduction S B false) +
    romINDCCAAdvantage S.kem (kemReduction S B false)

/-- **Client-hello privacy of ECH.** For an ECH config whose KEM is correct for every
random-oracle function and every client-hello privacy adversary `A`, the advantage of `A`
is at most `hpkeBaseBound` at `echReduction E.encode A`: the KEM IND-CCA, key-schedule and
one-time INT-CTXT advantages of the reductions of `hpke_base_indcca` for both challenge bits,
and the one-time IND-CPA advantage, each reduction run on `echReduction E.encode A`. -/
theorem ech_advantage_le [Fintype K] [Nonempty K] [Fintype D] [Fintype Kd] [Nonempty Kd]
    (E : ECHScheme PK SK K C D H Kd AD I M CT) (hcorr : ROMCorrect E.hpke.kem) {qH qD : ℕ}
    (A : ECHAdversary PK C D H AD I M CT qH qD) :
    echAdvantage E A ≤ hpkeBaseBound E.hpke (echReduction E.encode A) :=
  hpke_base_indcca E.hpke hcorr (echReduction E.encode A)

end CatCrypt.Crypto.ECH.Security
