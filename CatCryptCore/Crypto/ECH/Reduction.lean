/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ECH.Security
public import CatCryptCore.Crypto.HPKE.BaseCCADHKEM

/-!
# ECH over DHKEM with the HKDF key schedule

ECH configs use HPKE Base mode with DHKEM (RFC 9180, §4.1) and the HKDF key schedule
(§5.1). This file instantiates the client-hello privacy bound of `Security.ech_advantage_le`
with these components: the KEM term becomes a strong Diffie–Hellman term
(`hpke_base_indcca_dhkem`), and the key-schedule term becomes the PRF advantages of HKDF
Extract and Expand keyed by the KEM shared secret (`hkdfSched_advantage_le`).

## Main definitions

* `hkdfSched` — the HPKE key schedule as HKDF Extract-then-Expand keyed by the KEM key

## Main results

* `ech_advantage_le_dhkem` — the ECH advantage over DHKEM is at most strong-DH, key-schedule
  and one-time AEAD advantages of explicit reductions from the ECH adversary
* `ech_advantage_le_dhkem_hkdf` — with the HKDF key schedule, the key-schedule terms are
  replaced by PRF advantages of HKDF Extract and Expand

## References

* E. Rescorla, K. Oku, N. Sullivan, C. A. Wood, *TLS Encrypted Client Hello*,
  draft-ietf-tls-esni.
* R. Barnes, K. Bhargavan, B. Lipp, C. Wood, *Hybrid Public Key Encryption*, RFC 9180.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ECH.Reduction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.HPKE.BaseCCADHKEM
  CatCrypt.Crypto.HPKE.DHKEM
open CatCrypt.Crypto.Constructions.HKDFPRF (hkdfSalted MsgInj extractAdv expandAdv)
open CatCrypt.Crypto.ECH.Scheme
open scoped ENNReal

variable {Sc P K Kd AD I M CT : Type} [Fintype Sc] [Nonempty Sc] [DecidableEq P] [Fintype P]
  [Fintype K] [Nonempty K] [DecidableEq AD] [DecidableEq CT]

/-- **Client-hello privacy of ECH with DHKEM.** For an ECH config with HPKE Base mode over
DHKEM on the Diffie–Hellman group `G`, the key schedule `sched` and the AEAD `aead`, and every
client-hello privacy adversary `A`, the advantage is at most the strong-DH advantages of
`dhkemReduction (kemReduction S B b)`, the key-schedule advantages of `schedReduction S B b`
and the one-time INT-CTXT advantages of `ctxtReduction S B b` for both bits `b`, plus the
one-time IND-CPA advantage of `cpaReduction S B`, with `S = hpkeDHKEM G sched aead` and
`B = echReduction encode A`. -/
theorem ech_advantage_le_dhkem [Fintype Kd] [Nonempty Kd] (G : DHGroup Sc P) (sched : K → Kd)
    (aead : OTAEAD Kd AD M CT) (encode : I → M) {qH qD : ℕ}
    (A : ECHAdversary P P (KDFDom P) K AD I M CT qH qD) :
    echAdvantage ⟨hpkeDHKEM G sched aead, encode⟩ A ≤
      stdhAdvantage G (dhkemReduction
          (kemReduction (hpkeDHKEM G sched aead) (echReduction encode A) true)) +
        schedAdvantage sched
          (schedReduction (hpkeDHKEM G sched aead) (echReduction encode A) true) +
        otctxtAdvantage aead
          (ctxtReduction (hpkeDHKEM G sched aead) (echReduction encode A) true) +
        otcpaAdvantage aead (cpaReduction (hpkeDHKEM G sched aead) (echReduction encode A)) +
        otctxtAdvantage aead
          (ctxtReduction (hpkeDHKEM G sched aead) (echReduction encode A) false) +
        schedAdvantage sched
          (schedReduction (hpkeDHKEM G sched aead) (echReduction encode A) false) +
        stdhAdvantage G (dhkemReduction
          (kemReduction (hpkeDHKEM G sched aead) (echReduction encode A) false)) :=
  hpke_base_indcca_dhkem G sched aead (echReduction encode A)

variable {Kb Dh L Kp Mi : Type} [Fintype Kb] [Nonempty Kb] [DecidableEq Kb] [Fintype Kp]
  [Nonempty Kp] [DecidableEq Dh] [DecidableEq L] [DecidableEq Mi]

/-- The HPKE key schedule as HKDF Extract-then-Expand keyed by the KEM key as the salt, with
the fixed input keying material `ikm`, the key and the base nonce expanded at the labels
`iKey` and `iNonce`. -/
def hkdfSched (X : K → Mi → Kp) (Hh : Kp → Dh → Kb) (msg : Option Kb → L → ℕ → Dh) (n : ℕ)
    (ikm : Mi) (iKey iNonce : L) (k : K) : List.Vector Kb n × List.Vector Kb n :=
  (hkdfSalted X Hh msg n ikm k iKey, hkdfSalted X Hh msg n ikm k iNonce)

/-- **Client-hello privacy of ECH with DHKEM and the HKDF key schedule.** With the key
schedule `hkdfSched` (labels `iKey ≠ iNonce`, `msg` injective), the key-schedule terms of
`ech_advantage_le_dhkem` are bounded by the PRF advantages of the extraction `X` against
`extractAdv` and of the expansion `Hh` against `expandAdv`, each run on
`schedPrfAdv iKey iNonce (schedReduction S B b)`. Every term is the advantage of an explicit
reduction from `A` against the strong-DH problem, a PRF or the one-time AEAD. -/
theorem ech_advantage_le_dhkem_hkdf (G : DHGroup Sc P) (X : K → Mi → Kp) (Hh : Kp → Dh → Kb)
    {msg : Option Kb → L → ℕ → Dh} (hinj : MsgInj msg) (n : ℕ) (ikm : Mi) {iKey iNonce : L}
    (hne : iKey ≠ iNonce) (aead : OTAEAD (List.Vector Kb n × List.Vector Kb n) AD M CT)
    (encode : I → M) {qH qD : ℕ} (A : ECHAdversary P P (KDFDom P) K AD I M CT qH qD) :
    echAdvantage ⟨hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead, encode⟩ A ≤
      stdhAdvantage G (dhkemReduction (kemReduction
          (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A) true)) +
        (PRF_q_Advantage X (extractAdv Hh msg n ikm (schedPrfAdv iKey iNonce (schedReduction
            (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)
            true))) +
          PRF_q_Advantage Hh (expandAdv msg n (schedPrfAdv iKey iNonce (schedReduction
            (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)
            true)))) +
        otctxtAdvantage aead (ctxtReduction
          (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A) true) +
        otcpaAdvantage aead (cpaReduction
          (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)) +
        otctxtAdvantage aead (ctxtReduction
          (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)
          false) +
        (PRF_q_Advantage X (extractAdv Hh msg n ikm (schedPrfAdv iKey iNonce (schedReduction
            (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)
            false))) +
          PRF_q_Advantage Hh (expandAdv msg n (schedPrfAdv iKey iNonce (schedReduction
            (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)
            false)))) +
        stdhAdvantage G (dhkemReduction (kemReduction
          (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead) (echReduction encode A)
          false)) := by
  have hk := fun b : Bool => hkdfSched_advantage_le X Hh hinj n ikm hne
    (schedReduction (hpkeDHKEM G (hkdfSched X Hh msg n ikm iKey iNonce) aead)
      (echReduction encode A) b)
  refine (ech_advantage_le_dhkem G _ aead encode A).trans ?_
  gcongr <;> exact hk _

end CatCrypt.Crypto.ECH.Reduction
