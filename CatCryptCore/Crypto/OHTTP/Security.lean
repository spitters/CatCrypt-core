/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HPKE.BaseCCATimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Oblivious HTTP request privacy from HPKE

Oblivious HTTP (RFC 9458) separates a client's identity from its requests: the client
encapsulates a request to the gateway's public key under HPKE Base mode and sends the
encapsulated request through a relay, which forwards it to the gateway. The HPKE `info`
string (`"message/bhttp request"`, a zero byte and the key-configuration header) is fixed by
the key configuration and is part of the key schedule `S.sched`; the associated data of the
request is a fixed value `aad` (empty in RFC 9458, §4.3).

## The game

`ohttpGame O A b` is request privacy against a relay that also controls clients: the gateway
generates its key pair; the first stage of the relay receives the public key, the random oracle
and the gateway, which opens any encapsulated request `(enc, ad, ct)` and returns the request;
it returns two requests `r₀, r₁`; the client encapsulates `r₀` (`b = true`) or `r₁`
(`b = false`), where `r₁` is replaced by `r₀` when the two lengths differ; the second stage
receives the encapsulated request `(enc*, ct*)` and keeps the random oracle and the gateway,
which refuses `(enc*, aad, ct*)`. The relay learns the plaintext of every other request it
submits, so the game is at least as strong as one where the gateway returns a response
computed from the request. The encapsulated response to the challenge request (RFC 9458, §4.4,
keyed by an HPKE export) is not part of the game.

## Main definitions

* `OHTTPScheme` — HPKE Base mode, the associated data of requests and the request length.
* `RelayAdversary`, `ohttpGame`, `ohttpAdvantage` — the request-privacy game.
* `relayReduction` — the HPKE IND-CCA adversary that runs the relay once; its time
  certificate is derived by `derive_reduction`, over the costed mirror `HPKEAdversary.Timed` of
  `HPKE/BaseCCATimed.lean`.

## Main results

* `ohttpGame_eq_hpkeGame` — the request-privacy game is the HPKE IND-CCA game of
  `relayReduction O A`.
* `ohttp_request_privacy` — for a KEM correct for every random-oracle function, the
  request-privacy advantage is at most the KEM IND-CCA, key-schedule, one-time INT-CTXT and
  one-time IND-CPA advantages of the reductions of `hpke_base_indcca` at `relayReduction O A`.
* `toyOHTTP_romCorrect`, `toyOHTTP_request_privacy` — the hypothesis holds at a concrete
  scheme, and the bound applies there.

## References

* M. Thomson, C. A. Wood, *Oblivious HTTP*, RFC 9458, 2024, §4.3, §6.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, ePrint 2020/1499.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OHTTP

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.HPKE.BaseCCA
open scoped ENNReal

variable {PK SK K C D H Kd AD M CT : Type}

variable (PK SK K C D H Kd AD M CT) in
/-- An Oblivious HTTP key configuration: HPKE Base mode with the request `info` string in its
key schedule, the associated data of encapsulated requests and the length of a request. -/
structure OHTTPScheme where
  /-- HPKE Base mode of the gateway's key configuration. -/
  hpke : HPKEBase PK SK K C D H Kd AD M CT
  /-- The associated data of an encapsulated request. -/
  aad : AD
  /-- The length of a request, which the encapsulated request reveals. -/
  len : M → ℕ

/-- The request the client encapsulates for the bit `b`: `r₀` for `b = true`, and `r₁` for
`b = false` when `r₀` and `r₁` have the same length (`r₀` otherwise). -/
def OHTTPScheme.pick (O : OHTTPScheme PK SK K C D H Kd AD M CT) (r₀ r₁ : M) (b : Bool) : M :=
  if b then r₀ else if O.len r₀ = O.len r₁ then r₁ else r₀

variable (PK C D H AD M CT) in
/-- A two-stage relay with at most `qH` random-oracle queries and `qD` gateway queries in each
stage. A gateway query is an encapsulated request `(enc, ad, ct)`. -/
structure RelayAdversary (qH qD : ℕ) : Type 1 where
  /-- The state passed from the first to the second stage. -/
  St : Type
  /-- The first stage on the gateway public key, returning two requests and a state. -/
  choose : PK → OracleAdv (D ⊕ (C × AD × CT)) (H ⊕ Option M) (M × M × St)
  /-- The second stage on the encapsulated challenge request. -/
  guess : St → C × CT → OracleAdv (D ⊕ (C × AD × CT)) (H ⊕ Option M) Bool
  /-- The first-stage random-oracle query bound. -/
  isQueryBoundH₁ : ∀ pk, (choose pk).IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0) qH
  /-- The first-stage gateway query bound. -/
  isQueryBoundD₁ : ∀ pk, (choose pk).IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1) qD
  /-- The second-stage random-oracle query bound. -/
  isQueryBoundH₂ : ∀ st c, (guess st c).IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0) qH
  /-- The second-stage gateway query bound. -/
  isQueryBoundD₂ : ∀ st c, (guess st c).IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1) qD

variable [DecidableEq D] [Fintype H] [Nonempty H] [DecidableEq C] [DecidableEq AD]
  [DecidableEq CT]

variable (O : OHTTPScheme PK SK K C D H Kd AD M CT)

/-- The request-privacy experiment of Oblivious HTTP against a relay, with challenge bit `b`.
The gateway answers queries with `hpkeProg`: it decapsulates, opens under the key schedule and
returns the request, and in the second stage it refuses the challenge. -/
noncomputable def ohttpGame {qH qD : ℕ} (A : RelayAdversary PK C D H AD M CT qH qD) (b : Bool) :
    PMF Bool :=
  O.hpke.kem.keygen.bind fun kp =>
    (OracleAdv.run roOracle (OracleAdv.subst (hpkeProg O.hpke kp.2 none) (A.choose kp.1))
      emptyTable).bind fun x =>
      (OracleAdv.run roOracle (O.hpke.kem.encaps kp.1) x.2).bind fun e =>
        (OracleAdv.run roOracle
          (OracleAdv.subst (hpkeProg O.hpke kp.2 (some (e.1.2, O.aad,
              O.hpke.aead.enc (O.hpke.sched e.1.1) O.aad (O.pick x.1.1 x.1.2.1 b))))
            (A.guess x.1.2.2 (e.1.2,
              O.hpke.aead.enc (O.hpke.sched e.1.1) O.aad (O.pick x.1.1 x.1.2.1 b)))) e.2).map
          Prod.fst

/-- The request-privacy advantage of the relay `A`. -/
noncomputable def ohttpAdvantage {qH qD : ℕ} (A : RelayAdversary PK C D H AD M CT qH qD) :
    ℝ≥0∞ :=
  Advantage (liftPMF (ohttpGame O A true)) (liftPMF (ohttpGame O A false))

/-- **The HPKE adversary of a relay.** It runs both stages of `A` once with the same queries
and answers; the first stage returns `r₀`, the request `r₁` when the lengths agree (`r₀`
otherwise) and the associated data `aad`. -/
def relayReduction {qH qD : ℕ} (A : RelayAdversary PK C D H AD M CT qH qD) :
    HPKEAdversary PK C D H AD M CT qH qD where
  St := A.St
  choose pk := (A.choose pk).bind fun x => .ret (x.1, O.pick x.1 x.2.1 false, O.aad, x.2.2)
  guess := A.guess
  isQueryBoundH₁ pk := by
    simpa using OracleAdv.isQueryBoundBy_bind (b := 0) (A.isQueryBoundH₁ pk)
      (f := fun x => OracleAdv.ret (x.1, O.pick x.1 x.2.1 false, O.aad, x.2.2)) fun _ => trivial
  isQueryBoundD₁ pk := by
    simpa using OracleAdv.isQueryBoundBy_bind (b := 0) (A.isQueryBoundD₁ pk)
      (f := fun x => OracleAdv.ret (x.1, O.pick x.1 x.2.1 false, O.aad, x.2.2)) fun _ => trivial
  isQueryBoundH₂ := A.isQueryBoundH₂
  isQueryBoundD₂ := A.isQueryBoundD₂

omit [DecidableEq D] [Fintype H] [Nonempty H] [DecidableEq C] [DecidableEq AD]
  [DecidableEq CT] in
/-- The client's request for the bit `b` is the HPKE challenge message for the pair `(r₀, r₁')`
of `relayReduction`. -/
theorem pick_eq (r₀ r₁ : M) (b : Bool) :
    O.pick r₀ r₁ b = if b then r₀ else O.pick r₀ r₁ false := by
  cases b <;> rfl

/-- **The request-privacy game is an HPKE IND-CCA game.** -/
theorem ohttpGame_eq_hpkeGame {qH qD : ℕ} (A : RelayAdversary PK C D H AD M CT qH qD)
    (b : Bool) : ohttpGame O A b = hpkeGame O.hpke (relayReduction O A) b := by
  simp only [ohttpGame, hpkeGame, relayReduction, OracleAdv.subst_bind, OracleAdv.subst_ret,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.bind_bind, PMF.pure_bind, chalCT, ← pick_eq]

/-- The request-privacy advantage of `A` is the HPKE IND-CCA advantage of `relayReduction O A`. -/
theorem ohttpAdvantage_eq_hpkeAdvantage {qH qD : ℕ} (A : RelayAdversary PK C D H AD M CT qH qD) :
    ohttpAdvantage O A = hpkeAdvantage O.hpke (relayReduction O A) := by
  simp only [ohttpAdvantage, hpkeAdvantage, ohttpGame_eq_hpkeGame]

/-- **Oblivious HTTP request privacy.** For an Oblivious HTTP key configuration `O` whose KEM
is correct for every random-oracle function and every relay `A`, the request-privacy advantage
is at most the KEM IND-CCA advantages of `kemReduction`, the key-schedule advantages of
`schedReduction` and the one-time INT-CTXT advantages of `ctxtReduction` for both challenge
bits, plus the one-time IND-CPA advantage of `cpaReduction`, each at `relayReduction O A`. -/
theorem ohttp_request_privacy [Fintype K] [Nonempty K] [Finite D] [Fintype Kd] [Nonempty Kd]
    (hcorr : ROMCorrect O.hpke.kem) {qH qD : ℕ} (A : RelayAdversary PK C D H AD M CT qH qD) :
    ohttpAdvantage O A ≤
      romINDCCAAdvantage O.hpke.kem (kemReduction O.hpke (relayReduction O A) true) +
        schedAdvantage O.hpke.sched (schedReduction O.hpke (relayReduction O A) true) +
        otctxtAdvantage O.hpke.aead (ctxtReduction O.hpke (relayReduction O A) true) +
        otcpaAdvantage O.hpke.aead (cpaReduction O.hpke (relayReduction O A)) +
        otctxtAdvantage O.hpke.aead (ctxtReduction O.hpke (relayReduction O A) false) +
        schedAdvantage O.hpke.sched (schedReduction O.hpke (relayReduction O A) false) +
        romINDCCAAdvantage O.hpke.kem (kemReduction O.hpke (relayReduction O A) false) := by
  have := Fintype.ofFinite D
  rw [ohttpAdvantage_eq_hpkeAdvantage]
  exact hpke_base_indcca O.hpke hcorr (relayReduction O A)

/-! ### A concrete key configuration -/

/-- A concrete Oblivious HTTP key configuration: the KEM over one-point types that
encapsulates the unit key, the constant key schedule, the one-bit one-time pad as the AEAD and
the empty associated data. -/
noncomputable def toyOHTTP : OHTTPScheme Unit Unit Unit Unit Unit Unit Bool Unit Bool Bool where
  hpke :=
    { kem := { keygen := PMF.pure ((), ()), encaps := fun _ => .ret ((), ()),
               decaps := fun _ _ => .ret (some ()) }
      sched := fun _ => true
      aead := { enc := fun kd _ m => xor kd m, dec := fun kd _ ct => some (xor kd ct) } }
  aad := ()
  len := fun _ => 1

/-- The KEM of `toyOHTTP` is correct for every random-oracle function. -/
theorem toyOHTTP_romCorrect : ROMCorrect toyOHTTP.hpke.kem := by
  intro kp _ f e _
  simp [toyOHTTP, OracleAdv.run_ret, PMF.pure_map]

/-- `ohttp_request_privacy` at the concrete key configuration `toyOHTTP`. -/
theorem toyOHTTP_request_privacy {qH qD : ℕ}
    (A : RelayAdversary Unit Unit Unit Unit Unit Bool Bool qH qD) :
    ohttpAdvantage toyOHTTP A ≤
      romINDCCAAdvantage toyOHTTP.hpke.kem
          (kemReduction toyOHTTP.hpke (relayReduction toyOHTTP A) true) +
        schedAdvantage toyOHTTP.hpke.sched
          (schedReduction toyOHTTP.hpke (relayReduction toyOHTTP A) true) +
        otctxtAdvantage toyOHTTP.hpke.aead
          (ctxtReduction toyOHTTP.hpke (relayReduction toyOHTTP A) true) +
        otcpaAdvantage toyOHTTP.hpke.aead (cpaReduction toyOHTTP.hpke (relayReduction toyOHTTP A)) +
        otctxtAdvantage toyOHTTP.hpke.aead
          (ctxtReduction toyOHTTP.hpke (relayReduction toyOHTTP A) false) +
        schedAdvantage toyOHTTP.hpke.sched
          (schedReduction toyOHTTP.hpke (relayReduction toyOHTTP A) false) +
        romINDCCAAdvantage toyOHTTP.hpke.kem
          (kemReduction toyOHTTP.hpke (relayReduction toyOHTTP A) false) :=
  ohttp_request_privacy toyOHTTP toyOHTTP_romCorrect A


time_cert_try derive_reduction relayReduction

end CatCrypt.Crypto.OHTTP
