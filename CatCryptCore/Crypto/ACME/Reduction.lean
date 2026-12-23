/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ACME.Security
public import CatCryptCore.Crypto.GameReject

/-!
# ACME Forgery Bound: Two EUF-CMA Reductions and Token Guessing (RFC 8555)

Fidelity: RFC 8555 issuance with account-signed requests, per-account domain
authorizations and challenge tokens that reach only the domain controller.
Certificate privacy is not modeled (certificates are public).

A forgery of `Scheme.acmeForgeGame` is one of three events of the experiment:

* the candidate certificate's `(domain, key)` was never signed by the CA — a
  forgery against the CA signature scheme, whose probability is the EUF-CMA
  advantage of `acmeCAReduction A` (`acme_ca_event_eq`);
* a finalize request claiming the honest account carries a valid account
  signature on a `(domain, key)` that the domain controller never signed — a
  forgery against the account signature scheme, whose probability is the
  EUF-CMA advantage of `acmeAcctReduction A` (`acme_acct_event_eq`);
* the response of an adversarial order matched the fresh challenge token,
  which has probability at most `q / |T|` for an adversary with at most `q`
  order queries (`acme_token_event_le`).

Each reduction samples the other key pair itself and answers the issuance
queries with its own signing oracle (`acmeCAImpl`, `acmeAcctImpl`), carrying
the query records through `OracleProg.collectLog`; the token term is the union
bound `OracleProg.runWith_any_le`.

## Main results

* `acme_forge_advantage_le` — for every adversary `A` with at most `q` order
  queries, `acmeForgeAdvantage ca acct A ≤
  eufcmaAdvantage ca (acmeCAReduction acct A) +
  eufcmaAdvantage acct (acmeAcctReduction ca A) + q / |T|`

## References

* RFC 8555 — Automatic Certificate Management Environment (ACME)
* Bhargavan, Bichhawat, Hosseyni, Kuchta, Lipp, Maffei —
  DY* analysis of ACME, CCS 2021
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ACME.Reduction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.ACME.Scheme
open scoped ENNReal

/-! ## ACME events -/

variable {D K T CPK CSK Cert APK ASK ASig : Type}
  [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D] [DecidableEq K]

omit [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D] [DecidableEq K] in
/-- The messages signed by the honest account key are the messages the domain
    controller ordered. -/
theorem acctPairs_fst (log : List (ACMEEvent D K Cert ASig)) :
    (log.flatMap ACMEEvent.acctPairs).map Prod.fst = log.flatMap ACMEEvent.honestMsgs := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    cases e <;> simp [ACMEEvent.acctPairs, ACMEEvent.honestMsgs, ih]

/-- The candidate's `(domain, key)` was not signed by the CA: a CA forgery. -/
def acmeCAEvent (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (r : ACMERecord D K CPK APK Cert ASig) : Bool :=
  acmeCertAccept ca r &&
    !((r.log.flatMap (ACMEEvent.caPairs (acct.verify r.apk))).map Prod.fst).contains r.cand.1

/-- The first finalize request whose account signature verifies on a message
    the domain controller did not sign. -/
def acmeAcctForgery (acct : SigScheme (D × K) APK ASK ASig) (apk : APK)
    (log : List (ACMEEvent D K Cert ASig)) : Option ((D × K) × ASig) :=
  (log.flatMap ACMEEvent.submitted).find? fun s =>
    acct.verify apk s.1 s.2 && !((log.flatMap ACMEEvent.acctPairs).map Prod.fst).contains s.1

/-- A finalize request carries an account forgery: the output of
    `acmeAcctForgery` (or the default candidate) verifies on a message the
    domain controller did not sign. -/
def acmeAcctEvent [Inhabited D] [Inhabited K] [Inhabited ASig]
    (acct : SigScheme (D × K) APK ASK ASig) (r : ACMERecord D K CPK APK Cert ASig) : Bool :=
  let s := (acmeAcctForgery acct r.apk r.log).getD default
  acct.verify r.apk s.1 s.2 && !((r.log.flatMap ACMEEvent.acctPairs).map Prod.fst).contains s.1

/-- The response of an adversarial order matched the challenge token. -/
def acmeTokenEvent (r : ACMERecord D K CPK APK Cert ASig) : Bool :=
  r.log.any ACMEEvent.hitOf

/-- A forgery is a CA forgery, an account forgery or a token hit. -/
theorem acme_forge_split [Inhabited D] [Inhabited K] [Inhabited ASig]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (r : ACMERecord D K CPK APK Cert ASig)
    (hw : (acmeCertAccept ca r && !acmeIssued r) = true) :
    (acmeCAEvent ca acct r || acmeAcctEvent acct r || acmeTokenEvent r) = true := by
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, acmeIssued,
    List.contains_eq_mem, decide_eq_false_iff_not] at hw
  obtain ⟨hacc, hni⟩ := hw
  by_cases hca : acmeCAEvent ca acct r = true
  · simp [hca]
  simp only [acmeCAEvent, hacc, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not, not_not] at hca
  obtain ⟨⟨m, c⟩, hmem, hm⟩ := List.mem_map.1 hca
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.1 hmem
  simp only at hm
  subst hm
  cases e with
  | honest m' σ c' =>
    simp only [ACMEEvent.caPairs, List.mem_singleton, Prod.mk.injEq] at hpe
    exact absurd (List.mem_flatMap.2 ⟨_, he, by simp [ACMEEvent.honestMsgs, hpe.1]⟩) hni
  | finalize m' σ oc =>
    simp only [ACMEEvent.caPairs] at hpe
    split_ifs at hpe with hv
    · obtain ⟨c', -, hc'⟩ := List.mem_map.1 hpe
      obtain ⟨hm', -⟩ := Prod.mk.inj hc'
      subst hm'
      have hsub : (r.cand.1, σ) ∈ r.log.flatMap ACMEEvent.submitted :=
        List.mem_flatMap.2 ⟨_, he, by simp [ACMEEvent.submitted]⟩
      have hacct : acmeAcctEvent acct r = true := by
        unfold acmeAcctEvent acmeAcctForgery
        cases hs : (r.log.flatMap ACMEEvent.submitted).find? (fun s =>
            acct.verify r.apk s.1 s.2 &&
              !((r.log.flatMap ACMEEvent.acctPairs).map Prod.fst).contains s.1) with
        | none =>
          have := List.find?_eq_none.1 hs _ hsub
          simp only [acctPairs_fst] at this
          simp [hv, hni] at this
        | some s => simpa using List.find?_some hs
      simp [hacct]
    · simp at hpe
  | order m' hit oc =>
    simp only [ACMEEvent.caPairs] at hpe
    split_ifs at hpe with hh
    · have htok : acmeTokenEvent r = true :=
        List.any_eq_true.2 ⟨_, he, by simp [ACMEEvent.hitOf, hh]⟩
      simp [htok]
    · simp at hpe

/-! ## Reduction to the CA signature scheme -/

/-- The issuance oracle with CA signing as queries, under the honest account key
    pair `(hpk, hsk)` sampled by the reduction. -/
noncomputable def acmeCAImpl (acct : SigScheme (D × K) APK ASK ASig) (hpk : APK) (hsk : ASK) :
    ACMEQuery D K T ASig →
      OracleProg (D × K) Cert (ACMEAnswer ASig Cert × List (ACMEEvent D K Cert ASig))
  | .honest d k =>
      .lift (acct.sign hsk (d, k)) fun σ =>
      .query (d, k) fun c => .pure ((some σ, some c), [.honest (d, k) σ c])
  | .finalize d k σ =>
      if acct.verify hpk (d, k) σ then
        .query (d, k) fun c => .pure ((none, some c), [.finalize (d, k) σ (some c)])
      else .pure ((none, none), [.finalize (d, k) σ none])
  | .order d k t =>
      .lift (SPComp.sample T) fun t₀ =>
      if t = t₀ then
        .query (d, k) fun c => .pure ((none, some c), [.order (d, k) true (some c)])
      else .pure ((none, none), [.order (d, k) false none])

/-- The EUF-CMA adversary against the CA signature scheme: sample the honest
    account key pair, run `A` with the issuance queries answered by
    `acmeCAImpl`, and output `A`'s candidate certificate. -/
noncomputable def acmeCAReduction (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) : EUFCMAAdversary (D × K) CPK CSK Cert where
  run cpk := .lift acct.keygen fun aks =>
    (OracleProg.collectLog (acmeCAImpl acct aks.1 aks.2) (A.run (cpk, aks.1))).bind fun x => .pure x.1

omit [DecidableEq D] [DecidableEq K] in
theorem acmeCAImpl_runWith (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (csk : CSK) (hpk : APK) (hsk : ASK)
    (q : ACMEQuery D K T ASig) :
    (acmeCAImpl acct hpk hsk q).runWith (OracleProg.logging (ca.sign csk)) =
      SPComp.bind (acmeOracle ca acct csk hpk hsk q) fun rl =>
        SPComp.pure (rl, rl.2.flatMap (ACMEEvent.caPairs (acct.verify hpk))) := by
  cases q with
  | honest d k =>
    simp [acmeCAImpl, acmeOracle, OracleProg.logging, ACMEEvent.caPairs, SPComp.bind_assoc,
      SPComp.pure_bind]
  | finalize d k σ =>
    by_cases hv : acct.verify hpk (d, k) σ = true <;>
      simp [acmeCAImpl, acmeOracle, OracleProg.logging, ACMEEvent.caPairs, SPComp.bind_assoc,
        SPComp.pure_bind, hv]
  | order d k t =>
    simp only [acmeCAImpl, acmeOracle, OracleProg.runWith_lift, SPComp.bind_assoc]
    refine congrArg (SPComp.bind _) (funext fun t₀ => ?_)
    by_cases ht : t = t₀ <;>
      simp [OracleProg.logging, ACMEEvent.caPairs, SPComp.bind_assoc, SPComp.pure_bind, ht]

/-- **CA forgery event, per adversary**: the probability of `acmeCAEvent` is the
    EUF-CMA advantage of `acmeCAReduction acct A` against the CA scheme. -/
theorem acme_ca_event_eq (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert) :
    prTrue (SPComp.bind (acmeRun ca acct A) fun r => SPComp.pure (acmeCAEvent ca acct r))
      Heap.empty = eufcmaAdvantage ca (acmeCAReduction acct A) := by
  unfold eufcmaAdvantage eufcmaGame acmeRun acmeCAReduction OracleProg.runLog acmeCAEvent
    acmeCertAccept
  simp only [OracleProg.runWith_lift, OracleProg.runWith_bind,
    OracleProg.runWith_collectLog _ _ _ _ (acmeCAImpl_runWith ca acct _ _ _), OracleProg.runWith_pure,
    SPComp.bind_assoc, SPComp.pure_bind, List.append_nil]

/-! ## Reduction to the account signature scheme -/

/-- The issuance oracle with honest-account signing as queries, under the CA
    secret key `csk` sampled by the reduction and the honest account public key
    `hpk`. -/
noncomputable def acmeAcctImpl (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (csk : CSK) (hpk : APK) :
    ACMEQuery D K T ASig →
      OracleProg (D × K) ASig (ACMEAnswer ASig Cert × List (ACMEEvent D K Cert ASig))
  | .honest d k =>
      .query (d, k) fun σ =>
      .lift (ca.sign csk (d, k)) fun c => .pure ((some σ, some c), [.honest (d, k) σ c])
  | .finalize d k σ =>
      if acct.verify hpk (d, k) σ then
        .lift (ca.sign csk (d, k)) fun c => .pure ((none, some c), [.finalize (d, k) σ (some c)])
      else .pure ((none, none), [.finalize (d, k) σ none])
  | .order d k t =>
      .lift (SPComp.sample T) fun t₀ =>
      if t = t₀ then
        .lift (ca.sign csk (d, k)) fun c => .pure ((none, some c), [.order (d, k) true (some c)])
      else .pure ((none, none), [.order (d, k) false none])

/-- The EUF-CMA adversary against the account signature scheme: sample the CA
    key pair, run `A` with the issuance queries answered by `acmeAcctImpl`, and
    output the first finalize request carrying an account forgery
    (`acmeAcctForgery`), or the default candidate when there is none. -/
noncomputable def acmeAcctReduction [Inhabited D] [Inhabited K] [Inhabited ASig]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) : EUFCMAAdversary (D × K) APK ASK ASig where
  run hpk := .lift ca.keygen fun cks =>
    (OracleProg.collectLog (acmeAcctImpl ca acct cks.2 hpk) (A.run (cks.1, hpk))).bind fun x =>
      .pure ((acmeAcctForgery acct hpk x.2).getD default)

omit [DecidableEq D] [DecidableEq K] in
theorem acmeAcctImpl_runWith (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (csk : CSK) (hpk : APK) (hsk : ASK)
    (q : ACMEQuery D K T ASig) :
    (acmeAcctImpl ca acct csk hpk q).runWith (OracleProg.logging (acct.sign hsk)) =
      SPComp.bind (acmeOracle ca acct csk hpk hsk q) fun rl =>
        SPComp.pure (rl, rl.2.flatMap ACMEEvent.acctPairs) := by
  cases q with
  | honest d k =>
    simp [acmeAcctImpl, acmeOracle, OracleProg.logging, ACMEEvent.acctPairs, SPComp.bind_assoc,
      SPComp.pure_bind]
  | finalize d k σ =>
    by_cases hv : acct.verify hpk (d, k) σ = true <;>
      simp [acmeAcctImpl, acmeOracle, ACMEEvent.acctPairs, SPComp.bind_assoc,
        SPComp.pure_bind, hv]
  | order d k t =>
    simp only [acmeAcctImpl, acmeOracle, OracleProg.runWith_lift, SPComp.bind_assoc]
    refine congrArg (SPComp.bind _) (funext fun t₀ => ?_)
    by_cases ht : t = t₀ <;>
      simp [ACMEEvent.acctPairs, SPComp.bind_assoc, SPComp.pure_bind, ht]

/-- **Account forgery event, per adversary**: for heap-independent CA key
    generation, the probability of `acmeAcctEvent` is the EUF-CMA advantage of
    `acmeAcctReduction ca acct A` against the account scheme. -/
theorem acme_acct_event_eq [Inhabited D] [Inhabited K] [Inhabited ASig]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) (hca : SPComp.IsPure ca.keygen) :
    prTrue (SPComp.bind (acmeRun ca acct A) fun r => SPComp.pure (acmeAcctEvent acct r))
      Heap.empty = eufcmaAdvantage acct (acmeAcctReduction ca acct A) := by
  unfold eufcmaAdvantage eufcmaGame acmeRun acmeAcctReduction OracleProg.runLog acmeAcctEvent
  simp only [OracleProg.runWith_lift, OracleProg.runWith_bind,
    OracleProg.runWith_collectLog _ _ _ _ (acmeAcctImpl_runWith ca acct _ _ _), OracleProg.runWith_pure,
    SPComp.bind_assoc, SPComp.pure_bind, List.append_nil]
  rw [SPComp.isPure_bind_comm_left _ _ _ hca]

/-! ## Token guessing -/

omit [DecidableEq D] [DecidableEq K] in
/-- One query produces a token hit with probability at most its cost times
    `1 / |T|`. -/
theorem acmeOracle_hit_le (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (csk : CSK) (hpk : APK) (hsk : ASK)
    (q : ACMEQuery D K T ASig) (h₀ : Heap) :
    prTrue (SPComp.bind (acmeOracle ca acct csk hpk hsk q) fun ol =>
      SPComp.pure (ol.2.any ACMEEvent.hitOf)) h₀ ≤ q.orderCost * (1 / Fintype.card T) := by
  cases q with
  | honest d k =>
    simp only [acmeOracle, SPComp.bind_assoc, SPComp.pure_bind, List.any_cons, List.any_nil,
      ACMEEvent.hitOf, Bool.or_false, ACMEQuery.orderCost, Nat.cast_zero, zero_mul,
      nonpos_iff_eq_zero]
    exact prTrue_bind_eq_zero _ _ _ fun _ _ =>
      prTrue_bind_eq_zero _ _ _ fun _ _ => by simp [ForkingLemma.prTrue_pure_bool]
  | finalize d k σ =>
    simp only [ACMEQuery.orderCost, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    by_cases hv : acct.verify hpk (d, k) σ = true
    · simp only [acmeOracle, hv, ite_true, SPComp.bind_assoc, SPComp.pure_bind, List.any_cons,
        List.any_nil, ACMEEvent.hitOf, Bool.or_false]
      exact prTrue_bind_eq_zero _ _ _ fun _ _ => by simp [ForkingLemma.prTrue_pure_bool]
    · simp [acmeOracle, hv, SPComp.pure_bind, ACMEEvent.hitOf, ForkingLemma.prTrue_pure_bool]
  | order d k t =>
    simp only [ACMEQuery.orderCost, Nat.cast_one, one_mul, acmeOracle, SPComp.bind_assoc]
    calc _ ≤ prTrue (SPComp.bind (SPComp.sample T) fun t₀ =>
          SPComp.pure (decide (t₀ ∈ ({t} : Finset T)))) h₀ := by
          refine ForkingLemma.prTrue_bind_mono _ _ _ _ fun t₀ h' => ?_
          by_cases ht : t = t₀
          · subst ht
            simp only [ite_true, Finset.mem_singleton, decide_true, ForkingLemma.prTrue_pure_bool]
            exact prTrue_le_one _ _
          · simp [ht, Ne.symm ht, ACMEEvent.hitOf, ForkingLemma.prTrue_pure_bool]
      _ = 1 / Fintype.card T := by
          rw [Unary.prTrue_uniform_mem, Finset.card_singleton, Nat.cast_one]

omit [DecidableEq D] [DecidableEq K] in
/-- **Token-guessing event**: for an adversary with at most `q` order queries on
    every path, a token hit has probability at most `q / |T|`. -/
theorem acme_token_event_le (ca : SigScheme (D × K) CPK CSK Cert)
    (acct : SigScheme (D × K) APK ASK ASig) (A : ACMEAdversary D K T CPK APK ASig Cert)
    (q : ℕ) (hq : ∀ pks, QueryCostLe ACMEQuery.orderCost (A.run pks) q) :
    prTrue (SPComp.bind (acmeRun ca acct A) fun r => SPComp.pure (acmeTokenEvent r))
      Heap.empty ≤ q / Fintype.card T := by
  unfold acmeRun acmeTokenEvent
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  refine Unary.prTrue_bind_le _ _ _ _ fun cks h₁ _ => ?_
  refine Unary.prTrue_bind_le _ _ _ _ fun aks h₂ _ => ?_
  calc _ ≤ (q : ℝ≥0∞) * (1 / Fintype.card T) :=
        OracleProg.runWith_any_le _ _ _ _ (acmeOracle_hit_le ca acct cks.2 aks.1 aks.2) _ q
          (hq (cks.1, aks.1)) h₂
    _ = q / Fintype.card T := by rw [one_div, div_eq_mul_inv]

/-! ## Forgery bound -/

/-- **ACME unforgeability, per adversary**: for heap-independent CA key
    generation and every adversary `A` with at most `q` order queries, the
    forgery advantage is at most the EUF-CMA advantage of `acmeCAReduction acct A`
    against the CA scheme, plus the EUF-CMA advantage of
    `acmeAcctReduction ca acct A` against the account scheme, plus `q / |T|`. -/
theorem acme_forge_advantage_le [Inhabited D] [Inhabited K] [Inhabited ASig]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) (q : ℕ)
    (hq : ∀ pks, QueryCostLe ACMEQuery.orderCost (A.run pks) q)
    (hca : SPComp.IsPure ca.keygen) :
    acmeForgeAdvantage ca acct A ≤
      eufcmaAdvantage ca (acmeCAReduction acct A) +
        eufcmaAdvantage acct (acmeAcctReduction ca acct A) + q / Fintype.card T := by
  rw [← acme_ca_event_eq, ← acme_acct_event_eq ca acct A hca]
  unfold acmeForgeAdvantage acmeForgeGame
  calc _ ≤ prTrue (SPComp.bind (acmeRun ca acct A) fun r =>
          SPComp.pure (acmeCAEvent ca acct r || acmeAcctEvent acct r)) Heap.empty +
        prTrue (SPComp.bind (acmeRun ca acct A) fun r =>
          SPComp.pure (acmeTokenEvent r)) Heap.empty :=
        ForkingLemma.prTrue_bind_le_add _ _ _ _ _ fun r h' => ?_
    _ ≤ _ + _ := add_le_add_left
        (ForkingLemma.prTrue_bind_le_add _ _ _ _ _ fun r h' => ?_) _
    _ ≤ _ := add_le_add_right (acme_token_event_le ca acct A q hq) _
  · have hs := acme_forge_split ca acct r
    rw [ForkingLemma.prTrue_pure_bool, ForkingLemma.prTrue_pure_bool,
      ForkingLemma.prTrue_pure_bool]
    cases hw : (acmeCertAccept ca r && !acmeIssued r)
    · simp
    · cases hx : (acmeCAEvent ca acct r || acmeAcctEvent acct r) <;>
        cases ht : acmeTokenEvent r <;> simp_all
  · rw [ForkingLemma.prTrue_pure_bool, ForkingLemma.prTrue_pure_bool,
      ForkingLemma.prTrue_pure_bool]
    cases acmeCAEvent ca acct r <;> cases acmeAcctEvent acct r <;> simp

end CatCrypt.Crypto.ACME.Reduction
