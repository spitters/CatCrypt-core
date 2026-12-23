/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signatures.EUFCMA
public import CatCryptCore.Crypto.OracleAdversary
public import CatCryptCore.Crypto.OracleRunMapBad
public import CatCryptCore.Crypto.Assumptions.CR
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag

/-!
# Credentials of salted digests signed by the issuer

A credential of salted digests (SD-JWT, the mobile security object of ISO/IEC 18013-5, verifiable
credentials with selective disclosure) is a signature of the issuer over a holder value and the
list of digests `H(salt_i, attr_i)`. A presentation discloses some pairs `(salt_i, attr_i)`; with
holder binding it carries a holder signature over a challenge of the verifier.

## Main definitions

* `Scheme`, `BoundScheme` — the scheme record: keyed hash family with a codec, issuer signature
  scheme, and the holder signature scheme of holder binding
* `forgeExp`, `forgeAdvantage`, `forgeRed`, `collRed` — the forgery game and its reductions to
  EUF-CMA of the issuer and to collision search of the hash family
* `bindExp`, `bindAdvantage`, `bindRed` — the holder-binding game and its reduction to EUF-CMA
  of the holder
* `roStep`, `hideGame`, `flagStep` — the lazily sampled random oracle, the hiding game of an
  undisclosed attribute, and the oracle instrumented with the hidden salt
* `realRun`, `idealRun`, `logStep` — the instrumented run of the hiding game, the run from the
  empty table, and the random oracle that logs the queried salts

## Main results

* `forgeAdvantage_le` — `forgeAdvantage S A ≤ eufcmaAdvantage S.issuer (forgeRed S A) +
  CR_Search_Advantage S.H (collRed S A)`
* `bindAdvantage_le` — `bindAdvantage B A ≤ eufcmaAdvantage B.holder (bindRed B A)`
* `hideGame_le` — for an adversary with at most `q` random-oracle queries,
  `hideGame A a₀ true ≤ hideGame A a₁ true + 2 * (q / |Salt|)`: the real run and the run from
  the empty table agree until a query with the hidden salt (`realRun_agree`), and `q` queries
  hit a uniform salt with probability at most `q / |Salt|` (`tsum_idealRun_flag_le`)

## References

* RFC 9901, Selective Disclosure for JSON Web Tokens
* ISO/IEC 18013-5:2021, mobile driving licence, §9.1.2 (mobile security object)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Credentials.SaltedDigest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The scheme -/

/-- A credential scheme of salted digests: a keyed hash family with an encoding of salted
attributes `(salt, attribute)` into its inputs and of its outputs into digests, and an issuer
signature scheme over a holder value and a list of digests. The holder value is the holder's
binding key when presentations carry a holder signature (`BoundScheme`). -/
structure Scheme (Salt Attr Dig Hold PK SK Sig : Type) where
  /-- The keyed hash family of the digests. -/
  H : HashScheme
  /-- The encoding of salted attributes into hash inputs and of hash outputs into digests. -/
  dig : H.Codec (Salt × Attr) Dig
  /-- The issuer signature scheme, over a holder value and a list of digests. -/
  issuer : SigScheme (Hold × List Dig) PK SK Sig

variable {Salt Attr Dig Hold PK SK Sig : Type}

namespace Scheme

variable (S : Scheme Salt Attr Dig Hold PK SK Sig)

/-- The digest of a salted attribute under the hash key `k`. -/
def digest (k : S.H.Key) (x : Salt × Attr) : Dig := S.dig.hashOn k x

/-- The message the issuer signs for the request `(holder, salted attributes)`. -/
def issueMsg (k : S.H.Key) (q : Hold × List (Salt × Attr)) : Hold × List Dig :=
  (q.1, q.2.map (S.digest k))

end Scheme

/-- A presentation: a holder value, the signed list of digests, the issuer signature over
both, and the disclosed salted attributes. -/
structure Presentation (Salt Attr Dig Hold Sig : Type) where
  /-- The holder value of the credential. -/
  hold : Hold
  /-- The signed list of digests. -/
  digs : List Dig
  /-- The issuer signature. -/
  sig : Sig
  /-- The disclosed salted attributes. -/
  disc : List (Salt × Attr)

/-- The log of issuance requests with the issued signatures. -/
abbrev IssueLog (Salt Attr Hold Sig : Type) := List ((Hold × List (Salt × Attr)) × Sig)

/-- The verifier accepts a presentation: the issuer signature verifies on the holder value
and the digest list, and the digest of every disclosure is in the list. -/
abbrev Scheme.Accepts [DecidableEq Dig] (S : Scheme Salt Attr Dig Hold PK SK Sig)
    (k : S.H.Key) (pk : PK) (p : Presentation Salt Attr Dig Hold Sig) : Prop :=
  S.issuer.verify pk (p.hold, p.digs) p.sig = true ∧ ∀ x ∈ p.disc, S.digest k x ∈ p.digs

/-- The attribute value `a` was in an issuance request for the holder value `h`. -/
abbrev Issued (log : IssueLog Salt Attr Hold Sig) (h : Hold) (a : Attr) : Prop :=
  ∃ e ∈ log, e.1.1 = h ∧ a ∈ e.1.2.map Prod.snd

/-! ## Unforgeability -/

/-- A forgery adversary: given the hash key and the issuer public key, an oracle program with
issuance requests `(holder, salted attributes)`, answered by issuer signatures, that outputs a
presentation. The salts of the requests are chosen by the adversary. -/
structure ForgeAdversary (S : Scheme Salt Attr Dig Hold PK SK Sig) : Type 1 where
  /-- The adversary's program on the hash key and the issuer public key. -/
  run : S.H.Key → PK →
    OracleProg (Hold × List (Salt × Attr)) Sig (Presentation Salt Attr Dig Hold Sig)

variable (S : Scheme Salt Attr Dig Hold PK SK Sig)

/-- The run of the forgery adversary: issuer keys, a hash key, and the adversary against the
issuance oracle, which signs `S.issueMsg k q` for each request `q` and logs it. -/
noncomputable def forgeExp (A : ForgeAdversary S) :
    SPComp (PK × S.H.Key × (Presentation Salt Attr Dig Hold Sig × IssueLog Salt Attr Hold Sig)) :=
  SPComp.bind S.issuer.keygen fun ks =>
    SPComp.bind (SPComp.sample S.H.Key) fun k =>
      SPComp.bind ((A.run k ks.1).runLog fun q => S.issuer.sign ks.2 (S.issueMsg k q)) fun out =>
        SPComp.pure (ks.1, k, out)

/-- The forgery wins: the verifier accepts the presentation and some disclosed attribute value
was in no issuance request for the presented holder value. -/
abbrev ForgeWin [DecidableEq Dig]
    (z : PK × S.H.Key × (Presentation Salt Attr Dig Hold Sig × IssueLog Salt Attr Hold Sig)) :
    Prop :=
  S.Accepts z.2.1 z.1 z.2.2.1 ∧ ∃ x ∈ z.2.2.1.disc, ¬ Issued z.2.2.2 z.2.2.1.hold x.2

/-- The forgery advantage: the probability that the forgery wins. -/
noncomputable def forgeAdvantage [DecidableEq Hold] [DecidableEq Dig] [DecidableEq Attr]
    (A : ForgeAdversary S) : ℝ≥0∞ :=
  prTrue (SPComp.bind (forgeExp S A) fun z => SPComp.pure (decide (ForgeWin S z))) Heap.empty

/-! ## Reductions of a forgery -/

/-- The EUF-CMA reduction: sample the hash key, run the forgery adversary with each issuance
request `q` asked to the signing oracle as `S.issueMsg k q`, and output the presented holder
value and digest list with the presented signature. -/
noncomputable def forgeRed (A : ForgeAdversary S) :
    EUFCMAAdversary (Hold × List Dig) PK SK Sig where
  run pk := OracleProg.lift (SPComp.sample S.H.Key) fun k =>
    ((A.run k pk).bindQueries fun q => OracleProg.ask (S.issueMsg k q)).bind fun p =>
      OracleProg.pure ((p.hold, p.digs), p.sig)

/-- The pairs of a disclosed salted attribute and a salted attribute of an issuance request. -/
def collCands (p : Presentation Salt Attr Dig Hold Sig) (log : IssueLog Salt Attr Hold Sig) :
    List ((Salt × Attr) × (Salt × Attr)) :=
  p.disc.flatMap fun x => (log.flatMap fun e => e.1.2).map fun y => (x, y)

/-- The first pair of `collCands p log` of distinct salted attributes with equal digests, or
the default pair. -/
def findColl [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr] [Inhabited Salt]
    [Inhabited Attr] (k : S.H.Key) (p : Presentation Salt Attr Dig Hold Sig)
    (log : IssueLog Salt Attr Hold Sig) : (Salt × Attr) × (Salt × Attr) :=
  ((collCands p log).find? fun xy =>
    decide (S.digest k xy.1 = S.digest k xy.2 ∧ xy.1 ≠ xy.2)).getD default

/-- The collision reduction: on the hash key `k`, sample the issuer keys, run the forgery
adversary against the issuance oracle, and output the encoded pair `findColl` of the
presentation and the log. -/
noncomputable def collRed [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr]
    [Inhabited Salt] [Inhabited Attr] (A : ForgeAdversary S) : CR_Search_Adversary S.H :=
  fun k =>
    SPComp.bind S.issuer.keygen fun ks =>
      SPComp.bind ((A.run k ks.1).runLog fun q => S.issuer.sign ks.2 (S.issueMsg k q)) fun out =>
        SPComp.pure (S.dig.inp (findColl S k out.1 out.2).1, S.dig.inp (findColl S k out.1 out.2).2)

/-- The winning condition of `forgeRed`, read on the run of the forgery adversary. -/
def eufWin [DecidableEq Hold] [DecidableEq Dig]
    (z : PK × S.H.Key × (Presentation Salt Attr Dig Hold Sig × IssueLog Salt Attr Hold Sig)) :
    Bool :=
  S.issuer.verify z.1 (z.2.2.1.hold, z.2.2.1.digs) z.2.2.1.sig &&
    !(@List.contains _ instBEqOfDecidableEq
      ((z.2.2.2.map fun e => (S.issueMsg z.2.1 e.1, e.2)).map Prod.fst)
      (z.2.2.1.hold, z.2.2.1.digs))

/-- The winning condition of `collRed`, read on the run of the forgery adversary. -/
def collWin [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr] [Inhabited Salt]
    [Inhabited Attr]
    (z : PK × S.H.Key × (Presentation Salt Attr Dig Hold Sig × IssueLog Salt Attr Hold Sig)) :
    Bool :=
  decide (S.H.hash z.2.1 (S.dig.inp (findColl S z.2.1 z.2.2.1 z.2.2.2).1) =
      S.H.hash z.2.1 (S.dig.inp (findColl S z.2.1 z.2.2.1 z.2.2.2).2) ∧
    S.dig.inp (findColl S z.2.1 z.2.2.1 z.2.2.2).1 ≠ S.dig.inp (findColl S z.2.1 z.2.2.1 z.2.2.2).2)

/-- Union bound for one bind with Boolean events: if `f a` implies `g a ∨ r a`, the probability
that `c` returns a value with `f` is at most the sum of the probabilities for `g` and `r`. -/
theorem prTrue_bind_bool_le_add {α : Type} (c : SPComp α) (f g r : α → Bool)
    (h : ∀ a, f a = true → g a = true ∨ r a = true) (h₀ : Heap) :
    prTrue (c.bind fun a => SPComp.pure (f a)) h₀ ≤
      prTrue (c.bind fun a => SPComp.pure (g a)) h₀ +
        prTrue (c.bind fun a => SPComp.pure (r a)) h₀ := by
  have := prTrue_bind_decide_le_add c (fun a => f a = true) (fun a => g a = true)
    (fun a => r a = true) h h₀
  simpa only [Bool.decide_eq_true] using this

section Reductions

variable [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr] [Inhabited Salt] [Inhabited Attr]

/-- If some candidate pair collides, `findColl` returns a colliding pair. -/
theorem findColl_spec (k : S.H.Key) (p : Presentation Salt Attr Dig Hold Sig)
    (log : IssueLog Salt Attr Hold Sig)
    (h : ∃ xy ∈ collCands p log, S.digest k xy.1 = S.digest k xy.2 ∧ xy.1 ≠ xy.2) :
    S.digest k (findColl S k p log).1 = S.digest k (findColl S k p log).2 ∧
      (findColl S k p log).1 ≠ (findColl S k p log).2 := by
  obtain ⟨xy, hxy, hc⟩ := h
  unfold findColl
  cases hf : (collCands p log).find? (fun xy =>
      decide (S.digest k xy.1 = S.digest k xy.2 ∧ xy.1 ≠ xy.2)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hc) (hf xy hxy)
  | some r =>
    have := List.find?_some hf
    simpa using this

variable [DecidableEq Hold]

/-- **A winning forgery is a forgery of the issuer signature or a collision of the digest.** -/
theorem forgeWin_imp
    (z : PK × S.H.Key × (Presentation Salt Attr Dig Hold Sig × IssueLog Salt Attr Hold Sig))
    (hz : ForgeWin S z) : eufWin S z = true ∨ collWin S z = true := by
  obtain ⟨⟨hv, hdisc⟩, x, hx, hfresh⟩ := hz
  by_cases hm : (z.2.2.1.hold, z.2.2.1.digs) ∈ z.2.2.2.map fun e => S.issueMsg z.2.1 e.1
  · right
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    simp only [Scheme.issueMsg, Prod.mk.injEq] at hee
    have hy : ∃ y ∈ e.1.2, S.digest z.2.1 y = S.digest z.2.1 x := by
      have h2 := hdisc x hx
      rw [← hee.2] at h2
      exact List.mem_map.1 h2
    obtain ⟨y, hy, hyx⟩ := hy
    have hne : x ≠ y := by
      rintro rfl
      exact hfresh ⟨e, he, hee.1, List.mem_map.2 ⟨x, hy, rfl⟩⟩
    have hcand : (x, y) ∈ collCands z.2.2.1 z.2.2.2 := by
      simp only [collCands, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      exact ⟨x, hx, y, ⟨e, he, hy⟩, rfl, rfl⟩
    have hf := findColl_spec S z.2.1 z.2.2.1 z.2.2.2 ⟨(x, y), hcand, hyx.symm, hne⟩
    exact decide_eq_true ((S.dig.collision_iff _ _ _).1 hf)
  · left
    simp only [eufWin, hv, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true, List.map_map]
    simpa [Function.comp_def] using hm

/-! ## Unforgeability -/

omit [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr] [DecidableEq Hold]
  [Inhabited Salt] [Inhabited Attr] in
/-- The run of `forgeRed` against the signing oracle: the hash key, then the forgery adversary
against the issuance oracle, with each log entry mapped to its signed message. -/
theorem runLog_forgeRed (A : ForgeAdversary S) (pk : PK) (sk : SK) :
    ((forgeRed S A).run pk).runLog (S.issuer.sign sk) =
      SPComp.bind (SPComp.sample S.H.Key) fun k =>
        SPComp.bind ((A.run k pk).runLog fun q => S.issuer.sign sk (S.issueMsg k q)) fun out =>
          SPComp.pure (((out.1.hold, out.1.digs), out.1.sig),
            out.2.map fun e => (S.issueMsg k e.1, e.2)) := by
  unfold forgeRed OracleProg.runLog
  simp only [OracleProg.runWith_lift]
  congr 1
  funext k
  rw [OracleProg.runWith_bind, OracleProg.runWith_bindQueries]
  have hO : (fun q => OracleProg.runWith (OracleProg.logging (S.issuer.sign sk))
      (OracleProg.ask (S.issueMsg k q) : OracleProg _ Sig Sig)) = fun q =>
      SPComp.bind (OracleProg.logging (fun q => S.issuer.sign sk (S.issueMsg k q)) q) fun ol =>
        SPComp.pure (ol.1, ol.2.map fun e => (S.issueMsg k e.1, e.2)) := by
    funext q
    simp [OracleProg.ask, OracleProg.logging, SPComp.bind_assoc, SPComp.pure_bind]
  rw [hO, OracleProg.runWith_mapLog, SPComp.bind_assoc]
  simp [SPComp.pure_bind, OracleProg.runWith_pure]

omit [DecidableEq Salt] [DecidableEq Attr] [Inhabited Salt] [Inhabited Attr] in
/-- The EUF-CMA advantage of `forgeRed` is the probability of `eufWin` over the run of the
forgery adversary. -/
theorem eufcmaAdvantage_forgeRed (A : ForgeAdversary S) :
    eufcmaAdvantage S.issuer (forgeRed S A) =
      prTrue (SPComp.bind (forgeExp S A) fun z => SPComp.pure (eufWin S z)) Heap.empty := by
  unfold eufcmaAdvantage eufcmaGame forgeExp
  simp only [runLog_forgeRed, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

omit [DecidableEq Hold] in
/-- The collision-search advantage of `collRed` is the probability of `collWin` over the run
of the forgery adversary. -/
theorem crAdvantage_collRed (A : ForgeAdversary S) :
    CR_Search_Advantage S.H (collRed S A) =
      prTrue (SPComp.bind (forgeExp S A) fun z => SPComp.pure (collWin S z)) Heap.empty := by
  unfold CR_Search_Advantage CR_Search_Game collRed forgeExp
  simp only [SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm_left _ _ _ (SPComp.sample_isPure _)]
  rfl

/-- **Unforgeability of salted-digest credentials.** For every forgery adversary `A`, the
probability that the verifier accepts a presentation of an attribute value that was in no
issuance request for the presented holder value is at most the EUF-CMA advantage of
`forgeRed S A` against the issuer signature scheme plus the collision-search advantage of
`collRed S A` against the hash family. -/
theorem forgeAdvantage_le (A : ForgeAdversary S) :
    forgeAdvantage S A ≤
      eufcmaAdvantage S.issuer (forgeRed S A) + CR_Search_Advantage S.H (collRed S A) := by
  rw [eufcmaAdvantage_forgeRed, crAdvantage_collRed]
  exact prTrue_bind_bool_le_add _ _ _ _ (fun z hz => forgeWin_imp S z (of_decide_eq_true hz)) _

/-! ## Holder binding -/

/-- A salted-digest credential scheme with holder binding: the holder value is the public key
of a holder signature scheme, and a presentation carries a holder signature over a challenge of
the verifier (a nonce, or a session transcript). -/
structure BoundScheme (Salt Attr Dig Chal HPK HSK HSig PK SK Sig : Type) extends
    Scheme Salt Attr Dig HPK PK SK Sig where
  /-- The holder signature scheme over challenges. -/
  holder : SigScheme Chal HPK HSK HSig

variable {Chal HPK HSK HSig : Type}
variable (B : BoundScheme Salt Attr Dig Chal HPK HSK HSig PK SK Sig)

/-- A holder-binding adversary: given the hash key, the issuer public key and the public key of
the honest holder, an oracle program with issuance requests (`Sum.inl`, answered by issuer
signatures) and presentation requests on challenges (`Sum.inr`, answered by holder signatures
of the honest holder), that outputs a presentation with a challenge and a holder signature. -/
structure BindAdversary (B : BoundScheme Salt Attr Dig Chal HPK HSK HSig PK SK Sig) :
    Type 1 where
  /-- The adversary's program on the hash key and the two public keys. -/
  run : B.H.Key → PK → HPK →
    OracleProg ((HPK × List (Salt × Attr)) ⊕ Chal) (Sig ⊕ HSig)
      (Presentation Salt Attr Dig HPK Sig × Chal × HSig)

/-- The oracle of the holder-binding game: issuance requests are signed by the issuer,
challenges by the honest holder, and each challenge is logged with its holder signature. -/
noncomputable def bindOracle (isk : SK) (hsk : HSK) (k : B.H.Key) :
    (HPK × List (Salt × Attr)) ⊕ Chal → SPComp ((Sig ⊕ HSig) × List (Chal × HSig))
  | .inl q => SPComp.bind (B.issuer.sign isk (B.issueMsg k q)) fun σ => SPComp.pure (.inl σ, [])
  | .inr c => SPComp.bind (B.holder.sign hsk c) fun τ => SPComp.pure (.inr τ, [(c, τ)])

/-- The run of the holder-binding adversary: holder keys, issuer keys, a hash key, and the
adversary against `bindOracle`. -/
noncomputable def bindExp (A : BindAdversary B) :
    SPComp (HPK × PK × B.H.Key ×
      ((Presentation Salt Attr Dig HPK Sig × Chal × HSig) × List (Chal × HSig))) :=
  SPComp.bind B.holder.keygen fun hks =>
    SPComp.bind B.issuer.keygen fun iks =>
      SPComp.bind (SPComp.sample B.H.Key) fun k =>
        SPComp.bind ((A.run k iks.1 hks.1).runWith (bindOracle B iks.2 hks.2 k)) fun out =>
          SPComp.pure (hks.1, iks.1, k, out)

/-- The holder-binding adversary wins: the presentation is for the honest holder, the verifier
accepts it, the holder signature verifies on the challenge, and the challenge was never sent
to the honest holder. -/
abbrev BindWin [DecidableEq Chal]
    (z : HPK × PK × B.H.Key ×
      ((Presentation Salt Attr Dig HPK Sig × Chal × HSig) × List (Chal × HSig))) : Prop :=
  z.2.2.2.1.1.hold = z.1 ∧ B.Accepts z.2.2.1 z.2.1 z.2.2.2.1.1 ∧
    B.holder.verify z.1 z.2.2.2.1.2.1 z.2.2.2.1.2.2 = true ∧ z.2.2.2.1.2.1 ∉ z.2.2.2.2.map Prod.fst

/-- The holder-binding advantage: the probability that the holder-binding adversary wins. -/
noncomputable def bindAdvantage [DecidableEq HPK] [DecidableEq Chal] (A : BindAdversary B) :
    ℝ≥0∞ :=
  prTrue (SPComp.bind (bindExp B A) fun z => SPComp.pure (decide (BindWin B z))) Heap.empty

/-- The oracle program of `bindRed` for one request: an issuance request is signed with the
issuer key that the reduction sampled, a challenge is sent to the signing oracle. -/
noncomputable def bindHandler (isk : SK) (k : B.H.Key) :
    (HPK × List (Salt × Attr)) ⊕ Chal → OracleProg Chal HSig (Sig ⊕ HSig)
  | .inl q => OracleProg.lift (B.issuer.sign isk (B.issueMsg k q)) fun σ => OracleProg.pure (.inl σ)
  | .inr c => OracleProg.query c fun τ => OracleProg.pure (.inr τ)

/-- The EUF-CMA reduction against the holder signature scheme: sample the issuer keys and the
hash key, run the holder-binding adversary with `bindHandler`, and output its challenge and
holder signature. -/
noncomputable def bindRed (A : BindAdversary B) : EUFCMAAdversary Chal HPK HSK HSig where
  run hpk := OracleProg.lift B.issuer.keygen fun iks =>
    OracleProg.lift (SPComp.sample B.H.Key) fun k =>
      ((A.run k iks.1 hpk).bindQueries (bindHandler B iks.2 k)).bind fun out =>
        OracleProg.pure out.2

omit [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr] [DecidableEq Hold]
  [Inhabited Salt] [Inhabited Attr] in
/-- The run of `bindRed` against the holder signing oracle is the run of the holder-binding
adversary against `bindOracle`, with its challenge and holder signature as output. -/
theorem runLog_bindRed (A : BindAdversary B) (hpk : HPK) (hsk : HSK) :
    ((bindRed B A).run hpk).runLog (B.holder.sign hsk) =
      SPComp.bind B.issuer.keygen fun iks =>
        SPComp.bind (SPComp.sample B.H.Key) fun k =>
          SPComp.bind ((A.run k iks.1 hpk).runWith (bindOracle B iks.2 hsk k)) fun out =>
            SPComp.pure (out.1.2, out.2) := by
  unfold bindRed OracleProg.runLog
  simp only [OracleProg.runWith_lift]
  congr 1
  funext iks
  congr 1
  funext k
  rw [OracleProg.runWith_bind, OracleProg.runWith_bindQueries]
  have hO : (fun q => OracleProg.runWith (OracleProg.logging (B.holder.sign hsk))
      (bindHandler B iks.2 k q)) = bindOracle B iks.2 hsk k := by
    funext q
    cases q <;> simp [bindHandler, bindOracle, OracleProg.logging, SPComp.bind_assoc,
      SPComp.pure_bind]
  rw [hO]
  simp [SPComp.pure_bind, OracleProg.runWith_pure]

/-- The winning condition of `bindRed`, read on the run of the holder-binding adversary. -/
def bindEufWin [DecidableEq Chal]
    (z : HPK × PK × B.H.Key ×
      ((Presentation Salt Attr Dig HPK Sig × Chal × HSig) × List (Chal × HSig))) : Bool :=
  B.holder.verify z.1 z.2.2.2.1.2.1 z.2.2.2.1.2.2 &&
    !(z.2.2.2.2.map Prod.fst).contains z.2.2.2.1.2.1

omit [DecidableEq Dig] [DecidableEq Salt] [DecidableEq Attr] [DecidableEq Hold]
  [Inhabited Salt] [Inhabited Attr] in
/-- The EUF-CMA advantage of `bindRed` is the probability of `bindEufWin` over the run of the
holder-binding adversary. -/
theorem eufcmaAdvantage_bindRed [DecidableEq Chal] (A : BindAdversary B) :
    eufcmaAdvantage B.holder (bindRed B A) =
      prTrue (SPComp.bind (bindExp B A) fun z => SPComp.pure (bindEufWin B z)) Heap.empty := by
  unfold eufcmaAdvantage eufcmaGame bindExp
  simp only [runLog_bindRed, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

omit [DecidableEq Salt] [DecidableEq Attr] [DecidableEq Hold] [Inhabited Salt]
  [Inhabited Attr] in
/-- **Holder binding.** For every holder-binding adversary `A`, the probability that the
verifier accepts a presentation for the honest holder with a valid holder signature on a
challenge that was never sent to the honest holder is at most the EUF-CMA advantage of
`bindRed B A` against the holder signature scheme. -/
theorem bindAdvantage_le [DecidableEq HPK] [DecidableEq Chal] (A : BindAdversary B) :
    bindAdvantage B A ≤ eufcmaAdvantage B.holder (bindRed B A) := by
  rw [eufcmaAdvantage_bindRed]
  apply ForkingLemma.prTrue_bind_mono
  intro z h'
  by_cases hw : BindWin B z
  · have hz : bindEufWin B z = true := by
      obtain ⟨-, -, hv, hc⟩ := hw
      simp [bindEufWin, hv, hc]
    simp [hw, hz]
    grind
  · simp [hw, ForkingLemma.prTrue_pure_bool]

end Reductions

/-! ## Disclosure privacy in the random-oracle model -/

section Privacy

/-- The table of a lazily sampled random oracle on salted attributes. -/
abbrev ROTable (Salt Attr Dig : Type) := Salt × Attr → Option Dig

variable [Fintype Dig] [Nonempty Dig] [DecidableEq Salt] [DecidableEq Attr]

/-- One query to the lazily sampled random oracle: the recorded answer, or a fresh uniform
digest, which is recorded. -/
noncomputable def roStep (t : ROTable Salt Attr Dig) (x : Salt × Attr) :
    PMF (Dig × ROTable Salt Attr Dig) :=
  match t x with
  | some y => PMF.pure (y, t)
  | none => (PMF.uniformFintype Dig).map fun y => (y, Function.update t x (some y))

/-- A hiding adversary: on the digest of the undisclosed salted attribute, an adaptive program
with queries to the random oracle that outputs a bit. -/
abbrev HideAdversary (Salt Attr Dig : Type) := Dig → OracleAdv (Salt × Attr) Dig Bool

/-- The hiding game at the attribute value `a`: a uniform salt `s`, the digest of `(s, a)`
from the random oracle, and the adversary on the digest with access to the same random
oracle. -/
noncomputable def hideGame [Fintype Salt] [Nonempty Salt] (A : HideAdversary Salt Attr Dig)
    (a : Attr) : PMF Bool :=
  (PMF.uniformFintype Salt).bind fun s =>
    (roStep (fun _ => none) (s, a)).bind fun dt =>
      (OracleAdv.run roStep (A dt.1) dt.2).map Prod.fst

/-- The random oracle instrumented with the hidden salt and a flag, set by a query with the
hidden salt. -/
noncomputable def flagStep (st : (ROTable Salt Attr Dig × Salt) × Bool) (x : Salt × Attr) :
    PMF (Dig × ((ROTable Salt Attr Dig × Salt) × Bool)) :=
  (roStep st.1.1 x).map fun yt => (yt.1, ((yt.2, st.1.2), st.2 || decide (x.1 = st.1.2)))

/-- The instrumented state with the entry of `(s, a)` removed from the table. -/
def eraseAt (a : Attr) (st : (ROTable Salt Attr Dig × Salt) × Bool) :
    (ROTable Salt Attr Dig × Salt) × Bool :=
  ((Function.update st.1.1 (st.1.2, a) none, st.1.2), st.2)

/-- Away from the removed entry, removing an entry commutes with a query. -/
theorem roStep_update_none (t : ROTable Salt Attr Dig) (x y : Salt × Attr) (hxy : x ≠ y) :
    (roStep t x).map (fun yt => (yt.1, Function.update yt.2 y none)) =
      roStep (Function.update t y none) x := by
  unfold roStep
  rw [Function.update_of_ne hxy]
  rcases h : t x with _ | y' <;>
    simp [PMF.pure_map, PMF.map_comp, Function.comp_def, Function.update_comm hxy]

/-- A query with a salt other than the hidden one commutes with `eraseAt`. -/
theorem flagStep_eraseAt (a : Attr) (st : (ROTable Salt Attr Dig × Salt) × Bool)
    (x : Salt × Attr) (hx : x.1 ≠ st.1.2) :
    (flagStep st x).map (Prod.map id (eraseAt a)) = flagStep (eraseAt a st) x := by
  have hxy : x ≠ (st.1.2, a) := fun h => hx (by rw [h])
  simp only [flagStep, eraseAt, ← roStep_update_none _ _ _ hxy, PMF.map_comp]
  rfl

/-- Every outcome of a query with the hidden salt has the flag set. -/
theorem flagStep_support_of_eq (st : (ROTable Salt Attr Dig × Salt) × Bool)
    (x : Salt × Attr) (hx : x.1 = st.1.2) :
    ∀ z ∈ (flagStep st x).support, z.2.2 = true := by
  intro z hz
  simp only [flagStep, PMF.support_map, Set.mem_image] at hz
  obtain ⟨yt, -, rfl⟩ := hz
  simp [hx]

/-- The flag is never cleared. -/
theorem flagStep_support_of_flag (st : (ROTable Salt Attr Dig × Salt) × Bool)
    (x : Salt × Attr) (hst : st.2 = true) :
    ∀ z ∈ (flagStep st x).support, z.2.2 = true := by
  intro z hz
  simp only [flagStep, PMF.support_map, Set.mem_image] at hz
  obtain ⟨yt, -, rfl⟩ := hz
  simp [hst]

/-- The run of the instrumented oracle in the hiding game at the attribute value `a`, from the
table that records the digest `d` of `(s, a)`, read through `eraseAt a`. -/
noncomputable def realRun (A : HideAdversary Salt Attr Dig) (a : Attr) (s : Salt) (d : Dig) :
    PMF (Bool × ((ROTable Salt Attr Dig × Salt) × Bool)) :=
  (OracleAdv.run flagStep (A d) ((Function.update (fun _ => none) (s, a) (some d), s), false)).map
    (Prod.map id (eraseAt a))

/-- The run of the instrumented oracle from the empty table: the digest `d` given to the
adversary is independent of the oracle. -/
noncomputable def idealRun (A : HideAdversary Salt Attr Dig) (s : Salt) (d : Dig) :
    PMF (Bool × ((ROTable Salt Attr Dig × Salt) × Bool)) :=
  OracleAdv.run flagStep (A d) (((fun _ => none), s), false)

/-- The probability of output `true` of a run with a state. -/
theorem map_fst_apply_true {σ : Type} (p : PMF (Bool × σ)) :
    (p.map Prod.fst) true = p.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- The instrumented oracle read through its table is the random oracle. -/
theorem flagStep_map_table (st : (ROTable Salt Attr Dig × Salt) × Bool) (x : Salt × Attr) :
    (flagStep st x).map (Prod.map id fun st : (ROTable Salt Attr Dig × Salt) × Bool => st.1.1) =
      roStep st.1.1 x := by
  simp only [flagStep, PMF.map_comp, Function.comp_def]
  exact PMF.map_id _

/-- The output of a run against the random oracle is the output of the run against the
instrumented oracle. -/
theorem run_roStep_map_fst (B : OracleAdv (Salt × Attr) Dig Bool) (t : ROTable Salt Attr Dig)
    (s : Salt) : (OracleAdv.run roStep B t).map Prod.fst =
      (OracleAdv.run flagStep B ((t, s), false)).map Prod.fst := by
  rw [← OracleAdv.run_map_state flagStep roStep _ flagStep_map_table B ((t, s), false),
    PMF.map_comp]
  rfl

/-- The hiding game as the average of the real runs over the salt and the digest. -/
theorem hideGame_apply_true [Fintype Salt] [Nonempty Salt] (A : HideAdversary Salt Attr Dig)
    (a : Attr) :
    hideGame A a true = ∑' s, PMF.uniformFintype Salt s * ∑' d, PMF.uniformFintype Dig d *
      (realRun A a s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
  unfold hideGame
  rw [PMF.bind_apply]
  refine tsum_congr fun s => congrArg _ ?_
  rw [show roStep (fun _ => none) (s, a) = (PMF.uniformFintype Dig).map
      fun y => (y, Function.update (fun _ => none) (s, a) (some y)) from rfl,
    PMF.bind_map, PMF.bind_apply]
  refine tsum_congr fun d => congrArg _ ?_
  rw [Function.comp_apply, run_roStep_map_fst _ _ s, realRun, ← map_fst_apply_true, PMF.map_comp]
  rfl

/-- Calls of the instrumented oracle, read through `eraseAt a` and the identity, agree at the
outcomes with the flag cleared. -/
theorem flagStep_eraseAt_apply (a : Attr) (s₁ s₂ : (ROTable Salt Attr Dig × Salt) × Bool)
    (x : Salt × Attr) (h : eraseAt a s₁ = id s₂) (r : Dig)
    (u : (ROTable Salt Attr Dig × Salt) × Bool) (hu : u.2 = false) :
    (flagStep s₁ x).map (Prod.map id (eraseAt a)) (r, u) =
      (flagStep s₂ x).map (Prod.map id id) (r, u) := by
  by_cases hx : x.1 = s₁.1.2
  · have h₂ : x.1 = s₂.1.2 := by
      simp only [id] at h
      subst h
      exact hx
    have z₁ : (flagStep s₁ x).map (Prod.map id (eraseAt a)) (r, u) = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.support_map]
      rintro ⟨z, hz, hzu⟩
      have h' : z.2.2 = u.2 := congrArg (fun w => w.2.2) hzu
      rw [flagStep_support_of_eq s₁ x hx z hz, hu] at h'
      exact Bool.noConfusion h'
    have z₂ : (flagStep s₂ x).map (Prod.map id id) (r, u) = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.support_map]
      rintro ⟨z, hz, hzu⟩
      have := flagStep_support_of_eq s₂ x h₂ z hz
      simp_all [Prod.map]
    rw [z₁, z₂]
  · rw [flagStep_eraseAt a s₁ x hx, h, Prod.map_id, PMF.map_id]
    rfl

/-- Away from the flag, the real run and the ideal run agree. -/
theorem realRun_agree (A : HideAdversary Salt Attr Dig) (a : Attr) (s : Salt) (d : Dig)
    (r : Bool) (t : ROTable Salt Attr Dig × Salt) :
    realRun A a s d (r, (t, false)) = idealRun A s d (r, (t, false)) := by
  have hmono : ∀ (f : (ROTable Salt Attr Dig × Salt) × Bool → (ROTable Salt Attr Dig × Salt) ×
      Bool), (∀ st, (f st).2 = st.2) → ∀ st x, (f st).2 = true →
        ∀ z ∈ (flagStep st x).support, (f z.2).2 = true := fun f hf st x h z hz => by
    rw [hf] at h ⊢
    exact flagStep_support_of_flag st x h z hz
  have hinit : eraseAt a ((Function.update (fun _ => none) (s, a) (some d), s), false) =
      id (((fun _ => none : ROTable Salt Attr Dig), s), false) := by
    simp [eraseAt, Function.update_idem]
  have := OracleAdv.run_map_eq_off_bad flagStep flagStep (eraseAt a) id (fun st => st.2)
    (hmono _ fun _ => rfl) (hmono _ fun _ => rfl)
    (fun s₁ s₂ x h _ r u hu => flagStep_eraseAt_apply a s₁ s₂ x h r u hu) (A d) _ _ hinit r
    (t, false) rfl
  rw [Prod.map_id, PMF.map_id] at this
  exact this

/-- The real run at one attribute value exceeds the ideal run in the probability of output
`true` by at most the probability of the flag in the ideal run. -/
theorem realRun_le (A : HideAdversary Salt Attr Dig) (a : Attr) (s : Salt) (d : Dig) :
    (realRun A a s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} ≤
      (idealRun A s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
        (idealRun A s d).toOuterMeasure {x | x.2.2 = true} :=
  Constructions.ECBCPRF.toOuterMeasure_le_add_flag _ _ (realRun_agree A a s d) _

/-- The ideal run exceeds the real run at any attribute value in the probability of output
`true` by at most the probability of the flag in the ideal run. -/
theorem idealRun_le (A : HideAdversary Salt Attr Dig) (a : Attr) (s : Salt) (d : Dig) :
    (idealRun A s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} ≤
      (realRun A a s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
        (idealRun A s d).toOuterMeasure {x | x.2.2 = true} := by
  rw [← Constructions.ECBCPRF.toOuterMeasure_flag_eq _ _ (realRun_agree A a s d)]
  exact Constructions.ECBCPRF.toOuterMeasure_le_add_flag _ _
    (fun r t => (realRun_agree A a s d r t).symm) _

/-- The random oracle that logs the salts of the queries. -/
noncomputable def logStep (st : ROTable Salt Attr Dig × List Salt) (x : Salt × Attr) :
    PMF (Dig × (ROTable Salt Attr Dig × List Salt)) :=
  (roStep st.1 x).map fun yt => (yt.1, (yt.2, x.1 :: st.2))

/-- The instrumented state of a logged state at the hidden salt `s`: the flag records whether
`s` was queried. -/
def logFlag (s : Salt) (st : ROTable Salt Attr Dig × List Salt) :
    (ROTable Salt Attr Dig × Salt) × Bool :=
  ((st.1, s), decide (s ∈ st.2))

/-- The logging oracle, read through `logFlag s`, is the instrumented oracle. -/
theorem logStep_map_logFlag (s : Salt) (st : ROTable Salt Attr Dig × List Salt)
    (x : Salt × Attr) :
    (logStep st x).map (Prod.map id (logFlag s)) = flagStep (logFlag s st) x := by
  simp [logStep, flagStep, logFlag, PMF.map_comp, Function.comp_def, eq_comm, Bool.or_comm]

/-- The ideal run is the run of the logging oracle read through `logFlag s`. -/
theorem idealRun_eq_map (A : HideAdversary Salt Attr Dig) (s : Salt) (d : Dig) :
    idealRun A s d = (OracleAdv.run logStep (A d) ((fun _ => none), [])).map
      (Prod.map id (logFlag s)) := by
  rw [OracleAdv.run_map_state logStep flagStep (logFlag s) (logStep_map_logFlag s) (A d)]
  simp [idealRun, logFlag]

/-- A run of the logging oracle with at most `m` queries adds at most `m` salts to the log. -/
theorem run_logStep_length_le (B : OracleAdv (Salt × Attr) Dig Bool) (m : ℕ)
    (hB : B.IsQueryBound m) (st : ROTable Salt Attr Dig × List Salt) :
    ∀ x ∈ (OracleAdv.run logStep B st).support, x.2.2.length ≤ st.2.length + m := by
  induction B generalizing m st with
  | ret b =>
    intro x hx
    simp only [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    grind
  | rand p k ih =>
    intro x hx
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact ih b m (hB b) st x hx
  | query d k ih =>
    cases m with
    | zero => exact hB.elim
    | succ m =>
      intro x hx
      rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      have hy2 : y.2.2 = d.1 :: st.2 := by
        simp only [logStep, PMF.support_map, Set.mem_image] at hy
        obtain ⟨yt, -, rfl⟩ := hy
        rfl
      have := ih y.1 m (hB y.1) y.2 x hx
      rw [hy2, List.length_cons] at this
      omega

/-- With at most `q` queries, a uniform hidden salt sets the flag of the ideal run with
probability at most `q / |Salt|`. -/
theorem tsum_idealRun_flag_le [Fintype Salt] [Nonempty Salt] (A : HideAdversary Salt Attr Dig)
    (q : ℕ) (d : Dig) (hA : (A d).IsQueryBound q) :
    ∑' s, PMF.uniformFintype Salt s * (idealRun A s d).toOuterMeasure {x | x.2.2 = true} ≤
      q * (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  set R := OracleAdv.run logStep (A d) ((fun _ => none), [])
  have h1 : ∀ s, (idealRun A s d).toOuterMeasure {x | x.2.2 = true} =
      R.toOuterMeasure {x | s ∈ x.2.2} := by
    intro s
    rw [idealRun_eq_map, PMF.toOuterMeasure_map_apply]
    congr 1
    ext x
    simp [logFlag]
  have h2 : ∑' s, PMF.uniformFintype Salt s * R.toOuterMeasure {x | s ∈ x.2.2} =
      ∑' x, R x * (PMF.uniformFintype Salt).toOuterMeasure {s | s ∈ x.2.2} := by
    simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun x => tsum_congr fun s => ?_
    by_cases h : s ∈ x.2.2 <;> simp [h, mul_comm]
  have h3 : ∀ x, R x * (PMF.uniformFintype Salt).toOuterMeasure {s | s ∈ x.2.2} ≤
      R x * (q * (Fintype.card Salt : ℝ≥0∞)⁻¹) := by
    intro x
    by_cases hx : x ∈ R.support
    · have hl := run_logStep_length_le (A d) q hA _ x hx
      simp only [List.length_nil, zero_add] at hl
      gcongr
      exact (PMF.uniform_mem_list_le _).trans (by gcongr)
    · simp [(PMF.apply_eq_zero_iff R x).mpr hx]
  simp only [h1, h2]
  calc _ ≤ ∑' x, R x * (q * (Fintype.card Salt : ℝ≥0∞)⁻¹) := tsum_le_tsum h3
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Disclosure privacy.** An adversary with at most `q` random-oracle queries distinguishes
the digests of two attribute values under a uniform salt with advantage at most
`2 q / |Salt|`. -/
theorem hideGame_le [Fintype Salt] [Nonempty Salt] (A : HideAdversary Salt Attr Dig) (q : ℕ)
    (hA : ∀ d, (A d).IsQueryBound q) (a₀ a₁ : Attr) :
    hideGame A a₀ true ≤ hideGame A a₁ true + 2 * (q / Fintype.card Salt) := by
  have hpt : ∀ s d, (realRun A a₀ s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} ≤
      (realRun A a₁ s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
        2 * (idealRun A s d).toOuterMeasure {x | x.2.2 = true} := by
    intro s d
    refine (realRun_le A a₀ s d).trans ?_
    rw [two_mul, ← add_assoc]
    gcongr
    exact idealRun_le A a₁ s d
  have hflag : ∑' s, PMF.uniformFintype Salt s * ∑' d, PMF.uniformFintype Dig d *
      (idealRun A s d).toOuterMeasure {x | x.2.2 = true} ≤ q / Fintype.card Salt := by
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    calc _ = ∑' d, PMF.uniformFintype Dig d * ∑' s, PMF.uniformFintype Salt s *
          (idealRun A s d).toOuterMeasure {x | x.2.2 = true} := by
          simp only [← ENNReal.tsum_mul_left, mul_left_comm]
      _ ≤ ∑' d, PMF.uniformFintype Dig d * (q * (Fintype.card Salt : ℝ≥0∞)⁻¹) :=
          tsum_le_tsum fun d => by gcongr; exact tsum_idealRun_flag_le A q d (hA d)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, div_eq_mul_inv]
  rw [hideGame_apply_true, hideGame_apply_true]
  calc _ ≤ ∑' s, PMF.uniformFintype Salt s * ∑' d, PMF.uniformFintype Dig d *
        ((realRun A a₁ s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
          2 * (idealRun A s d).toOuterMeasure {x | x.2.2 = true}) := by
        gcongr with s d
        exact hpt s d
    _ = ∑' s, PMF.uniformFintype Salt s * ∑' d, PMF.uniformFintype Dig d *
          (realRun A a₁ s d).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
        2 * ∑' s, PMF.uniformFintype Salt s * ∑' d, PMF.uniformFintype Dig d *
          (idealRun A s d).toOuterMeasure {x | x.2.2 = true} := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_left, mul_left_comm]
    _ ≤ _ := by gcongr

end Privacy

end CatCrypt.Crypto.Credentials.SaltedDigest
