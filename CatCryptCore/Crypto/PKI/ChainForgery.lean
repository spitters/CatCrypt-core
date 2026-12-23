/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKI.ChainValidate
public import CatCryptCore.Core.CodeSequence

/-!
# Certificate-chain forgery reduced to EUF-CMA of EdDSA

The game `chainForgeGame` samples `n` honest CA key pairs of the EdDSA signature scheme
`UCWrapping.eddsaSigScheme P`. The adversary receives the public keys and a signing oracle per
honest key, which signs `codec.toMsg tbs` for a `tbsCertificate` span `tbs` of its choice. It
outputs a certification path, the index of the honest key that serves as trust anchor, the
anchor's subject name, a validation time and a required Extended Key Usage. It wins when the
path validator `validatePath` accepts the path and some link of the path (a certificate with the
key of its issuer, `pathLinks`) has the honest key `pk_j` as issuer key while its `tbsDER` was
never sent to the signing oracle of `j`.

The reduction `forgeRed codec j A` against the EUF-CMA game of the scheme places the challenge
key at index `j`, samples the other key pairs itself, answers the signing queries of index `j`
with its own signing oracle and the others with the keys it sampled, and outputs the first link
under `pk_j` whose span was not queried to `j`.

The codec is a parameter; the bound uses only the injectivity of `codec.toMsg`, a field of
`X509EdDSACodec.Lawful`, so it holds for every lawful codec.

## Main definitions

* `ChainForgeAdversary`, `chainForgeGame`, `chainForgeAdvantage` — the chain-forgery game
* `forgeRed` — the EUF-CMA adversary for the honest key `j`

## Main results

* `linkSig_of_validatePathAux` — every link of an accepted path carries a signature that
  `linkSigVerifies` accepts under its issuer key
* `forgeRed_advantage_eq` — the EUF-CMA advantage of `forgeRed codec j A` is the probability of
  the reduction's winning condition over the run of the chain-forgery game
* `chainForge_le` — for every adversary `A`,
  `chainForgeAdvantage P n codec A ≤
    ∑ j, eufcmaAdvantage (eddsaSigScheme P) (forgeRed P n codec j A)`

## References

* RFC 5280 §6.1 (certification path validation)
* [Boneh, Shoup — A Graduate Course in Applied Cryptography, Def. 13.2]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKI.ChainForgery

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.PKI.X509Chain CatCrypt.Crypto.PKI.X509Verify
open CatCrypt.Crypto.PKI.ChainValidate
open CatCrypt.Crypto.EdDSA CatCrypt.Crypto.EdDSA.Scheme
open scoped ENNReal

/-! ## A finite union bound -/

/-- **A finite union bound for a Boolean event of a run**: if `k a` implies `ev j a` for some
`j ∈ s`, the probability of `k` is at most the sum over `s` of the probabilities of `ev j`. -/
theorem prTrue_bind_pure_le_sum {α J : Type} (c : SPComp α) (k : α → Bool)
    (ev : J → α → Bool) (s : Finset J) (h₀ : Heap)
    (hk : ∀ a, k a = true → ∃ j ∈ s, ev j a = true) :
    prTrue (SPComp.bind c fun a => SPComp.pure (k a)) h₀ ≤
      ∑ j ∈ s, prTrue (SPComp.bind c fun a => SPComp.pure (ev j a)) h₀ := by
  simp only [ForkingLemma.prTrue_bind_eq_weighted]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun p => ?_
  rw [← Finset.mul_sum]
  gcongr
  rcases p with _ | ⟨a, h'⟩
  · simp
  · simp only [ForkingLemma.prTrue_pure_bool]
    cases hka : k a
    · simp
    · obtain ⟨j, hj, hev⟩ := hk a hka
      calc (if true = true then (1 : ℝ≥0∞) else 0) = if ev j a = true then 1 else 0 := by
            simp [hev]
        _ ≤ ∑ i ∈ s, if ev i a = true then (1 : ℝ≥0∞) else 0 :=
            Finset.single_le_sum (f := fun i => if ev i a = true then (1 : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) hj

variable (P : EdDSAParams) (n : ℕ)

/-! ## Links of a path -/

/-- The links of a leaf-first path: each certificate with the key of its issuer, the subject key
of the next certificate decoded by the codec, or the trust-anchor key `anchorPk` for the last
certificate. -/
def pathLinks (codec : X509EdDSACodec P) (anchorPk : P.gp.G) :
    List ChainCert → List (P.gp.G × ChainCert)
  | [] => []
  | [top] => [(anchorPk, top)]
  | cert :: (rest@(next :: _)) =>
    (subjectKeyOf P codec next, cert) :: pathLinks codec anchorPk rest

/-- Every link of a path accepted by `validatePathAux` carries a signature that
`linkSigVerifies` accepts under the link's issuer key. -/
theorem linkSig_of_validatePathAux (codec : X509EdDSACodec P) (anchor : TrustAnchor P)
    (time : Nat) (requiredEKU : List UInt8) :
    ∀ (isLeaf : Bool) (chain : List ChainCert),
      validatePathAux P codec anchor time requiredEKU isLeaf chain = true →
      ∀ l ∈ pathLinks P codec anchor.pk chain, linkSigVerifies P codec l.1 l.2 = true := by
  intro isLeaf chain
  induction isLeaf, chain using validatePathAux.induct with
  | case1 _isLeaf => intro h; simp [validatePathAux] at h
  | case2 _isLeaf top =>
    intro h l hl
    simp only [validatePathAux, Bool.and_eq_true] at h
    simp only [pathLinks, List.mem_singleton] at hl
    grind
  | case3 _isLeaf cert next tail ih =>
    intro h l hl
    simp only [validatePathAux, Bool.and_eq_true] at h
    simp only [pathLinks, List.mem_cons] at hl
    grind

/-! ## The chain-forgery game -/

/-- A signing query: the index of an honest CA key and a `tbsCertificate` DER span. -/
abbrev SignQuery : Type := Fin n × List UInt8

/-- The output of a chain-forgery adversary: a leaf-first path, the index of the honest key that
serves as trust anchor, the anchor's subject `Name` DER, a validation time and the Extended Key
Usage required of the leaf. -/
structure ChainForgeOut where
  /-- The leaf-first certification path. -/
  chain : List ChainCert
  /-- The index of the trust-anchor key among the honest keys. -/
  anchor : Fin n
  /-- The trust anchor's subject `Name` DER. -/
  anchorDN : List UInt8
  /-- The validation time. -/
  time : Nat
  /-- The Extended Key Usage required of the leaf. -/
  eku : List UInt8

/-- A chain-forgery adversary: given the `n` honest public keys, an oracle program with signing
queries `SignQuery n` that outputs a `ChainForgeOut n`. -/
structure ChainForgeAdversary : Type 1 where
  /-- The adversary's program on the honest public keys. -/
  run : (Fin n → P.gp.G) → OracleProg (SignQuery n) (EdDSASignature P) (ChainForgeOut n)

/-- The trust anchor named by an output: the honest key of its index with the output's name. -/
def anchorOf (pks : Fin n → P.gp.G) (out : ChainForgeOut n) : TrustAnchor P :=
  ⟨pks out.anchor, out.anchorDN⟩

/-- The link `l` is a forgery under the honest key `j`: its issuer key is `pks j` and its
`tbsDER` was not sent to the signing oracle of `j`. -/
def forgedAt (pks : Fin n → P.gp.G) (log : List (SignQuery n × EdDSASignature P)) (j : Fin n)
    (l : P.gp.G × ChainCert) : Bool :=
  decide (l.1 = pks j) && !(log.map Prod.fst).contains (j, l.2.base.tbsDER)

/-- The path validator accepts the output's path under the anchor it names. -/
def accepts (codec : X509EdDSACodec P) (pks : Fin n → P.gp.G) (out : ChainForgeOut n) : Bool :=
  validatePath P codec (anchorOf P n pks out) out.time out.eku out.chain

/-- The winning condition at the honest key `j`: the path is accepted and one of its links is a
forgery under `pks j`. -/
def forgeEvent (codec : X509EdDSACodec P) (pks : Fin n → P.gp.G) (out : ChainForgeOut n)
    (log : List (SignQuery n × EdDSASignature P)) (j : Fin n) : Bool :=
  accepts P n codec pks out && (pathLinks P codec (pks out.anchor) out.chain).any
    (forgedAt P n pks log j)

/-- The winning condition of the chain-forgery game: the path is accepted and one of its links is
a forgery under some honest key. -/
def chainForgeWin (codec : X509EdDSACodec P) (pks : Fin n → P.gp.G) (out : ChainForgeOut n)
    (log : List (SignQuery n × EdDSASignature P)) : Bool :=
  accepts P n codec pks out && (pathLinks P codec (pks out.anchor) out.chain).any fun l =>
    (List.finRange n).any fun j => forgedAt P n pks log j l

/-- The key generation of `n` honest CA key pairs. -/
noncomputable def keys : SPComp (Fin n → P.gp.G × EdDSAKeyPair P) :=
  SPComp.seqVec n fun _ => (UCWrapping.eddsaSigScheme P).keygen

/-- The signing oracle of the honest keys `ks`: a query `(i, tbs)` is answered with the
signature of `codec.toMsg tbs` under the key pair `i`. -/
noncomputable def signOracle (codec : X509EdDSACodec P) (ks : Fin n → P.gp.G × EdDSAKeyPair P) :
    SignQuery n → SPComp (EdDSASignature P) :=
  fun q => (UCWrapping.eddsaSigScheme P).sign (ks q.1).2 (codec.toMsg q.2)

/-- The run of the chain-forgery game: the honest key pairs, the adversary's output and the log
of its signing queries with their answers. -/
noncomputable def chainRun (codec : X509EdDSACodec P) (A : ChainForgeAdversary P n) :
    SPComp ((Fin n → P.gp.G × EdDSAKeyPair P) × ChainForgeOut n ×
      List (SignQuery n × EdDSASignature P)) :=
  SPComp.bind (keys P n) fun ks =>
    SPComp.bind ((A.run fun i => (ks i).1).runLog (signOracle P n codec ks)) fun r =>
      SPComp.pure (ks, r.1, r.2)

/-- The chain-forgery game. -/
noncomputable def chainForgeGame (codec : X509EdDSACodec P) (A : ChainForgeAdversary P n) :
    SPComp Bool :=
  SPComp.bind (chainRun P n codec A) fun r =>
    SPComp.pure (chainForgeWin P n codec (fun i => (r.1 i).1) r.2.1 r.2.2)

/-- The chain-forgery advantage: the probability that the adversary wins `chainForgeGame`. -/
noncomputable def chainForgeAdvantage (codec : X509EdDSACodec P) (A : ChainForgeAdversary P n) :
    ℝ≥0∞ :=
  prTrue (chainForgeGame P n codec A) Heap.empty

/-! ## The reduction -/

/-- The signing queries to the key `j` of a log entry, as entries of the EUF-CMA log. -/
def projLog (codec : X509EdDSACodec P) (j : Fin n) (e : SignQuery n × EdDSASignature P) :
    List (P.Msg × EdDSASignature P) :=
  if e.1.1 = j then [(codec.toMsg e.1.2, e.2)] else []

/-- The signing oracle simulated by `forgeRed codec j`: a query to `j` goes to the EUF-CMA
signing oracle, a query to another index is signed with the key pair of `ks`; each answer is
recorded with its query. -/
noncomputable def forgeImpl (codec : X509EdDSACodec P) (j : Fin n)
    (ks : Fin n → P.gp.G × EdDSAKeyPair P) (q : SignQuery n) :
    OracleProg P.Msg (EdDSASignature P)
      (EdDSASignature P × List (SignQuery n × EdDSASignature P)) :=
  if q.1 = j then .query (codec.toMsg q.2) fun σ => .pure (σ, [(q, σ)])
  else .lift ((UCWrapping.eddsaSigScheme P).sign (ks q.1).2 (codec.toMsg q.2)) fun σ =>
    .pure (σ, [(q, σ)])

/-- The forgery output by `forgeRed codec j`: the message and signature of the first link of the
path that is a forgery under `pks j`, or a default pair when there is none. -/
def forgeryOut (codec : X509EdDSACodec P) (j : Fin n) (pks : Fin n → P.gp.G)
    (out : ChainForgeOut n) (log : List (SignQuery n × EdDSASignature P)) :
    P.Msg × EdDSASignature P :=
  match (pathLinks P codec (pks out.anchor) out.chain).find? (forgedAt P n pks log j) with
  | some l => (codec.toMsg l.2.base.tbsDER, codec.toSig l.2.base.signature)
  | none => (codec.toMsg [], codec.toSig [])

/-- A key pair with public key `pk`, held at the challenge index by the reduction, which never
signs with it. -/
noncomputable def dummyPair (pk : P.gp.G) : P.gp.G × EdDSAKeyPair P :=
  (pk, ⟨Classical.arbitrary _, pk⟩)

/-- The key pairs sampled by `forgeRed codec j`: fresh key pairs at every index but `j`. -/
noncomputable def simKeys (j : Fin n) (pk : P.gp.G) : SPComp (Fin n → P.gp.G × EdDSAKeyPair P) :=
  SPComp.seqVec n (Function.update (fun _ => (UCWrapping.eddsaSigScheme P).keygen) j
    (SPComp.pure (dummyPair P pk)))

/-- **The forger of the honest key `j`** against the EUF-CMA game of EdDSA: on the challenge key
`pk` it samples the key pairs of the other indices, runs `A` on the public keys with `pk` at `j`,
answers the signing queries with `forgeImpl`, and outputs `forgeryOut`. -/
noncomputable def forgeRed (codec : X509EdDSACodec P) (j : Fin n) (A : ChainForgeAdversary P n) :
    EUFCMAAdversary P.Msg P.gp.G (EdDSAKeyPair P) (EdDSASignature P) where
  run pk := .lift (simKeys P n j pk) fun ks =>
    (OracleProg.collectLog (forgeImpl P n codec j ks)
        (A.run (Function.update (fun i => (ks i).1) j pk))).bind fun x =>
      .pure (forgeryOut P n codec j (Function.update (fun i => (ks i).1) j pk) x.1 x.2)

/-- The winning condition of `forgeRed codec j` over a run of the chain-forgery game. -/
def redWin [DecidableEq P.Msg] (codec : X509EdDSACodec P) (j : Fin n) (pks : Fin n → P.gp.G)
    (out : ChainForgeOut n) (log : List (SignQuery n × EdDSASignature P)) : Bool :=
  eddsa_verify P (pks j) (forgeryOut P n codec j pks out log).1
      (forgeryOut P n codec j pks out log).2 &&
    !((log.flatMap (projLog P n codec j)).map Prod.fst).contains
      (forgeryOut P n codec j pks out log).1

/-! ## Equations of the reduction -/

/-- EdDSA key generation is a pure computation. -/
theorem keygen_isPure : SPComp.IsPure (UCWrapping.eddsaSigScheme P).keygen := by
  unfold UCWrapping.eddsaSigScheme eddsa_keygen
  simp only [SPComp.monad_bind_eq]
  exact SPComp.bind_isPure (SPComp.bind_isPure (SPComp.sample_isPure P.gp.Scalar)
    fun _ => SPComp.pure_isPure _) fun _ => SPComp.pure_isPure _

/-- Replacing the constant coordinate `j` of a sequence: the sequence with `pure x` at `j` is the
sequence with `pure y` at `j`, with `x` written at `j` afterwards. -/
theorem seqVec_update_pure {α : Type} (g : Fin n → SPComp α) (j : Fin n) (x y : α) :
    SPComp.seqVec n (Function.update g j (SPComp.pure x)) =
      SPComp.bind (SPComp.seqVec n (Function.update g j (SPComp.pure y))) fun ks =>
        SPComp.pure (Function.update ks j x) := by
  have h := SPComp.seqVec_bind_pure (Function.update g j (SPComp.pure y))
    (fun i a => if i = j then x else a)
  have hf : ∀ ks : Fin n → α, (fun i => if i = j then x else ks i) = Function.update ks j x := by
    intro ks; funext i; grind [Function.update_apply]
  simp only [hf] at h
  rw [← h]
  refine SPComp.seqVec_congr fun i => ?_
  by_cases hi : i = j
  · subst hi; simp [SPComp.pure_bind]
  · simp [hi, SPComp.bind_pure]

/-- The honest key pairs, split at `j`: the key pair `j` first, then the key pairs of
`simKeys j`, with the key pair `j` written at `j`. -/
theorem keys_split (j : Fin n) :
    keys P n = SPComp.bind (UCWrapping.eddsaSigScheme P).keygen fun x =>
      SPComp.bind (simKeys P n j x.1) fun ks => SPComp.pure (Function.update ks j x) := by
  unfold keys simKeys
  rw [SPComp.seqVec, SPComp.seqFin_split n _ _ j (keygen_isPure P)]
  refine congrArg _ (funext fun x => ?_)
  exact seqVec_update_pure n _ j x (dummyPair P x.1)

/-- The simulated signing oracle, run against the EUF-CMA signing oracle of the key pair `x`, is
the signing oracle of the key pairs `ks` with `x` at `j`, logged; the EUF-CMA log is the
`projLog` of the records. -/
theorem forgeImpl_runWith (codec : X509EdDSACodec P) (j : Fin n)
    (ks : Fin n → P.gp.G × EdDSAKeyPair P) (x : P.gp.G × EdDSAKeyPair P) (q : SignQuery n) :
    (forgeImpl P n codec j ks q).runWith
        (OracleProg.logging ((UCWrapping.eddsaSigScheme P).sign x.2)) =
      SPComp.bind (OracleProg.logging (signOracle P n codec (Function.update ks j x)) q)
        fun rl => SPComp.pure (rl, rl.2.flatMap (projLog P n codec j)) := by
  by_cases hq : q.1 = j
  · simp [forgeImpl, hq, OracleProg.logging, signOracle, projLog, SPComp.bind_assoc,
      SPComp.pure_bind]
  · simp [forgeImpl, hq, OracleProg.logging, signOracle, projLog, SPComp.bind_assoc,
      SPComp.pure_bind]

/-- The public keys of `ks` with `x` at `j` are the public keys of `ks` with `x.1` at `j`. -/
theorem fst_update (ks : Fin n → P.gp.G × EdDSAKeyPair P) (j : Fin n)
    (x : P.gp.G × EdDSAKeyPair P) :
    (fun i => (Function.update ks j x i).1) = Function.update (fun i => (ks i).1) j x.1 := by
  funext i; grind [Function.update_apply]

/-- **The advantage of the forger of `j`**: the EUF-CMA advantage of `forgeRed codec j A` is the
probability of `redWin codec j` over the run of the chain-forgery game. -/
theorem forgeRed_advantage_eq [DecidableEq P.Msg] (codec : X509EdDSACodec P) (j : Fin n)
    (A : ChainForgeAdversary P n) :
    eufcmaAdvantage (UCWrapping.eddsaSigScheme P) (forgeRed P n codec j A) =
      prTrue (SPComp.bind (chainRun P n codec A) fun r =>
        SPComp.pure (redWin P n codec j (fun i => (r.1 i).1) r.2.1 r.2.2)) Heap.empty := by
  unfold eufcmaAdvantage eufcmaGame chainRun forgeRed OracleProg.runLog redWin
  rw [keys_split P n j]
  simp only [OracleProg.runWith_lift, OracleProg.runWith_bind,
    OracleProg.runWith_collectLog _ _ _ _ (forgeImpl_runWith P n codec j _ _),
    OracleProg.runWith_pure, SPComp.bind_assoc, SPComp.pure_bind, List.append_nil, fst_update,
    Function.update_self]
  rfl

/-! ## The forgery bound -/

/-- At the honest key `j`, the winning condition implies the winning condition of the forger of
`j`, for a codec whose message embedding is injective. -/
theorem redWin_of_forgeEvent [DecidableEq P.Msg] (codec : X509EdDSACodec P)
    {decPt : List UInt8 → Option P.gp.G} {decSc : List UInt8 → Option P.gp.Scalar}
    (hL : codec.Lawful decPt decSc) (pks : Fin n → P.gp.G) (out : ChainForgeOut n)
    (log : List (SignQuery n × EdDSASignature P)) (j : Fin n)
    (h : forgeEvent P n codec pks out log j = true) :
    redWin P n codec j pks out log = true := by
  have hinj := hL.toMsg_injective
  simp only [forgeEvent, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hacc, l, hl, hf⟩ := h
  have hsig := linkSig_of_validatePathAux P codec (anchorOf P n pks out) out.time out.eku true
    out.chain hacc
  unfold redWin forgeryOut
  cases hfind : (pathLinks P codec (pks out.anchor) out.chain).find? (forgedAt P n pks log j) with
  | none => exact absurd hf (by simpa using List.find?_eq_none.1 hfind l hl)
  | some l' =>
    have hl' := List.mem_of_find?_eq_some hfind
    have hf' := List.find?_some hfind
    have hv := hsig l' hl'
    simp only [forgedAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not] at hf'
    simp only [linkSigVerifies, Bool.and_eq_true] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_map, List.mem_flatMap, not_exists, not_and]
    grind [projLog]

/-- The winning condition of the game is the winning condition at some honest key. -/
theorem exists_forgeEvent (codec : X509EdDSACodec P) (pks : Fin n → P.gp.G)
    (out : ChainForgeOut n) (log : List (SignQuery n × EdDSASignature P))
    (h : chainForgeWin P n codec pks out log = true) :
    ∃ j ∈ (Finset.univ : Finset (Fin n)), forgeEvent P n codec pks out log j = true := by
  simp only [chainForgeWin, forgeEvent, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and] at h ⊢
  grind

/-- **Chain forgery reduces to EUF-CMA of EdDSA.** For a lawful codec and every chain-forgery
adversary `A`, the chain-forgery advantage is at most the sum over the honest keys `j` of the
EUF-CMA advantages of the forgers `forgeRed codec j A`. -/
theorem chainForge_le [DecidableEq P.Msg] (codec : X509EdDSACodec P)
    {decPt : List UInt8 → Option P.gp.G} {decSc : List UInt8 → Option P.gp.Scalar}
    (hL : codec.Lawful decPt decSc) (A : ChainForgeAdversary P n) :
    chainForgeAdvantage P n codec A ≤
      ∑ j : Fin n, eufcmaAdvantage (UCWrapping.eddsaSigScheme P) (forgeRed P n codec j A) := by
  simp only [forgeRed_advantage_eq]
  refine prTrue_bind_pure_le_sum _ _ _ _ _ fun r hr => ?_
  obtain ⟨j, hj, hev⟩ := exists_forgeEvent P n codec _ _ _ hr
  exact ⟨j, hj, redWin_of_forgeEvent P n codec hL _ _ _ j hev⟩

end CatCrypt.Crypto.PKI.ChainForgery
