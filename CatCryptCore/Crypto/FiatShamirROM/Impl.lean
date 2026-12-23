/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.TotalOracle

/-!
# Implementations of a Fiat–Shamir protocol and the transfer of EUF-CMA

An implementation of a `FiatShamirROM.Protocol` on a type of words `W` encodes statements,
witnesses, randomness and signatures as words, and computes the signer and the verifier as
functions of a total oracle `H : Key → Ch`. Two conditions relate it to the functions
`Protocol.signFn` and `Protocol.verifyFn` of the protocol: the signer of the implementation is
the signer of the protocol followed by the encoding of signatures, and every word that the
verifier of the implementation accepts decodes to a signature that the verifier of the
protocol accepts. The decoder may read the oracle at `nDec` points, each point computed from
the values read before.

Messages are not encoded: the message type of the implementation is the message type of the
protocol, so the freshness test of a forgery is the same test in both games. The condition on
the verifier is stated at every word, since the forgery is the adversary's word; no
injectivity of the decoder is needed for EUF-CMA.

Both games are played against a uniform total oracle. An adversary against the implementation
becomes an adversary against the protocol (`Protocol.Impl.comap`) that encodes the answers of
signing queries and decodes the forgery by the decoder's hash queries; its advantage bounds
the advantage against the implementation.

## Main definitions

* `Protocol.Impl` — an implementation of a protocol on words
* `Protocol.eufcmaFnGame`, `Protocol.eufcmaFnAdvantage` — the EUF-CMA game of the protocol
  against a uniform total oracle
* `Protocol.Impl.Adversary`, `Protocol.Impl.eufcmaGame`, `Protocol.Impl.eufcmaAdvantage` — the
  EUF-CMA game of an implementation against a uniform total oracle
* `Protocol.Impl.translate`, `Protocol.Impl.comap` — the adversary against the protocol built
  from an adversary against the implementation

## Main results

* `Protocol.Impl.isQueryBound₂_translate` — the translated adversary asks `nDec` more hash
  queries
* `Protocol.Impl.run_translate` — the run of the translated adversary is the run of the
  adversary with its forgery decoded
* `Protocol.Impl.eufcmaAdvantage_le_fn` — the advantage against an implementation is at most
  the advantage of the translated adversary against the protocol
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.OracleForking
open scoped ENNReal

namespace Protocol

variable (G : Protocol)

/-- **An implementation of the protocol on words `W`.** Codecs of statements, witnesses and
randomness; a partial encoding of signatures (an implementation may answer nothing where the
protocol answers); a decoder of forgeries that reads the oracle at `nDec` points, each from the
values read before; and the signer and verifier as functions of a total oracle. The signer is
the signer of the protocol followed by the encoding, and a word the verifier accepts decodes to
a signature that the verifier of the protocol accepts. -/
structure Impl (W : Type) where
  /-- The word of a statement. -/
  encStmt : G.Stmt → W
  /-- The word of a witness. -/
  encWit : G.Wit → W
  /-- The word of the signing randomness. -/
  encRand : G.Rand → W
  /-- The word of a signature, or nothing when the implementation does not output it. -/
  encSig : G.Sig → Option W
  /-- The number of oracle points the decoder reads. -/
  nDec : ℕ
  /-- The next point the decoder reads, from the values read before. -/
  dkey : G.Stmt → G.Msg → W → List G.Ch → G.Key
  /-- The signature of a word, from the values read. -/
  dsig : G.Stmt → G.Msg → W → List G.Ch → G.Sig
  /-- The signer of the implementation. -/
  signC : (G.Key → G.Ch) → W → W → G.Msg → W → Option W
  /-- The verifier of the implementation. -/
  verifyC : (G.Key → G.Ch) → W → G.Msg → W → Bool
  /-- The signer of the implementation is the signer of the protocol, encoded. -/
  sign_enc : ∀ H x w m r, (x, w) ∈ G.gen.support →
    signC H (encStmt x) (encWit w) m (encRand r) = (G.signFn H x w m r).bind encSig
  /-- A word accepted by the implementation decodes to a signature accepted by the protocol. -/
  verify_dec : ∀ H x m s, verifyC H (encStmt x) m s = true →
    G.verifyFn H x m (dsig x m s (G.readVals H (dkey x m s) nDec [])) = true

variable {G}

/-- The oracle of the game against a total oracle `H` for the pair `xw`: hash queries are
answered by `H`, signing queries by `signFn` on uniform randomness; the state is the list of
signed messages. -/
def fnOracle (H : G.Key → G.Ch) (xw : G.Stmt × G.Wit) (s : List G.Msg) :
    G.Query → PMF (G.Answer × List G.Msg)
  | .inl k => PMF.pure (.inl (H k), s)
  | .inr m => (PMF.uniformFintype G.Rand).map fun r =>
      (.inr (G.signFn H xw.1 xw.2 m r), s ++ [m])

/-- The distribution of the EUF-CMA experiment against a uniform total oracle. -/
def eufcmaFnDist [Fintype G.Key] {qH qS : ℕ} (A : G.Adversary qH qS) : PMF Bool :=
  G.gen.bind fun xw => (PMF.uniformFintype (G.Key → G.Ch)).bind fun H =>
    (OracleAdv.run (fnOracle H xw) (A.run xw.1) []).map fun y =>
      !(y.2.contains y.1.1) && G.verifyFn H xw.1 y.1.1 y.1.2

/-- The EUF-CMA game against a uniform total oracle. -/
def eufcmaFnGame [Fintype G.Key] {qH qS : ℕ} (A : G.Adversary qH qS) : SPComp Bool :=
  liftPMF (eufcmaFnDist A)

/-- The EUF-CMA advantage against a uniform total oracle. -/
def eufcmaFnAdvantage [Fintype G.Key] {qH qS : ℕ} (A : G.Adversary qH qS) : ℝ≥0∞ :=
  prTrue (eufcmaFnGame A) Heap.empty

namespace Impl

variable {W : Type}

/-- An EUF-CMA adversary against an implementation: on the word of the statement, an adaptive
oracle adversary with hash and signing queries whose forgery is a message and a word. -/
structure Adversary (_J : G.Impl W) (qH qS : ℕ) : Type 1 where
  /-- The adversary on the word of the statement. -/
  run : W → OracleAdv (G.Key ⊕ G.Msg) (G.Ch ⊕ Option W) (G.Msg × W)
  /-- The query bounds. -/
  isQueryBound : ∀ x, IsQueryBound₂ (run x) qH qS

variable (J : G.Impl W)

/-- The oracle of the game of the implementation against a total oracle `H`. -/
def wordOracle (H : G.Key → G.Ch) (xw : G.Stmt × G.Wit) (s : List G.Msg) :
    G.Key ⊕ G.Msg → PMF ((G.Ch ⊕ Option W) × List G.Msg)
  | .inl k => PMF.pure (.inl (H k), s)
  | .inr m => (PMF.uniformFintype G.Rand).map fun r =>
      (.inr (J.signC H (J.encStmt xw.1) (J.encWit xw.2) m (J.encRand r)), s ++ [m])

/-- The distribution of the EUF-CMA experiment of the implementation against a uniform total
oracle. -/
def eufcmaDist [Fintype G.Key] {qH qS : ℕ} (A : J.Adversary qH qS) : PMF Bool :=
  G.gen.bind fun xw => (PMF.uniformFintype (G.Key → G.Ch)).bind fun H =>
    (OracleAdv.run (J.wordOracle H xw) (A.run (J.encStmt xw.1)) []).map fun y =>
      !(y.2.contains y.1.1) && J.verifyC H (J.encStmt xw.1) y.1.1 y.1.2

/-- The EUF-CMA game of the implementation. -/
def eufcmaGame [Fintype G.Key] {qH qS : ℕ} (A : J.Adversary qH qS) : SPComp Bool :=
  liftPMF (J.eufcmaDist A)

/-- The EUF-CMA advantage against the implementation. -/
def eufcmaAdvantage [Fintype G.Key] {qH qS : ℕ} (A : J.Adversary qH qS) : ℝ≥0∞ :=
  prTrue (J.eufcmaGame A) Heap.empty

/-- The decoder's hash queries for the forgery `(m, s)`, `n` of them remaining after the
values `acc`, followed by the decoded forgery. -/
def decQueries (x : G.Stmt) (m : G.Msg) (s : W) :
    ℕ → List G.Ch → OracleAdv G.Query G.Answer G.Forgery
  | 0, acc => .ret (m, J.dsig x m s acc)
  | n + 1, acc => .query (.inl (J.dkey x m s acc)) fun a => match a with
    | .inl e => decQueries x m s n (acc ++ [e])
    | .inr _ => .ret (m, J.dsig x m s acc)

/-- An adversary against the implementation run against the oracles of the protocol: signing
answers are encoded and the forgery is decoded by the decoder's hash queries. -/
def translate (x : G.Stmt) : OracleAdv (G.Key ⊕ G.Msg) (G.Ch ⊕ Option W) (G.Msg × W) →
    OracleAdv G.Query G.Answer G.Forgery
  | .ret (m, s) => J.decQueries x m s J.nDec []
  | .rand p k => .rand p fun b => translate x (k b)
  | .query d k => .query d fun a => translate x (k (a.map id fun o => o.bind J.encSig))

/-- The decoder asks `n` hash queries and no signing query. -/
theorem isQueryBound₂_decQueries (x : G.Stmt) (m : G.Msg) (s : W) (h q n : ℕ)
    (acc : List G.Ch) : IsQueryBound₂ (J.decQueries x m s n acc) (h + n) q := by
  induction n generalizing acc <;> query_bound

/-- The translated adversary asks `nDec` more hash queries. -/
theorem isQueryBound₂_translate (x : G.Stmt) {qH qS : ℕ}
    (B : OracleAdv (G.Key ⊕ G.Msg) (G.Ch ⊕ Option W) (G.Msg × W))
    (hB : IsQueryBound₂ B qH qS) : IsQueryBound₂ (J.translate x B) (qH + J.nDec) qS := by
  induction B generalizing qH qS with
  | ret y =>
    obtain ⟨m, s⟩ := y
    exact J.isQueryBound₂_decQueries x m s qH qS J.nDec []
  | rand p k ih => exact fun b => ih b (hB b)
  | query d k ih =>
    rcases d with key | m
    · cases qH with
      | zero => simp [IsQueryBound₂] at hB
      | succ h =>
        rw [Nat.add_right_comm]
        exact fun r => ih _ (hB _)
    · cases qS with
      | zero => simp [IsQueryBound₂] at hB
      | succ q => exact fun r => ih _ (hB _)

/-- **The adversary against the protocol** built from an adversary against the
implementation. -/
def comap {qH qS : ℕ} (A : J.Adversary qH qS) : G.Adversary (qH + J.nDec) qS where
  run x := J.translate x (A.run (J.encStmt x))
  isQueryBound x := J.isQueryBound₂_translate x _ (A.isQueryBound _)

/-- The run of the decoder's queries against the oracle of the protocol returns the decoded
forgery and leaves the state unchanged. -/
theorem run_decQueries (H : G.Key → G.Ch) (xw : G.Stmt × G.Wit) (m : G.Msg) (s : W) (n : ℕ)
    (acc : List G.Ch) (st : List G.Msg) :
    OracleAdv.run (fnOracle H xw) (J.decQueries xw.1 m s n acc) st =
      PMF.pure ((m, J.dsig xw.1 m s (G.readVals H (J.dkey xw.1 m s) n acc)), st) := by
  induction n generalizing acc with
  | zero => simp [decQueries, readVals]
  | succ n ih => simp [decQueries, readVals, fnOracle, ih]

/-- The run of the translated adversary against the oracle of the protocol is the run of the
adversary against the oracle of the implementation, with the forgery decoded. -/
theorem run_translate (H : G.Key → G.Ch) (xw : G.Stmt × G.Wit) (hxw : xw ∈ G.gen.support)
    (B : OracleAdv (G.Key ⊕ G.Msg) (G.Ch ⊕ Option W) (G.Msg × W)) (st : List G.Msg) :
    OracleAdv.run (fnOracle H xw) (J.translate xw.1 B) st =
      (OracleAdv.run (J.wordOracle H xw) B st).map fun y =>
        ((y.1.1, J.dsig xw.1 y.1.1 y.1.2
          (G.readVals H (J.dkey xw.1 y.1.1 y.1.2) J.nDec [])), y.2) := by
  induction B generalizing st with
  | ret y =>
    obtain ⟨m, s⟩ := y
    simp [translate, run_decQueries, PMF.pure_map]
  | rand p k ih => simp [translate, PMF.map_bind, ih]
  | query d k ih =>
    rcases d with key | m
    · simp [translate, fnOracle, wordOracle, ih]
    · simp [translate, fnOracle, wordOracle, PMF.map_bind, PMF.bind_map, ih, J.sign_enc,
      hxw, Function.comp_def]

/-- **Transfer.** The advantage against the implementation is at most the advantage of the
translated adversary against the protocol, both against a uniform total oracle. -/
theorem eufcmaAdvantage_le_fn [Fintype G.Key] {qH qS : ℕ} (A : J.Adversary qH qS) :
    J.eufcmaAdvantage A ≤ eufcmaFnAdvantage (J.comap A) := by
  unfold eufcmaAdvantage eufcmaGame eufcmaFnAdvantage eufcmaFnGame
  rw [prTrue_liftPMF_toOuterMeasure, prTrue_liftPMF_toOuterMeasure]
  simp only [eufcmaDist, eufcmaFnDist, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun xw => ?_
  by_cases hxw : xw ∈ G.gen.support
  · refine mul_le_mul' le_rfl (tsum_le_tsum fun H => mul_le_mul' le_rfl ?_)
    simp only [comap]
    rw [J.run_translate H xw hxw, PMF.map_comp, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure _).mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Bool.and_eq_true] at hy ⊢
    exact ⟨hy.1, J.verify_dec _ _ _ _ hy.2⟩
  · simp [(PMF.apply_eq_zero_iff _ _).2 hxw]

end Impl

end Protocol

end CatCrypt.Crypto.FiatShamirROM
