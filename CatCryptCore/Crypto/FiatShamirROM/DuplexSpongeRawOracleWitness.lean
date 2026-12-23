/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.DuplexSpongeRawOracle
public import CatCryptCore.Crypto.FiatShamirROM.DSParamsToy

/-!
# A witness of knowledge soundness of the duplex-sponge transform against the raw oracle

`dsRawKsExtractProb_ge` bounds the probability of the forking extractor of the reduction
`dsRawRed` from below for an adversary against the raw random oracle of the sponge. The
theorem here applies it to the Σ-protocol `byteSigma` with one-byte challenges, its
parameters `byteDSParams` and the adversary that makes no query. The hypotheses hold:
special soundness holds since the relation holds everywhere, the encodings of statements
and commitments are prefix-free on `Unit`, and the decoding of uniform bytes is uniform
(`β = 0`). The remainder `(qH + 1)·β + 1/|Ch|` is `1/256 < 1`.

## Main definitions

* `byteRawAdversary` — the query-free adversary against the raw oracle of `byteDSParams`

## Main results

* `byteRawAdversary_isQueryBound` — the adversary makes no query
* `dsRawKsExtractProb_ge_witness` — `dsRawKsExtractProb_ge` at `byteDSParams` with the
  remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Crypto.FiatShamirROM.DuplexSponge
open scoped ENNReal

/-- The adversary against the raw oracle of `byteDSParams` that outputs the session
identifier `zeroSessionId`, the statement `()` and the proof `((), ())` without a query. -/
noncomputable def byteRawAdversary :
    OracleAdv Bytes (Fin byteDSParams.L → UInt8)
      (SessionId × byteSigma.Stmt × byteSigma.NizkProof) :=
  .ret (zeroSessionId, (), ((), ()))

theorem byteRawAdversary_isQueryBound : byteRawAdversary.IsQueryBound 0 := by
  grind [byteRawAdversary, OracleAdv.IsQueryBound]

/-- `dsRawKsExtractProb_ge` at `byteSigma`, `byteDSParams`, `β = 0` and the query-free
adversary `byteRawAdversary`, with the remainder `(qH + 1)·β + 1/|Ch|` below `1`. -/
theorem dsRawKsExtractProb_ge_witness :
    (dsRawKsAdvantage byteDSParams byteRawAdversary - ((0 + 1 : ℕ) : ℝ≥0∞) * 0) *
        ((dsRawKsAdvantage byteDSParams byteRawAdversary - ((0 + 1 : ℕ) : ℝ≥0∞) * 0) /
            ((0 + 1 : ℕ) : ℝ≥0∞) - 1 / Fintype.card byteSigma.Ch) ≤
      ksExtractProb (dsRawRed byteDSParams byteRawAdversary byteRawAdversary_isQueryBound) ∧
    ((0 + 1 : ℕ) : ℝ≥0∞) * 0 + 1 / Fintype.card byteSigma.Ch < 1 :=
  ⟨dsRawKsExtractProb_ge byteDSParams byteSigma_specialSound prefixFree_byteDSParams_encX
    prefixFree_byteDSParams_encA byteDSParams_minorant byteRawAdversary
    byteRawAdversary_isQueryBound,
   by simpa using Fintype.one_lt_card_iff.mpr ⟨(0 : UInt8), 1, by decide⟩⟩

end CatCrypt.Crypto.FiatShamirROM
