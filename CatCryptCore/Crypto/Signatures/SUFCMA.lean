/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signatures.EUFCMA
public import CatCryptCore.Crypto.ForkingLemma
public import CatCryptCore.Crypto.SDist

/-!
# SUF-CMA (Strong Unforgeability under Chosen Message Attack)

Strong unforgeability: the adversary cannot produce ANY new (message, signature)
pair, even for a message the signing oracle has signed. The pair is new when it is absent
from the challenger's log of signing queries and answers.

## Implication

    eufcmaAdvantage S A ≤ sufcmaAdvantage S (sufcma_of_eufcma A)   (`eufcma_le_sufcma`)

The EUF-CMA winning condition implies the SUF-CMA one for the same program.

## Cross-Validation

| Property | This file | Textbook |
|----------|-----------|----------|
| Game | `sufcmaGame` | BS Def. 13.3 / KL Def. 13.9 |
| Advantage | `sufcmaAdvantage` | BS §13.3 |
| SUF ⟹ EUF | `eufcma_le_sufcma` | Trivial |

**Equivalent formalizations:**
- EasyCrypt: `UF_CMA` (strong) vs `EU_CMA` (existential) in `DigitalSignatures.ec`
- SSProve (Rocq): not formalized (only EUF-CMA)

## References

* Boneh & Shoup, *A Graduate Course in Applied Cryptography*, §13.3, Def. 13.3
* Katz & Lindell, *Introduction to Modern Cryptography*, §13.1, Def. 13.9
* An, Dodis, Rabin. *On the Security of Joint Signature and Encryption.* EUROCRYPT 2002.
-/

@[expose] public section

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

namespace CatCrypt.Crypto.Signatures

variable {Msg PK SK Sig : Type}

/-! ## SUF-CMA Adversary -/

/-- SUF-CMA adversary for a generic signature scheme: given the public key, an
    oracle program with signing queries that outputs a candidate forgery. The
    interface is that of `EUFCMAAdversary`; the games differ in the winning
    condition. -/
structure SUFCMAAdversary (Msg PK SK Sig : Type) : Type 1 where
  /-- The adversary's program on public key `pk`. -/
  run : PK → OracleProg Msg Sig (Msg × Sig)

/-- SUF-CMA game: the adversary wins if it produces a valid pair `(m*, σ*)`
    that is not among the logged signing queries and answers. -/
noncomputable def sufcmaGame [DecidableEq Msg] [DecidableEq Sig]
    (S : SigScheme Msg PK SK Sig) (A : SUFCMAAdversary Msg PK SK Sig) :
    SPComp Bool :=
  SPComp.bind S.keygen (fun ks =>
    SPComp.bind ((A.run ks.1).runLog (S.sign ks.2)) (fun out =>
      SPComp.pure (S.verify ks.1 out.1.1 out.1.2 && !out.2.contains out.1)))

/-- SUF-CMA advantage: probability that the adversary produces a valid forgery. -/
noncomputable def sufcmaAdvantage [DecidableEq Msg] [DecidableEq Sig]
    (S : SigScheme Msg PK SK Sig) (A : SUFCMAAdversary Msg PK SK Sig) :
    ℝ≥0∞ :=
  prTrue (sufcmaGame S A) Heap.empty

/-! ## Implication: SUF-CMA ⟹ EUF-CMA -/

/-- The EUF-CMA adversary running the same program as a SUF-CMA adversary. -/
def eufcma_of_sufcma (A : SUFCMAAdversary Msg PK SK Sig) :
    EUFCMAAdversary Msg PK SK Sig where
  run := A.run

/-- The SUF-CMA adversary running the same program as an EUF-CMA adversary. -/
def sufcma_of_eufcma (A : EUFCMAAdversary Msg PK SK Sig) :
    SUFCMAAdversary Msg PK SK Sig where
  run := A.run

/-- The EUF-CMA advantage of an adversary is at most the SUF-CMA advantage of
    the same program: a pair whose message is absent from the log is itself
    absent from the log. -/
theorem eufcma_le_sufcma [DecidableEq Msg] [DecidableEq Sig]
    (S : SigScheme Msg PK SK Sig) (A : EUFCMAAdversary Msg PK SK Sig) :
    eufcmaAdvantage S A ≤ sufcmaAdvantage S (sufcma_of_eufcma A) := by
  unfold eufcmaAdvantage sufcmaAdvantage eufcmaGame sufcmaGame sufcma_of_eufcma
  refine ForkingLemma.prTrue_bind_mono _ _ _ _ (fun ks _ => ?_)
  refine ForkingLemma.prTrue_bind_mono _ _ _ _ (fun out h => ?_)
  rw [ForkingLemma.prTrue_pure_bool, ForkingLemma.prTrue_pure_bool]
  obtain ⟨⟨m, σ⟩, log⟩ := out
  by_cases hmem : (m, σ) ∈ log
  · have hm : m ∈ log.map Prod.fst := List.mem_map.mpr ⟨(m, σ), hmem, rfl⟩
    simp_all
  · have hc : log.contains (m, σ) = false := by
      rw [Bool.eq_false_iff]
      simp_all
    cases S.verify ks.1 m σ
    · simp
    · rw [hc]
      split_ifs <;> simp_all

/-! ## Deterministic Schemes -/

/-- A signature scheme is deterministic if signing is a pure function. -/
def SigScheme.IsDeterministic (S : SigScheme Msg PK SK Sig) : Prop :=
  ∃ f : SK → Msg → Sig, ∀ sk m, S.sign sk m = SPComp.pure (f sk m)

/-- A signature scheme has unique valid signatures: for any message and key,
    at most one signature verifies. -/
def SigScheme.SignatureUnique (S : SigScheme Msg PK SK Sig) : Prop :=
  ∀ pk m σ₁ σ₂, S.verify pk m σ₁ = true → S.verify pk m σ₂ = true → σ₁ = σ₂

end CatCrypt.Crypto.Signatures
