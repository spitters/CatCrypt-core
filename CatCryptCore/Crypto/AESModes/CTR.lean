/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AESModes.Dependencies
public import CatCryptCore.Crypto.Constructions.CTRINDCPA
public import CatCryptCore.Crypto.ROMReduction
public import CatCryptCore.Relational.Rules
public import CatCryptCore.Tactics.Triangle
public import CatCryptCore.Tactics.VC

/-!
# AES-CTR Mode (SP 800-38A, Section 6.5)

Counter mode encryption with the block cipher `blockEncrypt`: the ciphertext blocks are
`pᵢ ⊕ E_K(nonceToBlock (incrNonce^[i] IV))`.

## Multi-query IND-CPA

The security game is the CTR$ real-or-random game of `Constructions.CTRINDCPA`: the key
is sampled by the challenger, the adversary asks at most `q` adaptive encryption queries
of at most `ℓ` blocks (a bound in its type), and each query samples a uniform IV. The
advantage `CTR_CPA_Advantage A` is at most the PRF advantage of `blockEncrypt` against the
explicit reduction `ctrPrfReduction A` plus the counter-overlap term
`ℓ² · q(q-1)/2 / |Nonce|` (`ctr_cpa_le_prf`), and at most the PRP advantage plus the
switching term for `qℓ` queries on top (`ctr_cpa_le_prp`). Both require that the counter
blocks of one IV are distinct at positions below `ℓ` and that each counter block
determines the IV; these are properties of `incrNonce` and `nonceToBlock`.

## Single-block games

`ctr_real pt` and `ctr_ideal` are the one-block, one-query games, with the PRF switch
`ctr_hop1_le` and the one-time-pad step `ctr_hop2_zero`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AESModes.CTR

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.AESModes
open CatCrypt.Crypto.ROMReduction
open CatCrypt.Relational
open scoped ENNReal

variable {W : Type} [deps : AESModesDependencies W]

/-- CTR mode: encrypt a single block.
    ct = pt ⊕ E_K(nonce). -/
def ctrEncryptBlock (key : deps.Key) (nonce : deps.Nonce)
    (pt : deps.Block) : deps.Block :=
  deps.blockXor pt (deps.blockEncrypt key (deps.nonceToBlock nonce))

/-- CTR mode: encrypt multiple blocks with incrementing nonce. -/
def ctrEncrypt (key : deps.Key) (nonce : deps.Nonce)
    (pts : List deps.Block) : List deps.Block :=
  (pts.zipIdx).map fun ⟨pt, i⟩ =>
    ctrEncryptBlock key (Nat.iterate deps.incrNonce i nonce) pt

/-- CTR mode: decrypt = encrypt (XOR is self-inverse). -/
theorem ctr_decrypt_eq_encrypt (key : deps.Key) (nonce : deps.Nonce)
    (pt : deps.Block) :
    ctrEncryptBlock key nonce (ctrEncryptBlock key nonce pt) = pt := by
  unfold ctrEncryptBlock
  exact deps.blockXor_cancel pt (deps.blockEncrypt key (deps.nonceToBlock nonce))

/-- CTR real game: encrypt with AES-CTR. -/
noncomputable def ctr_real (pt : deps.Block) : SPComp deps.Block := do
  let key ← SPComp.sample deps.Key
  let nonce ← SPComp.sample deps.Nonce
  pure (ctrEncryptBlock key nonce pt)

/-- CTR ideal game: random ciphertext. -/
noncomputable def ctr_ideal : SPComp deps.Block :=
  SPComp.sample deps.Block

/-- CTR real game is pure. -/
theorem ctr_real_isPure (pt : deps.Block) : SPComp.IsPure (ctr_real (W := W) pt) := by
  ssprove_ispure [ctr_real]

/-- CTR ideal game is pure. -/
theorem ctr_ideal_isPure : SPComp.IsPure (ctr_ideal (W := W)) :=
  SPComp.sample_isPure _

/-! ## Single-block hops

* **Hop 1 (PRF switch)** — replace the keystream `E_key(nonce)` by a uniformly random
  block; the gap is the advantage of `r ↦ A(pt ⊕ r)` in the single-block game
  `BlockPRF_Advantage` (`advantage_factorization`).
* **Hop 2 (one-time pad, perfect)** — for a uniform keystream `r`, `pt ⊕ r` is uniform
  (`AdvantageA_zero_of_sample_bijection`). -/

/-- Block-function PRF real game: sample key and nonce, output `E_key(nonce)`. -/
noncomputable def blockPrfReal : SPComp deps.Block := do
  let key ← SPComp.sample deps.Key
  let nonce ← SPComp.sample deps.Nonce
  SPComp.pure (deps.blockEncrypt key (deps.nonceToBlock nonce))

/-- Block-function PRF ideal game: a uniformly random block (random function). -/
noncomputable def blockPrfIdeal : SPComp deps.Block :=
  SPComp.sample deps.Block

/-- Advantage of distinguishing `E_key(nonceToBlock nonce)` under a uniform key and nonce
from a uniformly random block (one evaluation at a uniform input). -/
noncomputable def BlockPRF_Advantage (A : deps.Block → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (blockPrfReal (W := W)) (blockPrfIdeal (W := W)) A

/-- CTR hybrid game: one-time pad `pt ⊕ r` against a uniformly random
    keystream block `r`. Sits between `ctr_real` and `ctr_ideal`. -/
noncomputable def ctr_hybrid (pt : deps.Block) : SPComp deps.Block :=
  SPComp.bind (SPComp.sample deps.Block) (fun r => SPComp.pure (deps.blockXor pt r))

/-- The one-time-pad bijection `r ↦ pt ⊕ r` on blocks (an involution). -/
def blockXorEquiv (pt : deps.Block) : deps.Block ≃ deps.Block where
  toFun := deps.blockXor pt
  invFun := deps.blockXor pt
  left_inv := deps.blockXor_cancel_left pt
  right_inv := deps.blockXor_cancel_left pt

/-- `ctr_real pt` factors as the block-PRF real game post-composed with the
    one-time pad `r ↦ pt ⊕ r`. -/
theorem ctr_real_eq (pt : deps.Block) :
    ctr_real (W := W) pt =
    SPComp.bind (blockPrfReal (W := W)) (fun r => SPComp.pure (deps.blockXor pt r)) := by
  simp only [ctr_real, ctrEncryptBlock, blockPrfReal, SPComp.bind_assoc,
    SPComp.pure_bind, SPComp.monad_bind_eq, SPComp.monad_pure_eq]

/-- **Hop 1 (PRF switch)**: `AdvantageA(ctr_real, ctr_hybrid)` is at most the
    single-block advantage of the distinguisher `r ↦ A (pt ⊕ r)`. -/
theorem ctr_hop1_le (pt : deps.Block) (A : deps.Block → SPComp Bool) :
    AdvantageA (ctr_real (W := W) pt) (ctr_hybrid (W := W) pt) A ≤
      BlockPRF_Advantage (W := W) (fun r => A (deps.blockXor pt r)) := by
  rw [ctr_real_eq pt,
    show ctr_hybrid (W := W) pt
      = SPComp.bind (blockPrfIdeal (W := W)) (fun r => SPComp.pure (deps.blockXor pt r))
      from rfl,
    advantage_factorization (fun r => SPComp.pure (deps.blockXor pt r))]
  have hfun : (fun r => SPComp.bind (SPComp.pure (deps.blockXor pt r)) A)
      = (fun r => A (deps.blockXor pt r)) := by
    simp_all
  rw [hfun]
  bound

/-- **Hop 2 (one-time pad, perfect)**: `AdvantageA(ctr_hybrid, ctr_ideal) = 0`.
    `pt ⊕ r` for uniform `r` is uniform, so the hybrid equals the ideal game. -/
theorem ctr_hop2_zero (pt : deps.Block) (A : deps.Block → SPComp Bool) :
    AdvantageA (ctr_hybrid (W := W) pt) (ctr_ideal (W := W)) A = 0 := by
  have h := AdvantageA_zero_of_sample_bijection
    (blockXorEquiv (W := W) pt) (id : deps.Block → deps.Block) A
  simpa [ctr_hybrid, ctr_ideal, blockXorEquiv, SPComp.bind_pure] using h

/-! ## Multi-query IND-CPA -/

open CatCrypt.Crypto.Constructions.ECBCPRF (Msg)
open CatCrypt.Crypto.PRPPRF (PRF_q_Advantage PRP_q_Advantage)
open CatCrypt.Crypto.Constructions.CTRINDCPA

variable {ℓ : ℕ}

/-- The `i`-th CTR counter block from the IV `s`: `nonceToBlock (incrNonce^[i] s)`. -/
def ctrCounter (s : deps.Nonce) (i : ℕ) : deps.Block :=
  deps.nonceToBlock (deps.incrNonce^[i] s)

theorem zipIdx_map_ctrEncryptBlock (key : deps.Key) (nonce : deps.Nonce) (n : ℕ)
    (pts : List deps.Block) :
    (pts.zipIdx n).map (fun ⟨pt, i⟩ => ctrEncryptBlock key (Nat.iterate deps.incrNonce i nonce) pt) =
      AEAD.NonceBased.keystreamXor (fun i => deps.blockEncrypt key (ctrCounter nonce i)) n pts := by
  induction pts generalizing n with
  | nil => rfl
  | cons pt pts ih =>
    simp only [List.zipIdx_cons, List.map_cons, ih]
    rfl

/-- AES-CTR encryption is the keystream XOR with the counter blocks `ctrCounter nonce i`. -/
theorem ctrEncrypt_eq_keystreamXor (key : deps.Key) (nonce : deps.Nonce)
    (pts : List deps.Block) :
    ctrEncrypt key nonce pts =
      AEAD.NonceBased.keystreamXor (fun i => deps.blockEncrypt key (ctrCounter nonce i)) 0 pts :=
  zipIdx_map_ctrEncryptBlock key nonce 0 pts

/-- CTR IND-CPA advantage: the CTR$ real-or-random advantage of an adversary asking
adaptive encryption queries of at most `ℓ` blocks, with the key sampled by the challenger
and a uniform IV per query. -/
noncomputable def CTR_CPA_Advantage
    (A : OracleAdv (Msg deps.Block ℓ) (deps.Nonce × List deps.Block) Bool) : ℝ≥0∞ :=
  CTR_ROR_Advantage deps.blockEncrypt (ctrCounter (W := W)) A

/-- **Reduction** from CTR IND-CPA to the PRF (or PRP) games of `blockEncrypt`: run `A`
once, answer each encryption query by sampling the IV and querying the oracle at the
counter blocks (at most `ℓ` queries each), and output the output of `A`. -/
noncomputable def ctrPrfReduction
    (A : OracleAdv (Msg deps.Block ℓ) (deps.Nonce × List deps.Block) Bool) :
    OracleAdv deps.Block deps.Block Bool :=
  ctrRorAdv (ctrCounter (W := W)) A

/-- **AES-CTR multi-query IND-CPA over a PRF** (Bellare–Desai–Jokipii–Rogaway). If the
counter blocks of one IV are distinct at positions below `ℓ` and each counter block
determines the IV, then for every adversary asking at most `q` encryption queries of at
most `ℓ` blocks, the advantage is at most the PRF advantage of `blockEncrypt` against
`ctrPrfReduction A`, which asks at most `qℓ` queries, plus `ℓ² · q(q-1)/2 / |Nonce|`.

Fidelity: SP 800-38A Section 6.5 with a uniform initial counter per message. -/
theorem ctr_cpa_le_prf
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctrCounter (W := W) s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctrCounter (W := W) s i = ctrCounter s j → i = j)
    (A : OracleAdv (Msg deps.Block ℓ) (deps.Nonce × List deps.Block) Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    CTR_CPA_Advantage A ≤ PRF_q_Advantage deps.blockEncrypt (ctrPrfReduction A) +
      ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card deps.Nonce :=
  ctr_ror_bound _ _ hinj hdist A q hA

/-- **AES-CTR multi-query IND-CPA over a PRP**: `ctr_cpa_le_prf` with the PRP advantage of
`blockEncrypt` against `ctrPrfReduction A` and the switching term for `qℓ` queries. -/
theorem ctr_cpa_le_prp
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctrCounter (W := W) s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctrCounter (W := W) s i = ctrCounter s j → i = j)
    (A : OracleAdv (Msg deps.Block ℓ) (deps.Nonce × List deps.Block) Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    CTR_CPA_Advantage A ≤ PRP_q_Advantage deps.blockEncrypt (ctrPrfReduction A) +
      ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card deps.Block +
      ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card deps.Nonce :=
  ctr_ror_bound_prp _ _ hinj hdist A q hA

/-! ### Message lists chosen in advance -/

variable (W ℓ) in
/-- The counter blocks of `incrNonce` and `nonceToBlock` below position `ℓ`: those of one
IV are distinct, and each determines the IV. A property of the construction, used by the
CTR bounds. -/
class CtrCounterWellFormed : Prop where
  /-- The `j`-th counter block determines the IV. -/
  inj : ∀ j < ℓ, Function.Injective fun s => ctrCounter (W := W) s j
  /-- The counter blocks of one IV are distinct. -/
  dist : ∀ s i j, i < ℓ → j < ℓ → ctrCounter (W := W) s i = ctrCounter s j → i = j

/-- The bound of `ctr_list_le_prf` for the message list `ms` and the distinguisher `Dist`:
the PRF advantage of `blockEncrypt` against `ctrPrfReduction (queryListAdv ms Dist)` plus
`ℓ² · |ms|(|ms|-1)/2 / |Nonce|`. -/
noncomputable def ctrListBound (ms : List (Msg deps.Block ℓ))
    (Dist : List (deps.Nonce × List deps.Block) → SPComp Bool) : ℝ≥0∞ :=
  PRF_q_Advantage deps.blockEncrypt
      (ctrPrfReduction (Constructions.QueryList.queryListAdv ms Dist)) +
    ((ℓ * ℓ * (ms.length * (ms.length - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card deps.Nonce

/-- **AES-CTR on a message list.** For messages `ms` fixed in advance and every
distinguisher `Dist` of the ciphertext list, the advantage between the CTR$ encryptions
under a uniform key and uniform ciphertexts is at most `ctrListBound ms Dist`. -/
theorem ctr_list_le_prf [CtrCounterWellFormed W ℓ] (ms : List (Msg deps.Block ℓ))
    (Dist : List (deps.Nonce × List deps.Block) → SPComp Bool) :
    AdvantageA (ctrListReal deps.blockEncrypt (ctrCounter (W := W)) ms) (ctrListRand ms) Dist ≤
      ctrListBound ms Dist :=
  ctr_list_bound _ _ CtrCounterWellFormed.inj CtrCounterWellFormed.dist ms Dist

end CatCrypt.Crypto.AESModes.CTR
