/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SigmaProtocol.SurfaceDeps
public import CatCryptCore.Crypto.FiatShamirROM.DSParamsToy

/-!
# A witness of knowledge soundness of the duplex-sponge proofs of the extracted protocol

`extSigma_dsKsExtractProb_ge` bounds the probability of the forking extractor from below for
the duplex-sponge transform of the Σ-protocol `extSigma` of the extracted functions. The
theorem here applies it to ristretto255 with the encodings `ristrettoEncoding`, no scalars
and no equations, the generator of the empty well-formed instance, and the adversary that
makes no query.

The parameters `ristrettoDSParams` squeeze 32 bytes. Statements are encoded by the unary
code of an injection into `ℕ`, which is prefix-free; commitments, functions on `Fin 0`, by
the empty string. The challenge decoder inverts an injection `scalarBytes` of the scalars
into 32 bytes, so each scalar has probability at least `256^(-32)` on uniform bytes; since
`256^32 ≤ 16·ℓ`, the decoding has the minorant `(1 − β)·uniform` at `β = 1 − 1/16`. The
remainder `(qH + 1)·β + 1/|Scalar|` is `15/16 + 1/ℓ < 1`.

## Main definitions

* `emptyStmt`, `dsEmptyGen` — the well-formed instance without elements and equations, and
  the generator of that instance
* `scalarBytes` — an injection of the ristretto255 scalars into 32 bytes
* `ristrettoDSParams` — the duplex-sponge parameters of `extSigma` at that generator
* `dsEmptyKSAdversary` — the query-free knowledge-soundness adversary

## Main results

* `ristrettoDSParams_minorant` — the minorant `(1 − (1 − 1/16))·uniform` of the decoding
* `extSigma_dsKsExtractProb_ge_witness` — `extSigma_dsKsExtractProb_ge` at
  `ristrettoDSParams` with the remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SigmaProtocol.SurfaceDeps

open CatCrypt.Examples CatCrypt.Crypto.FiatShamirROM CatCrypt.Crypto.FiatShamirROM.DuplexSponge
open CatCrypt.Crypto.Ristretto255
open scoped ENNReal

theorem countable_extStmt (n m : ℕ) : Countable (ExtStmt ristrettoEncoding n m) := by
  have : ∀ (α : Type) [Countable α], Countable (Array α) := fun _ _ =>
    Function.Injective.countable (f := Array.toList) fun _ _ h => Array.ext' h
  infer_instance

theorem wellFormed_empty : WellFormed ristrettoEncoding 0 0 (#[], #[], #[], 0) :=
  ⟨rfl, rfl, fun i => i.elim0⟩

/-- The well-formed extracted instance without elements, equations and scalars. -/
def emptyStmt : ExtStmt ristrettoEncoding 0 0 := ⟨(#[], #[], #[], 0), wellFormed_empty⟩

/-- The generator of `emptyStmt` with the empty witness. -/
noncomputable def dsEmptyGen :
    PMF (ExtStmt ristrettoEncoding 0 0 × (Fin 0 → RistrettoParam.Scalar)) :=
  PMF.pure (emptyStmt, Fin.elim0)

theorem card_uint8 : Fintype.card UInt8 = 256 := by
  rw [Fintype.card_congr ⟨UInt8.toFin, UInt8.ofFin, fun _ => rfl, fun _ => rfl⟩]
  simp

theorem card_ristrettoScalar : Fintype.card RistrettoParam.Scalar = curve25519_l := ZMod.card _

theorem card_ristrettoScalar_le :
    Fintype.card RistrettoParam.Scalar ≤ Fintype.card (Fin 32 → UInt8) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_uint8, card_ristrettoScalar]
  exact curve25519_l_lt.le

/-- An injection of the ristretto255 scalars into 32 bytes. -/
noncomputable def scalarBytes : RistrettoParam.Scalar ↪ (Fin 32 → UInt8) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le card_ristrettoScalar_le)

/-- The duplex-sponge parameters of `extSigma` at `dsEmptyGen`: rate `32`, 32 squeezed bytes,
the encoding `countableEnc` of statements, the empty encoding of commitments, and the
inverse of `scalarBytes` on the first 32 bytes as challenge decoder. -/
noncomputable abbrev ristrettoDSParams : DSParams (extSigma ristrettoEncoding 0 0 dsEmptyGen) where
  R := 32
  L := 32
  encX := @countableEnc _ (countable_extStmt 0 0)
  encA _ := []
  dec bs := Function.invFun scalarBytes fun i : Fin 32 => bs.getD i 0

theorem prefixFree_ristrettoDSParams_encX : PrefixFree ristrettoDSParams.encX :=
  @prefixFree_countableEnc _ (countable_extStmt 0 0)

theorem prefixFree_ristrettoDSParams_encA : PrefixFree ristrettoDSParams.encA :=
  fun _ _ _ => funext fun i => i.elim0

theorem ristrettoDSParams_decB (c : RistrettoParam.Scalar) :
    ristrettoDSParams.decB (scalarBytes c) = c := by
  have h : (fun i : Fin 32 => (List.ofFn (scalarBytes c)).getD i 0) = scalarBytes c := by
    funext i
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  simp only [DSParams.decB, ristrettoDSParams, h]
  exact Function.leftInverse_invFun scalarBytes.injective c

/-- The decoding of uniform bytes of `ristrettoDSParams` has the minorant
`(1 − (1 − 1/16))·uniform`. -/
theorem ristrettoDSParams_minorant (c : RistrettoParam.Scalar) :
    (1 - (1 - 1 / 16)) * PMF.uniformFintype RistrettoParam.Scalar c ≤
      (PMF.uniformFintype (Fin ristrettoDSParams.L → UInt8)).map ristrettoDSParams.decB c := by
  have key : ∀ {α β : Type} (f : α → β) (p : PMF α) (a : α), p a ≤ p.map f (f a) :=
    fun f p a => by
      rw [PMF.map_apply]
      exact le_trans (by simp) (le_tsum _ a)
  have hν := key ristrettoDSParams.decB (PMF.uniformFintype (Fin 32 → UInt8)) (scalarBytes c)
  rw [ristrettoDSParams_decB] at hν
  refine le_trans ?_ hν
  rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (by simp), one_div,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), card_ristrettoScalar,
    Fintype.card_fun, Fintype.card_fin, card_uint8]
  refine ENNReal.inv_le_inv.mpr ?_
  have h : 256 ^ 32 ≤ 16 * curve25519_l := by
    unfold curve25519_l
    norm_num
  exact_mod_cast h

/-- The knowledge-soundness adversary against `extSigma` at `dsEmptyGen` that outputs the
session identifier `zeroSessionId`, the statement `emptyStmt` and the empty proof without a
query. -/
noncomputable def dsEmptyKSAdversary :
    KSAdversary (extSigma ristrettoEncoding 0 0 dsEmptyGen) SessionId 0 where
  run := .ret (zeroSessionId, emptyStmt, (Fin.elim0, Fin.elim0))
  isQueryBound := trivial

/-- `extSigma_dsKsExtractProb_ge` at ristretto255, no scalars and equations, `dsEmptyGen`,
`ristrettoDSParams`, `β = 1 − 1/16` and the query-free adversary `dsEmptyKSAdversary`, with
the remainder `(qH + 1)·β + 1/|Scalar|` below `1`. -/
theorem extSigma_dsKsExtractProb_ge_witness :
    (dsKsAdvantage ristrettoDSParams dsEmptyKSAdversary - ((0 + 1 : ℕ) : ℝ≥0∞) * (1 - 1 / 16)) *
        ((dsKsAdvantage ristrettoDSParams dsEmptyKSAdversary -
              ((0 + 1 : ℕ) : ℝ≥0∞) * (1 - 1 / 16)) / ((0 + 1 : ℕ) : ℝ≥0∞) -
          1 / Fintype.card RistrettoParam.Scalar) ≤
      ksExtractProb dsEmptyKSAdversary ∧
    ((0 + 1 : ℕ) : ℝ≥0∞) * (1 - 1 / 16) + 1 / Fintype.card RistrettoParam.Scalar < 1 := by
  refine ⟨extSigma_dsKsExtractProb_ge ristrettoDSParams prefixFree_ristrettoDSParams_encX
    prefixFree_ristrettoDSParams_encA ristrettoDSParams_minorant dsEmptyKSAdversary, ?_⟩
  have h16 : 1 / (Fintype.card RistrettoParam.Scalar : ℝ≥0∞) < 1 / 16 := by
    rw [card_ristrettoScalar, one_div, one_div]
    refine ENNReal.inv_lt_inv.mpr ?_
    have h : (16 : ℕ) < curve25519_l := by
      unfold curve25519_l
      norm_num
    exact_mod_cast h
  rw [zero_add, Nat.cast_one, one_mul]
  calc _ < (1 - 1 / 16) + 1 / 16 := ENNReal.add_lt_add_left (by simp) h16
    _ = 1 := tsub_add_cancel_of_le (by simp)

end CatCrypt.Crypto.SigmaProtocol.SurfaceDeps
