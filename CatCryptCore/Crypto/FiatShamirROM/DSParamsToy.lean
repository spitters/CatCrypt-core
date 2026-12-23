/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.DuplexSpongeNIZK

/-!
# A parameter set of the duplex-sponge transform

The Σ-protocol `byteSigma` has the type `Unit` for statements, witnesses, commitments,
responses and randomness, and one byte as challenge; its relation holds everywhere and its
verifier accepts every transcript. Its duplex-sponge parameters `byteDSParams` squeeze one
byte and decode it as the challenge, so the decoding of uniform bytes is uniform.

The module also gives a prefix-free byte encoding of every countable type: the unary code
`0^k ‖ 1` of an injection into `ℕ`.

## Main definitions

* `unaryBytes`, `countableEnc` — the unary code of a natural number, and the prefix-free
  encoding of a countable type through an injection into `ℕ`
* `zeroSessionId` — the session identifier of 32 zero bytes
* `byteSigma` — the Σ-protocol over `Unit` with one-byte challenges
* `byteDSParams` — its duplex-sponge parameters with rate `0` and one squeezed byte

## Main results

* `prefixFree_unaryBytes`, `prefixFree_countableEnc` — both encodings are prefix-free
* `byteSigma_specialSound` — special soundness of `byteSigma`
* `byteDSParams_decB`, `byteDSParams_minorant` — the decoding of `byteDSParams` is the
  identity, so its distribution on uniform bytes has the minorant `(1 − 0)·uniform`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Crypto.FiatShamirROM.DuplexSponge
open scoped ENNReal

/-! ### Prefix-free encodings of countable types -/

/-- The unary code of `k`: `k` zero bytes followed by the byte `1`. -/
def unaryBytes (k : ℕ) : Bytes := List.replicate k 0 ++ [1]

theorem prefixFree_unaryBytes : PrefixFree unaryBytes := by
  intro a b h
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · have h2 := congrArg (fun l => l[a]?) (List.prefix_iff_eq_take.mp h)
    simp [unaryBytes, List.getElem?_append, hab] at h2
  · rfl
  · have := h.length_le
    simp [unaryBytes] at this
    omega

/-- The prefix-free encoding of a countable type: the unary code of a chosen injection
into `ℕ`. -/
noncomputable def countableEnc (α : Type*) [Countable α] (a : α) : Bytes :=
  unaryBytes (Classical.choose (Countable.exists_injective_nat α) a)

theorem prefixFree_countableEnc (α : Type*) [Countable α] : PrefixFree (countableEnc α) :=
  fun _ _ h => Classical.choose_spec (Countable.exists_injective_nat α)
    (prefixFree_unaryBytes _ _ h)

/-- The session identifier of 32 zero bytes. -/
def zeroSessionId : SessionId := ⟨List.replicate 32 0, by simp⟩

/-! ### The Σ-protocol with one-byte challenges -/

/-- The Σ-protocol whose statements, witnesses, commitments, responses and randomness are
`Unit` and whose challenges are one byte; the relation holds everywhere and the verifier
accepts every transcript. -/
noncomputable abbrev byteSigma : Sigma where
  Stmt := Unit
  Wit := Unit
  Com := Unit
  Ch := Fin 1 → UInt8
  Resp := Unit
  Rand := Unit
  SimRand := Unit
  rel _ _ := True
  gen := PMF.pure ((), ())
  commit _ _ _ := ()
  respond _ _ _ _ := ()
  verify _ _ _ _ := true
  simulate _ _ _ := ((), ())
  extract _ _ _ _ _ _ := ()

theorem byteSigma_specialSound : byteSigma.SpecialSound := by
  grind [Sigma.SpecialSound]

/-- The duplex-sponge parameters of `byteSigma`: rate `0`, one squeezed byte, the empty
encodings of statements and commitments, and the first byte as challenge. -/
abbrev byteDSParams : DSParams byteSigma where
  R := 0
  L := 1
  encX _ := []
  encA _ := []
  dec bs _ := bs.headD 0

theorem prefixFree_byteDSParams_encX : PrefixFree byteDSParams.encX := fun _ _ _ => rfl

theorem prefixFree_byteDSParams_encA : PrefixFree byteDSParams.encA := fun _ _ _ => rfl

/-- The decoding of one byte of `byteDSParams` is the identity. -/
theorem byteDSParams_decB : byteDSParams.decB = id := by
  funext b i
  simp [DSParams.decB, Fin.fin_one_eq_zero i]

/-- The decoding of uniform bytes of `byteDSParams` has the minorant `(1 − 0)·uniform`. -/
theorem byteDSParams_minorant (c : byteSigma.Ch) :
    (1 - 0) * PMF.uniformFintype byteSigma.Ch c ≤
      (PMF.uniformFintype (Fin byteDSParams.L → UInt8)).map byteDSParams.decB c := by
  rw [byteDSParams_decB, PMF.map_id]
  simp

end CatCrypt.Crypto.FiatShamirROM
