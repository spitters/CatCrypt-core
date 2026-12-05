/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.IncrementalEncaps
public import CatCryptCore.Crypto.Messaging.MLKEMBraid

/-!
# Incremental ML-KEM as an incremental KEM of the ML-KEM Braid

The FIPS 203 KEM `KEM.FIPS203.fips203 (toScheme P) hpk` over the MLWE public-key encryption
scheme, with its oracles `G` and `J` read as fixed functions `g` and `j`, as an `IncrKEM` of
the ML-KEM Braid, split as in `MLKEM.IncrementalEncaps`.

* `IncrKEM.CorrectUpTo K δ` — `δ`-correctness of an incremental KEM: decapsulation of the two
  ciphertexts differs from the shared secret with probability at most `δ` over the coins.
* `MLKEMWire P Hash` — the wire values: header `(A, H(ek))`, encapsulation-key vector `t`,
  ciphertext components `u` and `v`.
* `mlkemDecapsFixed P hpk g j` — FIPS 203 decapsulation against the fixed functions `g`, `j`.
* `mlkemIncrKEM P hpk g j` — the incremental KEM.

## Main results

* `IncrKEM.correctUpTo_zero_of_correct` — perfect correctness is `δ`-correctness at `0`.
* `run_fips203_decaps_fixed` — `mlkemDecapsFixed` is the decapsulation of
  `fips203 (toScheme P) hpk` against `KEM.FIPS203.fixedRO2 g j`.
* `mlkemIncrKEM_splitLaw` — `mlkemIncrKEM` satisfies `IncrKEM.SplitLaw`.

## The model

* The oracles `G` and `J` are fixed functions; the parameters `P` of the MLWE scheme are
  arbitrary, and ML-KEM-768 is the instance at its parameter set.
* A wire value of the wrong constructor is read as an arbitrary value of the expected type.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob
open CatCrypt.Crypto.MLKEM
open CatCrypt.Crypto.MLKEM.IncrementalEncaps
open MLWE_PKE_Basic (PK CT)
open MLWE_PKE_Scheme (toScheme)
open scoped ENNReal

namespace IncrKEM

variable {KC EC DK ES SS W : Type} (K : IncrKEM KC EC DK ES SS W)

/-- `δ`-correctness of the full KEM: over the key-generation and encapsulation coins, the
decapsulation of the two ciphertexts differs from the shared secret with probability at
most `δ`. -/
def CorrectUpTo (δ : ℝ≥0∞) : Prop :=
  (K.kgCoins.bind fun rk => K.encCoins.map fun r => (rk, r)).toOuterMeasure
      {x | K.decaps (K.keyGen x.1).1 (K.encaps (K.keyGen x.1).2.1 (K.keyGen x.1).2.2 x.2).1
          (K.encaps (K.keyGen x.1).2.1 (K.keyGen x.1).2.2 x.2).2.1 ≠
        (K.encaps (K.keyGen x.1).2.1 (K.keyGen x.1).2.2 x.2).2.2} ≤ δ

/-- Perfect correctness is `δ`-correctness at `δ = 0`. -/
theorem correctUpTo_zero_of_correct (hc : K.Correct) : K.CorrectUpTo 0 := by
  unfold CorrectUpTo; simp_all [Correct]

end IncrKEM

/-- The wire values of incremental ML-KEM over `toScheme P`: the header `(A, H(ek))`, the
encapsulation-key vector `t`, and the two ciphertext components `u` and `v`. -/
inductive MLKEMWire (P : MLWE_PKE_Scheme.Params) (Hash : Type)
  /-- The header: the matrix and the public-key hash. -/
  | hdr (A : P.Mat) (h : Hash)
  /-- The encapsulation-key vector. -/
  | vec (t : P.Vec)
  /-- The first ciphertext component. -/
  | ct1 (u : P.Vec)
  /-- The second ciphertext component. -/
  | ct2 (v : P.R)

namespace MLKEMWire

variable {P : MLWE_PKE_Scheme.Params} {Hash : Type} [Nonempty Hash]

/-- The header read from a wire value; an arbitrary header on the other constructors. -/
noncomputable def toHdr : MLKEMWire P Hash → P.Mat × Hash
  | .hdr A h => (A, h)
  | _ => Classical.arbitrary _

/-- The vector read from a wire value (`vec` or `ct1`); an arbitrary vector otherwise. -/
noncomputable def toVec : MLKEMWire P Hash → P.Vec
  | .vec t => t
  | .ct1 u => u
  | _ => Classical.arbitrary _

/-- The ring element read from a wire value (`ct2`); an arbitrary element otherwise. -/
noncomputable def toRing : MLKEMWire P Hash → P.R
  | .ct2 v => v
  | _ => Classical.arbitrary _

end MLKEMWire

variable (P : MLWE_PKE_Scheme.Params) {Hash Z SS : Type} [Nonempty Hash] [Fintype Z]
  [Nonempty Z]

/-- FIPS 203 decapsulation (Algorithm 18) of `c` under the key `(s, pk, z)` against fixed
oracle functions `g` and `j`: decrypt `c` to `m'`, return `(g (m', hpk pk)).1` when
re-encryption under `(g (m', hpk pk)).2` gives `c`, and `j (z, c)` otherwise. -/
noncomputable def mlkemDecapsFixed (hpk : PK P.toBasic → Hash) (g : P.PT × Hash → SS × P.Seed)
    (j : Z × CT P.toBasic → SS) (dk : P.Vec × PK P.toBasic × Z) (c : CT P.toBasic) : SS :=
  match (toScheme P).dec dk.1 c with
  | none => j (dk.2.2, c)
  | some m =>
    if (toScheme P).enc dk.2.1 m (g (m, hpk dk.2.1)).2 = c then (g (m, hpk dk.2.1)).1
    else j (dk.2.2, c)

omit [Nonempty Hash] in
/-- `mlkemDecapsFixed` is the decapsulation of `fips203 (toScheme P) hpk` against the fixed
oracle functions `g` and `j`. -/
theorem run_fips203_decaps_fixed [Nonempty SS] (hpk : PK P.toBasic → Hash)
    (g : P.PT × Hash → SS × P.Seed) (j : Z × CT P.toBasic → SS)
    (dk : P.Vec × PK P.toBasic × Z) (c : CT P.toBasic) :
    OracleAdv.run (KEM.FIPS203.fixedRO2 g j)
        ((KEM.FIPS203.fips203 (toScheme P) hpk).decaps dk c) () =
      PMF.pure (some (mlkemDecapsFixed P hpk g j dk c), ()) := by
  simp only [KEM.FIPS203.fips203, mlkemDecapsFixed]
  rcases (toScheme P).dec dk.1 c with _ | m
  · simp [OracleAdv.run_bind, OracleAdv.run_query, KEM.FIPS203.jQ,
      KEM.FIPS203.fixedRO2, PMF.pure_bind]
  · by_cases he : (toScheme P).enc dk.2.1 m (g (m, hpk dk.2.1)).2 = c
    · simp [he, OracleAdv.run_bind, PMF.pure_bind]
    · simp [he, OracleAdv.run_bind, OracleAdv.run_query, KEM.FIPS203.jQ,
        KEM.FIPS203.fixedRO2, PMF.pure_bind]

/-- Incremental ML-KEM over `toScheme P` with public-key hash `hpk` and fixed oracle functions
`g` (FIPS 203's `G`) and `j` (its rejection hash `J`). Key generation draws the matrix, the
key-noise seed and the rejection seed `z`; encapsulation draws the message `m`; `encaps1` and
`encaps2` are those of `IncrementalEncaps`, `encaps` is `encapsInternal`, and `decaps` is
`mlkemDecapsFixed`. -/
noncomputable def mlkemIncrKEM (hpk : PK P.toBasic → Hash) (g : P.PT × Hash → SS × P.Seed)
    (j : Z × CT P.toBasic → SS) :
    IncrKEM ((P.Mat × P.KeySeed) × Z) P.PT (P.Vec × PK P.toBasic × Z) (P.Seed × P.PT) SS
      (MLKEMWire P Hash) where
  kgCoins := PMF.uniformFintype _
  encCoins := PMF.uniformFintype _
  keyGen rk :=
    ((P.sampleKey rk.1.2).1,
      (rk.1.1, P.vec_add (P.mat_vec_mul rk.1.1 (P.sampleKey rk.1.2).1) (P.sampleKey rk.1.2).2),
      rk.2)
    |> fun dk => (dk, .hdr dk.2.1.1 (hpk dk.2.1), .vec dk.2.1.2)
  encaps hdr ekv m :=
    (.ct1 (encapsInternal P g hdr.toHdr ekv.toVec m).2.1,
      .ct2 (encapsInternal P g hdr.toHdr ekv.toVec m).2.2,
      (encapsInternal P g hdr.toHdr ekv.toVec m).1)
  encaps1 hdr m :=
    (.ct1 (encaps1 P g hdr.toHdr m).1, (encaps1 P g hdr.toHdr m).2.1,
      (encaps1 P g hdr.toHdr m).2.2)
  encaps2 st ekv := .ct2 (encaps2 P st ekv.toVec)
  decaps dk w1 w2 := mlkemDecapsFixed P hpk g j dk (w1.toVec, w2.toRing)

/-- The split law of `mlkemIncrKEM`, from `encapsInternal_split`. -/
theorem mlkemIncrKEM_splitLaw (hpk : PK P.toBasic → Hash) (g : P.PT × Hash → SS × P.Seed)
    (j : Z × CT P.toBasic → SS) : (mlkemIncrKEM P hpk g j).SplitLaw := by
  intro hdr ekv m
  simp only [mlkemIncrKEM, encapsInternal_split]

end CatCrypt.Crypto.Messaging
