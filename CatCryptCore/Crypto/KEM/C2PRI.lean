/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KEM.Combiner

/-!
# Ciphertext second-preimage resistance of a KEM in the random-oracle model

A KEM is ciphertext second-preimage resistant (C2PRI) when, on a key pair from key generation
`(pk, sk)` and an encapsulation `(k, c)`, no adversary finds a second encapsulation
`c' ≠ c` that decapsulates to `k`. The adversary receives the whole key pair, the key and the
encapsulation, and has access to the random oracle that encapsulation and decapsulation
query. This is the property of the component KEM that the X-Wing security proof against
classical adversaries in the random-oracle model uses (Barbosa, Connolly, Duarte, Kaiser,
Schwabe, Varner, Westerbaan, ePrint 2024/039): there the combiner hashes the X25519
ciphertext but not the ML-KEM ciphertext, so a decapsulation query that changes only the ML-KEM
ciphertext and keeps the ML-KEM key reproduces the challenge key.

`xwingRO G SM` is the X-Wing KEM over a Diffie-Hellman group `G` and a KEM `SM` in the
random-oracle model, with the combiner as the random oracle on the summand
`KM × P × P × P` of the oracle domain.

## Main definitions

* `C2PRIAdversary`, `c2priGame`, `c2priAdvantage`
* `xwingRO` — X-Wing with the combiner as random oracle
* `ignoreBitKEM`, `flipBitAdv` — a KEM whose decapsulation ignores its one-bit
  ciphertext, and the adversary that flips the bit

## Main results

* `c2priAdvantage_ignoreBitKEM` — `flipBitAdv` wins the C2PRI game against
  `ignoreBitKEM` with probability one
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KEM.C2PRI

open CatCrypt.Crypto CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.KEM.Combiner
open CatCrypt.Crypto.HPKE.DHKEM
open scoped ENNReal

variable {PK SK K C D H : Type} [DecidableEq D] [Fintype H] [Nonempty H]

variable (PK SK K C D H) in
/-- A C2PRI adversary with at most `qH` random-oracle queries: on the key pair, the key and
the encapsulation it outputs a second encapsulation. -/
structure C2PRIAdversary (qH : ℕ) : Type 1 where
  /-- The adversary on the public key, the secret key, the key and the encapsulation. -/
  run : PK → SK → K → C → OracleAdv D H C
  /-- The random-oracle query bound. -/
  isQueryBound : ∀ pk sk k c, (run pk sk k c).IsQueryBound qH

/-- The C2PRI experiment: generate keys, encapsulate against the empty table, run the
adversary from the reached table, and decapsulate its output from the table it leaves. The
experiment outputs `true` when the output differs from the challenge encapsulation and
decapsulates to the challenge key. -/
noncomputable def c2priGame [DecidableEq K] [DecidableEq C] (S : ROMScheme PK SK K C D H)
    {qH : ℕ} (A : C2PRIAdversary PK SK K C D H qH) : PMF Bool :=
  S.keygen.bind fun ks => (OracleAdv.run roOracle (S.encaps ks.1) emptyTable).bind fun x =>
    (OracleAdv.run roOracle (A.run ks.1 ks.2 x.1.1 x.1.2) x.2).bind fun y =>
      (OracleAdv.run roOracle (S.decaps ks.2 y.1) y.2).map fun z =>
        decide (y.1 ≠ x.1.2 ∧ z.1 = some x.1.1)

/-- The C2PRI advantage: the probability that the C2PRI experiment outputs `true`. -/
noncomputable def c2priAdvantage [DecidableEq K] [DecidableEq C] (S : ROMScheme PK SK K C D H)
    {qH : ℕ} (A : C2PRIAdversary PK SK K C D H qH) : ℝ≥0∞ :=
  c2priGame S A true

/-! ## X-Wing with the combiner as random oracle -/

section XWing

variable {Sc P KM CM DM : Type}

/-- X-Wing over the Diffie-Hellman group `G` and the KEM `SM`, with the combiner as the
random oracle on `inl`. Key generation samples the scalar `x` and runs `SM.keygen`;
encapsulation samples `y`, runs `SM.encaps` with its queries on `inr` and asks the oracle at
`(k_M, dh y X, pub y, X)`; decapsulation of `(Y, c_M)` runs `SM.decaps` and, unless it
rejects, asks the oracle at `(k_M, dh x Y, Y, pub x)`. The ciphertext `c_M` is not an oracle
input. -/
noncomputable def xwingRO [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc P)
    (SM : ROMScheme PK SK KM CM DM H) :
    ROMScheme (P × PK) (Sc × SK) H (P × CM) ((KM × P × P × P) ⊕ DM) H where
  keygen := (PMF.uniformFintype Sc).bind fun x =>
    SM.keygen.map fun ks => ((G.pub x, ks.1), (x, ks.2))
  encaps pk := .rand (PMF.uniformFintype Sc) fun y =>
    (mapQA Sum.inr id (SM.encaps pk.2)).bind fun e =>
      .query (.inl (e.1, G.dh y pk.1, G.pub y, pk.1)) fun h => .ret (h, (G.pub y, e.2))
  decaps sk c := (mapQA Sum.inr id (SM.decaps sk.2 c.2)).bind fun o =>
    match o with
    | none => .ret none
    | some k => .query (.inl (k, G.dh sk.1 c.1, c.1, G.pub sk.1)) fun h => .ret (some h)

end XWing

/-! ## A KEM that is not C2PRI -/

section Example

/-- A KEM with one-bit encapsulations whose decapsulation ignores the bit: every
encapsulation decapsulates to the key `()`. -/
noncomputable def ignoreBitKEM : ROMScheme Unit Unit Unit Bool Unit Unit where
  keygen := PMF.pure ((), ())
  encaps _ := .ret ((), false)
  decaps _ _ := .ret (some ())

/-- The adversary that outputs the challenge encapsulation with its bit flipped. -/
def flipBitAdv : C2PRIAdversary Unit Unit Unit Bool Unit Unit 0 where
  run _ _ _ c := .ret (!c)
  isQueryBound _ _ _ _ := trivial

/-- Against `ignoreBitKEM`, the bit-flipping adversary wins the C2PRI experiment with
probability one. -/
theorem c2priAdvantage_ignoreBitKEM : c2priAdvantage ignoreBitKEM flipBitAdv = 1 := by
  simp only [c2priAdvantage, c2priGame, ignoreBitKEM, flipBitAdv, OracleAdv.run_ret,
    PMF.pure_bind, PMF.pure_map]
  simp

end Example

end CatCrypt.Crypto.KEM.C2PRI
