/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FDH.ROMGame
public import Mathlib.Tactic.NormNum.Prime

/-!
# Witness of the EUF-CMA bounds of FDH and PFDH in the random-oracle model

`FDHROM.eufcmaAdvantage_le` and `PFDHROM.eufcmaAdvantage_le` at the RSA permutation
`rsaTrapdoorPerm 65537 257` with the exponent pair `(3, 43691)`, messages `BitVec 128`
and, for PFDH, salts `Bool`. The moduli are small: primality of `65537` and `257` is
checked by `norm_num`, and a modulus of cryptographic size is not proved prime here. The
adversaries ask one hash query and one signing query and output the signature of the
signed message as a forgery on another message. The bounds have no additive term; their
factor `qH + qS + 1 = 3` keeps the bound below `1` whenever the one-wayness advantage of
the reduction is below `1/3`.

## Main definitions

* `rsaTdp` — RSA on `ZMod (65537 * 257)` with `e = 3`, `d = 43691`
* `rsaAdv`, `PFDHROM.rsaPAdv` — the adversaries against FDH and PFDH

## Main results

* `eufcmaAdvantage_le_witness` — `FDHROM.eufcmaAdvantage_le` at `rsaTdp` and `rsaAdv`
* `PFDHROM.eufcmaAdvantage_le_witness` — `PFDHROM.eufcmaAdvantage_le` at `rsaTdp` and
  `rsaPAdv`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FDHROM

open CatCrypt.Crypto
open scoped ENNReal

/-- `65537` is prime. -/
instance fact_prime_65537 : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

/-- `257` is prime. -/
instance fact_prime_257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- RSA on `ZMod (65537 * 257)` with the key pair `(e, d) = (3, 43691)`:
`3 * 43691 = 131072 + 1`, and `65536` and `256` divide `131072`. -/
noncomputable def rsaTdp : TrapdoorPerm :=
  rsaTrapdoorPerm 65537 257 (by norm_num) (PMF.pure (3, 43691)) fun k hk => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hk
    subst hk
    exact ⟨131072, by norm_num, by norm_num, by norm_num⟩

/-- The FDH adversary on messages `BitVec 128`: it asks `H 0`, asks for a signature on
`1` and outputs that signature as a forgery on `0`. -/
noncomputable def rsaAdv : Adversary rsaTdp (BitVec 128) 1 1 where
  run _ := .query (.inl 0) fun _ => .query (.inr 1) fun σ => .ret (0, σ)
  isQueryBound _ := by
    intro _ _
    trivial

/-- **`FDHROM.eufcmaAdvantage_le` at `rsaTdp` and `rsaAdv`.** The factor
`qH + qS + 1 = 3` keeps the bound below `1` for a one-wayness advantage below `1/3`. -/
theorem eufcmaAdvantage_le_witness :
    eufcmaAdvantage rsaAdv ≤
        ((1 + 1 + 1 : ℕ) : ℝ≥0∞) * rsaTdp.OW_Advantage (fdhReduction rsaAdv) ∧
      ∀ ε : ℝ≥0∞, ε < 1 / ((1 + 1 + 1 : ℕ) : ℝ≥0∞) → ((1 + 1 + 1 : ℕ) : ℝ≥0∞) * ε < 1 :=
  ⟨eufcmaAdvantage_le rsaAdv, fun _ hε => by rw [mul_comm]; exact ENNReal.mul_lt_of_lt_div hε⟩

end CatCrypt.Crypto.FDHROM

namespace CatCrypt.Crypto.PFDHROM

open CatCrypt.Crypto CatCrypt.Crypto.FDHROM
open scoped ENNReal

/-- The PFDH adversary on messages `BitVec 128` with salts `Bool`: it asks `H (0, false)`,
asks for a signature on `1` and outputs its salt and signature as a forgery on `0`. -/
noncomputable def rsaPAdv : Adversary rsaTdp (BitVec 128) Bool 1 1 where
  run _ := .query (.inl (0, false)) fun _ => .query (.inr 1) fun a =>
    .ret (0, a.elim (fun x => (false, x)) id)
  isQueryBound _ := by
    intro _ _
    trivial

/-- **`PFDHROM.eufcmaAdvantage_le` at `rsaTdp` and `rsaPAdv`.** The factor
`qH + qS + 1 = 3` keeps the bound below `1` for a one-wayness advantage below `1/3`. -/
theorem eufcmaAdvantage_le_witness :
    eufcmaAdvantage rsaPAdv ≤
        ((1 + 1 + 1 : ℕ) : ℝ≥0∞) * rsaTdp.OW_Advantage (pfdhReduction rsaPAdv) ∧
      ∀ ε : ℝ≥0∞, ε < 1 / ((1 + 1 + 1 : ℕ) : ℝ≥0∞) → ((1 + 1 + 1 : ℕ) : ℝ≥0∞) * ε < 1 :=
  ⟨PFDHROM.eufcmaAdvantage_le rsaPAdv, (FDHROM.eufcmaAdvantage_le_witness).2⟩

end CatCrypt.Crypto.PFDHROM
