/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PRPPRFSwitching
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Trapdoor permutations and the one-wayness game

A trapdoor permutation `T` has a key generator `T.keygen` returning a public key
and a secret key, a function `T.f pk` on the finite domain `T.X`, and an inverse
`T.inv sk` that undoes `T.f pk` for every generated key pair. For such a pair
`T.f pk` is a permutation of `T.X` (`TrapdoorPerm.fEquiv`).

The one-wayness game samples a key pair and a uniform `y : T.X`, gives `pk` and
`y` to the inverter, and the inverter wins when its output `x` satisfies
`T.f pk x = y`.

## Main definitions

* `TrapdoorPerm` — key generation, the permutation and its trapdoor inverse
* `TrapdoorPerm.fEquiv` — `T.f pk` as an equivalence for a generated key pair
* `TrapdoorPerm.Inverter`, `TrapdoorPerm.owDist`, `TrapdoorPerm.owGame`,
  `TrapdoorPerm.OW_Advantage` — the one-wayness game and advantage
* `rsaTrapdoorPerm p q hpq kg hkg` — RSA on `ZMod (p * q)` with exponent pairs
  from `kg`

## Main results

* `TrapdoorPerm.f_inv` — `T.f pk (T.inv sk y) = y` for a generated key pair
* `TrapdoorPerm.map_f_uniform` — `T.f pk` maps the uniform distribution to itself
* `TrapdoorPerm.OW_Advantage_eq` — the one-wayness advantage as a sum over keys
  and challenges
* `rsa_pow_succ_eq` — `x ^ (k + 1) = x` on `ZMod (p * q)` when `p - 1` and `q - 1`
  divide `k`

## References

* M. Bellare, P. Rogaway, *The exact security of digital signatures: how to sign
  with RSA and Rabin*, EUROCRYPT 1996, §2.
* D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, §10.2.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

/-- A trapdoor permutation: key generation, the function `f pk` on the finite
domain `X`, and the inverse `inv sk`, which undoes `f pk` for every key pair in
the support of key generation. -/
structure TrapdoorPerm : Type 1 where
  /-- Public keys. -/
  PK : Type
  /-- Secret keys (trapdoors). -/
  SK : Type
  /-- The domain of the permutation. -/
  X : Type
  [finX : Fintype X]
  [neX : Nonempty X]
  [decX : DecidableEq X]
  /-- Key generation. -/
  keygen : PMF (PK × SK)
  /-- The permutation under a public key. -/
  f : PK → X → X
  /-- The inverse under a secret key. -/
  inv : SK → X → X
  /-- The inverse undoes the permutation for generated key pairs. -/
  inv_f : ∀ k ∈ keygen.support, ∀ x, inv k.2 (f k.1 x) = x

attribute [instance] TrapdoorPerm.finX TrapdoorPerm.neX TrapdoorPerm.decX

namespace TrapdoorPerm

variable (T : TrapdoorPerm)

theorem f_injective {k : T.PK × T.SK} (hk : k ∈ T.keygen.support) :
    Function.Injective (T.f k.1) :=
  Function.LeftInverse.injective (g := T.inv k.2) (T.inv_f k hk)

/-- `T.f pk` as an equivalence of the domain, for a generated key pair. -/
noncomputable def fEquiv {k : T.PK × T.SK} (hk : k ∈ T.keygen.support) : T.X ≃ T.X :=
  Equiv.ofBijective (T.f k.1) (Finite.injective_iff_bijective.mp (T.f_injective hk))

@[simp] theorem fEquiv_apply {k : T.PK × T.SK} (hk : k ∈ T.keygen.support) (x : T.X) :
    T.fEquiv hk x = T.f k.1 x := rfl

theorem f_inv {k : T.PK × T.SK} (hk : k ∈ T.keygen.support) (y : T.X) :
    T.f k.1 (T.inv k.2 y) = y := by
  obtain ⟨x, rfl⟩ := (T.fEquiv hk).surjective y
  simp only [fEquiv_apply, T.inv_f k hk]

/-- The image of the uniform distribution under `T.f pk` is uniform, for a
generated key pair. -/
theorem map_f_uniform {k : T.PK × T.SK} (hk : k ∈ T.keygen.support) :
    (PMF.uniformFintype T.X).map (T.f k.1) = PMF.uniformFintype T.X := by
  ext y
  rw [PMF.map_apply, tsum_eq_single ((T.fEquiv hk).symm y)]
  · have : y = T.f k.1 ((T.fEquiv hk).symm y) := ((T.fEquiv hk).apply_symm_apply y).symm
    simp [PMF.uniformFintype_apply, ← this]
  · intro x hx
    have : y ≠ T.f k.1 x := fun h => hx (by
      rw [h]; exact ((T.fEquiv hk).symm_apply_apply x).symm)
    simp [this]

/-! ## One-wayness -/

/-- An inverter: on a public key and a challenge, a distribution on candidate
preimages. -/
abbrev Inverter := T.PK → T.X → PMF T.X

/-- The output distribution of the one-wayness game: sample a key pair and a
uniform challenge `y`, run the inverter on `(pk, y)`, and test `f pk x = y`. -/
noncomputable def owDist (B : T.Inverter) : PMF Bool :=
  T.keygen.bind fun k => (PMF.uniformFintype T.X).bind fun y =>
    (B k.1 y).map fun x => decide (T.f k.1 x = y)

/-- The one-wayness game. -/
noncomputable def owGame (B : T.Inverter) : SPComp Bool :=
  liftPMF (T.owDist B)

/-- The one-wayness advantage: the probability that the inverter finds a
preimage of a uniform challenge. -/
noncomputable def OW_Advantage (B : T.Inverter) : ℝ≥0∞ :=
  prTrue (T.owGame B) Heap.empty

/-- The one-wayness advantage as a sum over key pairs and challenges. -/
theorem OW_Advantage_eq (B : T.Inverter) :
    T.OW_Advantage B = ∑' k, T.keygen k * ∑' y, PMF.uniformFintype T.X y *
      (B k.1 y).toOuterMeasure {x | T.f k.1 x = y} := by
  have h := PRPPRF.prTrue_liftPMF_map (T.owDist B) id Heap.empty
  rw [PMF.map_id] at h
  unfold OW_Advantage owGame
  rw [h]
  simp only [owDist, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  congr 1; funext k; congr 1; congr 1; funext y; congr 1
  congr 1
  ext x
  simp

end TrapdoorPerm

/-! ## The RSA permutation -/

section RSA

theorem zmod_prime_pow_mul_succ {p : ℕ} [Fact p.Prime] (x : ZMod p) (t : ℕ) :
    x ^ ((p - 1) * t + 1) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

/-- For distinct primes `p` and `q` and `k` divisible by `p - 1` and `q - 1`,
`x ^ (k + 1) = x` for every `x : ZMod (p * q)`. -/
theorem rsa_pow_succ_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) {k : ℕ}
    (hp : (p - 1) ∣ k) (hq : (q - 1) ∣ k) (x : ZMod (p * q)) : x ^ (k + 1) = x := by
  have hcop : p.Coprime q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  apply (ZMod.chineseRemainder hcop).injective
  rw [map_pow]
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine Prod.ext ?_ ?_
  · rw [Prod.pow_fst]; conv_lhs => rw [ha]
    exact zmod_prime_pow_mul_succ _ _
  · rw [Prod.pow_snd]; conv_lhs => rw [hb]
    exact zmod_prime_pow_mul_succ _ _

/-- The RSA trapdoor permutation `x ↦ x ^ e` on `ZMod (p * q)` for distinct primes
`p` and `q`. Public and secret keys are the exponents `e` and `d`; the key
generator `kg` produces pairs with `e * d = t + 1` for some `t` divisible by
`p - 1` and `q - 1`, and the inverse is `y ↦ y ^ d`. -/
noncomputable def rsaTrapdoorPerm (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (kg : PMF (ℕ × ℕ))
    (hkg : ∀ k ∈ kg.support, ∃ t, k.1 * k.2 = t + 1 ∧ (p - 1) ∣ t ∧ (q - 1) ∣ t) :
    TrapdoorPerm :=
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero
    (Fact.out : q.Prime).ne_zero⟩
  { PK := ℕ
    SK := ℕ
    X := ZMod (p * q)
    keygen := kg
    f := fun e x => x ^ e
    inv := fun d y => y ^ d
    inv_f := fun k hk x => by
      obtain ⟨t, ht, htp, htq⟩ := hkg k hk
      simp only [← pow_mul, ht]
      exact rsa_pow_succ_eq hpq htp htq x }

end RSA

end CatCrypt.Crypto
