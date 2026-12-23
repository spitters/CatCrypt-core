/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Advantage
public import Mathlib.Algebra.Field.ZMod

/-!
# Unlinkability of Privacy Pass issuance by blinding

Privacy Pass issuance with privately verifiable tokens (RFC 9578, built on the VOPRF of
RFC 9497) runs as follows. The client hashes its token input `t` to a group element `H t`,
sends the blinded element `r • H t` for a uniform nonzero scalar `r`, receives
`Z = k • (r • H t)` from the issuer and unblinds to the token `(t, k • H t)`.

The unlinkability game lets a malicious issuer choose the two token inputs, its key `k` and
arbitrary answers (an answer that fails the client's check aborts both sessions). The client
runs the first session on `t_b` and the second on `t_{1-b}`; the issuer then receives the
two finalized tokens in the order of the inputs and outputs a guess. The proof of correct
evaluation (DLEQ) is modelled by the client's check `Z = k • B` against the issuer's key.

The scalars form a finite field `F` and the group is an `F`-module `G`; the hash takes its
values in one orbit of `Fˣ` (`HashOrbit`), which holds for every hash into the nonzero
elements of a group of prime order `p` with `F = ZMod p`.

## Main definitions

* `Issuer`: a malicious issuer (setup, answers to the blinded elements, guess).
* `unlinkGame`: the unlinkability game with hidden bit `b`.
* `unlinkAdvantage`: the advantage between `b = false` and `b = true`.
* `HashOrbit`: the hash values lie in one orbit of the unit group of the scalars.

## Main results

* `sample_units_smul_orbit`: `r • (c • P)` and `r • P` have the same distribution for a
  uniform unit `r`.
* `unlinkGame_eq`: the two games are equal as computations.
* `unlinkAdvantage_eq_zero`: every issuer has advantage `0`.
* `hashOrbit_of_ne_zero` and `unlinkAdvantage_eq_zero_zmod5`: the hypothesis holds for every
  nonzero-valued hash into `ZMod p`, instantiated at `p = 5`.

The bound has no computational term, so the module defines no reduction and carries no time
certificate.

## References

* A. Davidson, J. Iyengar, C. A. Wood, *Privacy Pass Issuance Protocols*, RFC 9578, 2024.
* A. Davidson, A. Faz-Hernández, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, RFC 9497, 2023.
* A. Davidson, I. Goldberg, N. Sullivan, G. Tankersley, F. Valsorda, *Privacy Pass: Bypassing
  Internet Challenges Anonymously*, PoPETs 2018(3).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PrivacyPass.Unlinkability

open CatCrypt.Core CatCrypt.Crypto

variable {F G T σ : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G]

/-- The hash values lie in one orbit of the unit group `Fˣ` acting on `G`. -/
def HashOrbit (H : T → G) : Prop :=
  ∀ t t' : T, ∃ c : Fˣ, H t' = c • H t

/-- Blinding by a uniform unit hides the orbit representative: `r • (c • P)` has the
distribution of `r • P` when `Q = c • P`. -/
theorem sample_units_smul_orbit {γ : Type} (c : Fˣ) {P Q : G} (hQ : Q = c • P)
    (k : G → SPComp γ) :
    SPComp.bind (SPComp.sample Fˣ) (fun r => k (r • Q)) =
      SPComp.bind (SPComp.sample Fˣ) (fun r => k (r • P)) := by
  subst hQ
  have h : ∀ r : Fˣ, r • (c • P) = (Equiv.mulRight c r) • P := by
    intro r
    simp [mul_smul]
  simp only [h]
  exact SPComp.sample_bind_equiv (Equiv.mulRight c) (fun r => k (r • P))

variable [DecidableEq G]

/-- A malicious issuer with state type `σ`: it chooses the two token inputs, its key and a
state; it answers the two blinded elements; it guesses from the finalized tokens, which it
receives as `none` when one of its answers fails the client's check. -/
structure Issuer (T F G σ : Type) where
  /-- The two token inputs, the issuer key and the issuer state. -/
  setup : SPComp (T × T × F × σ)
  /-- The answers to the blinded elements of the first and the second session. -/
  answer : σ → G → G → SPComp (G × G × σ)
  /-- The guess from the finalized tokens of `t₀` and `t₁`, in this order. -/
  guess : σ → Option (G × G) → SPComp Bool

/-- The client's check of the two answers and the issuer's guess on the outcome: with key `k`
and blinded elements `B₁`, `B₂`, the tokens `k • H t₀` and `k • H t₁` are released when both
answers are `k • Bᵢ`. -/
noncomputable def finish (H : T → G) (A : Issuer T F G σ) (k : F) (t₀ t₁ : T) (s : σ)
    (B₁ B₂ : G) : SPComp Bool :=
  SPComp.bind (A.answer s B₁ B₂) fun z =>
    A.guess z.2.2 (if z.1 = k • B₁ ∧ z.2.1 = k • B₂ then some (k • H t₀, k • H t₁) else none)

/-- The unlinkability game with hidden bit `b`: the first session blinds `H t_b`, the second
`H t_{1-b}`, each with a fresh uniform unit scalar. -/
noncomputable def unlinkGame (H : T → G) (A : Issuer T F G σ) (b : Bool) : SPComp Bool :=
  SPComp.bind A.setup fun x =>
    SPComp.bind (SPComp.sample Fˣ) fun r₁ =>
      SPComp.bind (SPComp.sample Fˣ) fun r₂ =>
        finish H A x.2.2.1 x.1 x.2.1 x.2.2.2
          (r₁ • H (if b then x.2.1 else x.1)) (r₂ • H (if b then x.1 else x.2.1))

/-- The advantage of an issuer in telling the two session orders apart. -/
noncomputable def unlinkAdvantage (H : T → G) (A : Issuer T F G σ) : ENNReal :=
  Advantage (unlinkGame H A false) (unlinkGame H A true)

/-- The two games of `unlinkGame` are the same computation. -/
theorem unlinkGame_eq (H : T → G) (hH : HashOrbit (F := F) H) (A : Issuer T F G σ) :
    unlinkGame H A true = unlinkGame H A false := by
  unfold unlinkGame
  congr 1
  funext x
  obtain ⟨c₁, hc₁⟩ := hH x.1 x.2.1
  obtain ⟨c₀, hc₀⟩ := hH x.2.1 x.1
  simp only [Bool.false_eq_true, ite_true, ite_false]
  refine (sample_units_smul_orbit c₁ hc₁ (fun B => (SPComp.sample Fˣ).bind fun r₂ =>
    finish H A x.2.2.1 x.1 x.2.1 x.2.2.2 B (r₂ • H x.1))).trans ?_
  congr 1
  funext r₁
  exact sample_units_smul_orbit c₀ hc₀
    (fun B => finish H A x.2.2.1 x.1 x.2.1 x.2.2.2 (r₁ • H x.1) B)

/-- Every malicious issuer has advantage `0` in the unlinkability game. -/
theorem unlinkAdvantage_eq_zero (H : T → G) (hH : HashOrbit (F := F) H)
    (A : Issuer T F G σ) : unlinkAdvantage H A = 0 := by
  unfold unlinkAdvantage
  rw [unlinkGame_eq H hH A, Advantage_self]

omit [Fintype F] [DecidableEq F] in
/-- A hash into the nonzero elements of a field satisfies `HashOrbit` for the action of the
field on itself. -/
theorem hashOrbit_of_ne_zero (H : T → F) (hH : ∀ t, H t ≠ 0) : HashOrbit (F := F) H := by
  intro t t'
  refine ⟨Units.mk0 (H t' / H t) (div_ne_zero (hH t') (hH t)), ?_⟩
  simp [Units.smul_def, div_mul_cancel₀ _ (hH t)]

/-- The prime `5`. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Witness at `p = 5`: the hash `t ↦ t + 1` on `Fin 4` into `ZMod 5` satisfies the
hypothesis, so every issuer of this instance has advantage `0`. -/
theorem unlinkAdvantage_eq_zero_zmod5 {σ : Type} (A : Issuer (Fin 4) (ZMod 5) (ZMod 5) σ) :
    unlinkAdvantage (fun t : Fin 4 => ((t : ℕ) + 1 : ZMod 5)) A = 0 :=
  unlinkAdvantage_eq_zero _ (hashOrbit_of_ne_zero _ (by decide)) A

end CatCrypt.Crypto.PrivacyPass.Unlinkability
