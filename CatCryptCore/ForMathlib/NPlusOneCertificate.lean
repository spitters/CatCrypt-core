/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.NormNum.Prime

/-!
# The N + 1 primality test over quadratic algebras

A certificate for `Nat.Prime N` from the factorization of `N + 1`. Let `α = x + y √D` in
`(ℤ/N)[√D]` with `α ^ (N + 1) = 1`, and for every prime `q ∣ N + 1` let
`α ^ ((N + 1) / q) = u + v √D` with `gcd (u - 1) N = 1` or `gcd v N = 1`. Then `N` is
prime: for `r = minFac N` the image of `α` in `QuadraticAlgebra (ZMod r) D 0` has order
exactly `N + 1`, which is at most `r ^ 2`, and `Nat.minFac_sq_le_self` excludes composite `N`.

The kernel evaluates the powers by square-and-multiply on pairs of natural numbers
(`qpow`); `φ_qpowOf` transports the computation to the quadratic algebra over `ZMod r` for
every `r ∣ N`.

## Main definitions

* `qmul`, `qpow`, `qpowOf` — arithmetic in `ℤ/N[w]/(w ^ 2 - D)` on pairs of naturals.
* `check` — the Boolean certificate checker.

## Main results

* `φ_qpowOf` — the pair computation agrees with the power in `QuadraticAlgebra (ZMod r) D 0`.
* `prime_of_check` — `check N D x y fs = true` with prime factors `fs` implies `N.Prime`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.NPlusOneCertificate

/-- Multiplication in `Z/N[w]/(w^2 - D)` on pairs of naturals, reduced mod `N`. -/
def qmul (N D : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + D * (a.2 * b.2)) % N, (a.1 * b.2 + a.2 * b.1) % N)

/-- Square-and-multiply in `Z/N[w]/(w^2 - D)`; `fuel` bounds the number of squarings. -/
def qpow (N D : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
    if e = 0 then acc else
      let acc' := if e % 2 = 1 then qmul N D acc base else acc
      qpow N D fuel (qmul N D base base) (e / 2) acc'

/-- `a ^ e` in `Z/N[w]/(w^2 - D)`. -/
def qpowOf (N D : ℕ) (a : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := qpow N D (Nat.log2 e + 1) a e (1, 0)

/-- The product of `q ^ e` over a factorization given as a list of pairs `(q, e)`. -/
def factorProd (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun f => f.1 ^ f.2).prod

/-- The N + 1 certificate check for `N`, the discriminant `D`, the witness `x + y √D` and
the factorization `fs` of `N + 1`. -/
def check (N D x y : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  2 ≤ N && factorProd fs == N + 1 && qpowOf N D (x, y) (N + 1) == (1, 0) &&
    fs.all fun f =>
      let r := qpowOf N D (x, y) ((N + 1) / f.1)
      Nat.gcd ((r.1 + N - 1) % N) N == 1 || Nat.gcd r.2 N == 1

/-- The image of a pair in the quadratic algebra over `Z/r`. -/
def φ (r D : ℕ) (a : ℕ × ℕ) : QuadraticAlgebra (ZMod r) (D : ZMod r) 0 := ⟨a.1, a.2⟩

/-- Reduction modulo `N` is invisible in `ZMod r` for `r ∣ N`. -/
theorem cast_mod_of_dvd {r N : ℕ} (h : r ∣ N) (x : ℕ) : ((x % N : ℕ) : ZMod r) = x := by
  obtain ⟨k, rfl⟩ := h
  conv_rhs => rw [← Nat.mod_add_div x (r * k)]
  push_cast
  simp

/-- `φ` turns `qmul` into multiplication. -/
theorem φ_qmul {r N : ℕ} (h : r ∣ N) (D : ℕ) (a b : ℕ × ℕ) :
    φ r D (qmul N D a b) = φ r D a * φ r D b := by
  ext <;> simp [φ, qmul, cast_mod_of_dvd h]; ring

/-- The worker invariant of `qpow`: it computes `acc * base ^ e` when the fuel covers `e`. -/
theorem φ_qpow {r N : ℕ} (h : r ∣ N) (D : ℕ) :
    ∀ fuel base e acc, e < 2 ^ fuel →
      φ r D (qpow N D fuel base e acc) = φ r D acc * φ r D base ^ e
  | 0, base, e, acc, he => by
    have : e = 0 := by simpa using he
    simp [qpow, this]
  | fuel + 1, base, e, acc, he => by
    unfold qpow
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [φ_qpow h D fuel _ _ _ he2, φ_qmul h]
      have hsplit : e = e % 2 + 2 * (e / 2) := (Nat.mod_add_div e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
      · simp only [h2, zero_ne_one, ite_false]
        conv_rhs => rw [hsplit, h2, zero_add, pow_mul, sq]
      · simp only [h2, ite_true, φ_qmul h]
        conv_rhs => rw [hsplit, h2, pow_add, pow_one, pow_mul, sq]
        ring

/-- `φ` turns `qpowOf` into the power in the quadratic algebra. -/
theorem φ_qpowOf {r N : ℕ} (h : r ∣ N) (D : ℕ) (a : ℕ × ℕ) (e : ℕ) :
    φ r D (qpowOf N D a e) = φ r D a ^ e := by
  have hb : e < 2 ^ (Nat.log2 e + 1) := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · simp [h0]
    · exact Nat.lt_log2_self
  rw [qpowOf, φ_qpow h D _ _ _ _ hb]
  have : φ r D (1, 0) = 1 := by ext <;> simp [φ]
  rw [this, one_mul]

/-- A prime dividing `factorProd fs` is the base of one of the factors. -/
theorem prime_of_dvd_factorProd {fs : List (ℕ × ℕ)} (hfs : ∀ f ∈ fs, f.1.Prime) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ factorProd fs) : ∃ f ∈ fs, q = f.1 := by
  induction fs with
  | nil =>
    simp only [factorProd, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | cons f fs ih =>
    simp only [factorProd, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨f, by simp,
        (Nat.prime_dvd_prime_iff_eq hq (hfs f (by simp))).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨g, hg, rfl⟩ := ih (fun g hg => hfs g (by simp [hg])) h
      exact ⟨g, by simp [hg], rfl⟩

/-- A pair passing the gcd test of the checker has an image different from `1` modulo every
prime divisor `r` of `N`. -/
theorem φ_ne_one {r N D : ℕ} (hr : r.Prime) (hrN : r ∣ N) (hN : 2 ≤ N) (u v : ℕ)
    (h : Nat.gcd ((u + N - 1) % N) N = 1 ∨ Nat.gcd v N = 1) : φ r D (u, v) ≠ 1 := by
  intro h1
  have hre : (u : ZMod r) = 1 := by
    simpa [φ, QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re h1
  have him : (v : ZMod r) = 0 := by
    simpa [φ, QuadraticAlgebra.im_one] using congrArg QuadraticAlgebra.im h1
  rcases h with h | h
  · have hz : (((u + N - 1) % N : ℕ) : ZMod r) = 0 := by
      rw [cast_mod_of_dvd hrN, Nat.cast_sub (by omega)]
      push_cast
      rw [hre, (ZMod.natCast_eq_zero_iff N r).2 hrN]
      ring
    have hd : r ∣ (u + N - 1) % N := (ZMod.natCast_eq_zero_iff _ _).1 hz
    have : r ∣ Nat.gcd ((u + N - 1) % N) N := Nat.dvd_gcd hd hrN
    rw [h] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  · have hd : r ∣ v := (ZMod.natCast_eq_zero_iff _ _).1 him
    have : r ∣ Nat.gcd v N := Nat.dvd_gcd hd hrN
    rw [h] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)

/-- A unit of `QuadraticAlgebra (ZMod r) D 0` has order at most `r * r`. -/
theorem card_le {r D : ℕ} [NeZero r] {α : QuadraticAlgebra (ZMod r) (D : ZMod r) 0}
    (hα : IsUnit α) : orderOf α ≤ r * r := by
  have : Finite (QuadraticAlgebra (ZMod r) (D : ZMod r) 0) :=
    Finite.of_equiv _ (QuadraticAlgebra.equivProd _ _).symm
  obtain ⟨u, rfl⟩ := hα
  rw [orderOf_units]
  calc orderOf u ≤ Nat.card (QuadraticAlgebra (ZMod r) (D : ZMod r) 0)ˣ := orderOf_le_card
    _ ≤ Nat.card (QuadraticAlgebra (ZMod r) (D : ZMod r) 0) :=
        Nat.card_le_card_of_injective _ Units.val_injective
    _ = r * r := by
        rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod, Nat.card_zmod]

/-- The N + 1 test: a passing certificate with prime factors proves `N` prime. -/
theorem prime_of_check {N D x y : ℕ} {fs : List (ℕ × ℕ)} (hfs : ∀ f ∈ fs, f.1.Prime)
    (h : check N D x y fs = true) : N.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨hN, hprod⟩, hfull⟩, hpart⟩ := h
  set r := N.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have : NeZero r := ⟨hr.ne_zero⟩
  set α := φ r D (x, y)
  have hpow : α ^ (N + 1) = 1 := by
    rw [← φ_qpowOf hrN, hfull]; ext <;> simp [φ]
  have hord : orderOf α = N + 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hpow fun q hq hqd => ?_
    obtain ⟨f, hf, rfl⟩ := prime_of_dvd_factorProd hfs hq (hprod ▸ hqd)
    rw [← φ_qpowOf hrN]
    exact φ_ne_one hr hrN hN _ _ (hpart f hf)
  have hunit : IsUnit α := IsUnit.of_mul_eq_one (α ^ N) (by rw [← pow_succ']; exact hpow)
  have hle := card_le hunit
  rw [hord] at hle
  by_contra hNp
  have := Nat.minFac_sq_le_self (by omega) hNp
  rw [← hrdef, sq] at this
  omega

end CatCrypt.NPlusOneCertificate
