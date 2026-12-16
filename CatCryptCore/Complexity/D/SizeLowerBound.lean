/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.Size
public import CatCryptCore.Complexity.D.Asymptotic
public import Mathlib.Data.Nat.Size

/-!
# Size of terms at an oracle that holds every map

An oracle `CTree.Oracle` answers per pair `(d, r)` of finite ground types, so it can hold one map
for every type pair. `Tm.size` charges a query `query d r x` as `1 + d.code + r.code + x.size`,
with the description length `FTy.code` of both types. This module gives an oracle, `univOracle`,
that holds every map from `n`-bit words to `Bool`: the `m`-th map of an enumeration `enumFun n`
is realized at time `4` by a term whose size is `12` plus the bit lengths of `n`, `m` and
`m + 1`. A family of such maps is polynomial-time at `univOracle` when the bit length of the
index of its member at `n` is polynomially bounded in `n`.

The realizing term reads the oracle at the types `(word n, tab (m + 1) bool)` and at the types
`(unit, fin m)` for the index `0` of the table, and reads the table there with `tget`.

## Main definitions

* `enumFun`: a surjection from `ℕ` onto the maps from `n`-bit words to `Bool`.
* `univOracle`: the oracle that answers at `(word n, tab (m + 1) bool)` with the constant table
  of the value of the `m`-th map, and at `(unit, fin m)` with `0`.
* `univBody`: the body of the realizer of the `m`-th map.

## Main results

* `sizedTimeAdm_univOracle`: the `m`-th map is realized at `univOracle` at time `4` by a term of
  size `12 + Nat.size n + Nat.size (m + 1) + Nat.size m`.
* `polyTimeFam_univOracle`: at `univOracle` a family of the maps `enumFun n (m n)` is in
  `PolyTimeFam` when `Nat.size (m n)` is polynomially bounded.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

open CatCrypt.Core CatCrypt.Crypto UCMonad

/-- A surjection from `ℕ` onto the maps from `n`-bit words to `Bool`. -/
noncomputable def enumFun (n : ℕ) : ℕ → BitVec n → Bool :=
  letI : Fintype (BitVec n) := FTy.instFintype (.word n)
  Classical.choose (exists_surjective_nat (BitVec n → Bool))

/-- `enumFun n` reaches every map from `n`-bit words to `Bool`. -/
theorem enumFun_surjective (n : ℕ) : Function.Surjective (enumFun n) :=
  letI : Fintype (BitVec n) := FTy.instFintype (.word n)
  Classical.choose_spec (exists_surjective_nat (BitVec n → Bool))

/-- The oracle that holds every map of `enumFun`: at the types `(word n, tab (m + 1) bool)` it
answers `x` with the constant table of `enumFun n m x`, at `(unit, fin m)` it answers `0`, and
elsewhere it answers the default value. -/
noncomputable def univOracle : CTree.Oracle := fun d r =>
  match d, r with
  | .word n, .tab (m + 1) .bool => fun x => SPComp.pure fun _ => enumFun n m x
  | .unit, .fin k => fun _ => SPComp.pure (0 : Fin (k + 1))
  | _, _ => fun _ => SPComp.pure default

/-- The body of the realizer of the `m`-th map of `enumFun n`: query the table at the types
`(word n, tab (m + 1) bool)`, query the index at `(unit, fin m)`, read the table there. -/
def univBody (n m : ℕ) : Tm [.word n] .bool :=
  .prim (.tget m .bool)
    (.pair (.query (.word n) (.tab (m + 1) .bool) (.var .here))
      (.query .unit (.fin m) (.lit .unit ())))

/-- The size of the body `univBody n m`: the two queries are charged by the description lengths
of their types. -/
theorem univBody_size (n m : ℕ) :
    (univBody n m).size = 11 + Nat.size n + Nat.size (m + 1) + Nat.size m := by
  simp [univBody, Tm.size, Prim.size, FTy.bits]
  omega

/-- A call of `univBody n m` costs at most `3` steps: two queries and one table read. -/
theorem univBody_cost (n m : ℕ) (v : Val (.word n)) :
    (univBody n m).cost (Env.nil.cons v) ≤ 3 := by
  simp only [univBody, Tm.cost, Tm.eval, Tm.interp, CTree.bind, CTree.cost, Prim.cost]
  simp +arith

/-- At `univOracle` the body `univBody n m` means the `m`-th map of `enumFun n`. -/
theorem univBody_denote (n m : ℕ) (x : Val (.word n)) :
    (univBody n m).denote univOracle (Env.nil.cons x) = SPComp.pure (enumFun n m x) := by
  simp only [univBody, Tm.denote, Tm.den, Tm.interp, CTree.bind, CTree.run, univOracle]
  erw [SPComp.pure_bind, SPComp.pure_bind]
  rfl

/-- At `univOracle` the `m`-th map from `n`-bit words to `Bool` is realized at time `4` by a
term of size `12 + Nat.size n + Nat.size (m + 1) + Nat.size m`. -/
theorem sizedTimeAdm_univOracle (n m : ℕ) :
    SizedTimeAdm (a := .word n) (b := .bool) univOracle 4
      (12 + Nat.size n + Nat.size (m + 1) + Nat.size m)
      fun x => SPComp.pure (enumFun n m x) := by
  have h := sizedTimeAdm_ofBody (O := univOracle) (a := .word n) (b := .bool) trivial trivial
    (univBody n m) 3 (univBody_cost n m) _ (univBody_denote n m)
  rw [univBody_size] at h
  exact h.mono le_rfl (by omega)

/-- The bit length of `m + 1` is at most one more than the bit length of `m`. -/
theorem size_succ_le (m : ℕ) : Nat.size (m + 1) ≤ Nat.size m + 1 := by
  rw [Nat.size_le, Nat.pow_succ]
  have := Nat.lt_size_self m
  omega

/-- At `univOracle` a family of the maps `enumFun n (m n)` from `n`-bit words to `Bool` is
polynomial-time when the bit length of the index `m n` is polynomially bounded. -/
theorem polyTimeFam_univOracle (m : ℕ → ℕ) (hm : IsPolyBound fun n => Nat.size (m n)) :
    PolyTimeFam (a := fun n => .word n) (b := fun _ => .bool) univOracle
      fun n x => SPComp.pure (enumFun n (m n) x) := by
  refine PolyTimeFam.mono (p := fun _ => 4)
    (q := fun n => 13 + n + 2 * Nat.size (m n))
    (fun n => (sizedTimeAdm_univOracle n (m n)).mono le_rfl ?_) (isPolyBound_const 4) ?_
  · have h1 := size_succ_le (m n)
    have h2 : Nat.size n ≤ n := Nat.size_le.2 n.lt_two_pow_self
    omega
  · exact ((isPolyBound_const 13).add isPolyBound_id).add (hm.add hm) |>.of_le fun n => by omega

end CatCrypt.Complexity.D
