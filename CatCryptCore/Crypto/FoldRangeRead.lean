/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.FoldRangeLemmas
public import CatCryptCore.Crypto.WordCodecWrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Loop rules for counted loops read through a reader

Rules for `Hax.foldRange` over `[0, n)` in which the loop invariant is first-order data: a reader
`read : α → ι → γ` of the state, a side invariant `J` without index, a domain `D` of positions,
and either the positions `B i` written by step `i` with their target values `T`, or the values
`d i t` added by step `i`. Each rule has instances at the readers `getElem?` (or `getD`) and
`CatCryptCore.Crypto.WordCodec.bitAt`, and the read-after-write lemmas of the steps are stated
for `simp` and `grind`.

## Main results

* `foldRange_read_write` — a step writes `T` at the positions `B i`, given the state so far.
* `foldRange_read_add_finset` — a step adds `d i t` at position `t`; the result is a
  `Finset` sum.
* `foldRange_getElem?_write`, `foldRange_getElem?_agree`, `foldRange_getD_add` — the rules at
  array entries.
* `foldRange_bitAt_write`, `foldRange_bitAt_agree`, `foldRange_bitAt_xor` — the rules at the bits
  of a word array.
* `getElem?_array_update_natCast`, `bitAt_update_bitor`, `bitAt_update_bitxor` — read-after-write
  lemmas.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCryptCore.Crypto.FoldRangeRead

open CatCryptCore.Crypto.WordCodec

/-- Private copy of `Hax.foldRange_induct_nat` (`HaxLean/FoldRangeNat.lean`): an invariant `P i`
of the state after `i` steps, true initially and advanced by each step `i < n`, holds at `n`. -/
private theorem foldRange_induct_nat {α : Type} {P : Nat → α → Prop} {n : Nat}
    {f : Int → α → α} {init : α} (h0 : P 0 init)
    (hstep : ∀ (i : Nat) (a : α), i < n → P i a → P (i + 1) (f (i : Int) a)) :
    P n (Hax.foldRange 0 (n : Int) init f) := by
  have key : ∃ c : Nat, (n : Int) = c ∧ P c (Hax.foldRange 0 (n : Int) init f) := by
    refine Hax.foldRange_induct (P := fun i y => ∃ c : Nat, i = c ∧ P c y)
      (by omega) ?base ?step
    case base => grind
    case step => grind
  grind

/-- Private copy of `Hax.foldRange_read_agree` (R-AGREE, `HaxLean/FoldRangeNatSkel.lean`): a loop
whose step `b < n` keeps `J` and takes agreement of `read` with `T` on `S b` to agreement on
`S (b + 1)` ends with agreement on `S n`. -/
private theorem foldRange_read_agree {α ι γ : Type} (read : α → ι → γ) (J : α → Prop) (n : Nat)
    (T : ι → γ) (S : Nat → ι → Prop) (a : α) (ha : J a) (h0 : ∀ t, S 0 t → read a t = T t)
    (f : Int → α → α)
    (hf : ∀ b : Nat, b < n → ∀ y, J y → (∀ t, S b t → read y t = T t) →
      J (f b y) ∧ ∀ t, S (b + 1) t → read (f b y) t = T t) :
    J (Hax.foldRange 0 (n : Int) a f) ∧
      ∀ t, S n t → read (Hax.foldRange 0 (n : Int) a f) t = T t :=
  foldRange_induct_nat (P := fun b y => J y ∧ ∀ t, S b t → read y t = T t) ⟨ha, h0⟩
    fun b y hb h => hf b hb y h.1 h.2

/-- A loop whose step `i < n` keeps `J`, and on a state that holds `T` at the positions written
so far (`B j t`, `j < i`) and the initial values elsewhere writes `T t` at the positions
`B i t` and keeps the others, ends with `T` at the positions `B j t`, `j < n`, and the initial
values elsewhere. `D` restricts the positions read. -/
theorem foldRange_read_write {α ι γ : Type} (read : α → ι → γ) (J : α → Prop) (D : ι → Prop)
    (n : Nat) (B : Nat → ι → Prop) [∀ i t, Decidable (B i t)] (T : ι → γ) (a : α) (ha : J a)
    (f : Int → α → α)
    (hf : ∀ i : Nat, i < n → ∀ x, J x →
      (∀ t, D t → read x t = if ∃ j, j < i ∧ B j t then T t else read a t) →
      J (f i x) ∧ ∀ t, D t → read (f i x) t = if B i t then T t else read x t) :
    J (Hax.foldRange 0 (n : Int) a f) ∧ ∀ t, D t →
      read (Hax.foldRange 0 (n : Int) a f) t =
        if ∃ j, j < n ∧ B j t then T t else read a t := by
  refine foldRange_induct_nat (P := fun b y => J y ∧ ∀ t, D t →
    read y t = if ∃ j, j < b ∧ B j t then T t else read a t) ⟨ha, fun t _ => by simp⟩ ?_
  intro b y hb ⟨hJ, hr⟩
  refine ⟨(hf b hb y hJ hr).1, fun t ht => ?_⟩
  rw [(hf b hb y hJ hr).2 t ht, hr t ht]
  by_cases h : B b t
  · have hex : ∃ j, j < b + 1 ∧ B j t := ⟨b, by omega, h⟩
    simp only [h, hex, ↓reduceIte]
  · have e : (∃ j, j < b + 1 ∧ B j t) ↔ ∃ j, j < b ∧ B j t := by
      constructor
      · rintro ⟨j, hj, hB⟩
        exact ⟨j, by grind, hB⟩
      · rintro ⟨j, hj, hB⟩
        exact ⟨j, by omega, hB⟩
    simp only [h, e, ↓reduceIte]

/-- A loop whose step `i < n` keeps `J` and adds `d i t` to the value read at every position `t`
satisfying `D` ends with the initial value plus the sum of the `d i t`, `i < n`. -/
theorem foldRange_read_add_finset {α ι γ : Type} [AddCommMonoid γ] (read : α → ι → γ)
    (J : α → Prop) (D : ι → Prop) (n : Nat) (d : Nat → ι → γ) (a : α) (ha : J a)
    (f : Int → α → α)
    (hf : ∀ i : Nat, i < n → ∀ x, J x → J (f i x) ∧
      ∀ t, D t → read (f i x) t = read x t + d i t) :
    J (Hax.foldRange 0 (n : Int) a f) ∧ ∀ t, D t →
      read (Hax.foldRange 0 (n : Int) a f) t = read a t + ∑ i ∈ Finset.range n, d i t := by
  refine foldRange_induct_nat (P := fun b y => J y ∧ ∀ t, D t →
    read y t = read a t + ∑ i ∈ Finset.range b, d i t) ⟨ha, fun t _ => by simp⟩ ?_
  intro b y hb ⟨hJ, hr⟩
  refine ⟨(hf b hb y hJ).1, fun t ht => ?_⟩
  rw [(hf b hb y hJ).2 t ht, hr t ht, Finset.sum_range_succ, add_assoc]

/-- `Hax.array_update` at a natural index read back through `getElem?`. -/
@[simp, grind =]
theorem getElem?_array_update_natCast {β : Type} (r : Array β) (k : Nat) (x : β) (t : Nat) :
    (Hax.array_update r (k : Int) x)[t]? = if k = t ∧ t < r.size then some x else r[t]? := by
  rw [Hax.getElem?_array_update, Int.toNat_natCast]

/-- Bit `k` of a word array after the one-bit word `v`, shifted to bit `p % 64`, is or-ed into
word `p / 64`. -/
@[simp, grind =]
theorem bitAt_update_bitor (a : Array Int) (p : Nat) (v : Int) (hp : p / 64 < a.size)
    (hv : ∀ j : Nat, v.toNat.testBit j = (decide (j = 0) && v.toNat.testBit 0)) (k : Nat) :
    bitAt (Hax.array_update a ((p / 64 : Nat) : Int) (Hax.bitor_w 64
      (Hax.index a ((p / 64 : Nat) : Int)) (Hax.shl_w 64 v ((p % 64 : Nat) : Int)))) k =
      (bitAt a k || (decide (k = p) && v.toNat.testBit 0)) :=
  bitAt_update_bit (Hax.bitor_w 64) (· || ·)
    (fun x y j hj => by
      simp only [Hax.bitor_w, Int.toNat_natCast, Nat.testBit_or, Nat.testBit_mod_two_pow, hj,
        decide_true, Bool.true_and])
    Bool.or_false a p v hp hv k

/-- Bit `k` of a word array after the one-bit word `v`, shifted to bit `p % 64`, is xor-ed into
word `p / 64`. -/
@[simp, grind =]
theorem bitAt_update_bitxor (a : Array Int) (p : Nat) (v : Int) (hp : p / 64 < a.size)
    (hv : ∀ j : Nat, v.toNat.testBit j = (decide (j = 0) && v.toNat.testBit 0)) (k : Nat) :
    bitAt (Hax.array_update a ((p / 64 : Nat) : Int) (Hax.bitxor_w 64
      (Hax.index a ((p / 64 : Nat) : Int)) (Hax.shl_w 64 v ((p % 64 : Nat) : Int)))) k =
      (bitAt a k ^^ (decide (k = p) && v.toNat.testBit 0)) :=
  bitAt_update_bit (Hax.bitxor_w 64) (· ^^ ·)
    (fun x y j hj => by
      simp only [Hax.bitxor_w, Int.toNat_natCast, Nat.testBit_xor, Nat.testBit_mod_two_pow, hj,
        decide_true, Bool.true_and])
    Bool.xor_false a p v hp hv k

/-- `bitZ` sends exclusive or to addition in `ZMod 2`. -/
@[simp]
theorem bitZ_xor (x y : Bool) : bitZ (x ^^ y) = bitZ x + bitZ y := by
  cases x <;> cases y <;> decide

/-! ## The reader `getElem?` -/

/-- The write rule at `getElem?`: a loop whose step `i < n` keeps the size and, on a state
holding `T` at the positions written so far, writes `T t` at the positions `B i t` ends with `T`
at the positions `B j t`, `j < n`, and the initial entries elsewhere. -/
theorem foldRange_getElem?_write {β : Type} (n : Nat) (a : Array β) (B : Nat → Nat → Prop)
    [∀ i t, Decidable (B i t)] (T : Nat → Option β) (f : Int → Array β → Array β)
    (hf : ∀ i : Nat, i < n → ∀ x : Array β, x.size = a.size →
      (∀ t, x[t]? = if ∃ j, j < i ∧ B j t then T t else a[t]?) →
      (f i x).size = a.size ∧ ∀ t, (f i x)[t]? = if B i t then T t else x[t]?) :
    (Hax.foldRange 0 (n : Int) a f).size = a.size ∧ ∀ t,
      (Hax.foldRange 0 (n : Int) a f)[t]? = if ∃ j, j < n ∧ B j t then T t else a[t]? := by
  have h := foldRange_read_write (fun (y : Array β) (t : Nat) => y[t]?)
    (fun y => y.size = a.size) (fun _ => True) n B T a rfl f fun i hi x hx hr =>
      ⟨(hf i hi x hx fun t => hr t trivial).1, fun t _ => (hf i hi x hx fun t => hr t trivial).2 t⟩
  exact ⟨h.1, fun t => h.2 t trivial⟩

/-- The agreement rule at `getElem?`: a loop whose step `b < n` keeps the size and takes
agreement with `T` on `S b` to agreement on `S (b + 1)` ends with agreement on `S n`. -/
theorem foldRange_getElem?_agree {β : Type} (n : Nat) (a : Array β) (S : Nat → Nat → Prop)
    (T : Nat → Option β) (h0 : ∀ t, S 0 t → a[t]? = T t) (f : Int → Array β → Array β)
    (hf : ∀ b : Nat, b < n → ∀ y : Array β, y.size = a.size → (∀ t, S b t → y[t]? = T t) →
      (f b y).size = a.size ∧ ∀ t, S (b + 1) t → (f b y)[t]? = T t) :
    (Hax.foldRange 0 (n : Int) a f).size = a.size ∧
      ∀ t, S n t → (Hax.foldRange 0 (n : Int) a f)[t]? = T t :=
  foldRange_read_agree (fun (y : Array β) (t : Nat) => y[t]?) (fun y => y.size = a.size) n T S a
    rfl h0 f hf

/-- The sum rule at `getD`: a loop whose step `i < n` keeps the size and adds `d i t` to entry
`t` ends with the initial entries plus the sums of the `d i t`, `i < n`. -/
theorem foldRange_getD_add {β : Type} [AddCommMonoid β] (n : Nat) (a : Array β)
    (d : Nat → Nat → β) (f : Int → Array β → Array β)
    (hf : ∀ i : Nat, i < n → ∀ x : Array β, x.size = a.size →
      (f i x).size = a.size ∧ ∀ t, (f i x).getD t 0 = x.getD t 0 + d i t) :
    (Hax.foldRange 0 (n : Int) a f).size = a.size ∧ ∀ t,
      (Hax.foldRange 0 (n : Int) a f).getD t 0 = a.getD t 0 + ∑ i ∈ Finset.range n, d i t := by
  have h := foldRange_read_add_finset (fun (y : Array β) (t : Nat) => y.getD t 0)
    (fun y => y.size = a.size) (fun _ => True) n d a rfl f fun i hi x hx =>
      ⟨(hf i hi x hx).1, fun t _ => (hf i hi x hx).2 t⟩
  exact ⟨h.1, fun t => h.2 t trivial⟩

/-! ## The reader `bitAt` -/

/-- The write rule at `bitAt`: a loop whose step `i < n` keeps `J` and, on a state holding `T`
at the bits written so far and the initial bits elsewhere, writes `T k` at the bits `B i k` ends
with `T` at the bits `B j k`, `j < n`, and the initial bits elsewhere. An or-write of bit `p`
into a bit that the hypothesis shows clear is an instance. -/
theorem foldRange_bitAt_write (J : Array Int → Prop) (D : Nat → Prop) (n : Nat)
    (B : Nat → Nat → Prop) [∀ i k, Decidable (B i k)] (T : Nat → Bool) (a : Array Int)
    (ha : J a) (f : Int → Array Int → Array Int)
    (hf : ∀ i : Nat, i < n → ∀ x, J x →
      (∀ k, D k → bitAt x k = if ∃ j, j < i ∧ B j k then T k else bitAt a k) →
      J (f i x) ∧ ∀ k, D k → bitAt (f i x) k = if B i k then T k else bitAt x k) :
    J (Hax.foldRange 0 (n : Int) a f) ∧ ∀ k, D k →
      bitAt (Hax.foldRange 0 (n : Int) a f) k =
        if ∃ j, j < n ∧ B j k then T k else bitAt a k :=
  foldRange_read_write bitAt J D n B T a ha f hf

/-- The agreement rule at `bitAt`: a loop whose step `b < n` keeps `J` and takes agreement with
`T` on the bits `S b` to agreement on `S (b + 1)` ends with agreement on `S n`. -/
theorem foldRange_bitAt_agree (J : Array Int → Prop) (n : Nat) (S : Nat → Nat → Prop)
    (T : Nat → Bool) (a : Array Int) (ha : J a) (h0 : ∀ k, S 0 k → bitAt a k = T k)
    (f : Int → Array Int → Array Int)
    (hf : ∀ b : Nat, b < n → ∀ y, J y → (∀ k, S b k → bitAt y k = T k) →
      J (f b y) ∧ ∀ k, S (b + 1) k → bitAt (f b y) k = T k) :
    J (Hax.foldRange 0 (n : Int) a f) ∧
      ∀ k, S n k → bitAt (Hax.foldRange 0 (n : Int) a f) k = T k :=
  foldRange_read_agree bitAt J n T S a ha h0 f hf

/-- The sum rule at `bitAt` over `ZMod 2`: a loop whose step `i < n` keeps `J` and xors `d i k`
into bit `k` ends with the initial bit plus the sum of the `d i k`, `i < n`, in `ZMod 2`. -/
theorem foldRange_bitAt_xor (J : Array Int → Prop) (D : Nat → Prop) (n : Nat)
    (d : Nat → Nat → Bool) (a : Array Int) (ha : J a) (f : Int → Array Int → Array Int)
    (hf : ∀ i : Nat, i < n → ∀ x, J x → J (f i x) ∧
      ∀ k, D k → bitAt (f i x) k = (bitAt x k ^^ d i k)) :
    J (Hax.foldRange 0 (n : Int) a f) ∧ ∀ k, D k →
      bitZ (bitAt (Hax.foldRange 0 (n : Int) a f) k) =
        bitZ (bitAt a k) + ∑ i ∈ Finset.range n, bitZ (d i k) :=
  foldRange_read_add_finset (fun y k => bitZ (bitAt y k)) J D n (fun i k => bitZ (d i k)) a ha f
    fun i hi x hx => ⟨(hf i hi x hx).1, fun k hk => by rw [(hf i hi x hx).2 k hk, bitZ_xor]⟩

end CatCryptCore.Crypto.FoldRangeRead
