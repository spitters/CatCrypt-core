/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Transfer.Base.Related
public import Transfer.Statements.ParamTransfer

/-!
# Bit codecs on word arrays

A value of a type `α` is encoded as a bit string of fixed length through a `Codec`: the bit
string of each value, with a left inverse. A bit string of length `n` is stored in the array of
`⌈n / 64⌉` words (`Array Int`) whose word `k` holds the bits `64 k .. 64 k + 63`, bit `i` at
bit `i % 64`: eight bytes per 64-bit word, little-endian, the layout of a word-packed extraction.

Codecs are closed under maps with a left inverse, pairs, functions on `Fin m` and zero padding,
and contain bit vectors and strings over `GF(2)`.

The encoding is a `ParamTransfer` relation: `Codec.toParam` is the graph `encode a = w`, with
the encoding as forward map and the decoding as backward map, and `Codec.toDecParam` the graph
`decode w = a`, whose backward and forward maps give the `∀`-rule domains of the two directions
of `Codec.forall_iff`. The
`Related` instances for `map`, `prod`, `pi` and `pad` compute the bit string of a composite
value from the bit strings of its components by instance resolution.

## Main definitions

* `bitsNat`, `wordsOfBits`, `bitAt`, `readBits`: bit strings, numbers and word arrays.
* `piBits`, `padBits`: the bit string of a family of bit strings, and zero padding.
* `Codec`, `Codec.encode`, `Codec.decode`: bit codecs and their word arrays.
* `Codec.bits`, `Codec.zbits`, `Codec.bitVec`, `Codec.map`, `Codec.prod`, `Codec.pi`,
  `Codec.pad`: the codec constructors.
* `Codec.toParam`, `Codec.toDecParam`: the encoder and decoder graphs as `Param` relations.

## Main results

* `readBits_wordsOfBits`: reading a word array of a bit string returns the bit string.
* `Codec.decode_encode`: decoding inverts encoding.
* `Codec.forall_iff`: a statement over all values holds iff it holds at the decoding of every
  word array, both directions through `forallTransfer`.
* `Codec.relatedEncode`, `Codec.relatedMap`, `Codec.relatedProd`, `Codec.relatedPi`,
  `Codec.relatedPad`: the `Related` instances of the encodings.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCryptCore.Crypto.WordCodec

open Transfer Transfer.Param

/-! ## Bits and words -/

/-- The natural number with binary digits `l`, least significant first. -/
def bitsNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsNat l

/-- Bit `i` of `bitsNat l` is entry `i` of `l` (`false` past the end). -/
theorem testBit_bitsNat (l : List Bool) (i : ℕ) : (bitsNat l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitsNat]
  | cons b l ih =>
    cases i with
    | zero => cases b <;> simp [bitsNat, Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      cases b
      · simp [bitsNat]
      · simp [bitsNat]; omega

/-- The word array of a bit string: word `k` holds bits `64 k .. 64 k + 63`. -/
def wordsOfBits {n : ℕ} (v : Fin n → Bool) : Array Int :=
  Array.ofFn (n := (n + 63) / 64) fun k =>
    ((bitsNat (List.ofFn fun i : Fin 64 =>
      if h : k.1 * 64 + i.1 < n then v ⟨k.1 * 64 + i.1, h⟩ else false) : ℕ) : Int)

/-- Bit `k` of a word array: bit `k % 64` of word `k / 64` (`false` past the end). -/
def bitAt (w : Array Int) (k : ℕ) : Bool := (w.getD (k / 64) 0).toNat.testBit (k % 64)

/-- The `n` bits of a word array from bit `off` on. -/
def readBits (w : Array Int) (off n : ℕ) : Fin n → Bool := fun i => bitAt w (off + i)

/-- Bit `k < n` of the word array of a bit string `v` of length `n` is `v k`. -/
theorem bitAt_wordsOfBits {n : ℕ} (v : Fin n → Bool) (k : ℕ) (hk : k < n) :
    bitAt (wordsOfBits v) k = v ⟨k, hk⟩ := by
  have h1 : k / 64 < (n + 63) / 64 := by omega
  have h2 : k % 64 < 64 := Nat.mod_lt _ (by omega)
  have h3 : k / 64 * 64 + k % 64 = k := by omega
  unfold bitAt wordsOfBits
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [h1, dite_true, Option.getD_some, Int.toNat_natCast, testBit_bitsNat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [h2, h3, hk]

/-- Reading the first `n` bits of the word array of a bit string returns the bit string. -/
theorem readBits_wordsOfBits {n : ℕ} (v : Fin n → Bool) :
    readBits (wordsOfBits v) 0 n = v := by
  funext i
  simp only [readBits, Nat.zero_add]
  exact bitAt_wordsOfBits v i i.isLt

/-- The bit of an element of `GF(2)`. -/
def zbit (z : ZMod 2) : Bool := z == 1

/-- The element of `GF(2)` of a bit. -/
def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `bitZ` inverts `zbit`. -/
theorem bitZ_zbit (z : ZMod 2) : bitZ (zbit z) = z := by
  fin_cases z <;> rfl

/-- The bit string of a family of `m` bit strings of length `n`: string `i` at bits
`i · n ..`. -/
def piBits {m n : ℕ} (v : Fin m → Fin n → Bool) : Fin (m * n) → Bool :=
  fun k => v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- A bit string of length `n` padded with zero bits to length `m`. -/
def padBits {n : ℕ} (m : ℕ) (v : Fin n → Bool) : Fin m → Bool :=
  fun i => if h : i.1 < n then v ⟨i.1, h⟩ else false

/-! ## Codecs -/

/-- A codec of `α`: a bit string of length `n` for each value, with a left inverse. -/
structure Codec (α : Type) where
  /-- The length of the bit strings. -/
  n : ℕ
  /-- The bit string of a value. -/
  toBits : α → Fin n → Bool
  /-- The value of a bit string. -/
  ofBits : (Fin n → Bool) → α
  /-- `ofBits` is a left inverse of `toBits`. -/
  ofBits_toBits : ∀ a, ofBits (toBits a) = a

namespace Codec

variable {α β : Type}

/-- The word array of a value. -/
def encode (A : Codec α) (a : α) : Array Int := wordsOfBits (A.toBits a)

/-- The value of a word array, read from bit `0`. -/
def decode (A : Codec α) (w : Array Int) : α := A.ofBits (readBits w 0 A.n)

/-- Decoding inverts encoding. -/
theorem decode_encode (A : Codec α) (a : α) : A.decode (A.encode a) = a := by
  simp only [decode, encode, readBits_wordsOfBits, A.ofBits_toBits]

/-- Bit strings. -/
def bits (n : ℕ) : Codec (Fin n → Bool) where
  n := n
  toBits := id
  ofBits := id
  ofBits_toBits _ := rfl

/-- Strings over `GF(2)`. -/
def zbits (n : ℕ) : Codec (Fin n → ZMod 2) where
  n := n
  toBits v i := zbit (v i)
  ofBits v i := bitZ (v i)
  ofBits_toBits v := funext fun i => bitZ_zbit (v i)

/-- A codec carried along a map with a left inverse. -/
@[implicit_reducible]
def map (A : Codec β) (f : α → β) (g : β → α) (h : ∀ a, g (f a) = a) : Codec α where
  n := A.n
  toBits a := A.toBits (f a)
  ofBits v := g (A.ofBits v)
  ofBits_toBits a := by
    simp only [A.ofBits_toBits, h]

/-- Pairs: the bits of the first component, then those of the second. -/
@[implicit_reducible]
def prod (A : Codec α) (B : Codec β) : Codec (α × β) where
  n := A.n + B.n
  toBits p := Fin.append (A.toBits p.1) (B.toBits p.2)
  ofBits v := (A.ofBits fun i => v (Fin.castAdd B.n i), B.ofBits fun i => v (Fin.natAdd A.n i))
  ofBits_toBits p := by
    obtain ⟨a, b⟩ := p
    simp only [Fin.append_left, Fin.append_right, A.ofBits_toBits, B.ofBits_toBits]

/-- Functions on `Fin m`: the value at `i` at the bits `i · A.n ..`. -/
@[implicit_reducible]
def pi (m : ℕ) (A : Codec α) : Codec (Fin m → α) where
  n := m * A.n
  toBits f k := A.toBits (f (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  ofBits v i := A.ofBits fun j => v (finProdFinEquiv (i, j))
  ofBits_toBits f := by
    funext i
    simp only [Equiv.symm_apply_apply, A.ofBits_toBits]

/-- Padding to `m ≥ A.n` bits with zero bits. -/
@[implicit_reducible]
def pad (A : Codec α) (m : ℕ) (hm : A.n ≤ m) : Codec α where
  n := m
  toBits a i := if h : i.1 < A.n then A.toBits a ⟨i.1, h⟩ else false
  ofBits v := A.ofBits fun i => v (Fin.castLE hm i)
  ofBits_toBits a := by
    simp only [Fin.val_castLE, Fin.is_lt, dite_true, Fin.eta, A.ofBits_toBits]

/-- Bit vectors, least significant bit first. -/
def bitVec (w : ℕ) : Codec (BitVec w) where
  n := w
  toBits x i := x.getLsbD i
  ofBits v := BitVec.ofNat w (bitsNat (List.ofFn v))
  ofBits_toBits x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ofNat, testBit_bitsNat, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]

/-! ## The codec as a `Param` relation -/

/-- The encoder graph `encode a = w` of a codec, as a `Param .map3 .map2b`: forward map the
encoding (the graph, both inclusions), backward map the decoding, which takes every related word
array to its value. -/
def toParam (A : Codec α) : Param .map3 .map2b α (Array Int) where
  R a w := A.encode a = w
  fwd := ⟨A.encode, fun _ _ h => h, fun _ _ h => h⟩
  bwd := ⟨A.decode, fun w a (h : A.encode a = w) => by subst h; exact A.decode_encode a⟩

/-- The decoder graph `decode w = a` of a codec, as a `Param .map2a .map3`: forward map the
encoding, whose graph lies in the relation, backward map the decoding (the graph, both
inclusions). -/
def toDecParam (A : Codec α) : Param .map2a .map3 α (Array Int) where
  R a w := A.decode w = a
  fwd := ⟨A.encode, fun a w (h : A.encode a = w) => by subst h; exact A.decode_encode a⟩
  bwd := ⟨A.decode, fun _ _ h => h, fun _ _ h => h⟩

/-- The relation of `toParam` is the encoder graph (the unfolding lemma of `toParam`). -/
theorem toParam_R (A : Codec α) (a : α) (w : Array Int) : A.toParam.R a w ↔ A.encode a = w :=
  Iff.rfl

/-- The relation of `toDecParam` is the decoder graph (the unfolding lemma of `toDecParam`). -/
theorem toDecParam_R (A : Codec α) (a : α) (w : Array Int) :
    A.toDecParam.R a w ↔ A.decode w = a :=
  Iff.rfl

/-- The encoder graph is contained in the decoder graph. -/
theorem toDecParam_R_of_toParam_R (A : Codec α) {a : α} {w : Array Int}
    (h : A.toParam.R a w) : A.toDecParam.R a w := by
  change A.encode a = w at h
  subst h
  exact A.decode_encode a

/-- A statement over all values holds iff it holds at the decoding of every word array, both
directions by `forallTransfer` at the decoder graph `toDecParam`: forward with its backward map
`decode`, backward with its forward map `encode`. -/
theorem forall_iff (A : Codec α) (Q : α → Prop) : (∀ a, Q a) ↔ ∀ w, Q (A.decode w) := by
  constructor
  · intro hQ w
    exact forallTransfer (P := Q) (P' := fun w => Q (A.decode w))
      ⟨A.toDecParam.R, ⟨⟩, Map3Has.toMap2a A.toDecParam.bwd⟩
      (fun a w (h : A.decode w = a) hQa => by rw [h]; exact hQa) hQ w
  · intro hQ a
    exact forallTransfer (P := fun w => Q (A.decode w)) (P' := Q)
      ⟨symRel A.toDecParam.R, ⟨⟩, A.toDecParam.fwd⟩
      (fun w a (h : A.decode w = a) hQw => by rw [← h]; exact hQw) hQ a

/-! ## `Related` instances

The bit string of a composite value is computed from the bit strings of its components; the
instance `relatedEncode` moves a bit-string relation to the word array. -/

/-- The word array of a related bit string is the encoding. -/
instance relatedEncode (A : Codec α) (a : α) (v : Fin A.n → Bool) [h : Related A.toBits a v] :
    Related A.encode a (wordsOfBits v) where
  rel := by unfold encode; rw [h.rel]

/-- The bits of a value along a map are the bits of its image. -/
instance relatedMap (A : Codec β) (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) (a : α)
    (v : Fin A.n → Bool) [h : Related A.toBits (f a) v] :
    Related (A.map f g hgf).toBits a v where
  rel := h.rel

/-- The bits of a pair are the bits of the first component, then those of the second. -/
instance relatedProd (A : Codec α) (B : Codec β) (a : α) (b : β) (v : Fin A.n → Bool)
    (u : Fin B.n → Bool) [ha : Related A.toBits a v] [hb : Related B.toBits b u] :
    Related (A.prod B).toBits (a, b) (Fin.append v u) where
  rel := by
    change Fin.append (A.toBits a) (B.toBits b) = _
    rw [ha.rel, hb.rel]

/-- The bits of a function on `Fin m`: the bits of the value at `i` at the bits `i · A.n ..`. -/
instance relatedPi (m : ℕ) (A : Codec α) (f : Fin m → α) (v : Fin m → Fin A.n → Bool)
    [h : ∀ i, Related A.toBits (f i) (v i)] : Related (pi m A).toBits f (piBits v) where
  rel := by
    funext k
    exact congrFun (h _).rel _

/-- The bits of a padded value: its bits, then zero bits. -/
instance relatedPad (A : Codec α) (m : ℕ) (hm : A.n ≤ m) (a : α) (v : Fin A.n → Bool)
    [hr : Related A.toBits a v] : Related (A.pad m hm).toBits a (padBits m v) where
  rel := by
    funext i
    change (if h : i.1 < A.n then A.toBits a ⟨i.1, h⟩ else false) = _
    rw [hr.rel]
    rfl

/-- Instance resolution: the word array of a pair from the bits of its components. -/
example {α β : Type} (A : Codec α) (B : Codec β) (a : α) (b : β) (va : Fin A.n → Bool)
    (vb : Fin B.n → Bool) [Related A.toBits a va] [Related B.toBits b vb] :
    Related (A.prod B).encode (a, b) (wordsOfBits (Fin.append va vb)) :=
  inferInstance

/-- Instance resolution: the word array of a function on `Fin k` of padded values from the bits
of its values. -/
example {α : Type} (A : Codec α) (m k : ℕ) (hm : A.n ≤ m) (f : Fin k → α)
    (v : Fin k → Fin A.n → Bool) [∀ i, Related A.toBits (f i) (v i)] :
    Related (pi k (A.pad m hm)).encode f (wordsOfBits (piBits fun i => padBits m (v i))) :=
  inferInstance

/-- Instance resolution at concrete codecs: the word array of a pair of a string over `GF(2)`
and a function on `Fin 2` of padded strings over `GF(2)`. -/
example (x : Fin 3 → ZMod 2) (y : Fin 2 → Fin 5 → ZMod 2) (h : (zbits 5).n ≤ 8) :
    Related (prod (zbits 3) (pi 2 ((zbits 5).pad 8 h))).encode (x, y)
      (wordsOfBits (Fin.append ((zbits 3).toBits x)
        (piBits fun i => padBits 8 ((zbits 5).toBits (y i))))) :=
  inferInstance

end Codec

end CatCryptCore.Crypto.WordCodec
