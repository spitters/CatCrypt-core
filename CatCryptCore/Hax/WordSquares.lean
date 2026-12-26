/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.RuntimeW
public import CatCryptCore.Hax.HaxTransfer

/-!
# Transfer squares of the word-level runtime

The equations of `HaxLean.RuntimeW` as squares of the guarded descent `param_guard`, so that
`hax_transfer` relates a function over machine words and byte buffers to the extracted function
over `Int` and `Array Int`. The `comm` field of such a square is one lemma of that module. The
squares of numeral indices, of index addition and of the zero words are proved here.

## Encodings

* Words use `Hax.W.encU8`, `encU32`, `encU64` and, at every width, `encBV`.
* Buffers use `Hax.W.encBytes` and word arrays use `Hax.W.encArr`.
* Comparisons have the result encoding `id`. Their model side is `decide (a < b)` or its
  siblings, which the descent does not split into a function and two arguments; use them by
  `rcongrFun2On` or by their `comm` field.
* A `Nat` index is encoded by the cast into `Int`, written `(Nat.cast : Nat → Int)`.

A checked operation is a guarded square. Wrapping and checked addition have the same word
operation `(· + ·)`; the two squares differ in the extracted operation
(`Hax.wrapping_add_w w` and `Hax.add`), which the goal of the descent determines.

## Counted loops

`Hax.W.rcongrFoldRangeN` is the loop rule: a body square under an invariant gives the loop
square. The tactic `hax_fold (inv := P)` applies it and descends into the body.
-/

@[expose] public section

set_option autoImplicit false

namespace Hax.W

open Transfer

/-! ## Indices -/

/-- The zero index. -/
instance natZeroRelated : Related (Nat.cast : Nat → Int) 0 0 := ⟨rfl⟩

/-- The index one. -/
instance natOneRelated : Related (Nat.cast : Nat → Int) 1 1 := ⟨rfl⟩

/-- A numeral index at least two. -/
instance natNumeralRelated (n : Nat) :
    Related (Nat.cast : Nat → Int) (OfNat.ofNat (n + 2)) (OfNat.ofNat (n + 2)) := ⟨rfl⟩

/-- Index addition. -/
instance natAddSquare :
    RelatedFun2 (Nat.cast : Nat → Int) Nat.cast (Nat.cast : Nat → Int) (· + ·) Hax.add :=
  ⟨fun a b => Int.natCast_add a b⟩

/-- Reduction of a natural number modulo `2 ^ w`. -/
instance mod2wSquare (w : Nat) :
    RelatedFun (Nat.cast : Nat → Int) (Nat.cast : Nat → Int) (· % 2 ^ w) (Hax.mod2w w) :=
  ⟨fun n => (mod2w_natCast w n).symm⟩

/-! ## Words of every width -/

section Generic

variable (w : Nat)

/-- Wrapping addition. -/
instance bvWrappingAddSquare :
    RelatedFun2 (@encBV w) encBV encBV (· + ·) (Hax.wrapping_add_w w) :=
  ⟨encBV_wrapping_add⟩

/-- Wrapping subtraction. -/
instance bvWrappingSubSquare :
    RelatedFun2 (@encBV w) encBV encBV (· - ·) (Hax.wrapping_sub_w w) :=
  ⟨encBV_wrapping_sub⟩

/-- Checked addition. -/
instance bvAddSquare :
    RelatedFun2On (@encBV w) encBV encBV (fun a b => a.toNat + b.toNat < 2 ^ w)
      (· + ·) Hax.add :=
  ⟨encBV_add⟩

/-- Checked subtraction. -/
instance bvSubSquare :
    RelatedFun2On (@encBV w) encBV encBV (fun a b => b.toNat ≤ a.toNat) (· - ·) Hax.sub :=
  ⟨encBV_sub⟩

/-- Checked multiplication. -/
instance bvMulSquare :
    RelatedFun2On (@encBV w) encBV encBV (fun a b => a.toNat * b.toNat < 2 ^ w)
      (· * ·) Hax.mul :=
  ⟨encBV_mul⟩

/-- Bitwise and. -/
instance bvAndSquare : RelatedFun2 (@encBV w) encBV encBV (· &&& ·) (Hax.bitand_w w) :=
  ⟨encBV_and⟩

/-- Bitwise or. -/
instance bvOrSquare : RelatedFun2 (@encBV w) encBV encBV (· ||| ·) (Hax.bitor_w w) :=
  ⟨encBV_or⟩

/-- Bitwise exclusive or. -/
instance bvXorSquare : RelatedFun2 (@encBV w) encBV encBV (· ^^^ ·) (Hax.bitxor_w w) :=
  ⟨encBV_xor⟩

/-- Bitwise complement. -/
instance bvNotSquare : RelatedFun (@encBV w) encBV (~~~ ·) (Hax.bitnot_w w) :=
  ⟨encBV_not⟩

/-- Right shift by a natural number. -/
instance bvShrSquare :
    RelatedFun2 (@encBV w) (Nat.cast : Nat → Int) encBV (· >>> ·) (Hax.shr_w w) :=
  ⟨encBV_shr⟩

/-- Left shift by a natural number. -/
instance bvShlSquare :
    RelatedFun2 (@encBV w) (Nat.cast : Nat → Int) encBV (· <<< ·) (Hax.shl_w w) :=
  ⟨encBV_shl⟩

/-- Change of width. -/
instance bvSetWidthSquare (v : Nat) :
    RelatedFun (@encBV w) encBV (BitVec.setWidth v) (Hax.castVal_w v) :=
  ⟨fun x => encBV_setWidth x v⟩

/-- The word of a natural number. -/
instance bvOfNatSquare :
    RelatedFun (Nat.cast : Nat → Int) encBV (BitVec.ofNat w) (Hax.castVal_w w) :=
  ⟨encBV_ofNat⟩

end Generic

/-! ## Words of 8 bits -/

/-- The zero byte. -/
instance u8ZeroRelated : Related encU8 0 0 := ⟨rfl⟩

/-- Wrapping addition. -/
instance u8WrappingAddSquare :
    RelatedFun2 encU8 encU8 encU8 (· + ·) (Hax.wrapping_add_w 8) := ⟨enc_wrapping_add8⟩

/-- Wrapping subtraction. -/
instance u8WrappingSubSquare :
    RelatedFun2 encU8 encU8 encU8 (· - ·) (Hax.wrapping_sub_w 8) := ⟨enc_wrapping_sub8⟩

/-- Checked addition. -/
instance u8AddSquare : RelatedFun2On encU8 encU8 encU8
    (fun a b => a.toNat + b.toNat < 2 ^ 8) (· + ·) Hax.add := ⟨enc_add8⟩

/-- Checked subtraction. -/
instance u8SubSquare : RelatedFun2On encU8 encU8 encU8
    (fun a b => b.toNat ≤ a.toNat) (· - ·) Hax.sub := ⟨enc_sub8⟩

/-- Checked multiplication. -/
instance u8MulSquare : RelatedFun2On encU8 encU8 encU8
    (fun a b => a.toNat * b.toNat < 2 ^ 8) (· * ·) Hax.mul := ⟨enc_mul8⟩

/-- Bitwise and. -/
instance u8AndSquare : RelatedFun2 encU8 encU8 encU8 (· &&& ·) (Hax.bitand_w 8) := ⟨enc_and8⟩

/-- Bitwise or. -/
instance u8OrSquare : RelatedFun2 encU8 encU8 encU8 (· ||| ·) (Hax.bitor_w 8) := ⟨enc_or8⟩

/-- Bitwise exclusive or. -/
instance u8XorSquare : RelatedFun2 encU8 encU8 encU8 (· ^^^ ·) (Hax.bitxor_w 8) := ⟨enc_xor8⟩

/-- Bitwise complement. -/
instance u8NotSquare : RelatedFun encU8 encU8 (~~~ ·) (Hax.bitnot_w 8) := ⟨enc_not8⟩

/-- Right shift by less than the width. -/
instance u8ShrSquare : RelatedFun2On encU8 encU8 encU8
    (fun _ b => b.toNat < 8) (· >>> ·) (Hax.shr_w 8) := ⟨enc_shr8⟩

/-- Left shift by less than the width. -/
instance u8ShlSquare : RelatedFun2On encU8 encU8 encU8
    (fun _ b => b.toNat < 8) (· <<< ·) (Hax.shl_w 8) := ⟨enc_shl8⟩

/-- Strict comparison. -/
instance u8LtSquare : RelatedFun2 encU8 encU8 (id : Bool → Bool)
    (fun a b => decide (a < b)) Hax.lt := ⟨enc_lt8⟩

/-- Comparison. -/
instance u8LeSquare : RelatedFun2 encU8 encU8 (id : Bool → Bool)
    (fun a b => decide (a ≤ b)) Hax.le := ⟨enc_le8⟩

/-- Reversed strict comparison. -/
instance u8GtSquare : RelatedFun2 encU8 encU8 (id : Bool → Bool)
    (fun a b => decide (a > b)) Hax.gt := ⟨enc_gt8⟩

/-- Reversed comparison. -/
instance u8GeSquare : RelatedFun2 encU8 encU8 (id : Bool → Bool)
    (fun a b => decide (a ≥ b)) Hax.ge := ⟨enc_ge8⟩

/-- Equality. -/
instance u8BeqSquare :
    RelatedFun2 encU8 encU8 (id : Bool → Bool) (· == ·) Hax.beq := ⟨enc_beq8⟩

/-- Inequality. -/
instance u8BneSquare :
    RelatedFun2 encU8 encU8 (id : Bool → Bool) (· != ·) Hax.bne := ⟨enc_bne8⟩

/-- The byte of a natural number. -/
instance u8OfNatSquare :
    RelatedFun (Nat.cast : Nat → Int) encU8 UInt8.ofNat (Hax.castVal_w 8) := ⟨enc_ofNat8⟩

/-! ## Words of 32 bits -/

/-- The zero 32-bit word. -/
instance u32ZeroRelated : Related encU32 0 0 := ⟨rfl⟩

/-- Wrapping addition. -/
instance u32WrappingAddSquare :
    RelatedFun2 encU32 encU32 encU32 (· + ·) (Hax.wrapping_add_w 32) := ⟨enc_wrapping_add32⟩

/-- Wrapping subtraction. -/
instance u32WrappingSubSquare :
    RelatedFun2 encU32 encU32 encU32 (· - ·) (Hax.wrapping_sub_w 32) := ⟨enc_wrapping_sub32⟩

/-- Checked addition. -/
instance u32AddSquare : RelatedFun2On encU32 encU32 encU32
    (fun a b => a.toNat + b.toNat < 2 ^ 32) (· + ·) Hax.add := ⟨enc_add32⟩

/-- Checked subtraction. -/
instance u32SubSquare : RelatedFun2On encU32 encU32 encU32
    (fun a b => b.toNat ≤ a.toNat) (· - ·) Hax.sub := ⟨enc_sub32⟩

/-- Checked multiplication. -/
instance u32MulSquare : RelatedFun2On encU32 encU32 encU32
    (fun a b => a.toNat * b.toNat < 2 ^ 32) (· * ·) Hax.mul := ⟨enc_mul32⟩

/-- Bitwise and. -/
instance u32AndSquare :
    RelatedFun2 encU32 encU32 encU32 (· &&& ·) (Hax.bitand_w 32) := ⟨enc_and32⟩

/-- Bitwise or. -/
instance u32OrSquare :
    RelatedFun2 encU32 encU32 encU32 (· ||| ·) (Hax.bitor_w 32) := ⟨enc_or32⟩

/-- Bitwise exclusive or. -/
instance u32XorSquare :
    RelatedFun2 encU32 encU32 encU32 (· ^^^ ·) (Hax.bitxor_w 32) := ⟨enc_xor32⟩

/-- Bitwise complement. -/
instance u32NotSquare : RelatedFun encU32 encU32 (~~~ ·) (Hax.bitnot_w 32) := ⟨enc_not32⟩

/-- Right shift by less than the width. -/
instance u32ShrSquare : RelatedFun2On encU32 encU32 encU32
    (fun _ b => b.toNat < 32) (· >>> ·) (Hax.shr_w 32) := ⟨enc_shr32⟩

/-- Left shift by less than the width. -/
instance u32ShlSquare : RelatedFun2On encU32 encU32 encU32
    (fun _ b => b.toNat < 32) (· <<< ·) (Hax.shl_w 32) := ⟨enc_shl32⟩

/-- Strict comparison. -/
instance u32LtSquare : RelatedFun2 encU32 encU32 (id : Bool → Bool)
    (fun a b => decide (a < b)) Hax.lt := ⟨enc_lt32⟩

/-- Comparison. -/
instance u32LeSquare : RelatedFun2 encU32 encU32 (id : Bool → Bool)
    (fun a b => decide (a ≤ b)) Hax.le := ⟨enc_le32⟩

/-- Reversed strict comparison. -/
instance u32GtSquare : RelatedFun2 encU32 encU32 (id : Bool → Bool)
    (fun a b => decide (a > b)) Hax.gt := ⟨enc_gt32⟩

/-- Reversed comparison. -/
instance u32GeSquare : RelatedFun2 encU32 encU32 (id : Bool → Bool)
    (fun a b => decide (a ≥ b)) Hax.ge := ⟨enc_ge32⟩

/-- Equality. -/
instance u32BeqSquare :
    RelatedFun2 encU32 encU32 (id : Bool → Bool) (· == ·) Hax.beq := ⟨enc_beq32⟩

/-- Inequality. -/
instance u32BneSquare :
    RelatedFun2 encU32 encU32 (id : Bool → Bool) (· != ·) Hax.bne := ⟨enc_bne32⟩

/-- The 32-bit word of a natural number. -/
instance u32OfNatSquare :
    RelatedFun (Nat.cast : Nat → Int) encU32 UInt32.ofNat (Hax.castVal_w 32) := ⟨enc_ofNat32⟩

/-! ## Words of 64 bits -/

/-- The zero 64-bit word. -/
instance u64ZeroRelated : Related encU64 0 0 := ⟨rfl⟩

/-- Wrapping addition. -/
instance u64WrappingAddSquare :
    RelatedFun2 encU64 encU64 encU64 (· + ·) (Hax.wrapping_add_w 64) := ⟨enc_wrapping_add64⟩

/-- Wrapping subtraction. -/
instance u64WrappingSubSquare :
    RelatedFun2 encU64 encU64 encU64 (· - ·) (Hax.wrapping_sub_w 64) := ⟨enc_wrapping_sub64⟩

/-- Checked addition. -/
instance u64AddSquare : RelatedFun2On encU64 encU64 encU64
    (fun a b => a.toNat + b.toNat < 2 ^ 64) (· + ·) Hax.add := ⟨enc_add64⟩

/-- Checked subtraction. -/
instance u64SubSquare : RelatedFun2On encU64 encU64 encU64
    (fun a b => b.toNat ≤ a.toNat) (· - ·) Hax.sub := ⟨enc_sub64⟩

/-- Checked multiplication. -/
instance u64MulSquare : RelatedFun2On encU64 encU64 encU64
    (fun a b => a.toNat * b.toNat < 2 ^ 64) (· * ·) Hax.mul := ⟨enc_mul64⟩

/-- Bitwise and. -/
instance u64AndSquare :
    RelatedFun2 encU64 encU64 encU64 (· &&& ·) (Hax.bitand_w 64) := ⟨enc_and64⟩

/-- Bitwise or. -/
instance u64OrSquare :
    RelatedFun2 encU64 encU64 encU64 (· ||| ·) (Hax.bitor_w 64) := ⟨enc_or64⟩

/-- Bitwise exclusive or. -/
instance u64XorSquare :
    RelatedFun2 encU64 encU64 encU64 (· ^^^ ·) (Hax.bitxor_w 64) := ⟨enc_xor64⟩

/-- Bitwise complement. -/
instance u64NotSquare : RelatedFun encU64 encU64 (~~~ ·) (Hax.bitnot_w 64) := ⟨enc_not64⟩

/-- Right shift by less than the width. -/
instance u64ShrSquare : RelatedFun2On encU64 encU64 encU64
    (fun _ b => b.toNat < 64) (· >>> ·) (Hax.shr_w 64) := ⟨enc_shr64⟩

/-- Left shift by less than the width. -/
instance u64ShlSquare : RelatedFun2On encU64 encU64 encU64
    (fun _ b => b.toNat < 64) (· <<< ·) (Hax.shl_w 64) := ⟨enc_shl64⟩

/-- Strict comparison. -/
instance u64LtSquare : RelatedFun2 encU64 encU64 (id : Bool → Bool)
    (fun a b => decide (a < b)) Hax.lt := ⟨enc_lt64⟩

/-- Comparison. -/
instance u64LeSquare : RelatedFun2 encU64 encU64 (id : Bool → Bool)
    (fun a b => decide (a ≤ b)) Hax.le := ⟨enc_le64⟩

/-- Reversed strict comparison. -/
instance u64GtSquare : RelatedFun2 encU64 encU64 (id : Bool → Bool)
    (fun a b => decide (a > b)) Hax.gt := ⟨enc_gt64⟩

/-- Reversed comparison. -/
instance u64GeSquare : RelatedFun2 encU64 encU64 (id : Bool → Bool)
    (fun a b => decide (a ≥ b)) Hax.ge := ⟨enc_ge64⟩

/-- Equality. -/
instance u64BeqSquare :
    RelatedFun2 encU64 encU64 (id : Bool → Bool) (· == ·) Hax.beq := ⟨enc_beq64⟩

/-- Inequality. -/
instance u64BneSquare :
    RelatedFun2 encU64 encU64 (id : Bool → Bool) (· != ·) Hax.bne := ⟨enc_bne64⟩

/-- The 64-bit word of a natural number. -/
instance u64OfNatSquare :
    RelatedFun (Nat.cast : Nat → Int) encU64 UInt64.ofNat (Hax.castVal_w 64) := ⟨enc_ofNat64⟩

/-! ## Conversions between widths -/

/-- From 8 to 32 bits. -/
instance cast8To32Square :
    RelatedFun encU8 encU32 UInt8.toUInt32 (Hax.castVal_w 32) := ⟨enc_cast8_32⟩

/-- From 8 to 64 bits. -/
instance cast8To64Square :
    RelatedFun encU8 encU64 UInt8.toUInt64 (Hax.castVal_w 64) := ⟨enc_cast8_64⟩

/-- From 32 to 8 bits. -/
instance cast32To8Square :
    RelatedFun encU32 encU8 UInt32.toUInt8 (Hax.castVal_w 8) := ⟨enc_cast32_8⟩

/-- From 32 to 64 bits. -/
instance cast32To64Square :
    RelatedFun encU32 encU64 UInt32.toUInt64 (Hax.castVal_w 64) := ⟨enc_cast32_64⟩

/-- From 64 to 8 bits. -/
instance cast64To8Square :
    RelatedFun encU64 encU8 UInt64.toUInt8 (Hax.castVal_w 8) := ⟨enc_cast64_8⟩

/-- From 64 to 32 bits. -/
instance cast64To32Square :
    RelatedFun encU64 encU32 UInt64.toUInt32 (Hax.castVal_w 32) := ⟨enc_cast64_32⟩

/-! ## Bytes of words -/

/-- Little-endian bytes of a 32-bit word. -/
instance toLeBytes32Square :
    RelatedFun encU32 encBytes toLeBytes32 (Hax.to_le_bytes_w 32) := ⟨enc_toLeBytes32⟩

/-- Big-endian bytes of a 32-bit word. -/
instance toBeBytes32Square :
    RelatedFun encU32 encBytes toBeBytes32 (Hax.to_be_bytes_w 32) := ⟨enc_toBeBytes32⟩

/-- Little-endian bytes of a 64-bit word. -/
instance toLeBytes64Square :
    RelatedFun encU64 encBytes toLeBytes64 (Hax.to_le_bytes_w 64) := ⟨enc_toLeBytes64⟩

/-- Big-endian bytes of a 64-bit word. -/
instance toBeBytes64Square :
    RelatedFun encU64 encBytes toBeBytes64 (Hax.to_be_bytes_w 64) := ⟨enc_toBeBytes64⟩

/-- The 32-bit word of 4 little-endian bytes. -/
instance fromLeBytes32Square : RelatedFunOn encBytes encU32 (fun a => a.size = 4)
    fromLeBytes32 (Hax.from_le_bytes_w 32) := ⟨enc_fromLeBytes32⟩

/-- The 32-bit word of 4 big-endian bytes. -/
instance fromBeBytes32Square : RelatedFunOn encBytes encU32 (fun a => a.size = 4)
    fromBeBytes32 (Hax.from_be_bytes_w 32) := ⟨enc_fromBeBytes32⟩

/-- The 64-bit word of 8 little-endian bytes. -/
instance fromLeBytes64Square : RelatedFunOn encBytes encU64 (fun a => a.size = 8)
    fromLeBytes64 (Hax.from_le_bytes_w 64) := ⟨enc_fromLeBytes64⟩

/-- The 64-bit word of 8 big-endian bytes. -/
instance fromBeBytes64Square : RelatedFunOn encBytes encU64 (fun a => a.size = 8)
    fromBeBytes64 (Hax.from_be_bytes_w 64) := ⟨enc_fromBeBytes64⟩

/-! ## Byte buffers -/

/-- A constant buffer. -/
instance repeatBSquare :
    RelatedFun2 encU8 (Nat.cast : Nat → Int) encBytes repeatB Hax.repeat_ := ⟨enc_repeatB⟩

/-- Reading a byte in range. -/
instance bytesGetSquare : RelatedFun2On encBytes (Nat.cast : Nat → Int) encU8
    (fun a i => i < a.size) ByteArray.get! Hax.index := ⟨enc_get⟩

/-- Writing a byte. -/
instance bytesSetSquare : RelatedFun3 encBytes (Nat.cast : Nat → Int) encU8 encBytes
    ByteArray.set! Hax.array_update := ⟨enc_set⟩

/-- A range of a buffer. -/
instance bytesExtractSquare : RelatedFun3 encBytes (Nat.cast : Nat → Int) Nat.cast encBytes
    ByteArray.extract Hax.slice_range := ⟨enc_extract⟩

/-- A prefix of a buffer. -/
instance bytesSliceToSquare : RelatedFun2 encBytes (Nat.cast : Nat → Int) encBytes
    (fun a n => a.extract 0 n) Hax.slice_to := ⟨enc_extract_to⟩

/-- A suffix of a buffer. -/
instance bytesSliceFromSquare : RelatedFun2 encBytes (Nat.cast : Nat → Int) encBytes
    (fun a n => a.extract n a.size) Hax.slice_from := ⟨enc_extract_from⟩

/-- Truncation of a buffer. -/
instance bytesTruncateSquare : RelatedFun2 encBytes (Nat.cast : Nat → Int) encBytes
    (fun a n => a.extract 0 n) Hax.truncate := ⟨enc_extract_truncate⟩

/-- Appending a slice. -/
instance bytesAppendSquare :
    RelatedFun2 encBytes encBytes encBytes (· ++ ·) Hax.extend_from_slice := ⟨enc_append⟩

/-- Appending a byte. -/
instance bytesPushSquare :
    RelatedFun2 encBytes encU8 encBytes ByteArray.push Hax.push := ⟨enc_push⟩

/-- Equality of buffers. -/
instance bytesBeqSquare :
    RelatedFun2 encBytes encBytes (id : Bool → Bool) (· == ·) Hax.beq := ⟨beq_encBytes⟩

/-- The length of a buffer. -/
instance bytesLenSquare :
    RelatedFun encBytes (Nat.cast : Nat → Int) ByteArray.size Hax.array_len :=
  ⟨fun a => (array_len_encBytes a).symm⟩

/-! ## Word arrays -/

section Arrays

variable {α β : Type}

/-- Reading in range. -/
instance arrGetSquare [Inhabited α] [Inhabited β] (e : α → β) :
    RelatedFun2On (encArr e) (Nat.cast : Nat → Int) e (fun a i => i < a.size)
      (fun a i => a[i]!) Hax.index := ⟨encArr_get e⟩

/-- Writing. -/
instance arrSetSquare (e : α → β) :
    RelatedFun3 (encArr e) (Nat.cast : Nat → Int) e (encArr e)
      Array.set! Hax.array_update := ⟨encArr_set e⟩

/-- A constant array, with the value before the length as in `Hax.repeat_`. -/
instance arrReplicateSquare (e : α → β) :
    RelatedFun2 e (Nat.cast : Nat → Int) (encArr e)
      (fun v n => Array.replicate n v) Hax.repeat_ := ⟨fun v n => encArr_replicate e n v⟩

set_option synthInstance.checkSynthOrder false in
/-- The length of an array. The result encoding does not determine `e`, so the square is stated
on `Related`. -/
instance arrLenRelated (e : α → β) (a : Array α) (x : Array β) [h : Related (encArr e) a x] :
    Related (Nat.cast : Nat → Int) a.size (Hax.array_len x) :=
  ⟨by rw [← h.rel]; exact (array_len_encArr e a).symm⟩

end Arrays

/-! ## Counted loops -/

/-- The loop rule as a square: a body square under an invariant `P` preserved by the body gives
the square of the counted loop. -/
theorem rcongrFoldRangeN {α β : Type} {enc : α → β} (P : α → Prop) {lo hi : Nat} {a b : Int}
    {x : α} {y : β} {f : Nat → α → α} {g : Int → β → β}
    (hlo : Related (Nat.cast : Nat → Int) lo a) (hhi : Related (Nat.cast : Nat → Int) hi b)
    (hx : Related enc x y)
    (hbody : ∀ i s, lo ≤ i → i < hi → P s → Related enc (f i s) (g i (enc s)))
    (h0 : P x) (hP : ∀ i s, lo ≤ i → i < hi → P s → P (f i s)) :
    Related enc (foldRangeN lo hi x f) (Hax.foldRange a b y g) := by
  refine ⟨?_⟩
  rw [← hlo.rel, ← hhi.rel, ← hx.rel]
  exact enc_foldRangeN enc P lo hi x f g h0 hP fun i s h1 h2 h3 => (hbody i s h1 h2 h3).rel

/-- `hax_fold (inv := P)` closes an equation `enc (foldRangeN lo hi x f) = Hax.foldRange a b y g`
by `rcongrFoldRangeN` with the invariant `P` (default `True`), descending into the bounds, the
start value and the body with `param_guard`. The goals it does not close are left: the guards,
`P x` and the preservation of `P`. -/
syntax (name := haxFold) "hax_fold" (" (" &"inv" " := " term ")")? : tactic

macro_rules
  | `(tactic| hax_fold $[(inv := $p)]?) => do
    let p ← match p with
      | some p => pure p
      | none => `(fun _ => True)
    `(tactic| (
      first
        | refine (rcongrFoldRangeN $p ?hlo ?hhi ?hx ?body ?h0 ?hP).rel
        | refine rcongrFoldRangeN $p ?hlo ?hhi ?hx ?body ?h0 ?hP
      case hlo => param_guard
      case hhi => param_guard
      case hx => param_guard
      case' body =>
        intro i s hlo hhi hs
        have : Related (Nat.cast : Nat → Int) i i := ⟨rfl⟩
        param_guard))

/-! ## Check: the nonce of a counter -/

/-- The word-level nonce is related to the extracted nonce. -/
theorem counter_nonce_w_square :
    RelatedFun encU64 encBytes counter_nonce_w counter_nonce := by
  refine ⟨fun counter => ?_⟩
  have : Related encU64 counter (encU64 counter) := ⟨rfl⟩
  unfold counter_nonce_w counter_nonce
  simp only []
  hax_fold (inv := fun a : ByteArray => a.size = 12)
  all_goals grind [size_set, size_repeatB]

end Hax.W
