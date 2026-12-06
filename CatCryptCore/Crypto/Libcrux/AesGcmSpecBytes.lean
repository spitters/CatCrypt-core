/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Libcrux.AesGcmSpecLength
public import CatCryptCore.Crypto.Hax.ByteRange

/-!
# Byte ranges of the libcrux-specs AES-GCM encryption

Every entry of the ciphertext and of the tag returned by the haxpipeT extraction of
libcrux-specs AES-GCM encryption lies in `[0, 256)`, for every key, nonce, associated data and
plaintext: ciphertext bytes are `bitxor_w 8` of two entries, tag bytes are `castVal_w 8` of a
word. Together with the lengths of `AesGcmSpecLength`, the ciphertext followed by the tag is a
byte array of `plaintext.size + 16` entries.

## Main results

* `xor_block_bytes`, `u128_to_bytes_bytes`: the helper outputs are byte arrays.
* `aes_gcm_encrypt_generic_ct_bytes`, `aes_gcm_encrypt_generic_tag_bytes` and their
  `aes128_gcm_encrypt` instances.
* `aes128_gcm_encrypt_append_bytes`: the ciphertext followed by the tag is a byte array of
  `pt.size + 16` entries.
-/

set_option autoImplicit false

public section

namespace Libcrux_specs

open CatCrypt.Hax.ByteRange

/-- A counting loop that pushes bytes `g k` keeps its accumulator a byte array. -/
theorem pushLoop_allBytes (g : Int → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < 256) (n : Int)
    (f : Array Int × Int → ControlFlow (Array Int × Int) (Array Int × Int))
    (hf : ∀ a k, f (a, k) =
      if Hax.lt k n then Hax.cfContinue (Hax.push a (g k), Hax.add k (1 : Int))
      else Hax.cfBreak (a, k))
    (acc : Array Int) (hacc : AllBytes acc) (j : Int) (r : Array Int × Int)
    (hr : (Hax.whileFold (acc, j) (fun _ => true) f).merge = r) : AllBytes r.1 := by
  refine whileFold_merge_measure_eq (fun s => AllBytes s.1) (fun s => AllBytes s.1)
    (fun s => (n - s.2).toNat) hacc ?_ r hr
  rintro ⟨a, k⟩ hP
  by_cases hk : k < n
  · left
    refine ⟨(a.push (g k), k + 1), ?_, ?_, ?_⟩
    · simp [hf, Hax.lt, hk, Hax.cfContinue, Hax.push, Hax.add]
    · exact allBytes_push hP (hg k)
    · simp only
      omega
  · right
    exact ⟨(a, k), by simp [hf, Hax.lt, hk, Hax.cfBreak], hP⟩

/-- A counting loop that updates position `k` with the byte `g k` keeps its accumulator a byte
array. -/
theorem updateLoop_allBytes (g : Int → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < 256) (n : Int)
    (f : Array Int × Int → ControlFlow (Array Int × Int) (Array Int × Int))
    (hf : ∀ a k, f (a, k) =
      if Hax.lt k n then Hax.cfContinue (Hax.array_update a k (g k), Hax.add k (1 : Int))
      else Hax.cfBreak (a, k))
    (acc : Array Int) (hacc : AllBytes acc) (j : Int) (r : Array Int × Int)
    (hr : (Hax.whileFold (acc, j) (fun _ => true) f).merge = r) : AllBytes r.1 := by
  refine whileFold_merge_measure_eq (fun s => AllBytes s.1) (fun s => AllBytes s.1)
    (fun s => (n - s.2).toNat) hacc ?_ r hr
  rintro ⟨a, k⟩ hP
  by_cases hk : k < n
  · left
    refine ⟨(Hax.array_update a k (g k), k + 1), ?_, ?_, ?_⟩
    · simp [hf, Hax.lt, hk, Hax.cfContinue, Hax.add]
    · exact allBytes_update hP k _ (hg k)
    · simp only
      omega
  · right
    exact ⟨(a, k), by simp [hf, Hax.lt, hk, Hax.cfBreak], hP⟩

/-- `xor_block data keystream` is a byte array. -/
theorem xor_block_bytes (data keystream : Array Int) : AllBytes (xor_block data keystream) := by
  unfold xor_block
  dsimp only
  refine pushLoop_allBytes (fun k => Hax.bitxor_w 8 (Hax.index data k) (Hax.index keystream k))
    ?hg ?n _ ?hf _ (by simp [AllBytes]) _ _ rfl
  case hf => intro a k; dsimp only; rfl
  intro k
  simp only [Hax.bitxor_w]
  constructor
  · exact Int.natCast_nonneg _
  · have h : ((Hax.index data k).toNat % 2 ^ 8) ^^^ ((Hax.index keystream k).toNat % 2 ^ 8)
        < 2 ^ 8 :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    omega

/-- `u128_to_bytes v` is a byte array. -/
theorem u128_to_bytes_bytes (v : Int) : AllBytes (u128_to_bytes v) := by
  unfold u128_to_bytes
  dsimp only
  refine updateLoop_allBytes
    (fun k => Hax.castVal_w 8 (Hax.shr_w 128 v (Hax.mul (8 : Int) (Hax.sub (15 : Int) k))))
    ?hg ?n _ ?hf _ (by simp [AllBytes, Hax.repeat_]) _ _ rfl
  case hf => intro a k; dsimp only; rfl
  intro k
  simp only [Hax.castVal_w, Hax.mod2w]
  constructor
  · exact Int.natCast_nonneg _
  · have h := Nat.mod_lt ((Hax.shr_w 128 v (Hax.mul 8 (Hax.sub 15 k))).toNat) (y := 2 ^ 8)
      (by norm_num)
    omega

/-- The ciphertext of `aes_gcm_encrypt_generic` is a byte array. -/
theorem aes_gcm_encrypt_generic_ct_bytes (key256 : Bool) (k16 k32 nonce aad pt : Array Int) :
    AllBytes (aes_gcm_encrypt_generic key256 k16 k32 nonce aad pt).1 := by
  unfold aes_gcm_encrypt_generic
  dsimp only
  refine whileFold_merge_measure_eq
    (fun s : Array Int × Array Int × Int => AllBytes s.2.1)
    (fun s : Array Int × Array Int × Int => AllBytes s.2.1)
    (fun s : Array Int × Array Int × Int => (((pt.size : Int) + 15) / 16 - s.2.2).toNat)
    (by simp [AllBytes]) ?_ _ rfl
  rintro ⟨c, a, k⟩ hP
  dsimp only at hP
  by_cases hk : k < ((pt.size : Int) + 15) / 16
  · have hk' : Hax.lt k (Hax.div (Hax.add (Hax.array_len pt) (15 : Int)) (16 : Int)) = true := by
      simp only [Hax.lt, Hax.div, Hax.add, Hax.array_len]; exact decide_eq_true hk
    left
    dsimp only
    simp only [hk', ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      refine pushLoop_allBytes ?g ?hg ?n _ ?hf _ hP _ _ rfl
      case hf => intro a k; dsimp only; rfl
      intro j
      exact index_allBytes (xor_block_bytes _ _) j
    · dsimp only
      simp only [Hax.add]
      omega
  · have hk' : Hax.lt k (Hax.div (Hax.add (Hax.array_len pt) (15 : Int)) (16 : Int)) = false := by
      simp only [Hax.lt, Hax.div, Hax.add, Hax.array_len]; exact decide_eq_false hk
    right
    refine ⟨(c, a, k), ?_, hP⟩
    dsimp only
    simp only [hk', Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The tag of `aes_gcm_encrypt_generic` is a byte array. -/
theorem aes_gcm_encrypt_generic_tag_bytes (key256 : Bool) (k16 k32 nonce aad pt : Array Int) :
    AllBytes (aes_gcm_encrypt_generic key256 k16 k32 nonce aad pt).2 := by
  unfold aes_gcm_encrypt_generic
  dsimp only
  exact u128_to_bytes_bytes _

/-- The ciphertext of `aes128_gcm_encrypt` is a byte array. -/
theorem aes128_gcm_encrypt_ct_bytes (key nonce aad pt : Array Int) :
    AllBytes (aes128_gcm_encrypt key nonce aad pt).1 :=
  aes_gcm_encrypt_generic_ct_bytes _ _ _ _ _ _

/-- The tag of `aes128_gcm_encrypt` is a byte array. -/
theorem aes128_gcm_encrypt_tag_bytes (key nonce aad pt : Array Int) :
    AllBytes (aes128_gcm_encrypt key nonce aad pt).2 :=
  aes_gcm_encrypt_generic_tag_bytes _ _ _ _ _ _

/-- The ciphertext of `aes128_gcm_encrypt` followed by its tag is a byte array of
`pt.size + 16` entries. -/
theorem aes128_gcm_encrypt_append_bytes (key nonce aad pt : Array Int) :
    ((aes128_gcm_encrypt key nonce aad pt).1 ++ (aes128_gcm_encrypt key nonce aad pt).2).size
        = pt.size + 16 ∧
      AllBytes ((aes128_gcm_encrypt key nonce aad pt).1 ++
        (aes128_gcm_encrypt key nonce aad pt).2) := by
  refine ⟨by simp [aes128_gcm_encrypt_ct_size, aes128_gcm_encrypt_tag_size], ?_⟩
  intro x hx
  rcases Array.mem_append.1 hx with h | h
  · exact aes128_gcm_encrypt_ct_bytes _ _ _ _ x h
  · exact aes128_gcm_encrypt_tag_bytes _ _ _ _ x h

end Libcrux_specs

end
