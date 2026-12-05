/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Libcrux.Extraction.Libcrux_specs_haxpipe

/-!
# Output lengths of the libcrux-specs AES-GCM extraction

The haxpipeT extraction of libcrux-specs AES-GCM (`aes_gcm_encrypt_generic` and its
instances) is total: encryption returns a pair `(ciphertext, tag)` for every key, nonce,
associated data and plaintext. This module proves the lengths of those outputs: the
ciphertext has the length of the plaintext and the tag has 16 bytes. Decryption returns
`some plaintext` only when the tag check succeeds, and then the plaintext has the length
of the ciphertext (the tag is a separate argument, not a suffix of the ciphertext).

## Main results

* `whileFold_merge_measure_eq`: a while-fold whose continuing trips keep an invariant and
  decrease a measure stops, and its merged result satisfies the breaking postcondition.
* `pushLoop_size`, `updateLoop_size`: the size after a counting loop that pushes one
  element per trip, and after one that updates one position per trip.
* `xor_block_size`, `u128_to_bytes_size`: the sizes of the two helper outputs.
* `aes_gcm_encrypt_generic_ct_size`, `aes_gcm_encrypt_generic_tag_size` and their
  `aes128_gcm_encrypt` and `aes256_gcm_encrypt` instances.
* `aes_gcm_decrypt_generic_size` and its `aes128_gcm_decrypt` and `aes256_gcm_decrypt`
  instances.
-/

set_option autoImplicit false

public section

namespace Libcrux_specs

/-- A while-fold whose continuing trips keep `P` and decrease `μ`, and whose breaking trips
establish `Q`, stops; every value equal to its merged result satisfies `Q`. -/
theorem whileFold_merge_measure_eq {α : Type} (P Q : α → Prop) (μ : α → Nat) {init : α}
    {f : α → ControlFlow α α} (h0 : P init)
    (hf : ∀ a, P a → (∃ a', f a = .Continue a' ∧ P a' ∧ μ a' < μ a) ∨
      (∃ b, f a = .Break b ∧ Q b))
    (r : α) (hr : (Hax.whileFold init (fun _ => true) f).merge = r) : Q r := by
  subst hr
  suffices H : ∀ n a, μ a < n → P a →
      ∃ b, Hax.whileFoldFuel (fun _ => true) f n a = some (.Break b) ∧ Q b by
    obtain ⟨b, hb, hQ⟩ := H (μ init + 1) init (Nat.lt_succ_self _) h0
    rw [Hax.whileFold_eq_of_fuel hb]
    exact hQ
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a hμ ha
    rcases hf a ha with ⟨a', he, ha', hlt⟩ | ⟨b, he, hb⟩
    · obtain ⟨b, hb, hQ⟩ := ih a' (by omega) ha'
      exact ⟨b, by simp only [Hax.whileFoldFuel, ite_true, he]; exact hb, hQ⟩
    · exact ⟨b, by simp [Hax.whileFoldFuel, he], hb⟩

/-- A counting loop that pushes `g k` at trip `k` until the counter reaches `n` ends with
`(n - j).toNat` more elements than it started with. -/
theorem pushLoop_size {β : Type} (g : Int → β) (n : Int)
    (f : Array β × Int → ControlFlow (Array β × Int) (Array β × Int))
    (hf : ∀ a k, f (a, k) =
      if Hax.lt k n then Hax.cfContinue (Hax.push a (g k), Hax.add k (1 : Int))
      else Hax.cfBreak (a, k))
    (acc : Array β) (j : Int) (r : Array β × Int)
    (hr : (Hax.whileFold (acc, j) (fun _ => true) f).merge = r) :
    r.1.size = acc.size + (n - j).toNat := by
  refine whileFold_merge_measure_eq
    (fun s => s.1.size + (n - s.2).toNat = acc.size + (n - j).toNat)
    (fun s => s.1.size = acc.size + (n - j).toNat)
    (fun s => (n - s.2).toNat) rfl ?_ r hr
  rintro ⟨a, k⟩ hP
  by_cases hk : k < n
  · left
    refine ⟨(a.push (g k), k + 1), ?_, ?_, ?_⟩
    · simp [hf, Hax.lt, hk, Hax.cfContinue, Hax.push, Hax.add]
    · simp only [Array.size_push] at hP ⊢
      omega
    · simp only
      omega
  · right
    refine ⟨(a, k), ?_, ?_⟩
    · simp [hf, Hax.lt, hk, Hax.cfBreak]
    · simp only at hP ⊢
      omega

/-- A counting loop that updates position `k` with `g k` at trip `k` until the counter
reaches `n` keeps the size of the array it started with. -/
theorem updateLoop_size {β : Type} (g : Int → β) (n : Int)
    (f : Array β × Int → ControlFlow (Array β × Int) (Array β × Int))
    (hf : ∀ a k, f (a, k) =
      if Hax.lt k n then Hax.cfContinue (Hax.array_update a k (g k), Hax.add k (1 : Int))
      else Hax.cfBreak (a, k))
    (acc : Array β) (j : Int) (r : Array β × Int)
    (hr : (Hax.whileFold (acc, j) (fun _ => true) f).merge = r) :
    r.1.size = acc.size := by
  refine whileFold_merge_measure_eq
    (fun s => s.1.size = acc.size)
    (fun s => s.1.size = acc.size)
    (fun s => (n - s.2).toNat) rfl ?_ r hr
  rintro ⟨a, k⟩ hP
  by_cases hk : k < n
  · left
    refine ⟨(Hax.array_update a k (g k), k + 1), ?_, ?_, ?_⟩
    · simp [hf, Hax.lt, hk, Hax.cfContinue, Hax.add]
    · simp only [Hax.array_update] at hP ⊢
      split <;> simp [hP]
    · simp only
      omega
  · right
    exact ⟨(a, k), by simp [hf, Hax.lt, hk, Hax.cfBreak], hP⟩

/-- `xor_block data keystream` has the length of `data`. -/
theorem xor_block_size (data keystream : Array Int) :
    (xor_block data keystream).size = data.size := by
  unfold xor_block
  dsimp only
  refine (pushLoop_size ?g ?n _ ?hf _ _ _ rfl).trans ?_
  case hf => intro a k; dsimp only; rfl
  · simp [Hax.array_len]

/-- `u128_to_bytes v` has 16 bytes. -/
theorem u128_to_bytes_size (v : Int) : (u128_to_bytes v).size = 16 := by
  unfold u128_to_bytes
  dsimp only
  refine (updateLoop_size ?g ?n _ ?hf _ _ _ rfl).trans ?_
  case hf => intro a k; dsimp only; rfl
  · simp [Hax.repeat_]

/-- The ciphertext of `aes_gcm_encrypt_generic` has the length of the plaintext. -/
theorem aes_gcm_encrypt_generic_ct_size (key256 : Bool) (k16 k32 nonce aad pt : Array Int) :
    (aes_gcm_encrypt_generic key256 k16 k32 nonce aad pt).1.size = pt.size := by
  unfold aes_gcm_encrypt_generic
  dsimp only
  refine whileFold_merge_measure_eq
    (fun s : Array Int × Array Int × Int => 0 ≤ s.2.2 ∧ s.2.2 ≤ ((pt.size : Int) + 15) / 16 ∧
      (s.2.1.size : Int) = min (16 * s.2.2) pt.size)
    (fun s : Array Int × Array Int × Int => s.2.1.size = pt.size)
    (fun s : Array Int × Array Int × Int => (((pt.size : Int) + 15) / 16 - s.2.2).toNat)
    (by dsimp only; refine ⟨by omega, by omega, ?_⟩; simp only [Array.size_empty]; omega)
    ?_ _ rfl
  rintro ⟨c, a, k⟩ ⟨hk0, hkn, hsz⟩
  dsimp only at hk0 hkn hsz
  by_cases hk : k < ((pt.size : Int) + 15) / 16
  · have hk' : Hax.lt k (Hax.div (Hax.add (Hax.array_len pt) (15 : Int)) (16 : Int)) = true := by
      simp only [Hax.lt, Hax.div, Hax.add, Hax.array_len]; exact decide_eq_true hk
    left
    dsimp only
    simp only [hk', ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [pushLoop_size ?g ?n _ ?hf _ _ _ rfl]
      case hf => intro a k; dsimp only; rfl
      simp only [Hax.array_len, xor_block_size, Hax.slice_range, Array.size_extract, Hax.add,
        Hax.mul, Hax.gt]
      grind
    · dsimp only
      simp only [Hax.add]
      omega
  · have hk' : Hax.lt k (Hax.div (Hax.add (Hax.array_len pt) (15 : Int)) (16 : Int)) = false := by
      simp only [Hax.lt, Hax.div, Hax.add, Hax.array_len]; exact decide_eq_false hk
    right
    refine ⟨(c, a, k), ?_, ?_⟩
    · dsimp only
      simp only [hk', Bool.false_eq_true, ↓reduceIte]
      rfl
    · dsimp only
      omega

/-- The tag of `aes_gcm_encrypt_generic` has 16 bytes. -/
theorem aes_gcm_encrypt_generic_tag_size (key256 : Bool) (k16 k32 nonce aad pt : Array Int) :
    (aes_gcm_encrypt_generic key256 k16 k32 nonce aad pt).2.size = 16 := by
  unfold aes_gcm_encrypt_generic
  dsimp only
  exact u128_to_bytes_size _

/-- A plaintext returned by `aes_gcm_decrypt_generic` has the length of the ciphertext. -/
theorem aes_gcm_decrypt_generic_size (key256 : Bool) (k16 k32 nonce aad ct tag pt : Array Int)
    (h : aes_gcm_decrypt_generic key256 k16 k32 nonce aad ct tag = some pt) :
    pt.size = ct.size := by
  unfold aes_gcm_decrypt_generic at h
  dsimp only at h
  split at h
  · cases h
  obtain rfl := Option.some.inj h
  refine whileFold_merge_measure_eq
    (fun s : Array Int × Array Int × Int => 0 ≤ s.2.2 ∧ s.2.2 ≤ ((ct.size : Int) + 15) / 16 ∧
      (s.2.1.size : Int) = min (16 * s.2.2) ct.size)
    (fun s : Array Int × Array Int × Int => s.2.1.size = ct.size)
    (fun s : Array Int × Array Int × Int => (((ct.size : Int) + 15) / 16 - s.2.2).toNat)
    (by dsimp only; refine ⟨by omega, by omega, ?_⟩; simp only [Array.size_empty]; omega)
    ?_ _ rfl
  rintro ⟨c, a, k⟩ ⟨hk0, hkn, hsz⟩
  dsimp only at hk0 hkn hsz
  by_cases hk : k < ((ct.size : Int) + 15) / 16
  · have hk' : Hax.lt k (Hax.div (Hax.add (Hax.array_len ct) (15 : Int)) (16 : Int)) = true := by
      simp only [Hax.lt, Hax.div, Hax.add, Hax.array_len]; exact decide_eq_true hk
    left
    dsimp only
    simp only [hk', ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [pushLoop_size ?g ?n _ ?hf _ _ _ rfl]
      case hf => intro a k; dsimp only; rfl
      simp only [Hax.array_len, xor_block_size, Hax.slice_range, Array.size_extract, Hax.add,
        Hax.mul, Hax.gt]
      grind
    · dsimp only
      simp only [Hax.add]
      omega
  · have hk' : Hax.lt k (Hax.div (Hax.add (Hax.array_len ct) (15 : Int)) (16 : Int)) = false := by
      simp only [Hax.lt, Hax.div, Hax.add, Hax.array_len]; exact decide_eq_false hk
    right
    refine ⟨(c, a, k), ?_, ?_⟩
    · dsimp only
      simp only [hk', Bool.false_eq_true, ↓reduceIte]
      rfl
    · dsimp only
      omega

/-- The ciphertext of `aes128_gcm_encrypt` has the length of the plaintext. -/
theorem aes128_gcm_encrypt_ct_size (key nonce aad pt : Array Int) :
    (aes128_gcm_encrypt key nonce aad pt).1.size = pt.size :=
  aes_gcm_encrypt_generic_ct_size _ _ _ _ _ _

/-- The tag of `aes128_gcm_encrypt` has 16 bytes. -/
theorem aes128_gcm_encrypt_tag_size (key nonce aad pt : Array Int) :
    (aes128_gcm_encrypt key nonce aad pt).2.size = 16 :=
  aes_gcm_encrypt_generic_tag_size _ _ _ _ _ _

/-- The ciphertext of `aes256_gcm_encrypt` has the length of the plaintext. -/
theorem aes256_gcm_encrypt_ct_size (key nonce aad pt : Array Int) :
    (aes256_gcm_encrypt key nonce aad pt).1.size = pt.size :=
  aes_gcm_encrypt_generic_ct_size _ _ _ _ _ _

/-- The tag of `aes256_gcm_encrypt` has 16 bytes. -/
theorem aes256_gcm_encrypt_tag_size (key nonce aad pt : Array Int) :
    (aes256_gcm_encrypt key nonce aad pt).2.size = 16 :=
  aes_gcm_encrypt_generic_tag_size _ _ _ _ _ _

/-- A plaintext returned by `aes128_gcm_decrypt` has the length of the ciphertext. -/
theorem aes128_gcm_decrypt_size (key nonce aad ct tag pt : Array Int)
    (h : aes128_gcm_decrypt key nonce aad ct tag = some pt) : pt.size = ct.size :=
  aes_gcm_decrypt_generic_size _ _ _ _ _ _ _ _ h

/-- A plaintext returned by `aes256_gcm_decrypt` has the length of the ciphertext. -/
theorem aes256_gcm_decrypt_size (key nonce aad ct tag pt : Array Int)
    (h : aes256_gcm_decrypt key nonce aad ct tag = some pt) : pt.size = ct.size :=
  aes_gcm_decrypt_generic_size _ _ _ _ _ _ _ _ h

end Libcrux_specs

end
