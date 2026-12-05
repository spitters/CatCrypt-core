/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import HaxLean.Runtime
public import Mathlib.Tactic.NormNum

/-!
# Byte ranges of haxpipeT arrays

The predicate that every entry of an `Array Int` is a byte, and its preservation by the array
operations of the `Hax` runtime.

## Main definitions

* `AllBytes` — every entry of an `Array Int` lies in `[0, 256)`.

## Main results

* `index_allBytes`, `index_to_be_bytes_w_byte` — an entry read from a byte array, or from the
  big-endian bytes of a word, is a byte.
* `allBytes_update`, `allBytes_push` — `Hax.array_update` and `Hax.push` of a byte keep a byte
  array a byte array.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Hax.ByteRange

/-- Every entry of `a` is a byte. -/
def AllBytes (a : Array Int) : Prop := ∀ x ∈ a, 0 ≤ x ∧ x < 256

theorem index_to_be_bytes_w_byte (w : Nat) (v i : Int) :
    0 ≤ Hax.index (Hax.to_be_bytes_w w v) i ∧ Hax.index (Hax.to_be_bytes_w w v) i < 256 := by
  have hent : ∀ x ∈ Hax.to_be_bytes_w w v, 0 ≤ x ∧ x < 256 := by
    intro x hx
    simp only [Hax.to_be_bytes_w, Array.mem_map, Array.mem_range] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  unfold Hax.index
  split
  · exact hent _ (Array.getElem_mem _)
  · split
    · exact hent _ (Array.getElem_mem _)
    · exact ⟨le_refl _, by norm_num⟩

theorem index_allBytes {a : Array Int} (ha : AllBytes a) (i : Int) :
    0 ≤ Hax.index a i ∧ Hax.index a i < 256 := by
  unfold Hax.index
  split
  · exact ha _ (Array.getElem_mem _)
  · split
    · exact ha _ (Array.getElem_mem _)
    · exact ⟨le_refl _, by norm_num⟩

theorem allBytes_update {o : Array Int} (ho : AllBytes o) (i v : Int) (hv : 0 ≤ v ∧ v < 256) :
    AllBytes (Hax.array_update o i v) := by
  unfold Hax.array_update
  dsimp only
  split
  · intro x hx
    rcases Array.mem_or_eq_of_mem_set hx with h | h
    · exact ho x h
    · exact h ▸ hv
  · exact ho

theorem allBytes_push {a : Array Int} (ha : AllBytes a) {x : Int} (hx : 0 ≤ x ∧ x < 256) :
    AllBytes (Hax.push a x) := by
  intro y hy
  simp only [Hax.push, Array.mem_push] at hy
  rcases hy with h | h
  · exact ha y h
  · exact h ▸ hx

end CatCrypt.Hax.ByteRange
