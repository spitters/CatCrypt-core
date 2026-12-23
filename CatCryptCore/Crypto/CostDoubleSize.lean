/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDouble
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Size-relative grades

A size-relative grade is a pair of a time function and an output-size function of the input size,
added by `(t, s) + (t', s') = (t + t' ∘ s, s' ∘ s)`. It grades the category of sized types. A
constant grade does not grade an unbounded scan, and agrees with a size-relative grade on the
types of size at most `B`.

## Main definitions

* `SizeGrade`, `SizedTy`, `sizeGrading`, `constGrading`, `evalAt`.

## Main results

* `scan_sized`, `scan_not_const`, `no_sizeToConst`.
-/

@[expose] public section

set_option autoImplicit false

universe t u v w u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

namespace CatCrypt.Crypto

open CategoryTheory

/-! ## 6. Size-relative grades -/

/-- A size-relative grade: a bound on the time and a bound on the size of the output, both
monotone functions of the size of the input. -/
@[ext]
structure SizeGrade where
  /-- The time bound at an input size. -/
  time : ℕ → ℕ
  /-- The bound on the output size at an input size. -/
  size : ℕ → ℕ
  /-- The time bound is monotone. -/
  time_mono : Monotone time
  /-- The size bound is monotone. -/
  size_mono : Monotone size

namespace SizeGrade

instance : Zero SizeGrade := ⟨⟨fun _ => 0, _root_.id, monotone_const, monotone_id⟩⟩

/-- Sequencing: the second time bound is read at the output size of the first. -/
instance : Add SizeGrade :=
  ⟨fun a b => ⟨fun n => a.time n + b.time (a.size n), fun n => b.size (a.size n),
    fun _ _ h => Nat.add_le_add (a.time_mono h) (b.time_mono (a.size_mono h)),
    fun _ _ h => b.size_mono (a.size_mono h)⟩⟩

/-- The size-relative grades under sequencing, a monoid that is not commutative. -/
instance : AddMonoid SizeGrade where
  add_assoc a b c := by
    ext n
    · exact Nat.add_assoc _ _ _
    · rfl
  zero_add a := by
    ext n
    · exact Nat.zero_add _
    · rfl
  add_zero a := by
    ext n
    · rfl
    · rfl
  nsmul := nsmulRec

/-- The pointwise order. -/
instance : Preorder SizeGrade where
  le a b := (∀ n, a.time n ≤ b.time n) ∧ ∀ n, a.size n ≤ b.size n
  le_refl a := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans a b c h h' := ⟨fun n => (h.1 n).trans (h'.1 n), fun n => (h.2 n).trans (h'.2 n)⟩

end SizeGrade

/-- A type with a size of its elements. -/
structure SizedTy where
  /-- The elements. -/
  carrier : Type
  /-- The size of an element. -/
  size : carrier → ℕ

/-- Functions with a step count: the count of a composite is the sum of the counts. -/
instance : Category SizedTy where
  Hom X Y := X.carrier → ℕ × Y.carrier
  id _ := fun x => (0, x)
  comp f g := fun x => ((f x).1 + (g (f x).2).1, (g (f x).2).2)
  id_comp f := by
    funext x
    simp
  comp_id f := by
    funext x
    simp
  assoc f g h := by
    funext x
    simp [Nat.add_assoc]

/-- The size-relative grading: an arrow has the grade `g` when its step count at an input of
size `n` is at most `g.time n` and its output has size at most `g.size n`. The second clause is
the output-size bound; the composition law uses it to read the time bound of the second arrow. -/
def sizeGrading : CostGrading SizedTy SizeGrade where
  Costed {X Y} f g := ∀ x, (f x).1 ≤ g.time (X.size x) ∧ Y.size (f x).2 ≤ g.size (X.size x)
  unit := 0
  overhead := 0
  mono h hle x := ⟨(h x).1.trans (hle.1 _), (h x).2.trans (hle.2 _)⟩
  id_mem X x := ⟨Nat.zero_le _, le_rfl⟩
  comp_mem {X Y Z f f' g g'} hf hg x := by
    obtain ⟨h1, h2⟩ := hf x
    obtain ⟨h3, h4⟩ := hg (f x).2
    have h5 := g'.time_mono h2
    have h6 := g'.size_mono h2
    constructor
    · change (f x).1 + (f' (f x).2).1 ≤ g.time (X.size x) + g'.time (g.size (X.size x)) + 0
      omega
    · exact h4.trans h6

/-- The constant grading: an arrow has the grade `n` when its step count is at most `n` at
every input. -/
def constGrading : CostGrading SizedTy ℕ where
  Costed f n := ∀ x, (f x).1 ≤ n
  unit := 0
  overhead := 0
  mono h hle x := (h x).trans hle
  id_mem _ _ := le_rfl
  comp_mem {X Y Z f f' g g'} hf hg x := by
    have h1 := hf x
    have h2 := hg (f x).2
    change (f x).1 + (f' (f x).2).1 ≤ g + g' + 0
    omega

/-- The bit strings with their length. -/
def bitStrings : SizedTy := ⟨List Bool, List.length⟩

/-- Reading a bit string: the identity at a step count equal to the length. -/
def scan : bitStrings ⟶ bitStrings := fun l => (l.length, l)

/-- Reading a bit string has the size-relative grade (identity, identity). -/
theorem scan_sized : sizeGrading.Costed scan ⟨_root_.id, _root_.id, monotone_id, monotone_id⟩ :=
  fun _ => ⟨le_rfl, le_rfl⟩

/-- Reading a bit string has no constant grade. -/
theorem scan_not_const : ¬ constGrading.wide scan := by
  rintro ⟨n, h⟩
  have := h (List.replicate (n + 1) true)
  simp [scan] at this

/-- No change of model over the identity functor goes from the size-relative grading to the
constant grading. -/
theorem no_sizeToConst (Φ : GradingHom sizeGrading constGrading) : Φ.F ≠ 𝟭 SizedTy := by
  intro h
  have h1 := Φ.map_costed scan_sized
  rw [h] at h1
  exact scan_not_const ⟨_, h1⟩

/-- The types whose elements have size at most `B`. -/
def bdd (B : ℕ) : ObjectProperty SizedTy := fun X => ∀ x, X.size x ≤ B

/-- **Evaluation at a bound on the sizes.** On the types of size at most `B`, a size-relative
grade `g` gives the constant grade `g.time B`. -/
def evalAt (B : ℕ) : GradingHom (sizeGrading.comap (bdd B).ι) constGrading where
  F := (bdd B).ι
  φ g := g.time B
  mono _ _ h := h.1 B
  map_costed {X _ _ g} h x := ((h x).1).trans (g.time_mono (X.property x))


end CatCrypt.Crypto
