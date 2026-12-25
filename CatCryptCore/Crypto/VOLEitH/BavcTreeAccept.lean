/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.VOLEitH.BavcTreeV3

/-!
# The FAEST v3 BAVC tree: acceptance of an opening

`BAVC.Open` of the FAEST v3 one-tree batch all-but-one vector commitment (specification
v3.0, Fig. 5.4) returns `⊥` when the co-path of the hidden leaves `I` has more than `T_open`
nodes, and otherwise the padded co-path seeds. The check reads only the tree shape and the
hidden leaves, so whether an opening is accepted is a function of the hidden leaves alone.

## Main definitions

* `openAt` — `BAVC.Open` with its `⊥` outcome: the padded co-path seeds of the root `r`,
  or `none` when the `T_open` check fails.
* `leafAt` — the `(sd, x₁)` pair of a leaf of the commit of the root `r`.
* `reconAt` — the `(sd, x₁)` pair of a leaf recomputed from an opening by `BAVC.Reconstruct`.

## Main results

* `isSome_openAt` — the opening is accepted iff `openOk S I`.
* `isSome_openAt_eq` — the acceptance of the opening does not depend on the root.
* `recOk_openNodes_kOf` — the padding check of `BAVC.Reconstruct` on the honest padded opening
  is the `T_open` check.
* `reconAt_openAt` — an accepted opening recovers every leaf other than the hidden ones.

## References

* FAEST specification v3.0, §5.1-5.4 (Fig. 5.4, 5.5) and Prop. 5.1.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FAEST.BavcTreeV3

open CatCrypt.Crypto.FAEST.GgmTreeV3 (GgmPrg)

variable {τ : ℕ} {X : Fin τ → Type}

/-- `BAVC.Open` (Fig. 5.4) at the root seed `r` and the hidden leaves `I`: the padded co-path
seeds, or `none` when the co-path has more than `T_open` nodes. -/
def openAt (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X) (r : P.Seed)
    (I : (j : Fin τ) → X j) : Option (Fin S.tOpen → P.Seed) :=
  if openOk S I then some (openNodes P zero S I (kOf P iv r)) else none

/-- The `(sd, x₁)` pair of leaf `x` of vector `j` in the commit of the root seed `r`. -/
def leafAt (P : GgmPrg) (iv : P.Iv) (S : BavcShape τ X) (r : P.Seed) (j : Fin τ) (x : X j) :
    P.Sd × P.X1 :=
  leafC P iv S j (kOf P iv r (S.pos j x))

/-- `BAVC.Reconstruct` (Fig. 5.5) at leaf `x` of vector `j`: the leaf PRG at the seed recomputed
from the opening `o` of the hidden leaves `I`, and at `zero` when no seed is recomputed. -/
def reconAt (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)
    (I : (j : Fin τ) → X j) (o : Fin S.tOpen → P.Seed) (j : Fin τ) (x : X j) : P.Sd × P.X1 :=
  leafC P iv S j ((recSeed P iv S I o (S.pos j x)).getD zero)

section Accept

variable (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)

/-- The opening is accepted exactly when the `T_open` check passes. -/
@[simp, grind =]
theorem isSome_openAt (r : P.Seed) (I : (j : Fin τ) → X j) :
    (openAt P iv zero S r I).isSome = openOk S I := by
  unfold openAt
  split <;> simp_all

/-- The acceptance of the opening is a function of the hidden leaves alone: it does not depend
on the root seed. -/
theorem isSome_openAt_eq (r r' : P.Seed) (I : (j : Fin τ) → X j) :
    (openAt P iv zero S r I).isSome = (openAt P iv zero S r' I).isSome := by
  rw [isSome_openAt, isSome_openAt]

/-- The checks of `BAVC.Reconstruct` on the padded opening of the commit pass exactly when the
`T_open` check of `BAVC.Open` passes. -/
theorem recOk_openNodes_kOf (r : P.Seed) (I : (j : Fin τ) → X j) :
    recOk P zero S I (openNodes P zero S I (kOf P iv r)) = openOk S I := by
  by_cases hok : openSize S I ≤ S.tOpen
  · rw [recOk_openNodes P zero S I _ hok]
    simp [openOk, hok]
  · simp [recOk, openOk, hok]

/-- A leaf that is not the hidden leaf of its vector is not marked. -/
theorem pos_not_mem_marked (I : (j : Fin τ) → X j) {j : Fin τ} {x : X j} (hx : x ≠ I j) :
    S.pos j x ∉ marked S I := by
  intro hm
  obtain ⟨j', hj'⟩ := leaf_of_mem_marked S I hm (S.pos_mem j x).1
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (S.pos_inj j j' x (I j') hj')
  exact hx (eq_of_heq h)

/-- An accepted opening recovers the `(sd, x₁)` pair of every leaf other than the hidden ones. -/
theorem reconAt_openAt (r : P.Seed) (I : (j : Fin τ) → X j) (o : Fin S.tOpen → P.Seed)
    (ho : openAt P iv zero S r I = some o) (j : Fin τ) (x : X j) (hx : x ≠ I j) :
    reconAt P iv zero S I o j x = leafAt P iv S r j x := by
  unfold openAt at ho
  split at ho
  · next hok =>
    obtain rfl := Option.some.inj ho
    have hok' : openSize S I ≤ S.tOpen := by simpa [openOk] using hok
    rw [reconAt, recSeed_openNodes P iv zero S I r hok' _ (pos_not_mem_marked S I hx)
      (S.pos_mem j x).2]
    rfl
  · simp at ho

end Accept

end CatCrypt.Crypto.FAEST.BavcTreeV3
