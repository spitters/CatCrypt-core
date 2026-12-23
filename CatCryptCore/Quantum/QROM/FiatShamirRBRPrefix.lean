/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FiatShamirRBR

/-!
# Entries of a prefix of a Fiat-Shamir transcript

The entry of round `k` of a prefix is an entry of the points of the prefix.

## Main results

* `mem_pts_take` — the entry of round `k` of a prefix is in the points of the prefix
-/

@[expose] public section

set_option autoImplicit false



noncomputable section

namespace CatCrypt.Quantum.QROM

variable {Inst PMsg : Type} {ℓ m n : ℕ}

/-- The entry of round `k` of a prefix is an entry of its points. -/
theorem mem_pts_take (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (t : List (PMsg × Fin n))
    (k : ℕ) (hk : k < t.length) :
    (F.pt inst (t.take k) (t[k]).1, (t[k]).2) ∈ F.pts inst t := by
  have h : t = t.take k ++ (t[k] :: t.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have h2 : F.pts inst t = F.ptsAux inst [] (t.take k) ++
      F.ptsAux inst ([] ++ t.take k) (t[k] :: t.drop (k + 1)) := by
    conv_lhs => rw [h]
    exact FsDeriv.ptsAux_append F inst [] _ _
  rw [h2]
  apply List.mem_append_right
  generalize t[k] = a
  obtain ⟨p, e⟩ := a
  simp [FsDeriv.ptsAux]


end CatCrypt.Quantum.QROM
