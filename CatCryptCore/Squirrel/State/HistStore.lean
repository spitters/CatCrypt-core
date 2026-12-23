/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics

/-!
# The store of a history: positions, the last writer of a cell and constancy

The order of the entries of a history and the value of a cell after a history, as Squirrel's
`const` reads them: a cell holds after a history the value that the newest executed entry writing
it assigned, and it keeps its value between two points of a history at which no executed entry
writes it. The order of two entries of a history without repetition is the order of their
positions (`List.idxOf`), so that an order constraint between entries is a linear constraint
between natural numbers.

## Main results

* `mem_histBefore_iff_idxOf` — an entry is older than `x` exactly when both are entries and its
  position is larger, in a history without repetition.
* `mem_histBefore_trans`, `not_mem_histBefore_self`, `key_ne_of_mem_histBefore` — the order of
  the entries of a history is transitive and strict, and an older entry of a history with
  distinct instances has another instance.
* `SqProtoS.storeOf_cons_of_upd`, `SqProtoS.storeOf_cons_of_noWrite` — the store after an entry
  that writes a cell, and after one that does not.
* `SqProtoS.storeOf_append_of_noWrite` — newer entries that do not write a cell keep its value.
* `SqProtoS.storeOf_eq_cons_histBefore`, `SqProtoS.cellVal_storeOf_eq_cons_histBefore` —
  **constancy**: a cell that no executed entry newer than `z` writes holds after the history what
  it holds after `z`.
* `SqProtoS.storeOf_lastWriter` — **the last writer**: the store after a history holds at a cell
  the update of the newest executed entry that writes it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {M : Type}

/-! ## Positions of the entries of a history -/

open Classical in
/-- **Order by positions.** In a history without repetition, `y` is older than `x` exactly when
both are entries of the history and the position of `y` is larger than that of `x`. -/
theorem mem_histBefore_iff_idxOf {h : Hist A M} (hnd : h.Nodup) {x y : Entry A M} :
    y ∈ histBefore h x ↔ x ∈ h ∧ y ∈ h ∧ h.idxOf x < h.idxOf y := by
  induction h with
  | nil => simp [histBefore]
  | cons z h ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxz : x = z
    · subst hxz
      rw [histBefore_cons_self, List.idxOf_cons_self]
      constructor
      · intro hy
        have hyx : y ≠ x := fun e => hnd.1 (e ▸ hy)
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy, by
          rw [List.idxOf_cons_ne _ (Ne.symm hyx)]; omega⟩
      · rintro ⟨-, hy, hlt⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [List.idxOf_cons_self] at hlt; omega
        · exact hy
    · rw [histBefore_cons_of_ne h hxz, ih hnd.2, List.idxOf_cons_ne _ (Ne.symm hxz)]
      by_cases hyz : y = z
      · subst hyz
        rw [List.idxOf_cons_self]
        constructor
        · rintro ⟨-, hy, -⟩
          exact absurd hy hnd.1
        · rintro ⟨-, -, hlt⟩
          omega
      · rw [List.idxOf_cons_ne _ (Ne.symm hyz)]
        simp only [List.mem_cons, hxz, hyz, false_or, Nat.succ_lt_succ_iff]

/-- The order of the entries of a history without repetition is transitive. -/
theorem mem_histBefore_trans {h : Hist A M} (hnd : h.Nodup) {x y z : Entry A M}
    (hy : y ∈ histBefore h x) (hz : z ∈ histBefore h y) : z ∈ histBefore h x := by
  rw [mem_histBefore_iff_idxOf hnd] at hy hz ⊢
  exact ⟨hy.1, hz.2.1, by omega⟩

/-- An entry of a history without repetition is not older than itself. -/
theorem not_mem_histBefore_self {h : Hist A M} (hnd : h.Nodup) (x : Entry A M) :
    x ∉ histBefore h x := by
  rw [mem_histBefore_iff_idxOf hnd]
  omega

/-- An entry older than an entry `y` of a history with distinct instances has another
instance than `y`. -/
theorem key_ne_of_mem_histBefore {h : Hist A M} (hnd : (h.map Entry.key).Nodup)
    {y z : Entry A M} (hy : y ∈ h) (hz : z ∈ histBefore h y) : y.key ≠ z.key := by
  have hnd' : h.Nodup := hnd.of_map _
  have hz' : z ∈ h := ((mem_histBefore_iff_idxOf hnd').mp hz).2.1
  intro hk
  have hyz : y = z := List.inj_on_of_nodup_map hnd hy hz' hk
  subst hyz
  exact not_mem_histBefore_self hnd' y hz

namespace SqProtoS

/-! ## The last writer of a cell -/

/-- The store after an executed entry that writes the cell `r` with the term `t` holds at `r` the
value of `t` at the store before the entry. -/
theorem storeOf_cons_of_upd (P : SqProtoS N F A C) (ν : NameVal N) (x : Entry A (SqMsg F))
    (h : SqHist F A) (hx : x.exec = true) {r : CRef C} {t : STm N F (CRef C)}
    (hu : P.upd x.act x.ix r = some t) :
    P.storeOf ν (x :: h) r = some (t.eval ν x.inp (P.cellVal ν (P.storeOf ν h))) := by
  simp only [storeOf, hx, ↓reduceIte, updStore, hu]

/-- An entry that is not executed or does not write the cell `r` keeps its value. -/
theorem storeOf_cons_of_noWrite (P : SqProtoS N F A C) (ν : NameVal N) (x : Entry A (SqMsg F))
    (h : SqHist F A) {r : CRef C} (hw : x.exec = true → P.upd x.act x.ix r = none) :
    P.storeOf ν (x :: h) r = P.storeOf ν h r := by
  by_cases hx : x.exec = true
  · simp only [storeOf, hx, ↓reduceIte, updStore, hw hx]
  · simp only [storeOf, hx, Bool.false_eq_true, ↓reduceIte]

/-- **Newer entries that do not write a cell keep its value.** -/
theorem storeOf_append_of_noWrite (P : SqProtoS N F A C) (ν : NameVal N) (r : CRef C)
    (h₀ : SqHist F A) :
    ∀ h₁ : SqHist F A, (∀ y ∈ h₁, y.exec = true → P.upd y.act y.ix r = none) →
      P.storeOf ν (h₁ ++ h₀) r = P.storeOf ν h₀ r
  | [], _ => rfl
  | x :: h₁, hw => by
    rw [List.cons_append, P.storeOf_cons_of_noWrite ν x _ (hw x List.mem_cons_self)]
    exact storeOf_append_of_noWrite P ν r h₀ h₁ fun y hy => hw y (List.mem_cons_of_mem _ hy)

/-- **Constancy.** In a history without repetition, a cell that no executed entry newer than the
entry `z` writes holds after the history what it holds after `z`. -/
theorem storeOf_eq_cons_histBefore (P : SqProtoS N F A C) (ν : NameVal N) (r : CRef C) :
    ∀ {h : SqHist F A} {z : Entry A (SqMsg F)}, h.Nodup → z ∈ h →
      (∀ y ∈ h, z ∈ histBefore h y → y.exec = true → P.upd y.act y.ix r = none) →
      P.storeOf ν h r = P.storeOf ν (z :: histBefore h z) r
  | [], _, _, hz, _ => absurd hz List.not_mem_nil
  | y :: h, z, hnd, hz, hw => by
    rw [List.nodup_cons] at hnd
    by_cases hyz : y = z
    · subst hyz
      rw [histBefore_cons_self]
    · have hz' : z ∈ h := List.mem_of_ne_of_mem (Ne.symm hyz) hz
      rw [histBefore_cons_of_ne h (Ne.symm hyz),
        P.storeOf_cons_of_noWrite ν y h (hw y List.mem_cons_self (by rwa [histBefore_cons_self]))]
      refine storeOf_eq_cons_histBefore P ν r hnd.2 hz' fun y' hy' hzy' => ?_
      have hne : y' ≠ y := fun e => hnd.1 (e ▸ hy')
      exact hw y' (List.mem_cons_of_mem _ hy') (by rwa [histBefore_cons_of_ne h hne])

/-- **Constancy of a cell value.** The value of a cell that no executed entry newer than `z`
writes is after the history the value after `z`. -/
theorem cellVal_storeOf_eq_cons_histBefore (P : SqProtoS N F A C) (ν : NameVal N) (r : CRef C)
    {h : SqHist F A} {z : Entry A (SqMsg F)} (hnd : h.Nodup) (hz : z ∈ h)
    (hw : ∀ y ∈ h, z ∈ histBefore h y → y.exec = true → P.upd y.act y.ix r = none) :
    P.cellVal ν (P.storeOf ν h) r = P.cellVal ν (P.storeOf ν (z :: histBefore h z)) r := by
  simp only [cellVal, P.storeOf_eq_cons_histBefore ν r hnd hz hw]

/-- **The last writer of a cell.** In a history without repetition, if the executed entry `z`
writes the cell `r` with the term `t` and no executed entry newer than `z` writes `r`, the store
after the history holds at `r` the value of `t` at the store before `z`. -/
theorem storeOf_lastWriter (P : SqProtoS N F A C) (ν : NameVal N) (r : CRef C)
    {h : SqHist F A} {z : Entry A (SqMsg F)} {t : STm N F (CRef C)} (hnd : h.Nodup) (hz : z ∈ h)
    (hzx : z.exec = true) (hu : P.upd z.act z.ix r = some t)
    (hw : ∀ y ∈ h, z ∈ histBefore h y → y.exec = true → P.upd y.act y.ix r = none) :
    P.storeOf ν h r = some (t.eval ν z.inp (P.cellVal ν (P.storeOf ν (histBefore h z)))) := by
  rw [P.storeOf_eq_cons_histBefore ν r hnd hz hw, P.storeOf_cons_of_upd ν z _ hzx hu]

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic
