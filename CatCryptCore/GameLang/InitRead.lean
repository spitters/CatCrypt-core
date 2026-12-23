/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EarlyTyped

/-!
# Reading a variable of the initial draws

The draws of the first activation of a package are written to memory with values drawn from
`initDist`. When the variables of the draws are distinct, the value read from a drawn variable
`x` of type `t` is distributed as `S.dist t`: the other draws do not touch the array of `x`, and
their distributions have total mass one.

## Main results

* `initDist_map_write_arr` — the marginal of a draw: reading the variable `x` drawn at type `t`
  from the memory with the draws written gives `S.dist t`, tagged with `t`.
* `initDist_map_write_arr_comp` — the same marginal for a function of the value read.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-- **The marginal of a draw of the first activation.** For draws `xs` with distinct variables
and a draw `(x, t)` among them, reading `x` at the index list `ĩ` from the memory `m` with the
draws written at `ĩ` gives the value drawn from `S.dist t`, tagged with `t`. -/
theorem initDist_map_write_arr (ĩ : List ℕ) (x : Var) (t : S.Ty) :
    ∀ (xs : List (Var × S.Ty)) (m : Mem S), (xs.map Prod.fst).Nodup → (x, t) ∈ xs →
      (initDist xs).map (fun k => (m.write ĩ (keyBinds xs k)).arr x ĩ) =
        (S.dist t).map (fun v => some ⟨t, v⟩)
  | [], _, _, hx => by simp at hx
  | (y, u) :: xs, m, hnd, hx => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [initDist, PMF.map_bind, PMF.map_comp]
    by_cases hy : y = x
    · subst hy
      have hu : u = t := by
        rcases List.mem_cons.mp hx with h | h
        · grind
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hnd.1
      subst hu
      have hc : ∀ a, ((fun k => (m.write ĩ (keyBinds ((y, u) :: xs) k)).arr y ĩ) ∘
          fun k => ⟨u, a⟩ :: k) = fun _ => some ⟨u, a⟩ := by
        intro a
        funext k
        simp only [Function.comp_apply, keyBinds, List.map_cons, List.zip_cons_cons, Mem.write]
        rw [Mem.write_arr_eq_of_not_mem]
        · simp
        · intro h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          exact hnd.1 (List.of_mem_zip hp).1
      simp only [hc]
      exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure_comp _ _)
    · have hx' : (x, t) ∈ xs := by grind
      exact (congrArg _ (funext fun a => initDist_map_write_arr ĩ x t xs _ hnd.2 hx')).trans
        (PMF.bind_const _ _)

/-- **The marginal of a draw, read through a function.** Under the hypotheses of
`initDist_map_write_arr`, a function `g` of the value read from `x` is distributed as `g` applied
to a value drawn from `S.dist t`. -/
theorem initDist_map_write_arr_comp {β : Type} (m : Mem S) (ĩ : List ℕ) (x : Var) (t : S.Ty)
    (xs : List (Var × S.Ty)) (hnd : (xs.map Prod.fst).Nodup) (hx : (x, t) ∈ xs)
    (g : Option (Val S) → β) :
    (initDist xs).map (fun k => g ((m.write ĩ (keyBinds xs k)).arr x ĩ)) =
      (S.dist t).map (fun v => g (some ⟨t, v⟩)) := by
  have h := congrArg (PMF.map g) (initDist_map_write_arr ĩ x t xs m hnd hx)
  simp only [PMF.map_comp] at h
  exact h

end CatCrypt.GameLang
