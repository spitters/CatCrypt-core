/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Typing
public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Typing of subbodies, replacements and mapped bodies

The passes of the game language replace the subbody at a path of a package (`Pkg.replace`) or map
every declaration body (`Pkg.mapBody`). This file shows that both keep a package well typed when
the new bodies are well typed: a subbody of a well-typed body is well typed
(`Body.wellTyped_at?`), replacing it by a well-typed body gives a well-typed body
(`Body.wellTyped_replace`), and the same for oracle sets and packages.

## Main results

* `Body.wellTyped_child?`, `Body.wellTyped_setChild`, `Branches.wellTyped_child?`,
  `Branches.wellTyped_setChild` — children of well-typed bodies.
* `Body.wellTyped_at?`, `Body.wellTyped_replace` — subbodies and replacements at paths.
* `OSet.wellTyped_at?`, `OSet.wellTyped_replace`, `OSet.wellTyped_mapBody` — the same in oracle
  sets.
* `Pkg.wellTyped_at?`, `Pkg.wellTyped_replace`, `Pkg.wellTyped_mapBody` — the same in packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-! ## Children -/

/-- A branch body of well-typed branches is well typed. -/
theorem Branches.wellTyped_child? : ∀ (bs : Branches S Imp), bs.WellTyped T → ∀ (n : ℕ)
    (c : Body S Imp), bs.child? n = some c → c.WellTyped T
  | .nil, _, _, _, h => by simp [Branches.child?] at h
  | .cons _ _ _ k _, hw, 0, c, h => by
    simp only [Branches.child?, Option.some.injEq] at h
    exact h ▸ hw.2.2.2.1
  | .cons _ _ _ _ rest, hw, n + 1, c, h => Branches.wellTyped_child? rest hw.2.2.2.2 n c h

/-- Replacing a branch body of well-typed branches by a well-typed body keeps them well typed. -/
theorem Branches.wellTyped_setChild : ∀ (bs : Branches S Imp), bs.WellTyped T → ∀ (n : ℕ)
    (c : Body S Imp), c.WellTyped T → (bs.setChild n c).WellTyped T
  | .nil, _, _, _, _ => trivial
  | .cons _ _ _ _ _, hw, 0, _, hc => ⟨hw.1, hw.2.1, hw.2.2.1, hc, hw.2.2.2.2⟩
  | .cons _ _ _ _ rest, hw, n + 1, c, hc =>
    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, Branches.wellTyped_setChild rest hw.2.2.2.2 n c hc⟩

/-- A continuation of a well-typed body is well typed. -/
theorem Body.wellTyped_child? (b : Body S Imp) (hw : b.WellTyped T) (n : ℕ) (c : Body S Imp)
    (h : b.child? n = some c) : c.WellTyped T := by
  cases b with
  | find bs k =>
    simp only [Body.child?] at h
    split_ifs at h
    · cases h
      exact hw.2
    · exact Branches.wellTyped_child? bs hw.1 n c h
  | _ =>
    rcases n with _ | _ | n <;> simp only [Body.child?, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp_all [Body.WellTyped]

/-- Replacing a continuation of a well-typed body by a well-typed body keeps it well typed. -/
theorem Body.wellTyped_setChild (b : Body S Imp) (hw : b.WellTyped T) (n : ℕ) (c : Body S Imp)
    (hc : c.WellTyped T) : (b.setChild n c).WellTyped T := by
  cases b with
  | find bs k =>
    simp only [Body.setChild]
    split_ifs
    · exact ⟨hw.1, hc⟩
    · exact ⟨Branches.wellTyped_setChild bs hw.1 n c hc, hw.2⟩
  | _ => rcases n with _ | _ | n <;> simp_all [Body.setChild, Body.WellTyped]

/-! ## Paths -/

/-- **A subbody of a well-typed body is well typed.** -/
theorem Body.wellTyped_at? : ∀ (p : Path) (b : Body S Imp), b.WellTyped T → ∀ c : Body S Imp,
    b.at? p = some c → c.WellTyped T
  | [], b, hw, c, h => by
    simp only [Body.at?, Option.some.injEq] at h
    exact h ▸ hw
  | n :: p, b, hw, c, h => by
    simp only [Body.at?, Option.bind_eq_some_iff] at h
    obtain ⟨c', hc', h⟩ := h
    exact Body.wellTyped_at? p c' (Body.wellTyped_child? b hw n c' hc') c h

/-- **Replacing a subbody of a well-typed body by a well-typed body keeps it well typed.** -/
theorem Body.wellTyped_replace : ∀ (p : Path) (b : Body S Imp), b.WellTyped T →
    ∀ c : Body S Imp, c.WellTyped T → (b.replace p c).WellTyped T
  | [], _, _, _, hc => hc
  | n :: p, b, hw, c, hc => by
    rw [Body.replace]
    split
    · rename_i c' hc'
      exact Body.wellTyped_setChild b hw n _
        (Body.wellTyped_replace p c' (Body.wellTyped_child? b hw n c' hc') c hc)
    · exact hw

/-! ## Oracle sets -/

/-- A body at a path of a well-typed oracle set is well typed. -/
theorem OSet.wellTyped_at? : ∀ (Q : OSet S Imp I), Q.WellTyped T → ∀ (p : Path)
    (b : Body S Imp), Q.at? p = some b → b.WellTyped T
  | .nil, _, _, _, h => by simp [OSet.at?] at h
  | .par _ _, _, [], _, h => by simp [OSet.at?] at h
  | .par Q₁ _, hw, 0 :: p, b, h => OSet.wellTyped_at? Q₁ hw.1 p b h
  | .par _ Q₂, hw, 1 :: p, b, h => OSet.wellTyped_at? Q₂ hw.2 p b h
  | .par _ _, _, (_ + 2) :: _, _, h => by simp [OSet.at?] at h
  | .repl _ _ _, _, [], _, h => by simp [OSet.at?] at h
  | .repl _ _ Q, hw, 0 :: p, b, h => OSet.wellTyped_at? Q hw p b h
  | .repl _ _ _, _, (_ + 1) :: _, _, h => by simp [OSet.at?] at h
  | .decl _ _ b₀ _, hw, p, b, h => Body.wellTyped_at? p b₀ hw.2.1 b h

/-- Replacing a body at a path of a well-typed oracle set by a well-typed body keeps it well
typed. -/
theorem OSet.wellTyped_replace : ∀ (Q : OSet S Imp I), Q.WellTyped T → ∀ (p : Path)
    (b : Body S Imp), b.WellTyped T → (Q.replace p b).WellTyped T
  | .nil, _, _, _, _ => trivial
  | .par Q₁ Q₂, hw, p, b, hb => by
    rcases p with _ | ⟨_ | _ | n, p⟩
    · exact hw
    · exact ⟨OSet.wellTyped_replace Q₁ hw.1 p b hb, hw.2⟩
    · exact ⟨hw.1, OSet.wellTyped_replace Q₂ hw.2 p b hb⟩
    · exact hw
  | .repl _ _ Q, hw, p, b, hb => by
    rcases p with _ | ⟨_ | n, p⟩
    · exact hw
    · exact OSet.wellTyped_replace Q hw p b hb
    · exact hw
  | .decl _ _ b₀ _, hw, p, b, hb => ⟨hw.1, Body.wellTyped_replace p b₀ hw.2.1 b hb, hw.2.2⟩

/-- Mapping the bodies of a well-typed oracle set by a map that keeps bodies well typed keeps it
well typed. -/
theorem OSet.wellTyped_mapBody (f : Body S Imp → Body S Imp)
    (hf : ∀ b : Body S Imp, b.WellTyped T → (f b).WellTyped T) :
    ∀ Q : OSet S Imp I, Q.WellTyped T → (Q.mapBody f).WellTyped T
  | .nil, _ => trivial
  | .par Q₁ Q₂, hw => ⟨OSet.wellTyped_mapBody f hf Q₁ hw.1, OSet.wellTyped_mapBody f hf Q₂ hw.2⟩
  | .repl _ _ Q, hw => OSet.wellTyped_mapBody f hf Q hw
  | .decl _ _ b _, hw => ⟨hw.1, hf b hw.2.1, hw.2.2⟩

/-! ## Packages -/

/-- **A body at a path of a well-typed package is well typed.** -/
theorem Pkg.wellTyped_at? {P : Pkg S Imp I} (hw : P.WellTyped T) {s : Option Site} {p : Path}
    {b : Body S Imp} (h : P.at? s p = some b) : b.WellTyped T := by
  simp only [Pkg.at?, Option.bind_eq_some_iff] at h
  obtain ⟨Q, hQ, h⟩ := h
  cases s with
  | none =>
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact OSet.wellTyped_at? _ hw.oracles p b h
  | some s =>
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    exact OSet.wellTyped_at? _ (hw.sites e (List.mem_of_find?_eq_some he)) p b h

/-- **Replacing a body at a path of a well-typed package by a well-typed body keeps it well
typed.** -/
theorem Pkg.wellTyped_replace {P : Pkg S Imp I} (hw : P.WellTyped T) (s : Option Site) (p : Path)
    {b : Body S Imp} (hb : b.WellTyped T) : (P.replace s p b).WellTyped T := by
  cases s with
  | none => exact ⟨hw.init, hw.cellTys, hw.cells, OSet.wellTyped_replace _ hw.oracles p b hb,
      hw.sites⟩
  | some s =>
    refine ⟨hw.init, hw.cellTys, hw.cells, hw.oracles, fun e he => ?_⟩
    simp only [Pkg.replace, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    split
    · exact OSet.wellTyped_replace _ (hw.sites e' he') p b hb
    · exact hw.sites e' he'

/-- **Mapping the bodies of a well-typed package by a map that keeps bodies well typed keeps it
well typed.** -/
theorem Pkg.wellTyped_mapBody (f : Body S Imp → Body S Imp)
    (hf : ∀ b : Body S Imp, b.WellTyped T → (f b).WellTyped T) {P : Pkg S Imp I}
    (hw : P.WellTyped T) : (P.mapBody f).WellTyped T where
  init := hw.init
  cellTys := hw.cellTys
  cells := hw.cells
  oracles := OSet.wellTyped_mapBody f hf _ hw.oracles
  sites e he := by
    simp only [Pkg.mapBody, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact OSet.wellTyped_mapBody f hf _ (hw.sites e' he')

end CatCrypt.GameLang
