/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# The instance of a call is a declaration

The declaration returned by the instance of a call in an oracle set (`OSet.inst?`) or in a package
(`Pkg.inst?`) is one of the declarations of the oracle set (`OSet.decls`) or of the package
(`Pkg.decls`).

## Main results

* `OSet.inst?_mem_decls` — the instance of an oracle set is a declaration of the set.
* `Pkg.inst?_mem_decls` — the instance of a package is a declaration of the package.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Core CatCrypt.Prob

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The instance of an oracle set is a declaration of the oracle set. -/
theorem OSet.inst?_mem_decls (ρ : ParamVal) : ∀ (Q : OSet S Imp I) (ι₀ : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ) {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp},
    Q.inst? ρ ι₀ o ĩ = some (ι, xs, b) → (o, xs, b) ∈ Q.decls
  | .nil, _, _, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι₀, o, ĩ, _, _, _, h => by
    rw [OSet.inst?] at h
    simp only [OSet.decls, List.mem_append]
    cases h' : Q₁.inst? ρ ι₀ o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      exact Or.inr (OSet.inst?_mem_decls ρ Q₂ ι₀ o ĩ h)
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      exact Or.inl (OSet.inst?_mem_decls ρ Q₁ ι₀ o ĩ h')
  | .repl i n Q, ι₀, o, v :: ĩ, _, _, _, h => by
    rw [OSet.inst?] at h
    split at h
    · exact OSet.inst?_mem_decls ρ Q _ o ĩ h
    · cases h
  | .repl _ _ _, _, _, [], _, _, _, h => by cases h
  | .decl o' xs' b' g, ι₀, o, ĩ, _, _, _, h => by
    rw [OSet.inst?] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, -⟩ := hc
      simp [OSet.decls]
    · cases h

/-- **The instance of a package is a declaration of the package.** -/
theorem Pkg.inst?_mem_decls (ρ : ParamVal) (P : Pkg S Imp I) {av : AvailMap} {o : I.Orc}
    {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ av o ĩ = some (ι, xs, b)) : (o, xs, b) ∈ P.decls := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  have hm := OSet.inst?_mem_decls ρ Q _ _ _ hi
  simp only [Pkg.decls, List.mem_append, List.mem_flatMap]
  rcases sp with ⟨_ | n, pre⟩
  · simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact Or.inl hm
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    exact Or.inr ⟨e, List.mem_of_find?_eq_some he, hm⟩

end CatCrypt.GameLang
