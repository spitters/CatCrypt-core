/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.Normalize

/-!
# Merging arrays of the game language

CryptoVerif's `merge_arrays x y₁ … yₙ`: arrays defined at disjoint index sets, typically in
exclusive branches of one program point, are replaced by the single array `x`. The shallow form
on games with explicit states is `merge_arrays` of core `CryptoVerif/Exact.lean`, a map of states
exact on an invariant expressing the disjointness. On the game language the merge is the inverse
of `saRename` (core `GameLang/Pass/Erase.lean`), which splits the definitions of one array at
given paths into arrays of other names: the pass collects the paths of the definitions of the
arrays `ys` (`Pkg.defsOf`), renames the definition at each path, and the reads it dominates, to
`x` (`Body.saR y _ []`), and accepts the result only when `saRename x` with those paths maps it
back to the game. Soundness at bound `0` is that of `saRename`, read backwards (`Realizes` is
symmetric): the disjointness is checked by the side conditions of `saRename` (call-local arrays,
not read by guards, not drawn at the first activation, and `Body.saOk`).

## Main definitions

* `Body.defsOf`, `Branches.defsOf`, `OSet.defsOf`, `Pkg.defsOf` — the paths of the definitions
  of the arrays `ys`, with their names.
* `mergeArrays` — the pass.

## Main results

* `ExportEnc.argsSized_mergeRen` — the renaming keeps the sizes of the encoded arguments.
* `mergeArrays_spec` — the result maps back to the game under `saRename`.
* `mergeArrays_sound` — soundness at bound `0` for games.

## References

* Blanchet, *CryptoVerif: a computationally-sound security protocol verifier* (manual, the
  `merge_arrays` transformation).

Search words: merge arrays, merge_arrays, SArename inverse, disjoint index sets, renaming.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The paths of the definitions -/

mutual

/-- The paths of the definitions of the arrays `ys` in a body, with the defined array, in the
path convention of `Body.saR`: the search stops at a definition of an array of `ys`. -/
def Body.defsOf (ys : List Var) (p : Path) : Body S Imp → List (Path × Var)
  | .ret .. | .yield | .abort _ => []
  | .sample z _ k | .assign z _ k => if ys.contains z then [(p, z)] else k.defsOf ys (p ++ [0])
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.defsOf ys (p ++ [0]) ++ k₂.defsOf ys (p ++ [1])
  | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.defsOf ys (p ++ [0])
  | .find bs k => Branches.defsOf ys p 0 bs ++ k.defsOf ys (p ++ [bs.length])

/-- `Body.defsOf` in the branches of a `find`, the branch `j` at the path `p ++ [j]`. -/
def Branches.defsOf (ys : List Var) (p : Path) : ℕ → Branches S Imp → List (Path × Var)
  | _, .nil => []
  | j, .cons _ _ _ k rest => k.defsOf ys (p ++ [j]) ++ Branches.defsOf ys p (j + 1) rest

end

/-- The definitions of the arrays `ys` in the bodies of an oracle set, each body from the path
`[]`. -/
def OSet.defsOf (ys : List Var) : OSet S Imp I → List (Path × Var)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.defsOf ys ++ Q₂.defsOf ys
  | .repl _ _ Q => Q.defsOf ys
  | .decl _ _ b _ => b.defsOf ys []

/-- The definitions of the arrays `ys` in the bodies of a package. -/
def Pkg.defsOf (ys : List Var) (P : Pkg S Imp I) : List (Path × Var) :=
  P.oracles.defsOf ys ++ P.sites.flatMap fun e => e.2.defsOf ys

/-! ## The pass -/

/-- The renaming of the merge: for each array `y` of `ys`, its definitions at the paths of `nm`
named `y` become definitions of `x`, with the reads they dominate (`Body.saR y`). -/
def mergeRen (x : Var) (nm : List (Path × Var)) (ys : List Var) (P : Pkg S Imp I) :
    Pkg S Imp I :=
  ys.foldl (fun Q y =>
    Q.mapBody (Body.saR y ((nm.filter fun e => e.2 == y).map fun e => (e.1, x)) [])) P

/-- **CryptoVerif's `merge_arrays x ys`.** The definitions of the arrays `ys` and the reads they
dominate renamed to `x`, accepted when `saRename x` at the paths of those definitions maps the
result back to the package; `none` otherwise. -/
def mergeArrays (x : Var) (ys : List Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if saRename x (P.defsOf ys) (mergeRen x (P.defsOf ys) ys P) = some P then
    some (mergeRen x (P.defsOf ys) ys P)
  else none

/-- The package `mergeArrays` returns is mapped back to the package by `saRename`. -/
theorem mergeArrays_spec {x : Var} {ys : List Var} {P P' : Pkg S Imp I}
    (h : mergeArrays x ys P = some P') :
    P' = mergeRen x (P.defsOf ys) ys P ∧ saRename x (P.defsOf ys) P' = some P := by
  unfold mergeArrays at h
  split_ifs at h with hc
  cases h
  exact ⟨rfl, hc⟩

/-- The renaming of the merge keeps the sizes of the encoded arguments. -/
theorem ExportEnc.argsSized_mergeRen {enc : ExportEnc S I} (x : Var) (nm : List (Path × Var)) :
    ∀ (ys : List Var) {P : Pkg S Imp I}, enc.ArgsSized P → enc.ArgsSized (mergeRen x nm ys P)
  | [], _, h => h
  | _ :: ys, _, h => ExportEnc.argsSized_mergeRen x nm ys (ExportEnc.argsSized_mapBody _ h)

/-- **Soundness of `mergeArrays` for games.** A game and the game `mergeArrays x ys` returns are
indistinguishable with bound `0`, when the encoded arguments are sized. -/
theorem mergeArrays_sound (ρ : ParamVal) (enc : ExportEnc S I) {x : Var} {ys : List Var}
    {G G' : Game S I} (hS : enc.ArgsSized G) (h : mergeArrays x ys G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨rfl, hb⟩ := mergeArrays_spec h
  have hr := saRename_sound ρ enc x _ (ExportEnc.argsSized_mergeRen x _ ys hS) hb
  exact fun ζ => (hr ζ).symm

end CatCrypt.GameLang
