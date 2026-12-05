/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF

/-!
# Definitions at exclusive sites: design and conservativity

## Design

CryptoVerif lets a variable be defined at several places of a game when at most one of them runs
for each replication index. Its `expand` copies the continuation of a test into both branches, and
when the continuation outputs, the oracles made available by that output are copied too: the
channel front end of every imported channel proof (Noise NK, pq-ssh, TLS, WireGuard) then
declares the same oracles, defining the same variables, at two sites, one returned to by each
branch. The check of packages `Pkg.wfB` (core `GameLang/WF.lean`) required `Pkg.allDefs` without
duplicates: each variable drawn or defined in one declaration (several definitions inside one
body were already allowed, the facts of `Body.wfB` forbidding a second definition on a path).

Two routes were compared. (a) The check admits a variable defined by several declarations that
lie in exclusive branches. (b) The importer renames the copies apart and a proved pass merges
them back, the inverse of CryptoVerif's `merge_arrays`. Route (b) needs a merge pass with its
soundness for every game of every channel proof, and leaves each emitted game different from
CryptoVerif's; route (a) is a static check of the game as CryptoVerif prints it. Route (a) is
taken; it is the more general, since a renamed game passes it as well.

**The invariant.** The check works on the *shapes* of the declarations (`Pkg.shapes`): for each
declaration, in the order of `Pkg.decls`, the site whose oracle set declares it (`none` for the
initial oracle set), the variables it defines (its arguments and `Body.defs` of its body) and the
sites its body returns to (`Body.retSites`). The *path* of a declaration (`Pkg.declPath`) lists
the steps `(p, t)` from it up to the initial oracle set, `t` the site declaring the current
declaration and `p` the position of the only declaration whose body returns to `t`. Two
declarations are exclusive (`Pkg.Excl`) when their paths fork at a body: steps `(p, t)` and
`(p, t')` with `t ≠ t'`. One run of a body ends at one `return`, so one call of the body `p`
makes the oracles of at most one of `t` and `t'` available. The declarative invariant of
`Pkg.WF` is now:

* `initApart` — no declaration defines a drawn variable;
* `defsApart` (`Pkg.DefsApart`) — two declarations defining a common variable are exclusive.

Types and indices need no condition of their own: every definition is checked against the one
type `Pkg.tyEnv` gives the variable, and a definition under the indices `ĩ` writes the cell
`x[ĩ]`, so definitions under different indices write different cells. The denotation of a
package does not consume the availability of an oracle (an instance may be called again at the
same indices), so the invariant is the static condition of CryptoVerif, not a fact about every
run of the denotation.

**The uses of `Nodup`.** The field `Pkg.WF.single` (`P.allDefs.Nodup`) had one reader:
`Pkg.decl_not_init` (core `GameLang/Pass/Exact.lean`), which needs only that the arguments and
definitions of a declaration are not drawn; it is now proved from `initApart`. Its users
(`Pass/Exact.lean` and `Pass/ExactOver.lean`, the `exactHop` and `removeAssign` passes)
keep their statements. No other proof reads the field: the frame, monotonicity and
defined-before-use facts of `WF.lean` and the denotation invariant `Pkg.DenInv` are proved from
the facts of `Body.wfB`, which are unchanged. The passes of `Seq.check` that read `Pkg.allDefs`
use it as a list of candidates (`Pkg.freshVar`, the normalization of `Pass/Normalize.lean`, the
hops of `Hop.lean`) and need no `Nodup`. `Pkg.wfB_mapSig` follows through `Pkg.shapes_mapSig`.

## Main results

* `Pkg.shapes_map_vars` — the defined variables of the shapes are those of the declarations.
* `Pkg.shapesOkB_of_nodup` — **conservativity**: a package whose `Pkg.allDefs` has no duplicates
  passes the new conjunct, so no package that passed the former check is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The defined variables of the shapes of a package are those of its declarations. -/
theorem Pkg.shapes_map_vars (P : Pkg S Imp I) :
    P.shapes.map (fun a => a.2.1) = P.decls.map (fun d => d.2.1.map Prod.fst ++ d.2.2.defs) := by
  simp [Pkg.shapes, Pkg.decls, declShape, List.map_flatMap, Function.comp_def]

/-- **Conservativity of the check of definitions at exclusive sites.** A package whose draws and
declarations define each variable once, the former conjunct of `Pkg.wfB`, passes the new one. -/
theorem Pkg.shapesOkB_of_nodup (P : Pkg S Imp I) (h : P.allDefs.Nodup) :
    shapesOkB P.shapes (P.init.map Prod.fst) = true := by
  have hv := P.shapes_map_vars
  unfold Pkg.allDefs at h
  rw [List.nodup_append, List.nodup_flatMap] at h
  obtain ⟨-, ⟨-, hpw⟩, hdisj⟩ := h
  have hpw' : List.Pairwise (fun u v : List Var => ∀ y ∈ u, y ∉ v) (P.shapes.map fun a => a.2.1) := by
    rw [hv, List.pairwise_map]
    refine hpw.imp fun hde y hy hy' => ?_
    exact hde (List.mem_eraseDups.2 hy) (List.mem_eraseDups.2 hy')
  have hmem : ∀ a ∈ P.shapes, ∀ y ∈ a.2.1,
      y ∈ P.decls.flatMap fun d => (d.2.1.map Prod.fst ++ d.2.2.defs).eraseDups := by
    intro a ha y hy
    have : a.2.1 ∈ P.decls.map (fun d => d.2.1.map Prod.fst ++ d.2.2.defs) :=
      hv ▸ List.mem_map_of_mem ha
    obtain ⟨d, hd, e⟩ := List.mem_map.1 this
    exact List.mem_flatMap.2 ⟨d, hd, List.mem_eraseDups.2 (e ▸ hy)⟩
  simp only [shapesOkB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨fun a ha y hy => ?_, fun a ha b hb => ?_⟩
  · have hm := hmem a ha y hy
    grind
  · by_cases hab : a.2 < b.2
    · refine Or.inr fun y hy => ?_
      rw [List.pairwise_iff_getElem] at hpw'
      have ha1 := List.mem_zipIdx_iff_getElem?.1 ha
      have hb1 := List.mem_zipIdx_iff_getElem?.1 hb
      rw [List.getElem?_eq_some_iff] at ha1 hb1
      obtain ⟨hia, ea⟩ := ha1
      obtain ⟨hib, eb⟩ := hb1
      have := hpw' a.2 b.2 (by simpa using hia) (by simpa using hib) hab
      simp only [List.getElem_map, ea, eb] at this
      simpa using this y hy
    · exact Or.inl (Or.inl (by simpa using hab))

end CatCrypt.GameLang
