/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Games
public import CatCryptCore.GameLang.Eagerize
public import CatCryptCore.GameLang.Pass.Exact
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Steps

/-!
# FDH game 7 to game 8: `remove assignments of binder sk`

CryptoVerif's instruction `remove assignments of binder sk` from game 7 to game 8 of the trace of
`fdh.ocv` replaces the reads of `sk <- skgen(r)`, defined in the initial oracle `Ogen` from its
draw `r`, by `skgen(r)` in `OS`, and removes the assignment. The checker's `removeAssign` asks the
term to read draws of the first activation only, and `inlineLocal` every read in the defining call;
neither applies to game 7, where `r` is drawn in `Ogen`. Moving the draw of `r` at the head of
`Ogen` into the draws of the first activation (`eagerize`, core `Eagerize.lean`) gives a game where
`removeAssign 4` applies, and its result is game 8 with the same draw moved; so games 7 and 8
realize each other through their eager forms (`eagerize_sound`, `removeAssign_sound`, whose
facts over array reads follow from the prefix-free encoding `fdhCvEnc_idxPrefixFree` through
`Pkg.denArrKept`).

## Main results

* `fdhCvG₇Eager`, `fdhCvG₈Eager` — games 7 and 8 with the draw of `r` in the first activation.
* `fdhCvG₇_eagerize`, `fdhCvG₈_eagerize`, `fdhCvG₇Eager_removeAssign` — the passes.
* `fdhCvG₇_indist_G₈` — games 7 and 8 realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- Game 7 with the draw of `r` (variable `1`) at the head of `Ogen` moved into the draws of the
first activation. -/
def fdhCvG₇Eager (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := [(1, FdhCvTy.seed)]
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen
      []
      (.assign 8
         (.app FdhCvFn.pkgen [.var 1 []])
         (.assign 4 (.app FdhCvFn.skgen [.var 1 []]) (.ret [.var 8 []] 1)))
  sites := (fdhCvG₇ P qH qS).sites

/-- Game 8 with the draw of `r` (variable `1`) at the head of `Ogen` moved into the draws of the
first activation. -/
def fdhCvG₈Eager (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := [(1, FdhCvTy.seed)]
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen [] (.assign 8 (.app FdhCvFn.pkgen [.var 1 []]) (.ret [.var 8 []] 1))
  sites := (fdhCvG₈ P qH qS).sites

/-- `eagerize` moves the draw of `r` of game 7 into the first activation. -/
theorem fdhCvG₇_eagerize (qH qS : ℕ) :
    CatCrypt.GameLang.eagerize (EagerSpec.mk 1) (fdhCvG₇ P qH qS) = some (fdhCvG₇Eager P qH qS) :=
  rfl

/-- `eagerize` moves the draw of `r` of game 8 into the first activation. -/
theorem fdhCvG₈_eagerize (qH qS : ℕ) :
    CatCrypt.GameLang.eagerize (EagerSpec.mk 1) (fdhCvG₈ P qH qS) = some (fdhCvG₈Eager P qH qS) :=
  rfl

/-- **`removeAssign 4` applies to the eager game 7** and gives the eager game 8: `sk` is
`skgen(r)` with `r` a draw of the first activation. -/
theorem fdhCvG₇Eager_removeAssign (qH qS : ℕ) :
    removeAssign 4 (fdhCvG₇Eager P qH qS) = some (fdhCvG₈Eager P qH qS) :=
  rfl

/-- The eager game 7 is well formed. -/
theorem fdhCvG₇Eager_wfB (qH qS : ℕ) : (fdhCvG₇Eager P qH qS).wfB = true := by
  wfB_closed (fdhCvG₇Eager fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- The encodings of the interface give each declaration of the eager game 7 its arguments. -/
theorem fdhCvG₇Eager_argsSized (qH qS : ℕ) :
    (fdhCvEnc P qH qS).ArgsSized (fdhCvG₇Eager P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₇Eager, fdhCvG₇, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [fdhCvEnc]

/-- The encodings of the FDH interface send at most one index of each oracle to the empty index
list, the hypothesis of `eagerize_sound`. -/
theorem fdhCvEnc_idx_nil (qH qS : ℕ) (o : FdhCvOrc) (i i' : fdhCvIdx qH qS o)
    (h : (fdhCvEnc P qH qS).idx o i = []) (h' : (fdhCvEnc P qH qS).idx o i' = []) : i = i' := by
  cases o <;> simp [fdhCvEnc] at h h' ⊢ <;> rfl

/-- **Games 7 and 8 of the FDH trace realize each other with bound `0`**: CryptoVerif's
`remove assignments of binder sk`, through the eager forms of the games, where `removeAssign 4`
of the checker applies. -/
theorem fdhCvG₇_indist_G₈ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₇ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have henc := fdhCvEnc_idx_nil P qH qS
  have r1 := eagerize_sound ρ (fdhCvEnc P qH qS) henc (fdhCvG₇_eagerize P qH qS)
  have r2 := removeAssign_sound ρ (fdhCvEnc P qH qS) 4
    (Pkg.wfB_sound _ (fdhCvG₇Eager_wfB P qH qS)) (fdhCvG₇Eager_argsSized P qH qS)
    (Pkg.denArrKept (Pkg.wfB_sound _ (fdhCvG₇Eager_wfB P qH qS))
      (fdhCvG₇Eager_argsSized P qH qS) (fdhCvEnc_idxPrefixFree P qH qS))
    (fdhCvG₇Eager_removeAssign P qH qS)
  have r3 := eagerize_sound ρ (fdhCvEnc P qH qS) henc (fdhCvG₈_eagerize P qH qS)
  have h := (r1.trans r2).trans fun ζ => (r3 ζ).symm
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
