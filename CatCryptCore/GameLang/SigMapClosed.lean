/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapWF

/-!
# The well-formedness check at a closed instance

A game over a signature with free parameters is not evaluated by `decide`. When its syntax is
the image under a signature map of a game over a closed instance of the signature, its check is
the check of that game (`Pkg.wfB_mapSig`), which the kernel evaluates. For a family of signatures
whose type codes and function symbols do not depend on the parameters, the map is the identity on
both, and the image is the game itself up to definitional unfolding.

## Main results

* `Pkg.wfB_of_mapSig_eq` — a package equal to the image of a package passing the check passes it.
* `wfB_closed` — the tactic closing `P.wfB = true` from a closed instance `P₀` and a map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S S' : CvSig}

/-- **The check at a closed instance.** A package equal to the image under a signature map of a
package passing `Pkg.wfB` passes it. -/
theorem Pkg.wfB_of_mapSig_eq {Imp : ImpSig S} {Imp' : ImpSig S'} {I I' : CvIface}
    (m : CvSig.Map S S') (mi : ImpSig.Map m Imp Imp') (mo : I.Orc → I'.Orc)
    {P₀ : Pkg S Imp I} {P : Pkg S' Imp' I'} (h : P = P₀.mapSig m mi mo) (h₀ : P₀.wfB = true) :
    P.wfB = true := by
  rw [h, Pkg.wfB_mapSig]
  exact h₀

/-- `wfB_closed P₀ via m, mo` closes `G.wfB = true` for a game `G` that is definitionally the
image of the game `P₀` over a closed signature under the signature map `m`, the empty import map
and the map of oracle names `mo`; the check of `P₀` is evaluated by the kernel. -/
macro "wfB_closed " P₀:term " via " m:term ", " mo:term : tactic =>
  `(tactic| exact Pkg.wfB_of_mapSig_eq $m (ImpSig.Map.empty $m) $mo (P₀ := $P₀) rfl
    (by decide +kernel))

end CatCrypt.GameLang
