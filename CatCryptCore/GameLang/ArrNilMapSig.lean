/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapWF

/-!
# Facts over array reads along a signature map

A package has no facts over array reads in its site contexts (`Pkg.ArrNil`) exactly when its image
along a signature map has none: the map sends the contexts of returns to their images
(`Pkg.retCtxs_mapSig`) and keeps the length of every list of facts. As for the well-formedness
check (`Pkg.wfB_of_mapSig_eq`), the check of a context with parameters is that of the context at a
closed instance, which the kernel evaluates.

## Main results

* `Pkg.arrNilB_mapSig` — the check is invariant under signature maps.
* `Pkg.arrNil_of_mapSig_eq` — the check of a package from that of a closed instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S S' : CvSig}

/-- **No facts over array reads along a signature map**: the image of a package has no facts over
array reads in its site contexts exactly when the package has none. -/
theorem Pkg.arrNilB_mapSig {Imp : ImpSig S} {Imp' : ImpSig S'} {I I' : CvIface}
    (m : CvSig.Map S S') (mi : ImpSig.Map m Imp Imp') (mo : I.Orc → I'.Orc) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).arrNilB = P.arrNilB := by
  unfold Pkg.arrNilB
  rw [Pkg.retCtxs_mapSig, List.all_map]
  congr 1
  funext e
  simp only [Function.comp_apply, mapRetCtx, Pkg.siteCtx_mapSig]
  cases P.siteCtx e.1 <;> simp [Ctx.mapSig, Facts.mapSig]

/-- **No facts over array reads at a closed instance**: a package that is the image of `P₀` along a
signature map has no facts over array reads when `P₀` has none. -/
theorem Pkg.arrNil_of_mapSig_eq {Imp : ImpSig S} {Imp' : ImpSig S'} {I I' : CvIface}
    (m : CvSig.Map S S') (mi : ImpSig.Map m Imp Imp') (mo : I.Orc → I'.Orc)
    {P₀ : Pkg S Imp I} {P : Pkg S' Imp' I'} (h : P = P₀.mapSig m mi mo) (h₀ : P₀.arrNilB = true) :
    P.ArrNil := by
  rw [Pkg.ArrNil, h, Pkg.arrNilB_mapSig]
  exact h₀

end CatCrypt.GameLang
