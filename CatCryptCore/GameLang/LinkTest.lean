/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link
public import CatCryptCore.GameLang.CryptoTest

/-!
# Tests of the link of packages: a two-package link

The context `tCtx` of `CryptoTest` exports one oracle `O'(y)` and imports the operation `O` of
the equivalence `tEquiv`. Linking `tCtx` with a second copy of `tCtx`, which exports the operation
`O` through the stateless encoding `tImpEnc.prot` and imports `O` itself, gives a two-package link
over the imports of the second package.

```
P₁:  O'(y) := z <- call O(y); return z
P₂:  O(x)  := z <- call O(x); return z      (exported as the import O of P₁)
```

Over the keyed games of the two sides of `tEquiv`, the link realizes itself with the bound of the
equivalence (constant in the grade, read at grade `0`) at the reduction through `P₂` of the
reduction against `P₁`.

## Main results

* `tImpEnc` — the encoding of the operation of `tEquiv` as the exported oracle of `tCtx`.
* `tLink` — the two-package link.
* `t_link_realizes` — the link over the left keyed game and `P₁` over the left keyed game seen
  through `P₂`, at distance `0`.
* `t_realizes_link` — the transfer of the equivalence through the link.
* `t_ucEmulatesCSim_link` — its UC reading.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.LinkTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete CatCrypt.GameLang.CryptoTest

/-- The encoding of the operation of `tEquiv` as the exported oracle of `tCtx`: the argument is
decoded as a block, and a returned block is the answer. -/
noncomputable def tImpEnc : ImpEnc tEquiv.imp tIface where
  call q := ⟨(), (), tDecBlk q.2⟩
  ans o := match o.1 with
    | some ⟨_, .ret b⟩ => [⟨TTy.blk, (b : Bool)⟩]
    | _ => []

/-- The two-package link: `tCtx` linked with `tCtx` exporting its import through the stateless
encoding `tImpEnc.prot`. -/
noncomputable def tLink (ρ : ParamVal) :
    OProt (CvConf (tCtx.den ρ tEnc).skel × (Unit × CvConf (tCtx.den ρ tEnc).skel))
      (CvCall tIface) (CvOut tIface) tEquiv.imp.Q tEquiv.imp.A :=
  Pkg.link ρ tEnc tCtx tEnc tCtx tImpEnc.prot

/-- **Test of `Pkg.link_realizes`.** The link over the left keyed game realizes the first
package over the left keyed game seen through the second, at distance `0`. -/
theorem t_link_realizes (ρ : ParamVal) :
    Realizes ((tLink ρ).sys tReal.keyed)
      (tCtx.sysOver ρ tEnc (tReal.keyed.over (tCtx.exportProt ρ tEnc tImpEnc.prot)))
      fun _ _ => 0 :=
  Pkg.link_realizes ρ tEnc tCtx tEnc tCtx tImpEnc.prot tReal.keyed

/-- **Test of `Pkg.realizes_link`.** The link over the left keyed game realizes the link over the
right keyed game with the bound of `tEquiv` at the reduction through the second package of the
reduction against the first. -/
theorem t_realizes_link (ρ : ParamVal) :
    Realizes ((tLink ρ).sys tReal.keyed) ((tLink ρ).sys tIdeal.keyed) fun _ Z =>
      tEquiv.bound 0 ((tCtx.exportProt ρ tEnc tImpEnc.prot).simRed
        ((tCtx.den ρ tEnc).prot.reduction Z)) :=
  Pkg.realizes_link ρ tEnc tCtx tEnc tCtx tImpEnc.prot (K := tReal.keyed) (K' := tIdeal.keyed)
    fun _ => le_rfl

/-- **Test of `Pkg.ucEmulatesCSim_link`.** The UC reading of `t_realizes_link`. -/
theorem t_ucEmulatesCSim_link (ρ : ParamVal) (ζ V : Type) :
    UCEmulatesCSim ⟨Strat ζ (CvCall tIface) (CvOut tIface), ζ, Empty, Empty, V⟩
      (fun s => SPComp.bind (view ((tLink ρ).sys tReal.keyed) s)
        fun z => SPComp.pure (Sum.inl z))
      (fun s => SPComp.bind (view ((tLink ρ).sys tIdeal.keyed) s)
        fun z => SPComp.pure (Sum.inl z)) id
      (fun A Z => tEquiv.bound 0 ((tCtx.exportProt ρ tEnc tImpEnc.prot).simRed
        ((tCtx.den ρ tEnc).prot.reduction (Env.postcomp (fun z => SPComp.pure (Sum.inl z))
          (Env.postcomp (mapSum SPComp.pure A) Z))))) :=
  Pkg.ucEmulatesCSim_link ρ tEnc tCtx tEnc tCtx tImpEnc.prot (K := tReal.keyed)
    (K' := tIdeal.keyed) (fun _ => le_rfl) ζ V

end CatCrypt.GameLang.LinkTest
