/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# Replication indices of the sites of a package

The replication indices in scope at each site of a package, computed from the sites its bodies
return to, without facts. A body runs under the replication indices of its oracle set, so each
of its returns carries those indices; the indices of a site are those of its first return.

## Main results

* `OSet.retIdxs`, `Pkg.retIdxs` — the returns of an oracle set and of a package with the
  replication indices in scope at each.
* `siteIdxOf`, `Pkg.siteIdx` — the replication indices of a site.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The returns of the bodies of an oracle set under the replication indices `cur`, each with
the replication indices in scope at it. -/
def OSet.retIdxs (cur : List RepIdx) : OSet S Imp I → List (Site × List RepIdx)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.retIdxs cur ++ Q₂.retIdxs cur
  | .repl i _ Q => Q.retIdxs (cur ++ [i])
  | .decl _ _ b _ => b.retSites.map fun s => (s, cur)

/-- The replication indices of a site from the returns `L`: those of its first return. -/
def siteIdxOf (L : List (Site × List RepIdx)) (s : Site) : Option (List RepIdx) :=
  (L.find? (·.1 == s)).map Prod.snd

/-- The returns of a package with their replication indices: those of its initial oracle set,
then those of the oracle set of each site under the indices of the site found so far. -/
def Pkg.retIdxs (P : Pkg S Imp I) : List (Site × List RepIdx) :=
  P.sites.foldl (fun L e => match siteIdxOf L e.1 with
    | some cur => L ++ e.2.retIdxs cur
    | none => L) (P.oracles.retIdxs [])

/-- The replication indices of a site of a package. A site no body returns to has none. -/
def Pkg.siteIdx (P : Pkg S Imp I) (s : Site) : Option (List RepIdx) := siteIdxOf P.retIdxs s

end CatCrypt.GameLang
