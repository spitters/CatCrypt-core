/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SiteRepl
public import CatCryptCore.GameLang.SyntaxTest
public import CatCryptCore.GameLang.WF
public import CatCryptCore.GameLang.Pass.Exact

/-!
# Tests of sites under replication

The FDH fixture with key generation under a replication, in the shape of HPKE's `Osetup[i]`, whose
return makes the signing and test oracles of site `1` available under further replications, the
signing oracle reading the secret key of its instance of key generation:

```
foreach iH <= qH do OH(x) := return(hash(hk, x[iH]))
foreach i <= N do Ogen() := r <-R seed; pk <- pkgen(r[i]); sk <- skgen(r[i]); return(pk[i]) [site 1]
site 1 := (foreach iS <= qS do OS(m) := return(invf(sk[i], hash(hk, m[i, iS]))))
        | (foreach iT <= qT do OT(m', s) := yield)
```

Variables: `hk = 0`, `x = 1`, `r = 2`, `pk = 3`, `sk = 4`, `m = 5`, `m' = 6`, `s = 7`; replication
indices `iH = 0`, `iS = 1`, `i = 2`, `iT = 3`; parameters `qH = 0`, `qS = 1`, `N = 2`, `qT = 3`.

## Main results

* `mkGame` — the game.
* `t_mk_wfB` — the game is well formed: the site under replication reads `sk[i]` under the facts of
  the return of `Ogen[i]` (test T4 of the HPKE transcription).
* `t_mk_orcAt` — the signing oracle is an oracle of site `1` only, at depth `1`.
* `t_mk_inst` — after `Ogen[3]` returns, the instance of `OS` at `[3, 4]` runs at the indices
  `i = 3`, `iS = 4`.
* `t_mk_inst_site` — the same instance through `Pkg.inst?_site`.
* `t_mk_removeAssign_refused` — `removeAssign` of `sk`, whose term reads the draw `r[i]` of the
  replication, is refused: the pass substitutes only terms of the draws of the first activation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SiteReplTest

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)
open CatCrypt.GameLang.SyntaxTest

/-- `Ogen()` under the replication index `i = 2`. -/
noncomputable def mkOgen : Body fdhSig (ImpSig.empty fdhSig) :=
  .sample 2 FdhTy.seed <|
  .assign 3 (.app FdhFn.pkgen [.var 2 [.idx 2]]) <|
  .assign 4 (.app FdhFn.skgen [.var 2 [.idx 2]]) <|
  .ret [.var 3 [.idx 2]] 1

/-- `OS(m)` under the indices `i = 2`, `iS = 1`, reading `sk[i]`. -/
noncomputable def mkOS : Body fdhSig (ImpSig.empty fdhSig) :=
  .ret [.app FdhFn.invf [.var 4 [.idx 2], .app FdhFn.hash [.var 0 [], .var 5 [.idx 2, .idx 1]]]] 2

/-- The oracle set of site `1`. -/
noncomputable def mkSite : OSet fdhSig (ImpSig.empty fdhSig) fdhIface :=
  .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] mkOS))
    (.repl 3 3 (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] .yield))

/-- The game with key generation under a replication. -/
noncomputable def mkGame : Game fdhSig fdhIface where
  init := [(0, FdhTy.key)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.repl 2 2 (.decl FdhOrcName.gen [] mkOgen))
  sites := [(1, mkSite)]

/-- **Test T4.** The game with a site under replication is well formed. -/
theorem t_mk_wfB : mkGame.wfB = true := by decide

/-- The signing oracle is an oracle of site `1` only, at depth `1`. -/
theorem t_mk_orcAt : mkGame.OrcAt FdhOrcName.sign 1 1 :=
  mkGame.orcAt_of_orcAtB _ _ _ (by decide)

/-- The parameters of the tests: every bound is `5`. -/
def ρ₅ : ParamVal := fun _ => 5

/-- The availability after the instance `Ogen[3]` returned to site `1`. -/
noncomputable def avGen : AvailMap :=
  (mkGame.initSt.after [(2, 3)] (some 1) (Mem.empty fdhSig)).avail

/-- **The instance of the signing oracle at `[3, 4]`** runs at the indices `i = 3`, `iS = 4`. -/
theorem t_mk_inst :
    mkGame.inst? ρ₅ avGen FdhOrcName.sign [3, 4] =
      some ([(2, 3), (1, 4)], [(5, FdhTy.dom)], mkOS) := by
  rfl

/-- **The same instance through `Pkg.inst?_site`**, from the instance of the oracle set of the
site at `[4]`. -/
theorem t_mk_inst_site :
    mkGame.inst? ρ₅ avGen FdhOrcName.sign ([3] ++ [4]) =
      some ([(2, 3), (1, 4)], [(5, FdhTy.dom)], mkOS) :=
  mkGame.inst?_site (Q := mkSite) (ι := [(2, 3)]) ρ₅ t_mk_orcAt rfl rfl rfl

/-- The index values of the instance are its index list (`Pkg.inst?_vals`). -/
example : IdxEnv.vals [(2, 3), (1, 4)] = [3, 4] :=
  mkGame.inst?_vals ρ₅ (AvailMap.Wf.after (AvailMap.wf_initSt mkGame) _ _ _) _ _ t_mk_inst

/-- **`removeAssign` across a site under replication is refused**: the term `skgen(r[i])` of `sk`
reads a draw of the replication at its indices, and `removeAssign` takes only terms of the draws
of the first activation at the empty indices. -/
theorem t_mk_removeAssign_refused : removeAssign 4 mkGame = none := by decide

end CatCrypt.GameLang.SiteReplTest
