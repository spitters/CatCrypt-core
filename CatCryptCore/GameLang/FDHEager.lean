/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EagerArray
public import CatCryptCore.GameLang.SimAvg
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.TabSig

/-!
# FDH: the eager form of game 8

Game 8 of the trace of `fdh.ocv` draws the preimage `x_1` (variable `12`) of a signature in the
else branch of the `find` of `OS`, at the first query of a message, and later queries of `OS` and
`OH` read it through `find`. The left side of `remove_invf(f)` draws the table of preimages at
once. In the extended signature `fdhTabSig P qS`, whose tables have `qS + 1` slots, the eager form
of game 8 (`fdhCvG₈E`) draws a uniform table (variable `30`) in its first activation and assigns
`at(tab, i)` to `x_1[i]` in place of the draw (`Body.drawToRead`); its draws of the first
activation are those of the image of game 8 and a uniform table (`fdhCvG₈E_keyDist`), the key
fact `hkey` of `Pkg.indist_of_stateSlots`.

## Main results

* `fdhTabVar`, `fdhTabAt` — the variable of the table and the read of its entry at the slot of
  `OS`.
* `fdhCvG₈E` — the eager form of game 8 in the extended signature.
* `fdhCvG₈E_keyDist` — its initial draws: those of game 8 and a uniform table.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable (P : FdhCvPrims)

/-- The variable of the table of preimages, drawn in the first activation of the eager games. -/
def fdhTabVar : Var := 30

/-- The entry of the table at the slot of the replication index `i`: `at(tab, i)`. -/
def fdhTabAt (n : ℕ) (i : RepIdx) : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], .idx i]

/-- **The eager form of game 8** in the extended signature with `qS + 1` slots: the image of
game 8 with the table drawn in the first activation and the preimage `x_1` of `OS` read off it at
the slot of the instance. -/
noncomputable def fdhCvG₈E (qH qS : ℕ) : Game (fdhTabSig P qS) (fdhCvIface P qH qS) :=
  { (fdhTabGame P qS (fdhCvG₈ P qH qS)).mapBody (Body.drawToRead 12 (fdhTabAt P qS 1)) with
    init := [(fdhTabVar, Sum.inr FdhTabTy.tab)] }

/-- **The initial draws of the eager form of game 8** are those of the image of game 8 followed by
a uniform table. -/
theorem fdhCvG₈E_keyDist (qH qS : ℕ) :
    tkeyDist (fdhCvG₈E P qH qS).init =
      (tkeyDist (fdhTabGame P qS (fdhCvG₈ P qH qS)).init).bind fun _ =>
        (PMF.uniformFintype (Fin (qS + 1) → P.D)).map fun t =>
          (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())) := by
  change (PMF.uniformFintype (Fin (qS + 1) → P.D)).bind (fun v => (PMF.pure ()).map fun k => (v, k))
    = (PMF.pure ()).bind fun _ => (PMF.uniformFintype (Fin (qS + 1) → P.D)).map fun t => (t, ())
  rw [PMF.pure_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
