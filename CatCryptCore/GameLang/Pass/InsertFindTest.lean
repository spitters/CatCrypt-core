/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.InsertFind
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of `insertFind` and `insertLet` on the FDH fixture

The forgery test `OT(m', s)` of the FDH fixture, preceded by an inserted `find` over the signed
messages whose branch and else branch both continue with the test,

```
find u' <= qS suchthat defined(m[u']) && m' = m[u'] then OT else OT
```

and by an inserted pattern match `let x = m' in OT else OT`. The fresh variable `9` is the index
variable of the `find` and the variable of the pattern.

## Main results

* `t_insertFind`, `t_insertLet` — the passes accept the insertions.
* `t_insertFind_sound`, `t_insertLet_sound` — the games realize each other at distance `0`.
* Examples: an index variable already used by the game, and a body at the path that is not the one
  the branches continue with, are refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.InsertFindTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The branch condition `u' <= qS suchthat defined(m[u']) && m' = m[u']`, with the index
variable `9`. -/
noncomputable def qSigned : FindQ fdhSig :=
  [([(9, 1)], [(5, [.var 9 []])], .app FdhFn.eq [.var 6 [], .var 5 [.var 9 []]])]

/-- **Test of `insertFind`.** The `find` over the signed messages is inserted before the forgery
test. -/
theorem t_insertFind :
    insertFind (some 1) [1] qSigned (fdhGameT fdhOT) =
      some (fdhGameT (insFind qSigned fdhOT)) := by
  decide

/-- **Test of `insertLet`.** The pattern match `let x = m'` is inserted before the forgery
test. -/
theorem t_insertLet :
    insertLet (some 1) [1] (.var 9 FdhTy.dom) (.var 6 []) (fdhGameT fdhOT) =
      some (fdhGameT (insLet (.var 9 FdhTy.dom) (.var 6 []) fdhOT)) := by
  decide

/-- **Test of `insertFind_sound`.** The game and the game with the inserted `find` realize each
other at distance `0`. -/
theorem t_insertFind_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Realizes ((fdhGameT fdhOT).game ρ enc).sys ((fdhGameT (insFind qSigned fdhOT)).game ρ enc).sys
      fun _ _ => 0 :=
  insertFind_sound ρ enc t_insertFind

/-- **Test of `insertLet_sound`.** The game and the game with the inserted pattern match realize
each other at distance `0`. -/
theorem t_insertLet_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Realizes ((fdhGameT fdhOT).game ρ enc).sys
      ((fdhGameT (insLet (.var 9 FdhTy.dom) (.var 6 []) fdhOT)).game ρ enc).sys fun _ _ => 0 :=
  insertLet_sound ρ enc t_insertLet

/-- An index variable the game already uses (`8`, the index of the `find` of the test) is
refused. -/
example : insertFind (some 1) [1]
    [([(8, 1)], [(5, [.var 8 []])], .app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])]
    (fdhGameT fdhOT) = none := by
  decide

/-- A variable of the pattern the game already defines (`3`, the public key) is refused. -/
example : insertLet (some 1) [1] (.var 3 FdhTy.pk) (.var 6 []) (fdhGameT fdhOT) = none := by
  decide

end CatCrypt.GameLang.InsertFindTest
