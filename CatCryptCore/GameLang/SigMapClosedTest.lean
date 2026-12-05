/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapClosed
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the check at a closed instance

`wfB_closed` on the FDH fixture along the identity map of its signature.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SigMapClosedTest

open CatCrypt.GameLang.SyntaxTest

/-- The identity map of the FDH fixture signature. -/
def fdhIdMap : CvSig.Map fdhSig fdhSig where
  ty := id
  fn := id
  ev := id
  tbl := id
  ty_inj := Function.injective_id
  fn_inj := Function.injective_id
  dom_fn _ := (List.map_id _).symm
  cod_fn _ := rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl t := t.elim

/-- The FDH game passes the check, evaluated through the identity map. -/
example : fdhGame.wfB = true := by wfB_closed fdhGame via fdhIdMap, id

end CatCrypt.GameLang.SigMapClosedTest
