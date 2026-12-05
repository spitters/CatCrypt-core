/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoTyped
public import CatCryptCore.GameLang.SeqTypedTest

/-!
# Tests of the typing of the body of a side at a call site

In the challenge signature of `SeqTypedTest`, the body of a side that returns `encOk(a)` for its
argument `a` of challenges returns a Boolean; at the call `y <- call o(z)` with `z` a challenge
and `y` a Boolean, the body of the side at the call site is well typed (`t_callAt_wellTyped`, an
instance of `Body.wellTyped_callAt`). A side whose body returns its argument, a challenge, at the
same call gives an ill-typed body (`t_callAt_illTyped`): the return is not at the result type of
the call, which is what the result types of `Body.WellTyped` exclude.

## Main results

* `sideBody`, `t_callAt_wellTyped` — a well-typed body of a side at a call site.
* `sideBodyId`, `t_callAt_illTyped` — a return at another type gives an ill-typed body.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoTypedTest

open CatCrypt.GameLang.SeqTypedTest

/-- The types of the test: the argument `0` and the term `3` are challenges, the variable `5` is
a Boolean. -/
def tyT : TyEnv cSig := ⟨[(0, CTy.chal), (3, CTy.chal), (5, CTy.bool)], []⟩

/-- The body of a side returning `encOk(a)` for its argument `a = 0`. -/
noncomputable def sideBody : Body cSig (ImpSig.empty cSig) :=
  .ret [.app CFn.encOk [.var 0 []]] 0

/-- **The body of a side at a call site is well typed**: `sideBody` at `5 <- call o(3[])`. -/
theorem t_callAt_wellTyped :
    (sideBody.callAt ([(0, CTy.chal)].map Prod.fst) [5] [.var 3 []] [] .yield).WellTyped tyT :=
  Body.wellTyped_callAt (ts := [CTy.bool]) sideBody [(0, CTy.chal)] [5] [.var 3 []] []
    ((Body.typeCheck_iff tyT (some [CTy.bool]) sideBody).1 (by decide)) (by decide) rfl
    (by decide) (by decide) (fun x hx => by simp [sideBody, Body.defs] at hx) trivial

/-- The body of a side returning its argument `a = 0`, a challenge. -/
noncomputable def sideBodyId : Body cSig (ImpSig.empty cSig) := .ret [.var 0 []] 0

/-- **A return at another type gives an ill-typed body** at the call site: the challenge
returned by `sideBodyId` is assigned to the Boolean `5`. -/
theorem t_callAt_illTyped :
    ¬ (sideBodyId.callAt [0] [5] [.var 3 []] [] .yield).WellTyped tyT := by
  rw [← Body.typeCheck_iff]
  decide

end CatCrypt.GameLang.CryptoTypedTest
