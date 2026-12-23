/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics
public import CatCryptCore.Squirrel.Examples.BasicHashFlow

/-!
# BasicHash as a package of the game language: argument checks by session progress

The package of BasicHash is `(basicHash F h).toS.toPkg`, the package `SqProtoS.toPkg` of the
protocol `FlowDesc.toSq` of the flow `basicHashFlow`. Every instance of an action is available
(`basicHash_toPkg_avail`), and a call of it passes its argument check exactly when the success
action of the block before it in the same session has run, read off the `done` arrays
(`basicHash_toPkg_acc_iff`). Every action of BasicHash is the first block of its session, so
every call passes its argument check (`basicHash_toPkg_acc`).

## Main results

* `Examples.basicHash_toPkg_avail` — every instance of the package of BasicHash is available.
* `Examples.basicHash_toPkg_acc_iff` — the argument check of a call of the package of BasicHash
  is session progress.
* `Examples.basicHash_toPkg_acc` — every call of the package of BasicHash passes its argument
  check.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic

variable {k m : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- **Every instance is available.** At a state whose initial oracle set is available every
instance of the package of BasicHash is available. -/
theorem basicHash_toPkg_avail (F : FunSig (bhNames k m V)) (h : F.Hs) (ρ : ParamVal)
    (st : DenSt (sqSig (bhNames k m V) F)) (hst : st.avail none [] = some [])
    (x : (a : BHAct) × bhIx k m a) :
    ((basicHash F h).toS.toPkg.den ρ (sqEnc F (bhActs k m))).avail st x () = true :=
  SqProtoS.toPkg_avail (basicHash F h).toS ρ st hst x

/-- **The argument check is session progress.** At a state whose initial oracle set is
available, a call of the instance `x` of the package of BasicHash on any input passes its argument
check exactly when every success action `y` of the block before that of `x` in the session of `x`
has run. -/
theorem basicHash_toPkg_acc_iff (F : FunSig (bhNames k m V)) (h : F.Hs) (ρ : ParamVal)
    (st : DenSt (sqSig (bhNames k m V) F)) (hst : st.avail none [] = some [])
    (x : (a : BHAct) × bhIx k m a) (i : (sqIface F (bhActs k m)).Arg x) :
    ((basicHash F h).toS.toPkg.den ρ (sqEnc F (bhActs k m))).acc st x () i = true ↔
      ∀ y : (b : BHAct) × bhIx k m b, (basicHashFlow F h).ok y.1 = true →
        ((basicHashFlow F h).pos y.1).val + 1 = ((basicHashFlow F h).pos x.1).val →
        (⟨(basicHashFlow F h).role x.1, (basicHashFlow F h).sess x.1 x.2⟩ :
            (r : (basicHashFlow F h).Role) × (basicHashFlow F h).Sess r) =
          ⟨(basicHashFlow F h).role y.1, (basicHashFlow F h).sess y.1 y.2⟩ →
        (st.mem.arr ((bhActs k m).varCode .done y) []).isSome := by
  rw [SqProtoS.toPkg_acc _ ρ st hst, decide_eq_true_iff]
  refine forall_congr' fun y => ?_
  simp only [SqProto.toS, basicHash, FlowDesc.toSq, Bool.and_eq_true, decide_eq_true_eq,
    and_imp]
  grind

/-- **Every call passes its argument check.** Every action of BasicHash is the first block of
its session, so at a state whose initial oracle set is available every call of the package of
BasicHash passes its argument check. -/
theorem basicHash_toPkg_acc (F : FunSig (bhNames k m V)) (h : F.Hs) (ρ : ParamVal)
    (st : DenSt (sqSig (bhNames k m V) F)) (hst : st.avail none [] = some [])
    (x : (a : BHAct) × bhIx k m a) (i : (sqIface F (bhActs k m)).Arg x) :
    ((basicHash F h).toS.toPkg.den ρ (sqEnc F (bhActs k m))).acc st x () i = true := by
  rw [basicHash_toPkg_acc_iff F h ρ st hst x i]
  simp [basicHashFlow, bhFlow]

end CatCrypt.Crypto.SquirrelLogic.Examples
