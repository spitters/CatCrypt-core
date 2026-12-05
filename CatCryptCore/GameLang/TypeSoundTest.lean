/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.TypeSound
public import CatCryptCore.GameLang.TypingTest

/-!
# Tests of the type soundness of the game language

On the FDH fixture with its typed interpretation `fdhTyped`: the keyed hash evaluates to a hash
value at a well-typed environment where its reads are defined, the initial memory of the FDH game
is well typed, and every call of the FDH game from a state of the invariant with a well-typed
memory keeps its memory well typed, for encodings of typed arguments.

## Main results

* `t_eval_hash` — the value of `hash(hk, x[iH])` is a hash value.
* `t_initMem` — the initial memory of the FDH game is well typed.
* `t_den_wellTyped` — the denotation of the FDH game keeps memories well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.TypeSoundTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic SyntaxTest TypingTest

/-- **Test of `Exp.eval_hasTy`.** -/
theorem t_eval_hash (e : ExpEnv fdhSig) (he : e.WellTyped hashTys) (hd : hashTerm.Defd e) :
    (hashTerm.eval e).1 = FdhTy.dom :=
  Exp.eval_hasTy fdhTyped he _ _ t_hash_hasTy hd

/-- **Test of `Pkg.initMem_wellTyped`.** The FDH game has no cells. -/
theorem t_initMem : fdhGame.initMem.WellTyped fdhGame.tyEnv :=
  Pkg.initMem_wellTyped fdhTyped (Pkg.wfB_sound _ (by decide)) t_fdhGame_wellTyped
    fun c hc => by simp [fdhGame] at hc

/-- **Test of `Pkg.den_wellTyped`.** -/
theorem t_den_wellTyped (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (henc : enc.ArgsSized fdhGame) (hencT : enc.ArgsTyped fdhGame) {st : DenSt fdhSig}
    (hst : fdhGame.DenInv st) (hm : st.mem.WellTyped fdhGame.tyEnv) (o : fdhIface.Orc)
    (i : fdhIface.Idx o) (a : fdhIface.Arg o)
    (r : DenSt fdhSig × CvRet (fdhIface.Res o) × List fdhIface.Ev)
    (hr : ((fdhGame.den ρ enc).body st o i a).Returns r) :
    r.1.mem.WellTyped fdhGame.tyEnv :=
  Pkg.den_wellTyped ρ fdhTyped (Pkg.wfB_sound _ (by decide)) t_fdhGame_wellTyped
    (fun q => q.elim) ImpSig.empty_typed henc hencT hst
    (Pkg.denArrInv_of_arrNil (by decide) hst) hm o i a r hr

end CatCrypt.GameLang.TypeSoundTest
