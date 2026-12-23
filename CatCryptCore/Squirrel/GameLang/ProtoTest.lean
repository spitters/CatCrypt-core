/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.GameLang.Proto

/-!
# Tests of the package of a Squirrel protocol: availability by the dependency guard

A protocol with three actions, one instance each, whose action `2` depends on the actions `0`
and `1`. After only action `0` has run, the instance of action `2` is unavailable; once both
have run, it is available.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.ProtoTest

open CatCrypt.GameLang CatCrypt.Crypto.SquirrelLogic

/-- Three actions with one instance each. -/
abbrev t25Acts : ActSig where
  Act := Fin 3
  Ix _ := Unit

/-- The instance of the action `k`. -/
def t25Inst (k : Fin 3) : (a : t25Acts.Act) × t25Acts.Ix a := ⟨k, ()⟩

variable {N : NameSig} {F : FunSig N} {C : CellSig}

/-- The protocol `P` with the dependencies of the test: action `2` depends on the actions `0`
and `1`, and no other action has a dependency. -/
def t25Proto (P : SqProtoS N F t25Acts C) : SqProtoS N F t25Acts C :=
  { P with dep := fun a _ b _ => decide (a = 2) && (decide (b = 0) || decide (b = 1)) }

/-- **A predecessor not run: a call of the instance is refused.** In a state where the `done`
array of action `1` is undefined, every call of the instance of action `2` fails its argument
check. -/
example (P : SqProtoS N F t25Acts C) (ρ : ParamVal) (st : DenSt (sqSig N F))
    (hst : st.avail none [] = some [])
    (h1 : st.mem.arr (t25Acts.varCode .done (t25Inst 1)) [] = none)
    (m : (sqIface F t25Acts).Arg (t25Inst 2)) :
    ((t25Proto P).toPkg.den ρ (sqEnc F t25Acts)).acc st (t25Inst 2) () m = false := by
  rw [SqProtoS.toPkg_acc _ ρ st hst]
  simp only [decide_eq_false_iff_not, not_forall]
  exact ⟨t25Inst 1, by simp [t25Proto, t25Inst], by simp [h1]⟩

/-- **The state after action `0` only.** From the initial state with the `done` array of action
`0` written, every call of the instance of action `2` fails its argument check. -/
example (P : SqProtoS N F t25Acts C) (ρ : ParamVal) (m : (sqIface F t25Acts).Arg (t25Inst 2)) :
    ((t25Proto P).toPkg.den ρ (sqEnc F t25Acts)).acc
      { (t25Proto P).toPkg.initSt with
        mem := (t25Proto P).toPkg.initMem.write []
          [(t25Acts.varCode .done (t25Inst 0), (sqSig N F).boolVal true)] }
      (t25Inst 2) () m = false := by
  rw [SqProtoS.toPkg_acc _ ρ _ (by simp [Pkg.initSt])]
  simp only [decide_eq_false_iff_not, not_forall]
  have hne : t25Acts.varCode .done (t25Inst 1) ≠ t25Acts.varCode .done (t25Inst 0) :=
    fun h => absurd (t25Acts.varCode_injective h).2 (by decide)
  exact ⟨t25Inst 1, by simp [t25Proto, t25Inst], by
    simp [Mem.write, Function.update_of_ne hne, Pkg.initMem]⟩

/-- **Both predecessors run: the instance is available.** -/
example (P : SqProtoS N F t25Acts C) (ρ : ParamVal) (st : DenSt (sqSig N F))
    (hst : st.avail none [] = some [])
    (_h0 : (st.mem.arr (t25Acts.varCode .done (t25Inst 0)) []).isSome = true)
    (_h1 : (st.mem.arr (t25Acts.varCode .done (t25Inst 1)) []).isSome = true) :
    ((t25Proto P).toPkg.den ρ (sqEnc F t25Acts)).avail st (t25Inst 2) () = true :=
  SqProtoS.toPkg_avail _ ρ st hst _

/-- **Both predecessors run: every call of the instance passes its argument check.** -/
example (P : SqProtoS N F t25Acts C) (ρ : ParamVal) (st : DenSt (sqSig N F))
    (hst : st.avail none [] = some [])
    (h0 : (st.mem.arr (t25Acts.varCode .done (t25Inst 0)) []).isSome = true)
    (h1 : (st.mem.arr (t25Acts.varCode .done (t25Inst 1)) []).isSome = true)
    (m : (sqIface F t25Acts).Arg (t25Inst 2)) :
    ((t25Proto P).toPkg.den ρ (sqEnc F t25Acts)).acc st (t25Inst 2) () m = true := by
  rw [SqProtoS.toPkg_acc _ ρ st hst, decide_eq_true_iff]
  rintro ⟨b, ⟨⟩⟩ hd
  fin_cases b
  · exact h0
  · exact h1
  · simp [t25Proto] at hd

end CatCrypt.Crypto.SquirrelLogic.ProtoTest
