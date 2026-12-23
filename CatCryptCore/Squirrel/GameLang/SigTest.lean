/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.GameLang.Sig
public import CatCryptCore.Squirrel.CryptoRule.Games.XOR

/-!
# Tests of the Squirrel signature on the templates of the one-time-pad equivalence

The templates of the `xor` equivalence (`xorTmpl`) as expressions of `sqSig`, their evaluation,
and the template test `Body.returnsTemplates` on a body that returns the real template and on a
body that draws before its return.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.SigTest

open CatCrypt.GameLang CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N} (n : N.Sym) [AddGroup (N.Val n)] (hxor : F.Hs)
  (femb : F.Fn) (j : N.Idx n) (nameE : (s : N.Sym) → N.Idx s → Exp (sqSig N F))
  (inpE : Exp (sqSig N F)) (varE : Fin 1 → Exp (sqSig N F))

/-- The real template of `xor` is the expression `hxor(x, nameMsg(k))`. -/
example : (xorTmpl n hxor femb true j).toExp nameE inpE varE =
    .app (SqFn.hash hxor) [varE 0, .app (SqFn.nameMsg n) [nameE n j]] := rfl

/-- The ideal template of `xor` is the expression `femb(nameMsg(k))`. -/
example : (xorTmpl n hxor femb false j).toExp nameE inpE varE =
    .app (SqFn.fn femb) [.app (SqFn.nameMsg n) [nameE n j]] := rfl

/-- The expression of the real template evaluates to `hxor(m, n[j])`. -/
example (e : ExpEnv (sqSig N F)) (ν : NameVal N) (m : SqMsg F)
    (hn : ∀ s i, (nameE s i).eval e = (⟨SqTy.name s, ν s i⟩ : Val (sqSig N F)))
    (hi : inpE.eval e = msgVal .empty) (hv : ∀ x, (varE x).eval e = msgVal m) :
    ((xorTmpl n hxor femb true j).toExp nameE inpE varE).eval e =
      msgVal (F.hash hxor m (.name n (ν n j))) := by
  rw [STm.eval_toExp e ν .empty (fun _ => m) nameE inpE varE hn hi hv]
  rfl

/-- The body of the real `xor` oracle at the cell `0` of used offsets: if the offset is unused,
mark it used and return the template; otherwise return nothing. It returns templates. -/
example (ok : Exp (sqSig N F) → Bool)
    (hok : ok ((xorTmpl n hxor femb true j).toExp nameE inpE varE) = true) :
    (Body.ite (Imp := ImpSig.empty (sqSig N F)) (.cell 0)
      (.setCell 0 (.app (SqFn.bool true) [])
        (.ret [(xorTmpl n hxor femb true j).toExp nameE inpE varE] 0))
      (.ret [] 0)).returnsTemplates ok = true := by
  simp [Body.returnsTemplates, hok]

/-- A body that draws before its return does not return templates. -/
example (ok : Exp (sqSig N F) → Bool) :
    (Body.sample (Imp := ImpSig.empty (sqSig N F)) 1 (SqTy.name n)
      (.ret [(xorTmpl n hxor femb true j).toExp nameE inpE varE] 0)).returnsTemplates ok =
      false := rfl

end CatCrypt.Crypto.SquirrelLogic.SigTest
