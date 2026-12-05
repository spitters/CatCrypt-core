/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.CryptoPkgSoundTest

/-!
# Tests of the `crypto` step at a stateful side

Test T39: the `crypto` step and its soundness at the counter package of the inlining tests
(`counterU`), plugged at the two call sites of `twoCallsU`. The equivalence relates the counter
package to itself, with bound `0`.

```
cells: c0 := f()
tick(1) := 5 <- c0; c0 := f(5); return 5
context: 7 <- tick(g()); 8 <- tick(g()); return(7, 8)
```

## Main results

* `counterEquiv` — the counter package equivalent to itself.
* `t39_crypto` — `crypto` accepts the plugged context and returns it.
* `t39_crypto_sound` — the soundness of that step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoEquivTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.CryptoPkgSoundTest

variable {S : CvSig}

/-- The counter package, equivalent to itself with bound `0`, replicated with the parameter `n`.
-/
noncomputable def counterEquiv (t : S.Ty) (f : S.Fn) (n : ParamId) : CvEquiv S where
  Op := Unit
  argTy _ := []
  resTy _ := []
  nq _ := n
  nq_inj _ _ _ := rfl
  dflt := []
  lhs q := counterU t f (fun _ => n) q
  rhs q := counterU t f (fun _ => n) q
  lhs_eq _ := rfl
  rhs_eq _ := rfl
  lhs_side q := counterU_sideB t f _ q
  rhs_side q := counterU_sideB t f _ q
  lhs_decl _ := rfl
  rhs_decl _ := rfl
  bound _ _ := 0
  bound_mono _ := monotone_const
  adv_le _ _ _ _ _ := by simp [KeyedGame.advantage]

/-- The context with two call sites, as a context of `counterEquiv`. -/
noncomputable def counterCtx {I : CvIface} (t : S.Ty) (f : S.Fn) (n : ParamId) (o : I.Orc)
    (g : S.Fn) : CryptoCtx S (counterEquiv t f n) I :=
  twoCallsU o g

/-- **Test T39, the step.** `crypto` accepts the context with the counter package plugged and
returns it. -/
theorem t39_crypto {I : CvIface} (t : S.Ty) (f : S.Fn) (n : ParamId) (o : I.Orc) (g : S.Fn) :
    crypto (counterEquiv t f n) (counterCtx t f n o g)
        ((twoCallsU (S := S) o g).plugPkg (counterU t f (fun _ => n) 0)) =
      some ((twoCallsU (S := S) o g).plugPkg (counterU t f (fun _ => n) 0)) := by
  have hok : (twoCallsU (S := S) o g).plugPkgOk (counterU t f (fun _ => n) 0) = true := rfl
  have hsep : (twoCallsU (S := S) o g).plugSepOk (counterU t f (fun _ => n) 0) = true := rfl
  have hc : ((((((((twoCallsU (S := S) o g).plugPkgOk (counterU t f (fun _ => n) 0) &&
      (twoCallsU (S := S) o g).plugPkgOk (counterU t f (fun _ => n) 0)) &&
      (twoCallsU (S := S) o g).plugSepOk (counterU t f (fun _ => n) 0)) &&
      (twoCallsU (S := S) o g).plugSepOk (counterU t f (fun _ => n) 0)) &&
      (counterU t f (fun _ => n) 0).sideOk (fun _ => n)) &&
      (counterU t f (fun _ => n) 0).sideOk (fun _ => n)) &&
      (twoCallsU (S := S) o g).siteCurOk) &&
      decide ((twoCallsU (S := S) o g).plugPkg (counterU t f (fun _ => n) 0) =
        (twoCallsU (S := S) o g).plugPkg (counterU t f (fun _ => n) 0))) = true := by
    simp only [hok, hsep, counterU_sideOk, twoCallsU_siteCurOk, decide_true, Bool.and_self]
  unfold crypto cryptoSides
  exact ite_eq_left hc

/-- **Test T39, soundness.** The game of the context with the counter package plugged realizes
itself with the bound of the step, by `crypto_sound`. -/
theorem t39_crypto_sound {I : CvIface} [Fintype I.Orc] (ρ : ParamVal) (enc : ExportEnc S I)
    (t : S.Ty) (f : S.Fn) (n : ParamId) (o : I.Orc) (g : S.Fn) :
    Realizes (((twoCallsU (S := S) o g).plugPkg (counterU t f (fun _ => n) 0)).game ρ enc).sys
      (((twoCallsU (S := S) o g).plugPkg (counterU t f (fun _ => n) 0)).game ρ enc).sys
      (cryptoBound ρ enc (counterEquiv t f n) (counterCtx t f n o g)) :=
  crypto_sound ρ enc (t39_crypto t f n o g)

end CatCrypt.GameLang.CryptoEquivTest
