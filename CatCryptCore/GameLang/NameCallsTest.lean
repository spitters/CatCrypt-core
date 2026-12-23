/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.NameCalls
public import CatCryptCore.GameLang.FDHRom

/-!
# Tests of `nameCallsSteps` on FDH game 1

At the closed instance of the primitives of `fdh.ocv`, the calls of `hash` and the forgery test
`eq_D(f(pk, s), hash(hk, m))` of the operation `Oeq` of `rom(hash)` are named by
`nameCallsSteps` from the variable `21` on, evaluated by the kernel: on a small game (game 1
with only `OH` reading `hash`) and on the eager game 1 `fdhCvG₁E`, which gives the game with the
calls named `fdhCvG₁Call`. On that game `matchCtx` proposes the context `fdhCvRomCtx` of the left
plug of `rom(hash)` (`fdhCvRomMatch`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

/-- The terms of the operations of `rom(hash)`: a call `hash(k, x)` (operation `O`) and a test
`eq_D(y, hash(k, x))` (operation `Oeq`). -/
def fdhIsRomCall (P : FdhCvPrims) : Exp (fdhCvSig P) → Bool
  | .app h [_, M] =>
    h == (FdhCvFn.hash : (fdhCvSig P).Fn) ||
      (h == (FdhCvFn.eq_D : (fdhCvSig P).Fn) && match M with
        | .app g [_, _] => g == (FdhCvFn.hash : (fdhCvSig P).Fn)
        | _ => false)
  | _ => false

/-- A small game: game 1 with only `OH` reading `hash`; its call is named `21`. -/
theorem fdhNameCalls_small :
    Seq.run (nameCallsSteps (fdhIsRomCall fdhCvPrims₀) 21
        (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁ fdhCvPrims₀) .yield .yield))
      (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁ fdhCvPrims₀) .yield .yield) =
      some (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) .yield .yield) := by
  decide +kernel

/-- **`nameCallsSteps` on FDH game 1**: the eager game 1 with the three calls named `21`, `22`
and `23` is the game `fdhCvG₁Call` of `FDHRom.lean`. -/
theorem fdhNameCalls_G₁ :
    Seq.run (nameCallsSteps (fdhIsRomCall fdhCvPrims₀) 21 (fdhCvG₁E fdhCvPrims₀ 0 0))
      (fdhCvG₁E fdhCvPrims₀ 0 0) = some (fdhCvG₁Call fdhCvPrims₀ 0 0) := by
  decide +kernel

/-- **`matchCtx` after `nameCallsSteps`** proposes the context of the left plug of `rom(hash)`. -/
theorem fdhNameCalls_matchCtx :
    (Seq.run (nameCallsSteps (fdhIsRomCall fdhCvPrims₀) 21 (fdhCvG₁E fdhCvPrims₀ 0 0))
      (fdhCvG₁E fdhCvPrims₀ 0 0)).bind (matchCtx (fdhCvRomEquiv fdhCvPrims₀) [.O, .Oeq]) =
      some (fdhCvRomCtx fdhCvPrims₀ 0 0) := by
  rw [fdhNameCalls_G₁, Option.bind_some, fdhCvRomMatch]

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
