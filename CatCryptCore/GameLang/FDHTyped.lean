/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.TypingClosed
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Games

/-!
# The games of the imported FDH trace are well typed

Each of the eighteen games of the CryptoVerif trace of `fdh.ocv` (
`CryptoVerifLogic/Import/FDH/Games.lean`) is well typed under the types it infers: its syntax is
the image under `fdhCvSigMap P` of the game at the closed instance `fdhCvPrims₀`, whose type check
the kernel evaluates (`typeCheck_closed`, through `Pkg.typeCheck_mapSig` and `Pkg.typeCheck_iff`).

## Main results

* `fdhCvG₁_wellTyped`, `fdhCvG₂_wellTyped`, `fdhCvG₃_wellTyped`, `fdhCvG₄_wellTyped`,
  `fdhCvG₅_wellTyped`, `fdhCvG₆_wellTyped`, `fdhCvG₇_wellTyped`, `fdhCvG₈_wellTyped`,
  `fdhCvG₉_wellTyped`, `fdhCvG₁₀_wellTyped`, `fdhCvG₁₁_wellTyped`, `fdhCvG₁₂_wellTyped`,
  `fdhCvG₁₃_wellTyped`, `fdhCvG₁₄_wellTyped`, `fdhCvG₁₅_wellTyped`, `fdhCvG₁₆_wellTyped`,
  `fdhCvG₁₇_wellTyped`, `fdhCvG₁₈_wellTyped` — the games are well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.FDHTyped

open CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

/-- Game 1 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁ P qH qS).WellTyped (fdhCvG₁ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 2 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₂_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₂ P qH qS).WellTyped (fdhCvG₂ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₂ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 3 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₃_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₃ P qH qS).WellTyped (fdhCvG₃ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₃ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 4 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₄_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₄ P qH qS).WellTyped (fdhCvG₄ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₄ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 5 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₅_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₅ P qH qS).WellTyped (fdhCvG₅ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₅ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 6 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₆_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₆ P qH qS).WellTyped (fdhCvG₆ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₆ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 7 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₇_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₇ P qH qS).WellTyped (fdhCvG₇ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₇ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 8 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₈_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₈ P qH qS).WellTyped (fdhCvG₈ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₈ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 9 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₉_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₉ P qH qS).WellTyped (fdhCvG₉ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₉ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 10 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₀_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₀ P qH qS).WellTyped (fdhCvG₁₀ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₀ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 11 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₁_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₁ P qH qS).WellTyped (fdhCvG₁₁ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₁ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 12 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₂_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₂ P qH qS).WellTyped (fdhCvG₁₂ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₂ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 13 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₃_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₃ P qH qS).WellTyped (fdhCvG₁₃ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₃ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 14 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₄_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₄ P qH qS).WellTyped (fdhCvG₁₄ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₄ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 15 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₅_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₅ P qH qS).WellTyped (fdhCvG₁₅ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₅ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 16 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₆_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₆ P qH qS).WellTyped (fdhCvG₁₆ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₆ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 17 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₇_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₇ P qH qS).WellTyped (fdhCvG₁₇ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₇ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- Game 18 of the trace is well typed under the types it infers, by the type checker at the
closed instance. -/
theorem fdhCvG₁₈_wellTyped (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCvG₁₈ P qH qS).WellTyped (fdhCvG₁₈ P qH qS).tyEnv := by
  typeCheck_closed (fdhCvG₁₈ fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

end CatCrypt.GameLang.FDHTyped
