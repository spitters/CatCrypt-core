/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.InlineSeq

/-!
# From the form over imports to the game form

A game is its own game without imports, and the keyed game of the empty imports has no operation.
A realization of two games over this keyed game (`Pkg.sysOver`) is therefore a realization of the
games themselves (`Pkg.realizes_game_of_over`), at the same bound. The game form of a pass
follows from its theorem over imports by this transport.

## Main results

* `emptyImpKeyed` — the keyed game of the empty imports.
* `Pkg.toGame_game` — a game is its own game without imports.
* `Pkg.realizes_game_of_over` — the transport.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-- The empty import signature has no operation. -/
instance : IsEmpty (ImpSig.empty S).Op := inferInstanceAs (IsEmpty Empty)

/-- The keyed game of the empty imports. -/
noncomputable def emptyImpKeyed : KeyedGame (ImpSig.empty S).Q (ImpSig.empty S).A where
  Key := Unit
  State := Unit
  keyDist := PMF.pure ()
  oracle _ _ q := q.elim
  init := ()

/-- A game is its own game without imports. -/
theorem Pkg.toGame_game (G : Game S I) : G.toGame = G := by
  have hB : ∀ b : Body S (ImpSig.empty S), b.toGame = b := by
    intro b
    induction b using Body.rec
      (motive_2 := fun bs => Branches.toGame bs = bs) with
    | call _ q _ _ _ => exact q.elim
    | _ => simp_all [Body.toGame, Branches.toGame]
  have hQ : ∀ Q : OSet S (ImpSig.empty S) I, Q.toGame = Q := by
    intro Q
    induction Q with
    | decl o xs b g => simp [OSet.toGame, hB b]
    | _ => simp_all [OSet.toGame]
  cases G
  simp [Pkg.toGame, hQ]

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Transport.** Games that realize each other over the keyed game of the empty imports realize
each other as games, at the same bound. -/
theorem Pkg.realizes_game_of_over {G G' : Game S I}
    {ε : (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ENNReal}
    (h : Realizes (G.sysOver ρ enc emptyImpKeyed) (G'.sysOver ρ enc emptyImpKeyed) ε) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys ε := by
  have h₁ := Pkg.toGame_den ρ enc G emptyImpKeyed
  have h₃ := Pkg.toGame_den ρ enc G' emptyImpKeyed
  rw [Pkg.toGame_game] at h₁ h₃
  intro ζ
  simpa using ((h₁ ζ).symm.triangle (h ζ)).triangle (h₃ ζ)

end CatCrypt.GameLang
