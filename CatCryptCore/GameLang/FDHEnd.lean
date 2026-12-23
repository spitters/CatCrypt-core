/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHChain
public import CatCryptCore.GameLang.FDHNoForge
public import CatCryptCore.GameLang.FDHRom
public import CatCryptCore.GameLang.FDHRomSim
public import CatCryptCore.GameLang.FDHOwStep
public import CatCryptCore.GameLang.FDHRemoveInvfStep
public import CatCryptCore.GameLang.FDHOwLink
public import CatCryptCore.GameLang.FDHEagerOw14
public import CatCryptCore.GameLang.FDHOwLinkRSim
public import CatCryptCore.GameLang.FDHRemoveLink
public import CatCryptCore.GameLang.FDHRemoveLinkR

/-!
# FDH from game 1 to game 18 on CryptoVerif's trace

The sequence of the trace of `fdh.ocv` in the game language, at every instance of the primitives
and every number of queries: game 1 realizes the game with the right side of `rom(hash)` plugged
with the bound of the `crypto` step (`fdhCvG₁_indist_G₁R`), games 2 to 8 realize each other with
bound `0` (`fdhCvG₂_indist_G₈`), so do games 9 to 13 (`fdhCvG₉_indist_G₁₃`), and from game 14
on `forge` is never raised (`fdhCvG₁₄_forge`).

The plugged right side of `rom(hash)` realizes game 2 with bound `0` (`fdhCvG₁R_indist_G₂`,
`GameLang/FDHRomSim.lean`): the right side keeps the table of the random oracle in a cell where
game 2 reads the arrays of the call sites by `find`. Two links of the chain are open and are the
hypotheses of the end theorem, stated as such:

* game 8 to game 9, CryptoVerif's `remove_invf(f)`, at a bound `ε₈`;
* game 13 to game 14, CryptoVerif's `ow(f)`, at a bound `ε₁₃`.

The last two are `crypto` steps whose equivalences draw a table of preimages eagerly where the
games draw them lazily at the calls of a replicated group. Both are applied at defined contexts:
`remove_invf(f)` at `fdhRemoveCtx` (`GameLang/FDHRemoveInvfStep.lean`), whose left plug realizes
its right plug with bound `0`, and `ow(f)` at `fdhOwCtx` (`GameLang/FDHOwStep.lean`), with the
one-wayness bound `owBound` of the reduction of the context. What remains of each step are two
links of bound `0`: from the game of the trace (game 8, the eager form of game 13) to the left plug,
and from the right plug to the next game of the trace (game 9, game 14).

Of the four links, the left link of `ow(f)` is discharged: the eager form of game 13 realizes the
left plug (`fdhCvG₁₃E_indist_G₁₃L`), and the right link reduces to the right plug against the
eager form of game 14 (`fdhCvG₁₃R_indist_G₁₄_of_eager`, with `GameLang/FDHEagerOw14.lean`);
the end theorem conditional on the three remaining links is `fdhCv_forge_of_openLinks`. The right
plug realizes the eager form of game 14 (`fdhCvG₁₃R_indist_G₁₄E`,
`GameLang/FDHOwLinkRSim.lean`), so both links of `ow(f)` are discharged and the end theorem is
conditional on the two links of `remove_invf(f)` only: `fdhCv_forge_of_removeInvfLinks`. Game 8
realizes the left plug of `remove_invf(f)` (`fdhCvG₈_indist_G₈L`, `GameLang/FDHRemoveLink.lean`,
through the eager form of game 8 with both groups on one table, `GameLang/FDHEagerRemove.lean`),
which leaves the right link of `remove_invf(f)`: `fdhCv_forge_of_removeInvfRight`. The right plug
realizes game 9 (`fdhCvG₈R_indist_G₉`, `GameLang/FDHRemoveLinkR.lean`, through the eager form of
game 9 with both groups on one table, `GameLang/FDHEagerRemove9.lean`), so every link is discharged.

**The FDH end theorem** `fdhCv_forge` is unconditional: in game 1 of the trace, at every instance
of the primitives, every number of queries and every environment `Z`, `forge` has probability at
most the bound of `rom(hash)` at the environment that watches `forge` plus the one-wayness bound
`owBound` of the reduction `fdhOwRed` of the context of `ow(f)` at that environment. The second
term is the advantage of an explicit adversary against the one-wayness of the primitives, so the
bound is a concrete reduction. The trace of CryptoVerif takes the random oracle step,
`remove_invf(f)` at bound `0` and `ow(f)`, and the bound has a term for the random oracle step and
one for `ow(f)`.

The end theorem `fdhCv_forge_of_links` bounds the probability of `forge` in game 1 by the bound of
the random oracle step plus `ε₈` plus `ε₁₃`, each at the environment that watches `forge`. The
trace takes the random oracle step and two crypto steps, and the bound has one term for each.

## Main results

* `fdhCvG₁_indist_G₁₄_of_links` — game 1 realizes game 14 with the sum of the bounds of the
  links.
* `fdhCv_forge_of_links` — the FDH end theorem on the trace, conditional on the three links.
* `fdhCv_forge_of_crypto` — the FDH end theorem with the random oracle link discharged,
  conditional on the two crypto steps.
* `fdhCv_forge_of_plugLinks` — the FDH end theorem with both crypto steps at their defined
  contexts: the bound of `rom(hash)` plus the one-wayness bound of the reduction of the context of
  `ow(f)`, conditional on the four links of bound `0` around the two steps.
* `fdhCvG₁₃R_indist_G₁₄_of_eager` — the right link of `ow(f)` from the eager form of game 14.
* `fdhCv_forge_of_openLinks` — the end theorem with the left link of `ow(f)` discharged
  (`fdhCvG₁₃E_indist_G₁₃L`, `GameLang/FDHOwLink.lean`), conditional on the two links of
  `remove_invf(f)` and the right plug of `ow(f)` against the eager form of game 14.
* `fdhCv_forge_of_removeInvfLinks` — the end theorem with both links of `ow(f)` discharged
  (`fdhCvG₁₃R_indist_G₁₄E`), conditional on the two links of bound `0` around
  `remove_invf(f)`.
* `fdhCv_forge_of_removeInvfRight` — the end theorem with the left link of `remove_invf(f)`
  discharged as well (`fdhCvG₈_indist_G₈L`), conditional on the right plug of `remove_invf(f)`
  against game 9.
* `fdhCv_forge` — **the FDH end theorem on the trace**, unconditional: the bound of `rom(hash)` plus
  the one-wayness bound of the reduction of the context of `ow(f)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib

variable (P : FdhCvPrims)

/-- **Game 1 realizes game 14** on the three open links: the random oracle step
(`fdhCvG₁_indist_G₁R`), the plugged right side against game 2 (`hR`), games 2 to 8
(`fdhCvG₂_indist_G₈`), `remove_invf(f)` from 8 to 9 (`h₈`), games 9 to 13
(`fdhCvG₉_indist_G₁₃`) and `ow(f)` from 13 to 14 (`h₁₃`). -/
theorem fdhCvG₁_indist_G₁₄_of_links (qH qS : ℕ) (ρ : ParamVal)
    (ε₈ ε₁₃ : CvBound (fdhCvIface P qH qS))
    (hR : Indist ((fdhCvG₁R P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0)
    (h₈ : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys ε₈)
    (h₁₃ : Indist ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys ε₁₃) :
    Indist ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun ζ Z =>
        cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) ζ Z +
          ε₈ ζ Z + ε₁₃ ζ Z := by
  have h := (((((fdhCvG₁_indist_G₁R P qH qS ρ).trans hR).trans
    (fdhCvG₂_indist_G₈ P qH qS ρ)).trans h₈).trans (fdhCvG₉_indist_G₁₃ P qH qS ρ)).trans h₁₃
  simpa using h

/-- **The FDH end theorem on CryptoVerif's trace, conditional on the three open links.** In game 1
of the trace of `fdh.ocv`, at every instance of the primitives and every number of queries, the
event `forge` has probability at most the bound of the `crypto` step `rom(hash)` plus the bounds
`ε₈` of `remove_invf(f)` and `ε₁₃` of `ow(f)`, each at the environment that watches `forge`, given
that the plugged right side of `rom(hash)` realizes game 2 with bound `0` (`hR`), game 8 realizes
game 9 with bound `ε₈` (`h₈`) and game 13 realizes game 14 with bound `ε₁₃` (`h₁₃`). From game 14
on `forge` is never raised (`fdhCvG₁₄_forge`).

The bound has the random oracle term and one term for each of the two crypto steps of the
trace. -/
theorem fdhCv_forge_of_links (qH qS : ℕ) (ρ : ParamVal) (ε₈ ε₁₃ : CvBound (fdhCvIface P qH qS))
    (hR : Indist ((fdhCvG₁R P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0)
    (h₈ : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys ε₈)
    (h₁₃ : Indist ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys ε₁₃) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        ε₈ (ζ × Bool) (watchEnv Z (cvWatch FdhCvEv.forge)) +
        ε₁₃ (ζ × Bool) (watchEnv Z (cvWatch FdhCvEv.forge)) := by
  have h := CvEventBound.transport (fdhCvG₁_indist_G₁₄_of_links P qH qS ρ ε₈ ε₁₃ hR h₈ h₁₃)
    (fdhCvG₁₄_forge P qH qS ρ)
  simpa using h

/-- **The FDH end theorem on CryptoVerif's trace, conditional on the two crypto steps.** The random
oracle link of `fdhCv_forge_of_links` is discharged (`fdhCvG₁R_indist_G₂`): in game 1 of the
trace of `fdh.ocv`, at every instance of the primitives and every number of queries, `forge` has
probability at most the bound of `rom(hash)` plus the bounds `ε₈` of `remove_invf(f)` and `ε₁₃` of
`ow(f)` at the environment that watches `forge`, given that game 8 realizes game 9 with bound `ε₈`
and game 13 realizes game 14 with bound `ε₁₃`. The two remaining hypotheses are the `crypto` steps
whose equivalences draw a table of preimages eagerly. -/
theorem fdhCv_forge_of_crypto (qH qS : ℕ) (ρ : ParamVal) (ε₈ ε₁₃ : CvBound (fdhCvIface P qH qS))
    (h₈ : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys ε₈)
    (h₁₃ : Indist ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys ε₁₃) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        ε₈ (ζ × Bool) (watchEnv Z (cvWatch FdhCvEv.forge)) +
        ε₁₃ (ζ × Bool) (watchEnv Z (cvWatch FdhCvEv.forge)) :=
  fdhCv_forge_of_links P qH qS ρ ε₈ ε₁₃ (fdhCvG₁R_indist_G₂ P qH qS ρ) h₈ h₁₃

/-- **The FDH end theorem on CryptoVerif's trace, with both crypto steps at defined reductions.**
In game 1 of the trace of `fdh.ocv`, at every instance of the primitives and every number of
queries, the event `forge` has probability at most the bound of `rom(hash)` plus the one-wayness
bound `owBound` of the reduction of the environment that watches `forge` against the context of
`ow(f)` (`fdhOwCtx`): the sum over the preimages of the one-wayness advantages of `owGuessRed` at
the relabelled reduction. The step `remove_invf(f)` contributes `0` (`fdhCvG₈L_indist_G₈R`). The
hypotheses are the four links of bound `0` between the games of the trace and the plugged contexts
of the two `crypto` steps: game 8 against the left plug of `remove_invf` (`h₈L`), its right plug
against game 9 (`h₈R`), the eager form of game 13 against the left plug of `ow` (`h₁₃L`) and its
right plug against game 14 (`h₁₃R`); none bounds the advantage of an adversary.

The bound is the random oracle term of `rom(hash)` plus the one-wayness bound of `ow(f)` at the
reduction of its context. -/
theorem fdhCv_forge_of_plugLinks (qH qS : ℕ) (ρ : ParamVal)
    (h₈L : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₈L P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys fun _ _ => 0)
    (h₈R : Indist ((fdhCvG₈R P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0)
    (h₁₃L : Indist ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₃L P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0)
    (h₁₃R : Indist ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ (watchEnv Z (cvWatch FdhCvEv.forge))) := by
  have h₈ : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
    simpa using (h₈L.trans (fdhCvG₈L_indist_G₈R P qH qS ρ)).trans h₈R
  have h := fdhCv_forge_of_crypto P qH qS ρ (fun _ _ => 0) _ h₈
    (fdhCvG₁₃_indist_G₁₄_of_links P qH qS ρ h₁₃L h₁₃R)
  simpa using h

/-- **The right link of `ow(f)` from the eager form of game 14.** The right plug of `ow(f)` realizes
game 14 with bound `0` once it realizes the eager form of game 14 (`hE`): game 14 and its eager form
realize one another (`fdhCvG₁₄_indist_G₁₄E`). -/
theorem fdhCvG₁₃R_indist_G₁₄_of_eager (qH qS : ℕ) (ρ : ParamVal)
    (hE : Indist ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₄E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0) :
    Indist ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  simpa using hE.trans (fdhCvG₁₄_indist_G₁₄E P qH qS ρ).2

/-- **The FDH end theorem on CryptoVerif's trace, with the left link of `ow(f)` discharged.** As
`fdhCv_forge_of_plugLinks`, with the eager form of game 13 realizing the left plug of `ow(f)`
(`fdhCvG₁₃E_indist_G₁₃L`) and the right link reduced to the eager form of game 14
(`fdhCvG₁₃R_indist_G₁₄_of_eager`): in game 1, `forge` has probability at most the bound of
`rom(hash)` plus the one-wayness bound of the reduction of the context of `ow(f)`, given the two
links of bound `0` around `remove_invf(f)` (`h₈L`, `h₈R`) and the right plug of `ow(f)` against the
eager form of game 14 (`h₁₃R`). None bounds the advantage of an adversary. -/
theorem fdhCv_forge_of_openLinks (qH qS : ℕ) (ρ : ParamVal)
    (h₈L : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₈L P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys fun _ _ => 0)
    (h₈R : Indist ((fdhCvG₈R P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0)
    (h₁₃R : Indist ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₄E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ (watchEnv Z (cvWatch FdhCvEv.forge))) :=
  fdhCv_forge_of_plugLinks P qH qS ρ h₈L h₈R (fdhCvG₁₃E_indist_G₁₃L P qH qS ρ)
    (fdhCvG₁₃R_indist_G₁₄_of_eager P qH qS ρ h₁₃R)

/-- **The FDH end theorem on CryptoVerif's trace, with both links of `ow(f)` discharged.** As
`fdhCv_forge_of_openLinks`, with the right plug of `ow(f)` realizing the eager form of game 14
(`fdhCvG₁₃R_indist_G₁₄E`): in game 1, at every instance of the primitives and every number of
queries, `forge` has probability at most the bound of `rom(hash)` plus the one-wayness bound of the
reduction of the context of `ow(f)`, given the two links of bound `0` around `remove_invf(f)`: game
8 against its left plug (`h₈L`) and its right plug against game 9 (`h₈R`). Neither bounds the
advantage of an adversary. -/
theorem fdhCv_forge_of_removeInvfLinks (qH qS : ℕ) (ρ : ParamVal)
    (h₈L : Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₈L P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys fun _ _ => 0)
    (h₈R : Indist ((fdhCvG₈R P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ (watchEnv Z (cvWatch FdhCvEv.forge))) :=
  fdhCv_forge_of_openLinks P qH qS ρ h₈L h₈R (fdhCvG₁₃R_indist_G₁₄E P qH qS ρ)

/-- **The FDH end theorem on CryptoVerif's trace, conditional on one link of bound `0`.** As
`fdhCv_forge_of_removeInvfLinks`, with game 8 realizing the left plug of `remove_invf(f)`
(`fdhCvG₈_indist_G₈L`): in game 1, at every instance of the primitives and every number of
queries, `forge` has probability at most the bound of `rom(hash)` plus the one-wayness bound of the
reduction of the context of `ow(f)`, given that the right plug of `remove_invf(f)` realizes game 9
with bound `0` (`h₈R`). The hypothesis bounds the advantage of no adversary. -/
theorem fdhCv_forge_of_removeInvfRight (qH qS : ℕ) (ρ : ParamVal)
    (h₈R : Indist ((fdhCvG₈R P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ (watchEnv Z (cvWatch FdhCvEv.forge))) :=
  fdhCv_forge_of_removeInvfLinks P qH qS ρ (fdhCvG₈_indist_G₈L P qH qS ρ) h₈R

/-- **The FDH end theorem on CryptoVerif's trace.** In game 1, at every instance of the
primitives and every number of queries, `forge` has probability at most the bound of `rom(hash)`
plus the one-wayness bound of the reduction `fdhOwRed` of the context of `ow(f)`, each at the
environment that watches `forge`; every link of the trace is discharged, the last one by the right
plug of `remove_invf(f)` realizing game 9 (`fdhCvG₈R_indist_G₉`). -/
theorem fdhCv_forge (qH qS : ℕ) (ρ : ParamVal) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun ζ Z =>
      cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (ζ × Bool)
          (watchEnv Z (cvWatch FdhCvEv.forge)) +
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ (watchEnv Z (cvWatch FdhCvEv.forge))) :=
  fdhCv_forge_of_removeInvfRight P qH qS ρ (fdhCvG₈R_indist_G₉ P qH qS ρ)

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
