/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDSL

/-!
# `UCFromGame`: UC security by instance search from a game-based reduction

A typeclass that *derives* the UC-emulation statement of a game-to-game
reduction by instance resolution, instead of restating a bespoke
`*_uc_secure` theorem per protocol.

The lift used here is `UCEmulates_of_game_sdist`: a statistical-distance
bound between the two game families gives UC emulation with the adversary as
simulator.  Its premise is exposed as a marker class so that instance search
can reassemble it:

* `GameSdistBound G_real G_ideal ε` — `sdist G_real G_ideal ≤ ε`
* `UCFromGame G_real G_ideal V ε` — the resulting `UCEmulates` statement.

The canonical instance `ucFromGame_of_sdist` closes `UCFromGame` from
`GameSdistBound`, and `ucFromGame_of_eq` closes it at `ε = 0` from
`GameEq G_real G_ideal`.  The numeric bound `ε` is threaded as an *explicit
index* of both `GameSdistBound` and `UCFromGame` — instance search never
synthesises it; it is pinned by the goal and matched against an instance.

`sdist G_real G_ideal` is the supremum of the distinguishing gap over every
distinguisher, honest input and initial heap, so a `GameSdistBound` at a
numeric `ε` is the information-theoretic route: the two games are explicit
distributions with no oracle.  For heap-independent games it follows from a
per-distinguisher advantage bound by `sdist_of_isPure_advantageA`; the marker
`IsPureGame` records heap independence.  A computational game pair, whose
bound depends on the distinguisher through an explicit reduction, takes the
per-adversary route `GameAdvBoundC` / `UCFromGameC` of
`CatCryptCore.Crypto.UCConcrete` instead.  Further routes are in
`UCFromGameRoutes`.

## Same-interface protocols

A protocol pair `π F : hon → SPComp (out ⊕ leak)` that is not of the form
`UCProtocol.ofGame G` obtains its UC statement through `UCFromProtocol V π F ε`,
whose conclusion is `UCEmulates ε ⟨hon, out, leak, leak, V⟩ π F` with the
adversary as simulator.  Its premise classes are `ProtocolEq π F` (perfect
emulation, `ε = 0`) and `ProtocolSdistBound π F ε` (`sdist π F ≤ ε`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCGame

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## Marker classes for the reduction premises -/

/-- `G` is a family of pure games (built from `sample`/`pure`). -/
class IsPureGame {hon leak : Type} (G : hon → SPComp leak) : Prop where
  isPure : ∀ x, SPComp.IsPure (G x)

/-- The statistical distance between the game families `G_real` and
    `G_ideal` is at most `ε`.  `ε` is an explicit index, fixed by the goal and
    provided by an instance, never synthesised by instance search. -/
class GameSdistBound {hon leak : Type} (G_real G_ideal : hon → SPComp leak)
    (ε : ℝ≥0∞) : Prop where
  bound : sdist G_real G_ideal ≤ ε

/-! ## The derived UC statement -/

/-- `G_real` UC-emulates `G_ideal` (as `ofGame`-wrapped protocols) with error
    `ε` and view type `V`.  A protocol registers a `GameSdistBound` or `GameEq`
    instance and obtains `.uc` by instance search. -/
class UCFromGame {hon leak : Type} (G_real G_ideal : hon → SPComp leak)
    (V : Type) (ε : ℝ≥0∞) : Prop where
  uc : UCEmulates ε (UCSpec.ofGame hon leak V)
        (UCProtocol.ofGame G_real) (UCProtocol.ofGame G_ideal)

/-- The canonical route via `UCEmulates_of_game_sdist`: a game-level `sdist`
    bound yields UC emulation.  The `.inr` wrapping is handled inside the lift
    lemma. -/
instance ucFromGame_of_sdist {hon leak V : Type} {ε : ℝ≥0∞}
    {G_real G_ideal : hon → SPComp leak}
    [GameSdistBound G_real G_ideal ε] :
    UCFromGame G_real G_ideal V ε :=
  ⟨UCEmulates_of_game_sdist GameSdistBound.bound⟩

/-- Extract the UC statement for a protocol that has a `UCFromGame` instance. -/
theorem ucEmulates_of_UCFromGame {hon leak : Type} (V : Type) {ε : ℝ≥0∞}
    (G_real G_ideal : hon → SPComp leak) [UCFromGame G_real G_ideal V ε] :
    UCEmulates ε (UCSpec.ofGame hon leak V)
      (UCProtocol.ofGame G_real) (UCProtocol.ofGame G_ideal) :=
  UCFromGame.uc

/-! ## Route: perfect emulation via program equality (ε = 0) -/

/-- The real and ideal game families are extensionally equal. -/
class GameEq {hon leak : Type} (G_real G_ideal : hon → SPComp leak) : Prop where
  eq : G_real = G_ideal

/-- Route via `UCEmulates_of_game_eq`: equal game families UC-emulate at
    `ε = 0`. -/
instance ucFromGame_of_eq {hon leak V : Type}
    {G_real G_ideal : hon → SPComp leak}
    [GameEq G_real G_ideal] :
    UCFromGame G_real G_ideal V 0 :=
  ⟨UCEmulates_of_game_eq GameEq.eq⟩

/-! ## Same-interface protocols -/

/-- The real and ideal protocols are equal. -/
class ProtocolEq {hon out leak : Type} (π F : hon → SPComp (out ⊕ leak)) : Prop where
  eq : π = F

/-- The statistical distance between the protocols `π` and `F` is at most `ε`.
    `ε` is an explicit index, fixed by the goal and provided by an assumption
    instance, never synthesised by instance search. -/
class ProtocolSdistBound {hon out leak : Type} (π F : hon → SPComp (out ⊕ leak))
    (ε : ℝ≥0∞) : Prop where
  bound : sdist π F ≤ ε

/-- UC emulation of `F` by `π` on the same interface, with error `ε`, view type
    `V` and the adversary as simulator. -/
class UCFromProtocol {hon out leak : Type} (V : Type)
    (π F : hon → SPComp (out ⊕ leak)) (ε : ℝ≥0∞) : Prop where
  uc : UCEmulates ε ⟨hon, out, leak, leak, V⟩ π F

/-- Route via `UCEmulates_of_sdist`: a protocol-level `sdist` bound gives UC
    emulation with the adversary as simulator. -/
instance ucFromProtocol_of_sdist {hon out leak V : Type} {ε : ℝ≥0∞}
    {π F : hon → SPComp (out ⊕ leak)} [ProtocolSdistBound π F ε] :
    UCFromProtocol V π F ε :=
  ⟨UCEmulates_of_sdist ε π F ProtocolSdistBound.bound⟩

/-- Route via `UCEmulates_refl`: equal protocols UC-emulate at `ε = 0`. -/
instance ucFromProtocol_of_eq {hon out leak V : Type}
    {π F : hon → SPComp (out ⊕ leak)} [h : ProtocolEq π F] :
    UCFromProtocol V π F 0 :=
  ⟨h.eq ▸ UCEmulates_refl π⟩

/-- Extract the UC statement of a protocol pair with a `UCFromProtocol`
    instance. -/
theorem ucEmulates_of_UCFromProtocol {hon out leak : Type} (V : Type) {ε : ℝ≥0∞}
    (π F : hon → SPComp (out ⊕ leak)) [UCFromProtocol V π F ε] :
    UCEmulates ε ⟨hon, out, leak, leak, V⟩ π F :=
  UCFromProtocol.uc

end CatCrypt.Crypto.UCGame
