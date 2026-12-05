/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.Eagerize
public import CatCryptCore.GameLang.DropCells

/-!
# CryptoVerif's `crypto` step modulo the location of the key draws

CryptoVerif finds the key generation of the left side of an equivalence where it occurs in the
game. The `crypto` step of the game language (`crypto`) takes the keys of the left side as draws
of the first activation, in front of those of the context, and the cells of the left side next to
those of the context (`Pkg.plugPkg`). `cryptoLoc E C σ G`:

* moves the draws matched by `σ.eager` from the head of the initial oracle of `G` into the draws
  of the first activation (`eagerize`);
* compares the result with the context with the left side plugged, without the cells `σ.drop` of
  the left side, which the plugged game only writes (`Pkg.dropCells`, `Pkg.dropOk`);
* applies `crypto E C` to the plugged game.

Its soundness composes the eagerization and the removal of write-only cells, both at distance
`0`, with `crypto_sound`. The matcher `matchEager` proposes the eagerization from the keys of the
left side; it is outside the trusted base, since `cryptoLoc` checks every side condition itself.

## Main results

* `LocSpec`, `cryptoLoc`, `cryptoLoc_sound` — the step and its soundness.
* `Body.drawPrefix`, `matchEager` — the matcher of the draws to move.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-- The placement of a `crypto` step: the eagerization of the game and the write-only cells of
the left side that the game does not have. -/
structure LocSpec where
  /-- The draws to move into the draws of the first activation. -/
  eager : EagerSpec
  /-- The write-only cells of the left side. -/
  drop : List CellId

/-- **CryptoVerif's `crypto` step modulo the location of the key draws.** The eagerization of
`G` by `σ.eager` must be the context `C` with the left side of `E` plugged and the write-only
cells `σ.drop` removed; the result is the `crypto` step of `E` at `C`. -/
def cryptoLoc (E : CvEquiv S) (C : CryptoCtx S E I) (σ : LocSpec) (G : Game S I) :
    Option (Game S I) :=
  (eagerize σ.eager G).bind fun G₁ =>
    if (C.plugPkg (E.lhs 0)).dropOk σ.drop &&
        decide ((C.plugPkg (E.lhs 0)).dropCells σ.drop = G₁)
    then crypto E C (C.plugPkg (E.lhs 0)) else none

/-- **Soundness of `cryptoLoc`.** When `cryptoLoc E C σ G = some G'` and the encoding sends at
most one index of each oracle to the empty index list, the game `G` realizes `G'` with the bound
of the `crypto` step. -/
theorem cryptoLoc_sound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (henc : ∀ (o : I.Orc) (i i' : I.Idx o), enc.idx o i = [] → enc.idx o i' = [] → i = i')
    {E : CvEquiv S} {C : CryptoCtx S E I} {σ : LocSpec} {G G' : Game S I}
    (h : cryptoLoc E C σ G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (cryptoBound ρ enc E C) := by
  obtain ⟨G₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  split at h₂
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hok, rfl⟩ := hc
    have hd := Pkg.realizes_dropCells ρ enc σ.drop (C.plugPkg (E.lhs 0)) hok
    have hd' : Realizes (((C.plugPkg (E.lhs 0)).dropCells σ.drop).game ρ enc).sys
        ((C.plugPkg (E.lhs 0)).game ρ enc).sys fun _ _ => 0 := fun ζ => (hd ζ).symm
    have hr := ((eagerize_sound ρ enc henc h₁).trans hd').trans (crypto_sound ρ enc h₂)
    simpa only [zero_add] using hr
  · cases h₂

/-! ## The matcher -/

/-- The number of draws at the head of a body whose variables are in `vs`. -/
def Body.drawPrefix {Imp : ImpSig S} (vs : List Var) : Body S Imp → ℕ
  | .sample x _ k => if vs.contains x then k.drawPrefix vs + 1 else 0
  | _ => 0

/-- **The matcher of `cryptoLoc`.** The eagerization moving the draws at the head of the initial
oracle of `G` whose variables are keys of the left side of `E`. -/
def matchEager (E : CvEquiv S) (G : Game S I) : EagerSpec :=
  match G.oracles with
  | .decl _ _ b _ => ⟨b.drawPrefix ((E.lhs 0).init.map Prod.fst)⟩
  | _ => ⟨0⟩

end CatCrypt.GameLang
