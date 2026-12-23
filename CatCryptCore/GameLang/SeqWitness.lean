/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.BridgeTest

/-!
# Witnesses of the headlines of the checker of game sequences

The headlines `Seq.sound` and `Seq.secret` at the game `tbGame` of `BridgeTest` (one oracle, `flip`,
that draws a bit), the parameter values `tbRho` and the encoding `tbEnc`.

The certified pass `idCert` returns its game, with hypothesis `True` and bound `0`.

## Main results

* `Seq.sound_witness` — the empty sequence on `tbGame`: the game is indistinguishable from itself
  at a bound that is `0`, below `1`.
* `Seq.secret_witness` — the bit of `fun _ => tbGame` is secret along the sequences `[cert idCert]`
  on each side, at a bound that is `0`, below `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open CatCrypt.GameLang.BridgeTest
open scoped ENNReal

/-- The certified pass that returns its game, with hypothesis `True` and bound `0`. -/
noncomputable def idCert : PassCert tbSig tbIface where
  pass G := some G
  Hyp _ _ _ := True
  bound _ _ _ := fun _ _ => 0
  sound _ _ _ _ _ _ h := by
    obtain rfl := Option.some.inj h
    exact fun _ => DistC.refl _

/-- The sequence of one step, the certified pass `idCert`. -/
noncomputable abbrev idSteps : List (Step tbSig tbIface) := [Step.cert idCert]

/-- The check of well-formedness accepts `tbGame`. -/
theorem tbGame_wfB : tbGame.wfB = true := by decide

/-- `tbGame` is well formed. -/
theorem tbGame_wf : tbGame.WF := Pkg.wfB_sound _ tbGame_wfB

/-- **`Seq.sound` at `tbGame`, `tbRho`, `tbEnc` and the empty sequence.** The game is
indistinguishable from itself at the bound of the empty sequence, which is `0`, below `1`. -/
theorem Seq.sound_witness :
    Indist (tbGame.game tbRho tbEnc).sys (tbGame.game tbRho tbEnc).sys
        (Seq.bound tbRho tbEnc ([] : List (Step tbSig tbIface)) tbGame) ∧
      ∀ ζ Z, Seq.bound tbRho tbEnc ([] : List (Step tbSig tbIface)) tbGame ζ Z < 1 :=
  ⟨Seq.sound tbRho tbEnc [] tbGame_wf trivial rfl, fun _ _ => by simp [Seq.bound]⟩

/-- **`Seq.secret` at the constant family `fun _ => tbGame`** and the sequence `[cert idCert]` on
both sides, which reaches `tbGame`. The bit is secret at the sum of the bounds of the two
sequences, which is `0`, below `1`. -/
theorem Seq.secret_witness :
    CvSecretBit (fun _ : Bool => (tbGame.game tbRho tbEnc))
        (fun ζ Z => Seq.bound tbRho tbEnc idSteps tbGame ζ Z +
          Seq.bound tbRho tbEnc idSteps tbGame ζ Z) ∧
      ∀ ζ Z, Seq.bound tbRho tbEnc idSteps tbGame ζ Z +
        Seq.bound tbRho tbEnc idSteps tbGame ζ Z < 1 :=
  ⟨Seq.secret tbRho tbEnc (fun _ => tbGame) idSteps idSteps tbGame_wf
      tbGame_wf ⟨trivial, fun _ _ => trivial⟩ ⟨trivial, fun _ _ => trivial⟩ rfl rfl,
    fun _ _ => by simp [Seq.bound, Step.run, Step.pass, Step.bound, idCert, tbGame_wfB]⟩

end CatCrypt.GameLang
