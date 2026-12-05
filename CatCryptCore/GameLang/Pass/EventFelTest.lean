/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.EventFel
public import CatCryptCore.GameLang.Pass.EventTest

/-!
# Tests of `insertEventFel_sound` on the FDH fixture

`insert_event forge` in the forgery test of the FDH game, with a bound `εAt` per instance on the
probability that an answered call executes `forge`: the game and the game with the inserted test
are indistinguishable with bound the sum of `εAt` over the instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.EventFelTest

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.GameLang.EventTest
open scoped ENNReal

/-- The failure event lemma at the FDH game with the inserted test. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (εAt : (o : fdhIface.Orc) → fdhIface.Idx o → ℝ≥0∞)
    (h : ∀ (k : ℕ) (cf : CvConf ((fdhGameT fdhOTE).game ρ enc)) (a : CvCall fdhIface) (hp : Heap),
      ((fdhGameT fdhOTE).game ρ enc).sys.ReachAt
        (((fdhGameT fdhOTE).game ρ enc).evBad (enc.ev FdhEvName.forge [])) k cf →
      ((fdhGameT fdhOTE).game ρ enc).evBad (enc.ev FdhEvName.forge []) cf = false →
      ((fdhGameT fdhOTE).game ρ enc).blocked cf a = false →
      prTrue (SPComp.bind (((fdhGameT fdhOTE).game ρ enc).call cf.st a.1 a.2.1 a.2.2) fun r =>
        SPComp.pure (decide (enc.ev FdhEvName.forge [] ∈ r.2.2))) hp ≤ εAt a.1 a.2.1) :
    Realizes (fdhGame.game ρ enc).sys ((fdhGameT fdhOTE).game ρ enc).sys fun _ _ =>
      ∑' x : (o : fdhIface.Orc) × fdhIface.Idx o, εAt x.1 x.2 :=
  insertEventFel_sound ρ enc FdhEvName.forge fdhC (some 1) [1] [0] (by decide) εAt h

end CatCrypt.GameLang.EventFelTest
