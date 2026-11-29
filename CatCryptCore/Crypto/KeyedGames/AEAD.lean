/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.AEAD
public import CatCryptCore.Crypto.OracleAdversaryTimed
public import CatCryptCore.Crypto.UCOracleGame

/-!
# The AEAD real-or-random games as keyed games

* `AEADOrc` — the challenge oracle, of no argument.
* `aeadChalRed` — the reduction of an oracle adversary to a single-sample AEAD adversary.
* `aeadRealGame`, `aeadIdealGame` — the real and ideal games as keyed oracle games;
  `accept_aeadRealGame`, `accept_aeadIdealGame` — their acceptance as the AEAD games of
  `aeadChalRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-- The oracle of the AEAD equivalence: the challenge, of no argument. -/
inductive AEADOrc
  /-- The challenge ciphertext. -/
  | chal
  deriving DecidableEq

section Game

variable {W C AD : Type} [SampleableType W] [SampleableType C]

/-- The stateless oracle answering the ciphertext `ct` to every challenge query. -/
noncomputable def aeadChalOracle (ct : C) : Unit → AEADOrc → PMF (C × Unit) :=
  fun _ _ => PMF.pure (ct, ())

/-- **The reduction** of an oracle adversary to a single-sample AEAD adversary: on the
ciphertext `ct` it runs `B` against the oracle answering `ct` to every challenge query. -/
noncomputable def aeadChalRed (B : OracleAdv AEADOrc C Bool) : AEAD_Adversary C :=
  fun ct => liftPMF ((OracleAdv.run (aeadChalOracle ct) B ()).map Prod.fst)

/-- The real game: a uniform key `κ` and the challenge `D.encrypt κ pt ad`. -/
noncomputable abbrev aeadRealGame (D : AEADDef W C AD) (pt : W) (ad : AD) :
    KeyedGame AEADOrc C where
  Key := W
  State := Unit
  keyDist := PMF.uniformFintype W
  oracle κ := aeadChalOracle (D.encrypt κ pt ad)
  init := ()

variable (C) in
/-- The ideal game: a uniform ciphertext as the challenge. -/
noncomputable abbrev aeadIdealGame : KeyedGame AEADOrc C where
  Key := C
  State := Unit
  keyDist := PMF.uniformFintype C
  oracle κ := aeadChalOracle κ
  init := ()

omit [SampleableType C] in
/-- The real game accepts with the probability of `AEAD_Game_Real` of `aeadChalRed B`. -/
theorem accept_aeadRealGame (D : AEADDef W C AD) (pt : W) (ad : AD)
    (B : OracleAdv AEADOrc C Bool) :
    (aeadRealGame D pt ad).accept B =
      prTrue (AEAD_Game_Real D pt ad (aeadChalRed B)) Heap.empty := by
  change _ = prTrue (SPComp.bind (SPComp.sample W) fun κ =>
    aeadChalRed B (D.encrypt κ pt ad)) Heap.empty
  simp only [aeadChalRed, sample_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF,
    KeyedGame.accept]

/-- The ideal game accepts with the probability of `AEAD_Game_Ideal` of `aeadChalRed B`. -/
theorem accept_aeadIdealGame (B : OracleAdv AEADOrc C Bool) :
    (aeadIdealGame C).accept B = prTrue (AEAD_Game_Ideal (aeadChalRed B)) Heap.empty := by
  change _ = prTrue (SPComp.bind (SPComp.sample C) fun ct => aeadChalRed B ct) Heap.empty
  simp only [aeadChalRed, sample_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF,
    KeyedGame.accept]

end Game

end CatCrypt.Crypto.SquirrelLogic
