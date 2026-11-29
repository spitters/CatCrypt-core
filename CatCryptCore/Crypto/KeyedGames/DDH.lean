/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.DDH
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# The Diffie-Hellman games as keyed games

## Main results

* `DHVar` — the variables standing for the three Diffie-Hellman shapes `g^a`, `g^b`, `g^(ab)`.
* `expDDH` — the Diffie-Hellman definition of core (`DDHDef`) of the exponent type `X`, with the
  key pair `(priv x, pub x)` of a uniform exponent `x`.
* `ddhOfOracle` — a DDH adversary from an oracle adversary of the three oracles.
* `ddhRealGame`, `ddhIdealGame` — the real and ideal DDH games as keyed oracle games;
  `accept_ddhRealGame`, `accept_ddhIdealGame` — their acceptance as the DDH games of
  `ddhOfOracle`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions
  (DDHDef DDH_Adversary DDH_Advantage DDH_Game_Real DDH_Game_Ideal)
open scoped ENNReal

/-- The variables standing for the three Diffie-Hellman shapes. -/
inductive DHVar
  /-- `g^a`. -/
  | ga
  /-- `g^b`. -/
  | gb
  /-- `g^(ab)`. -/
  | gab
  deriving DecidableEq

/-- The Diffie-Hellman definition of core with exponents `X`: the key pair of a uniform exponent
`x` is `(priv x, pub x)`, and the shared value of a private key and a public key is
`ecdh`. -/
noncomputable def expDDH (X : Type) [Fintype X] [Nonempty X] {W : Type} [SampleableType W]
    (priv pub : X → W) (ecdh : W → W → W) : DDHDef W where
  ecdh := ecdh
  keygen := SPComp.bind (SPComp.sample X) fun x => SPComp.pure (priv x, pub x)
  keygen_isPure := SPComp.bind_isPure (SPComp.sample_isPure X) fun _ => SPComp.pure_isPure _

section Equiv

variable {W : Type}

/-- The answers of the three DDH oracles at the triple `(x, y, z)`. -/
def ddhAns (t : W × W × W) : DHVar → W
  | .ga => t.1
  | .gb => t.2.1
  | .gab => t.2.2

/-- The stateless oracle answering the DDH oracles at the triple `t`. -/
noncomputable def ddhTripleOracle (t : W × W × W) : Unit → DHVar → PMF (W × Unit) :=
  fun _ v => PMF.pure (ddhAns t v, ())

/-- The DDH adversary of an oracle adversary: on the triple `(x, y, z)` it runs the oracle
adversary against the oracles answering `x`, `y` and `z`. -/
noncomputable def ddhOfOracle (B : OracleAdv DHVar W Bool) : DDH_Adversary W :=
  fun x y z => liftPMF ((OracleAdv.run (ddhTripleOracle (x, y, z)) B ()).map Prod.fst)

variable {X : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- The real DDH game: two uniform exponents `x`, `y` and the oracles answering `pub x`, `pub y`
and `ecdh (priv x) (pub y)`. -/
noncomputable abbrev ddhRealGame (priv pub : X → W) (ecdh : W → W → W) : KeyedGame DHVar W where
  Key := X × X
  State := Unit
  keyDist := PMF.uniformFintype (X × X)
  oracle k := ddhTripleOracle (pub k.1, pub k.2, ecdh (priv k.1) (pub k.2))
  init := ()

/-- The ideal DDH game: two uniform exponents `x`, `y`, a uniform group element `w` and the
oracles answering `pub x`, `pub y` and `w`. -/
noncomputable abbrev ddhIdealGame (pub : X → W) : KeyedGame DHVar W where
  Key := (X × X) × W
  State := Unit
  keyDist := PMF.uniformFintype ((X × X) × W)
  oracle k := ddhTripleOracle (pub k.1.1, pub k.1.2, k.2)
  init := ()

/-- The real DDH game accepts with the probability of the DDH real game of `ddhOfOracle`. -/
theorem accept_ddhRealGame (priv pub : X → W) (ecdh : W → W → W)
    (B : OracleAdv DHVar W Bool) :
    (ddhRealGame priv pub ecdh).accept B =
      prTrue (DDH_Game_Real (expDDH X priv pub ecdh) (ddhOfOracle B)) Heap.empty := by
  change _ = prTrue (SPComp.bind (SPComp.bind (SPComp.sample X) fun x =>
    SPComp.pure (priv x, pub x)) fun p => SPComp.bind (SPComp.bind (SPComp.sample X) fun x =>
      SPComp.pure (priv x, pub x)) fun q => ddhOfOracle B p.2 q.2 (ecdh p.1 q.2)) Heap.empty
  simp only [SPComp.bind_assoc, SPComp.pure_bind, ddhOfOracle, sample_eq_liftPMF,
    liftPMF_bind_liftPMF, prTrue_liftPMF, KeyedGame.accept, PMF.uniform_prod_eq_bind,
    PMF.bind_bind, PMF.bind_map]
  rfl

/-- The ideal DDH game accepts with the probability of the DDH ideal game of
`ddhOfOracle`. -/
theorem accept_ddhIdealGame (priv pub : X → W) (ecdh : W → W → W)
    (B : OracleAdv DHVar W Bool) :
    (ddhIdealGame pub).accept B =
      prTrue (DDH_Game_Ideal (expDDH X priv pub ecdh) (ddhOfOracle B)) Heap.empty := by
  change _ = prTrue (SPComp.bind (SPComp.bind (SPComp.sample X) fun x =>
    SPComp.pure (priv x, pub x)) fun p => SPComp.bind (SPComp.bind (SPComp.sample X) fun x =>
      SPComp.pure (priv x, pub x)) fun q => SPComp.bind (SPComp.sample W) fun w =>
        ddhOfOracle B p.2 q.2 w) Heap.empty
  simp only [SPComp.bind_assoc, SPComp.pure_bind, ddhOfOracle, sample_eq_liftPMF,
    liftPMF_bind_liftPMF, prTrue_liftPMF, KeyedGame.accept, PMF.uniform_prod_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_apply]
  rfl

end Equiv

end CatCrypt.Crypto.SquirrelLogic
