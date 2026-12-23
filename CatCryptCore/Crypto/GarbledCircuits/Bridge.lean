/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.GarbledCircuits.EasyCryptModel
public import CatCryptCore.Crypto.EasyCryptBridge
public import CatCryptCore.Crypto.MPC.YaoGC

/-!
# EasyCrypt -> CatCrypt Bridge for Garbled Circuits

Bridges the EasyCrypt-style garbled circuit formalization to CatCrypt's
UC security framework using the semantic chain:

```
  pRHL equality -> sdist bound -> UCEmulates
```

## Main results

* `ec_prv_implies_sdist` -- Privacy pRHL -> sdist bound
* `ec_obv_implies_sdist` -- Obliviousness pRHL -> sdist bound
* `ec_gc_uc_secure` -- concrete UC emulation, bound the garbling privacy
  advantage of the environment's reduction
* `ec_composed_2pc` -- the Yao 2PC protocol over the scheme, through
  `yao2PC_uc_secure`

## References

* [Bellare-Hoang-Rogaway, *Foundations of Garbled Circuits*, CCS 2012]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GarbledCircuits.Bridge

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.EasyCryptBridge
open CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
open CatCrypt.Crypto.MPC.YaoGC
open scoped ENNReal

/-! ## Privacy -> sdist -/

/-- Privacy advantage bound implies sdist bound on the garbling games.
    This is the first step of the semantic chain: advantage -> sdist. -/
theorem ec_prv_implies_sdist {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (c : ECCircuit) (x output : List Bool)
    (epsilon : ENNReal)
    (hPure_r : SPComp.IsPure (ec_prv_real G c x))
    (hPure_i : SPComp.IsPure (ec_prv_ideal S c output))
    (hAdv : forall (A : (GarbledCircuit W × List W) -> SPComp Bool),
      ec_prv_sim G S c x output A <= epsilon) :
    sdist (fun (_ : Unit) => ec_prv_real G c x)
          (fun (_ : Unit) => ec_prv_ideal S c output) <= epsilon := by
  apply sdist_isPure_le (fun _ => hPure_r) (fun _ => hPure_i)
  intro D ()
  exact hAdv D

/-- Obliviousness advantage bound implies sdist bound. -/
theorem ec_obv_implies_sdist {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (c : ECCircuit) (x output : List Bool)
    (epsilon : ENNReal)
    (hPure_r : SPComp.IsPure (ec_obv_real G c x))
    (hPure_i : SPComp.IsPure (ec_obv_ideal S c output))
    (hAdv : forall (A : GarbledCircuit W -> SPComp Bool),
      ec_obv_sim G S c x output A <= epsilon) :
    sdist (fun (_ : Unit) => ec_obv_real G c x)
          (fun (_ : Unit) => ec_obv_ideal S c output) <= epsilon := by
  apply sdist_isPure_le (fun _ => hPure_r) (fun _ => hPure_i)
  intro D ()
  exact hAdv D

/-! ## UC Security from EasyCrypt Assumptions -/

/-- UC specification for the EasyCrypt-style garbled circuit. -/
abbrev ecGCSpec (W : Type) [SampleableType W] (V : Type) : UCSpec :=
  UCSpec.ofGame ECCircuit (GarbledCircuit W × List W) V

/-- EasyCrypt GC real game as a UC protocol. -/
noncomputable def ec_gc_real {W : Type} [SampleableType W]
    (G : ECGarble W) (x : ECCircuit -> List Bool) :
    ECCircuit -> SPComp (GarbledCircuit W × List W) :=
  fun c => ec_prv_real G c (x c)

/-- EasyCrypt GC ideal game as a UC protocol. -/
noncomputable def ec_gc_ideal {W : Type} [SampleableType W]
    (S : ECSimulator W) (computeF : ECCircuit -> List Bool) :
    ECCircuit -> SPComp (GarbledCircuit W × List W) :=
  fun c => ec_prv_ideal S c (computeF c)

/-- The EasyCrypt GC game bound at circuit `c` and distinguisher `D`: the
    privacy advantage `ec_prv_sim` of `D` at input `x c` and output
    `computeF c`. -/
noncomputable def ecGCGameBound {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (x : ECCircuit → List Bool) (computeF : ECCircuit → List Bool) :
    ECCircuit → (GarbledCircuit W × List W → SPComp Bool) → ℝ≥0∞ :=
  fun c D => ec_prv_sim G S c (x c) (computeF c) D

/-- **Main bridge theorem** (composition plumbing, simulator `S = A`): the
    EasyCrypt GC real game concretely UC-emulates the ideal game. For adversary
    `A` and environment `Z` the bound is the garbling privacy advantage
    (`prv.sim`) of `envReduction A Z` at the environment's circuit. -/
theorem ec_gc_uc_secure {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (x : ECCircuit → List Bool) (computeF : ECCircuit → List Bool) (V : Type)
    (hPure_r : ∀ c, SPComp.IsPure (ec_gc_real G x c))
    (hPure_i : ∀ c, SPComp.IsPure (ec_gc_ideal S computeF c)) :
    UCConcrete.UCEmulatesCSim (ecGCSpec W V)
      (UCProtocol.ofGame (ec_gc_real G x))
      (UCProtocol.ofGame (ec_gc_ideal S computeF)) id
      (UCConcrete.gameUCBound (ecGCGameBound G S x computeF)) :=
  UCConcrete.UCEmulatesCSim_of_isPure_advantageA hPure_r hPure_i (fun _ _ => le_rfl)

/-! ## Composition: Privacy + OT -> Full 2PC -/

/-- **Composed 2PC security** (composition plumbing, simulator `S = A`) for
    the Yao protocol over the YaoGC view of an EasyCrypt garbling scheme: the
    bound is `yao2PCGameBound` at `envReduction A Z`, the garbling advantage of
    `yao2PC_garbleReduction` plus the correctness gap (`yao2PC_uc_secure`). -/
theorem ec_composed_2pc {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (OT : OTScheme W)
    (computeF : Yao2PCInput → List Bool) (V : Type)
    (hPure_r : ∀ inp, SPComp.IsPure (yao2PC_real_game G.toGarblingScheme OT inp))
    (hPure_i : ∀ inp, SPComp.IsPure (yao2PC_ideal_game S.toGarblingSim computeF inp)) :
    UCConcrete.UCEmulatesCSim (yao2PCSpec W V)
      (UCProtocol.ofGame (yao2PC_real_game G.toGarblingScheme OT))
      (UCProtocol.ofGame (yao2PC_ideal_game S.toGarblingSim computeF)) id
      (UCConcrete.gameUCBound
        (yao2PCGameBound G.toGarblingScheme OT S.toGarblingSim computeF)) :=
  yao2PC_uc_secure G.toGarblingScheme OT S.toGarblingSim computeF V hPure_r hPure_i

end CatCrypt.Crypto.GarbledCircuits.Bridge
