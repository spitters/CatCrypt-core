/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.ChannelSquare
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# The secure channel from a KEM, a key schedule and an AEAD as a construction

The statement of `ChannelSquare.secReal_realizesSim_secure` in the form of
`CatCryptCore.Crypto.UCConstruction`: the protocol `secReal` constructs the secure channel
`FChan ChannelCap.secure ℓ` behind the simulator `secSim`. Its assumptions are IND-CCA of the
KEM, the left dual-PRF property of the key schedule and CCA security of the AEAD, and the demand
has one reduction to each, applied to the channel adversary of the environment.

## Main definitions

* `ChanHard`, `chanAssumption`: the three assumptions of the channel.
* `chanDemand`: the demand of the channel.
* `channel_construction`: the protocol constructs `FChan ChannelCap.secure ℓ` behind `secSim`.

## Main results

* `chanDemand_bound`: the bound of the demand is the bound of `secReal_realizesSim_secure`.

Search words: secure channel, KEM, key schedule, dual PRF, AEAD, construction, demand, UC.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.ChannelConstruction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.AKE.KeySchedule
open CatCrypt.Crypto.Choreography (ChannelCap)
open CatCrypt.Crypto.AKE.ChannelSquare CatCrypt.Crypto.UCConstruction
open scoped ENNReal

variable {W Ct PK SK SS C T Z X Leak : Type} [SampleableType W] [SampleableType Ct]
  [Fintype SS] [Nonempty SS] [DecidableEq C] [DecidableEq X]

/-- The names of the assumptions of the secure channel. -/
inductive ChanHard where
  /-- IND-CCA of the KEM. -/
  | kem
  /-- The left dual-PRF property of the key schedule. -/
  | prf
  /-- CCA security of the AEAD. -/
  | aead

/-- The assumptions of the secure channel: IND-CCA of the KEM `S` against adversaries with no
decapsulation queries, the left dual-PRF property of the key schedule `F`, and CCA security of
the AEAD `D`. -/
noncomputable def chanAssumption (S : Scheme PK SK SS C) (F : SS → X → W) (D : AEADDef W Ct) :
    ChanHard → Assumption.{1}
  | .kem => ⟨INDCCAAdversary PK SS C 0, indccaAdvantage S⟩
  | .prf => ⟨OracleAdv X W Bool, DualPRF_Left_Advantage F⟩
  | .aead => ⟨AEAD_CCA_Adversary W Ct, AEAD_CCA_Advantage D⟩

/-- **The demand of the secure channel**: at the environment `Z`, the KEM reduction `kemRed`,
the key-schedule reduction `prfRed` and the AEAD reduction `aeadRed`, each of the channel
adversary `chanAdv N ad Z`. -/
noncomputable def chanDemand (S : Scheme PK SK SS C) (side : PMF (T × Z))
    (ctx : PK → C → T → Z → X) (F : SS → X → W) (D : AEADDef W Ct) (N : ℕ) (ad : ℕ → W) :
    Demand (chanAssumption S F D) (SecEv W) (SecOut W (PK × C × T) Ct) := fun c =>
  {.prim .kem (kemRed side ctx F D (chanAdv N ad c.2)),
    .prim .prf (prfRed S.keygen S.encaps side ctx D.encrypt D.decrypt (chanAdv N ad c.2)),
    .prim .aead (aeadRed S.keygen S.encaps side (chanAdv N ad c.2))}

/-- The bound of the demand of the channel is the bound of `secReal_realizesSim_secure`. -/
theorem chanDemand_bound (S : Scheme PK SK SS C) (side : PMF (T × Z))
    (ctx : PK → C → T → Z → X) (F : SS → X → W) (D : AEADDef W Ct) (N : ℕ) (ad : ℕ → W)
    (ζ : Type) (Zv : Env (Strat ζ (SecEv W) (SecOut W (PK × C × T) Ct)) ζ) :
    (chanDemand S side ctx F D N ad).bound ζ Zv =
      indccaAdvantage S (kemRed side ctx F D (chanAdv N ad Zv)) +
        DualPRF_Left_Advantage F
          (prfRed S.keygen S.encaps side ctx D.encrypt D.decrypt (chanAdv N ad Zv)) +
        AEAD_CCA_Advantage D (aeadRed S.keygen S.encaps side (chanAdv N ad Zv)) := by
  simp [Demand.bound, chanDemand, chanAssumption, Challenge.err, add_assoc]

/-- **The secure channel from a KEM, a key schedule and an AEAD**. Ideal functionality:
`FChan ChannelCap.secure ℓ`. Real world: `secReal S side ctx F D N ad`, with
associated data injective below `N`. Simulator: `secSim N (trDist S side) ℓ`. Demand:
`chanDemand S side ctx F D N ad`. -/
construction channel_construction (S : Scheme PK SK SS C) (side : PMF (T × Z))
    (ctx : PK → C → T → Z → X) (F : SS → X → W) (D : AEADDef W Ct) {N : ℕ} {ad : ℕ → W}
    (had : AdInj N ad) (ℓ : W → Leak) :
    secReal S side ctx F D N ad realizes FChan ChannelCap.secure ℓ
    behind secSim N (trDist S side) ℓ
    under chanAssumption S F D demands chanDemand S side ctx F D N ad :=
  (funext₂ (chanDemand_bound S side ctx F D N ad)).symm ▸
    secReal_realizesSim_secure S side ctx F D had ℓ

/-! ## The demand -/

/--
info: demand of channel_construction at the environment Z:
assumptions:
  chanAssumption S F D ChanHard.kem
    reduction: kemRed side ctx F D (chanAdv N ad Z)
  chanAssumption S F D ChanHard.prf
    reduction: prfRed S.keygen S.encaps side ctx (D.encrypt W W) (D.decrypt W W) (chanAdv N ad Z)
  chanAssumption S F D ChanHard.aead
    reduction: aeadRed S.keygen S.encaps side (chanAdv N ad Z)
-/
#guard_msgs in
#demands channel_construction

end CatCrypt.Crypto.AKE.ChannelConstruction
