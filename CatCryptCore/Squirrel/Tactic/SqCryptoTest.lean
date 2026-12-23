/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.SqCrypto
public import CatCryptCore.Squirrel.Examples.KEMKE
public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Squirrel.DDH

/-!
# Tests of `sq_crypto`

The `crypto` rule steps of `kemke_real_or_random`, `ddh_rule`, `cca1_rule` and `dhExchange_ddh`
proved by `sq_crypto`.

## Main results

* `kemStep_kemSim`, `kemStep_translated` — the KEM step of `kemke_real_or_random`, with the
  raw form of the simulator `kemSim` of the bound at a call bound of at least its budget (the
  deduction procedure with a budget proves what `kemSim_deduces` proves) and with the simulator
  translated from the bi-protocol at the call bound of its budget.
* `xorStep_xorSim` — the one-time-pad step of `kemke_real_or_random` with the raw form of
  `xorSim`, at a call bound of at least its budget; the precondition of an activation, the
  unused pad, is closed by the registered step-precondition lemma `xorSim_stepPreP`.
* `ddh_step`, `ddh_step_advantage` — the step of `ddh_rule` with its deduction lemmas, with the
  bound `E.adv` and with the DDH advantage through `ddhEquiv_adv`.
* `cca1_step` — the step of `cca1_rule` with its deduction lemma.
* `dhExchange_translated` — `ddh` on the Diffie-Hellman exchange, with the simulator
  translated from the bi-protocol.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {m : ℕ} {V Rc K PK SK C : Type} [Fintype V] [Nonempty V] [Fintype Rc] [Nonempty Rc]
  [Fintype K] [Nonempty K] [AddGroup K] (kg : V → PK × SK) (ec : PK → Rc → K × C)

/-- The KEM step of `kemke_real_or_random` with the raw form of the simulator `kemSim`, at a
call bound `q` of at least its budget. -/
theorem kemStep_kemSim (q : ℕ) (hq : (kemSim (m := m) kg ec).budget ≤ q) :
    Indist (kemke (m := m) kg ec true).sys (kemke kg ec false).sys fun _ Z =>
    (kemE (m := m) kg ec q).adv (((kemSim kg ec).toRaw SqExt.none).oprot.reduction Z) := by
  sq_crypto

/-- The KEM step of `kemke_real_or_random` with the simulator translated from
`#(kemke true; kemke false)`, at the call bound of its budget. -/
theorem kemStep_translated :
    ∃ D : SimProto (kemRawIface (spot (m := m) kg ec)) (kActs m),
      Indist (kemke (m := m) kg ec true).sys (kemke kg ec false).sys fun _ Z =>
        (kemE (m := m) kg ec D.budget).adv (D.oprot.reduction Z) :=
  ⟨_, by sq_crypto⟩

/-- The one-time-pad step of `kemke_real_or_random` with the raw form of the simulator
`xorSim`, at a call bound `q` of at least its budget. -/
theorem xorStep_xorSim (q : ℕ) (hq : (xorSim (m := m) kg ec).budget ≤ q) :
    Indist (kemkeX (m := m) kg ec true).sys (kemkeX kg ec false).sys fun _ Z =>
    (xE (m := m) kg ec q).adv (((xorSim kg ec).toRaw (xExt kg ec)).oprot.reduction Z) := by
  sq_crypto

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.PKE.Games CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig} [DecidableEq F.Fn] [DecidableEq F.Hs]

section DDH

variable {W X : Type} [Fintype X] [Nonempty X] [SampleableType W]
  (P : SqProto N F A) (d : DHSpot N F) (hP : P.DHSep d) (femb : F.Fn)
  (c : N.Sym) (ic : N.Idx c) (hfresh : P.Fresh c ic) (hab : d.a ≠ d.b) (hca : c ≠ d.a)
  (hcb : c ≠ d.b) (ι : W → F.D) (priv pub : X → W) (ecdh : W → W → W)
  (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
  (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
  (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
  (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
    .dat (ι (ecdh (priv x) (pub y))))
  (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w))

include hP hfresh in
/-- The step of `ddh_rule`. -/
theorem ddh_step :
    Indist P.sys (P.ddhIdeal d femb c ic).sys fun _ Z =>
      (ddhEquiv d femb c ic hab hca hcb ι priv pub ecdh ea eb ec hA hB hAB hC).adv
        ((P.ddhSim d ι).oprot.reduction Z) := by
  sq_crypto using SqProto.ddhSim_deduces_left, SqProto.ddhSim_deduces_right

include hP hfresh hab hca hcb ea eb ec hA hB hAB hC in
/-- The step of `ddh_rule` with the DDH advantage as the bound. -/
theorem ddh_step_advantage :
    Indist P.sys (P.ddhIdeal d femb c ic).sys fun _ Z =>
      DDH_Advantage (expDDH X priv pub ecdh)
        (ddhOfOracle ((P.ddhSim d ι).oprot.reduction Z)) := by
  sq_crypto (ddhEquiv d femb c ic hab hca hcb ι priv pub ecdh ea eb ec hA hB hAB hC) using
    SqProto.ddhSim_deduces_left, SqProto.ddhSim_deduces_right, ddhEquiv_adv

end DDH

/-- The step of `cca1_rule` with the raw form of the simulator `ccaSim`, at a call bound `q` of
at least its budget. -/
theorem cca1_step {PK : Type}
    (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (m m' : STm N F Empty) (hc : P.CCAPos d a₀ i₀ m m')
    (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) (q : ℕ)
    (hq : (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).budget ≤ q) :
    Indist (P.ccaAt d a₀ i₀ m).sys (P.ccaAt d a₀ i₀ m').sys fun _ Z =>
      (cca1Equiv d hc.skr q).adv
        (((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).oprot.reduction Z) := by
  sq_crypto using SqProto.ccaSim_deduces

namespace Examples

variable {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- `ddh` on the Diffie-Hellman exchange, with the simulator translated from the bi-protocol
of the exchange and its ideal form. -/
theorem dhExchange_translated (priv pub : X → W) (ecdh : W → W → W) :
    ∃ D, Indist (dhExchange priv pub ecdh).sys
      ((dhExchange priv pub ecdh).ddhIdeal (dhSpot priv pub ecdh) () DHSym.c ()).sys fun _ Z =>
        (ddhEquiv (dhSpot priv pub ecdh) () DHSym.c () (by simp [dhSpot]) (by simp [dhSpot])
          (by simp [dhSpot]) id priv pub ecdh (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
          (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).adv
          ((SimProto.oprot D).reduction Z) :=
  ⟨_, by sq_crypto⟩

end Examples

end CatCrypt.Crypto.SquirrelLogic
