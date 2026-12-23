/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AESModes.CTR
public import CatCryptCore.Crypto.Constructions.Timed
public import CatCryptCore.Crypto.OracleAdversaryTimed
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic

/-!
# Running time of the CTR$ reductions and of the AES-CTR reduction

`ctrPrfReduction A` is `CTRINDCPA.ctrRorAdv ctrCounter A`: each encryption query of `A` is
answered by sampling the IV and querying the oracle at the counter blocks. The costed forms
`ctrPrfReduction.timed`, `CTRINDCPA.ctrRorAdv.timed`, `CTRINDCPA.ctrEncAdv.timed` and
`CTRINDCPA.ctrBlocksAdv.timed`, and those of the CTR$ reduction with per-query counter
functions, `CTRINDCPA.ctxRorAdv.timed` and `CTRINDCPA.ctxEncAdv.timed`, with their erasure
theorems, come from `derive_timed`.

## Cost model

The cost rules of `CatCryptCore.Tactics.DeriveTimed`: one unit per `rand` and `query` node,
per call and per `CryptoWord` operation. The counter function `ctr` comes with its cost
companion `ctrCost`, the message selector `msg` of `ctxRorAdv` with `msgCost`; the counter
blocks of AES-CTR are priced by the companions `nonceToBlockCost` and `incrNonceCost` of the
primitives `nonceToBlock` and `incrNonce`.

## Main results

* `CTRINDCPA.ctrBlocksAdv.timeBound_timed` — the chain over `ms` with counter costs at most
  `C` and an output map of cost at most `G` takes time at most `|ms| (C + 7) + G + 2`
* `CTRINDCPA.ctxEncAdv.timeBound_timed`, `CTRINDCPA.ctrEncAdv.timeBound_timed` — one
  encryption takes time at most `ℓ (C + 8) + M + 5`, resp. `ℓ (C + 8) + 4`
* `CTRINDCPA.ctxRorAdv.timeBound_timed` — an adversary of time `T` with at most `q` queries
  gives time at most `1 + (T + q (ℓ (C + 8) + M + 7))`
* `CTRINDCPA.ctrRorAdv.timeBound_timed` — time at most `1 + (T + q (ℓ (C + 8) + 6))`
* `ctrPrfReduction.timeBound_timed` — for `nonceToBlock` of cost at most `Nb` and `incrNonce`
  of cost at most `I`, time at most `2 + (T + q (ℓ (Nb + (I + 4) ℓ + 12) + 6))`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace Constructions.CTRINDCPA

derive_timed ctxRorAdv
derive_timed ctrRorAdv

open OracleAdv.Timed

/-- **Time of the costed CTR chain**: per block one query, the counter block of cost at most
`C` and six units of step cost, and the output map, whose cost companion grows by two per
block from at most `G`. -/
theorem ctrBlocksAdv.timeBound_timed {B D X : Type} [CryptoWord B] (ctr : ℕ → D)
    (ctrCost : ℕ → ℕ) {C : ℕ} (ms : List B) :
    ∀ (i : ℕ) (_hc : ∀ j, j < i + ms.length → ctrCost j ≤ C) (g : List B → X)
      (gCost : List B → ℕ) {G : ℕ} (_hg : ∀ cs, gCost cs ≤ G),
      StepTimeBound (ctrBlocksAdv.timed ctr ctrCost g gCost i ms) (ms.length * (C + 7) + G + 2) := by
  induction ms with
  | nil =>
    intro i hc g gCost G hg
    simp only [ctrBlocksAdv.timed]
    exact ⟨by have := hg []; simp only [delay, List.length_nil]; omega, trivial⟩
  | cons m ms ih =>
    intro i hc g gCost G hg
    simp only [ctrBlocksAdv.timed]
    have hci := hc i (by simp)
    have h := fun u => ih (i + 1) (fun j hj => hc j (by simp; omega))
      (fun cs => g (CryptoWord.wxor m u :: cs))
      (fun cs => 1 + (gCost (CryptoWord.wxor m u :: cs) + 1)) (G := G + 2)
      (fun cs => by have := hg (CryptoWord.wxor m u :: cs); omega)
    simp only [delay, StepTimeBound, timeBound_query_iff, List.length_cons]
    refine ⟨by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, fun u => ?_⟩
    exact (stepTimeBound_delay (c := 2) (h u)).mono (by rw [Nat.succ_mul]; omega)

/-- **Time of one CTR$ encryption with per-query counter functions**: the IV sample, the
message selector of cost at most `M`, and at most `ℓ` blocks with counter costs at most `C`. -/
theorem ctxEncAdv.timeBound_timed {B D N : Type} [CryptoWord B] [Fintype N] [Nonempty N]
    {ℓ : ℕ} {Q : Type} (ctr : Q → N → ℕ → D) (ctrCost : Q → N → ℕ → ℕ)
    (msg : Q → ECBCPRF.Msg B ℓ) (msgCost : Q → ℕ) {C M : ℕ}
    (hc : ∀ x s j, j < ℓ → ctrCost x s j ≤ C) (hm : ∀ x, msgCost x ≤ M) (x : Q) :
    StepTimeBound (ctxEncAdv.timed ctr ctrCost msg msgCost x) (ℓ * (C + 8) + M + 5) := by
  have hl := (msg x).2
  have hM := Nat.mul_le_mul_right (C + 8) hl
  have e : (msg x).1.length * (C + 1 + 7) = (msg x).1.length * (C + 8) := by ring
  have hmx := hm x
  have h := fun s => ctrBlocksAdv.timeBound_timed (ctr x s) (fun a => 1 + ctrCost x s a)
    (C := C + 1) (msg x).1 0 (fun j hj => by have := hc x s j (by omega); omega)
    (fun cs => (s, cs)) (fun _ => 0) (G := 0) (fun _ => le_rfl)
  simp only [ctxEncAdv.timed, StepTimeBound, timeBound_rand_iff]
  refine ⟨by omega, by omega, fun s => ?_⟩
  exact (stepTimeBound_delay (c := 2 + msgCost x) (h s)).mono (by omega)

/-- **Time of one CTR$ encryption**: the IV sample and at most `ℓ` blocks with counter costs
at most `C`. -/
theorem ctrEncAdv.timeBound_timed {B D N : Type} [CryptoWord B] [Fintype N] [Nonempty N]
    {ℓ : ℕ} (ctr : N → ℕ → D) (ctrCost : N → ℕ → ℕ) {C : ℕ}
    (hc : ∀ s j, j < ℓ → ctrCost s j ≤ C) (M : ECBCPRF.Msg B ℓ) :
    StepTimeBound (ctrEncAdv.timed ctr ctrCost M) (ℓ * (C + 8) + 4) := by
  have hl := M.2
  have hM := Nat.mul_le_mul_right (C + 8) hl
  have e : M.1.length * (C + 1 + 7) = M.1.length * (C + 8) := by ring
  have h := fun s => ctrBlocksAdv.timeBound_timed (ctr s) (fun a => 1 + ctrCost s a)
    (C := C + 1) M.1 0 (fun j hj => by have := hc s j (by omega); omega)
    (fun cs => (s, cs)) (fun _ => 0) (G := 0) (fun _ => le_rfl)
  simp only [ctrEncAdv.timed, StepTimeBound, timeBound_rand_iff]
  refine ⟨by omega, by omega, fun s => ?_⟩
  exact (stepTimeBound_delay (c := 1) (h s)).mono (by omega)

/-- **Time of the CTR$ reduction with per-query counter functions.** An adversary of time `T`
with at most `q` queries gives a reduction of time at most
`1 + (T + q * (ℓ * (C + 8) + M + 7))`. -/
theorem ctxRorAdv.timeBound_timed {B D N : Type} [CryptoWord B] [Fintype N] [Nonempty N]
    {ℓ : ℕ} {Q : Type} (ctr : Q → N → ℕ → D) (ctrCost : Q → N → ℕ → ℕ)
    (msg : Q → ECBCPRF.Msg B ℓ) (msgCost : Q → ℕ) {C M : ℕ}
    (hc : ∀ x s j, j < ℓ → ctrCost x s j ≤ C) (hm : ∀ x, msgCost x ≤ M)
    {A' : OracleAdv.Timed Q (N × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    StepTimeBound (ctxRorAdv.timed ctr ctrCost msg msgCost A')
      (1 + (T + q * (ℓ * (C + 8) + M + 7))) := by
  simp only [ctxRorAdv.timed]
  refine stepTimeBound_delay (OracleAdv.subst.timeBound_timed (t := ℓ * (C + 8) + M + 6)
    (fun x => ?_) hT hq)
  have h := ctxEncAdv.timeBound_timed ctr ctrCost msg msgCost hc hm x
  have h0 : (ctxEncAdv.timed ctr ctrCost msg msgCost x).1 = 0 := rfl
  exact ⟨by omega, h.2.mono (by omega)⟩

/-- **Time of the CTR$ reduction.** An adversary of time `T` with at most `q` encryption
queries gives a reduction of time at most `1 + (T + q * (ℓ * (C + 8) + 6))`, for counter
blocks of cost at most `C`. -/
theorem ctrRorAdv.timeBound_timed {B D N : Type} [CryptoWord B] [Fintype N] [Nonempty N]
    {ℓ : ℕ} (ctr : N → ℕ → D) (ctrCost : N → ℕ → ℕ) {C : ℕ}
    (hc : ∀ s j, j < ℓ → ctrCost s j ≤ C)
    {A' : OracleAdv.Timed (ECBCPRF.Msg B ℓ) (N × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    StepTimeBound (ctrRorAdv.timed ctr ctrCost A') (1 + (T + q * (ℓ * (C + 8) + 6))) := by
  simp only [ctrRorAdv.timed]
  refine stepTimeBound_delay (OracleAdv.subst.timeBound_timed (t := ℓ * (C + 8) + 5)
    (fun M => ?_) hT hq)
  have h := ctrEncAdv.timeBound_timed ctr ctrCost hc M
  have h0 : (ctrEncAdv.timed ctr ctrCost M).1 = 0 := rfl
  exact ⟨by omega, h.2.mono (by omega)⟩

end Constructions.CTRINDCPA

namespace AESModes.CTR

derive_timed ctrPrfReduction

open OracleAdv.Timed Constructions.CTRINDCPA

/-- **Time of the AES-CTR reduction.** For `nonceToBlock` of cost at most `Nb` and
`incrNonce` of cost at most `I`, an adversary of time `T` with at most `q` encryption queries
of at most `ℓ` blocks gives time at most `2 + (T + q * (ℓ * (Nb + (I + 4) * ℓ + 12) + 6))`. -/
theorem ctrPrfReduction.timeBound_timed {W : Type} [AESModesDependencies W] {ℓ : ℕ}
    (nonceToBlockCost incrNonceCost : AESModesDependencies.Nonce W → ℕ) {Nb I : ℕ}
    (hN : ∀ s, nonceToBlockCost s ≤ Nb) (hI : ∀ s, incrNonceCost s ≤ I)
    {A : OracleAdv.Timed (Constructions.ECBCPRF.Msg (AESModesDependencies.Block W) ℓ)
      (AESModesDependencies.Nonce W × List (AESModesDependencies.Block W)) Bool}
    {T q : ℕ} (hA : A.TimeBound T) (hq : A.erase.IsQueryBound q) :
    StepTimeBound (ctrPrfReduction.timed A nonceToBlockCost incrNonceCost)
      (2 + (T + q * (ℓ * (Nb + (I + 4) * ℓ + 12) + 6))) := by
  simp only [ctrPrfReduction.timed]
  refine (stepTimeBound_delay (ctrRorAdv.timeBound_timed _ _ (C := Nb + (I + 4) * ℓ + 4)
    (fun s j hj => ?_) hA hq)).mono
    (by rw [show Nb + (I + 4) * ℓ + 4 + 8 = Nb + (I + 4) * ℓ + 12 by omega]; omega)
  have h1 := hN (AESModesDependencies.incrNonce^[j] s)
  have h2 := Nat.iterate.timedCost_le AESModesDependencies.incrNonce
    (fun a => 1 + incrNonceCost a) (k := I + 1) (fun a => by have := hI a; omega) j s
  have h3 : (I + 1 + 3) * j ≤ (I + 4) * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

end AESModes.CTR

end CatCrypt.Crypto
