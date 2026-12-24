/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitH5
public import CatCryptCore.Crypto.FiatShamirROM.SignerHybrid
import CatCryptCore.Tactics.EnnLinarith

/-!
# Five-round MPC-in-the-head signatures with the signer replaced by an ideal sampler

The EUF-CMA bound of the five-round MPC-in-the-head signature of `Params5` in which the
signer is replaced, one signing query at a time, by a sampler `Did` of attempts. The bound
assumes no privacy of the decomposition: `Did` is perfectly simulated and has the class-wise
key bound `gammaCls`, and the distance between the signer and `Did` is the sum of the
advantages of the hybrid distinguishers.

## Main definitions

* `Params5.attemptOf` — the attempt with given salts, views and messages
* `Params5.keyTerm` — the key terms of the programmed entries of the signer

## Main statements

* `Params5.eufcma_le5_sampler` — EUF-CMA with the signer replaced by an ideal sampler
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

namespace Params5

variable (P : Params5) (M : Type) [DecidableEq M]

/-- The attempt with the salts and views `vf`, the messages `mf` and the encoded openings
`oe`. -/
def attemptOf (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc) :
    (P.protocol M).Attempt where
  key v i := P.keyOf M y m vf mf v i
  key_causal v v' i h := P.keyOf_causal M y m vf mf v v' i h
  key_inj v i j h := P.keyOf_inj M y m vf mf v i j h
  pub v i := P.pubOf v i
  sign v := some (P.sigOf v vf mf oe)

/-- The key terms of the programmed entries of the signer, for `qH` hash and `qS` signing
queries: `2·qS·(qH + 1 + qS)·Γ_H + qS·(qH + TK + T(K + 1)·qS)·Γ_C`. -/
noncomputable def keyTerm (qH qS : ℕ) : ℝ≥0∞ :=
  ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * (2 * P.gammaCls .h1) +
    ((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .com

/-- The class-wise key sum at the hash bound `qH` is at most `keyTerm`. -/
theorem keySum_le_keyTerm (qH qS : ℕ) :
    ∑ c, ((qS * (qH + (P.classes M).Vc c + (P.classes M).μc c * qS) : ℕ) : ℝ≥0∞) *
      P.gammaCls c ≤ P.keyTerm qH qS := by
  rw [sum_classes]
  have h1 := P.classes_Vc_com M
  have h2 := P.classes_Vc_h1 M
  have h3 := P.classes_Vc_h2 M
  have h4 := P.classes_μc_com M
  have h5 := P.classes_μc_h1 M
  have h6 := P.classes_μc_h2 M
  have hg : P.gammaCls Cls5.h2 = P.gammaCls Cls5.h1 := rfl
  rw [hg]
  unfold keyTerm
  calc _ ≤ ((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .com +
          ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h1 +
          ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h1 := by
        gcongr <;> first | grind | simpa using Nat.mul_le_mul_right qS h5 |
          simpa using Nat.mul_le_mul_right qS h6
    _ = _ := by ring

/-- **EUF-CMA with the signer replaced by an ideal sampler.** For a sound decomposition and
a sampler `Did` of attempts that is perfectly simulated and has the class-wise key bound
`gammaCls`, the EUF-CMA advantage is at most the relation advantage of the inverter, the
statistical terms, the key terms of the programmed entries of the signer, and the sum over
the signing queries of the advantages of the hybrid distinguishers between the signer and
`Did`. Privacy of the decomposition is not assumed. -/
theorem eufcma_le5_sampler {p : ℝ≥0∞} {a : ℕ} (hS : P.D.Sound p a) (hK : 0 < P.D.K)
    (ha : 0 < a) (hT : 0 < P.T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ P.T)
    (Did : (P.protocol M).Sampler)
    (hZK : ∀ xw ∈ (P.protocol M).gen.support, (P.protocol M).AttHVZKAt Did xw 0)
    (hκ : ∀ xw ∈ (P.protocol M).gen.support, (P.protocol M).AttClassesAt (P.classes M) Did xw)
    (hΓ : ∀ xw ∈ (P.protocol M).gen.support,
      (P.protocol M).AttKeyBoundClsAt (P.classes M) Did xw P.gammaCls)
    {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (P.protocol M).relAdvantage (fun y w => P.D.F w = y) (P.inverter M τ A) +
      (P.statTerm p a τ qH qS + P.keyTerm qH qS) +
      ∑ k ∈ Finset.range qS,
        Advantage (chalGame (P.protocol M).witSampler
            (hybDistBy winsOrFlag (P.protocol M).witSampler Did k A))
          (chalGame Did (hybDistBy winsOrFlag (P.protocol M).witSampler Did k A)) := by
  have hq : ∀ x c, (A.run x).IsQueryBoundBy ((P.classes M).hashCost c) qH := fun x c =>
    (A.isQueryBound x).isQueryBoundBy_left
      (fun k => by simp only [Protocol.Classes.hashCost, Sum.elim_inl]; split_ifs <;> simp)
      fun _ => rfl
  have hW := Protocol.eufcma_le_wit_cls (P.classes M) (Γ := fun _ => P.gammaCls)
    (fun xw _ => (P.keyBoundClsAt M hT xw.1 xw.2).progBoundClsAt) A (fun _ => qH) hq
  have hH := Protocol.attAdvantage_hybrid_by winsOrFlag (P.protocol M).witSampler Did A
  have hD := Protocol.att_le_sim_cls (P.classes M) Did (δ := fun _ => 0)
    (Γ := fun _ => P.gammaCls) hZK hκ hΓ A (fun _ => qH) hq
  have hSim := simAdvantage_le_slCls (P.logExtractor M hS hK ha hτ hτT (P.tableBound qH qS))
    le_rfl (P.simTrace_length_le M) A (fun _ => qH) hq
  have hTri : attAdvantageBy winsOrFlag (P.protocol M).witSampler A ≤
      attAdvantageBy winsOrFlag Did A +
        Advantage (attGameBy winsOrFlag (P.protocol M).witSampler A)
          (attGameBy winsOrFlag Did A) := by
    unfold attAdvantageBy Advantage
    refine (le_tsub_add (a := prTrue (attGameBy winsOrFlag Did A) Heap.empty)).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl le_sup_left
  have hKey := P.keySum_le_keyTerm M qH qS
  have hStat : P.statTerm p a τ qH qS =
      (((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h1 +
        ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h2 +
        ((qH + P.T * P.D.K : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .com +
        qS * P.simEps p a τ (P.tableBound qH qS)) + P.keyTerm qH qS := by
    unfold statTerm keyTerm
    ring
  have hEps : ∑ c, ((qH + (P.classes M).Vc c + (P.classes M).μe c * qS : ℕ) : ℝ≥0∞) *
        P.epsCls p a τ (P.tableBound qH qS) c + qS * P.simEps p a τ (P.tableBound qH qS) ≤
      ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h1 +
        ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h2 +
        ((qH + P.T * P.D.K : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .com +
        qS * P.simEps p a τ (P.tableBound qH qS) := by
    rw [sum_classes]
    simp only [classes_μe, zero_mul, add_zero]
    have h1 := P.classes_Vc_com M
    have h2 := P.classes_Vc_h1 M
    have h3 := P.classes_Vc_h2 M
    calc _ ≤ ((qH + P.T * P.D.K : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .com +
            ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h1 +
            ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h2 +
            qS * P.simEps p a τ (P.tableBound qH qS) := by
          gcongr
      _ = _ := by ring
  simp only [mul_zero, zero_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hW hD
  rw [show slReductionCls (P.logExtractor M hS hK ha hτ hτT (P.tableBound qH qS)) A =
    P.inverter M τ A from rfl] at hSim
  rw [hStat]
  enn_linarith [hW, hTri, hH, hD, hSim, hEps, hKey]

end Params5

end CatCrypt.Crypto.FiatShamirROM.MPCitH
