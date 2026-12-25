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

* `Params5.attemptOf` — the attempt with a given salt, views and messages
* `Params5.gammaProg` — the class-wise programmed-key bound of the signer
* `Params5.keyTerm`, `Params5.keyTermProg` — the key terms of the ideal sampler and of the
  programmed entries of the signer

## Main statements

* `Params5.progBoundClsAt_stat` — the programmed commitment points are bounded by the salt
* `Params5.eufcma_le5_sampler` — EUF-CMA with the signer replaced by an ideal sampler
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

namespace Params5

variable (P : Params5) (M : Type) [DecidableEq M]

/-- The attempt with the salt `s`, the salts and views `vf`, the messages `mf`, the encoded
openings `oe` and the auxiliary values `af`. -/
def attemptOf (y : P.D.Y) (m : M) (s : P.Salt) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (af : Fin P.T → P.D.Aux) :
    (P.protocol M).Attempt where
  key v i := P.keyOf M y m vf mf af v i
  key_causal v v' i h := P.keyOf_causal M y m vf mf af v v' i h
  key_inj v i j h := P.keyOf_inj M y m vf mf af v i j h
  pub v i := P.pubOf v i
  sign v := (P.selOf v).map (P.sigOf v s mf oe af)

/-- The class-wise bound of the signer's programmed keys: `T(K + 1)/|Salt|` for the
commitment points and `gammaCls` for the challenge points. -/
noncomputable def gammaProg : Cls5 → ℝ≥0∞
  | .com => ((P.T * (P.D.K + 1) : ℕ) : ℝ≥0∞) * (Fintype.card P.Salt : ℝ≥0∞)⁻¹
  | .h1 => P.gammaCls .h1
  | .h2 => P.gammaCls .h2

/-- **Class-wise programmed-key bound of the signer.** The salt alone bounds the programmed
commitment points; the view of the hidden party plays no part. -/
theorem progBoundClsAt_stat (hT : 0 < P.T) (x : P.D.Y) (w : P.D.X) :
    (P.protocol M).ProgBoundClsAt (P.classes M) x w P.gammaProg := by
  intro c m look k
  change Cls5 at c
  cases c with
  | com =>
    calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * P.gammaProg .com := by
          refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
          simp only [Protocol.vals_of_ev_false (G := P.protocol M) (fun _ => rfl)]
          rw [tsum_fintype]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          calc _ ≤ _ • (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
                refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
                obtain ⟨⟨j, p⟩, hjp⟩ := P.com_of_ecls M (by simpa using hi)
                rw [P.com_eq_some hjp, ← tsum_fintype (L := SummationFilter.unconditional _)]
                have hk : ∀ (r : P.Rand) s s', (P.protocol M).key x w m (r.1, s) e (P.cIdx j p) =
                    (P.protocol M).key x w m (r.1, s') e (P.cIdx j p) → s = s' := by
                  intro r s s' h
                  simp only [key_cIdx, Sum.inl.injEq, Prod.mk.injEq] at h
                  exact h.2.2.1
                refine le_trans ?_ (P.salt_guess_le (fun _ => PMF.pure k)
                  (fun r => (P.protocol M).key x w m r e (P.cIdx j p)) (fun _ _ => rfl) hk)
                refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
                split_ifs <;> simp_all
            _ ≤ _ := by
                rw [nsmul_eq_mul, gammaProg]
                gcongr
                exact_mod_cast P.classes_μc_com M
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | h1 => exact (P.keyBoundClsAt M hT x w).progBoundClsAt Cls5.h1 m look k
  | h2 => exact (P.keyBoundClsAt M hT x w).progBoundClsAt Cls5.h2 m look k

/-- The key terms of the programmed entries of the signer, for `qH` hash and `qS` signing
queries: `qS·(qH + 1 + qS)·Γ_1 + qS·(qH + 1 + nCtr·qS)·Γ_2 + qS·(qH + TK + T(K + 1)·qS)·Γ_C`. -/
noncomputable def keyTerm (qH qS : ℕ) : ℝ≥0∞ :=
  ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h1 +
    ((qS * (qH + 1 + P.nCtr * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h2 +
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
  unfold keyTerm
  calc _ ≤ ((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .com +
          ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h1 +
          ((qS * (qH + 1 + P.nCtr * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h2 := by
        gcongr
        first | grind | simpa using Nat.mul_le_mul_right qS h5
    _ = _ := by ring

/-- The programmed-key terms of the signer, for `qH` hash and `qS` signing
queries: `qS·(qH + 1 + qS)·Γ_1 + qS·(qH + 1 + nCtr·qS)·Γ_2 + qS·(qH + TK + T(K + 1)·qS)·Γ_C`. -/
noncomputable def keyTermProg (qH qS : ℕ) : ℝ≥0∞ :=
  ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaProg .h1 +
    ((qS * (qH + 1 + P.nCtr * qS) : ℕ) : ℝ≥0∞) * P.gammaProg .h2 +
    ((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaProg .com

/-- The class-wise programmed-key sum at the hash bound `qH` is at most `keyTermProg`. -/
theorem keySum_le_keyTermProg (qH qS : ℕ) :
    ∑ c, ((qS * (qH + (P.classes M).Vc c + (P.classes M).μc c * qS) : ℕ) : ℝ≥0∞) *
      P.gammaProg c ≤ P.keyTermProg qH qS := by
  rw [sum_classes]
  have h1 := P.classes_Vc_com M
  have h2 := P.classes_Vc_h1 M
  have h3 := P.classes_Vc_h2 M
  have h4 := P.classes_μc_com M
  have h5 := P.classes_μc_h1 M
  have h6 := P.classes_μc_h2 M
  unfold keyTermProg
  calc _ ≤ ((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaProg .com +
          ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaProg .h1 +
          ((qS * (qH + 1 + P.nCtr * qS) : ℕ) : ℝ≥0∞) * P.gammaProg .h2 := by
        gcongr
        first | grind | simpa using Nat.mul_le_mul_right qS h5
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
      (P.statTerm p a τ qH qS + P.keyTermProg qH qS) +
      ∑ k ∈ Finset.range qS,
        Advantage (chalGame (P.protocol M).witSampler
            (hybDistBy winsOrFlag (P.protocol M).witSampler Did k A))
          (chalGame Did (hybDistBy winsOrFlag (P.protocol M).witSampler Did k A)) := by
  have hq : ∀ x c, (A.run x).IsQueryBoundBy ((P.classes M).hashCost c) qH := fun x c =>
    (A.isQueryBound x).isQueryBoundBy_left
      (fun k => by simp only [Protocol.Classes.hashCost, Sum.elim_inl]; split_ifs <;> simp)
      fun _ => rfl
  have hW := Protocol.eufcma_le_wit_cls (P.classes M) (Γ := fun _ => P.gammaProg)
    (fun xw _ => P.progBoundClsAt_stat M hT xw.1 xw.2) A (fun _ => qH) hq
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
  have hKeyP := P.keySum_le_keyTermProg M qH qS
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
  enn_linarith [hW, hTri, hH, hD, hSim, hEps, hKey, hKeyP]

end Params5

end CatCrypt.Crypto.FiatShamirROM.MPCitH
