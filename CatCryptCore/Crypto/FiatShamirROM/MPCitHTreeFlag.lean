/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHTreeHops
public import CatCryptCore.Crypto.FiatShamirROM.SignerHybridComputationalFirst
import CatCryptCore.Crypto.UCOracleGame
import CatCryptCore.Tactics.EnnLinarith

/-!
# The seed-tree signer hybrid without the advantage between `treeGgm` and `treeMid`

The hops from the signer with a seed tree to its ideal sampler, each on all signing queries
before the next (`Protocol.attAdvantageBy_le_hybrid`):

1. the signer to `treeGgm`: the hiding of the GGM tree (`advantage_chalGame_witSampler_treeGgm_le`);
2. `treeGgm` to `treeMid`: the hop of `SignerHybridComputationalFirst`. Both samplers are slot
   samplers of the hidden parties `hidOf e` with per-repetition data. The hidden point of
   `treeGgm` at the hidden party of a repetition is the commitment of a leaf whose expansion is
   the share of that repetition in the data of `treeMid`, so it is in the set `treeHitKeys`. The
   run at `treeMid` holds such a point with probability at most the PRG advantage of
   `treeHitRed` plus the probability `treeSeedTerm` that one of `T` uniform shares is an
   expansion;
3. `treeMid` to the ideal sampler: the PRG `expand` (`advantage_chalGame_treeMid_treeIdeal_le`).

## Main definitions

* `treeAtt`, `treeLaw` — the attempt law of per-repetition data and the law of the data
* `treeHitKeys` — the commitment points of the leaves whose expansion is a share of the data
* `treeHitDist`, `treeHitRed` — the reduction to the PRG of the expansion on all repetitions
  that outputs whether the run ends with a point of `treeHitKeys` in its tables
* `treeSeedTerm`, `treeHitTerm` — the terms of the hop from `treeGgm` to `treeMid`

## Main statements

* `Params5.eufcma_le5_sampler_of` — EUF-CMA from a bound on the advantage at the signer
* `attAdvantageBy_treeGgm_le_treeMid` — the hop from `treeGgm` to `treeMid`
* `tree_eufcma_le_ggm'` — EUF-CMA of the signature with a GGM seed tree as advantages of
  explicit reductions and statistical terms
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

namespace Params5

variable (P : Params5) (M : Type) [DecidableEq M]

/-- **EUF-CMA from a bound at the signer.** For a sound decomposition and a sampler `Did` as
in `eufcma_le5_sampler`, when the advantage at the signer is at most that at `Did` plus `X`,
the EUF-CMA advantage is at most the relation advantage of the inverter, the statistical terms,
the key terms of the programmed entries of the signer, and `X`. -/
theorem eufcma_le5_sampler_of {p : ℝ≥0∞} {a : ℕ} (hS : P.D.Sound p a) (hK : 0 < P.D.K)
    (ha : 0 < a) (hT : 0 < P.T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ P.T)
    (Did : (P.protocol M).Sampler)
    (hZK : ∀ xw ∈ (P.protocol M).gen.support, (P.protocol M).AttHVZKAt Did xw 0)
    (hκ : ∀ xw ∈ (P.protocol M).gen.support, (P.protocol M).AttClassesAt (P.classes M) Did xw)
    (hΓ : ∀ xw ∈ (P.protocol M).gen.support,
      (P.protocol M).AttKeyBoundClsAt (P.classes M) Did xw P.gammaCls)
    {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) (X : ℝ≥0∞)
    (hChain : attAdvantageBy winsOrFlag (P.protocol M).witSampler A ≤
      attAdvantageBy winsOrFlag Did A + X) :
    eufcmaAdvantage A ≤
      (P.protocol M).relAdvantage (fun y w => P.D.F w = y) (P.inverter M τ A) +
      (P.statTerm p a τ qH qS + P.keyTermProg qH qS) + X := by
  have hq : ∀ x c, (A.run x).IsQueryBoundBy ((P.classes M).hashCost c) qH := fun x c =>
    (A.isQueryBound x).isQueryBoundBy_left
      (fun k => by simp only [Protocol.Classes.hashCost, Sum.elim_inl]; split_ifs <;> simp)
      fun _ => rfl
  have hW := Protocol.eufcma_le_wit_cls (P.classes M) (Γ := fun _ => P.gammaProg)
    (fun xw _ => P.progBoundClsAt_stat M hT xw.1 xw.2) A (fun _ => qH) hq
  have hD := Protocol.att_le_sim_cls (P.classes M) Did (δ := fun _ => 0)
    (Γ := fun _ => P.gammaCls) hZK hκ hΓ A (fun _ => qH) hq
  have hSim := simAdvantage_le_slCls (P.logExtractor M hS hK ha hτ hτT (P.tableBound qH qS))
    le_rfl (P.simTrace_length_le M) A (fun _ => qH) hq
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
  enn_linarith [hW, hChain, hD, hSim, hEps, hKey, hKeyP]

end Params5

section Tree

variable (S : SDecomp) (V : AboVC (S.k + 1)) (expand : V.Leaf → S.Share)
  (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] (M : Type) [DecidableEq M]

/-- The attempt law of the seed-tree signer on per-repetition data `z`: a uniform salt, the views
`idViews` of the data and the messages, openings and auxiliary values of `idShares`. -/
noncomputable def treeAtt (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit)
    (m : ((treeParams5 S V expand T Salt Dig).protocol M).Msg)
    (e : Fin ((treeParams5 S V expand T Salt Dig).protocol M).μ →
      ((treeParams5 S V expand T Salt Dig).protocol M).Ch)
    (z : Fin T → V.Open × V.Leaf × S.Share) :
    PMF ((treeParams5 S V expand T Salt Dig).protocol M).Attempt :=
  (PMF.uniformFintype Salt).map fun s =>
    (treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m s
      (fun j p => (s, idViews ((treeParams5 S V expand T Salt Dig).hidOf e j) (z j) p))
      (fun chs j _ => S.msg xw.2
        (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j) (z j)) (chs j))
      (fun _ j _ => (z j).1)
      (fun j => S.aux xw.2
        (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j) (z j)))

/-- The law of per-repetition data whose repetition `j` is `g` of a uniform triple. -/
noncomputable def treeLaw (g : V.Open × V.Leaf × V.Leaf → V.Open × V.Leaf × S.Share) :
    PMF (Fin T → V.Open × V.Leaf × S.Share) :=
  (PMF.uniformFintype (Fin T → V.Open × V.Leaf × V.Leaf)).map fun a j => g (a j)

/-- **A sampler of per-repetition data with the same map in every repetition is a slot sampler**
of the hidden parties, with the law `treeLaw` and the attempt law `treeAtt`. -/
theorem repSampler_eq_slotSampler_hidOf
    (g : V.Open × V.Leaf × V.Leaf → V.Open × V.Leaf × S.Share) :
    repSampler S V expand T Salt Dig M (V.Open × V.Leaf × V.Leaf) (fun _ _ => g) =
      slotSampler (fun _ _ e => (treeParams5 S V expand T Salt Dig).hidOf e)
        (treeAtt S V expand T Salt Dig M) (fun _ => treeLaw S V T g) := by
  funext xw m e
  unfold repSampler Params5.tapeSampler slotSampler treeAtt treeLaw
  rw [PMF.uniform_prod_eq_bind, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp]
  rfl

/-- The commitment points of the leaves whose expansion is the share of some repetition of the
data `z`. -/
def treeHitKeys (z : Fin T → V.Open × V.Leaf × S.Share) :
    Set ((treeParams5 S V expand T Salt Dig).protocol M).Key :=
  {key | ∃ (j : Fin T) (c : Fin (S.k + 2)) (s : Salt) (q : V.Leaf),
    key = Sum.inl (j, c, s, q) ∧ expand q = (z j).2.2}

/-- **`treeAtt` of the data of `treeGgm` and of `treeMid` of one tape is coupled up to hidden
points**, with the hidden points of the first in `treeHitKeys` of the data of the second. -/
theorem treeAtt_hidHitCoupled
    (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit)
    (m : ((treeParams5 S V expand T Salt Dig).protocol M).Msg)
    (e : Fin ((treeParams5 S V expand T Salt Dig).protocol M).μ →
      ((treeParams5 S V expand T Salt Dig).protocol M).Ch)
    (a : Fin T → V.Open × V.Leaf × V.Leaf) :
    HidHitCoupled (G := (treeParams5 S V expand T Salt Dig).protocol M)
      (treeAtt S V expand T Salt Dig M xw m e fun j => ggmRep S V expand (a j))
      (treeAtt S V expand T Salt Dig M xw m e fun j => midRep S V expand (a j)) e
      (treeHitKeys S V expand T Salt Dig M fun j => midRep S V expand (a j)) := by
  refine ⟨(PMF.uniformFintype Salt).map fun s =>
    ((treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m s
      (fun j p => (s, idViews ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (ggmRep S V expand (a j)) p))
      (fun chs j _ => S.msg xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (ggmRep S V expand (a j))) (chs j))
      (fun _ j _ => (ggmRep S V expand (a j)).1)
      (fun j => S.aux xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (ggmRep S V expand (a j)))),
    (treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m s
      (fun j p => (s, idViews ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (midRep S V expand (a j)) p))
      (fun chs j _ => S.msg xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (ggmRep S V expand (a j))) (chs j))
      (fun _ j _ => (ggmRep S V expand (a j)).1)
      (fun j => S.aux xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (ggmRep S V expand (a j))))), ?_, ?_, ?_⟩
  · exact (PMF.map_comp _ _ _).trans rfl
  · exact (PMF.map_comp _ _ _).trans rfl
  · intro q hq
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    refine ⟨(treeParams5 S V expand T Salt Dig).attemptOf_hidAgreeAt M _ _ _ _ _ _ _ _ e
      fun j p hp => Prod.ext rfl (idViews_ggmRep_midRep S V expand _ _ _ hp), fun v i _ => ?_⟩
    simp only [Params5.attemptOf, Params5.keyOf]
    split
    · rename_i j p hc
      by_cases hp : p = (treeParams5 S V expand T Salt Dig).hidOf e j
      · right
        subst hp
        refine ⟨j, _, s, _, rfl, ?_⟩
        simp [idViews, ggmRep, midRep]
        grind only [Fin.insertNth_apply_same]
      · left
        rw [idViews_ggmRep_midRep S V expand _ _ _ hp]
    · left
      rfl

/-- The reduction on the data `z` at the hidden parties `c`: the `k`-th hybrid run of the
slot sampler whose slot `c` holds `z`, with the output whether the tables hold a point of
`treeHitKeys z`. -/
noncomputable def treeHitDist (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ) {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS)
    (c : Fin T → Fin (S.k + 2))
    (z : Fin T → V.Open × V.Leaf × S.Share) : SPComp Bool :=
  slotRedW (G := (treeParams5 S V expand T Salt Dig).protocol M)
    (treeParams5 S V expand T Salt Dig).hidOf (treeAtt S V expand T Salt Dig M)
    (hybDistBy (hitBy fun _ => treeHitKeys S V expand T Salt Dig M z) D D' k A) c z

/-- The per-repetition data of openings with leaves and shares. -/
def treeDatOf (p : (Fin T → V.Open × V.Leaf) × (Fin T → S.Share)) :
    Fin T → V.Open × V.Leaf × S.Share :=
  fun j => ((p.1 j).1, (p.1 j).2, p.2 j)

/-- The expansion of each of `T` leaves. -/
def expandPi (u : Fin T → V.Leaf) : Fin T → S.Share := fun j => expand (u j)

/-- **The reduction to the PRG `expandPi` for the leaves of the hidden shares.** On openings with
leaves and shares it runs `treeHitDist` on their data. -/
noncomputable def treeHitRed (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ) {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS)
    (c : Fin T → Fin (S.k + 2))
    (p : (Fin T → V.Open × V.Leaf) × (Fin T → S.Share)) : SPComp Bool :=
  treeHitDist S V expand T Salt Dig M D D' k A c (treeDatOf S V T p)

/-- The probability that one of `T` uniform shares is an expansion of a leaf. -/
noncomputable def treeSeedTerm : ℝ≥0∞ :=
  (T : ℝ≥0∞) * (Fintype.card V.Leaf : ℝ≥0∞) / (Fintype.card S.Share : ℝ≥0∞)

/-- The law of per-repetition data with uniform openings, leaves and shares. -/
noncomputable def treeIdealLaw : PMF (Fin T → V.Open × V.Leaf × S.Share) :=
  (PMF.uniformFintype ((Fin T → V.Open × V.Leaf) × (Fin T → S.Share))).map (treeDatOf S V T)

/-- The term of the hop from `treeGgm` to `treeMid` at the `k`-th hybrid distinguisher: the
PRG advantages of `treeHitRed` weighted by the law of the hidden parties, and `treeSeedTerm`. -/
noncomputable def treeHitTerm (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) : ℝ≥0∞ :=
  ∑ c, slotWt (treeParams5 S V expand T Salt Dig).hidOf c *
    CatCrypt.Examples.PRG.PRG_Adv (expandScheme (expandPi S V expand T))
      (expandRed (treeHitRed S V expand T Salt Dig M D D' k A c)) +
    treeSeedTerm S V T

/-- **The hop from `treeGgm` to `treeMid` at one signing query**, with the probability that the
run at `treeMid` holds a point of `treeHitKeys`. -/
theorem prTrue_chalGame_treeGgm_le_hit
    (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    prTrue (chalGame (treeGgm S V expand T Salt Dig M) (hybDistBy winsOrFlag D D' k A))
        Heap.empty ≤
      prTrue (chalGame (treeMid S V expand T Salt Dig M) (hybDistBy winsOrFlag D D' k A))
          Heap.empty +
        ∑ c, slotWt (treeParams5 S V expand T Salt Dig).hidOf c *
          ∑' z, treeLaw S V T (midRep S V expand) z *
          prTrue (treeHitDist S V expand T Salt Dig M D D' k A c z) Heap.empty := by
  have hG := repSampler_eq_slotSampler_hidOf S V expand T Salt Dig M (ggmRep S V expand)
  have hM := repSampler_eq_slotSampler_hidOf S V expand T Salt Dig M (midRep S V expand)
  have key := prTrue_chalGame_slotSampler_le_hit
    (G := (treeParams5 S V expand T Salt Dig).protocol M)
    (ι := Fin T → Fin (S.k + 2)) (Dat := Fin T → V.Open × V.Leaf × S.Share)
    (treeParams5 S V expand T Salt Dig).hidOf (treeAtt S V expand T Salt Dig M)
    (fun _ => treeLaw S V T (ggmRep S V expand)) (fun _ => treeLaw S V T (midRep S V expand))
    (fun _ z _ => treeHitKeys S V expand T Salt Dig M z)
    (fun _ => (PMF.uniformFintype (Fin T → V.Open × V.Leaf × V.Leaf)).map fun a =>
      ((fun j => ggmRep S V expand (a j)), fun j => midRep S V expand (a j)))
    (fun _ => (PMF.map_comp _ _ _).trans rfl) (fun _ => (PMF.map_comp _ _ _).trans rfl)
    (by
      intro _ p hp xw _ m e _
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact treeAtt_hidHitCoupled S V expand T Salt Dig M xw m e a)
  unfold treeGgm treeMid
  rw [hG, hM]
  exact key D D' k A

/-- The hop from `treeLaw midRep` to `treeIdealLaw` is the PRG advantage of `expandPi`. -/
theorem advantageA_treeLaw_treeIdealLaw (D : (Fin T → V.Open × V.Leaf × S.Share) → SPComp Bool) :
    AdvantageA (liftPMF (treeLaw S V T (midRep S V expand))) (liftPMF (treeIdealLaw S V T)) D =
      CatCrypt.Examples.PRG.PRG_Adv (expandScheme (expandPi S V expand T))
        (expandRed fun p => D (treeDatOf S V T p)) := by
  have hX : liftPMF (treeLaw S V T (midRep S V expand)) =
      ((SPComp.sample ((Fin T → V.Open × V.Leaf) × (Fin T → V.Leaf))).bind
        fun y => SPComp.pure (y.1, expandPi S V expand T y.2)).bind
        fun p => SPComp.pure (treeDatOf S V T p) := by
    let E : (Fin T → V.Open × V.Leaf × V.Leaf) ≃ (Fin T → V.Open × V.Leaf) × (Fin T → V.Leaf) :=
      ⟨fun a => (fun j => ((a j).1, (a j).2.2), fun j => (a j).2.1),
        fun y j => ((y.1 j).1, y.2 j, (y.1 j).2), fun _ => rfl, fun _ => rfl⟩
    rw [SPComp.bind_assoc]
    simp only [SPComp.pure_bind]
    rw [sample_eq_liftPMF, liftPMF_bind_pure]
    congr 1
    unfold treeLaw
    rw [← PMF.uniformFintype_map_equiv E, PMF.map_comp]
    rfl
  have hY : liftPMF (treeIdealLaw S V T) =
      (liftPMF (PMF.uniformFintype ((Fin T → V.Open × V.Leaf) × (Fin T → S.Share)))).bind
        fun p => SPComp.pure (treeDatOf S V T p) := by
    rw [liftPMF_bind_pure]
    rfl
  rw [hX, hY, CatCrypt.Relational.advantage_factorization, ← advantageA_sample_expand]
  simp only [SPComp.pure_bind]

/-- The run at `treeLaw midRep` holds a point of `treeHitKeys` with probability at most the PRG
advantage of `treeHitRed` plus the same probability at `treeIdealLaw`. -/
theorem tsum_treeLaw_hitDist_le (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ) {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS)
    (c : Fin T → Fin (S.k + 2)) :
    ∑' z, treeLaw S V T (midRep S V expand) z *
        prTrue (treeHitDist S V expand T Salt Dig M D D' k A c z) Heap.empty ≤
      CatCrypt.Examples.PRG.PRG_Adv (expandScheme (expandPi S V expand T))
          (expandRed (treeHitRed S V expand T Salt Dig M D D' k A c)) +
        ∑' z, treeIdealLaw S V T z *
          prTrue (treeHitDist S V expand T Salt Dig M D D' k A c z) Heap.empty := by
  have h1 := prTrue_le_add_advantage
    ((liftPMF (treeLaw S V T (midRep S V expand))).bind
      (treeHitDist S V expand T Salt Dig M D D' k A c))
    ((liftPMF (treeIdealLaw S V T)).bind (treeHitDist S V expand T Salt Dig M D D' k A c))
  have h2 := advantageA_treeLaw_treeIdealLaw S V expand T
    (treeHitDist S V expand T Salt Dig M D D' k A c)
  unfold AdvantageA at h2
  rw [show (expandRed fun p => treeHitDist S V expand T Salt Dig M D D' k A c
    (treeDatOf S V T p)) = expandRed (treeHitRed S V expand T Salt Dig M D D' k A c) from rfl]
    at h2
  rw [h2] at h1
  simp only [CatCrypt.Crypto.UCTransparent.prTrue_bind_liftPMF] at h1
  exact h1.trans (add_comm _ _).le

/-- At `treeIdealLaw` the shares are uniform, so the tables hold a point of `treeHitKeys` with
probability at most `treeSeedTerm`. -/
theorem tsum_treeIdealLaw_hitDist_le
    (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ) {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS)
    (c : Fin T → Fin (S.k + 2)) :
    ∑' z, treeIdealLaw S V T z *
      prTrue (treeHitDist S V expand T Salt Dig M D D' k A c z) Heap.empty ≤
        treeSeedTerm S V T := by
  classical
  have hZ : ∀ z, treeHitKeys S V expand T Salt Dig M z = ∅ →
      prTrue (treeHitDist S V expand T Salt Dig M D D' k A c z) Heap.empty = 0 := by
    intro z hz
    unfold treeHitDist slotRedW hybDistBy hybDistByOf
    simp only [prTrue_liftPMF, PMF.bind_apply, hz]
    refine tsum_eq_zero_iff.mpr fun xw => ?_
    rw [run_hybRunOf_map, PMF.map_comp]
    simp [hitBy, Function.comp_def, PMF.map_apply]
  let U := PMF.uniformFintype ((Fin T → V.Open × V.Leaf) × (Fin T → S.Share))
  let B : Set ((Fin T → V.Open × V.Leaf) × (Fin T → S.Share)) :=
    ⋃ j : Fin T, {p | p.2 j ∈ Set.range expand}
  have h1 : ∑' z, treeIdealLaw S V T z *
        prTrue (treeHitDist S V expand T Salt Dig M D D' k A c z) Heap.empty =
      ∑' p, U p *
        prTrue (treeHitDist S V expand T Salt Dig M D D' k A c (treeDatOf S V T p)) Heap.empty :=
    (PMF.tsum_mul_comp_eq_map U (treeDatOf S V T) _).symm
  have h2 : ∀ p, prTrue (treeHitDist S V expand T Salt Dig M D D' k A c (treeDatOf S V T p))
      Heap.empty ≤ B.indicator 1 p := by
    intro p
    by_cases hp : p ∈ B
    · simpa [Set.indicator, hp] using prTrue_le_one _ _
    · simp only [Set.indicator, hp, ite_false]
      refine (hZ _ ?_).le
      refine Set.eq_empty_iff_forall_notMem.mpr fun key hk => hp ?_
      obtain ⟨j, c', s, q, -, hq⟩ := hk
      exact Set.mem_iUnion.mpr ⟨j, ⟨q, hq⟩⟩
  have h3 : ∀ j : Fin T, (U.map fun p => p.2 j) = PMF.uniformFintype S.Share := by
    intro j
    change (PMF.uniformFintype ((Fin T → V.Open × V.Leaf) × (Fin T → S.Share))).map _ = _
    rw [PMF.uniform_prod_eq_bind]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    have h := PMF.map_uniform_comp_injective (D := Fin T) (I := Unit) (R := S.Share)
      (enc := fun _ => j) (fun _ _ _ => Subsingleton.elim _ _)
    calc _ = ((PMF.uniformFintype (Fin T → S.Share)).map (fun f => f ∘ fun _ : Unit => j)).map
          (Equiv.funUnique Unit S.Share) := by rw [PMF.map_comp]; rfl
      _ = _ := by rw [h, PMF.uniformFintype_map_equiv]
  have h4 : U.toOuterMeasure B ≤ treeSeedTerm S V T := by
    calc U.toOuterMeasure B ≤ ∑ j : Fin T, U.toOuterMeasure {p | p.2 j ∈ Set.range expand} :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin T, (Fintype.card V.Leaf : ℝ≥0∞) / (Fintype.card S.Share : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : U.toOuterMeasure {p | p.2 j ∈ Set.range expand} =
              (PMF.uniformFintype S.Share).toOuterMeasure (Set.range expand) := by
            rw [← h3 j, PMF.toOuterMeasure_map_apply]; rfl
          rw [hj, PMF.toOuterMeasure_uniformFintype_apply]
          exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Fintype.card_range_le _)) _
      _ = treeSeedTerm S V T := by
          simp [treeSeedTerm, mul_div_assoc]
  calc _ = _ := h1
    _ ≤ ∑' p, U p * B.indicator 1 p := tsum_le_tsum fun p => mul_le_mul' le_rfl (h2 p)
    _ = U.toOuterMeasure B := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun p => ?_
      by_cases hp : p ∈ B <;> simp [Set.indicator, hp]
    _ ≤ _ := h4

/-- **The hop from `treeGgm` to `treeMid` at one signing query**, with `treeHitTerm`. -/
theorem prTrue_chalGame_treeGgm_le_treeMid
    (D D' : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler)
    (k : ℕ)
    {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    prTrue (chalGame (treeGgm S V expand T Salt Dig M) (hybDistBy winsOrFlag D D' k A))
        Heap.empty ≤
      prTrue (chalGame (treeMid S V expand T Salt Dig M) (hybDistBy winsOrFlag D D' k A))
          Heap.empty + treeHitTerm S V expand T Salt Dig M D D' k A := by
  refine (prTrue_chalGame_treeGgm_le_hit S V expand T Salt Dig M D D' k A).trans
    (add_le_add le_rfl ?_)
  have hw : ∑ c, slotWt (treeParams5 S V expand T Salt Dig).hidOf c = 1 := by
    have := PMF.tsum_coe (slotWt (treeParams5 S V expand T Salt Dig).hidOf)
    rwa [tsum_fintype] at this
  refine (Finset.sum_le_sum fun c _ => mul_le_mul' le_rfl
    ((tsum_treeLaw_hitDist_le S V expand T Salt Dig M D D' k A c).trans
      (add_le_add le_rfl (tsum_treeIdealLaw_hitDist_le S V expand T Salt Dig M D D' k A c)))).trans
    (le_of_eq ?_)
  have aux : ∀ {ι : Type} [Fintype ι] (w a : ι → ℝ≥0∞) (s : ℝ≥0∞), ∑ i, w i = 1 →
      ∑ i, w i * (a i + s) = ∑ i, w i * a i + s := by
    intro ι _ w a s h
    simp only [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]
  exact aux _ _ _ hw

/-- **The signer to `treeGgm` on all signing queries**: the hiding of `V`. -/
theorem attAdvantageBy_witSampler_le_treeGgm
    {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler A ≤
      attAdvantageBy winsOrFlag (treeGgm S V expand T Salt Dig M) A +
        ∑ k ∈ Finset.range qS, ∑ i : Fin T, ∑ c : Fin (S.k + 2),
          repWt S V expand T Salt Dig M i c * V.hideAdv id c (ggmHopDist S V expand T Salt Dig M
            (hybDistBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
              (treeGgm S V expand T Salt Dig M)
              k A) i c) :=
  Protocol.attAdvantageBy_le_hybrid _ _ _ A _ fun k _ =>
    (prTrue_le_add_advantage _ _).trans (add_le_add le_rfl
      (advantage_chalGame_witSampler_treeGgm_le S V expand T Salt Dig M _
        (isQueryBound_hybDistBy winsOrFlag _ _ k A)))

/-- **`treeGgm` to `treeMid` on all signing queries.** -/
theorem attAdvantageBy_treeGgm_le_treeMid
    {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (treeGgm S V expand T Salt Dig M) A ≤
      attAdvantageBy winsOrFlag (treeMid S V expand T Salt Dig M) A +
        ∑ k ∈ Finset.range qS, treeHitTerm S V expand T Salt Dig M
          (treeGgm S V expand T Salt Dig M) (treeMid S V expand T Salt Dig M) k A :=
  Protocol.attAdvantageBy_le_hybrid _ _ _ A _ fun k _ =>
    prTrue_chalGame_treeGgm_le_treeMid S V expand T Salt Dig M _ _ k A

/-- **`treeMid` to the ideal sampler on all signing queries**: the PRG `expand`. -/
theorem attAdvantageBy_treeMid_le_treeIdeal
    {qH qS : ℕ} (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (treeMid S V expand T Salt Dig M) A ≤
      attAdvantageBy winsOrFlag (treeIdeal S V expand T Salt Dig M) A +
        ∑ k ∈ Finset.range qS, ∑ i : Fin T, ∑ c : Fin (S.k + 2),
          repWt S V expand T Salt Dig M i c *
            CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand)
              (expandRed (midHopDist S V expand T Salt Dig M
                (hybDistBy winsOrFlag (treeMid S V expand T Salt Dig M)
                  (treeIdeal S V expand T Salt Dig M) k A) i c)) :=
  Protocol.attAdvantageBy_le_hybrid _ _ _ A _ fun k _ =>
    (prTrue_le_add_advantage _ _).trans (add_le_add le_rfl
      (advantage_chalGame_treeMid_treeIdeal_le S V expand T Salt Dig M _
        (isQueryBound_hybDistBy winsOrFlag _ _ k A)))

/-- **EUF-CMA of the signature with a seed tree, with the flag hop.** For a sound and
conditionally private share-level decomposition whose hidden-leaf guessing bound is at least
`1/|Leaf|`, the EUF-CMA advantage is at most the relation advantage of the inverter, the
statistical terms, the programmed-key terms of the signer, and, summed over the signing queries,
the hiding advantages of `V` of `ggmHopDist`, the terms `treeHitTerm` and the PRG advantages of
`expand` of `midHopDist`. -/
theorem tree_eufcma_le' {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) (hP : S.Private)
    (hβ : (Fintype.card V.Leaf : ℝ≥0∞)⁻¹ ≤ (treeDecomp S V expand).betaView)
    (ht : 0 < t) (hT : 0 < T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ T) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((treeParams5 S V expand T Salt Dig).protocol M).relAdvantage (fun y w => S.F w = y)
        ((treeParams5 S V expand T Salt Dig).inverter M τ A) +
      ((treeParams5 S V expand T Salt Dig).statTerm p t τ qH qS +
        (treeParams5 S V expand T Salt Dig).keyTermProg qH qS) +
      ((∑ k ∈ Finset.range qS, ∑ i : Fin T, ∑ c : Fin (S.k + 2),
          repWt S V expand T Salt Dig M i c * V.hideAdv id c (ggmHopDist S V expand T Salt Dig M
            (hybDistBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
              (treeGgm S V expand T Salt Dig M) k A) i c)) +
        (∑ k ∈ Finset.range qS, treeHitTerm S V expand T Salt Dig M
          (treeGgm S V expand T Salt Dig M) (treeMid S V expand T Salt Dig M) k A) +
        ∑ k ∈ Finset.range qS, ∑ i : Fin T, ∑ c : Fin (S.k + 2),
          repWt S V expand T Salt Dig M i c *
            CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand)
              (expandRed (midHopDist S V expand T Salt Dig M
                (hybDistBy winsOrFlag (treeMid S V expand T Salt Dig M)
                  (treeIdeal S V expand T Salt Dig M) k A) i c))) := by
  have h1 := attAdvantageBy_witSampler_le_treeGgm S V expand T Salt Dig M A
  have h2 := attAdvantageBy_treeGgm_le_treeMid S V expand T Salt Dig M A
  have h3 := attAdvantageBy_treeMid_le_treeIdeal S V expand T Salt Dig M A
  refine (treeParams5 S V expand T Salt Dig).eufcma_le5_sampler_of M
    (treeDecomp_sound S V expand hS) (Nat.succ_pos _) ht hT hτ hτT
    (treeIdeal S V expand T Salt Dig M) (treeIdeal_hvzk S V expand T Salt Dig M hP)
    (fun xw _ => Params5.tapeSampler_classes _ M _ _ _ _ _ xw)
    (fun xw _ => Params5.tapeSampler_keyBound _ M _ _ _ _ _
      (treeIdeal_dec S V expand T Salt Dig) (treeIdeal_hid S V expand T Salt Dig M) hβ hT xw)
    A _ ?_
  enn_linarith [h1, h2, h3]

end Tree

section Ggm

open CatCrypt.Crypto.FAEST.GgmTreeV3

variable (S : SDecomp) (P : GgmPrg) (iv : P.Iv) (d a : ℕ) (e : Fin (S.k + 2) ≃ (Fin d → Bool))
  (expand : P.Sd × P.X1 → S.Share)
  (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] (M : Type) [DecidableEq M]

/-- **EUF-CMA of the signature with a GGM seed tree, with the flag hop.** For a sound and
conditionally private share-level decomposition, the EUF-CMA advantage is at most the relation
advantage of the inverter, the statistical terms and the programmed-key terms of the signer, and,
summed over the signing queries, the node-PRG and leaf-PRG advantages of the GGM reductions of
`ggmHopDist`, the terms `treeHitTerm` and the PRG advantages of `expand` of `midHopDist`. -/
theorem tree_eufcma_le_ggm' {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) (hP : S.Private)
    (hβ : (Fintype.card (ggmAboVC P iv d a e).Leaf : ℝ≥0∞)⁻¹ ≤
      (treeDecomp S (ggmAboVC P iv d a e) expand).betaView)
    (ht : 0 < t) (hT : 0 < T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ T) {qH qS : ℕ}
    (A : ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).relAdvantage
          (fun y w => S.F w = y)
          ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).inverter M τ A) +
        ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).statTerm p t τ qH qS +
          (treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).keyTermProg qH qS) +
        ((∑ k ∈ Finset.range qS, ∑ i : Fin T, ∑ c : Fin (S.k + 2),
              repWt S (ggmAboVC P iv d a e) expand T Salt Dig M i c *
              (∑ l ∈ Finset.range d,
                  FAEST.PRG_Adv (nodeScheme P iv (pathIdx d a (e c) l))
                    (ggmNodeRed P iv d a e id c l (ggmHopDist
                      S (ggmAboVC P iv d a e) expand T Salt Dig M (hybDistBy winsOrFlag
                  ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
                  (treeGgm S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) i c)) +
                CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d a (e c)))
                  (ggmLeafRed P iv d a e id c (ggmHopDist
                    S (ggmAboVC P iv d a e) expand T Salt Dig M (hybDistBy winsOrFlag
                  ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
                  (treeGgm S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) i c)))) +
          (∑ k ∈ Finset.range qS, treeHitTerm S (ggmAboVC P iv d a e) expand T Salt Dig M
            (treeGgm S (ggmAboVC P iv d a e) expand T Salt Dig M)
            (treeMid S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) +
          ∑ k ∈ Finset.range qS, ∑ i : Fin T, ∑ c : Fin (S.k + 2),
            repWt S (ggmAboVC P iv d a e) expand T Salt Dig M i c *
              CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand)
                (expandRed (midHopDist S (ggmAboVC P iv d a e) expand T Salt Dig M
                  (hybDistBy winsOrFlag (treeMid S (ggmAboVC P iv d a e) expand T Salt Dig M)
                    (treeIdeal S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) i c))) := by
  refine (tree_eufcma_le' S (ggmAboVC P iv d a e) expand T Salt Dig M hS hP hβ ht hT hτ hτT
    A).trans ?_
  gcongr with k hk i _ c _
  · have hz : ∀ D', CatCrypt.Examples.PRG.PRG_Adv
        (expandScheme (id : P.Sd × P.X1 → P.Sd × P.X1)) D' = 0 := by
      intro D'
      simp [CatCrypt.Examples.PRG.PRG_Adv, AdvantageA, CatCrypt.Examples.PRG.PRG_Real,
        CatCrypt.Examples.PRG.PRG_Ideal, Advantage]
    refine (ggmAboVC_hiding P iv d a e id c _).trans ?_
    rw [hz, add_zero]
  · exact le_rfl

end Ggm

/-! ## Time certificates -/

time_cert_try derive_reduction treeHitRed

end CatCrypt.Crypto.FiatShamirROM.MPCitH
