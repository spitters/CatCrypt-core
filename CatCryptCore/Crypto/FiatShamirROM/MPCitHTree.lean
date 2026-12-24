/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHSampler
public import CatCryptCore.Crypto.FiatShamirROM.MPCitHShare

/-!
# MPC-in-the-head signatures with a seed tree

The five-round MPC-in-the-head signature of a share-level decomposition whose views are the
leaf seeds of an all-but-one vector commitment, and its EUF-CMA bound with the signer replaced
by an ideal sampler.

* `Params5.tapeSampler` is a sampler of attempts from a uniform tape and uniform salts in which
  the views and the messages may depend on the hidden parties. Its entries are in their classes,
  it has the class-wise key bound `gammaCls`, and it is perfectly simulated when the opened
  views and the messages on its tape have the distribution of the simulated ones.
* `AboVC` is an all-but-one vector commitment without its hash layer: the leaves of a root, the
  opening that hides one leaf, and the leaves recomputed from an opening.
* `treeDecomp` is the five-round decomposition whose views are leaf seeds, expanded to shares,
  and `treeIdeal` is the tape sampler that draws a uniform opening, a uniform hidden leaf and a
  uniform hidden share.

## Main definitions

* `Params5.tapeSampler` — samplers of attempts from a tape
* `AboVC`, `AboVC.hideAdv` — all-but-one vector commitments and their hiding advantage
* `treeDecomp`, `treeParams5`, `treeIdeal` — the signature with a seed tree and its ideal
  sampler

## Main statements

* `Params5.tapeSampler_classes`, `Params5.tapeSampler_keyBound`, `Params5.tapeSampler_hvzk`
* `treeDecomp_correct`, `treeDecomp_sound`, `treeIdeal_hvzk`
* `tree_eufcma_le` — EUF-CMA of the signature with a seed tree

## References

* T. Feneuil, M. Rivain, *Threshold computation in the head: improved framework for
  post-quantum signatures and zero-knowledge arguments*, ePrint 2023/1573.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal
open PMF (tsum_mul_comp_eq_map map_uniform_prod_fst_congr map_uniform_pi_congr
  map_uniform_prod_dep_congr map_uniform_prod_snd)

namespace Params5

variable (P : Params5) (M : Type) [DecidableEq M]

/-! ## Attempts with given views -/

/-- All entries are programmed, so the values of an attempt are the given values. -/
theorem attemptOf_vals (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (look : P.Key M → Option P.Ch) (e : P.Vals) :
    (P.attemptOf M y m vf mf oe).vals look e = e := by
  unfold Protocol.Attempt.vals
  exact effVec_of_none _ _ (P.attemptOf M y m vf mf oe).key_causal e fun i => rfl

/-- The trace of an attempt is the trace of its opened data and its messages at the
challenge, when its encoded openings decode to its opened views. -/
theorem attemptOf_trace (y : P.D.Y) (m : M)
    (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (look : P.Key M → Option P.Ch) (e : P.Vals)
    (hv : ∀ j i, (vf j ((P.hidOf e j).succAbove i)).2 =
      P.D.openDec (P.hidOf e j) (oe (P.chalOf e) j (P.hidOf e j)) i) :
    (P.attemptOf M y m vf mf oe).trace ((P.attemptOf M y m vf mf oe).vals look e) =
      P.traceOf M y m e (P.openOf vf oe (P.hidOf e) (P.chalOf e)) (mf (P.chalOf e)) := by
  rw [attemptOf_vals]
  have hev : ∀ i, (P.protocol M).ev i = false := fun _ => rfl
  simp only [Protocol.Attempt.trace, Protocol.Attempt.evEntries, Protocol.Attempt.pubEntries,
    Protocol.Attempt.entries, traceOf, Bool.false_and, Bool.not_false, Bool.true_and]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · refine List.map_congr_left fun i hi => ?_
    exact Prod.ext (P.keyOf_of_pub M vf mf _ oe rfl hv (List.of_mem_filter hi)) rfl
  · exact congrArg some (P.sigOf_eq e vf mf oe _ rfl)

/-- The points of an attempt are in their classes. -/
theorem clsOf_keyOf (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (v : P.Vals)
    (i : Fin (P.T * (P.D.K + 1) + 2)) :
    P.clsOf M (P.keyOf M y m vf mf v i) = (P.classes M).ecls i := by
  change _ = if (P.com i).isSome then Cls5.com else if i = P.i1 then Cls5.h1 else Cls5.h2
  unfold keyOf
  split <;> rename_i hc
  · simp [clsOf, hc]
  · split_ifs <;> simp_all [clsOf]

/-! ## Samplers from a tape -/

/-- The sampler of attempts from a uniform tape `A` and uniform salts: the views, the
messages and the encoded openings of the repetitions are `vfC w c a`, `mfC w c a` and
`oeC w c a` for the witness `w`, the hidden parties `c` read from the values and the tape
`a`. -/
noncomputable def tapeSampler (A : Type) [Fintype A] [Nonempty A]
    (vfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → Fin P.T → Fin (P.D.K + 1) → P.D.View)
    (mfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
      Fin (P.D.K + 1) → P.D.Msg)
    (oeC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
      Fin (P.D.K + 1) → P.D.OpenEnc) :
    (P.protocol M).Sampler :=
  fun xw m e => (PMF.uniformFintype (A × (Fin P.T × Fin (P.D.K + 1) → P.Salt))).map fun r =>
    P.attemptOf M xw.1 m (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
      (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)

variable (A : Type) [Fintype A] [Nonempty A]
  (vfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → Fin P.T → Fin (P.D.K + 1) → P.D.View)
  (mfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
    Fin (P.D.K + 1) → P.D.Msg)
  (oeC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
    Fin (P.D.K + 1) → P.D.OpenEnc)

/-- The encoded openings of a tape decode to the views of its opened parties. -/
def TapeDec : Prop :=
  ∀ (w : P.D.X) (c : Fin P.T → Fin (P.D.K + 1)) (a : A) (chs : Fin P.T → P.D.Chal) (j : Fin P.T)
    (i : Fin P.D.K), vfC w c a j ((c j).succAbove i) = P.D.openDec (c j) (oeC w c a chs j (c j)) i

/-- The entries of the attempts of a tape sampler are in their classes. -/
theorem tapeSampler_classes (xw : P.D.Y × P.D.X) :
    (P.protocol M).AttClassesAt (P.classes M) (P.tapeSampler M A vfC mfC oeC) xw := by
  intro m e a ha v i
  simp only [tapeSampler, PMF.support_map, Set.mem_image] at ha
  obtain ⟨r, -, rfl⟩ := ha
  exact P.clsOf_keyOf M _ _ _ _ v i

omit [DecidableEq M] in
/-- Averaging over the salt of the party `jp`: a guess from `q r` that does not depend on that
salt hits a point that determines it with probability at most `1/|Salt|`. -/
theorem salt_guess_tape_le {Kt : Type} (jp : Fin P.T × Fin (P.D.K + 1))
    (q : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt) → PMF Kt)
    (k : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt) → Kt)
    (hq : ∀ (r : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) s,
      q (r.1, Function.update r.2 jp s) = q r)
    (hk : ∀ (r : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) s s',
      k (r.1, Function.update r.2 jp s) = k (r.1, Function.update r.2 jp s') → s = s') :
    ∑' r, PMF.uniformFintype (A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) r * q r (k r) ≤
      (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniform_prod_eq_bind, PMF.tsum_bind_mul]
  calc _ ≤ ∑' τ, PMF.uniformFintype A τ * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun τ => mul_le_mul' le_rfl ?_
        rw [← tsum_mul_comp_eq_map, ← Constructions.ECBCPRF.uniform_bind_update jp,
          PMF.tsum_bind_mul]
        calc _ ≤ ∑' σ, PMF.uniformFintype (Fin P.T × Fin (P.D.K + 1) → P.Salt) σ *
              (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
              refine tsum_le_tsum fun σ => mul_le_mul' le_rfl ?_
              rw [← tsum_mul_comp_eq_map]
              simp only [PMF.uniformFintype_apply, ENNReal.tsum_mul_left]
              refine mul_le_of_le_one_right' ?_
              calc ∑' s, q (τ, Function.update σ jp s) (k (τ, Function.update σ jp s))
                  = ∑' s, q (τ, σ) (k (τ, Function.update σ jp s)) := by
                    refine tsum_congr fun s => ?_
                    rw [hq (τ, σ) s]
                _ ≤ ∑' y, q (τ, σ) y :=
                    tsum_comp_le_tsum_of_injective (fun s s' h => hk (τ, σ) s s' h) _
                _ = 1 := PMF.tsum_coe _
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The guess of the point of a hidden commitment entry of a tape attempt hits it with
probability at most `2/|Salt|`. -/
theorem tape_commit_guess_le (hdec : P.TapeDec A vfC oeC) (xw : P.D.Y × P.D.X) (m : M)
    (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (j : Fin P.T)
    (p : Fin (P.D.K + 1)) :
    ∑' r, PMF.uniformFintype (A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) r *
      (if P.pubOf e (P.cIdx j p) then 0 else
        Q ((P.attemptOf M xw.1 m (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
            (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)).guessView look e
              (P.cIdx j p))
          (P.keyOf M xw.1 m (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
            (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p))) ≤
      2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
  by_cases hp : P.pubOf e (P.cIdx j p) = true
  · simp only [hp, ite_true, mul_zero, tsum_zero, zero_le]
  · have hc : p = P.hidOf e j := by
      simp only [pubOf, com_cIdx, decide_eq_true_eq, not_not] at hp
      simpa using hp
    have hk : ∀ (r : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) s s',
        P.keyOf M xw.1 m (fun j' p' => ((Function.update r.2 (j, p) s) (j', p'),
          vfC xw.2 (P.hidOf e) r.1 j' p')) (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p) =
        P.keyOf M xw.1 m (fun j' p' => ((Function.update r.2 (j, p) s') (j', p'),
          vfC xw.2 (P.hidOf e) r.1 j' p')) (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p) →
        s = s' := by
      intro r s s' h
      simp only [keyOf, com_cIdx, Function.update_self, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.2.1
    have h0 := P.salt_guess_tape_le A (j, p) (fun _ => Q ([], [], none))
      (fun r => P.keyOf M xw.1 m (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
        (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p)) (fun _ _ => rfl) hk
    have h1 := P.salt_guess_tape_le A (j, p)
      (fun r => Q (P.traceOf M xw.1 m e
        (P.openOf (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
          (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
        (mfC xw.2 (P.hidOf e) r.1 (P.chalOf e))))
      (fun r => P.keyOf M xw.1 m (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
        (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p)) ?_ hk
    · calc _ ≤ ∑' r, PMF.uniformFintype (A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) r *
            (Q ([], [], none) (P.keyOf M xw.1 m
              (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
              (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p)) +
            Q (P.traceOf M xw.1 m e
              (P.openOf (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
          (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
              (mfC xw.2 (P.hidOf e) r.1 (P.chalOf e)))
              (P.keyOf M xw.1 m (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
                (mfC xw.2 (P.hidOf e) r.1) e (P.cIdx j p))) := by
            refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
            simp only [hp, Bool.false_eq_true, ite_false, Protocol.Attempt.guessView]
            rw [P.attemptOf_trace M _ _ _ _ _ look e
              fun j i => hdec xw.2 (P.hidOf e) r.1 (P.chalOf e) j i]
            split_ifs
            · exact le_add_right le_rfl
            · exact le_add_left le_rfl
        _ = _ := by
            simp only [mul_add]; exact tsum_add
        _ ≤ _ := by rw [two_mul]; exact add_le_add h0 h1
    · intro r s
      simp only [hc]
      have hop : P.openOf (fun j_1 p => (Function.update r.2 (j, P.hidOf e j) s (j_1, p),
          vfC xw.2 (P.hidOf e) r.1 j_1 p)) (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e) =
          P.openOf (fun j p => (r.2 (j, p), vfC xw.2 (P.hidOf e) r.1 j p))
            (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e) := by
        funext j'
        simp only [openOf]
        refine Prod.ext (funext fun i => ?_) rfl
        dsimp only
        have hne : (j', (P.hidOf e j').succAbove i) ≠ (j, P.hidOf e j) := by
          intro h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          subst h1
          exact Fin.succAbove_ne _ _ h2
        rw [Function.update_of_ne hne]
      rw [hop]

/-- **The class-wise key bound of a tape sampler.** Its public entries are not charged, and
the point of a hidden commitment entry carries a uniform salt that its trace does not read. -/
theorem tapeSampler_keyBound (hdec : P.TapeDec A vfC oeC) (xw : P.D.Y × P.D.X) :
    (P.protocol M).AttKeyBoundClsAt (P.classes M) (P.tapeSampler M A vfC mfC oeC) xw
      P.gammaCls := by
  intro c m look Q
  change Cls5 at c
  simp only [tapeSampler, ← tsum_mul_comp_eq_map]
  cases c with
  | com =>
    calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * P.gammaCls .com := by
          refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
          simp only [attemptOf_vals]
          rw [tsum_fintype]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          calc _ ≤ _ • (2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹) := by
                refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
                obtain ⟨⟨j, p⟩, hjp⟩ := P.com_of_ecls M (by simpa using hi)
                rw [P.com_eq_some hjp, ← tsum_fintype (L := SummationFilter.unconditional _)]
                refine le_trans ?_ (P.tape_commit_guess_le M A vfC mfC oeC hdec xw m look Q e j p)
                refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
                split_ifs <;> simp_all [attemptOf]
            _ ≤ _ := by
                rw [nsmul_eq_mul]
                simp only [gammaCls]
                gcongr
                exact_mod_cast P.classes_μc_com M
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | h1 =>
    refine le_trans (le_of_eq (tsum_eq_zero_iff.2 fun e => ?_)) zero_le
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun a => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun i hi => ?_))
    have hpub : P.pubOf e i = true := by
      have hi' : (P.classes M).ecls i = Cls5.h1 := by simpa using hi
      change (if (P.com i).isSome then Cls5.com else if i = P.i1 then Cls5.h1 else Cls5.h2) =
        Cls5.h1 at hi'
      cases hc : P.com i <;> simp_all [pubOf]
    simp only [attemptOf_vals]
    simp [attemptOf, hpub]
  | h2 =>
    refine le_trans (le_of_eq (tsum_eq_zero_iff.2 fun e => ?_)) zero_le
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun a => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun i hi => ?_))
    have hpub : P.pubOf e i = true := by
      have hi' : (P.classes M).ecls i = Cls5.h2 := by simpa using hi
      change (if (P.com i).isSome then Cls5.com else if i = P.i1 then Cls5.h1 else Cls5.h2) =
        Cls5.h2 at hi'
      cases hc : P.com i <;> simp_all [pubOf]
    simp only [attemptOf_vals]
    simp [attemptOf, hpub]

/-- The opened data and the messages of a tape sampler have the distribution of the
simulated ones when the encoded openings and the messages of the tape do. -/
theorem tape_open_dist (w : P.D.X)
    (hD : ∀ (c : Fin P.T → Fin (P.D.K + 1)) (chs : Fin P.T → P.D.Chal),
      (PMF.uniformFintype A).map (fun a j => (oeC w c a chs j (c j), mfC w c a chs j)) =
        (PMF.uniformFintype (Fin P.T → P.D.SimTape)).map
          (fun τ j => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (τ j),
            (P.D.sim (P.D.F w) (chs j) (c j) (τ j)).2)))
    (c : Fin P.T → Fin (P.D.K + 1)) (chs : Fin P.T → P.D.Chal) :
    (PMF.uniformFintype (A × (Fin P.T × Fin (P.D.K + 1) → P.Salt))).map
        (fun r => (P.openOf (fun j p => (r.2 (j, p), vfC w c r.1 j p)) (oeC w c r.1) c chs,
          mfC w c r.1 chs)) =
      (PMF.uniformFintype P.SimRand).map
        (fun s => (P.openOf (P.vfS (P.D.F w) chs c s) (P.oeS (P.D.F w) s) c chs,
          P.mfS (P.D.F w) c s chs)) := by
  let H : (Fin P.T → P.D.OpenEnc × (Fin (P.D.K + 1) → P.D.Msg)) ×
      (Fin P.T × Fin (P.D.K + 1) → P.Salt) →
      (Fin P.T → P.Opened) × (Fin P.T → Fin (P.D.K + 1) → P.D.Msg) :=
    fun q => (fun j => (fun i => q.2 (j, (c j).succAbove i), (q.1 j).1), fun j => (q.1 j).2)
  have hR : (fun r : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt) =>
      (P.openOf (fun j p => (r.2 (j, p), vfC w c r.1 j p)) (oeC w c r.1) c chs,
        mfC w c r.1 chs)) =
      H ∘ fun r => ((fun j => (oeC w c r.1 chs j (c j), mfC w c r.1 chs j)), r.2) := by
    funext r; rfl
  have hS : (fun s : P.SimRand => (P.openOf (P.vfS (P.D.F w) chs c s) (P.oeS (P.D.F w) s) c chs,
      P.mfS (P.D.F w) c s chs)) =
      H ∘ fun s => ((fun j => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (s.1 j),
        (P.D.sim (P.D.F w) (chs j) (c j) (s.1 j)).2)), s.2) := by
    funext s; rfl
  rw [hR, hS, ← PMF.map_comp, ← PMF.map_comp]
  congr 1
  exact map_uniform_prod_fst_congr (hD c chs)

/-- **A tape sampler is perfectly simulated** at a pair `(F w, w)` when its encoded openings
decode to its opened views and the encoded openings and the messages of its tape have the
distribution of the simulated ones. -/
theorem tapeSampler_hvzk (w : P.D.X) (hdec : P.TapeDec A vfC oeC)
    (hD : ∀ (c : Fin P.T → Fin (P.D.K + 1)) (chs : Fin P.T → P.D.Chal),
      (PMF.uniformFintype A).map (fun a j => (oeC w c a chs j (c j), mfC w c a chs j)) =
        (PMF.uniformFintype (Fin P.T → P.D.SimTape)).map
          (fun τ j => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (τ j),
            (P.D.sim (P.D.F w) (chs j) (c j) (τ j)).2))) :
    (P.protocol M).AttHVZKAt (P.tapeSampler M A vfC mfC oeC) (P.D.F w, w) 0 := by
  intro m look g hg
  rw [add_zero]
  refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
  simp only [tapeSampler, tsum_map_mul']
  calc _ ≤ ∑' r, PMF.uniformFintype (A × (Fin P.T × Fin (P.D.K + 1) → P.Salt)) r *
        g (P.traceOf M (P.D.F w) m e
          (P.openOf (fun j p => (r.2 (j, p), vfC w (P.hidOf e) r.1 j p))
            (oeC w (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
          (mfC w (P.hidOf e) r.1 (P.chalOf e))) := by
        refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
        rw [P.attemptOf_trace M _ _ _ _ _ look e
          fun j i => hdec w (P.hidOf e) r.1 (P.chalOf e) j i]
        split_ifs <;> simp
    _ = ∑' s, PMF.uniformFintype P.SimRand s *
          g (P.traceOf M (P.D.F w) m e
            (P.openOf (P.vfS (P.D.F w) (P.chalOf e) (P.hidOf e) s) (P.oeS (P.D.F w) s)
              (P.hidOf e) (P.chalOf e))
            (P.mfS (P.D.F w) (P.hidOf e) s (P.chalOf e))) := by
        rw [tsum_mul_comp_eq_map _ (fun r : A × (Fin P.T × Fin (P.D.K + 1) → P.Salt) =>
            (P.openOf (fun j p => (r.2 (j, p), vfC w (P.hidOf e) r.1 j p))
              (oeC w (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e),
              mfC w (P.hidOf e) r.1 (P.chalOf e)))
            (fun o => g (P.traceOf M (P.D.F w) m e o.1 o.2)),
          tsum_mul_comp_eq_map _ (fun s => (P.openOf (P.vfS (P.D.F w) (P.chalOf e) (P.hidOf e) s)
            (P.oeS (P.D.F w) s) (P.hidOf e) (P.chalOf e),
              P.mfS (P.D.F w) (P.hidOf e) s (P.chalOf e)))
            (fun o => g (P.traceOf M (P.D.F w) m e o.1 o.2)),
          P.tape_open_dist A vfC mfC oeC w hD]
    _ = _ := by simp only [simTrace_eq]

end Params5

/-! ## All-but-one vector commitments -/

/-- An all-but-one vector commitment on `N + 1` leaves without its hash layer: the leaves of
a root, the opening that hides the leaf `c`, and the leaves recomputed from an opening. -/
structure AboVC (N : ℕ) : Type 1 where
  /-- Roots. -/
  Root : Type
  /-- Leaf seeds. -/
  Leaf : Type
  /-- Openings. -/
  Open : Type
  [finRoot : Fintype Root]
  [neRoot : Nonempty Root]
  [finLeaf : Fintype Leaf]
  [neLeaf : Nonempty Leaf]
  [decLeaf : DecidableEq Leaf]
  [finOpen : Fintype Open]
  [neOpen : Nonempty Open]
  /-- The leaves of a root. -/
  leaf : Root → Fin (N + 1) → Leaf
  /-- The opening that hides the leaf `c`. -/
  openAt : Root → Fin (N + 1) → Open
  /-- The leaves other than `c` from an opening. -/
  recon : Fin (N + 1) → Open → Fin N → Leaf
  /-- The opening recovers the leaves other than `c`. -/
  recon_openAt : ∀ r c i, recon c (openAt r c) i = leaf r (c.succAbove i)

attribute [instance] AboVC.finRoot AboVC.neRoot AboVC.finLeaf AboVC.neLeaf AboVC.decLeaf
  AboVC.finOpen AboVC.neOpen

/-- The hiding advantage of a distinguisher at the hidden leaf `c` for the expansion
`expand` of the leaves: the opening with the expansion of the hidden leaf of a uniform root
against a uniform opening with a uniform value. -/
noncomputable def AboVC.hideAdv {N : ℕ} (V : AboVC N) {Sh : Type} [Fintype Sh] [Nonempty Sh]
    (expand : V.Leaf → Sh) (c : Fin (N + 1)) (D : V.Open × Sh → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA
    (liftPMF ((PMF.uniformFintype V.Root).map fun r => (V.openAt r c, expand (V.leaf r c))))
    (liftPMF (PMF.uniformFintype (V.Open × Sh))) D

/-! ## The signature with a seed tree -/

section Tree

variable (S : SDecomp) (V : AboVC (S.k + 1)) (expand : V.Leaf → S.Share)

/-- The five-round decomposition whose views are the leaf seeds of a seed tree: the tape is
the root, the share of a party is the expansion of its leaf, and the test and the
reconstruction are those of `S.toDecomp5` on the expanded views, and the encoded opening is the
co-path opening of the tree with the auxiliary value. -/
def treeDecomp : Decomp5 where
  X := S.X
  Y := S.Y
  gen := S.gen
  F := S.F
  K := S.k + 1
  View := V.Leaf × S.Aux
  Chal := S.Chal
  Msg := S.Msg
  Tape := V.Root
  SimTape := V.Open × S.SimTape
  views x r j := (V.leaf r j, S.aux x fun j => expand (V.leaf r j))
  msgs x r ch _ := S.msg x (fun j => expand (V.leaf r j)) ch
  check y ch c o m := S.toDecomp5.check y ch c (fun i => (expand (o i).1, (o i).2)) m
  recon y v := S.toDecomp5.recon y fun j => (expand (v j).1, (v j).2)
  sim y ch c s :=
    (fun i => (V.recon c s.1 i, (S.sim y ch c (fun i => expand (V.recon c s.1 i)) s.2).1),
      fun _ => (S.sim y ch c (fun i => expand (V.recon c s.1 i)) s.2).2)
  OpenEnc := V.Open × S.Aux
  openEnc x r c := (V.openAt r c, S.aux x fun j => expand (V.leaf r j))
  simOpenEnc y ch c s := (s.1, (S.sim y ch c (fun i => expand (V.recon c s.1 i)) s.2).1)
  openDec c o i := (V.recon c o.1 i, o.2)
  openDec_openEnc _ r c i := Prod.ext (V.recon_openAt r c i) rfl
  openDec_simOpenEnc _ _ _ _ _ := rfl

/-- Correctness with a seed tree. -/
theorem treeDecomp_correct (hC : S.Correct) : (treeDecomp S V expand).Correct := by
  intro x r ch c
  simp [treeDecomp, SDecomp.toDecomp5, hC x (fun j => expand (V.leaf r j)) ch c]

/-- Soundness with a seed tree: the test and the reconstruction read the views through
`expand`. -/
theorem treeDecomp_sound {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) :
    (treeDecomp S V expand).Sound p t :=
  ⟨fun y v h => hS.1 y (fun j => (expand (v j).1, (v j).2)) h,
    fun y ch v m h => hS.2 y ch (fun j => (expand (v j).1, (v j).2)) m h⟩

/-- The parameters of the signature with a seed tree. -/
def treeParams5 (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] : Params5 where
  D := treeDecomp S V expand
  T := T
  Salt := Salt
  Dig := Dig

variable {S V} in
/-- The shares of the ideal sampler for the hidden party `c`: the share `q.2.2` of the hidden
party and the expansions of the leaves recomputed from the opening `q.1`. -/
def idShares (c : Fin (S.k + 2)) (q : V.Open × V.Leaf × S.Share) : Fin (S.k + 2) → S.Share :=
  Fin.insertNth (α := fun _ => S.Share) c q.2.2 fun i => expand (V.recon c q.1 i)

variable {S V} in
/-- The views of the ideal sampler for the hidden party `c`: the leaf `q.2.1` of the hidden
party, the leaves recomputed from the opening `q.1`, and the auxiliary value of the shares. -/
def idViews (x : S.X) (c : Fin (S.k + 2)) (q : V.Open × V.Leaf × S.Share) :
    Fin (S.k + 2) → V.Leaf × S.Aux :=
  fun p => (Fin.insertNth (α := fun _ => V.Leaf) c q.2.1 (V.recon c q.1) p,
    S.aux x (idShares expand c q))

variable (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] (M : Type) [DecidableEq M]

/-- The ideal sampler of the signature with a seed tree: in each repetition a uniform opening,
a uniform leaf and a uniform share for the hidden party, and uniform salts. The opened leaves
are recomputed from the opening, and the auxiliary value and the message are computed from
the expanded opened leaves and the uniform share. -/
noncomputable def treeIdeal : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler :=
  (treeParams5 S V expand T Salt Dig).tapeSampler M (Fin T → V.Open × V.Leaf × S.Share)
    (fun w c a j p => idViews expand w (c j) (a j) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (a j)) (chs j))
    (fun w c a _ j _ => ((a j).1, S.aux w (idShares expand (c j) (a j))))

/-- The encoded openings of the ideal sampler decode to its opened views. -/
theorem treeIdeal_dec :
    (treeParams5 S V expand T Salt Dig).TapeDec (Fin T → V.Open × V.Leaf × S.Share)
      (fun w c a j p => idViews expand w (c j) (a j) p)
      (fun w c a _ j _ => ((a j).1, S.aux w (idShares expand (c j) (a j)))) := by
  intro w c a chs j i
  exact Prod.ext (Fin.insertNth_apply_succAbove (α := fun _ => V.Leaf) _ _ _ _) rfl

/-- One repetition of the ideal sampler is perfectly simulated when the share-level
decomposition is private conditionally on the opened shares. -/
theorem idRep_dist (hP : S.Private) (x : S.X) (c : Fin (S.k + 2)) (ch : S.Chal) :
    (PMF.uniformFintype (V.Open × V.Leaf × S.Share)).map (fun q =>
        ((q.1, S.aux x (idShares expand c q)), fun _ : Fin (S.k + 2) =>
          S.msg x (idShares expand c q) ch)) =
      (PMF.uniformFintype (V.Open × S.SimTape)).map (fun s =>
        ((treeDecomp S V expand).simOpenEnc (S.F x) ch c s,
          ((treeDecomp S V expand).sim (S.F x) ch c s).2)) := by
  let Φ : V.Open → S.Aux × S.Msg → (V.Open × S.Aux) × (Fin (S.k + 2) → S.Msg) :=
    fun o X => ((o, X.1), fun _ => X.2)
  let f : V.Open → S.Share → S.Aux × S.Msg := fun o s =>
    (S.aux x (Fin.insertNth (α := fun _ => S.Share) c s (fun i => expand (V.recon c o i))),
      S.msg x (Fin.insertNth (α := fun _ => S.Share) c s (fun i => expand (V.recon c o i))) ch)
  calc _ = (PMF.uniformFintype (V.Open × (V.Leaf × S.Share))).map
          (fun q => Φ q.1 (f q.1 q.2.2)) := by
        congr 1
    _ = (PMF.uniformFintype (V.Open × S.Share)).map (fun p => Φ p.1 (f p.1 p.2)) :=
        map_uniform_prod_dep_congr Φ (f := fun o (l : V.Leaf × S.Share) => f o l.2)
          (fun o => map_uniform_prod_snd (f o))
    _ = (PMF.uniformFintype (V.Open × S.SimTape)).map (fun p => Φ p.1
          (S.sim (S.F x) ch c (fun i => expand (V.recon c p.1 i)) p.2)) :=
        map_uniform_prod_dep_congr Φ (f := f)
          (f' := fun o t => S.sim (S.F x) ch c (fun i => expand (V.recon c o i)) t)
          (fun o => hP x ch c (fun i => expand (V.recon c o i)))
    _ = _ := by
        simp only [treeDecomp, Φ]

/-- The ideal sampler is perfectly simulated when the share-level decomposition is private
conditionally on the opened shares. -/
theorem treeIdeal_hvzk (hP : S.Private)
    (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit)
    (hxw : xw ∈ ((treeParams5 S V expand T Salt Dig).protocol M).gen.support) :
    ((treeParams5 S V expand T Salt Dig).protocol M).AttHVZKAt
      (treeIdeal S V expand T Salt Dig M) xw 0 := by
  simp only [Params5.protocol, PMF.support_map, Set.mem_image] at hxw
  obtain ⟨w, -, rfl⟩ := hxw
  refine (treeParams5 S V expand T Salt Dig).tapeSampler_hvzk M _ _ _ _ w
    (treeIdeal_dec S V expand T Salt Dig) fun c chs => ?_
  classical
  exact map_uniform_pi_congr _ _ fun j => idRep_dist S V expand hP w (c j) (chs j)

/-- **EUF-CMA of the signature with a seed tree.** For a sound and conditionally private
share-level decomposition, the EUF-CMA advantage is at most the relation advantage of the
inverter, the statistical terms, the key terms of the signer, and the sum over the signing
queries of the advantages of the hybrid distinguishers between the signer with the tree and
the ideal sampler. -/
theorem tree_eufcma_le {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) (hP : S.Private)
    (ht : 0 < t) (hT : 0 < T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ T) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((treeParams5 S V expand T Salt Dig).protocol M).relAdvantage (fun y w => S.F w = y)
        ((treeParams5 S V expand T Salt Dig).inverter M τ A) +
      ((treeParams5 S V expand T Salt Dig).statTerm p t τ qH qS +
        (treeParams5 S V expand T Salt Dig).keyTerm qH qS) +
      ∑ k ∈ Finset.range qS,
        Advantage (chalGame ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
            (hybDistBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
              (treeIdeal S V expand T Salt Dig M) k A))
          (chalGame (treeIdeal S V expand T Salt Dig M)
            (hybDistBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
              (treeIdeal S V expand T Salt Dig M) k A)) :=
  (treeParams5 S V expand T Salt Dig).eufcma_le5_sampler M
    (treeDecomp_sound S V expand hS) (Nat.succ_pos _) ht hT hτ hτT
    (treeIdeal S V expand T Salt Dig M) (treeIdeal_hvzk S V expand T Salt Dig M hP)
    (fun xw _ => Params5.tapeSampler_classes _ M _ _ _ _ xw)
    (fun xw _ => Params5.tapeSampler_keyBound _ M _ _ _ _ (treeIdeal_dec S V expand T Salt Dig) xw)
    A

end Tree

end CatCrypt.Crypto.FiatShamirROM.MPCitH
