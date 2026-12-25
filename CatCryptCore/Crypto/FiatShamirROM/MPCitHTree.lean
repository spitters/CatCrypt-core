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
theorem attemptOf_vals (y : P.D.Y) (m : M) (s : P.Salt)
    (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (af : Fin P.T → P.D.Aux) (look : P.Key M → Option P.Ch) (e : P.Vals) :
    (P.attemptOf M y m s vf mf oe af).vals look e = e := by
  unfold Protocol.Attempt.vals
  exact effVec_of_none _ _ (P.attemptOf M y m s vf mf oe af).key_causal e fun i => rfl

/-- The trace of an attempt is the trace of its opened data and its messages at the
challenge, when its encoded openings decode to its opened views. -/
theorem attemptOf_trace (y : P.D.Y) (m : M) (s : P.Salt)
    (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (af : Fin P.T → P.D.Aux) (look : P.Key M → Option P.Ch) (e : P.Vals)
    (hv : ∀ j i, vf j ((P.hidOf e j).succAbove i) =
      (s, P.D.openDec (P.hidOf e j) (oe (P.chalOf e) j (P.hidOf e j)) i)) :
    (P.attemptOf M y m s vf mf oe af).trace ((P.attemptOf M y m s vf mf oe af).vals look e) =
      P.traceOf M y m e s (P.openOf oe (P.hidOf e) (P.chalOf e)) (mf (P.chalOf e)) af := by
  rw [attemptOf_vals]
  have hev : ∀ i, (P.protocol M).ev i = false := fun _ => rfl
  simp only [Protocol.Attempt.trace, Protocol.Attempt.evEntries, Protocol.Attempt.pubEntries,
    Protocol.Attempt.entries, traceOf, Bool.false_and, Bool.not_false, Bool.true_and]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · refine List.map_congr_left fun i hi => ?_
    exact Prod.ext (P.keyOf_of_pub M s vf mf _ oe af rfl hv (List.of_mem_filter hi)) rfl
  · exact congrArg (fun f => Option.map f (P.selOf e))
      (funext fun k => P.sigOf_eq e s mf oe af _ k rfl)

/-- The points of an attempt are in their classes. -/
theorem clsOf_keyOf (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (af : Fin P.T → P.D.Aux)
    (v : P.Vals) (i : Fin P.nEnt) :
    P.clsOf M (P.keyOf M y m vf mf af v i) = (P.classes M).ecls i := by
  change _ = if (P.com i).isSome then Cls5.com else if i = P.i1 then Cls5.h1 else Cls5.h2
  unfold keyOf
  split <;> rename_i hc
  · simp [clsOf, hc]
  · split_ifs <;> simp_all [clsOf]

/-! ## Samplers from a tape -/

/-- The sampler of attempts from a uniform tape `A` and a uniform salt: the views, the
messages and the encoded openings of the repetitions are `vfC w c a`, `mfC w c a`,
`oeC w c a` and the auxiliary values are `afC w c a` for the witness `w`, the hidden parties
`c` read from the values and the tape `a`. -/
noncomputable def tapeSampler (A : Type) [Fintype A] [Nonempty A]
    (vfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → Fin P.T → Fin (P.D.K + 1) → P.D.View)
    (mfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
      Fin (P.D.K + 1) → P.D.Msg)
    (oeC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
      Fin (P.D.K + 1) → P.D.OpenEnc)
    (afC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
      P.D.Aux) :
    (P.protocol M).Sampler :=
  fun xw m e => (PMF.uniformFintype (A × P.Salt)).map fun r =>
    P.attemptOf M xw.1 m r.2 (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
      (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)
      (afC xw.2 (P.hidOf e) r.1 (P.chalOf e))

variable (A : Type) [Fintype A] [Nonempty A]
  (vfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → Fin P.T → Fin (P.D.K + 1) → P.D.View)
  (mfC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
    Fin (P.D.K + 1) → P.D.Msg)
  (oeC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T →
    Fin (P.D.K + 1) → P.D.OpenEnc)
  (afC : P.D.X → (Fin P.T → Fin (P.D.K + 1)) → A → (Fin P.T → P.D.Chal) → Fin P.T → P.D.Aux)

/-- The encoded openings of a tape decode to the views of its opened parties. -/
def TapeDec : Prop :=
  ∀ (w : P.D.X) (c : Fin P.T → Fin (P.D.K + 1)) (a : A) (chs : Fin P.T → P.D.Chal) (j : Fin P.T)
    (i : Fin P.D.K), vfC w c a j ((c j).succAbove i) = P.D.openDec (c j) (oeC w c a chs j (c j)) i

/-- The entries of the attempts of a tape sampler are in their classes. -/
theorem tapeSampler_classes (xw : P.D.Y × P.D.X) :
    (P.protocol M).AttClassesAt (P.classes M) (P.tapeSampler M A vfC mfC oeC afC) xw := by
  intro m e a ha v i
  simp only [tapeSampler, PMF.support_map, Set.mem_image] at ha
  obtain ⟨r, -, rfl⟩ := ha
  exact P.clsOf_keyOf M _ _ _ _ _ v i

omit [Fintype A] [Nonempty A] in
/-- The trace of a tape attempt is the trace of its salt, its opened data and its messages at
the challenge, when its encoded openings decode to its opened views. -/
theorem tape_attempt_trace (hdec : P.TapeDec A vfC oeC) (xw : P.D.Y × P.D.X) (m : M)
    (look : P.Key M → Option P.Ch) (r : A × P.Salt) (e : P.Vals) :
    (P.attemptOf M xw.1 m r.2 (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
        (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)
        (afC xw.2 (P.hidOf e) r.1 (P.chalOf e))).trace
      ((P.attemptOf M xw.1 m r.2 (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
        (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)
        (afC xw.2 (P.hidOf e) r.1 (P.chalOf e))).vals look e) =
      P.traceOf M xw.1 m e r.2 (P.openOf (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
        (mfC xw.2 (P.hidOf e) r.1 (P.chalOf e)) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) :=
  P.attemptOf_trace M _ _ _ _ _ _ _ look e fun j i =>
    Prod.ext rfl (hdec xw.2 (P.hidOf e) r.1 (P.chalOf e) j i)

omit [DecidableEq M] in
/-- Averaging over the salt: a guess from `q r` that does not depend on the salt hits a point
that determines it with probability at most `1/|Salt|`. -/
theorem salt_guess_tape_le {Kt : Type} (q : A × P.Salt → PMF Kt) (k : A × P.Salt → Kt)
    (hq : ∀ (r : A × P.Salt) s, q (r.1, s) = q r)
    (hk : ∀ (r : A × P.Salt) s s', k (r.1, s) = k (r.1, s') → s = s') :
    ∑' r, PMF.uniformFintype (A × P.Salt) r * q r (k r) ≤
      (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniform_prod_eq_bind, PMF.tsum_bind_mul]
  calc _ ≤ ∑' τ, PMF.uniformFintype A τ * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun τ => mul_le_mul' le_rfl ?_
        rw [← tsum_mul_comp_eq_map]
        simp only [PMF.uniformFintype_apply, ENNReal.tsum_mul_left]
        refine mul_le_of_le_one_right' ?_
        obtain ⟨s0⟩ := (inferInstance : Nonempty P.Salt)
        calc ∑' s, q (τ, s) (k (τ, s)) = ∑' s, q (τ, s0) (k (τ, s)) :=
              tsum_congr fun s => by rw [← hq (τ, s0) s]
          _ ≤ ∑' y, q (τ, s0) y :=
              tsum_comp_le_tsum_of_injective (fun s s' h => hk (τ, s0) s s' h) _
          _ = 1 := PMF.tsum_coe _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The guess of the point of the commitment entry of the hidden party of a tape attempt, from
its trace, hits it with probability at most `β`. -/
def TapeHid (β : ℝ≥0∞) : Prop :=
  ∀ (xw : P.D.Y × P.D.X) (m : M) (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals)
    (j : Fin P.T),
    ∑' r, PMF.uniformFintype (A × P.Salt) r *
      Q (P.traceOf M xw.1 m e r.2
          (P.openOf (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
          (mfC xw.2 (P.hidOf e) r.1 (P.chalOf e)) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)))
        (P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
          (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e
          (P.cIdx j (P.hidOf e j))) ≤ β

/-- The guess of the point of a hidden commitment entry of a tape attempt hits it with
probability at most `2/|Salt| + β`: the salt bounds the guess without the trace and the guess
at a party other than the hidden one, and `β` bounds the guess of the hidden party from the
trace. -/
theorem tape_commit_guess_le {β : ℝ≥0∞} (hdec : P.TapeDec A vfC oeC)
    (hβ : P.TapeHid M A vfC mfC oeC afC β) (xw : P.D.Y × P.D.X) (m : M)
    (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (j : Fin P.T)
    (p : Fin (P.D.K + 1)) :
    ∑' r, PMF.uniformFintype (A × P.Salt) r *
      (if P.pubOf e (P.cIdx j p) then 0 else
        Q ((P.attemptOf M xw.1 m r.2 (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
            (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)
            (afC xw.2 (P.hidOf e) r.1 (P.chalOf e))).guessView look e
              (P.cIdx j p))
          (P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
            (mfC xw.2 (P.hidOf e) r.1)
        (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p))) ≤
      2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + β := by
  by_cases hp : P.pubOf e (P.cIdx j p) = true
  · simp only [hp, ite_true, mul_zero, tsum_zero, zero_le]
  · have hk : ∀ (r : A × P.Salt) s s',
        P.keyOf M xw.1 m (fun j' p' => (s, vfC xw.2 (P.hidOf e) r.1 j' p'))
          (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p) =
        P.keyOf M xw.1 m (fun j' p' => (s', vfC xw.2 (P.hidOf e) r.1 j' p'))
          (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p) →
        s = s' := by
      intro r s s' h
      simp only [keyOf, com_cIdx, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.2.1
    have h0 := P.salt_guess_tape_le A (fun _ => Q ([], [], none))
      (fun r => P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
        (mfC xw.2 (P.hidOf e) r.1)
        (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p)) (fun _ _ => rfl) hk
    have htr : ∑' r, PMF.uniformFintype (A × P.Salt) r *
        Q (P.traceOf M xw.1 m e r.2
          (P.openOf (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
          (mfC xw.2 (P.hidOf e) r.1 (P.chalOf e)) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)))
        (P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
          (mfC xw.2 (P.hidOf e) r.1)
          (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p)) ≤
        (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + β := by
      by_cases hsel : (P.selOf e).isSome = true
      · have hc : p = P.hidOf e j := by
          simp only [pubOf, com_cIdx, hsel, Bool.true_and, decide_eq_true_eq, not_not] at hp
          simpa using hp
        subst hc
        exact le_add_left (hβ xw m Q e j)
      · refine le_add_right (P.salt_guess_tape_le A _ _ (fun r s => ?_) hk)
        have hn : P.selOf e = none := by simpa using hsel
        have hpf : ∀ i, P.pubOf e i = false := fun i => by simp [pubOf, hn]
        have hnil : List.filter (P.pubOf e) (List.finRange P.nEnt) = [] := by
          simp [List.filter_eq_nil_iff, hpf]
        simp [traceOf, hnil, hn]
    calc _ ≤ ∑' r, PMF.uniformFintype (A × P.Salt) r *
          (Q ([], [], none) (P.keyOf M xw.1 m
            (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
            (mfC xw.2 (P.hidOf e) r.1)
            (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p)) +
          Q (P.traceOf M xw.1 m e r.2
            (P.openOf (oeC xw.2 (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
            (mfC xw.2 (P.hidOf e) r.1 (P.chalOf e)) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)))
            (P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
              (mfC xw.2 (P.hidOf e) r.1)
              (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e (P.cIdx j p))) := by
          refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
          simp only [hp, Bool.false_eq_true, ite_false, Protocol.Attempt.guessView]
          rw [P.tape_attempt_trace M A vfC mfC oeC afC hdec xw m look r e]
          split_ifs
          · exact le_add_right le_rfl
          · exact le_add_left le_rfl
      _ = _ := by
          simp only [mul_add]; exact CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ ≤ _ := by
          rw [two_mul, add_assoc]; exact add_le_add h0 htr

omit [Fintype A] [Nonempty A] in
/-- The guess of the point of a challenge entry of a tape attempt reads the empty trace. -/
theorem tape_guessView_chal (hdec : P.TapeDec A vfC oeC) (xw : P.D.Y × P.D.X) (m : M)
    (look : P.Key M → Option P.Ch) (r : A × P.Salt) (e : P.Vals)
    {i : Fin P.nEnt} (hi : P.com i = none) :
    (P.attemptOf M xw.1 m r.2 (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
      (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)
      (afC xw.2 (P.hidOf e) r.1 (P.chalOf e))).guessView look e i = ([], [], none) := by
  unfold Protocol.Attempt.guessView
  by_cases hs : (P.selOf e).isSome = true
  · have hp : P.pubOf e i = true := by simp [pubOf, hs, hi]
    rw [P.attemptOf_vals]
    split_ifs with h
    · rfl
    · exact absurd (by simp [attemptOf, hp]) h
  · have hn : P.selOf e = none := by simpa using hs
    have hp : P.pubOf e = fun _ => false := funext fun i' => by simp [pubOf, hn]
    split_ifs
    · rfl
    · rw [P.tape_attempt_trace M A vfC mfC oeC afC hdec xw m look r e]
      simp [traceOf, hp, hn]

omit [DecidableEq M] [Fintype A] [Nonempty A] in
/-- For fixed tape and salts, a guess hits the point of a challenge entry of uniform values
with probability at most `1/|Dig|`. -/
theorem tape_chal_guess_le (hT : 0 < P.T) (xw : P.D.Y × P.D.X) (m : M) (q : PMF (P.Key M))
    (r : A × P.Salt) {i : Fin P.nEnt} (hi : P.com i = none) :
    ∑' e, PMF.uniformFintype P.Vals e *
      q (P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
        (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e i) ≤
      (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
  refine PMF.tsum_map_guess_le _ (fun e => P.keyOf M xw.1 m
    (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p)) (mfC xw.2 (P.hidOf e) r.1)
    (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e i) _ ?_
  intro k
  rcases k with k | ⟨y, m', C, A'⟩ | ⟨⟨y, m', C, A'⟩, chs, ms, n⟩
  · have hs : {a : P.Vals | P.keyOf M xw.1 m
        (fun j p => (r.2, vfC xw.2 (P.hidOf a) r.1 j p)) (mfC xw.2 (P.hidOf a) r.1)
        (afC xw.2 (P.hidOf a) r.1 (P.chalOf a)) a i = Sum.inl k} = ∅ := by
      ext a
      simp only [keyOf, hi, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> simp
    rw [hs]
    simp
  · refine (MeasureTheory.measure_mono fun e he => ?_).trans (P.digMat_hit_le hT C)
    simp only [Set.mem_ofPred_eq, keyOf, hi] at he ⊢
    split_ifs at he <;> grind
  · refine (MeasureTheory.measure_mono fun e he => ?_).trans (P.digMat_hit_le hT C)
    simp only [Set.mem_ofPred_eq, keyOf, hi] at he ⊢
    split_ifs at he <;> grind

/-- The class-wise key bound of a challenge class of a tape sampler: the expected number of
entries of the class whose point the guess hits is at most the number of entries over
`|Dig|`. -/
theorem tape_keyBound_chal (hdec : P.TapeDec A vfC oeC) (hT : 0 < P.T) (xw : P.D.Y × P.D.X)
    (m : M) (look : P.Key M → Option P.Ch) (Q : (P.protocol M).Trace → PMF (P.Key M))
    (c : (P.classes M).ι) (hc : c ≠ (Cls5.com : Cls5)) :
    ∑' e, PMF.uniformFintype P.Vals e *
      ∑' r, PMF.uniformFintype (A × P.Salt) r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          (if P.pubOf e i then 0 else
            Q ((P.attemptOf M xw.1 m r.2 (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
              (mfC xw.2 (P.hidOf e) r.1) (oeC xw.2 (P.hidOf e) r.1)
              (afC xw.2 (P.hidOf e) r.1 (P.chalOf e))).guessView look e i)
              (P.keyOf M xw.1 m (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
                (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e i)) ≤
      ((P.classes M).μc c : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
  have hcom : ∀ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c), P.com i = none := by
    intro i hi
    have hi' : (P.classes M).ecls i = c := by simpa using hi
    change (if (P.com i).isSome then Cls5.com else
      if i = P.i1 then Cls5.h1 else Cls5.h2) = c at hi'
    split_ifs at hi' with h1
    · exact absurd hi'.symm hc
    all_goals exact Option.not_isSome_iff_eq_none.mp h1
  calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e *
        ∑' r, PMF.uniformFintype (A × P.Salt) r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          Q ([], [], none) (P.keyOf M xw.1 m
            (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
            (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e i) := by
        gcongr with e r i hi
        rw [P.tape_guessView_chal M A vfC mfC oeC afC hdec xw m look r e (hcom i hi)]
        split_ifs <;> simp
    _ = ∑' r, PMF.uniformFintype (A × P.Salt) r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          ∑' e, PMF.uniformFintype P.Vals e *
            Q ([], [], none) (P.keyOf M xw.1 m
              (fun j p => (r.2, vfC xw.2 (P.hidOf e) r.1 j p))
              (mfC xw.2 (P.hidOf e) r.1) (afC xw.2 (P.hidOf e) r.1 (P.chalOf e)) e i) := by
        simp only [Finset.mul_sum, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun r => ?_
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        exact tsum_congr fun e => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑' r, PMF.uniformFintype (A × P.Salt) r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
        gcongr with r i hi
        exact P.tape_chal_guess_le M A vfC mfC afC hT xw m _ r (hcom i hi)
    _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rfl

/-- **The class-wise key bound of a tape sampler.** Its public entries are not charged, the
point of a hidden commitment entry carries a uniform salt, and the guess of the hidden party
from the trace hits it with probability at most `β ≤ betaView`. -/
theorem tapeSampler_keyBound {β : ℝ≥0∞} (hdec : P.TapeDec A vfC oeC)
    (hβ : P.TapeHid M A vfC mfC oeC afC β) (hβle : β ≤ P.D.betaView) (hT : 0 < P.T)
    (xw : P.D.Y × P.D.X) :
    (P.protocol M).AttKeyBoundClsAt (P.classes M) (P.tapeSampler M A vfC mfC oeC afC) xw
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
          calc _ ≤ _ • (2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + P.D.betaView) := by
                refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
                obtain ⟨⟨j, p⟩, hjp⟩ := P.com_of_ecls M (by simpa using hi)
                rw [P.com_eq_some hjp, ← tsum_fintype (L := SummationFilter.unconditional _)]
                refine le_trans ?_ ((P.tape_commit_guess_le M A vfC mfC oeC afC hdec hβ xw m look
                  Q e j p).trans (add_le_add le_rfl hβle))
                refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
                split_ifs <;> simp_all [attemptOf]
            _ ≤ _ := by
                rw [nsmul_eq_mul]
                simp only [gammaCls]
                gcongr
                exact_mod_cast P.classes_μc_com M
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | h1 =>
    simp only [attemptOf_vals]
    refine (P.tape_keyBound_chal M A vfC mfC oeC afC hdec hT xw m look Q Cls5.h1
      (by intro h; cases h)).trans ?_
    simp only [gammaCls]
    calc _ ≤ (1 : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast P.classes_μc_h1 M
      _ = _ := one_mul _
  | h2 =>
    simp only [attemptOf_vals]
    refine (P.tape_keyBound_chal M A vfC mfC oeC afC hdec hT xw m look Q Cls5.h2
      (by intro h; cases h)).trans ?_
    simp only [gammaCls]
    gcongr
    exact_mod_cast P.classes_μc_h2 M

/-- The salt, the opened data and the messages of a tape sampler have the distribution of the
simulated ones when the encoded openings and the messages of the tape do. -/
theorem tape_open_dist (w : P.D.X)
    (hD : ∀ (c : Fin P.T → Fin (P.D.K + 1)) (chs : Fin P.T → P.D.Chal),
      (PMF.uniformFintype A).map
          (fun a j => (oeC w c a chs j (c j), mfC w c a chs j, afC w c a chs j)) =
        (PMF.uniformFintype (Fin P.T → P.D.SimTape)).map
          (fun τ j => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (τ j),
            (P.D.sim (P.D.F w) (chs j) (c j) (τ j)).2)))
    (c : Fin P.T → Fin (P.D.K + 1)) (chs : Fin P.T → P.D.Chal) :
    (PMF.uniformFintype (A × P.Salt)).map
        (fun r => (r.2, P.openOf (oeC w c r.1) c chs, mfC w c r.1 chs, afC w c r.1 chs)) =
      (PMF.uniformFintype P.SimRand).map
        (fun s => (s.2, P.openOf (P.oeS (P.D.F w) s) c chs,
          P.mfS (P.D.F w) c s chs, P.afS (P.D.F w) chs c s)) := by
  let H : (Fin P.T → P.D.OpenEnc × (Fin (P.D.K + 1) → P.D.Msg) × P.D.Aux) × P.Salt →
      P.Salt × (Fin P.T → P.D.OpenEnc) × (Fin P.T → Fin (P.D.K + 1) → P.D.Msg) ×
        (Fin P.T → P.D.Aux) :=
    fun q => (q.2, fun j => (q.1 j).1, fun j => (q.1 j).2.1, fun j => (q.1 j).2.2)
  have hR : (fun r : A × P.Salt =>
      (r.2, P.openOf (oeC w c r.1) c chs, mfC w c r.1 chs, afC w c r.1 chs)) =
      H ∘ fun r => ((fun j => (oeC w c r.1 chs j (c j), mfC w c r.1 chs j, afC w c r.1 chs j)),
        r.2) := by
    funext r; rfl
  have hS : (fun s : P.SimRand => (s.2, P.openOf (P.oeS (P.D.F w) s) c chs,
      P.mfS (P.D.F w) c s chs, P.afS (P.D.F w) chs c s)) =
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
      (PMF.uniformFintype A).map
          (fun a j => (oeC w c a chs j (c j), mfC w c a chs j, afC w c a chs j)) =
        (PMF.uniformFintype (Fin P.T → P.D.SimTape)).map
          (fun τ j => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (τ j),
            (P.D.sim (P.D.F w) (chs j) (c j) (τ j)).2))) :
    (P.protocol M).AttHVZKAt (P.tapeSampler M A vfC mfC oeC afC) (P.D.F w, w) 0 := by
  intro m look g hg
  rw [add_zero]
  refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
  simp only [tapeSampler, tsum_map_mul']
  calc _ ≤ ∑' r, PMF.uniformFintype (A × P.Salt) r *
        g (P.traceOf M (P.D.F w) m e r.2
          (P.openOf (oeC w (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e))
          (mfC w (P.hidOf e) r.1 (P.chalOf e)) (afC w (P.hidOf e) r.1 (P.chalOf e))) := by
        refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
        rw [P.tape_attempt_trace M A vfC mfC oeC afC hdec (P.D.F w, w) m look r e]
        split_ifs <;> simp
    _ = ∑' s, PMF.uniformFintype P.SimRand s *
          g (P.traceOf M (P.D.F w) m e s.2
            (P.openOf (P.oeS (P.D.F w) s) (P.hidOf e) (P.chalOf e))
            (P.mfS (P.D.F w) (P.hidOf e) s (P.chalOf e))
            (P.afS (P.D.F w) (P.chalOf e) (P.hidOf e) s)) := by
        rw [tsum_mul_comp_eq_map _ (fun r : A × P.Salt =>
            (r.2, P.openOf (oeC w (P.hidOf e) r.1) (P.hidOf e) (P.chalOf e),
              mfC w (P.hidOf e) r.1 (P.chalOf e), afC w (P.hidOf e) r.1 (P.chalOf e)))
            (fun o => g (P.traceOf M (P.D.F w) m e o.1 o.2.1 o.2.2.1 o.2.2.2)),
          tsum_mul_comp_eq_map _ (fun s => (s.2,
            P.openOf (P.oeS (P.D.F w) s) (P.hidOf e) (P.chalOf e),
              P.mfS (P.D.F w) (P.hidOf e) s (P.chalOf e),
              P.afS (P.D.F w) (P.chalOf e) (P.hidOf e) s))
            (fun o => g (P.traceOf M (P.D.F w) m e o.1 o.2.1 o.2.2.1 o.2.2.2)),
          P.tape_open_dist A mfC oeC afC w hD]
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
the root, the share of a party is the expansion of its leaf, the test and the reconstruction are
those of `S.toDecomp5` on the expanded views, and the encoded opening is the co-path opening of
the tree. -/
def treeDecomp : Decomp5 where
  X := S.X
  Y := S.Y
  gen := S.gen
  F := S.F
  K := S.k + 1
  View := V.Leaf
  Chal := S.Chal
  Msg := S.Msg
  Tape := V.Root
  SimTape := V.Open × S.SimTape
  Aux := S.Aux
  views _ r j := V.leaf r j
  aux x r := S.aux x fun j => expand (V.leaf r j)
  msgs x r ch _ := S.msg x (fun j => expand (V.leaf r j)) ch
  check y a ch c o m := S.toDecomp5.check y a ch c (fun i => expand (o i)) m
  recon y a v := S.toDecomp5.recon y a fun j => expand (v j)
  sim y ch c s :=
    (fun i => V.recon c s.1 i,
      fun _ => (S.sim y ch c (fun i => expand (V.recon c s.1 i)) s.2).2,
      (S.sim y ch c (fun i => expand (V.recon c s.1 i)) s.2).1)
  OpenEnc := V.Open
  openEnc _ r c := V.openAt r c
  simOpenEnc _ _ _ s := s.1
  openDec c o i := V.recon c o i
  openDec_openEnc _ r c i := V.recon_openAt r c i
  openDec_simOpenEnc _ _ _ _ _ := rfl

/-- Correctness with a seed tree. -/
theorem treeDecomp_correct (hC : S.Correct) : (treeDecomp S V expand).Correct := by
  intro x r ch c
  simp [treeDecomp, SDecomp.toDecomp5, hC x (fun j => expand (V.leaf r j)) ch c]

/-- Soundness with a seed tree: the test and the reconstruction read the views through
`expand`. -/
theorem treeDecomp_sound {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) :
    (treeDecomp S V expand).Sound p t :=
  ⟨fun y u v h => hS.1 y u (fun j => expand (v j)) h,
    fun y u ch v m h => hS.2 y u ch (fun j => expand (v j)) m h⟩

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
party and the leaves recomputed from the opening `q.1`. -/
def idViews (c : Fin (S.k + 2)) (q : V.Open × V.Leaf × S.Share) : Fin (S.k + 2) → V.Leaf :=
  fun p => Fin.insertNth (α := fun _ => V.Leaf) c q.2.1 (V.recon c q.1) p

variable (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] (M : Type) [DecidableEq M]

/-- The ideal sampler of the signature with a seed tree: in each repetition a uniform opening,
a uniform leaf and a uniform share for the hidden party, and uniform salts. The opened leaves
are recomputed from the opening, and the auxiliary value and the message are computed from
the expanded opened leaves and the uniform share. -/
noncomputable def treeIdeal : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler :=
  (treeParams5 S V expand T Salt Dig).tapeSampler M (Fin T → V.Open × V.Leaf × S.Share)
    (fun _ c a j p => idViews (c j) (a j) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (a j)) (chs j))
    (fun _ _ a _ j _ => (a j).1)
    (fun w c a _ j => S.aux w (idShares expand (c j) (a j)))

/-- The encoded openings of the ideal sampler decode to its opened views. -/
theorem treeIdeal_dec :
    (treeParams5 S V expand T Salt Dig).TapeDec (Fin T → V.Open × V.Leaf × S.Share)
      (fun _ c a j p => idViews (c j) (a j) p) (fun _ _ a _ j _ => (a j).1) := by
  intro w c a chs j i
  exact Fin.insertNth_apply_succAbove (α := fun _ => V.Leaf) _ _ _ _

/-- Averaging over the leaf of a uniform triple: a guess that does not read the leaf hits a point
that is injective in the leaf with probability at most `1/|L|`. -/
theorem uniform_triple_guess_le {O L Sh Kt : Type} [Fintype O] [Nonempty O] [Fintype L]
    [Nonempty L] [Fintype Sh] [Nonempty Sh] (q : O × Sh → PMF Kt) (g : O → L → Sh → Kt)
    (hg : ∀ o s, Function.Injective fun l => g o l s) :
    ∑' t : O × L × Sh, PMF.uniformFintype (O × L × Sh) t *
      q (t.1, t.2.2) (g t.1 t.2.1 t.2.2) ≤ (Fintype.card L : ℝ≥0∞)⁻¹ := by
  have hL : ∀ o s, ∑ l, q (o, s) (g o l s) ≤ 1 := by
    intro o s
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    calc _ ≤ ∑' y, q (o, s) y := tsum_comp_le_tsum_of_injective (hg o s) _
      _ = 1 := PMF.tsum_coe _
  rw [tsum_fintype]
  simp only [PMF.uniformFintype_apply]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have h2 : ∑ o : O, ∑ x : L × Sh, q (o, x.2) (g o x.1 x.2) =
      ∑ o : O, ∑ s : Sh, ∑ l : L, q (o, s) (g o l s) :=
    Finset.sum_congr rfl fun o _ => Fintype.sum_prod_type_right _
  rw [h2]
  calc _ ≤ ((Fintype.card (O × L × Sh) : ℕ) : ℝ≥0∞)⁻¹ * ∑ _o : O, ∑ _s : Sh, (1 : ℝ≥0∞) := by
        gcongr with o _ s _
        exact hL o s
    _ ≤ _ := by
        simp only [Fintype.card_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp),
          ENNReal.mul_inv (by simp) (by simp)]
        have h1 : (Fintype.card O : ℝ≥0∞)⁻¹ * (Fintype.card O : ℝ≥0∞) = 1 :=
          ENNReal.inv_mul_cancel (by simp) (by simp)
        have h2 : (Fintype.card Sh : ℝ≥0∞)⁻¹ * (Fintype.card Sh : ℝ≥0∞) = 1 :=
          ENNReal.inv_mul_cancel (by simp) (by simp)
        calc _ = (Fintype.card L : ℝ≥0∞)⁻¹ * ((Fintype.card O : ℝ≥0∞)⁻¹ * (Fintype.card O : ℝ≥0∞))
              * ((Fintype.card Sh : ℝ≥0∞)⁻¹ * (Fintype.card Sh : ℝ≥0∞)) := by ring
          _ ≤ _ := by rw [h1, h2]; simp

/-- Averaging over the leaf of one repetition of a uniform tape: a guess that does not read the
leaves hits a point that determines the leaf of the repetition `j` with probability at most
`1/|L|`. -/
theorem uniform_pi_leaf_guess_le {T : ℕ} {O L Sh Kt : Type} [Fintype O] [Nonempty O]
    [Fintype L] [Nonempty L] [Fintype Sh] [Nonempty Sh] (j : Fin T)
    (q : (Fin T → O × L × Sh) → PMF Kt) (k : (Fin T → O × L × Sh) → Kt)
    (hq : ∀ a l, q (Function.update a j ((a j).1, l, (a j).2.2)) = q a)
    (hk : ∀ a l l', k (Function.update a j ((a j).1, l, (a j).2.2)) =
      k (Function.update a j ((a j).1, l', (a j).2.2)) → l = l') :
    ∑' a, PMF.uniformFintype (Fin T → O × L × Sh) a * q a (k a) ≤ (Fintype.card L : ℝ≥0∞)⁻¹ := by
  obtain ⟨l0⟩ := (inferInstance : Nonempty L)
  conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update j]
  rw [PMF.tsum_bind_mul]
  calc _ ≤ ∑' f, PMF.uniformFintype (Fin T → O × L × Sh) f * (Fintype.card L : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun f => mul_le_mul' le_rfl ?_
        rw [← PMF.tsum_mul_comp_eq_map]
        have hq' : ∀ t : O × L × Sh, q (Function.update f j t) =
            q (Function.update f j (t.1, l0, t.2.2)) := by
          intro t
          have := hq (Function.update f j (t.1, l0, t.2.2)) t.2.1
          simpa using this
        have hk' : ∀ (o : O) (s : Sh) (l l' : L),
            k (Function.update f j (o, l, s)) = k (Function.update f j (o, l', s)) → l = l' := by
          intro o s l l' h
          exact hk (Function.update f j (o, l0, s)) l l' (by simpa using h)
        simp only [hq']
        exact uniform_triple_guess_le (fun z => q (Function.update f j (z.1, l0, z.2)))
          (fun o l s => k (Function.update f j (o, l, s))) fun o s l l' h => hk' o s l l' h
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The trace of the ideal sampler reads the opening and the share of each repetition, not its
leaf. -/
theorem treeIdeal_traceOf_congr (xw : S.Y × S.X) (m : M)
    (e : (treeParams5 S V expand T Salt Dig).Vals) (σ : Salt)
    (a a' : Fin T → V.Open × V.Leaf × S.Share)
    (h : ∀ j, (a j).1 = (a' j).1 ∧ (a j).2.2 = (a' j).2.2) :
    (treeParams5 S V expand T Salt Dig).traceOf M xw.1 m e σ
        ((treeParams5 S V expand T Salt Dig).openOf (fun _ j _ => (a j).1)
          ((treeParams5 S V expand T Salt Dig).hidOf e)
          ((treeParams5 S V expand T Salt Dig).chalOf e))
        (fun j _ => S.msg xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
          (a j)) ((treeParams5 S V expand T Salt Dig).chalOf e j))
        (fun j => S.aux xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
          (a j))) =
      (treeParams5 S V expand T Salt Dig).traceOf M xw.1 m e σ
        ((treeParams5 S V expand T Salt Dig).openOf (fun _ j _ => (a' j).1)
          ((treeParams5 S V expand T Salt Dig).hidOf e)
          ((treeParams5 S V expand T Salt Dig).chalOf e))
        (fun j _ => S.msg xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
          (a' j)) ((treeParams5 S V expand T Salt Dig).chalOf e j))
        (fun j => S.aux xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
          (a' j))) := by
  have hs : ∀ j, idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j) (a j) =
      idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j) (a' j) := by
    intro j
    unfold idShares
    grind
  unfold Params5.traceOf Params5.openOf
  have h1 : ∀ j : Fin (treeParams5 S V expand T Salt Dig).T, (a j).1 = (a' j).1 :=
    fun j => (h j).1
  simp only [hs, h1]

/-- The guess of the hidden leaf of a repetition of the ideal sampler from its trace hits it
with probability at most `1/|Leaf|`: the trace does not read the leaves. -/
theorem treeIdeal_hid :
    (treeParams5 S V expand T Salt Dig).TapeHid M (Fin T → V.Open × V.Leaf × S.Share)
      (fun _ c a j p => idViews (c j) (a j) p)
      (fun w c a chs j _ => S.msg w (idShares expand (c j) (a j)) (chs j))
      (fun _ _ a _ j _ => (a j).1) (fun w c a _ j => S.aux w (idShares expand (c j) (a j)))
      (Fintype.card V.Leaf : ℝ≥0∞)⁻¹ := by
  intro xw m Q e j
  rw [PMF.uniform_prod_eq_bind, PMF.tsum_bind_mul]
  simp_rw [← PMF.tsum_mul_comp_eq_map]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc _ ≤ ∑' b, PMF.uniformFintype (treeParams5 S V expand T Salt Dig).Salt b *
        (Fintype.card V.Leaf : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun b => ?_
        simp_rw [mul_left_comm (PMF.uniformFintype (Fin T → V.Open × V.Leaf × S.Share) _)]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul' le_rfl ?_
        refine uniform_pi_leaf_guess_le (O := V.Open) (L := V.Leaf) (Sh := S.Share) j
          (fun a => Q ((treeParams5 S V expand T Salt Dig).traceOf M xw.1 m e b
            ((treeParams5 S V expand T Salt Dig).openOf (fun _ j _ => (a j).1)
              ((treeParams5 S V expand T Salt Dig).hidOf e)
              ((treeParams5 S V expand T Salt Dig).chalOf e))
            (fun j _ => S.msg xw.2 (idShares expand
              ((treeParams5 S V expand T Salt Dig).hidOf e j) (a j))
              ((treeParams5 S V expand T Salt Dig).chalOf e j))
            (fun j => S.aux xw.2 (idShares expand
              ((treeParams5 S V expand T Salt Dig).hidOf e j) (a j)))))
          (fun a => (treeParams5 S V expand T Salt Dig).keyOf M xw.1 m
            (fun j p => (b, idViews ((treeParams5 S V expand T Salt Dig).hidOf e j) (a j) p))
            (fun chs j _ => S.msg xw.2 (idShares expand
              ((treeParams5 S V expand T Salt Dig).hidOf e j) (a j)) (chs j))
            (fun j => S.aux xw.2 (idShares expand
              ((treeParams5 S V expand T Salt Dig).hidOf e j) (a j))) e
            ((treeParams5 S V expand T Salt Dig).cIdx j
              ((treeParams5 S V expand T Salt Dig).hidOf e j)))
          ?_ ?_
        · intro a l
          refine congrArg Q (treeIdeal_traceOf_congr S V expand T Salt Dig M xw m e b _ a ?_)
          intro j'
          by_cases hj : j' = j
          · subst hj; grind
          · grind
        · intro a l l' h
          simp only [Params5.keyOf, Params5.com_cIdx, idViews, Function.update_self,
            Sum.inl.injEq, Prod.mk.injEq, true_and] at h
          grind only [Fin.insertNth_apply_same]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- One repetition of the ideal sampler is perfectly simulated when the share-level
decomposition is private conditionally on the opened shares. -/
theorem idRep_dist (hP : S.Private) (x : S.X) (c : Fin (S.k + 2)) (ch : S.Chal) :
    (PMF.uniformFintype (V.Open × V.Leaf × S.Share)).map (fun q =>
        (q.1, fun _ : Fin (S.k + 2) => S.msg x (idShares expand c q) ch,
          S.aux x (idShares expand c q))) =
      (PMF.uniformFintype (V.Open × S.SimTape)).map (fun s =>
        ((treeDecomp S V expand).simOpenEnc (S.F x) ch c s,
          ((treeDecomp S V expand).sim (S.F x) ch c s).2)) := by
  let Φ : V.Open → S.Aux × S.Msg → V.Open × (Fin (S.k + 2) → S.Msg) × S.Aux :=
    fun o X => (o, fun _ => X.2, X.1)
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
  refine (treeParams5 S V expand T Salt Dig).tapeSampler_hvzk M _ _ _ _ _ w
    (treeIdeal_dec S V expand T Salt Dig) fun c chs => ?_
  classical
  exact map_uniform_pi_congr _ _ fun j => idRep_dist S V expand hP w (c j) (chs j)

/-- The hidden-leaf guessing bound of the seed-tree decomposition is at least `1/|Leaf|`: the
uniform guess on the leaves, independent of the opening, hits the view of the hidden party with
probability `1/|Leaf|`. -/
theorem treeDecomp_card_leaf_inv_le_betaView :
    (Fintype.card V.Leaf : ℝ≥0∞)⁻¹ ≤ (treeDecomp S V expand).betaView := by
  obtain ⟨x⟩ := (treeDecomp S V expand).neX
  obtain ⟨ch⟩ := (treeDecomp S V expand).neChal
  refine le_trans ?_ (le_iSup_of_le x (le_iSup_of_le 0 (le_iSup_of_le ch
    (le_iSup_of_le (fun _ => PMF.uniformFintype V.Leaf) le_rfl))))
  have key : ∀ f : V.Root → V.Leaf,
      ∑' t, PMF.uniformFintype V.Root t * PMF.uniformFintype V.Leaf (f t) =
        (Fintype.card V.Leaf : ℝ≥0∞)⁻¹ := by
    intro f
    simp_rw [fun t => PMF.uniformFintype_apply (f t)]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact (key fun t => V.leaf t 0).ge

/-- **EUF-CMA of the signature with a seed tree.** For a sound and conditionally private
share-level decomposition, the EUF-CMA advantage is at most the relation advantage of the inverter, the statistical terms, the
programmed-key terms of the signer, and the sum over the signing queries of the advantages of
the hybrid distinguishers between the signer with the tree and the ideal sampler. -/
theorem tree_eufcma_le {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) (hP : S.Private)
    (ht : 0 < t) (hT : 0 < T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ T) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((treeParams5 S V expand T Salt Dig).protocol M).relAdvantage (fun y w => S.F w = y)
        ((treeParams5 S V expand T Salt Dig).inverter M τ A) +
      ((treeParams5 S V expand T Salt Dig).statTerm p t τ qH qS +
        (treeParams5 S V expand T Salt Dig).keyTermProg qH qS) +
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
    (fun xw _ => Params5.tapeSampler_classes _ M _ _ _ _ _ xw)
    (fun xw _ => Params5.tapeSampler_keyBound _ M _ _ _ _ _
      (treeIdeal_dec S V expand T Salt Dig) (treeIdeal_hid S V expand T Salt Dig M)
        (treeDecomp_card_leaf_inv_le_betaView S V expand) hT xw)
    A

end Tree

end CatCrypt.Crypto.FiatShamirROM.MPCitH
