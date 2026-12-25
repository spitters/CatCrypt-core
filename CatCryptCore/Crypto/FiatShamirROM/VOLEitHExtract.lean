/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHProtocol
public import CatCryptCore.Crypto.FiatShamirROM.StraightLineCls

/-!
# Extraction for the seven-round VOLE-in-the-head signature

The bad challenges of the seven-round signature `Params7.protocol`, their bounds, the
and the extraction step.

* `VoleLayer.Slopes`: a slope decomposition of a VOLE layer, in which the verifier's vector at
  the hidden leaves is a base vector plus the slopes over `F` of the small VOLEs at the
  coordinates of the hidden leaves.
* `BadHash`: two distinct slopes have the same consistency hash at the first challenge; its
  probability is at most `τ²·εH`.
* `BadPass`: the slopes disagree and the consistency check passes at the hidden leaves; for a
  good first challenge at most `nPass` hidden leaves are bad.
* `BadC`: the witness read from the slope of the line fails a constraint and the batching
  coefficients of the second challenge cancel the failure.
* `BadD`: the constraint check passes at the element `Δ` of the third challenge although the
  batched value of the constraints at the witness is nonzero; at most `d` elements are bad.
* `sound_alg`: a passing constraint check on a line with slope over `F`, at good challenges,
  gives a preimage for an arithmetically sound relation.

## Main definitions

* `VoleLayer.Slopes` — slope decompositions of VOLE layers
* `Params7.BadHash`, `Params7.BadPass`, `Params7.BadC`, `Params7.BadD` — the bad challenges
* `Params7.badDPoly` — the constraint check on a line as a polynomial in `Δ`

## Main statements

* `Params7.badHash_le`, `Params7.badPass_prob_le`, `Params7.badC_le`, `Params7.badD_card_le` —
  the challenge bounds
* `Params7.sound_alg` — the extraction step

## References

* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FiatShamirROM.MPCitH (PolyRel AboVC)
open scoped ENNReal Matrix

/-! ## Slope decompositions of VOLE layers -/

/-- The embedding of vectors over `F` into `K` is injective. -/
theorem baumEmb_injective {F K : Type} [Field F] [Field K] [Algebra F K] (N : ℕ) :
    Function.Injective (baumEmb (F := F) (K := K) N) := fun w w' h =>
  funext fun k => (algebraMap F K).injective (by simpa [baumEmb] using congrFun h k)

namespace VoleLayer

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n nm : ℕ}

/-- A slope decomposition of a VOLE layer: for all leaf strings `r` and corrections `c`, the
verifier's vector at the hidden leaves `i` is `base r c + ∑ j, g j (i j) • slope j r c`, with
the slope `slope j r c` of the small VOLE `j` over `F`, the element `delta i` the sum of the
injective coordinates `g j (i j)`, and the witness rows of an embedded vector over `F`. -/
structure Slopes (L : VoleLayer F K n nm) : Type where
  /-- The coordinate of the hidden leaf of the small VOLE `j`. -/
  g : (j : Fin L.τ) → L.X j → K
  /-- The coordinates of distinct leaves are distinct. -/
  g_inj : ∀ j, Function.Injective (g j)
  /-- The element of the hidden leaves is the sum of their coordinates. -/
  delta_eq : ∀ i, L.delta i = ∑ j, g j (i j)
  /-- The base vector. -/
  base : ((j : Fin L.τ) → L.X j → L.Str) → L.Corr → Fin L.N → K
  /-- The slope of the small VOLE `j`. -/
  slope : Fin L.τ → ((j : Fin L.τ) → L.X j → L.Str) → L.Corr → Fin L.N → F
  /-- The verifier's vector is the base vector plus the slopes at the coordinates. -/
  outQ_eq : ∀ i r c, L.outQ i r c = base r c + ∑ j, g j (i j) • baumEmb (K := K) _ (slope j r c)
  /-- The witness rows of a vector over `F`. -/
  projW : (Fin L.N → F) → Fin n → F
  /-- The witness rows of an embedded vector are the embedded witness rows. -/
  proj_emb : ∀ w l, L.proj (baumEmb (K := K) _ w) (Fin.castAdd nm l) = algebraMap F K (projW w l)

end VoleLayer

namespace Params7

variable {F K : Type} [Field F] [Field K] [Algebra F K] (P : Params7 F K)

/-! ## The bad challenges -/

variable (S : P.L.Slopes)

/-- The slopes of the small VOLEs at the leaf strings `r` and the corrections `c` agree. -/
def Consistent (r : P.Leaves) (c : P.L.Corr) : Prop :=
  ∀ j j', S.slope j r c = S.slope j' r c

/-- The bad first challenge: two distinct slopes have the same consistency hash. -/
def BadHash (r : P.Leaves) (c : P.L.Corr) (c1 : P.C1) : Prop :=
  ∃ j j', S.slope j r c ≠ S.slope j' r c ∧
    P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j r c) =
      P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j' r c)

/-- The slope of the first small VOLE, and `0` when there is none. -/
def slopeU (r : P.Leaves) (c : P.L.Corr) : Fin P.L.N → F :=
  if h : 0 < P.L.τ then S.slope ⟨0, h⟩ r c else 0

/-- The bad hidden leaves of an inconsistent claim: the slopes disagree and the consistency
check accepts the claim `(uH, D)` at the hidden leaves `i`. -/
def BadPass (r : P.Leaves) (c : P.L.Corr) (c1 : P.C1) (uH D : Fin P.kc → K)
    (i : Hid P.L.X) : Prop :=
  ¬ P.Consistent S r c ∧ P.voleOK c1 (P.L.outQ i r c) uH D (P.L.delta i)

/-- The largest quotient `|Hid| / |X j|`: the number of hidden leaves with one coordinate
fixed. -/
noncomputable def nPass : ℕ :=
  Finset.univ.sup fun j : Fin P.L.τ => Fintype.card (Hid P.L.X) / Fintype.card (P.L.X j)

/-- At consistent slopes the verifier's vectors lie on the line with slope `slopeU`. -/
theorem outQ_of_consistent {r : P.Leaves} {c : P.L.Corr} (h : P.Consistent S r c)
    (i : Hid P.L.X) :
    P.L.outQ i r c = S.base r c + P.L.delta i • baumEmb (K := K) _ (P.slopeU S r c) := by
  have hj : ∀ j, S.slope j r c = P.slopeU S r c := by
    intro j
    unfold slopeU
    simp only [j.pos, ↓reduceDIte]
    exact h j _
  rw [S.outQ_eq, S.delta_eq, Finset.sum_smul]
  simp only [hj]

/-- The consistency check at the hidden leaves `i` in terms of the hashed slopes. -/
theorem voleOK_outQ_iff {r : P.Leaves} {c : P.L.Corr} {c1 : P.C1} {uH D : Fin P.kc → K}
    {i : Hid P.L.X} :
    P.voleOK c1 (P.L.outQ i r c) uH D (P.L.delta i) ↔
      P.hash c1 *ᵥ S.base r c + ∑ j, S.g j (i j) •
        (P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j r c) - uH) = D := by
  rw [voleOK, S.outQ_eq, S.delta_eq, Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_smul]
  simp only [Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib]
  grind

/-- For a good first challenge and inconsistent slopes, accepted hidden leaves that agree off
one coordinate `j₀` are equal. -/
theorem badPass_unique {r : P.Leaves} {c : P.L.Corr} {c1 : P.C1} {uH D : Fin P.kc → K}
    (hb : ¬ P.BadHash S r c c1) (hc : ¬ P.Consistent S r c) :
    ∃ j₀, ∀ i i', P.BadPass S r c c1 uH D i → P.BadPass S r c c1 uH D i' →
      (∀ j, j ≠ j₀ → i j = i' j) → i = i' := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j₀ r c) - uH ≠ 0 := by
    obtain ⟨j₁, j₂, h12⟩ : ∃ j₁ j₂, S.slope j₁ r c ≠ S.slope j₂ r c := by
      simpa [Consistent] using hc
    have hH : P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j₁ r c) ≠
        P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j₂ r c) := fun h => hb ⟨j₁, j₂, h12, h⟩
    by_cases h1 : P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j₁ r c) = uH
    · exact ⟨j₂, sub_ne_zero.mpr fun h => hH (h1.trans h.symm)⟩
    · exact ⟨j₁, sub_ne_zero.mpr h1⟩
  refine ⟨j₀, fun i i' hi hi' hii' => ?_⟩
  have hg : i j₀ = i' j₀ := by
    have e12 := ((P.voleOK_outQ_iff S).mp hi.2).trans ((P.voleOK_outQ_iff S).mp hi'.2).symm
    rw [add_right_inj] at e12
    have hsum : ∑ j, (S.g j (i j) - S.g j (i' j)) •
        (P.hash c1 *ᵥ baumEmb (K := K) _ (S.slope j r c) - uH) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, e12, sub_self]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hii' j hj, sub_self, zero_smul])
      (by simp), smul_eq_zero] at hsum
    exact S.g_inj j₀ (sub_eq_zero.mp (hsum.resolve_right hj₀))
  funext j
  by_cases hj : j = j₀
  · subst hj
    exact hg
  · exact hii' j hj

/-- For a good first challenge, at most `nPass` hidden leaves are bad. -/
theorem badPass_card_le {r : P.Leaves} {c : P.L.Corr} {c1 : P.C1} {uH D : Fin P.kc → K}
    (hb : ¬ P.BadHash S r c c1) (T : Finset (Hid P.L.X))
    (hT : ∀ i ∈ T, P.BadPass S r c c1 uH D i) : T.card ≤ P.nPass := by
  classical
  rcases T.eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
  · simp [h0]
  obtain ⟨j₀, hu⟩ := P.badPass_unique S hb (hT i₀ hi₀).1 (uH := uH) (D := D)
  have hinj : Set.InjOn (fun p : Hid P.L.X × P.L.X j₀ => Function.update p.1 j₀ p.2)
      ↑(T ×ˢ (Finset.univ : Finset (P.L.X j₀))) := by
    rintro ⟨i, x⟩ hix ⟨i', x'⟩ hix' h
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe,
      Set.mem_univ, and_true] at hix hix'
    have hx : x = x' := by simpa using congrFun h j₀
    subst hx
    have hii : i = i' := hu i i' (hT i hix) (hT i' hix') fun j hj => by
      simpa [Function.update_of_ne hj] using congrFun h j
    rw [hii]
  have hle : T.card * Fintype.card (P.L.X j₀) ≤ Fintype.card (Hid P.L.X) := by
    have := Finset.card_le_card_of_injOn _ (fun p _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    simpa [Finset.card_product] using this
  calc T.card ≤ Fintype.card (Hid P.L.X) / Fintype.card (P.L.X j₀) :=
        (Nat.le_div_iff_mul_le Fintype.card_pos).mpr hle
    _ ≤ P.nPass := Finset.le_sup (f := fun j : Fin P.L.τ =>
        Fintype.card (Hid P.L.X) / Fintype.card (P.L.X j)) (Finset.mem_univ j₀)

/-- The bad first challenge has probability at most `τ²·εH` for an `εH`-almost universal
consistency hash. -/
theorem badHash_le {εH : ℝ≥0∞}
    (hH : ∀ z : Fin P.L.N → K, z ≠ 0 →
      (PMF.uniformFintype P.C1).toOuterMeasure {c1 | P.hash c1 *ᵥ z = 0} ≤ εH)
    (r : P.Leaves) (c : P.L.Corr) :
    (PMF.uniformFintype P.C1).toOuterMeasure {c1 | P.BadHash S r c c1} ≤
      ((P.L.τ * P.L.τ : ℕ) : ℝ≥0∞) * εH := by
  classical
  let E : Fin P.L.τ × Fin P.L.τ → Set P.C1 := fun p => {c1 | S.slope p.1 r c ≠ S.slope p.2 r c ∧
    P.hash c1 *ᵥ (baumEmb (K := K) _ (S.slope p.1 r c) - baumEmb (K := K) _ (S.slope p.2 r c)) = 0}
  have hsub : {c1 | P.BadHash S r c c1} ⊆ ⋃ p, E p := by
    rintro c1 ⟨j, j', hne, heq⟩
    exact Set.mem_iUnion.mpr ⟨(j, j'), hne, by rw [Matrix.mulVec_sub, heq, sub_self]⟩
  have hp : ∀ p, (PMF.uniformFintype P.C1).toOuterMeasure (E p) ≤ εH := by
    intro p
    by_cases hne : S.slope p.1 r c = S.slope p.2 r c
    · simp [E, hne]
    · refine (MeasureTheory.measure_mono (t := {c1 | P.hash c1 *ᵥ (baumEmb (K := K) _
        (S.slope p.1 r c) - baumEmb (K := K) _ (S.slope p.2 r c)) = 0})
        fun c1 (hc : c1 ∈ E p) => hc.2).trans (hH _ ?_)
      exact sub_ne_zero.mpr fun h => hne (baumEmb_injective _ h)
  calc _ ≤ (PMF.uniformFintype P.C1).toOuterMeasure (⋃ p, E p) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ p, (PMF.uniformFintype P.C1).toOuterMeasure (E p) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin P.L.τ × Fin P.L.τ, εH := Finset.sum_le_sum fun p _ => hp p
    _ = _ := by simp [Finset.card_univ]

/-- For a good first challenge, a uniform third challenge passes `acc` at bad hidden leaves
with probability at most `nPass·εΔ`. -/
theorem badPass_prob_le {εΔ : ℝ≥0∞}
    (hΔ : ∀ δ : K, (PMF.uniformFintype P.C3).toOuterMeasure
      {c3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ} ≤ εΔ)
    {r : P.Leaves} {c : P.L.Corr} {c1 : P.C1} (uH D : Fin P.kc → K)
    (hb : ¬ P.BadHash S r c c1) :
    (PMF.uniformFintype P.C3).toOuterMeasure
      {c3 | P.acc c3 = true ∧ P.BadPass S r c c1 uH D (P.decode c3)} ≤
      (P.nPass : ℝ≥0∞) * εΔ := by
  classical
  let T := Finset.univ.filter fun i => P.BadPass S r c c1 uH D i
  have hsub : {c3 | P.acc c3 = true ∧ P.BadPass S r c c1 uH D (P.decode c3)} ⊆
      ⋃ i ∈ T, {c3 : P.C3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = P.L.delta i} := by
    intro c3 hc3
    simp only [Set.mem_iUnion]
    exact ⟨_, by simpa [T] using hc3.2, hc3.1, rfl⟩
  have hcard : T.card ≤ P.nPass := P.badPass_card_le S hb T fun i hi => by simpa [T] using hi
  calc _ ≤ _ := MeasureTheory.measure_mono hsub
    _ ≤ ∑ i ∈ T, (PMF.uniformFintype P.C3).toOuterMeasure
        {c3 : P.C3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = P.L.delta i} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ T, εΔ := Finset.sum_le_sum fun i _ => hΔ _
    _ = (T.card : ℝ≥0∞) * εΔ := by simp
    _ ≤ (P.nPass : ℝ≥0∞) * εΔ := by gcongr

/-- The witness over `K` of the slope `u` of a line and the masked witness `d`. -/
def wStar (u : Fin P.L.N → K) (d : Fin P.R.n → F) : Fin P.R.n → K :=
  fun l => algebraMap F K (d l) + P.L.proj u (Fin.castAdd _ l)

/-- The bad second challenge: the witness fails a constraint and the batched value
vanishes. -/
def BadC (y : P.R.Y) (w : Fin P.R.n → K) (ch : P.R.Chal) : Prop :=
  P.R.resid y w ≠ 0 ∧ ∑ l, P.R.coef ch l * P.R.resid y w l = 0

/-- The bad element `Δ`: the constraint check passes at the point `v + Δ • u` of the line
although the batched value of the constraints at the extracted witness is nonzero. -/
def BadD (y : P.R.Y) (ch : P.R.Chal) (u v : Fin P.L.N → K) (d : Fin P.R.n → F)
    (a : Fin P.R.d → K) (Δ : K) : Prop :=
  P.qsOK y ch (v + Δ • u) d a Δ ∧ ∑ l, P.R.coef ch l * P.R.resid y (P.wStar u d) l ≠ 0

/-- The bad second challenge has probability at most the batching error. -/
theorem badC_le {p : ℝ≥0∞} (hB : P.R.BatchErr p) (y : P.R.Y) (w : Fin P.R.n → K) :
    (PMF.uniformFintype P.R.Chal).toOuterMeasure {ch | P.BadC y w ch} ≤ p := by
  by_cases hw : P.R.resid y w = 0
  · simp [BadC, hw]
  · exact (MeasureTheory.measure_mono (show {ch | P.BadC y w ch} ⊆
      {ch | ∑ l, P.R.coef ch l * P.R.resid y w l = 0} from fun ch hc => hc.2)).trans (hB _ hw)

/-- The term `(v_t + u_t·X)·X^t` of the mask row `t` of a line `v + X • u`. -/
noncomputable def maskTerm (u v : Fin P.L.N → K) (t : Fin (P.R.d - 1)) : Polynomial K :=
  (Polynomial.C (P.L.proj v (Fin.natAdd _ t)) +
    Polynomial.C (P.L.proj u (Fin.natAdd _ t)) * Polynomial.X) * Polynomial.X ^ (t : ℕ)

/-- A mask term has degree below `d`. -/
theorem natDegree_maskTerm_lt (u v : Fin P.L.N → K) (t : Fin (P.R.d - 1)) :
    (P.maskTerm u v t).natDegree < P.R.d := by
  have h1 : (Polynomial.C (P.L.proj v (Fin.natAdd _ t)) +
      Polynomial.C (P.L.proj u (Fin.natAdd _ t)) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]; exact Polynomial.natDegree_linear_le
  have h2 := Polynomial.natDegree_X_pow_le (R := K) (t : ℕ)
  have h3 := t.isLt
  have h4 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.L.proj v (Fin.natAdd _ t)) +
      Polynomial.C (P.L.proj u (Fin.natAdd _ t)) * Polynomial.X) (q := Polynomial.X ^ (t : ℕ))
  unfold maskTerm
  omega

/-- The mask polynomial `∑_t (v_t + u_t·X)·X^t` of the mask rows of a line `v + X • u`. -/
noncomputable def maskPolyUV (u v : Fin P.L.N → K) : Polynomial K :=
  ∑ t : Fin (P.R.d - 1), P.maskTerm u v t

/-- The message polynomial `∑_t a_t·X^t`. -/
noncomputable def msgPoly (a : Fin P.R.d → K) : Polynomial K :=
  ∑ t : Fin P.R.d, Polynomial.C (a t) * Polynomial.X ^ (t : ℕ)

/-- The difference of the two sides of the constraint check on the line `v + X • u`, as a
polynomial in `X`. -/
noncomputable def badDPoly (y : P.R.Y) (ch : P.R.Chal) (u v : Fin P.L.N → K)
    (d : Fin P.R.n → F) (a : Fin P.R.d → K) : Polynomial K :=
  P.R.checkPoly y ch (P.wStar u d) (fun l => P.L.proj v (Fin.castAdd _ l)) +
    P.maskPolyUV u v - P.msgPoly a

/-- The coefficient of degree `d` of the mask polynomial is zero. -/
theorem coeff_maskPolyUV (u v : Fin P.L.N → K) : (P.maskPolyUV u v).coeff P.R.d = 0 := by
  rw [maskPolyUV, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun t _ =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (P.natDegree_maskTerm_lt u v t)

/-- The coefficient of degree `d` of the message polynomial is zero. -/
theorem coeff_msgPoly (a : Fin P.R.d → K) : (P.msgPoly a).coeff P.R.d = 0 := by
  rw [msgPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  have := t.isLt
  split_ifs with h
  · omega
  · rfl

/-- The difference polynomial has degree at most `d`. -/
theorem natDegree_badDPoly_le (y : P.R.Y) (ch : P.R.Chal) (u v : Fin P.L.N → K)
    (d : Fin P.R.n → F) (a : Fin P.R.d → K) : (P.badDPoly y ch u v d a).natDegree ≤ P.R.d := by
  have h1 := P.R.natDegree_checkPoly_le y ch (P.wStar u d) (fun l => P.L.proj v (Fin.castAdd _ l))
  have h2 : (P.maskPolyUV u v).natDegree ≤ P.R.d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => (P.natDegree_maskTerm_lt u v t).le
  have h3 : (P.msgPoly a).natDegree ≤ P.R.d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans t.isLt.le
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) h3)

/-- The constraint check on the line at `Δ` is a root of the difference polynomial. -/
theorem eval_badDPoly_of_qsOK {y : P.R.Y} {ch : P.R.Chal} {u v : Fin P.L.N → K}
    {d : Fin P.R.n → F} {a : Fin P.R.d → K} {Δ : K} (h : P.qsOK y ch (v + Δ • u) d a Δ) :
    (P.badDPoly y ch u v d a).eval Δ = 0 := by
  have hkey : P.keyW (v + Δ • u) d Δ =
      fun l => P.wStar u d l * Δ + P.L.proj v (Fin.castAdd _ l) := by
    funext l
    simp only [keyW, wStar, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmask : (P.maskPolyUV u v).eval Δ =
      ∑ t : Fin (P.R.d - 1), P.L.proj (v + Δ • u) (Fin.natAdd _ t) * Δ ^ (t : ℕ) := by
    simp only [maskPolyUV, maskTerm, Polynomial.eval_finsetSum, map_add, map_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hmsg : (P.msgPoly a).eval Δ = ∑ t, a t * Δ ^ (t : ℕ) := by
    simp [msgPoly, Polynomial.eval_finsetSum]
  unfold qsOK qsRhs at h
  rw [badDPoly, Polynomial.eval_sub, Polynomial.eval_add, P.R.eval_checkPoly, hmask, hmsg, h, hkey]
  ring

/-- At most `d` elements `Δ` are bad for a line, a masked witness and a message. -/
theorem badD_card_le (y : P.R.Y) (ch : P.R.Chal) (u v : Fin P.L.N → K) (d : Fin P.R.n → F)
    (a : Fin P.R.d → K) (S : Finset K) (hS : ∀ Δ ∈ S, P.BadD y ch u v d a Δ) :
    S.card ≤ P.R.d := by
  classical
  by_cases hS0 : S = ∅
  · simp [hS0]
  obtain ⟨Δ₀, hΔ₀⟩ := Finset.ne_empty_iff_nonempty.mp hS0
  have htop : (P.badDPoly y ch u v d a).coeff P.R.d ≠ 0 := by
    rw [badDPoly, Polynomial.coeff_sub, Polynomial.coeff_add, P.R.coeff_checkPoly,
      P.coeff_maskPolyUV, P.coeff_msgPoly, add_zero, sub_zero]
    exact (hS Δ₀ hΔ₀).2
  have hne : P.badDPoly y ch u v d a ≠ 0 := fun h => htop (by simp [h])
  have hsub : S ⊆ (P.badDPoly y ch u v d a).roots.toFinset := fun Δ hΔ => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact P.eval_badDPoly_of_qsOK (hS Δ hΔ).1
  calc S.card ≤ (P.badDPoly y ch u v d a).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (P.badDPoly y ch u v d a).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P.badDPoly y ch u v d a).natDegree := Polynomial.card_roots' _
    _ ≤ P.R.d := P.natDegree_badDPoly_le y ch u v d a

/-- The witness of an embedded slope is the embedding of the masked witness plus its witness
rows. -/
theorem wStar_baumEmb (w : Fin P.L.N → F) (d : Fin P.R.n → F) :
    P.wStar (baumEmb (K := K) _ w) d = fun l => algebraMap F K (d l + S.projW w l) := by
  funext l
  simp [wStar, S.proj_emb, map_add]

/-- **The extraction step.** For an arithmetically sound relation, a constraint check that
passes at a point of a line whose slope is embedded from `F`, at a second challenge and an
element that are not bad, gives the masked witness plus the witness rows of the slope as a
witness over `F` that decodes to a preimage. -/
theorem sound_alg (hA : P.R.ArithSound) {y : P.R.Y} {ch : P.R.Chal}
    {w : Fin P.L.N → F} {v : Fin P.L.N → K} {d : Fin P.R.n → F} {a : Fin P.R.d → K} {Δ : K}
    (hC : ¬ P.BadC y (P.wStar (baumEmb (K := K) _ w) d) ch)
    (hD : ¬ P.BadD y ch (baumEmb (K := K) _ w) v d a Δ)
    (hq : P.qsOK y ch (v + Δ • baumEmb (K := K) _ w) d a Δ) :
    P.R.stmt (P.R.dec y (d + S.projW w)) = y := by
  have h1 : ∑ l, P.R.coef ch l * P.R.resid y (P.wStar (baumEmb (K := K) _ w) d) l = 0 := by
    grind [BadD]
  have h2 : P.R.resid y (P.wStar (baumEmb (K := K) _ w) d) = 0 := by
    grind [BadC]
  have h3 : P.R.resid y (fun l => algebraMap F K ((d + S.projW w) l)) = 0 := by
    simpa [P.wStar_baumEmb S] using h2
  exact hA y _ h3

end Params7

section BaumSlopes

variable {F G K : Type} [Field F] [Field G] [Field K] [Algebra F K] [Algebra G K]
  [Fintype F] [DecidableEq F] {t : ℕ} (X : Fin (t + 1) → Type) [∀ j, Fintype (X j)]
  [∀ j, DecidableEq (X j)] [∀ j, Nonempty (X j)]
  (e : ∀ j, X j → G) (b : Fin (t + 1) → K) (n nm lam p : ℕ) (β : Fin lam → K)

omit [Fintype F] [DecidableEq F] [∀ j, Nonempty (X j)] in
/-- The term of the small VOLE `j` of the verifier's vector of the layer of Baum et al. is its
base term plus the slope `u_j + c_j` at the coordinate `e j (i j) • b j`. -/
theorem baumQ_term_slope (i : Hid X) (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F)
    (c : Fin (t + 1) → Fin (baumN n nm lam p) → F) (j : Fin (t + 1)) :
    b j • (∑ x ∈ Finset.univ.erase (i j),
      (baumPos (K := K) X e j (i j) - baumPos (K := K) X e j x) • baumEmb (K := K) _ (r j x) +
        baumPos (K := K) X e j (i j) • baumEmb (K := K) _ (c j)) =
      -(b j • ∑ x, baumPos (K := K) X e j x • baumEmb (K := K) _ (r j x)) +
        (algebraMap G K (e j (i j)) * b j) •
          baumEmb (K := K) _ (baumU X n nm lam p r j + c j) := by
  have h0 : ∑ x ∈ Finset.univ.erase (i j),
      (baumPos (K := K) X e j (i j) - baumPos (K := K) X e j x) • baumEmb (K := K) _ (r j x) =
      ∑ x, (baumPos (K := K) X e j (i j) - baumPos (K := K) X e j x) •
        baumEmb (K := K) _ (r j x) :=
    Finset.sum_erase _ (by simp)
  have h1 : baumEmb (K := K) _ (baumU X n nm lam p r j) =
      ∑ x, baumEmb (K := K) _ (r j x) := by
    simp only [baumU, map_sum]
  rw [h0]
  simp only [sub_smul, Finset.sum_sub_distrib, map_add, smul_add, h1, ← Finset.smul_sum,
    mul_smul, baumPos]
  module

omit [Fintype F] [DecidableEq F] [∀ j, Nonempty (X j)] in
/-- The witness rows of an embedded vector are the embedded witness rows. -/
theorem baumProj_emb (w : Fin (baumN n nm lam p) → F) (l : Fin n) :
    baumProj n nm lam p β (baumEmb (K := K) _ w) (Fin.castAdd nm l) =
      algebraMap F K (w (Fin.castAdd p (Fin.castAdd _ l))) := by
  unfold baumProj
  rw [LinearMap.pi_apply, Fin.addCases_left]
  simp [baumEmb]

omit [Fintype F] [DecidableEq F] [∀ j, Nonempty (X j)] in
/-- The verifier's vector of the layer of Baum et al. is the base vector plus the slopes at the
coordinates `e j (i j) • b j`. -/
theorem baumQ_eq_slopes (i : Hid X) (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F)
    (c : Fin (t + 1) → Fin (baumN n nm lam p) → F) :
    baumQ X e b n nm lam p i r c = baumV X e b n nm lam p r +
      ∑ j, (algebraMap G K (e j (i j)) * b j) •
        baumEmb (K := K) _ (baumU X n nm lam p r j + c j) := by
  unfold baumQ baumV
  simp only [baumQ_term_slope, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- The layer of Baum et al. has a slope decomposition, with the coordinates
`e j x • b j`, the base vector `baumV` and the slopes `u_j + c_j`. -/
noncomputable def baumSlopes (he : ∀ j, Function.Injective (e j)) (hb : LinearIndependent G b) :
    (baumLayer (F := F) (K := K) X e b n nm lam p β he hb).Slopes where
  g j x := algebraMap G K (e j x) * b j
  g_inj j x y h := by
    have hbj : b j ≠ 0 := hb.ne_zero j
    exact he j ((algebraMap G K).injective (mul_right_cancel₀ hbj h))
  delta_eq i := by
    change ∑ j, e j (i j) • b j = _
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def (e j (i j)) (b j)
  base := fun r c => baumV (F := F) X e b n nm lam p r
  slope j r c := baumU X n nm lam p r j + c j
  outQ_eq i r c := by
    exact baumQ_eq_slopes X e b n nm lam p i r c
  projW w l := w (Fin.castAdd p (Fin.castAdd _ l))
  proj_emb w l := by
    exact baumProj_emb n nm lam p β w l

end BaumSlopes

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
