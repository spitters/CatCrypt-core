/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHExtract
public import CatCryptCore.Crypto.VOLEitH.KosCheck
import CatCryptCore.Crypto.FiatShamirROM.Verification
import CatCryptCore.ForMathlib.PMFUniform

/-!
# The straight-line extractor of the seven-round VOLE-in-the-head signature

The class-wise log extractor of `Params7.protocol`. The extractor reads the verifier's values
of the forgery from the tables, recovers the leaf seeds of the first-challenge point from the
commitment entries, takes the line of the slope decomposition of the recovered leaf strings
and decodes the witness `wStar` of its slope.

* `VoleBad`: the bad first challenge at a point: two distinct slopes of the recovered leaf
  strings have the same consistency hash, bounded through `badHash_le`.
* `Bad`: the bad answers by class: a recorded digest for the leaf commitments and the
  digest; a recorded or bad first challenge; a recorded or bad second challenge; a bad
  third challenge.
* `Inv`: the invariant of the reachable states without the extraction flag.
* `logExtractor`: the class-wise log extractor.

## Main definitions

* `Params7.VoleBad`, `Params7.lineT` — the bad first challenge and the line of a point
* `Params7.Bad`, `Params7.Inv`, `Params7.ext` — the extractor
* `Params7.Laws`, `Params7.epsCls`, `Params7.epsS` — the challenge laws and the bounds
* `Params7.logExtractor` — the class-wise log extractor

## Main statements

* `Params7.inv_of_reach` — the invariant of the reachable states
* `Params7.ext_sound` — a winning forgery gives a preimage
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.OracleForking
open scoped ENNReal Matrix

namespace Params7

variable {F K : Type} [Field F] [Field K] [Algebra F K] (P : Params7 F K)

/-! ## The challenge laws and the bounds -/

/-- The laws of the challenges with errors `εH`, `p` and `εΔ`: the consistency hash is
almost universal, the relation has batching error `p`, and a uniform third challenge passes
`acc` and decodes to a given element with probability at most `εΔ`. -/
structure Laws (εH p εΔ : ℝ≥0∞) : Prop where
  /-- The consistency hash is `εH`-almost universal. -/
  hash_univ : ∀ z : Fin P.L.N → K, z ≠ 0 →
    (PMF.uniformFintype P.C1).toOuterMeasure {c1 | P.hash c1 *ᵥ z = 0} ≤ εH
  /-- The batching error of the relation. -/
  batch : P.R.BatchErr p
  /-- A third challenge passes `acc` at a given element with probability at most `εΔ`. -/
  delta_pt : ∀ δ : K, (PMF.uniformFintype P.C3).toOuterMeasure
    {c3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ} ≤ εΔ

/-- The bound of a recorded digest on tables with at most `N` entries:
`(|LeafIdx| + 1)·N/|Dig|`. -/
noncomputable def epsDig (N : ℕ) : ℝ≥0∞ :=
  (((Fintype.card P.LeafIdx + 1) * N : ℕ) : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹

/-- The bad-answer bounds of the classes on tables with at most `N` entries: a recorded
digest for the leaf commitments and the digest, a recorded or bad first challenge, a recorded
or bad second challenge, and a bad element of the third challenge. -/
noncomputable def epsCls (εH p εΔ : ℝ≥0∞) (N : ℕ) : Fin 5 → ℝ≥0∞ :=
  ![P.epsDig N, P.epsDig N,
    (N : ℝ≥0∞) * (Fintype.card P.C1 : ℝ≥0∞)⁻¹ + ((P.L.τ * P.L.τ : ℕ) : ℝ≥0∞) * εH,
    (N : ℝ≥0∞) * (Fintype.card P.R.Chal : ℝ≥0∞)⁻¹ + p,
    ((P.R.d : ℝ≥0∞) + (P.nPass : ℝ≥0∞)) * εΔ]

/-- The bound of the programmed entries of one simulated attempt: a recorded digest at a leaf
commitment or the digest, a recorded first challenge and a recorded second challenge. -/
noncomputable def epsS (N : ℕ) : ℝ≥0∞ :=
  (Fintype.card P.LeafIdx : ℝ≥0∞) * P.epsDig N + P.epsDig N +
    (N : ℝ≥0∞) * (Fintype.card P.C1 : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞) * (Fintype.card P.R.Chal : ℝ≥0∞)⁻¹

/-- The third component of a uniform oracle value at a bad element has probability at most
`d·εΔ`. -/
theorem badD_prob_le {εΔ : ℝ≥0∞}
    (hΔ : ∀ δ : K, (PMF.uniformFintype P.C3).toOuterMeasure
      {c3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ} ≤ εΔ)
    (y : P.R.Y) (ch : P.R.Chal) (u v : Fin P.L.N → K) (d : Fin P.R.n → F)
    (a : Fin P.R.d → K) :
    (PMF.uniformFintype P.C3).toOuterMeasure
      {c3 | P.acc c3 = true ∧ P.BadD y ch u v d a (P.L.delta (P.decode c3))} ≤
      (P.R.d : ℝ≥0∞) * εΔ := by
  classical
  have hfin : {δ : K | P.BadD y ch u v d a δ}.Finite := by
    by_contra h
    obtain ⟨S, hSB, hcard⟩ := Set.Infinite.exists_subset_card_eq h (P.R.d + 1)
    have := P.badD_card_le y ch u v d a S (fun δ hδ => hSB hδ)
    omega
  have hsub : {c3 : P.C3 | P.acc c3 = true ∧ P.BadD y ch u v d a (P.L.delta (P.decode c3))} ⊆
      ⋃ δ ∈ hfin.toFinset, {c3 : P.C3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ} := by
    intro c3 hc3
    simp only [Set.mem_iUnion]
    exact ⟨_, hfin.mem_toFinset.mpr hc3.2, hc3.1, rfl⟩
  have hcard : hfin.toFinset.card ≤ P.R.d :=
    P.badD_card_le y ch u v d a _ (fun δ hδ => hfin.mem_toFinset.mp hδ)
  calc _ ≤ (PMF.uniformFintype P.C3).toOuterMeasure
        (⋃ δ ∈ hfin.toFinset, {c3 : P.C3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ δ ∈ hfin.toFinset, (PMF.uniformFintype P.C3).toOuterMeasure
        {c3 : P.C3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _δ ∈ hfin.toFinset, εΔ := Finset.sum_le_sum fun δ _ => hΔ δ
    _ = (hfin.toFinset.card : ℝ≥0∞) * εΔ := by simp
    _ ≤ (P.R.d : ℝ≥0∞) * εΔ := by gcongr

/-- A uniform third challenge passes `acc` at a bad element of the line, or at bad hidden
leaves of a good first challenge, with probability at most `(d + nPass)·εΔ`. -/
theorem dBad_prob_le (S : P.L.Slopes) {εΔ : ℝ≥0∞}
    (hΔ : ∀ δ : K, (PMF.uniformFintype P.C3).toOuterMeasure
      {c3 | P.acc c3 = true ∧ P.L.delta (P.decode c3) = δ} ≤ εΔ)
    (y : P.R.Y) (ch : P.R.Chal) (u v : Fin P.L.N → K) (d : Fin P.R.n → F)
    (a : Fin P.R.d → K) (r : P.Leaves) (c : P.L.Corr) (c1 : P.C1) (uH D : Fin P.kc → K) :
    (PMF.uniformFintype P.C3).toOuterMeasure
      {c3 | P.acc c3 = true ∧ (P.BadD y ch u v d a (P.L.delta (P.decode c3)) ∨
        (¬ P.BadHash S r c c1 ∧ P.BadPass S r c c1 uH D (P.decode c3)))} ≤
      ((P.R.d : ℝ≥0∞) + (P.nPass : ℝ≥0∞)) * εΔ := by
  classical
  have h1 := P.badD_prob_le hΔ y ch u v d a
  have hd : (P.R.d : ℝ≥0∞) * εΔ ≤ ((P.R.d : ℝ≥0∞) + (P.nPass : ℝ≥0∞)) * εΔ := by
    gcongr
    exact le_self_add
  by_cases hbh : P.BadHash S r c c1
  · refine (MeasureTheory.measure_mono ?_).trans (h1.trans hd)
    intro c3 hc3
    exact ⟨hc3.1, hc3.2.resolve_right fun h => h.1 hbh⟩
  · have h2 := P.badPass_prob_le S hΔ (c := c) uH D hbh
    refine (MeasureTheory.measure_mono (t := {c3 | P.acc c3 = true ∧
      P.BadD y ch u v d a (P.L.delta (P.decode c3))} ∪ {c3 | P.acc c3 = true ∧
      P.BadPass S r c c1 uH D (P.decode c3)}) ?_).trans
      ((MeasureTheory.measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
    · intro c3 hc3
      rcases hc3.2 with h | h
      · exact Or.inl ⟨hc3.1, h⟩
      · exact Or.inr ⟨hc3.1, h.2⟩
    · rw [add_mul]

/-! ## The tables -/

variable (M : Type) [DecidableEq M] {S : P.L.Slopes}

/-- The points of the first challenge. -/
abbrev C1Pt : Type := P.R.Y × M × P.Salt × P.Dig × P.L.Corr

/-- The points of the second challenge. -/
abbrev C2Pt : Type := P.C1 × (Fin P.kc → K) × (Fin P.kc → K) × (Fin P.R.n → F)

/-- The points of the third challenge. -/
abbrev C3Pt : Type := P.R.Chal × (Fin P.R.d → K) × Fin P.nCtr

/-- The visible entries of the tables. -/
def ents (t : (P.protocol M).Tables) : List (P.Key M × P.Ch) := t.hash ++ t.prog

/-- The digests carried by an entry: the digest of a leaf commitment; the digest and the leaf
digests of a digest entry; the digest in the point of a first challenge. -/
noncomputable def entDigs : P.Key M × P.Ch → List P.Dig
  | (.inl _, c) => [c.1]
  | (.inr (.inl (_, dg)), c) => c.1 :: (Finset.univ : Finset P.LeafIdx).toList.map dg
  | (.inr (.inr (.inl (_, _, _, dig, _))), _) => [dig]
  | (.inr (.inr (.inr _)), _) => []

/-- The digests carried by the visible entries. -/
noncomputable def digs (t : (P.protocol M).Tables) : List P.Dig :=
  (P.ents M t).flatMap (P.entDigs M)

/-- The first challenges carried by an entry: the value of a first-challenge entry and the
first challenge in the point of a second-challenge entry. -/
def entC1s : P.Key M × P.Ch → List P.C1
  | (.inr (.inr (.inl _)), c) => [c.2.1]
  | (.inr (.inr (.inr (.inl (c1, _)))), _) => [c1]
  | _ => []

/-- The first challenges carried by the visible entries. -/
def c1s (t : (P.protocol M).Tables) : List P.C1 := (P.ents M t).flatMap (P.entC1s M)

/-- The second challenges carried by an entry: the value of a second-challenge entry and the
second challenge in the point of a third-challenge entry. -/
def entChs : P.Key M × P.Ch → List P.R.Chal
  | (.inr (.inr (.inr (.inl _))), c) => [c.2.2.1]
  | (.inr (.inr (.inr (.inr (ch, _)))), _) => [ch]
  | _ => []

/-- The second challenges carried by the visible entries. -/
def chs (t : (P.protocol M).Tables) : List P.R.Chal := (P.ents M t).flatMap (P.entChs M)

/-- The leaf seed `δ` of the leaf `l` at the salt `s` has a visible commitment entry with
the digest `dv`. -/
def PreLeaf (t : (P.protocol M).Tables) (s : P.Salt) (l : P.LeafIdx) (dv : P.Dig)
    (δ : P.B.Leaf) : Prop :=
  ∃ c : P.Ch, ((Sum.inl (s, l, δ) : P.Key M), c) ∈ P.ents M t ∧ c.1 = dv

/-- The leaf digests `dg` at the salt `s` have a visible digest entry with the digest
`dig`. -/
def PreDig (t : (P.protocol M).Tables) (s : P.Salt) (dig : P.Dig) (dg : P.LeafIdx → P.Dig) :
    Prop :=
  ∃ c : P.Ch, (P.digKey M s dg, c) ∈ P.ents M t ∧ c.1 = dig

open Classical in
/-- A leaf seed with a visible commitment entry with the digest `dv`, if there is one. -/
noncomputable def preLeaf (t : (P.protocol M).Tables) (s : P.Salt) (l : P.LeafIdx)
    (dv : P.Dig) : Option P.B.Leaf :=
  if h : ∃ δ, P.PreLeaf M t s l dv δ then some h.choose else none

open Classical in
/-- Leaf digests with a visible digest entry with the digest `dig`, if there are some. -/
noncomputable def preDig (t : (P.protocol M).Tables) (s : P.Salt) (dig : P.Dig) :
    Option (P.LeafIdx → P.Dig) :=
  if h : ∃ dg, P.PreDig M t s dig dg then some h.choose else none

/-- The leaf strings of the leaf seeds recovered from the tables for the salt `s` and the
digest `dig`, and a fixed string where none is recovered. -/
noncomputable def leavesT (t : (P.protocol M).Tables) (s : P.Salt) (dig : P.Dig) : P.Leaves :=
  fun j x =>
    match P.preDig M t s dig with
    | some dg =>
      match P.preLeaf M t s ⟨j, x⟩ (dg ⟨j, x⟩) with
      | some δ => P.expand δ
      | none => Classical.arbitrary _
    | none => Classical.arbitrary _

/-- The hidden indices whose opened leaves all have leaf seeds recovered from the tables for
the salt `s` and the digest `dig`. -/
def hidA (t : (P.protocol M).Tables) (s : P.Salt) (dig : P.Dig) : Set (Hid P.L.X) :=
  {i | ∃ dg, P.preDig M t s dig = some dg ∧
    ∀ l : P.LeafIdx, l.2 ≠ i l.1 → (P.preLeaf M t s l (dg l)).isSome}

/-- The verifier's vectors at the hidden indices for the leaf strings recovered from the
tables. -/
noncomputable def qOf (t : (P.protocol M).Tables) (s : P.Salt) (dig : P.Dig) (corr : P.L.Corr) :
    Hid P.L.X → Fin P.L.N → K :=
  fun i => P.L.outQ i (P.leavesT M t s dig) corr

variable (S) in
/-- The line of the first-challenge point `k`: the embedded slope and the base vector of the
slope decomposition at the recovered leaf strings. -/
noncomputable def lineT (t : (P.protocol M).Tables) (k : P.C1Pt M) :
    (Fin P.L.N → K) × (Fin P.L.N → K) :=
  (baumEmb (K := K) _ (P.slopeU S (P.leavesT M t k.2.2.1 k.2.2.2.1) k.2.2.2.2),
    S.base (P.leavesT M t k.2.2.1 k.2.2.2.1) k.2.2.2.2)

variable (S) in
/-- The first challenge `c1` is bad at the point `k`: some leaf seed is recovered and two
distinct slopes of the recovered leaf strings have the same consistency hash. -/
def VoleBad (t : (P.protocol M).Tables) (k : P.C1Pt M) (c1 : P.C1) : Prop :=
  (P.hidA M t k.2.2.1 k.2.2.2.1).Nonempty ∧
    P.BadHash S (P.leavesT M t k.2.2.1 k.2.2.2.1) k.2.2.2.2 c1

variable (S) in
/-- The second challenge `ch` is bad at the point `k`: a visible first-challenge entry with
value `k.1` gives a line whose witness `wStar` makes `ch` bad. -/
def CBad (t : (P.protocol M).Tables) (k : P.C2Pt) (ch : P.R.Chal) : Prop :=
  ∃ (k₁ : P.C1Pt M) (c : P.Ch), ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c) ∈ P.ents M t ∧
    c.2.1 = k.1 ∧ P.BadC k₁.1 (P.wStar (P.lineT M S t k₁).1 k.2.2.2) ch

variable (S) in
/-- The third challenge `c3` is bad at the point `k`: visible second- and first-challenge
entries chain to a line at which `c3` passes `acc` and either its element is bad or its
hidden leaves are bad for a good first challenge. -/
def DBad (t : (P.protocol M).Tables) (k : P.C3Pt) (c3 : P.C3) : Prop :=
  ∃ (k₂ : P.C2Pt) (c' : P.Ch) (k₁ : P.C1Pt M) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c') ∈ P.ents M t ∧
    c'.2.2.1 = k.1 ∧ ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c) ∈ P.ents M t ∧
    c.2.1 = k₂.1 ∧ P.acc c3 = true ∧
    (P.BadD k₁.1 k.1 (P.lineT M S t k₁).1 (P.lineT M S t k₁).2 k₂.2.2.2 k.2.1
        (P.L.delta (P.decode c3)) ∨
      (¬ P.BadHash S (P.leavesT M t k₁.2.2.1 k₁.2.2.2.1) k₁.2.2.2.2 k₂.1 ∧
        P.BadPass S (P.leavesT M t k₁.2.2.1 k₁.2.2.2.1) k₁.2.2.2.2 k₂.1 k₂.2.1 k₂.2.2.1
          (P.decode c3)))

/-- Visible first-challenge entries with equal values have equal points. -/
def U1 (t : (P.protocol M).Tables) : Prop :=
  ∀ (k k' : P.C1Pt M) (c c' : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ P.ents M t →
    ((Sum.inr (Sum.inr (Sum.inl k')) : P.Key M), c') ∈ P.ents M t → c.2.1 = c'.2.1 → k = k'

/-- Visible second-challenge entries with equal values have equal points. -/
def U2 (t : (P.protocol M).Tables) : Prop :=
  ∀ (k k' : P.C2Pt) (c c' : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ P.ents M t →
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k'))) : P.Key M), c') ∈ P.ents M t →
    c.2.2.1 = c'.2.2.1 → k = k'

variable (S) in
open Classical in
/-- The bad answers: a recorded digest at a leaf commitment or the digest; a recorded first
challenge or one bad at its point; a recorded second challenge or one bad at its point; a third
challenge bad at its point. -/
noncomputable def Bad (_x : P.R.Y) (t : (P.protocol M).Tables) : P.Key M → P.Ch → Bool
  | .inl _, c => decide (c.1 ∈ P.digs M t)
  | .inr (.inl _), c => decide (c.1 ∈ P.digs M t)
  | .inr (.inr (.inl k)), c => decide (c.2.1 ∈ P.c1s M t ∨ P.VoleBad M S t k c.2.1)
  | .inr (.inr (.inr (.inl k))), c =>
    decide (c.2.2.1 ∈ P.chs M t ∨ (P.U1 M t ∧ P.CBad M S t k c.2.2.1))
  | .inr (.inr (.inr (.inr k))), c => decide (P.U1 M t ∧ P.U2 M t ∧ P.DBad M S t k c.2.2.2)

/-! ## The bounds of the bad answers -/

omit [DecidableEq M] in
/-- An entry carries at most `|LeafIdx| + 1` digests. -/
theorem length_entDigs_le (e : P.Key M × P.Ch) :
    (P.entDigs M e).length ≤ Fintype.card P.LeafIdx + 1 := by
  rcases e with ⟨_ | _ | _ | _ | _, c⟩ <;> simp [entDigs]

/-- The visible entries carry at most `(|LeafIdx| + 1)` digests per entry. -/
theorem length_digs_le (t : (P.protocol M).Tables) :
    (P.digs M t).length ≤ (Fintype.card P.LeafIdx + 1) * t.size := by
  unfold digs
  rw [List.length_flatMap]
  calc ((P.ents M t).map fun e => (P.entDigs M e).length).sum
      ≤ ((P.ents M t).map fun _ => Fintype.card P.LeafIdx + 1).sum :=
        List.sum_le_sum fun e _ => P.length_entDigs_le M e
    _ = (P.ents M t).length * (Fintype.card P.LeafIdx + 1) := by simp
    _ ≤ (Fintype.card P.LeafIdx + 1) * t.size := by
        rw [mul_comm]
        gcongr
        simp [ents, Protocol.Tables.size]
        omega

/-- The visible entries carry at most one first challenge each. -/
theorem length_c1s_le (t : (P.protocol M).Tables) : (P.c1s M t).length ≤ t.size := by
  unfold c1s
  rw [List.length_flatMap]
  have h1 : ∀ e : P.Key M × P.Ch, (P.entC1s M e).length ≤ 1 := by
    rintro ⟨_ | _ | _ | _ | _, c⟩ <;> simp [entC1s]
  calc ((P.ents M t).map fun e => (P.entC1s M e).length).sum
      ≤ ((P.ents M t).map fun _ => 1).sum := List.sum_le_sum fun e _ => h1 e
    _ = (P.ents M t).length := by simp
    _ ≤ t.size := by
        simp [ents, Protocol.Tables.size]
        omega

/-- The visible entries carry at most one second challenge each. -/
theorem length_chs_le (t : (P.protocol M).Tables) : (P.chs M t).length ≤ t.size := by
  unfold chs
  rw [List.length_flatMap]
  have h1 : ∀ e : P.Key M × P.Ch, (P.entChs M e).length ≤ 1 := by
    rintro ⟨_ | _ | _ | _ | _, c⟩ <;> simp [entChs]
  calc ((P.ents M t).map fun e => (P.entChs M e).length).sum
      ≤ ((P.ents M t).map fun _ => 1).sum := List.sum_le_sum fun e _ => h1 e
    _ = (P.ents M t).length := by simp
    _ ≤ t.size := by
        simp [ents, Protocol.Tables.size]
        omega

/-- The first challenge of a uniform oracle value is uniform. -/
theorem uniform_c1_apply (S : Set P.C1) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | c.2.1 ∈ S} =
      (PMF.uniformFintype P.C1).toOuterMeasure S :=
  (PMF.uniform_prod_snd_apply (A := P.Dig) {c' : P.C1 × P.R.Chal × P.C3 | c'.1 ∈ S}).trans
    (PMF.uniform_prod_fst_apply S)

/-- The second challenge of a uniform oracle value is uniform. -/
theorem uniform_chal_apply (S : Set P.R.Chal) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | c.2.2.1 ∈ S} =
      (PMF.uniformFintype P.R.Chal).toOuterMeasure S :=
  ((PMF.uniform_prod_snd_apply (A := P.Dig)
      {c' : P.C1 × P.R.Chal × P.C3 | c'.2.1 ∈ S}).trans
    (PMF.uniform_prod_snd_apply (A := P.C1) {c' : P.R.Chal × P.C3 | c'.1 ∈ S})).trans
    (PMF.uniform_prod_fst_apply S)

/-- The third challenge of a uniform oracle value is uniform. -/
theorem uniform_c3_apply (S : Set P.C3) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | c.2.2.2 ∈ S} =
      (PMF.uniformFintype P.C3).toOuterMeasure S :=
  ((PMF.uniform_prod_snd_apply (A := P.Dig)
      {c' : P.C1 × P.R.Chal × P.C3 | c'.2.2 ∈ S}).trans
    (PMF.uniform_prod_snd_apply (A := P.C1) {c' : P.R.Chal × P.C3 | c'.2 ∈ S})).trans
    (PMF.uniform_prod_snd_apply S)

/-- A uniform oracle value has a recorded digest with probability at most `epsDig N`. -/
theorem digs_mem_le (t : (P.protocol M).Tables) {N : ℕ} (ht : t.size ≤ N) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | decide (c.1 ∈ P.digs M t) = true} ≤
      P.epsDig N := by
  have hset : {c : P.Ch | decide (c.1 ∈ P.digs M t) = true} =
      {c : P.Ch | c.1 ∈ {d | d ∈ P.digs M t}} := by
    ext c; simp
  rw [hset, PMF.uniform_prod_fst_apply]
  refine (PMF.uniform_mem_list_le _).trans ?_
  unfold epsDig
  gcongr
  exact (P.length_digs_le M t).trans (Nat.mul_le_mul_left _ ht)

/-- A uniform oracle value has a recorded first challenge with probability at most
`N/|C1|`. -/
theorem c1s_mem_le (t : (P.protocol M).Tables) {N : ℕ} (ht : t.size ≤ N) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | c.2.1 ∈ P.c1s M t} ≤
      (N : ℝ≥0∞) * (Fintype.card P.C1 : ℝ≥0∞)⁻¹ := by
  rw [show {c : P.Ch | c.2.1 ∈ P.c1s M t} = {c : P.Ch | c.2.1 ∈ {x | x ∈ P.c1s M t}} from rfl,
    P.uniform_c1_apply]
  refine (PMF.uniform_mem_list_le _).trans ?_
  gcongr
  exact_mod_cast (P.length_c1s_le M t).trans ht

/-- A uniform oracle value has a recorded second challenge with probability at most
`N/|Chal|`. -/
theorem chs_mem_le (t : (P.protocol M).Tables) {N : ℕ} (ht : t.size ≤ N) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | c.2.2.1 ∈ P.chs M t} ≤
      (N : ℝ≥0∞) * (Fintype.card P.R.Chal : ℝ≥0∞)⁻¹ := by
  rw [show {c : P.Ch | c.2.2.1 ∈ P.chs M t} = {c : P.Ch | c.2.2.1 ∈ {x | x ∈ P.chs M t}} from rfl,
    P.uniform_chal_apply]
  refine (PMF.uniform_mem_list_le _).trans ?_
  gcongr
  exact_mod_cast (P.length_chs_le M t).trans ht

/-- **The bad-answer bounds.** A uniform answer at a point of class `c` is bad with
probability at most `epsCls c`. -/
theorem bad_le {εH p εΔ : ℝ≥0∞} (hL : P.Laws εH p εΔ) (x : P.R.Y) (t : (P.protocol M).Tables)
    (k : P.Key M) {N : ℕ} (ht : t.size ≤ N) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {e | P.Bad M S x t k e = true} ≤
      P.epsCls εH p εΔ N (P.clsOf M k) := by
  classical
  rcases k with k | k | k | k | k
  · exact P.digs_mem_le M t ht
  · exact P.digs_mem_le M t ht
  · have h1 : {e : P.Ch | P.Bad M S x t (.inr (.inr (.inl k))) e = true} ⊆
        {e : P.Ch | e.2.1 ∈ P.c1s M t} ∪ {e : P.Ch | e.2.1 ∈ {c1 | P.BadHash S
          (P.leavesT M t k.2.2.1 k.2.2.2.1) k.2.2.2.2 c1}} := by
      intro e he
      have he' : e.2.1 ∈ P.c1s M t ∨ P.VoleBad M S t k e.2.1 := by simpa [Bad] using he
      rcases he' with he' | ⟨-, he'⟩
      · exact Or.inl he'
      · exact Or.inr he'
    calc _ ≤ (PMF.uniformFintype P.Ch).toOuterMeasure
          ({e : P.Ch | e.2.1 ∈ P.c1s M t} ∪ {e : P.Ch | e.2.1 ∈ {c1 | P.BadHash S
            (P.leavesT M t k.2.2.1 k.2.2.2.1) k.2.2.2.2 c1}}) :=
          MeasureTheory.measure_mono h1
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ _ := add_le_add (P.c1s_mem_le M t ht)
          (by rw [P.uniform_c1_apply]; exact P.badHash_le S hL.hash_univ _ _)
  · obtain ⟨T, hT, hsub⟩ : ∃ T : Set P.R.Chal,
        (PMF.uniformFintype P.R.Chal).toOuterMeasure T ≤ p ∧
        {e : P.Ch | P.Bad M S x t (.inr (.inr (.inr (.inl k)))) e = true} ⊆
          {e : P.Ch | e.2.2.1 ∈ P.chs M t} ∪ {e : P.Ch | e.2.2.1 ∈ T} := by
      by_cases hex : P.U1 M t ∧ ∃ (k₁ : P.C1Pt M) (c : P.Ch),
          ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c) ∈ P.ents M t ∧ c.2.1 = k.1
      · obtain ⟨hU, k₁, c₀, h0, h0'⟩ := hex
        refine ⟨{ch | P.BadC k₁.1 (P.wStar (P.lineT M S t k₁).1 k.2.2.2) ch},
          P.badC_le hL.batch _ _, ?_⟩
        intro e he
        simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq] at he
        rcases he with he | ⟨_, k₁', c, hc, hck, hbad⟩
        · exact Or.inl he
        · have := hU k₁' k₁ c c₀ hc h0 (hck.trans h0'.symm)
          subst this
          exact Or.inr hbad
      · refine ⟨∅, by simp, ?_⟩
        intro e he
        simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq] at he
        rcases he with he | ⟨hU, k₁', c, hc, hck, _⟩
        · exact Or.inl he
        · exact absurd ⟨hU, k₁', c, hc, hck⟩ hex
    calc _ ≤ (PMF.uniformFintype P.Ch).toOuterMeasure
          ({e : P.Ch | e.2.2.1 ∈ P.chs M t} ∪ {e : P.Ch | e.2.2.1 ∈ T}) :=
          MeasureTheory.measure_mono hsub
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ _ := add_le_add (P.chs_mem_le M t ht) (by rw [P.uniform_chal_apply]; exact hT)
  · obtain ⟨T, hT, hsub⟩ : ∃ T : Set P.C3,
        (PMF.uniformFintype P.C3).toOuterMeasure T ≤ ((P.R.d : ℝ≥0∞) + (P.nPass : ℝ≥0∞)) * εΔ ∧
        {e : P.Ch | P.Bad M S x t (.inr (.inr (.inr (.inr k)))) e = true} ⊆
          {e : P.Ch | e.2.2.2 ∈ T} := by
      by_cases hex : P.U1 M t ∧ P.U2 M t ∧ ∃ (k₂ : P.C2Pt) (c' : P.Ch) (k₁ : P.C1Pt M) (c : P.Ch),
          ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c') ∈ P.ents M t ∧
          c'.2.2.1 = k.1 ∧ ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c) ∈ P.ents M t ∧
          c.2.1 = k₂.1
      · obtain ⟨hU1, hU2, k₂, c', k₁, c, h2, h2', h1, h1'⟩ := hex
        refine ⟨{c3 | P.acc c3 = true ∧ (P.BadD k₁.1 k.1
          (P.lineT M S t k₁).1 (P.lineT M S t k₁).2 k₂.2.2.2 k.2.1 (P.L.delta (P.decode c3)) ∨
          (¬ P.BadHash S (P.leavesT M t k₁.2.2.1 k₁.2.2.2.1) k₁.2.2.2.2 k₂.1 ∧
            P.BadPass S (P.leavesT M t k₁.2.2.1 k₁.2.2.2.1) k₁.2.2.2.2 k₂.1 k₂.2.1 k₂.2.2.1
              (P.decode c3)))},
          P.dBad_prob_le S hL.delta_pt _ _ _ _ _ _ _ _ _ _ _, ?_⟩
        intro e he
        simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq] at he
        obtain ⟨_, _, k₂', c'', k₁', c3', hc2, hc2', hc1, hc1', hacc, hbad⟩ := he
        have e2 := hU2 k₂' k₂ c'' c' hc2 h2 (hc2'.trans h2'.symm)
        subst e2
        have e1 := hU1 k₁' k₁ c3' c hc1 h1 (hc1'.trans h1'.symm)
        subst e1
        exact ⟨hacc, hbad⟩
      · refine ⟨∅, by simp, ?_⟩
        intro e he
        simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq] at he
        obtain ⟨hU1, hU2, k₂', c'', k₁', c3', hc2, hc2', hc1, hc1', _, _⟩ := he
        exact absurd ⟨hU1, hU2, k₂', c'', k₁', c3', hc2, hc2', hc1, hc1'⟩ hex
    calc _ ≤ (PMF.uniformFintype P.Ch).toOuterMeasure {e : P.Ch | e.2.2.2 ∈ T} :=
          MeasureTheory.measure_mono hsub
      _ = (PMF.uniformFintype P.C3).toOuterMeasure T := P.uniform_c3_apply T
      _ ≤ _ := hT

/-! ## Stability of the recovered leaf seeds -/

/-- No entry of `t'` outside `t` at a leaf commitment or a digest point has the digest
`d`. -/
def DigFresh (t t' : (P.protocol M).Tables) (d : P.Dig) : Prop :=
  ∀ e ∈ P.ents M t', e ∉ P.ents M t → P.clsOf M e.1 ≤ 1 → e.2.1 ≠ d

/-- No first-challenge entry of `t'` outside `t` has the value `c1`. -/
def C1Fresh (t t' : (P.protocol M).Tables) (c1 : P.C1) : Prop :=
  ∀ (k : P.C1Pt M) (c : P.Ch), ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ P.ents M t' →
    ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∉ P.ents M t → c.2.1 ≠ c1

/-- No second-challenge entry of `t'` outside `t` has the value `ch`. -/
def ChFresh (t t' : (P.protocol M).Tables) (ch : P.R.Chal) : Prop :=
  ∀ (k : P.C2Pt) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ P.ents M t' →
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∉ P.ents M t → c.2.2.1 ≠ ch

/-- A recovered digest entry has its digest and its leaf digests among the recorded
digests. -/
theorem mem_digs_of_preDig {t : (P.protocol M).Tables} {s : P.Salt} {dig : P.Dig}
    {dg : P.LeafIdx → P.Dig} (h : P.preDig M t s dig = some dg) :
    dig ∈ P.digs M t ∧ ∀ l, dg l ∈ P.digs M t := by
  classical
  unfold preDig at h
  split_ifs at h with hex
  · rw [Option.some.injEq] at h
    subst h
    obtain ⟨c, hc, hc1⟩ := hex.choose_spec
    have hm : ∀ d ∈ P.entDigs M (P.digKey M s hex.choose, c), d ∈ P.digs M t :=
      fun d hd => List.mem_flatMap.mpr ⟨_, hc, hd⟩
    exact ⟨hc1 ▸ hm _ (by simp [entDigs, digKey]), fun l => hm _ (by simp [entDigs, digKey])⟩

/-- The recovered leaf seed at a fresh digest is unchanged in tables with more entries. -/
theorem preLeaf_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    {s : P.Salt} {l : P.LeafIdx} {dv : P.Dig} (hf : P.DigFresh M t t' dv) :
    P.preLeaf M t' s l dv = P.preLeaf M t s l dv := by
  have hP : ∀ δ, P.PreLeaf M t' s l dv δ ↔ P.PreLeaf M t s l dv δ := by
    intro δ
    constructor
    · rintro ⟨c, hc, hc1⟩
      refine ⟨c, ?_, hc1⟩
      by_contra hn
      exact hf _ hc hn (by simp [clsOf]) hc1
    · rintro ⟨c, hc, hc1⟩
      exact ⟨c, hold _ hc, hc1⟩
  have heq : P.PreLeaf M t' s l dv = P.PreLeaf M t s l dv := funext fun δ => propext (hP δ)
  unfold preLeaf
  rw [heq]

/-- The recovered leaf digests at a fresh digest are unchanged in tables with more
entries. -/
theorem preDig_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    {s : P.Salt} {dig : P.Dig} (hf : P.DigFresh M t t' dig) :
    P.preDig M t' s dig = P.preDig M t s dig := by
  have hP : ∀ dg, P.PreDig M t' s dig dg ↔ P.PreDig M t s dig dg := by
    intro dg
    constructor
    · rintro ⟨c, hc, hc1⟩
      refine ⟨c, ?_, hc1⟩
      by_contra hn
      exact hf _ hc hn (by simp [clsOf, digKey]) hc1
    · rintro ⟨c, hc, hc1⟩
      exact ⟨c, hold _ hc, hc1⟩
  have heq : P.PreDig M t' s dig = P.PreDig M t s dig := funext fun dg => propext (hP dg)
  unfold preDig
  rw [heq]

/-- The recovered leaf strings and hidden indices are unchanged in tables with more entries
whose new leaf commitments and digests are fresh. -/
theorem leavesT_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    (hf : ∀ d ∈ P.digs M t, P.DigFresh M t t' d) {s : P.Salt} {dig : P.Dig}
    (hd : P.DigFresh M t t' dig) :
    P.leavesT M t' s dig = P.leavesT M t s dig ∧ P.hidA M t' s dig = P.hidA M t s dig := by
  have hD := P.preDig_ext M hold hd (s := s)
  constructor
  · funext j x
    unfold leavesT
    rw [hD]
    rcases hdg : P.preDig M t s dig with _ | dg
    · rfl
    · simp only
      rw [P.preLeaf_ext M hold (hf _ ((P.mem_digs_of_preDig M hdg).2 _))]
  · ext i
    simp only [hidA, Set.mem_ofPred_eq, hD]
    refine exists_congr fun dg => and_congr_right fun hdg => forall_congr' fun l =>
      imp_congr_right fun _ => ?_
    rw [P.preLeaf_ext M hold (hf _ ((P.mem_digs_of_preDig M hdg).2 l))]

/-- The line of a first-challenge point is unchanged in tables with more entries whose new
leaf commitments and digests are fresh. -/
theorem lineT_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    (hf : ∀ d ∈ P.digs M t, P.DigFresh M t t' d) {k : P.C1Pt M}
    (hd : P.DigFresh M t t' k.2.2.2.1) : P.lineT M S t' k = P.lineT M S t k := by
  obtain ⟨h1, -⟩ := P.leavesT_ext M hold hf hd (s := k.2.2.1)
  simp only [lineT, h1]

/-- The bad first challenge at a point is unchanged in tables with more entries whose new
leaf commitments and digests are fresh. -/
theorem voleBad_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    (hf : ∀ d ∈ P.digs M t, P.DigFresh M t t' d) {k : P.C1Pt M}
    (hd : P.DigFresh M t t' k.2.2.2.1) (c1 : P.C1) :
    P.VoleBad M S t' k c1 ↔ P.VoleBad M S t k c1 := by
  obtain ⟨h1, h2⟩ := P.leavesT_ext M hold hf hd (s := k.2.2.1)
  simp only [VoleBad, h1, h2]

/-- The bad second challenge at a point is unchanged in tables with more entries whose new
entries are fresh. -/
theorem cBad_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    (hf : ∀ d ∈ P.digs M t, P.DigFresh M t t' d) {k : P.C2Pt} (hc' : P.C1Fresh M t t' k.1)
    (ch : P.R.Chal) : P.CBad M S t' k ch ↔ P.CBad M S t k ch := by
  constructor
  · rintro ⟨k₁, c, hc, hck, hb⟩
    have hc0 : ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c) ∈ P.ents M t := by
      by_contra hn
      exact hc' k₁ c hc hn hck
    have hdg : k₁.2.2.2.1 ∈ P.digs M t := List.mem_flatMap.mpr ⟨_, hc0, by simp [entDigs]⟩
    refine ⟨k₁, c, hc0, hck, ?_⟩
    rwa [P.lineT_ext M hold hf (k := k₁) (hf _ hdg)] at hb
  · rintro ⟨k₁, c, hc, hck, hb⟩
    have hdg : k₁.2.2.2.1 ∈ P.digs M t := List.mem_flatMap.mpr ⟨_, hc, by simp [entDigs]⟩
    refine ⟨k₁, c, hold _ hc, hck, ?_⟩
    rwa [P.lineT_ext M hold hf (k := k₁) (hf _ hdg)]

/-- The bad third challenge at a point is unchanged in tables with more entries whose new
entries are fresh. -/
theorem dBad_ext {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    (hf : ∀ d ∈ P.digs M t, P.DigFresh M t t' d) (hc : ∀ c1 ∈ P.c1s M t, P.C1Fresh M t t' c1)
    {k : P.C3Pt} (hch : P.ChFresh M t t' k.1) (c3 : P.C3) :
    P.DBad M S t' k c3 ↔ P.DBad M S t k c3 := by
  constructor
  · rintro ⟨k₂, c', k₁, c, h2, h2', h1, h1', hacc, hb⟩
    have h2t : ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c') ∈ P.ents M t := by
      by_contra hn
      exact hch k₂ c' h2 hn h2'
    have hk2 : k₂.1 ∈ P.c1s M t := List.mem_flatMap.mpr ⟨_, h2t, by simp [entC1s]⟩
    have h1t : ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c) ∈ P.ents M t := by
      by_contra hn
      exact hc _ hk2 k₁ c h1 hn h1'
    have hdg : k₁.2.2.2.1 ∈ P.digs M t := List.mem_flatMap.mpr ⟨_, h1t, by simp [entDigs]⟩
    refine ⟨k₂, c', k₁, c, h2t, h2', h1t, h1', hacc, ?_⟩
    rwa [P.lineT_ext M hold hf (k := k₁) (hf _ hdg),
      (P.leavesT_ext M hold hf (hf _ hdg) (s := k₁.2.2.1)).1] at hb
  · rintro ⟨k₂, c', k₁, c, h2, h2', h1, h1', hacc, hb⟩
    have hdg : k₁.2.2.2.1 ∈ P.digs M t := List.mem_flatMap.mpr ⟨_, h1, by simp [entDigs]⟩
    refine ⟨k₂, c', k₁, c, hold _ h2, h2', hold _ h1, h1', hacc, ?_⟩
    rwa [P.lineT_ext M hold hf (k := k₁) (hf _ hdg),
      (P.leavesT_ext M hold hf (hf _ hdg) (s := k₁.2.2.1)).1]

/-! ## The invariant -/

variable (S) in
/-- The invariant of the reachable states without the extraction flag: recovered leaf seeds
and leaf digests are unique; first- and second-challenge values determine their points;
programmed first-challenge entries are on signed messages; a programmed second- or
third-challenge entry has only programmed entries at its first or second challenge; hash
entries of the three challenges are not bad at the current tables. -/
structure Inv (t : (P.protocol M).Tables) : Prop where
  /-- Recovered leaf seeds are unique. -/
  uLeaf : ∀ s l dv δ δ', P.PreLeaf M t s l dv δ → P.PreLeaf M t s l dv δ' → δ = δ'
  /-- Recovered leaf digests are unique. -/
  uDig : ∀ s dig dg dg', P.PreDig M t s dig dg → P.PreDig M t s dig dg' → dg = dg'
  /-- First-challenge values determine their points. -/
  u1 : P.U1 M t
  /-- Second-challenge values determine their points. -/
  u2 : P.U2 M t
  /-- Programmed first-challenge entries are on signed messages. -/
  prog1 : ∀ (k : P.C1Pt M) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ t.prog → k.2.1 ∈ t.signed
  /-- A programmed second-challenge entry has only programmed entries at its first
  challenge. -/
  prog2 : ∀ (k : P.C2Pt) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ t.prog →
    ∀ (k₁ : P.C1Pt M) (c₁ : P.Ch), ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c₁) ∈ P.ents M t →
      c₁.2.1 = k.1 → ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c₁) ∈ t.prog
  /-- A programmed third-challenge entry has only programmed entries at its second
  challenge. -/
  prog3 : ∀ (k : P.C3Pt) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : P.Key M), c) ∈ t.prog →
    ∀ (k₂ : P.C2Pt) (c₂ : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c₂) ∈ P.ents M t →
      c₂.2.2.1 = k.1 → ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c₂) ∈ t.prog
  /-- Hash first-challenge entries are not bad. -/
  hash1 : ∀ (k : P.C1Pt M) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ t.hash → ¬ P.VoleBad M S t k c.2.1
  /-- Hash second-challenge entries are not bad. -/
  hash2 : ∀ (k : P.C2Pt) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ t.hash → ¬ P.CBad M S t k c.2.2.1
  /-- Hash third-challenge entries are not bad. -/
  hash3 : ∀ (k : P.C3Pt) (c : P.Ch),
    ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : P.Key M), c) ∈ t.hash → ¬ P.DBad M S t k c.2.2.2

/-- A digest carried by a visible entry is a recorded digest. -/
theorem mem_digs_of_ent {t : (P.protocol M).Tables} {e : P.Key M × P.Ch}
    (he : e ∈ P.ents M t) {d : P.Dig} (hd : d ∈ P.entDigs M e) : d ∈ P.digs M t :=
  List.mem_flatMap.mpr ⟨e, he, hd⟩

/-- A first challenge carried by a visible entry is a recorded first challenge. -/
theorem mem_c1s_of_ent {t : (P.protocol M).Tables} {e : P.Key M × P.Ch}
    (he : e ∈ P.ents M t) {d : P.C1} (hd : d ∈ P.entC1s M e) : d ∈ P.c1s M t :=
  List.mem_flatMap.mpr ⟨e, he, hd⟩

/-- A second challenge carried by a visible entry is a recorded second challenge. -/
theorem mem_chs_of_ent {t : (P.protocol M).Tables} {e : P.Key M × P.Ch}
    (he : e ∈ P.ents M t) {d : P.R.Chal} (hd : d ∈ P.entChs M e) : d ∈ P.chs M t :=
  List.mem_flatMap.mpr ⟨e, he, hd⟩

/-- An entry of the tables extended by a hash query is an old entry or the new query. -/
theorem mem_ents_hash {t : (P.protocol M).Tables} {q e : P.Key M × P.Ch} :
    e ∈ P.ents M { t with hash := t.hash ++ [q] } ↔ e ∈ P.ents M t ∨ e = q := by
  simp only [ents, List.mem_append, List.mem_singleton]
  tauto

variable (S) in
/-- The invariant holds for the empty tables. -/
theorem inv_empty : P.Inv M S Protocol.Tables.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [PreLeaf, PreDig, U1, U2, ents, Protocol.Tables.empty]

/-- **Extension of the invariant.** Tables that keep the entries and signed messages, whose
new entries are fresh and unique, whose new hash entries are not bad and whose new programmed
entries satisfy the chain conditions satisfy the invariant. -/
theorem inv_extend {t t' : (P.protocol M).Tables} (hI : P.Inv M S t)
    (hH : ∀ e ∈ t.hash, e ∈ t'.hash) (hP : ∀ e ∈ t.prog, e ∈ t'.prog)
    (hS : ∀ m ∈ t.signed, m ∈ t'.signed)
    (hf : ∀ d ∈ P.digs M t, P.DigFresh M t t' d) (hc : ∀ c1 ∈ P.c1s M t, P.C1Fresh M t t' c1)
    (hch : ∀ ch ∈ P.chs M t, P.ChFresh M t t' ch)
    (hu0 : ∀ s l δ δ' c c', ((Sum.inl (s, l, δ) : P.Key M), c) ∈ P.ents M t' →
      ((Sum.inl (s, l, δ') : P.Key M), c') ∈ P.ents M t' →
      ((Sum.inl (s, l, δ) : P.Key M), c) ∉ P.ents M t →
      ((Sum.inl (s, l, δ') : P.Key M), c') ∉ P.ents M t → c.1 = c'.1 → δ = δ')
    (hu1 : ∀ s dg dg' c c', (P.digKey M s dg, c) ∈ P.ents M t' →
      (P.digKey M s dg', c') ∈ P.ents M t' → (P.digKey M s dg, c) ∉ P.ents M t →
      (P.digKey M s dg', c') ∉ P.ents M t → c.1 = c'.1 → dg = dg')
    (hu2 : ∀ (k k' : P.C1Pt M) (c c' : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ P.ents M t' →
      ((Sum.inr (Sum.inr (Sum.inl k')) : P.Key M), c') ∈ P.ents M t' →
      ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∉ P.ents M t →
      ((Sum.inr (Sum.inr (Sum.inl k')) : P.Key M), c') ∉ P.ents M t → c.2.1 = c'.2.1 → k = k')
    (hu3 : ∀ (k k' : P.C2Pt) (c c' : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ P.ents M t' →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k'))) : P.Key M), c') ∈ P.ents M t' →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∉ P.ents M t →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k'))) : P.Key M), c') ∉ P.ents M t →
      c.2.2.1 = c'.2.2.1 → k = k')
    (hh1 : ∀ (k : P.C1Pt M) (c : P.Ch), ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ t'.hash →
      ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∉ t.hash → ¬ P.VoleBad M S t' k c.2.1)
    (hh2 : ∀ (k : P.C2Pt) (c : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ t'.hash →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∉ t.hash →
      ¬ P.CBad M S t' k c.2.2.1)
    (hh3 : ∀ (k : P.C3Pt) (c : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : P.Key M), c) ∈ t'.hash →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : P.Key M), c) ∉ t.hash →
      ¬ P.DBad M S t' k c.2.2.2)
    (hp1 : ∀ (k : P.C1Pt M) (c : P.Ch), ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ t'.prog →
      ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∉ t.prog → k.2.1 ∈ t'.signed)
    (hp2 : ∀ (k : P.C2Pt) (c : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ t'.prog →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∉ t.prog →
      ∀ (k₁ : P.C1Pt M) (c₁ : P.Ch),
        ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c₁) ∈ P.ents M t' → c₁.2.1 = k.1 →
        ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c₁) ∈ t'.prog)
    (hp3 : ∀ (k : P.C3Pt) (c : P.Ch),
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : P.Key M), c) ∈ t'.prog →
      ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : P.Key M), c) ∉ t.prog →
      ∀ (k₂ : P.C2Pt) (c₂ : P.Ch),
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c₂) ∈ P.ents M t' →
        c₂.2.2.1 = k.1 → ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c₂) ∈ t'.prog) :
    P.Inv M S t' := by
  have hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t' := by
    intro e he
    simp only [ents, List.mem_append] at he ⊢
    exact he.imp (hH e) (hP e)
  have hsubp : ∀ {k : P.Key M} {c : P.Ch}, (k, c) ∈ t.prog → (k, c) ∈ P.ents M t := by
    intro k c h
    simp only [ents, List.mem_append]
    exact Or.inr h
  have hsubh : ∀ {k : P.Key M} {c : P.Ch}, (k, c) ∈ t.hash → (k, c) ∈ P.ents M t := by
    intro k c h
    simp only [ents, List.mem_append]
    exact Or.inl h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s l dv δ δ' ⟨c, hc, hc1⟩ ⟨c', hc', hc1'⟩
    by_cases o1 : ((Sum.inl (s, l, δ) : P.Key M), c) ∈ P.ents M t <;>
      by_cases o2 : ((Sum.inl (s, l, δ') : P.Key M), c') ∈ P.ents M t
    · exact hI.uLeaf s l dv δ δ' ⟨c, o1, hc1⟩ ⟨c', o2, hc1'⟩
    · exact (hf c.1 (P.mem_digs_of_ent M o1 (by simp [entDigs])) _ hc' o2 (by simp [clsOf])
        (hc1'.trans hc1.symm)).elim
    · exact (hf c'.1 (P.mem_digs_of_ent M o2 (by simp [entDigs])) _ hc o1 (by simp [clsOf])
        (hc1.trans hc1'.symm)).elim
    · exact hu0 s l δ δ' c c' hc hc' o1 o2 (hc1.trans hc1'.symm)
  · rintro s dig dg dg' ⟨c, hc, hc1⟩ ⟨c', hc', hc1'⟩
    by_cases o1 : (P.digKey M s dg, c) ∈ P.ents M t <;>
      by_cases o2 : (P.digKey M s dg', c') ∈ P.ents M t
    · exact hI.uDig s dig dg dg' ⟨c, o1, hc1⟩ ⟨c', o2, hc1'⟩
    · exact (hf c.1 (P.mem_digs_of_ent M o1 (by simp [entDigs, digKey])) _ hc' o2
        (by simp [clsOf, digKey]) (hc1'.trans hc1.symm)).elim
    · exact (hf c'.1 (P.mem_digs_of_ent M o2 (by simp [entDigs, digKey])) _ hc o1
        (by simp [clsOf, digKey]) (hc1.trans hc1'.symm)).elim
    · exact hu1 s dg dg' c c' hc hc' o1 o2 (hc1.trans hc1'.symm)
  · intro k k' c c' hm hm' hcc
    by_cases o1 : ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ P.ents M t <;>
      by_cases o2 : ((Sum.inr (Sum.inr (Sum.inl k')) : P.Key M), c') ∈ P.ents M t
    · exact hI.u1 k k' c c' o1 o2 hcc
    · exact absurd hcc.symm
        (hc c.2.1 (P.mem_c1s_of_ent M o1 (by simp [entC1s])) k' c' hm' o2)
    · exact absurd hcc
        (hc c'.2.1 (P.mem_c1s_of_ent M o2 (by simp [entC1s])) k c hm o1)
    · exact hu2 k k' c c' hm hm' o1 o2 hcc
  · intro k k' c c' hm hm' hcc
    by_cases o1 : ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ P.ents M t <;>
      by_cases o2 : ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k'))) : P.Key M), c') ∈ P.ents M t
    · exact hI.u2 k k' c c' o1 o2 hcc
    · exact absurd hcc.symm
        (hch c.2.2.1 (P.mem_chs_of_ent M o1 (by simp [entChs])) k' c' hm' o2)
    · exact absurd hcc
        (hch c'.2.2.1 (P.mem_chs_of_ent M o2 (by simp [entChs])) k c hm o1)
    · exact hu3 k k' c c' hm hm' o1 o2 hcc
  · intro k c h
    by_cases ho : ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ t.prog
    · exact hS _ (hI.prog1 k c ho)
    · exact hp1 k c h ho
  · intro k c h k₁ c₁ h₁ hk
    by_cases ho : ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ t.prog
    · by_cases o1 : ((Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M), c₁) ∈ P.ents M t
      · exact hP _ (hI.prog2 k c ho k₁ c₁ o1 hk)
      · exact absurd hk
          (hc k.1 (P.mem_c1s_of_ent M (hsubp ho) (by simp [entC1s])) k₁ c₁ h₁ o1)
    · exact hp2 k c h ho k₁ c₁ h₁ hk
  · intro k c h k₂ c₂ h₂ hk
    by_cases ho : ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))  : P.Key M), c) ∈ t.prog
    · by_cases o2 : ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M), c₂) ∈ P.ents M t
      · exact hP _ (hI.prog3 k c ho k₂ c₂ o2 hk)
      · exact absurd hk
          (hch k.1 (P.mem_chs_of_ent M (hsubp ho) (by simp [entChs])) k₂ c₂ h₂ o2)
    · exact hp3 k c h ho k₂ c₂ h₂ hk
  · intro k c h
    by_cases ho : ((Sum.inr (Sum.inr (Sum.inl k)) : P.Key M), c) ∈ t.hash
    · have hdg : k.2.2.2.1 ∈ P.digs M t :=
        P.mem_digs_of_ent M (hsubh ho) (by simp [entDigs])
      exact fun hb => hI.hash1 k c ho
        ((P.voleBad_ext M hold hf (k := k) (hf _ hdg) c.2.1).mp hb)
    · exact hh1 k c h ho
  · intro k c h
    by_cases ho : ((Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) : P.Key M), c) ∈ t.hash
    · have hk1 : k.1 ∈ P.c1s M t := P.mem_c1s_of_ent M (hsubh ho) (by simp [entC1s])
      exact fun hb => hI.hash2 k c ho
        ((P.cBad_ext M hold hf (k := k) (hc _ hk1) c.2.2.1).mp hb)
    · exact hh2 k c h ho
  · intro k c h
    by_cases ho : ((Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))  : P.Key M), c) ∈ t.hash
    · have hk1 : k.1 ∈ P.chs M t := P.mem_chs_of_ent M (hsubh ho) (by simp [entChs])
      exact fun hb => hI.hash3 k c ho
        ((P.dBad_ext M hold hf hc (k := k) (hch _ hk1) c.2.2.2).mp hb)
    · exact hh3 k c h ho

/-- A fresh hash answer that is not bad keeps the invariant. -/
theorem inv_hash {x : P.R.Y} {t : (P.protocol M).Tables} (hI : P.Inv M S t) (k : P.Key M)
    (c : P.Ch) (hbad : P.Bad M S x t k c = false) :
    P.Inv M S { t with hash := t.hash ++ [(k, c)] } := by
  have b0 : P.clsOf M k ≤ 1 → c.1 ∉ P.digs M t := by
    intro h
    rcases k with k | k | k | k | k
    · simpa [Bad] using hbad
    · simpa [Bad] using hbad
    all_goals simp [clsOf] at h
  have b1 : ∀ k₁, k = (Sum.inr (Sum.inr (Sum.inl k₁)) : P.Key M) →
      c.2.1 ∉ P.c1s M t ∧ ¬ P.VoleBad M S t k₁ c.2.1 := by
    rintro k₁ rfl
    simpa [Bad, not_or] using hbad
  have b2 : ∀ k₂, k = (Sum.inr (Sum.inr (Sum.inr (Sum.inl k₂))) : P.Key M) →
      c.2.2.1 ∉ P.chs M t ∧ ¬ P.CBad M S t k₂ c.2.2.1 := by
    rintro k₂ rfl
    simp only [Bad, decide_eq_false_iff_not, not_or] at hbad
    exact ⟨hbad.1, fun h => hbad.2 ⟨hI.u1, h⟩⟩
  have b3 : ∀ k₃, k = (Sum.inr (Sum.inr (Sum.inr (Sum.inr k₃))) : P.Key M) →
      ¬ P.DBad M S t k₃ c.2.2.2 := by
    rintro k₃ rfl
    simp only [Bad, decide_eq_false_iff_not] at hbad
    exact fun h => hbad ⟨hI.u1, hI.u2, h⟩
  have hfresh : ∀ q, q ∈ P.ents M { t with hash := t.hash ++ [(k, c)] } →
      q ∉ P.ents M t → q = (k, c) := fun q hq hn =>
    ((P.mem_ents_hash M).mp hq).resolve_left hn
  have hold : ∀ e ∈ P.ents M t, e ∈ P.ents M { t with hash := t.hash ++ [(k, c)] } :=
    fun e he => (P.mem_ents_hash M).mpr (Or.inl he)
  have hf : ∀ d ∈ P.digs M t, P.DigFresh M t { t with hash := t.hash ++ [(k, c)] } d := by
    intro d hd e he hne hcls
    have := hfresh e he hne
    subst this
    exact fun h => b0 hcls (h ▸ hd)
  have hc : ∀ c1 ∈ P.c1s M t, P.C1Fresh M t { t with hash := t.hash ++ [(k, c)] } c1 := by
    intro c1 hc1 k' c' he hne
    have := Prod.mk.inj (hfresh _ he hne)
    obtain ⟨hk, rfl⟩ := this
    exact fun h => (b1 k' hk.symm).1 (h ▸ hc1)
  have hch : ∀ ch ∈ P.chs M t, P.ChFresh M t { t with hash := t.hash ++ [(k, c)] } ch := by
    intro ch hch k' c' he hne
    have := Prod.mk.inj (hfresh _ he hne)
    obtain ⟨hk, rfl⟩ := this
    exact fun h => (b2 k' hk.symm).1 (h ▸ hch)
  refine P.inv_extend M hI (fun e he => List.mem_append_left _ he) (fun e he => he)
    (fun m hm => hm) hf hc hch ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun k' c' h ho => absurd h ho)
    (fun k' c' h ho => absurd h ho) (fun k' c' h ho => absurd h ho)
  · intro s' l δ δ' c₁ c₂ h1 h2 o1 o2 _
    have := (hfresh _ h1 o1).trans (hfresh _ h2 o2).symm
    simpa using congrArg Prod.fst this
  · intro s' dg dg' c₁ c₂ h1 h2 o1 o2 _
    have := (hfresh _ h1 o1).trans (hfresh _ h2 o2).symm
    simpa [digKey] using congrArg Prod.fst this
  · intro k₁ k₂ c₁ c₂ h1 h2 o1 o2 _
    have := (hfresh _ h1 o1).trans (hfresh _ h2 o2).symm
    simpa using congrArg Prod.fst this
  · intro k₁ k₂ c₁ c₂ h1 h2 o1 o2 _
    have := (hfresh _ h1 o1).trans (hfresh _ h2 o2).symm
    simpa using congrArg Prod.fst this
  · intro k₁ c₁ h ho
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact absurd h ho
    · obtain ⟨hk, rfl⟩ := Prod.mk.inj h
      have hd : P.DigFresh M t { t with hash := t.hash ++ [(k, c₁)] } k₁.2.2.2.1 := by
        intro e he hne hcls
        have := hfresh e he hne
        subst this
        simp [clsOf, ← hk] at hcls
      exact fun hb => (b1 k₁ hk.symm).2
        ((P.voleBad_ext M hold hf (k := k₁) hd c₁.2.1).mp hb)
  · intro k₁ c₁ h ho
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact absurd h ho
    · obtain ⟨hk, rfl⟩ := Prod.mk.inj h
      have hc' : P.C1Fresh M t { t with hash := t.hash ++ [(k, c₁)] } k₁.1 := by
        intro k' c' he hne
        have := Prod.mk.inj (hfresh _ he hne)
        simp [← hk] at this
      exact fun hb => (b2 k₁ hk.symm).2
        ((P.cBad_ext M hold hf (k := k₁) hc' c₁.2.2.1).mp hb)
  · intro k₁ c₁ h ho
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact absurd h ho
    · obtain ⟨hk, rfl⟩ := Prod.mk.inj h
      have hch' : P.ChFresh M t { t with hash := t.hash ++ [(k, c₁)] } k₁.1 := by
        intro k' c' he hne
        have := Prod.mk.inj (hfresh _ he hne)
        simp [← hk] at this
      exact fun hb => (b3 k₁ hk.symm)
        ((P.dBad_ext M hold hf hc (k := k₁) hch' c₁.2.2.2).mp hb)

omit [DecidableEq M] in
/-- A first-challenge point of an attempt for the message `m` carries `m`. -/
theorem entKey_c1_msg {y : P.R.Y} {m : M} {s : P.Salt} {seed : P.LeafIdx → P.B.Leaf}
    {c : P.L.Corr} {uH vH : P.C1 → Fin P.kc → K} {d : Fin P.R.n → F}
    {a : P.R.Chal → Fin P.R.d → K} {v : P.Vals} {i : Fin P.nEnt} {k : P.C1Pt M}
    (h : P.entKey M y m s seed c uH vH d a v i = .inr (.inr (.inl k))) : k.2.1 = m := by
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e => simp [entKey] at h
    | right b =>
      match b with
      | 0 => simp [entKey, digKey] at h
      | 1 =>
        have h' : (y, m, s, P.comOf v, c) = k := by simpa [entKey, c1Key, midPos] using h
        exact (congrArg (fun x => x.2.1) h').symm
      | 2 => simp [entKey, c2Key] at h
  | right k' => simp [entKey, c3Key] at h

omit [DecidableEq M] in
/-- A second-challenge point of an attempt carries the first challenge of the attempt. -/
theorem entKey_c2_c1 {y : P.R.Y} {m : M} {s : P.Salt} {seed : P.LeafIdx → P.B.Leaf}
    {c : P.L.Corr} {uH vH : P.C1 → Fin P.kc → K} {d : Fin P.R.n → F}
    {a : P.R.Chal → Fin P.R.d → K} {v : P.Vals} {i : Fin P.nEnt} {k : P.C2Pt}
    (h : P.entKey M y m s seed c uH vH d a v i = .inr (.inr (.inr (.inl k)))) :
    k.1 = P.c1Of v := by
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e => simp [entKey] at h
    | right b =>
      match b with
      | 0 => simp [entKey, digKey] at h
      | 1 => simp [entKey, c1Key] at h
      | 2 =>
        have h' : (P.c1Of v, uH (P.c1Of v), vH (P.c1Of v), d) = k := by
          simpa [entKey, c2Key, midPos] using h
        exact (congrArg Prod.fst h').symm
  | right k' => simp [entKey, c3Key] at h

omit [DecidableEq M] in
/-- A third-challenge point of an attempt carries the second challenge of the attempt. -/
theorem entKey_c3_ch {y : P.R.Y} {m : M} {s : P.Salt} {seed : P.LeafIdx → P.B.Leaf}
    {c : P.L.Corr} {uH vH : P.C1 → Fin P.kc → K} {d : Fin P.R.n → F}
    {a : P.R.Chal → Fin P.R.d → K} {v : P.Vals} {i : Fin P.nEnt} {k : P.C3Pt}
    (h : P.entKey M y m s seed c uH vH d a v i = .inr (.inr (.inr (.inr k)))) :
    k.1 = P.chOf v := by
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e => simp [entKey] at h
    | right b =>
      match b with
      | 0 => simp [entKey, digKey] at h
      | 1 => simp [entKey, c1Key] at h
      | 2 => simp [entKey, c2Key] at h
  | right k' =>
    have h' : (P.chOf v, a (P.chOf v), k') = k := by simpa [entKey, c3Key, c3Pos] using h
    exact (congrArg Prod.fst h').symm

omit [DecidableEq M] in
/-- The entries of a simulated attempt are the entries of one attempt at fixed salt, leaf seeds
and messages, and contain the three middle entries when there is one. -/
theorem simAt_spec (y : P.R.Y) (m : M) (e : P.Vals) (s : P.SimRand) :
    ∃ (sa : P.Salt) (seed : P.LeafIdx → P.B.Leaf) (z : P.Msgs),
      ∀ q ∈ (P.simAt M y m e s).1, (∃ i, q = (P.zKey M y m sa seed z e i, e i)) ∧
        ∀ b : Fin 3, (P.zKey M y m sa seed z e (P.midPos b), e (P.midPos b)) ∈
          (P.simAt M y m e s).1 := by
  unfold simAt viewAt
  generalize P.simMsgs y (P.hidD s.1 e) (P.c1Of e) (P.chOf e)
    (P.fillHid (P.hidD s.1 e) (P.leavesOf s.1) s.2.2) = z
  refine ⟨s.2.1, fun l => P.B.leaf s.1 l.1 l.2, z, ?_⟩
  rcases hh : P.hidOf s.1 e with _ | i
  · simp
  · intro q hq
    simp only at hq ⊢
    refine ⟨?_, fun b => ?_⟩
    · simp only [List.mem_map, List.mem_filter] at hq
      obtain ⟨i', _, rfl⟩ := hq
      exact ⟨i', rfl⟩
    · simp only [List.mem_map, List.mem_filter]
      exact ⟨P.midPos b, ⟨List.mem_finRange _, by simp [pubAt, midPos]⟩, rfl⟩

/-- A simulated signing attempt whose programmed entries are not bad keeps the
invariant. -/
theorem inv_sign {x : P.R.Y} {t : (P.protocol M).Tables} (hI : P.Inv M S t) (b : Bool) (m : M)
    (e : P.Vals) (s : (P.protocol M).SimRand)
    (hbad : ∀ q ∈ (P.simAt M x m e s).1, P.Bad M S x t q.1 q.2 = false) :
    P.Inv M S { (programAll t b (P.simAt M x m e s).1).1 with signed := t.signed ++ [m] } := by
  obtain ⟨sa, seed, z, hspec⟩ := P.simAt_spec M x m e s
  obtain ⟨hh, -, -, hpre, hsub⟩ := programAll_tables t b (P.simAt M x m e s).1
  have hents : ∀ q, q ∈ P.ents M { (programAll t b (P.simAt M x m e s).1).1 with
      signed := t.signed ++ [m] } → q ∈ P.ents M t ∨ q ∈ (P.simAt M x m e s).1 := by
    intro q hq
    simp only [ents, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · rw [hh] at hq
      exact Or.inl (Or.inl hq)
    · rcases hsub q hq with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hsplit : ∀ q, q ∈ P.ents M { (programAll t b (P.simAt M x m e s).1).1 with
      signed := t.signed ++ [m] } → q ∈ P.ents M t ∨
        q ∈ (programAll t b (P.simAt M x m e s).1).1.prog := by
    intro q hq
    simp only [ents, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · rw [hh] at hq
      exact Or.inl (Or.inl hq)
    · exact Or.inr hq
  have hsame : ∀ q ∈ (P.simAt M x m e s).1, ∀ q' ∈ (P.simAt M x m e s).1,
      P.idxOf M q.1 = P.idxOf M q'.1 → q = q' := by
    intro q hq q' hq' hidx
    obtain ⟨i, rfl⟩ := (hspec q hq).1
    obtain ⟨i', rfl⟩ := (hspec q' hq').1
    simp only [zKey, idxOf_entKey] at hidx
    subst hidx
    rfl
  have hc1mid : ∀ q ∈ (P.simAt M x m e s).1, P.c1Of e ∉ P.c1s M t := by
    intro q hq
    have hm := (hspec q hq).2 1
    have hb := hbad _ hm
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, P.zKey M x m sa seed z e (P.midPos 1) =
        .inr (.inr (.inl k₁)) :=
      ⟨(x, m, sa, P.comOf e, z.1), by simp [zKey, entKey, midPos, c1Key]⟩
    rw [hk₁] at hb
    simp only [Bad, decide_eq_false_iff_not, not_or] at hb
    exact hb.1
  have hchmid : ∀ q ∈ (P.simAt M x m e s).1, P.chOf e ∉ P.chs M t := by
    intro q hq
    have hm := (hspec q hq).2 2
    have hb := hbad _ hm
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, P.zKey M x m sa seed z e (P.midPos 2) =
        .inr (.inr (.inr (.inl k₂))) :=
      ⟨(P.c1Of e, z.2.1, z.2.2.1, z.2.2.2.1), by simp [zKey, entKey, midPos, c2Key]⟩
    rw [hk₂] at hb
    simp only [Bad, decide_eq_false_iff_not, not_or] at hb
    exact hb.1
  refine P.inv_extend M hI ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simpa [hh] using hq
  · intro q hq
    exact hpre.subset hq
  · intro m' hm'
    exact List.mem_append_left _ hm'
  · intro d hd q hq hne hcls
    rcases hents q hq with h | h
    · exact absurd h hne
    · have hb := hbad q h
      rcases q with ⟨k, c⟩
      rcases k with k | k | k | k | k
      · simp only [Bad, decide_eq_false_iff_not] at hb
        exact fun hcd => hb (hcd ▸ hd)
      · simp only [Bad, decide_eq_false_iff_not] at hb
        exact fun hcd => hb (hcd ▸ hd)
      all_goals simp [clsOf] at hcls
  · intro c1 hc1 k c hm ho
    rcases hents _ hm with h | h
    · exact absurd h ho
    · have hb := hbad _ h
      simp only [Bad, decide_eq_false_iff_not, not_or] at hb
      exact fun hcc => hb.1 (hcc ▸ hc1)
  · intro ch hch k c hm ho
    rcases hents _ hm with h | h
    · exact absurd h ho
    · have hb := hbad _ h
      simp only [Bad, decide_eq_false_iff_not, not_or] at hb
      exact fun hcc => hb.1 (hcc ▸ hch)
  · intro s' l δ δ' c c' h1 h2 o1 o2 _
    rcases hents _ h1 with h1 | h1
    · exact absurd h1 o1
    rcases hents _ h2 with h2 | h2
    · exact absurd h2 o2
    simpa using congrArg Prod.fst (hsame _ h1 _ h2 (by simp [idxOf]))
  · intro s' dg dg' c c' h1 h2 o1 o2 _
    rcases hents _ h1 with h1 | h1
    · exact absurd h1 o1
    rcases hents _ h2 with h2 | h2
    · exact absurd h2 o2
    simpa [digKey] using congrArg Prod.fst (hsame _ h1 _ h2 (by simp [idxOf, digKey]))
  · intro k k' c c' h1 h2 o1 o2 _
    rcases hents _ h1 with h1 | h1
    · exact absurd h1 o1
    rcases hents _ h2 with h2 | h2
    · exact absurd h2 o2
    simpa using congrArg Prod.fst (hsame _ h1 _ h2 (by simp [idxOf]))
  · intro k k' c c' h1 h2 o1 o2 _
    rcases hents _ h1 with h1 | h1
    · exact absurd h1 o1
    rcases hents _ h2 with h2 | h2
    · exact absurd h2 o2
    simpa using congrArg Prod.fst (hsame _ h1 _ h2 (by simp [idxOf]))
  · intro k c hm ho
    exact absurd (by simpa [hh] using hm) ho
  · intro k c hm ho
    exact absurd (by simpa [hh] using hm) ho
  · intro k c hm ho
    exact absurd (by simpa [hh] using hm) ho
  · intro k c hm ho
    rcases hsub _ hm with h | h
    · exact absurd h ho
    · obtain ⟨i, hi⟩ := (hspec _ h).1
      simp only [Prod.mk.injEq, zKey] at hi
      have := P.entKey_c1_msg M hi.1.symm
      simp [this]
  · intro k c hm ho k₁ c₁ h₁ hk
    rcases hsub _ hm with h | h
    · exact absurd h ho
    · obtain ⟨i, hi⟩ := (hspec _ h).1
      simp only [Prod.mk.injEq, zKey] at hi
      have hk1 := P.entKey_c2_c1 M hi.1.symm
      rcases hsplit _ h₁ with h₁ | h₁
      · refine absurd ?_ (hc1mid _ h)
        rw [← hk1, ← hk]
        exact P.mem_c1s_of_ent M h₁ (by simp [entC1s])
      · exact h₁
  · intro k c hm ho k₂ c₂ h₂ hk
    rcases hsub _ hm with h | h
    · exact absurd h ho
    · obtain ⟨i, hi⟩ := (hspec _ h).1
      simp only [Prod.mk.injEq, zKey] at hi
      have hk1 := P.entKey_c3_ch M hi.1.symm
      rcases hsplit _ h₂ with h₂ | h₂
      · refine absurd ?_ (hchmid _ h)
        rw [← hk1, ← hk]
        exact P.mem_chs_of_ent M h₂ (by simp [entChs])
      · exact h₂

/-- **The invariant of the reachable states.** The reachable states without the extraction
flag satisfy the invariant. -/
theorem inv_of_reach {N : ℕ} {x : P.R.Y} {s : SLState (P.protocol M)}
    (h : SLReach N (P.Bad M S) x s) (hf : s.2 = false) : P.Inv M S s.1.1 := by
  induction h with
  | empty => exact P.inv_empty M S
  | step s d o hs hsz ho ih =>
    obtain ⟨⟨t, b⟩, β⟩ := s
    cases d with
    | inl k =>
      simp only [toOracle, slStep, slHashStep] at ho
      split at ho
      · simp only [Step.toPMF, PMF.support_pure, Set.mem_singleton_iff] at ho
        subst ho
        exact ih hf
      · simp only [Step.toPMF, PMF.support_map, Set.mem_image] at ho
        obtain ⟨c, -, rfl⟩ := ho
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
        have hbad : P.Bad M S x t k c = false := hf.2.resolve_left (not_not.mpr hsz)
        exact P.inv_hash M (ih hf.1) k c hbad
    | inr m =>
      simp only [toOracle, slStep, Step.toPMF] at ho
      obtain ⟨e, s', rfl⟩ := mem_support_sampleVec ho
      simp only [slSignOut, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hf
      have hI := ih hf.1.1
      have hany := hf.2.resolve_left (not_not.mpr hsz)
      have hsim : ∀ (look : P.Key M → Option P.Ch) (y : P.R.Y) (m : M) (e : P.Vals)
          (s : P.SimRand), (P.protocol M).simTrace look y m e s = ([], P.simAt M y m e s) :=
        fun look y m e s =>
          Protocol.simTrace_of_simKey_none (G := P.protocol M) (fun _ _ => rfl) look e
      simp only [hsim, hashAll_nil (G := P.protocol M), List.any_eq_false,
        Bool.not_eq_true] at hany
      simp only [slSignOut, simSignOut, traceOut, programOut, hsim,
        hashAll_nil (G := P.protocol M)]
      exact P.inv_sign M hI b m e s' hany

/-! ## The extractor -/

variable (S) in
/-- **The straight-line extractor.** It reads the verifier's values of the forgery from the
tables and decodes the masked witness of the forgery plus the witness rows of the slope of
its first-challenge point. -/
noncomputable def ext (x : P.R.Y) (t : (P.protocol M).Tables) (f : (P.protocol M).Forgery) :
    P.R.X :=
  match verifyVals t.lookup x f.1 f.2 (P.nO + 4) [] with
  | some vs =>
    P.R.dec x (f.2.d + S.projW
      (P.slopeU S (P.leavesT M t f.2.salt (P.vCom vs)) f.2.corr))
  | none => Classical.arbitrary _

/-- A successful lookup returns an entry of the hash table or of the programmed table. -/
theorem lookup_cases {t : (P.protocol M).Tables} {k : P.Key M} {c : P.Ch}
    (h : t.lookup k = some c) : (k, c) ∈ t.hash ∨ (k, c) ∈ t.prog := by
  let _ := (P.protocol M).decKey
  unfold Protocol.Tables.lookup at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact Or.inr (mem_of_lookupIn_eq_some h)
  · exact Or.inl (mem_of_lookupIn_eq_some h)
omit [DecidableEq M] in
/-- The point read by the verifier before the digest, at a position below `nO`. -/
theorem vkey_open {y : P.R.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} (h : vs.length < P.nO) :
    P.vkey M y m σ vs = .inl (σ.salt, (P.openEq (P.decode σ.c3) ⟨vs.length, h⟩).val,
      P.B.recon (P.decode σ.c3) σ.opening (P.openEq (P.decode σ.c3) ⟨vs.length, h⟩).val.1
        (P.openEq (P.decode σ.c3) ⟨vs.length, h⟩).val.2) := by
  unfold vkey
  grind

omit [DecidableEq M] in
/-- The point read by the verifier after the opened leaves: the digest. -/
theorem vkey_dig {y : P.R.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} (h : vs.length = P.nO) :
    P.vkey M y m σ vs = P.digKey M σ.salt (P.vDigs σ vs) := by
  unfold vkey
  grind

omit [DecidableEq M] in
/-- The point read by the verifier after the digest: the first challenge. -/
theorem vkey_c1 {y : P.R.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} (h : vs.length = P.nO + 1) :
    P.vkey M y m σ vs = P.c1Key M y m σ.salt (P.vCom vs) σ.corr := by
  unfold vkey
  grind

omit [DecidableEq M] in
/-- The point read by the verifier after the first challenge: the second challenge. -/
theorem vkey_c2 {y : P.R.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} (h : vs.length = P.nO + 2) :
    P.vkey M y m σ vs = P.c2Key M (P.vC1 vs) σ.uH (P.vVH σ (P.vC1 vs)) σ.d := by
  unfold vkey
  grind

omit [DecidableEq M] in
/-- The point read by the verifier after the second challenge: the third challenge. -/
theorem vkey_c3 {y : P.R.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} (h : vs.length = P.nO + 3) :
    P.vkey M y m σ vs = P.c3Key M (P.vCh vs) σ.a σ.ctr := by
  unfold vkey
  grind

/-- The digest read is unchanged by a longer prefix. -/
theorem vCom_take (vs : List P.Ch) {n : ℕ} (h : P.nO < n) : P.vCom (vs.take n) = P.vCom vs := by
  simp [vCom, h]

/-- The first challenge read is unchanged by a longer prefix. -/
theorem vC1_take (vs : List P.Ch) {n : ℕ} (h : P.nO + 1 < n) :
    P.vC1 (vs.take n) = P.vC1 vs := by
  simp [vC1, h]

/-- The second challenge read is unchanged by a longer prefix. -/
theorem vCh_take (vs : List P.Ch) {n : ℕ} (h : P.nO + 2 < n) :
    P.vCh (vs.take n) = P.vCh vs := by
  simp [vCh, h]

/-- The leaf digests read are unchanged by a prefix covering the opened leaves. -/
theorem vDigs_take (σ : P.Sig) (vs : List P.Ch) {n : ℕ} (h : P.nO ≤ n) :
    P.vDigs σ (vs.take n) = P.vDigs σ vs := by
  funext l
  unfold vDigs
  split_ifs with hl
  · rfl
  · have := ((P.openEq (P.decode σ.c3)).symm ⟨l, hl⟩).isLt
    simp [show ((P.openEq (P.decode σ.c3)).symm ⟨l, hl⟩ : ℕ) < n by omega]

/-- A visible digest entry of the digest `dig` with unique leaf digests gives the recovered
leaf digests. -/
theorem preDig_of {t : (P.protocol M).Tables} (hu : ∀ s dig dg dg', P.PreDig M t s dig dg →
    P.PreDig M t s dig dg' → dg = dg') {s : P.Salt} {dig : P.Dig} {dg : P.LeafIdx → P.Dig}
    (h : P.PreDig M t s dig dg) : P.preDig M t s dig = some dg := by
  unfold preDig
  have h' : ∃ dg, P.PreDig M t s dig dg := ⟨dg, h⟩
  rw [dite_eq_left h']
  exact congrArg some (hu _ _ _ _ h'.choose_spec h)

/-- A visible commitment entry with a unique leaf seed gives the recovered leaf seed. -/
theorem preLeaf_of {t : (P.protocol M).Tables} (hu : ∀ s l dv δ δ', P.PreLeaf M t s l dv δ →
    P.PreLeaf M t s l dv δ' → δ = δ') {s : P.Salt} {l : P.LeafIdx} {dv : P.Dig}
    {δ : P.B.Leaf} (h : P.PreLeaf M t s l dv δ) : P.preLeaf M t s l dv = some δ := by
  unfold preLeaf
  have h' : ∃ δ, P.PreLeaf M t s l dv δ := ⟨δ, h⟩
  rw [dite_eq_left h']
  exact congrArg some (hu _ _ _ _ _ h'.choose_spec h)

omit [DecidableEq M] in
/-- The point read at a position `n` below `nO`. -/
theorem vkey_open' {y : P.R.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} {n : ℕ} (h : n < P.nO)
    (hn : vs.length = n) : P.vkey M y m σ vs = .inl (σ.salt,
      (P.openEq (P.decode σ.c3) ⟨n, h⟩).val,
      P.B.recon (P.decode σ.c3) σ.opening (P.openEq (P.decode σ.c3) ⟨n, h⟩).val.1
        (P.openEq (P.decode σ.c3) ⟨n, h⟩).val.2) := by
  subst hn
  exact P.vkey_open M h

/-- An opened leaf of a verifier's read has a visible commitment entry. -/
theorem opened_preLeaf {x : P.R.Y} {m : M} {t : (P.protocol M).Tables} {σ : P.Sig}
    {rest : List P.Ch}
    (hlook : ∀ k (hk : k < rest.length), t.lookup (P.vkey M x m σ (rest.take k)) = some rest[k])
    (hlen : rest.length = P.nO + 4) (l : P.LeafIdx) (h : l.2 ≠ P.decode σ.c3 l.1) :
    P.PreLeaf M t σ.salt l (P.vDigs σ rest l)
      (P.B.recon (P.decode σ.c3) σ.opening l.1 l.2) := by
  have hk : ((P.openEq (P.decode σ.c3)).symm ⟨l, h⟩ : ℕ) < rest.length := by
    have := ((P.openEq (P.decode σ.c3)).symm ⟨l, h⟩).isLt
    omega
  have h1 := hlook _ hk
  rw [P.vkey_open' M ((P.openEq (P.decode σ.c3)).symm ⟨l, h⟩).isLt
    (by simp only [List.length_take]; omega), Fin.eta, Equiv.apply_symm_apply] at h1
  refine ⟨rest[((P.openEq (P.decode σ.c3)).symm ⟨l, h⟩ : ℕ)], ?_, ?_⟩
  · rcases P.lookup_cases M h1 with h' | h'
    · exact List.mem_append.mpr (Or.inl h')
    · exact List.mem_append.mpr (Or.inr h')
  · unfold vDigs
    rw [dite_eq_right h]
    simp [List.getElem?_eq_getElem hk]

/-- A verifier's read with the invariant recovers the hidden leaves of the signature as an
accepted hidden index with the verifier's vector. -/
theorem hid_good {x : P.R.Y} {m : M} {t : (P.protocol M).Tables} (hI : P.Inv M S t)
    {σ : P.Sig} {rest : List P.Ch}
    (hlook : ∀ k (hk : k < rest.length), t.lookup (P.vkey M x m σ (rest.take k)) = some rest[k])
    (hlen : rest.length = P.nO + 4) :
    P.decode σ.c3 ∈ P.hidA M t σ.salt (P.vCom rest) ∧
      P.qOf M t σ.salt (P.vCom rest) σ.corr (P.decode σ.c3) = P.vQ σ := by
  have hdig : P.PreDig M t σ.salt (P.vCom rest) (P.vDigs σ rest) := by
    have h2 := hlook P.nO (by omega)
    rw [P.vkey_dig M (by simp only [List.length_take]; omega), P.vDigs_take σ rest le_rfl] at h2
    refine ⟨rest[P.nO]'(by omega), ?_, ?_⟩
    · rcases P.lookup_cases M h2 with h' | h'
      · exact List.mem_append.mpr (Or.inl h')
      · exact List.mem_append.mpr (Or.inr h')
    · simp [vCom, List.getElem?_eq_getElem (show P.nO < rest.length by omega)]
  have hpd := P.preDig_of M hI.uDig hdig
  have hopen : ∀ l : P.LeafIdx, ∀ h : l.2 ≠ P.decode σ.c3 l.1,
      P.preLeaf M t σ.salt l (P.vDigs σ rest l) =
        some (P.B.recon (P.decode σ.c3) σ.opening l.1 l.2) :=
    fun l h => P.preLeaf_of M hI.uLeaf (P.opened_preLeaf M hlook hlen l h)
  refine ⟨⟨P.vDigs σ rest, hpd, fun l h => by rw [hopen l h]; rfl⟩, ?_⟩
  unfold qOf vQ
  refine P.L.outQ_congr _ _ _ _ fun j x hx => ?_
  unfold leavesT vLeaves
  simp only [hpd, hopen ⟨j, x⟩ hx]

/-- **Soundness of the extractor.** At a reachable state without the extraction flag, a
winning forgery gives a preimage, for an arithmetically sound relation. -/
theorem ext_sound (hA : P.R.ArithSound) {N : ℕ} (x : P.R.Y)
    (s : SLState (P.protocol M)) (f : (P.protocol M).Forgery) (hr : SLReach N (P.Bad M S) x s)
    (hf : s.2 = false) (hw : wins x (f, s.1) = true) :
    P.R.stmt (P.ext M S x s.1.1 f) = x := by
  have hI := P.inv_of_reach M hr hf
  obtain ⟨m, σ⟩ := f
  unfold wins at hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hsig, hv⟩ := hw
  split at hv
  · next vs hvv =>
    obtain ⟨rest, hvs, hlen, hlook⟩ := verifyVals_spec _ x m σ _ [] vs hvv
    simp only [List.nil_append] at hvs hlook
    subst vs
    change rest.length = P.nO + 4 at hlen
    change ∀ k (hk : k < rest.length), s.1.1.lookup (P.vkey M x m σ (rest.take k)) =
      some rest[k] at hlook
    change P.verify x σ rest = true at hv
    unfold verify at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hc3, hacc⟩, hqs⟩ := hv
    rw [List.getElem?_eq_getElem (show P.nO + 3 < rest.length by omega)] at hc3
    simp only [decide_eq_true_eq] at hc3
    have h2 := hlook P.nO (by omega)
    have h3 := hlook (P.nO + 1) (by omega)
    have h4 := hlook (P.nO + 2) (by omega)
    have h5 := hlook (P.nO + 3) (by omega)
    rw [P.vkey_dig M (by simp only [List.length_take]; omega), P.vDigs_take σ rest le_rfl] at h2
    rw [P.vkey_c1 M (by simp only [List.length_take]; omega), P.vCom_take rest (by omega)] at h3
    rw [P.vkey_c2 M (by simp only [List.length_take]; omega), P.vC1_take rest (by omega)] at h4
    rw [P.vkey_c3 M (by simp only [List.length_take]; omega), P.vCh_take rest (by omega)] at h5
    have eC1 : (rest[P.nO + 1]'(by omega)).2.1 = P.vC1 rest := by
      simp [vC1, List.getElem?_eq_getElem (show P.nO + 1 < rest.length by omega)]
    have eCh : (rest[P.nO + 2]'(by omega)).2.2.1 = P.vCh rest := by
      simp [vCh, List.getElem?_eq_getElem (show P.nO + 2 < rest.length by omega)]
    have np3 : ((P.c1Key M x m σ.salt (P.vCom rest) σ.corr), rest[P.nO + 1]'(by omega)) ∉
        s.1.1.prog := fun h => by
      have := hI.prog1 _ _ h
      simp [this] at hsig
    have hE3h : ((P.c1Key M x m σ.salt (P.vCom rest) σ.corr), rest[P.nO + 1]'(by omega)) ∈
        s.1.1.hash := by
      rcases P.lookup_cases M h3 with h | h
      · exact h
      · exact absurd h np3
    have np4 : ((P.c2Key M (P.vC1 rest) σ.uH (P.vVH σ (P.vC1 rest)) σ.d),
        rest[P.nO + 2]'(by omega)) ∉ s.1.1.prog := fun h =>
      np3 (hI.prog2 _ _ h _ _ (by simp only [ents, List.mem_append]; exact Or.inl hE3h) eC1)
    have hE4h : ((P.c2Key M (P.vC1 rest) σ.uH (P.vVH σ (P.vC1 rest)) σ.d),
        rest[P.nO + 2]'(by omega)) ∈ s.1.1.hash := by
      rcases P.lookup_cases M h4 with h | h
      · exact h
      · exact absurd h np4
    have np5 : ((P.c3Key M (P.vCh rest) σ.a σ.ctr), rest[P.nO + 3]'(by omega)) ∉
        s.1.1.prog := fun h =>
      np4 (hI.prog3 _ _ h _ _ (by simp only [ents, List.mem_append]; exact Or.inl hE4h) eCh)
    have hE5h : ((P.c3Key M (P.vCh rest) σ.a σ.ctr), rest[P.nO + 3]'(by omega)) ∈
        s.1.1.hash := by
      rcases P.lookup_cases M h5 with h | h
      · exact h
      · exact absurd h np5
    have hv1 := hI.hash1 _ _ hE3h
    have hv2 := hI.hash2 _ _ hE4h
    have hv3 := hI.hash3 _ _ hE5h
    rw [eC1] at hv1
    rw [eCh] at hv2
    rw [hc3] at hv3
    obtain ⟨hAi, hqi⟩ := P.hid_good M hI hlook hlen
    have hnb : ¬ P.BadHash S (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr (P.vC1 rest) :=
      fun hb => hv1 ⟨⟨_, hAi⟩, hb⟩
    have hvole : P.voleOK (P.vC1 rest) (P.qOf M s.1.1 σ.salt (P.vCom rest) σ.corr
        (P.decode σ.c3)) σ.uH (P.vVH σ (P.vC1 rest)) (P.L.delta (P.decode σ.c3)) := by
      unfold voleOK vVH
      rw [hqi]
      exact (sub_add_cancel _ _).symm
    have hcons : P.Consistent S (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr := by
      by_contra hnc
      exact hv3 ⟨(P.vC1 rest, σ.uH, P.vVH σ (P.vC1 rest), σ.d), _,
        (x, m, σ.salt, P.vCom rest, σ.corr), _, by
          simp only [ents, List.mem_append]; exact Or.inl hE4h, eCh, by
          simp only [ents, List.mem_append]; exact Or.inl hE3h, eC1, hacc,
          Or.inr ⟨hnb, hnc, hvole⟩⟩
    have hon : P.vQ σ = S.base (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr +
        P.L.delta (P.decode σ.c3) • baumEmb (K := K) _
          (P.slopeU S (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr) := by
      rw [← hqi]
      exact P.outQ_of_consistent S hcons _
    have hq : P.qsOK x (P.vCh rest) (S.base (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr +
        P.L.delta (P.decode σ.c3) • baumEmb (K := K) _
          (P.slopeU S (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr))
        σ.d σ.a (P.L.delta (P.decode σ.c3)) := by
      rw [← hon]
      exact hqs
    have hC : ¬ P.BadC x (P.wStar (baumEmb (K := K) _
        (P.slopeU S (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr)) σ.d)
        (P.vCh rest) := fun hb =>
      hv2 ⟨(x, m, σ.salt, P.vCom rest, σ.corr), _, by
        simp only [ents, List.mem_append]; exact Or.inl hE3h, eC1, hb⟩
    have hD : ¬ P.BadD x (P.vCh rest) (baumEmb (K := K) _
        (P.slopeU S (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr))
        (S.base (P.leavesT M s.1.1 σ.salt (P.vCom rest)) σ.corr) σ.d σ.a
        (P.L.delta (P.decode σ.c3)) := fun hb =>
      hv3 ⟨(P.vC1 rest, σ.uH, P.vVH σ (P.vC1 rest), σ.d), _,
        (x, m, σ.salt, P.vCom rest, σ.corr), _, by
          simp only [ents, List.mem_append]; exact Or.inl hE4h, eCh, by
          simp only [ents, List.mem_append]; exact Or.inl hE3h, eC1, hacc, Or.inl hb⟩
    have hst := P.sound_alg S hA hC hD hq
    unfold ext
    simp only [hvv]
    exact hst
  · simp at hv

/-! ## The simulated attempts -/

/-- A programmed entry of an attempt that is bad has a recorded digest at a leaf commitment or
the digest, a recorded first challenge or a recorded second challenge. -/
theorem bad_entKey {x y : P.R.Y} {m : M} {t : (P.protocol M).Tables} {s : P.Salt}
    {seed : P.LeafIdx → P.B.Leaf} {c : P.L.Corr} {uH vH : P.C1 → Fin P.kc → K}
    {d : Fin P.R.n → F} {a : P.R.Chal → Fin P.R.d → K} {v : P.Vals} {i : Fin P.nEnt}
    (h : P.Bad M S x t (P.entKey M y m s seed c uH vH d a v i) (v i) = true) :
    (∃ l, (v (P.leafPos l)).1 ∈ P.digs M t) ∨ (v (P.midPos 0)).1 ∈ P.digs M t ∨
      (v (P.midPos 1)).2.1 ∈ P.c1s M t ∨ (v (P.midPos 2)).2.2.1 ∈ P.chs M t := by
  classical
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e =>
      left
      refine ⟨(Fintype.equivFin P.LeafIdx).symm e, ?_⟩
      have : P.leafPos ((Fintype.equivFin P.LeafIdx).symm e) =
          Fin.castAdd P.nCtr (Fin.castAdd 3 e) := by simp [leafPos]
      rw [this]
      simpa [entKey, Bad] using h
    | right b =>
      match b with
      | 0 =>
        right; left
        simpa [entKey, Bad, digKey, midPos] using h
      | 1 =>
        have h' : (v (P.midPos 1)).2.1 ∈ P.c1s M t ∨
            P.VoleBad M S t (y, m, s, P.comOf v, c) (v (P.midPos 1)).2.1 := by
          simpa [entKey, Bad, c1Key, midPos] using h
        rcases h' with h' | h'
        · right; right; left; exact h'
        · right; left
          obtain ⟨⟨i, dg, hdg, -⟩, -⟩ := h'
          exact (P.mem_digs_of_preDig M hdg).1
      | 2 =>
        have h' : (v (P.midPos 2)).2.2.1 ∈ P.chs M t ∨ (P.U1 M t ∧
            P.CBad M S t (P.c1Of v, uH (P.c1Of v), vH (P.c1Of v), d) (v (P.midPos 2)).2.2.1) := by
          simpa [entKey, Bad, c2Key, midPos] using h
        rcases h' with h' | ⟨-, k₁, c', hc', hc1, -⟩
        · right; right; right; exact h'
        · right; right; left
          have h2 : c'.2.1 ∈ P.c1s M t := P.mem_c1s_of_ent M hc' (by simp [entC1s])
          rw [hc1] at h2
          exact h2
  | right k =>
    right; right; right
    have h' : P.U1 M t ∧ P.U2 M t ∧ P.DBad M S t (P.chOf v, a (P.chOf v), k)
        (v (P.c3Pos k)).2.2.2 := by
      simpa [entKey, Bad, c3Key, c3Pos] using h
    obtain ⟨k₂, c', k₁, c₁, hc', hc'1, -⟩ := h'.2.2
    have h2 : c'.2.2.1 ∈ P.chs M t := P.mem_chs_of_ent M hc' (by simp [entChs])
    exact hc'1 ▸ h2

/-- The programmed entries of a simulated attempt contain a bad one with probability at most
`epsS`. -/
theorem simBad_le (x : P.R.Y) (t : (P.protocol M).Tables) (m : M) {N : ℕ} (ht : t.size ≤ N) :
    (sampleVec (P.protocol M) fun e (s : P.SimRand) =>
      ((P.protocol M).simTrace t.lookup x m e s).2.1.any fun q =>
        P.Bad M S x (hashAll t ((P.protocol M).simTrace t.lookup x m e s).1)
          q.1 q.2).toOuterMeasure {c | c = true} ≤ P.epsS N := by
  classical
  refine sampleVec_le_of_forall _ fun s => ?_
  have hsim : ∀ (look : P.Key M → Option P.Ch) (y : P.R.Y) (m : M) (e : P.Vals)
      (s : P.SimRand), (P.protocol M).simTrace look y m e s = ([], P.simAt M y m e s) :=
    fun look y m e s => Protocol.simTrace_of_simKey_none (G := P.protocol M) (fun _ _ => rfl) look e
  simp only [hsim, hashAll_nil (G := P.protocol M)]
  let D : P.LeafIdx → Set P.Vals := fun l => {e | decide ((e (P.leafPos l)).1 ∈ P.digs M t) = true}
  let B0 : Set P.Vals := {e | decide ((e (P.midPos 0)).1 ∈ P.digs M t) = true}
  let B1 : Set P.Vals := {e | decide ((e (P.midPos 1)).2.1 ∈ P.c1s M t) = true}
  let B2 : Set P.Vals := {e | decide ((e (P.midPos 2)).2.2.1 ∈ P.chs M t) = true}
  have hD : ∀ l, (PMF.uniformFintype P.Vals).toOuterMeasure (D l) ≤ P.epsDig N := fun l =>
    uniform_pi_le_of_update_invariant (P.leafPos l) (fun _ => ()) (fun _ _ => rfl)
      (fun _ (c : P.Ch) => decide (c.1 ∈ P.digs M t)) fun _ => P.digs_mem_le M t ht
  have hB0 : (PMF.uniformFintype P.Vals).toOuterMeasure B0 ≤ P.epsDig N :=
    uniform_pi_le_of_update_invariant (P.midPos 0) (fun _ => ()) (fun _ _ => rfl)
      (fun _ (c : P.Ch) => decide (c.1 ∈ P.digs M t)) fun _ => P.digs_mem_le M t ht
  have hB1 : (PMF.uniformFintype P.Vals).toOuterMeasure B1 ≤
      (N : ℝ≥0∞) * (Fintype.card P.C1 : ℝ≥0∞)⁻¹ :=
    uniform_pi_le_of_update_invariant (P.midPos 1) (fun _ => ()) (fun _ _ => rfl)
      (fun _ (c : P.Ch) => decide (c.2.1 ∈ P.c1s M t)) fun _ => by
        simpa using P.c1s_mem_le M t ht
  have hB2 : (PMF.uniformFintype P.Vals).toOuterMeasure B2 ≤
      (N : ℝ≥0∞) * (Fintype.card P.R.Chal : ℝ≥0∞)⁻¹ :=
    uniform_pi_le_of_update_invariant (P.midPos 2) (fun _ => ()) (fun _ _ => rfl)
      (fun _ (c : P.Ch) => decide (c.2.2.1 ∈ P.chs M t)) fun _ => by
        simpa using P.chs_mem_le M t ht
  have hsub : {e : P.Vals | ((P.simAt M x m e s).1.any fun q => P.Bad M S x t q.1 q.2) = true} ⊆
      (((⋃ l, D l) ∪ B0) ∪ B1) ∪ B2 := by
    intro e he
    simp only [Set.mem_ofPred_eq, List.any_eq_true] at he
    obtain ⟨q, hq, hb⟩ := he
    obtain ⟨sa, seed, z, hz⟩ := P.simAt_spec M x m e s
    obtain ⟨⟨i, rfl⟩, -⟩ := hz q hq
    have hb' : P.Bad M S x t (P.entKey M x m sa seed z.1 (fun _ => z.2.1) (fun _ => z.2.2.1)
        z.2.2.2.1 (fun _ => z.2.2.2.2) e i) (e i) = true := hb
    rcases P.bad_entKey M hb' with ⟨l, hl⟩ | h0 | h1 | h2
    · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, by simpa [D] using hl⟩)))
    · exact Or.inl (Or.inl (Or.inr (by simpa [B0] using h0)))
    · exact Or.inl (Or.inr (by simpa [B1] using h1))
    · exact Or.inr (by simpa [B2] using h2)
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  refine (add_le_add ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (MeasureTheory.measure_iUnion_fintype_le _ _) hB0)) hB1)) hB2).trans ?_
  have hsum : ∑ l, (PMF.uniformFintype P.Vals).toOuterMeasure (D l) ≤
      (Fintype.card P.LeafIdx : ℝ≥0∞) * P.epsDig N :=
    (Finset.sum_le_sum fun l _ => hD l).trans (by simp)
  unfold epsS
  gcongr

variable (S) in
/-- **The class-wise log extractor** of the seven-round signature, for an arithmetically
sound relation with a slope decomposition and challenges with the laws `Laws εH p εΔ`. -/
noncomputable def logExtractor (hA : P.R.ArithSound) {εH p εΔ : ℝ≥0∞}
    (hL : P.Laws εH p εΔ) (N : ℕ) :
    (P.protocol M).LogExtractorCls (fun y w => P.R.stmt w = y) N (P.classes M)
      (P.epsCls εH p εΔ N) (P.epsS N) where
  ext := P.ext M S
  Bad := P.Bad M S
  simKey_cls _ _ _ _ _ _ h := by simp at h
  bad_le x t k ht := P.bad_le M hL x t k ht
  simBad_le x t m ht := P.simBad_le M x t m ht
  sound x s f hr hf _ hw := P.ext_sound M hA x s f hr hf hw

end Params7

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
