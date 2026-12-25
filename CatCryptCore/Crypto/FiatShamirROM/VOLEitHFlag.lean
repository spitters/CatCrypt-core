/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHSig
public import CatCryptCore.Crypto.FiatShamirROM.SignerHybridComputationalFirst

/-!
# The seven-round signer hybrid without flag terms

The hops from the seven-round signer to the ideal sampler, each on all signing queries before
the next (`Protocol.attAdvantageBy_le_hybrid`):

1. the signer is the data sampler of `lawReal` (`chalGame_witSampler_eq`), no term;
2. `lawReal` to `lawGgm`: the hiding of the commitment, reductions `hideRed`;
3. `lawGgm` to `lawMid`: the hop of `SignerHybridComputationalFirst`. The hidden points of
   `lawGgm` are the points of the seeds whose expansions are the strings of the hidden leaves,
   so they are in the set `hitKeys` of the leaf points whose seed expands to a string of the
   hidden leaves of the data. The run at `lawMid` holds such a point with probability at most
   the PRG advantage of `hitRed` plus the probability `seedTerm` that a uniform string is an
   expansion;
4. `lawMid` to `lawIdeal`: the PRG of the expansion, reductions `prgRed`;
5. the data sampler of `lawIdeal` is the ideal sampler (`chalGame_idealSampler_eq`), no term.

No hop applies a statistical key bound to a sampler whose hidden points are the seeds of
revealed expansions, and the bound `eufcma_le7_noFlag` has no flag probability.

## Main definitions

* `Params7.hitKeys` — the leaf points whose seed expands to a string of the hidden leaves
* `Params7.hitDist`, `Params7.hitRed` — the reduction to the PRG that outputs whether the run
  ends with a point of `hitKeys` in its tables
* `Params7.seedTerm`, `Params7.hybTermNF` — the terms of one signing query

## Main statements

* `Params7.attAdvantageBy_witSampler_le_idealSampler` — the chain of the five hops
* `Params7.eufcma_le7_noFlag` — EUF-CMA of the seven-round signature without flag terms

## References

* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023, Theorem 5.
* C. Baum et al., *FAEST algorithm specifications, version 2*, security proof of the signature
  (EUF-KO to EUF-CMA: the hybrids over the signing queries).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace Params7

variable (P : Params7 F K) (M : Type) [DecidableEq M]

/-! ## The points of the seeds of the hidden strings -/

/-- The leaf points at the hidden leaves `h` whose seed expands to the string of the data `d` at
that leaf. -/
def hitKeys (h : Option (Hid P.L.X)) (d : P.Dat) : Set (P.Key M) :=
  {key | ∃ i, h = some i ∧ ∃ (s : P.Salt) (j : Fin P.L.τ) (q : P.B.Leaf),
    key = Sum.inl (s, ⟨j, i j⟩, q) ∧ P.expand q = d.2.2 j (i j)}

/-- The distinguisher of the data `d` at the hidden leaves `h`: the `k`-th hybrid run on `d`,
with the output whether the tables hold a point of `hitKeys h d`. -/
noncomputable def hitDist (D D' : (P.protocol M).Sampler) (k : ℕ) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) (h : Option (Hid P.L.X)) (d : P.Dat) : SPComp Bool :=
  slotRedW (G := P.protocol M) P.hidE
    (fun xw m e d => (PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e d))
    (hybDistBy (hitBy fun _ => P.hitKeys M h d) D D' k A) h d

/-- **The reduction to the PRG of the expansion for the seeds of the hidden strings.** On a
root, fresh seeds and strings it runs `hitDist` on their data. -/
noncomputable def hitRed (D D' : (P.protocol M).Sampler) (k : ℕ) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) (h : Option (Hid P.L.X))
    (p : (P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str)) : SPComp Bool :=
  P.hitDist M D D' k A h (P.datOf h p)

/-- The probability that one of `τ` uniform strings is an expansion of a seed. -/
noncomputable def seedTerm : ℝ≥0∞ :=
  (P.L.τ : ℝ≥0∞) * (Fintype.card P.B.Leaf : ℝ≥0∞) / (Fintype.card P.L.Str : ℝ≥0∞)

/-! ## The hops on all signing queries -/

/-- **Hop 1.** The advantage at the signer is at most that at the data sampler of `lawReal`. -/
theorem attAdvantageBy_witSampler_le (hA : P.AccFixed) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (P.protocol M).witSampler A ≤
      attAdvantageBy winsOrFlag (P.datSampler M P.lawReal) A := by
  simpa using Protocol.attAdvantageBy_le_hybrid winsOrFlag _ (P.datSampler M P.lawReal) A
    (fun _ => 0) fun k _ => by rw [P.chalGame_witSampler_eq M hA, add_zero]

/-- **Hop 2, the hiding of the commitment.** -/
theorem attAdvantageBy_real_le_ggm {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (P.datSampler M P.lawReal) A ≤
      attAdvantageBy winsOrFlag (P.datSampler M P.lawGgm) A +
        ∑ k ∈ Finset.range qS, ∑ i : Hid P.L.X, P.hidWt (some i) *
          P.B.hideAdv id i (P.hideRed M (hybDistBy winsOrFlag (P.datSampler M P.lawReal)
            (P.datSampler M P.lawGgm) k A) i) :=
  Protocol.attAdvantageBy_le_hybrid _ _ _ A _ fun k _ =>
    (prTrue_le_add_advantage _ _).trans (add_le_add le_rfl
      (P.advantage_chalGame_real_ggm_le M _ (isQueryBound_hybDistBy winsOrFlag _ _ k A)))

/-- **The laws `lawGgm` and `lawMid` are coupled with the hidden points of `lawGgm` in
`hitKeys`.** -/
theorem lawGgm_lawMid_hitCoupled (hA : P.AccFixed) (h : Option (Hid P.L.X)) :
    ∃ Qd : PMF (P.Dat × P.Dat), Qd.map Prod.fst = P.lawGgm h ∧ Qd.map Prod.snd = P.lawMid h ∧
      ∀ p ∈ Qd.support, ∀ (xw : (P.protocol M).Stmt × (P.protocol M).Wit) (m : M)
        (e : Fin (P.protocol M).μ → (P.protocol M).Ch), P.hidE e = h →
        HidHitCoupled (G := P.protocol M)
          ((PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e p.1))
          ((PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e p.2)) e
          (P.hitKeys M h p.2) := by
  have fin : h.isSome = true → ∀ Qd : PMF (P.Dat × P.Dat), Qd.map Prod.fst = P.lawGgm h →
      Qd.map Prod.snd = P.lawMid h →
      (∀ p ∈ Qd.support, ∀ i, h = some i → ∀ l : P.LeafIdx, l.2 = i l.1 →
        P.expand (p.1.2.1 l) = p.2.2.2 l.1 l.2) →
      (∀ p ∈ Qd.support, ∀ (xw : (P.protocol M).Stmt × (P.protocol M).Wit) (m : M)
        (e : Fin (P.protocol M).μ → (P.protocol M).Ch) (s : P.Salt), P.hidE e = h →
        (P.datAtt M xw.1 xw.2 m e p.1 s).HidAgreeAt e (P.datAtt M xw.1 xw.2 m e p.2 s)) →
      ∃ Qd : PMF (P.Dat × P.Dat), Qd.map Prod.fst = P.lawGgm h ∧ Qd.map Prod.snd = P.lawMid h ∧
      ∀ p ∈ Qd.support, ∀ (xw : (P.protocol M).Stmt × (P.protocol M).Wit) (m : M)
        (e : Fin (P.protocol M).μ → (P.protocol M).Ch), P.hidE e = h →
        HidHitCoupled (G := P.protocol M)
          ((PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e p.1))
          ((PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e p.2)) e
          (P.hitKeys M h p.2) := by
    intro hs Qd h1 h2 h3 h4
    refine ⟨Qd, h1, h2, fun p hp xw m e he => ?_⟩
    refine ⟨(PMF.uniformFintype P.Salt).map fun s =>
      (P.datAtt M xw.1 xw.2 m e p.1 s, P.datAtt M xw.1 xw.2 m e p.2 s), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]; rfl
    · rw [PMF.map_comp]; rfl
    · intro q hq
      simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨s, -, rfl⟩ := hq
      refine ⟨h4 p hp xw m e s he, fun v j hj => Or.inr ?_⟩
      change P.pubAt (P.hidE e) j = false at hj
      change P.zKey M xw.1 m s p.1.2.1 (P.msgs xw.2 (P.c1Of e) (P.chOf e) p.1.2.2) v j ∈ _
      rw [he] at hj
      cases h with
      | none => simp at hs
      | some i =>
        rcases P.pos_cases j with ⟨l, rfl⟩ | ⟨b, rfl⟩ | ⟨k, rfl⟩
        · rw [P.pubAt_leafPos] at hj
          have hl : l.2 = i l.1 := by simpa using hj
          rw [P.zKey_leafPos]
          refine ⟨i, rfl, s, l.1, p.1.2.1 l, ?_, ?_⟩
          · obtain ⟨a, b⟩ := l; simp only at hl; subst hl; rfl
          · rw [h3 p hp i rfl l hl]
            simp [hl]
        · simp [P.pubAt_midPos] at hj
        · simp [P.pubAt_c3Pos] at hj
  cases h with
  | none =>
    have hU : (PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) ×
        (Fin P.L.τ → P.B.Leaf))).map (fun q => q.1.1) = PMF.uniformFintype P.B.Root := by
      rw [show (fun q : (P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.B.Leaf) => q.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← PMF.map_comp, PMF.map_uniform_fst, PMF.map_uniform_fst]
    refine ⟨(P.lawReal none).map fun d => (d, d), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id _
    · rw [PMF.map_comp]
      unfold lawReal lawMid
      rw [PMF.map_comp, ← hU, PMF.map_comp]
      rfl
    · intro p hp xw m e _
      simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨d, -, rfl⟩ := hp
      refine ⟨(PMF.uniformFintype P.Salt).map fun s =>
        (P.datAtt M xw.1 xw.2 m e d s, P.datAtt M xw.1 xw.2 m e d s), ?_, ?_, ?_⟩
      · rw [PMF.map_comp]; rfl
      · rw [PMF.map_comp]; rfl
      · intro q hq
        simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨s, -, rfl⟩ := hq
        exact ⟨Protocol.Attempt.HidAgreeAt.refl _ _, fun _ _ _ => Or.inl rfl⟩
  | some i =>
    let E : ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.B.Leaf)) ≃
        ((P.B.Root × (Fin P.L.τ → P.B.Leaf)) × (P.LeafIdx → P.B.Leaf)) :=
      ⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩
    have hπ : (PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) ×
          (Fin P.L.τ → P.B.Leaf))).map (fun q => (q.1.1, q.2)) =
        PMF.uniformFintype (P.B.Root × (Fin P.L.τ → P.B.Leaf)) := by
      rw [← PMF.map_uniform_fst (A := P.B.Root × (Fin P.L.τ → P.B.Leaf))
        (B := P.LeafIdx → P.B.Leaf), ← PMF.uniformFintype_map_equiv E, PMF.map_comp]
      rfl
    refine fin rfl ((PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) ×
        (Fin P.L.τ → P.B.Leaf))).map fun q =>
      (P.embedD i (P.B.openAt q.1.1 i, q.2), P.datOf (some i) (q.1, P.expandTau q.2))) ?_ ?_ ?_ ?_
    · rw [PMF.map_comp]
      change _ = PMF.map (fun p => P.embedD i (P.B.openAt p.1 i, p.2))
        (PMF.uniformFintype (P.B.Root × (Fin P.L.τ → P.B.Leaf)))
      rw [← hπ, PMF.map_comp]
      rfl
    · rw [PMF.map_comp]
      rfl
    · intro p hp i' hi' l hl
      obtain rfl := Option.some.inj hi'
      simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨q, -, rfl⟩ := hp
      simp [embedD, seedsD, datOf, fillOpt, fillHid, expandTau, hl]
    · intro p hp xw m e s he
      simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨q, -, rfl⟩ := hp
      have hrec : ∀ (l : P.LeafIdx), l.2 ≠ i l.1 →
          P.seedsD i (P.B.openAt q.1.1 i) q.2 l = P.B.leaf q.1.1 l.1 l.2 := by
        intro l hl
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (P.isSome_openAt_of_hidE hA he q.1.1)
        unfold seedsD
        simp only [hl, ↓reduceIte, ho, Option.getD_some]
        exact P.B.recon_openAt q.1.1 i o ho l.1 l.2 hl
      refine P.datAtt_hidAgreeAt M _ _ m e s _ _ rfl ?_ ?_
      · funext j x
        change P.expand (P.seedsD i (P.B.openAt q.1.1 i) q.2 ⟨j, x⟩) =
          if x = i j then P.expand (q.2 j) else P.expand (P.B.leaf q.1.1 j x)
        split_ifs with hx
        · subst hx
          simp [seedsD]
        · rw [hrec ⟨j, x⟩ hx]
      · intro i' hi' l hl
        obtain rfl : i = i' := Option.some.inj (he.symm.trans hi')
        change P.seedsD i (P.B.openAt q.1.1 i) q.2 l = P.seedOf (some i) q.1.1 q.1.2 l
        rw [hrec l hl]
        simp [seedOf, hl]

/-- **Hop 3 at one signing query.** -/
theorem prTrue_chalGame_ggm_le_mid (hA : P.AccFixed) (D D' : (P.protocol M).Sampler) (k : ℕ)
    {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    prTrue (chalGame (P.datSampler M P.lawGgm) (hybDistBy winsOrFlag D D' k A)) Heap.empty ≤
      prTrue (chalGame (P.datSampler M P.lawMid) (hybDistBy winsOrFlag D D' k A)) Heap.empty +
        ∑ h, P.hidWt h * ∑' z, P.lawMid h z * prTrue (P.hitDist M D D' k A h z) Heap.empty := by
  choose Qd h₁ h₂ hQ using P.lawGgm_lawMid_hitCoupled M hA
  exact prTrue_chalGame_slotSampler_le_hit (G := P.protocol M) P.hidE _ P.lawGgm P.lawMid
    (fun h z _ => P.hitKeys M h z) Qd h₁ h₂ (fun i p hp xw _ m e he => hQ i p hp xw m e he) D D' k A

/-- The run at `lawMid` holds a point of `hitKeys` with probability at most the PRG advantage
of `hitRed` plus the same probability at `lawIdeal`. -/
theorem tsum_lawMid_hitDist_le (D D' : (P.protocol M).Sampler) (k : ℕ) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) (h : Option (Hid P.L.X)) :
    ∑' z, P.lawMid h z * prTrue (P.hitDist M D D' k A h z) Heap.empty ≤
      CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
          (MPCitH.expandRed (P.hitRed M D D' k A h)) +
        ∑' z, P.lawIdeal h z * prTrue (P.hitDist M D D' k A h z) Heap.empty := by
  have h1 := prTrue_le_add_advantage ((liftPMF (P.lawMid h)).bind (P.hitDist M D D' k A h))
    ((liftPMF (P.lawIdeal h)).bind (P.hitDist M D D' k A h))
  have h2 := P.advantageA_lawMid_lawIdeal h (P.hitDist M D D' k A h)
  unfold AdvantageA at h2
  have h3 : (MPCitH.expandRed fun p => P.hitDist M D D' k A h (P.datOf h p)) =
      MPCitH.expandRed (P.hitRed M D D' k A h) := rfl
  rw [h3] at h2
  rw [h2] at h1
  simp only [CatCrypt.Crypto.UCTransparent.prTrue_bind_liftPMF] at h1
  rw [add_comm]
  exact h1

/-- At `lawIdeal` the strings of the hidden leaves are uniform, so the tables hold a point of
`hitKeys` with probability at most `seedTerm`. -/
theorem tsum_lawIdeal_hitDist_le (D D' : (P.protocol M).Sampler) (k : ℕ) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) (h : Option (Hid P.L.X)) :
    ∑' z, P.lawIdeal h z * prTrue (P.hitDist M D D' k A h z) Heap.empty ≤ P.seedTerm := by
  have hZ : ∀ z, P.hitKeys M h z = ∅ → prTrue (P.hitDist M D D' k A h z) Heap.empty = 0 := by
    intro z hz
    unfold hitDist slotRedW hybDistBy hybDistByOf
    simp only [prTrue_liftPMF, PMF.bind_apply, hz]
    refine tsum_eq_zero_iff.mpr fun xw => ?_
    rw [run_hybRunOf_map, PMF.map_comp]
    simp [hitBy, Function.comp_def, PMF.map_apply]
  cases h with
  | none =>
    have h0 : ∀ z, prTrue (P.hitDist M D D' k A none z) Heap.empty = 0 := fun z =>
      hZ z (by simp [hitKeys])
    simp [h0]
  | some i =>
    classical
    let U := PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str))
    let B : Set (((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str))) :=
      ⋃ j : Fin P.L.τ, {p | p.2 j ∈ Set.range P.expand}
    have h1 : ∑' z, P.lawIdeal (some i) z * prTrue (P.hitDist M D D' k A (some i) z) Heap.empty =
        ∑' p, U p * prTrue (P.hitDist M D D' k A (some i) (P.datOf (some i) p)) Heap.empty :=
      (PMF.tsum_mul_comp_eq_map U (P.datOf (some i)) _).symm
    have h2 : ∀ p, prTrue (P.hitDist M D D' k A (some i) (P.datOf (some i) p)) Heap.empty ≤
        B.indicator 1 p := by
      intro p
      by_cases hp : p ∈ B
      · simpa [Set.indicator, hp] using prTrue_le_one _ _
      · simp only [Set.indicator, hp, ite_false]
        refine (hZ _ ?_).le
        refine Set.eq_empty_iff_forall_notMem.mpr fun key hk => hp ?_
        obtain ⟨i', hi', s, j, q, -, hq⟩ := hk
        obtain rfl := Option.some.inj hi'
        exact Set.mem_iUnion.mpr ⟨j, ⟨q, by simpa [datOf, fillOpt, fillHid] using hq⟩⟩
    have h3 : ∀ j : Fin P.L.τ, (U.map fun p => p.2 j) = PMF.uniformFintype P.L.Str := by
      intro j
      change (PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str))).map
        _ = _
      rw [PMF.uniform_prod_eq_bind]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact map_uniform_eval j
    have h4 : U.toOuterMeasure B ≤ P.seedTerm := by
      calc U.toOuterMeasure B ≤ ∑ j : Fin P.L.τ,
            U.toOuterMeasure {p | p.2 j ∈ Set.range P.expand} :=
            MeasureTheory.measure_iUnion_fintype_le _ _
        _ ≤ ∑ j : Fin P.L.τ, (Fintype.card P.B.Leaf : ℝ≥0∞) / (Fintype.card P.L.Str : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : U.toOuterMeasure {p | p.2 j ∈ Set.range P.expand} =
                (PMF.uniformFintype P.L.Str).toOuterMeasure (Set.range P.expand) := by
              rw [← h3 j, PMF.toOuterMeasure_map_apply]; rfl
            rw [hj, PMF.toOuterMeasure_uniformFintype_apply]
            exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Fintype.card_range_le _)) _
        _ = P.seedTerm := by
            simp [seedTerm, mul_div_assoc]
    calc _ = _ := h1
      _ ≤ ∑' p, U p * B.indicator 1 p :=
        tsum_le_tsum fun p => mul_le_mul' le_rfl (h2 p)
      _ = U.toOuterMeasure B := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun p => ?_
        by_cases hp : p ∈ B <;> simp [Set.indicator, hp]
      _ ≤ _ := h4

/-- **Hop 3, the seeds of the hidden leaves.** -/
theorem attAdvantageBy_ggm_le_mid (hA : P.AccFixed) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (P.datSampler M P.lawGgm) A ≤
      attAdvantageBy winsOrFlag (P.datSampler M P.lawMid) A +
        ∑ k ∈ Finset.range qS, (∑ h : Option (Hid P.L.X), P.hidWt h *
          CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
            (MPCitH.expandRed (P.hitRed M (P.datSampler M P.lawGgm) (P.datSampler M P.lawMid)
              k A h)) + P.seedTerm) := by
  refine Protocol.attAdvantageBy_le_hybrid _ _ _ A _ fun k _ => ?_
  refine (P.prTrue_chalGame_ggm_le_mid M hA _ _ k A).trans (add_le_add le_rfl ?_)
  have hw : ∑ h, P.hidWt h = 1 := by
    have := PMF.tsum_coe P.hidWt
    rwa [tsum_fintype] at this
  calc _ ≤ ∑ h, P.hidWt h * (CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
          (MPCitH.expandRed (P.hitRed M (P.datSampler M P.lawGgm) (P.datSampler M P.lawMid)
            k A h)) + P.seedTerm) := by
        refine Finset.sum_le_sum fun h _ => mul_le_mul' le_rfl ?_
        exact (P.tsum_lawMid_hitDist_le M _ _ k A h).trans
          (add_le_add le_rfl (P.tsum_lawIdeal_hitDist_le M _ _ k A h))
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

/-- **Hop 4, the PRG of the expansion.** -/
theorem attAdvantageBy_mid_le_ideal {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (P.datSampler M P.lawMid) A ≤
      attAdvantageBy winsOrFlag (P.datSampler M P.lawIdeal) A +
        ∑ k ∈ Finset.range qS, ∑ h : Option (Hid P.L.X), P.hidWt h *
          CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
            (MPCitH.expandRed (P.prgRed M (hybDistBy winsOrFlag (P.datSampler M P.lawMid)
              (P.datSampler M P.lawIdeal) k A) h)) :=
  Protocol.attAdvantageBy_le_hybrid _ _ _ A _ fun k _ =>
    (prTrue_le_add_advantage _ _).trans (add_le_add le_rfl
      (P.advantage_chalGame_mid_ideal_le M _ (isQueryBound_hybDistBy winsOrFlag _ _ k A)))

/-- **Hop 5.** The advantage at the data sampler of `lawIdeal` is at most that at the ideal
sampler. -/
theorem attAdvantageBy_lawIdeal_le (hA : P.AccFixed) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (P.datSampler M P.lawIdeal) A ≤
      attAdvantageBy winsOrFlag (P.idealSampler M) A := by
  simpa using Protocol.attAdvantageBy_le_hybrid winsOrFlag _ (P.idealSampler M) A
    (fun _ => 0) fun k _ => by rw [P.chalGame_idealSampler_eq M hA, add_zero]

/-! ## The bound -/

/-- The bound of the `k`-th signing query: the weighted hiding advantages of `hideRed`, the
weighted PRG advantages of `hitRed` with `seedTerm`, and the weighted PRG advantages of
`prgRed`. -/
noncomputable def hybTermNF (k : ℕ) {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) : ℝ≥0∞ :=
  ∑ i : Hid P.L.X, P.hidWt (some i) * P.B.hideAdv id i (P.hideRed M
      (hybDistBy winsOrFlag (P.datSampler M P.lawReal) (P.datSampler M P.lawGgm) k A) i) +
    (∑ h : Option (Hid P.L.X), P.hidWt h *
      CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
        (MPCitH.expandRed (P.hitRed M (P.datSampler M P.lawGgm) (P.datSampler M P.lawMid)
          k A h)) + P.seedTerm) +
    ∑ h : Option (Hid P.L.X), P.hidWt h *
      CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
        (MPCitH.expandRed (P.prgRed M (hybDistBy winsOrFlag (P.datSampler M P.lawMid)
          (P.datSampler M P.lawIdeal) k A) h))

/-- **The chain of the five hops.** The advantage at the signer is at most the advantage at
the ideal sampler plus the sum over the signing queries of `hybTermNF`. -/
theorem attAdvantageBy_witSampler_le_idealSampler (hA : P.AccFixed) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) :
    attAdvantageBy winsOrFlag (P.protocol M).witSampler A ≤
      attAdvantageBy winsOrFlag (P.idealSampler M) A +
        ∑ k ∈ Finset.range qS, P.hybTermNF M k A := by
  have h1 := P.attAdvantageBy_witSampler_le M hA A
  have h2 := P.attAdvantageBy_real_le_ggm M A
  have h3 := P.attAdvantageBy_ggm_le_mid M hA A
  have h4 := P.attAdvantageBy_mid_le_ideal M A
  have h5 := P.attAdvantageBy_lawIdeal_le M hA A
  simp only [hybTermNF, Finset.sum_add_distrib] at h3 ⊢
  enn_linarith [h1, h2, h3, h4, h5]

/-- **EUF-CMA of the seven-round VOLE-in-the-head signature, without flag terms.** Under the
hypotheses of `eufcma_le7`, the EUF-CMA advantage is at most the relation advantage of the
straight-line reduction of `logExtractor`, the extraction term, the key terms of the signer and
of the ideal sampler, and the sum over the signing queries of `hybTermNF`: hiding advantages,
PRG advantages and `seedTerm`. -/
theorem eufcma_le7_noFlag (hA : P.R.ArithSound) (S : P.L.Slopes) {εH p εΔ : ℝ≥0∞}
    (hL : P.Laws εH p εΔ) (hAcc : P.AccFixed) (hP : ∀ x ∈ P.R.gen.support, P.Private x)
    {N qH qS : ℕ} (hN : qH + (P.protocol M).V + (P.protocol M).μ * qS ≤ N)
    (A : (P.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (P.protocol M).relAdvantage (fun y w => P.R.stmt w = y)
        (slReductionCls (P.logExtractor M S hA hL N) A) +
      (P.extTerm M εH p εΔ N qH qS + P.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, P.hybTermNF M k A := by
  have hChain := P.attAdvantageBy_witSampler_le_idealSampler M hAcc A
  have hq : ∀ x c, (A.run x).IsQueryBoundBy ((P.classes M).hashCost c) qH := fun x c =>
    (A.isQueryBound x).isQueryBoundBy_left
      (fun k => by simp only [Protocol.Classes.hashCost, Sum.elim_inl]; split_ifs <;> simp)
      fun _ => rfl
  have hZK : ∀ xw ∈ (P.protocol M).gen.support,
      (P.protocol M).AttHVZKAt (P.idealSampler M) xw 0 := by
    intro xw hxw
    simp only [PMF.support_map, Set.mem_image] at hxw
    obtain ⟨x, hx, rfl⟩ := hxw
    exact P.idealSampler_hvzk M x (hP x hx)
  have hW := Protocol.eufcma_le_wit_cls (P.classes M) (Γ := fun _ => P.gammaSig)
    (fun xw _ => P.progBoundClsAt M xw.1 xw.2) A (fun _ => qH) hq
  have hD := Protocol.att_le_sim_cls (P.classes M) (P.idealSampler M) (δ := fun _ => 0)
    (Γ := fun _ => P.gammaCls) hZK (fun xw _ => P.idealSampler_classes M xw)
    (fun xw _ => P.idealSampler_keyBound M xw) A (fun _ => qH) hq
  have hSim := simAdvantage_le_slCls (P.logExtractor M S hA hL N) hN
    (P.simTrace_length_le M) A (fun _ => qH) hq
  have hKey := P.keyTerm_eq M qH qS
  simp only [mul_zero, zero_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hW hD
  unfold extTerm
  enn_linarith [hW, hChain, hD, hSim, hKey]

/-! ## Time certificates -/

time_cert_try derive_reduction hitRed

end Params7

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
