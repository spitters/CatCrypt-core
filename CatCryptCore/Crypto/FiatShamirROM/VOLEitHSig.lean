/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHHops
public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHExtractor
import CatCryptCore.Tactics.EnnLinarith

/-!
# EUF-CMA of the seven-round VOLE-in-the-head signature

The EUF-CMA bound of the seven-round VOLE-in-the-head signature of `Params7`. The forger is
reduced to the relation by the straight-line reduction of the class-wise log extractor
`logExtractor`; the signer is replaced, one signing query at a time, by the ideal sampler
`idealSampler`, which is perfectly simulated at a witness at which the layer is private and has
the class-wise key bound `gammaCls`. Each hybrid step costs the hiding advantages of `hideRed`,
the PRG advantages of `prgRed` and the flag probabilities of the two intermediate data samplers.

## Main definitions

* `Params7.betaSig`, `Params7.gammaSig` — the guessing bounds of the public entries of the
  signer
* `Params7.extTerm` — the extraction term
* `Params7.keyTerm` — the key terms of the signer and of the ideal sampler
* `Params7.hybTerm` — the bound of one hybrid step

## Main statements

* `Params7.progBoundClsAt` — the class-wise programmed-key bound of the signer
* `Params7.eufcma_le7` — EUF-CMA of the seven-round signature
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace Params7

variable (P : Params7 F K) (M : Type) [DecidableEq M]

/-! ## The programmed-key bound of the signer -/

/-- The guessing bound of one public entry of the signer in each class: `1/|Salt|` for a leaf
commitment, the digest and the first challenge, `1/|C1|` for the second challenge and
`1/|Chal|` for the third challenge. -/
noncomputable def betaSig : Fin 5 → ℝ≥0∞ :=
  ![(Fintype.card P.Salt : ℝ≥0∞)⁻¹, (Fintype.card P.Salt : ℝ≥0∞)⁻¹,
    (Fintype.card P.Salt : ℝ≥0∞)⁻¹, (Fintype.card P.C1 : ℝ≥0∞)⁻¹,
    (Fintype.card P.R.Chal : ℝ≥0∞)⁻¹]

/-- The class-wise programmed-key bound of the signer: the number of entries of the class times
the guessing bound `betaSig` of the class. -/
noncomputable def gammaSig (c : Fin 5) : ℝ≥0∞ :=
  ((Finset.univ.filter fun i => P.eclsOf i = c).card : ℝ≥0∞) * P.betaSig c

/-- All entries are programmed, so the values of an honest attempt are the given values. -/
theorem vals_eq (look : P.Key M → Option P.Ch) (y : P.R.Y) (x : P.R.X) (m : M)
    (r : P.B.Root × P.Salt) (e : P.Vals) : (P.protocol M).vals look y x m r e = e := by
  unfold Protocol.vals
  exact effVec_of_none _ _ ((P.protocol M).key_causal y x m r) e fun i => rfl

/-- The salt of a uniform randomness of the signer is uniform. -/
theorem map_uniform_rand_salt :
    (PMF.uniformFintype (P.B.Root × P.Salt)).map Prod.snd = PMF.uniformFintype P.Salt :=
  (PMF.map_uniform_prod_snd (A := P.B.Root) (B := P.Salt) fun s => s).trans (PMF.map_id _)

omit [DecidableEq M] in
/-- At an entry whose point determines the salt, a guess hits the point of the signer with
probability at most `1/|Salt|`. -/
theorem keyAt_le_salt (y : P.R.Y) (x : P.R.X) (m : M) (k : P.Key M) (i : Fin P.nEnt)
    (hk : ∀ r e, P.saltOfKey M (P.keyAt M y x m r e i) = r.2) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype (P.B.Root × P.Salt) r *
      PMF.pure k (P.keyAt M y x m r e i) ≤ (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
  calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun e => mul_le_mul' le_rfl (tsum_guess_proj_le _ Prod.snd
          (P.map_uniform_rand_salt) _ _ (P.saltOfKey M) fun r => hk r e)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [DecidableEq M] in
/-- At an entry whose point determines a uniform function `f` of the values, a guess hits the
point of the signer with probability at most `1/|B|`. -/
theorem keyAt_le_vals {B : Type} [Fintype B] [Nonempty B] (y : P.R.Y) (x : P.R.X) (m : M)
    (k : P.Key M) (i : Fin P.nEnt) (f : P.Vals → B)
    (hf : (PMF.uniformFintype P.Vals).map f = PMF.uniformFintype B) (π : P.Key M → B)
    (hk : ∀ r e, π (P.keyAt M y x m r e i) = f e) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype (P.B.Root × P.Salt) r *
      PMF.pure k (P.keyAt M y x m r e i) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [tsum_mul_tsum_comm]
  calc _ ≤ ∑' r, PMF.uniformFintype (P.B.Root × P.Salt) r * (Fintype.card B : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun r => mul_le_mul' le_rfl
          (tsum_guess_proj_le _ f hf _ _ π fun e => hk r e)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [DecidableEq M] in
/-- A guess hits the point of entry `i` of the signer with probability at most the guessing
bound `betaSig` of its class. -/
theorem keyAt_le (y : P.R.Y) (x : P.R.X) (m : M) (k : P.Key M) (i : Fin P.nEnt) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype (P.B.Root × P.Salt) r *
      PMF.pure k (P.keyAt M y x m r e i) ≤ P.betaSig (P.eclsOf i) := by
  rcases P.pos_cases i with ⟨l, rfl⟩ | ⟨b, rfl⟩ | ⟨c, rfl⟩
  · rw [eclsOf_leafPos]
    exact P.keyAt_le_salt M y x m k _ fun r e => by simp [keyAt, entKey, leafPos, saltOfKey]
  · rw [eclsOf_midPos]
    fin_cases b
    · exact (P.keyAt_le_salt M y x m k _ fun r e => by
        simp [keyAt, entKey, midPos, digKey, saltOfKey]).trans_eq (by simp [betaSig])
    · exact (P.keyAt_le_salt M y x m k _ fun r e => by
        simp [keyAt, entKey, midPos, c1Key, saltOfKey]).trans_eq (by simp [betaSig])
    · exact (P.keyAt_le_vals M y x m k _ P.c1Of P.map_uniform_c1Of (P.c1OfKey M) fun r e => by
        simp [keyAt, entKey, midPos, c2Key, c1OfKey]).trans_eq (by simp [betaSig])
  · rw [eclsOf_c3Pos]
    exact (P.keyAt_le_vals M y x m k _ P.chOf P.map_uniform_chOf (P.chOfKey M) fun r e => by
      simp [keyAt, entKey, c3Pos, c3Key, chOfKey]).trans_eq (by simp [betaSig])

/-- **The class-wise programmed-key bound of the signer** is `gammaSig`. -/
theorem progBoundClsAt (y : P.R.Y) (x : P.R.X) :
    (P.protocol M).ProgBoundClsAt (P.classes M) y x P.gammaSig := by
  intro c m look k
  calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype (P.B.Root × P.Salt) r *
        ∑ i ∈ Finset.univ.filter (fun i => P.eclsOf i = c),
          PMF.pure k (P.keyAt M y x m r e i) := by
        refine tsum_le_tsum fun e => mul_le_mul' le_rfl (tsum_le_tsum fun r =>
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => ?_))
        rw [P.vals_eq M]
        split_ifs with h <;> simp_all [PMF.pure_apply]
    _ = ∑ i ∈ Finset.univ.filter (fun i => P.eclsOf i = c),
        ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype (P.B.Root × P.Salt) r *
          PMF.pure k (P.keyAt M y x m r e i) := by
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine tsum_congr fun e => ?_
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        simp only [Finset.mul_sum]
    _ ≤ (Finset.univ.filter (fun i => P.eclsOf i = c)).card • P.betaSig c :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi => by
          have h := P.keyAt_le M y x m k i
          rwa [(Finset.mem_filter.1 hi).2] at h
    _ = _ := by rw [nsmul_eq_mul]; rfl

/-- The simulated traces have at most `nEnt` entries. -/
theorem simTrace_length_le (look : P.Key M → Option P.Ch) (y : P.R.Y) (m : M) (e : P.Vals)
    (s : P.SimRand) : ((P.protocol M).simTrace look y m e s).1.length +
      ((P.protocol M).simTrace look y m e s).2.1.length ≤ (P.protocol M).μ := by
  rw [P.simTrace_eq M]
  unfold simAt viewAt
  split
  · simp
  · simpa using List.length_filter_le _ (List.finRange P.nEnt)

/-! ## The bound -/

/-- The extraction term: the class-wise bad-answer bounds `epsCls` charged the hash, verifier
and evaluated signing entries of each class, and `epsS` charged each signing query. -/
noncomputable def extTerm (εH p εΔ : ℝ≥0∞) (N qH qS : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin 5, ((qH + (P.classes M).Vc c + (P.classes M).μe c * qS : ℕ) : ℝ≥0∞) *
      P.epsCls εH p εΔ N c +
    qS * P.epsS N

/-- The key terms of the programmed entries of the signer (`gammaSig`) and of the hidden
entries of the ideal sampler (`gammaCls`). -/
noncomputable def keyTerm (qH qS : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin 5, ((qS * (qH + (P.classes M).Vc c + (P.classes M).μc c * qS) : ℕ) : ℝ≥0∞) *
    (P.gammaSig c + P.gammaCls c)

/-- The bound of the `k`-th hybrid step between the signer and the ideal sampler: the weighted
hiding advantages of `hideRed`, the flag probabilities of the hybrid games at the data samplers
of the laws `lawGgm` and `lawMid`, and the weighted PRG advantages of `prgRed`. -/
noncomputable def hybTerm (k : ℕ) {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) : ℝ≥0∞ :=
  ∑ i : Hid P.L.X, P.hidWt (some i) * P.B.hideAdv id i (P.hideRed M
      (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A) i) +
    (hybFlagProb (P.protocol M).witSampler (P.idealSampler M) (P.datSampler M P.lawGgm) k A +
      hybFlagProb (P.protocol M).witSampler (P.idealSampler M) (P.datSampler M P.lawMid) k A)
    + ∑ h : Option (Hid P.L.X), P.hidWt h *
      CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
        (MPCitH.expandRed (P.prgRed M
          (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A) h))

/-- The key term splits into the key terms of the signer and of the ideal sampler. -/
theorem keyTerm_eq (qH qS : ℕ) : P.keyTerm M qH qS =
    ∑ c : Fin 5, ((qS * (qH + (P.classes M).Vc c + (P.classes M).μc c * qS) : ℕ) : ℝ≥0∞) *
      P.gammaSig c +
    ∑ c : Fin 5, ((qS * (qH + (P.classes M).Vc c + (P.classes M).μc c * qS) : ℕ) : ℝ≥0∞) *
      P.gammaCls c := by
  simp only [keyTerm, mul_add, Finset.sum_add_distrib]

/-- **EUF-CMA of the seven-round VOLE-in-the-head signature.** For an arithmetically sound
relation with a slope decomposition `S`, challenges with the laws `Laws εH p εΔ`, accepted openings that do not
depend on the root, a layer private at every generated witness, a table bound `N` and every
forger with `qH` hash and `qS` signing queries, the EUF-CMA advantage is at most the relation
advantage of the straight-line reduction of `logExtractor`, the extraction term, the key terms
of the signer and of the ideal sampler, and the sum over the signing queries of the bounds
`hybTerm` of the hybrid steps. -/
theorem eufcma_le7 (hA : P.R.ArithSound) (S : P.L.Slopes) {εH p εΔ : ℝ≥0∞}
    (hL : P.Laws εH p εΔ) (hAcc : P.AccFixed) (hP : ∀ x ∈ P.R.gen.support, P.Private x)
    {N qH qS : ℕ} (hN : qH + (P.protocol M).V + (P.protocol M).μ * qS ≤ N)
    (A : (P.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (P.protocol M).relAdvantage (fun y w => P.R.stmt w = y)
        (slReductionCls (P.logExtractor M S hA hL N) A) +
      (P.extTerm M εH p εΔ N qH qS + P.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, P.hybTerm M k A := by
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
  have hH := Protocol.attAdvantage_hybrid_by winsOrFlag (P.protocol M).witSampler
    (P.idealSampler M) A
  have hD := Protocol.att_le_sim_cls (P.classes M) (P.idealSampler M) (δ := fun _ => 0)
    (Γ := fun _ => P.gammaCls) hZK (fun xw _ => P.idealSampler_classes M xw)
    (fun xw _ => P.idealSampler_keyBound M xw) A (fun _ => qH) hq
  have hSim := simAdvantage_le_slCls (P.logExtractor M S hA hL N) hN
    (P.simTrace_length_le M) A (fun _ => qH) hq
  have hTri : attAdvantageBy winsOrFlag (P.protocol M).witSampler A ≤
      attAdvantageBy winsOrFlag (P.idealSampler M) A +
        Advantage (attGameBy winsOrFlag (P.protocol M).witSampler A)
          (attGameBy winsOrFlag (P.idealSampler M) A) := by
    unfold attAdvantageBy Advantage
    refine (le_tsub_add (a := prTrue (attGameBy winsOrFlag (P.idealSampler M) A)
      Heap.empty)).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl le_sup_left
  have hHyb : ∑ k ∈ Finset.range qS,
      Advantage (chalGame (P.protocol M).witSampler
          (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A))
        (chalGame (P.idealSampler M)
          (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A)) ≤
      ∑ k ∈ Finset.range qS, P.hybTerm M k A :=
    Finset.sum_le_sum fun k _ =>
      P.advantage_chalGame_witSampler_idealSampler_le M hAcc k A
  have hKey := P.keyTerm_eq M qH qS
  simp only [mul_zero, zero_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hW hD
  unfold extTerm
  enn_linarith [hW, hTri, hH, hHyb, hD, hSim, hKey]

end Params7

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
