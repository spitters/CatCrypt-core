/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.SignedDHSigReduction
public import CatCryptCore.Crypto.KeyExchange.AKE.TestSession

/-!
# AKE security of signed Diffie–Hellman

For every adversary `A` against the AKE game of `sdhProtocol cg S` with `ns`
session slots and every freshness mode (forward secrecy and key-compromise
impersonation allowed or not),

```
AKE_Advantage A ≤ Σ_{i ≠ r} DDH_Advantage (ddhReduction i r A)
               + Σ_j (eufcmaAdvantage (sigReduction ns true j A)
                      + eufcmaAdvantage (sigReduction ns false j A))
               + 2 · #{(i, r) | i < r} / |S|
```

where `ddhReduction i r A` is the DDH distinguisher that embeds its challenge in
the initiator slot `i` and the responder slot `r`, `sigReduction ns b j A` is the
EUF-CMA forger for party `j` running the game with test bit `b`, and the last term
bounds the probability that two session slots draw the same ephemeral exponent in
the real and in the random game.

## Proof

For each test bit, a winning outcome either has distinct ephemeral exponents and a
pair of slots `(i, r)` matching around the tested session, which is unique
(`pairE_unique`); or has a collision of exponents; or has no matching pair, in
which case the tested session accepted on a message its uncorrupted peer never
signed. The first part is the restricted game `pairDist`, whose distance between
the bits is a DDH advantage (`pairDist_dist_eq_DDH`); the last part is at most an
EUF-CMA advantage per peer (`sig_forgery_le`).

## Main results

* `prob_not_injective` — the collision bound for uniform session coins
* `pairE_unique` — at most one matching pair of slots with distinct exponents
* `akeDist_le` — the output probability of each game is at most the restricted
  games plus the collision and forgery terms, and at least the restricted games
* `signedDH_ake_advantage_le` — the AKE bound
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

/-- The pairs of slots `i < r`. -/
def pairsLt (ns : ℕ) : Finset (Fin ns × Fin ns) := Finset.univ.filter fun p => p.1 < p.2

/-- The pairs of distinct slots. -/
def pairsNe (ns : ℕ) : Finset (Fin ns × Fin ns) := Finset.univ.filter fun p => p.1 ≠ p.2

/-- **Collision bound.** Uniform coins of `ns` slots are not injective with
probability at most the number of pairs `i < r` divided by `|R|`. -/
theorem prob_not_injective (ns : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    (PMF.uniformFintype (Fin ns → R)).toOuterMeasure {rs | ¬ Function.Injective rs} ≤
      ((pairsLt ns).card : ℝ≥0∞) / Fintype.card R := by
  classical
  have hsub : {rs : Fin ns → R | ¬ Function.Injective rs} ⊆
      ⋃ p ∈ pairsLt ns, {rs | rs p.1 = rs p.2} := by
    intro rs hrs
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hrs
    obtain ⟨a, b, hab, hne⟩ := hrs
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, pairsLt, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop, Prod.exists]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
  have hpair : ∀ p ∈ pairsLt ns,
      (PMF.uniformFintype (Fin ns → R)).toOuterMeasure {rs | rs p.1 = rs p.2} ≤
        1 / Fintype.card R := by
    intro p hp
    have hne : p.2 ≠ p.1 := by
      simp only [pairsLt, Finset.mem_filter] at hp
      exact ne_of_gt hp.2
    rw [← Constructions.ECBCPRF.uniform_bind_update p.1, PMF.toOuterMeasure_bind_apply]
    have hc : ∀ f : Fin ns → R,
        ((PMF.uniformFintype R).map (Function.update f p.1)).toOuterMeasure
          {rs | rs p.1 = rs p.2} = 1 / Fintype.card R := by
      intro f
      rw [PMF.toOuterMeasure_map_apply]
      have : (Function.update f p.1) ⁻¹' {rs | rs p.1 = rs p.2} = {f p.2} := by
        ext a
        simp [Function.update_of_ne hne]
      rw [this, PMF.toOuterMeasure_uniformFintype_apply]
      simp
    simp only [hc]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul, div_eq_mul_inv]

variable {Pty : Type} [DecidableEq Pty] {cg : CyclicGroupDef} {PK SK Sig : Type}
  [Inhabited Sig] {S : PSigScheme (SigMsg Pty cg.G) PK SK Sig}

local notation "SP" => sdhProtocol cg S

omit [DecidableEq Pty] in
/-- With distinct session coins, at most one pair of slots matches around the tested
session in a reachable state. -/
theorem pairE_unique {ns : ℕ} (rs : Fin ns → cg.S) (hinj : Function.Injective rs)
    (g : GState SP) (hR : Reach (fun k => cg.exp (rsAt (P := SP) rs k)) g)
    (i r i' r' : Fin ns) (h : pairE i.val r.val g) (h' : pairE i'.val r'.val g) :
    (i, r) = (i', r') := by
  have hexp : ∀ a b : Fin ns, cg.exp (rsAt (P := SP) rs a.val) = cg.exp (rsAt (P := SP) rs b.val) →
      a = b := by
    intro a b hab
    simp only [rsAt, dite_eq_left a.isLt, dite_eq_left b.isLt] at hab
    exact hinj (cg.exp_injective hab)
  obtain ⟨si, sr, X, Y, hi, hr, hir, hrr, hsi, hsr, ht⟩ := h
  obtain ⟨si', sr', X', Y', hi', hr', hir', hrr', hsi', hsr', ht'⟩ := h'
  have hYr : Y = cg.exp (rsAt (P := SP) rs r.val) := by
    have := (hR r.val sr hr).2
    rcases hsr with h | h <;> simp only [hrr, h] at this <;> exact this.1
  have hYr' : Y' = cg.exp (rsAt (P := SP) rs r'.val) := by
    have := (hR r'.val sr' hr').2
    rcases hsr' with h | h <;> simp only [hrr', h] at this <;> exact this.1
  have hXi : X = cg.exp (rsAt (P := SP) rs i.val) := by
    have := (hR i.val si hi).2
    simp only [hir, hsi] at this
    exact this.1
  have hXi' : X' = cg.exp (rsAt (P := SP) rs i'.val) := by
    have := (hR i'.val si' hi').2
    simp only [hir', hsi'] at this
    exact this.1
  have hfin : ∀ a b : Fin ns, a.val = b.val → a = b := fun a b h => Fin.ext h
  rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> rw [ht] at ht' <;>
    have hk := Option.some.inj ht'
  · -- tested = i = i'
    have hii : i = i' := hfin _ _ hk
    subst hii
    rw [hi] at hi'
    obtain rfl := Option.some.inj hi'
    rw [hsi] at hsi'
    simp only [St.initDone.injEq] at hsi'
    obtain ⟨rfl, rfl⟩ := hsi'
    rw [hYr] at hYr'
    rw [hexp r r' hYr']
  · -- tested = i = r'
    rw [hk] at hi
    rw [hi] at hr'
    obtain rfl := Option.some.inj hr'
    rw [hir] at hrr'
    exact absurd hrr' (by simp)
  · -- tested = r = i'
    rw [hk] at hr
    rw [hr] at hi'
    obtain rfl := Option.some.inj hi'
    rw [hrr] at hir'
    exact absurd hir' (by simp)
  · -- tested = r = r'
    have hrr₀ : r = r' := hfin _ _ hk
    subst hrr₀
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    have hXX : X = X' := by
      rcases hsr with h | h <;> rcases hsr' with h' | h' <;> rw [h] at h' <;> simp_all
    rw [hXi, hXi'] at hXX
    rw [hexp i i' hXX]

variable [Fintype Pty]

omit [Fintype Pty] in
/-- On every outcome of a run of the game, the state is reachable for the game's
shares and has at most `ns` sessions. -/
theorem run_game_inv (ns : ℕ) (b : Bool) (kr : Pty → S.KR) (rs : Fin ns → cg.S) (K : cg.G)
    (B : OracleAdv (Query SP) (Reply SP) Bool) :
    ∀ x ∈ (OracleAdv.run (oracle ns b kr rs K) B (GState.init SP)).support,
      Reach (fun k => cg.exp (rsAt (P := SP) rs k)) x.2 ∧ x.2.sessions.length ≤ ns := by
  rw [funext₂ (oracle_eq_sdhOracle cg S ns b kr rs K)]
  refine OracleAdv.run_support_inv _ (fun g => Reach (gameEnv cg S ns b kr rs K).sh g ∧
    g.sessions.length ≤ ns) ?_ B _ ⟨reach_init _, by simp [GState.init]⟩
  intro g d y ⟨hR, hl⟩ hy
  obtain ⟨σ', rfl⟩ := sdhOracle_support _ _ g d y hy
  exact ⟨(reach_stepResult _ g hR d σ').1, (reach_stepResult _ g hR d σ').2 hl⟩

omit [DecidableEq Pty] [Fintype Pty] in
theorem pairE_lt {ns : ℕ} (g : GState SP) (hl : g.sessions.length ≤ ns) (i r : ℕ)
    (h : pairE i r g) : i < ns ∧ r < ns ∧ i ≠ r := by
  obtain ⟨si, sr, X, Y, hi, hr, hir, hrr, -, -, -⟩ := h
  have h1 := (List.getElem?_eq_some_iff.mp hi).1
  have h2 := (List.getElem?_eq_some_iff.mp hr).1
  refine ⟨by omega, by omega, ?_⟩
  rintro rfl
  rw [hi] at hr
  obtain rfl := Option.some.inj hr
  rw [hir] at hrr
  exact absurd hrr (by simp)

open Classical in
/-- **Decomposition of a run.** For fixed coins, the probability of the adversary's
bit with freshness is at least the sum of the restricted events over pairs of
distinct slots, and at most that sum plus the collision indicator and the
unmatched events over the peers. -/
theorem run_decompose (mode : FreshMode) (ns : ℕ) (b : Bool) (kr : Pty → S.KR)
    (rs : Fin ns → cg.S) (K : cg.G) (B : OracleAdv (Query SP) (Reply SP) Bool) :
    let p := OracleAdv.run (oracle ns b kr rs K) B (GState.init SP)
    (∑ q ∈ pairsNe ns, (p.map fun x => decide (x.1 = true ∧ fresh mode x.2 = true ∧
        pairE q.1.val q.2.val x.2 ∧ Function.Injective rs)) true) ≤
      (p.map fun x => x.1 && fresh mode x.2) true ∧
    (p.map fun x => x.1 && fresh mode x.2) true ≤
      (∑ q ∈ pairsNe ns, (p.map fun x => decide (x.1 = true ∧ fresh mode x.2 = true ∧
        pairE q.1.val q.2.val x.2 ∧ Function.Injective rs)) true) +
      (if Function.Injective rs then 0 else 1) +
      ∑ j, (p.map fun x => decide (fresh mode x.2 = true ∧ (∀ i r, ¬ pairE i r x.2) ∧
        peerOfTested x.2 = some j)) true := by
  intro p
  simp only [map_apply_true]
  have hinv := run_game_inv ns b kr rs K B
  -- the sum over pairs is the event with a matching pair
  have hsum : Function.Injective rs →
      (∑ q ∈ pairsNe ns, p.toOuterMeasure {x | decide (x.1 = true ∧ fresh mode x.2 = true ∧
        pairE q.1.val q.2.val x.2 ∧ Function.Injective rs) = true}) =
      p.toOuterMeasure {x | x.1 = true ∧ fresh mode x.2 = true ∧ ∃ i r, pairE i r x.2} := by
    intro hinj
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ p.support
    · obtain ⟨hR, hl⟩ := hinv x hx
      by_cases hE : x.1 = true ∧ fresh mode x.2 = true ∧ ∃ i r, pairE i r x.2
      · obtain ⟨h1, h2, i, r, hir⟩ := hE
        obtain ⟨hi, hr, -⟩ := pairE_lt x.2 hl i r hir
        rw [Finset.sum_eq_single (⟨i, hi⟩, ⟨r, hr⟩)]
        · have m₁ : x ∈ {x : Bool × GState SP | x.1 = true ∧ fresh mode x.2 = true ∧
              pairE i r x.2 ∧ Function.Injective rs} := ⟨h1, h2, hir, hinj⟩
          have m₂ : x ∈ {x : Bool × GState SP | x.1 = true ∧ fresh mode x.2 = true ∧
              ∃ i r, pairE i r x.2} := ⟨h1, h2, i, r, hir⟩
          simp only [decide_eq_true_eq]
          rw [Set.indicator_of_mem m₂]
          exact Set.indicator_of_mem m₁ _
        · intro q _ hq
          simp only [Set.indicator, Set.mem_ofPred_eq, decide_eq_true_eq]
          rw [ite_eq_right]
          rintro ⟨-, -, hq', -⟩
          exact hq (pairE_unique rs hinj x.2 hR q.1 q.2 ⟨i, hi⟩ ⟨r, hr⟩ hq' hir)
        · intro hq
          exfalso
          apply hq
          simp only [pairsNe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          intro h
          exact (pairE_lt x.2 hl i r hir).2.2 (congrArg Fin.val h)
      · rw [Finset.sum_eq_zero]
        · simp [Set.indicator, hE]
        · intro q _
          simp only [Set.indicator, Set.mem_ofPred_eq, decide_eq_true_eq]
          rw [ite_eq_right]
          rintro ⟨h1, h2, hq, -⟩
          exact hE ⟨h1, h2, _, _, hq⟩
    · have h0 : p x = 0 := (PMF.apply_eq_zero_iff p x).mpr hx
      simp [Set.indicator, h0]
  refine ⟨?_, ?_⟩
  · by_cases hinj : Function.Injective rs
    · rw [hsum hinj]
      refine MeasureTheory.measure_mono fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    · rw [Finset.sum_eq_zero]
      · exact bot_le
      · intro q _
        rw [← MeasureTheory.measure_empty (μ := p.toOuterMeasure)]
        congr 1
        ext x
        simp [hinj]
  · by_cases hinj : Function.Injective rs
    · rw [hsum hinj, ite_eq_left hinj, add_zero]
      have hcover : ∀ x ∈ p.support, x ∈ {x : Bool × GState SP | (x.1 && fresh mode x.2) = true} →
          x ∈ {x : Bool × GState SP | x.1 = true ∧ fresh mode x.2 = true ∧ ∃ i r, pairE i r x.2} ∪
            ⋃ j, {x : Bool × GState SP | decide (fresh mode x.2 = true ∧
              (∀ i r, ¬ pairE i r x.2) ∧ peerOfTested x.2 = some j) = true} := by
        intro x hx hout
        simp only [Set.mem_ofPred_eq, Bool.and_eq_true] at hout
        by_cases hE : ∃ i r, pairE i r x.2
        · exact Or.inl ⟨hout.1, hout.2, hE⟩
        · right
          push Not at hE
          obtain ⟨k, s, sid, hk, hs, -⟩ := fresh_unrevealed mode x.2 hout.2
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, decide_eq_true_eq]
          exact ⟨s.peer, hout.2, hE, by simp [peerOfTested, hk, hs]⟩
      refine (toOuterMeasure_mono_support p _ _ hcover).trans ?_
      refine (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ?_)
      exact MeasureTheory.measure_iUnion_fintype_le _ _
    · rw [ite_eq_right hinj]
      have hle : ∀ s : Set (Bool × GState SP), p.toOuterMeasure s ≤ 1 := by
        intro s
        rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe p]
        exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
      refine le_trans (hle _) ?_
      calc (1 : ℝ≥0∞) ≤ _ + 1 := le_add_self
        _ ≤ _ := le_self_add

/-! ## Lifting through the coins -/

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem bind_apply_le_split {α β ι κ : Type} (Q : Finset ι) (J : Finset κ) (p : PMF α)
    (f h : α → PMF β) (g : ι → α → PMF β) (k : κ → α → PMF β) (c : β)
    (hf : ∀ a, f a c ≤ (∑ q ∈ Q, g q a c) + h a c + ∑ j ∈ J, k j a c) :
    (p.bind f) c ≤ (∑ q ∈ Q, (p.bind (g q)) c) + (p.bind h) c + ∑ j ∈ J, (p.bind (k j)) c := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_add,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
  gcongr
  exact hf a

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem sum_bind_apply_le {α β ι : Type} (Q : Finset ι) (p : PMF α) (f : α → PMF β)
    (g : ι → α → PMF β) (c : β) (hf : ∀ a, (∑ q ∈ Q, g q a c) ≤ f a c) :
    (∑ q ∈ Q, (p.bind (g q)) c) ≤ (p.bind f) c := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum]
  gcongr
  exact hf a

variable (cg S) in
open Classical in
/-- The distribution of a collision of session coins, with the game's other coins. -/
noncomputable def collDist (ns : ℕ) : PMF Bool :=
  (PMF.uniformFintype (Pty → S.KR)).bind fun _ =>
  (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
  (PMF.uniformFintype cg.G).bind fun _ =>
    PMF.pure (decide (¬ Function.Injective rs))

omit [Inhabited Sig] in
theorem collDist_le (ns : ℕ) :
    collDist cg S (Pty := Pty) ns true ≤ ((pairsLt ns).card : ℝ≥0∞) / Fintype.card cg.S := by
  classical
  unfold collDist
  simp only [PMF.bind_const]
  have hbp : ((PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
      PMF.pure (decide ¬Function.Injective rs)) =
      (PMF.uniformFintype (Fin ns → cg.S)).map fun rs => decide ¬Function.Injective rs :=
    PMF.bind_pure_comp _ _
  rw [hbp, map_apply_true]
  refine le_trans (le_of_eq ?_) (prob_not_injective ns cg.S)
  congr 1
  ext rs
  simp

open Classical in
/-- **Decomposition of the game.** For each test bit, the output probability of the
game is at least the sum of the restricted games over pairs of distinct slots, and
at most that sum plus the collision probability and the unmatched events over the
peers. -/
theorem akeDist_le (mode : FreshMode) (ns : ℕ) (b : Bool) (A : AKEAdversary SP) :
    (∑ q ∈ pairsNe ns, pairDist cg S mode ns b q.1 q.2 A true) ≤ akeDist SP mode ns b A true ∧
    akeDist SP mode ns b A true ≤ (∑ q ∈ pairsNe ns, pairDist cg S mode ns b q.1 q.2 A true) +
      collDist cg S ns true + ∑ j, unmatchedDist S mode ns b j A true := by
  refine ⟨?_, ?_⟩
  · unfold pairDist akeDist
    refine sum_bind_apply_le _ _ _ _ _ fun kr => ?_
    refine sum_bind_apply_le _ _ _ _ _ fun rs => ?_
    refine sum_bind_apply_le _ _ _ _ _ fun K => ?_
    exact (run_decompose mode ns b kr rs K (A (pkOf kr))).1
  · unfold pairDist akeDist collDist unmatchedDist
    refine bind_apply_le_split _ _ _ _ _ _ _ _ fun kr => ?_
    refine bind_apply_le_split _ _ _ _ _ _ _ _ fun rs => ?_
    refine bind_apply_le_split _ _ _ _ _ _ _ _ fun K => ?_
    have h := (run_decompose mode ns b kr rs K (A (pkOf kr))).2
    convert h using 3
    by_cases hinj : Function.Injective rs <;> simp [hinj]

/-- **AKE security of signed Diffie–Hellman.** For every adversary `A`, number of
session slots `ns` and freshness mode, the AKE advantage is at most the sum over pairs
of distinct slots `(i, r)` of the DDH advantages of `ddhReduction i r A`, plus the sum
over parties `j` of the EUF-CMA advantages of the signature reductions for `j` with
test bits `true` and `false`, plus twice the collision bound for the session coins.
Each reduction runs `A` once. -/
theorem signedDH_ake_advantage_le [Inhabited SK] (mode : FreshMode) (ns : ℕ)
    (A : AKEAdversary SP) :
    AKE_Advantage SP mode ns A ≤
      (∑ q ∈ pairsNe ns, cg.DDH_Advantage (ddhReduction cg S mode ns q.1 q.2 A)) +
      (∑ j, (eufcmaAdvantage S.toSigScheme (toEUFAdversary (sigReduction S ns true j A)) +
        eufcmaAdvantage S.toSigScheme (toEUFAdversary (sigReduction S ns false j A)))) +
      2 * (((pairsLt ns).card : ℝ≥0∞) / Fintype.card cg.S) := by
  rw [AKE_Advantage_eq]
  set G₁ := ∑ q ∈ pairsNe ns, pairDist cg S mode ns true q.1 q.2 A true
  set G₀ := ∑ q ∈ pairsNe ns, pairDist cg S mode ns false q.1 q.2 A true
  set C := collDist cg S (Pty := Pty) ns true
  set U₁ := ∑ j, unmatchedDist S mode ns true j A true
  set U₀ := ∑ j, unmatchedDist S mode ns false j A true
  obtain ⟨hG₁, hP₁⟩ := akeDist_le mode ns true A
  obtain ⟨hG₀, hP₀⟩ := akeDist_le mode ns false A
  have hd₁ : akeDist SP mode ns true A true - akeDist SP mode ns false A true ≤
      (G₁ - G₀) + (C + U₁) := by
    rw [tsub_le_iff_right]
    calc akeDist SP mode ns true A true ≤ G₁ + C + U₁ := hP₁
      _ ≤ (G₁ - G₀ + G₀) + C + U₁ := by gcongr; exact le_tsub_add
      _ = (G₁ - G₀) + (C + U₁) + G₀ := by ring
      _ ≤ (G₁ - G₀) + (C + U₁) + akeDist SP mode ns false A true := by gcongr
  have hd₀ : akeDist SP mode ns false A true - akeDist SP mode ns true A true ≤
      (G₀ - G₁) + (C + U₀) := by
    rw [tsub_le_iff_right]
    calc akeDist SP mode ns false A true ≤ G₀ + C + U₀ := hP₀
      _ ≤ (G₀ - G₁ + G₁) + C + U₀ := by gcongr; exact le_tsub_add
      _ = (G₀ - G₁) + (C + U₀) + G₁ := by ring
      _ ≤ (G₀ - G₁) + (C + U₀) + akeDist SP mode ns true A true := by gcongr
  have hG : (G₁ - G₀) ⊔ (G₀ - G₁) ≤
      ∑ q ∈ pairsNe ns, cg.DDH_Advantage (ddhReduction cg S mode ns q.1 q.2 A) := by
    refine (sum_dist_le _ _ _).trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_))
    have hne : q.1 ≠ q.2 := by simpa [pairsNe] using hq
    exact pairDist_dist_eq_DDH mode ns q.1 q.2 hne A
  have hU : ∀ b, (∑ j, unmatchedDist S mode ns b j A true) ≤
      ∑ j, eufcmaAdvantage S.toSigScheme (toEUFAdversary (sigReduction S ns b j A)) :=
    fun b => Finset.sum_le_sum fun j _ => sig_forgery_le mode ns b j A
  have hC := collDist_le (cg := cg) (S := S) (Pty := Pty) ns
  calc _ ≤ ((G₁ - G₀) + (C + U₁)) ⊔ ((G₀ - G₁) + (C + U₀)) := max_le_max hd₁ hd₀
    _ ≤ ((G₁ - G₀) ⊔ (G₀ - G₁)) + (C + U₁) + (C + U₀) := by
        set M := (G₁ - G₀) ⊔ (G₀ - G₁)
        refine max_le ?_ ?_
        · calc (G₁ - G₀) + (C + U₁) ≤ M + (C + U₁) := by gcongr; exact le_sup_left
            _ ≤ M + (C + U₁) + (C + U₀) := (le_self_add : M + (C + U₁) ≤ M + (C + U₁) + (C + U₀))
        · calc (G₀ - G₁) + (C + U₀) ≤ M + (C + U₀) := by gcongr; exact le_sup_right
            _ ≤ M + (C + U₀) + (C + U₁) := (le_self_add : M + (C + U₀) ≤ M + (C + U₀) + (C + U₁))
            _ = M + (C + U₁) + (C + U₀) := by ring
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        have h1 := hU true
        have h0 := hU false
        calc ((G₁ - G₀) ⊔ (G₀ - G₁)) + (C + U₁) + (C + U₀)
            = ((G₁ - G₀) ⊔ (G₀ - G₁)) + (U₁ + U₀) + (C + C) := by ring
          _ ≤ _ := by
              rw [two_mul]
              gcongr

end CatCrypt.Crypto.AKE.SignedDH
