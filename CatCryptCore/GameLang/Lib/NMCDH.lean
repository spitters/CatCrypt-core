/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.NMGDH
public import CatCryptCore.Crypto.Assumptions.CDH

/-!
# The `n x m` computational Diffie-Hellman game from one pair

The `n x m` sides of `NMGDH.lean` (`n` public values `A_i`, `m` public values `B_j`, the test
`test(i, j, z)` of `z = cdh A_i B_j` and a decision oracle) against adversaries that ask at most
`q .test` tests and never ask the decision oracle. The bound is the computational Diffie-Hellman
assumption on one pair, with the loss factor `q .test + 1`.

The reduction `nmCdhRed qt B` receives one CDH challenge `X`, `Y`, rerandomises `X` at each of
the `n` indices and `Y` at each of the `m` indices (`GapDHRerand`), runs `B` against the ideal
answers at the rerandomised public values, logs the unblinded argument of every test, and outputs
the logged argument at a uniform index `k < qt + 1`. A test at a CDH value unblinds to the CDH
value of the challenge (`GapDHRerand.unblind_cdh`), and `B` asks at most `qt` tests, so the
guess hits the first such test with probability at least `1 / (qt + 1)` (`nmCdhFlag_le_run`).

The CDH game is `CDH_Game` at the key agreement of `G` (`GapDHDef.toDDHDef`), which agrees with
`cdh` on the key pairs of `μ`.

## Main definitions

* `GapDHDef.toDDHDef` — the key agreement and key generation of `G` as a `DDHDef`.
* `nmUnblind`, `nmCdhRedOracle`, `nmCdhOut`, `nmCdhRed` — the reduction to the CDH game.
* `nmCdhLogOracle` — the oracle of the reduction with the flag of a test at a CDH value.
* `nmCdhBound` — the bound at a grade: `(q .test + 1)` times the CDH advantage of `nmCdhRed`
  when `q .ddh = 0`, and `⊤` otherwise.
* `nmCdhLib` — the `n x m` CDH equivalence of the library.

## Main results

* `OracleAdv.run_support_inv_budget` — an invariant kept by the calls within a budget holds at
  the end of every run of an adversary within the budget.
* `nmCdhFlag_le_run`, `nmCdhFlag_le_out` — the flag is at most `qt + 1` times the success of the
  reduction.
* `cdh_advantage_nmCdhRed` — the CDH advantage of the reduction as a probability over key pairs.
* `nmCdh_keyed_adv_le` — the advantage is at most `q .test + 1` times the CDH advantage of
  `nmCdhRed (q .test)`.

## References

* Blanchet, *CryptoVerif: a computationally-sound security protocol verifier* (the `CDH` macro
  of the library of primitives).
* Blanchet, Boutry, Doczkal, Grégoire, Strub, *CV2EC: Getting the Best of Both Worlds*,
  CSF 2024, Sec. IV-C, Theorem 3 (the `n x m` CDH equivalence from the single-pair
  assumption by random self-reducibility, without compromise of exponents, with a guess of
  the test query).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

variable {D R α σ Sl : Type}

/-- **Support invariants within a budget.** An invariant `Inv r` of the oracle state at a budget
`r` that every call with room in the budget of its slot moves to the budget less that call holds,
at some budget, for the final state of every outcome of a run of an adversary within the
budget. -/
theorem run_support_inv_budget [DecidableEq Sl] (slot : D → Sl) (O : σ → D → PMF (R × σ))
    (Inv : (Sl → ℕ) → σ → Prop)
    (hpres : ∀ r s d, Inv r s → 0 < r (slot d) → ∀ z ∈ (O s d).support,
      Inv (Function.update r (slot d) (r (slot d) - 1)) z.2)
    (B : OracleAdv D R α) : ∀ (r : Sl → ℕ) (s : σ), B.IsSlotBound slot r → Inv r s →
      ∀ z ∈ (run O B s).support, ∃ r', Inv r' z.2 := by
  induction B with
  | ret a =>
    intro r s _ hs z hz
    rw [run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨r, hs⟩
  | rand p k ih =>
    intro r s hB hs z hz
    rw [run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b r s (fun t => hB t b) hs z hz
  | query d k ih =>
    intro r s hB hs z hz
    have hpos : 0 < r (slot d) := by
      have h1 := (hB (slot d)).1
      simp only [↓reduceIte] at h1
      omega
    have hk : ∀ a, (k a).IsSlotBound slot (Function.update r (slot d) (r (slot d) - 1)) := by
      intro a t
      have h2 := (hB t).2 a
      by_cases ht : slot d = t
      · subst ht
        simpa using h2
      · simpa [ht, Function.update_of_ne (Ne.symm ht)] using h2
    rw [run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    exact ih x.1 _ x.2 (hk x.1) (hpres r s d hs hpos x hx) z hz

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.Assumptions

/-- **The CDH game of a GapDH group**: its key agreement `dh` and key generation as a
`DDHDef`. -/
def GapDHDef.toDDHDef {W : Type} [SampleableType W] (G : GapDHDef W) : DDHDef W where
  ecdh := G.dh
  keygen := G.keygen
  keygen_isPure := G.keygen_isPure

end CatCrypt.Crypto.Assumptions

namespace CatCrypt.GameLang.Lib.NMDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Assumptions
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

/-! ## Arithmetic of the guess -/

/-- A bind of a Boolean distribution scaled by `c` is below a bind scaled by `c'` when it is so
at every point of the support. -/
theorem bind_true_mul_le {α : Type} (p : PMF α) (f g : α → PMF Bool) (c c' : ℝ≥0∞)
    (h : ∀ x ∈ p.support, c * f x true ≤ c' * g x true) :
    c * (p.bind f) true ≤ c' * (p.bind g) true := by
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ p.support
  · calc c * (p x * f x true) = p x * (c * f x true) := by ring
      _ ≤ p x * (c' * g x true) := mul_le_mul' le_rfl (h x hx)
      _ = c' * (p x * g x true) := by ring
  · simp [(PMF.apply_eq_zero_iff _ _).2 hx]

/-- **The guess of an index below `qt + 1`**, scaled by `qt + 1`, counts the indices at which the
event holds. -/
theorem mul_uniform_map_apply (qt : ℕ) (h : ℕ → Bool) :
    ((qt + 1 : ℕ) : ℝ≥0∞) * ((PMF.uniformFintype (Fin (qt + 1))).map fun k => h k.val) true =
      ∑ k ∈ Finset.range (qt + 1), if h k then 1 else 0 := by
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun k => if h k then (1 : ℝ≥0∞) else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  cases h k.val <;> simp [ENNReal.mul_inv_cancel]

/-- The scaled guess is at least `1` when the event holds at an index below `qt + 1`. -/
theorem one_le_mul_uniform_map (qt : ℕ) (h : ℕ → Bool) (k : ℕ) (hk : k < qt + 1)
    (hh : h k = true) :
    1 ≤ ((qt + 1 : ℕ) : ℝ≥0∞) *
      ((PMF.uniformFintype (Fin (qt + 1))).map fun k => h k.val) true := by
  rw [mul_uniform_map_apply]
  calc (1 : ℝ≥0∞) = if h k then 1 else 0 := by simp [hh]
    _ ≤ _ := Finset.single_le_sum (f := fun k => if h k then (1 : ℝ≥0∞) else 0)
        (fun _ _ => bot_le) (Finset.mem_range.2 hk)

/-- The scaled guess grows with the number of indices. -/
theorem mul_uniform_map_mono (h : ℕ → Bool) {qt qt' : ℕ} (hq : qt ≤ qt') :
    ((qt + 1 : ℕ) : ℝ≥0∞) * ((PMF.uniformFintype (Fin (qt + 1))).map fun k => h k.val) true ≤
      ((qt' + 1 : ℕ) : ℝ≥0∞) *
        ((PMF.uniformFintype (Fin (qt' + 1))).map fun k => h k.val) true := by
  rw [mul_uniform_map_apply, mul_uniform_map_apply]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

variable {S : CvSig} {W : Type} [SampleableType W]
variable {G : GapDHDef W} {μ : PMF (W × W)} {n m : ℕ} (Sy : NmGdhSyms S W G μ n m)
variable (Rr : GapDHRerand G μ)

/-! ## The reduction -/

/-- The unblinded argument of a test at the rerandomised tables `ra`, `rb` of `X`, `Yc`. -/
def nmUnblind (X Yc : W) (ra : Fin n → Rr.R × W) (rb : Fin m → Rr.R × W)
    (q : GdhOp × List (Val S)) : W :=
  Rr.unblind (ra (Sy.iOf (gdhArg q.2 0))).1 (rb (Sy.jOf (gdhArg q.2 1))).1 X Yc
    (Sy.wOf (gdhArg q.2 2))

/-- **The oracle of the CDH reduction** on the challenge `X`, `Yc` rerandomised as `ra`, `rb`:
the ideal answers at the rerandomised public values with the decision oracle answering `false`,
and the log of the unblinded arguments of the tests. -/
noncomputable def nmCdhRedOracle (X Yc : W) (ra : Fin n → Rr.R × W) (rb : Fin m → Rr.R × W)
    (L : List W) (q : GdhOp × List (Val S)) : PMF (List (Val S) × List W) :=
  PMF.pure (nmAns Sy false (fun _ _ _ => false) (fun i => (ra i).2) (fun j => (rb j).2) q,
    if q.1 = .test then L ++ [nmUnblind Sy Rr X Yc ra rb q] else L)

/-- The output of the CDH reduction with `qt + 1` guesses: rerandomise `X` at the `n` indices and
`Yc` at the `m` indices, run `B`, output the logged test argument at a uniform index. -/
noncomputable def nmCdhOut (qt : ℕ) (X Yc : W)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) : PMF W :=
  (PMF.piFin fun _ : Fin n => Rr.rer X).bind fun ra =>
    (PMF.piFin fun _ : Fin m => Rr.rer Yc).bind fun rb =>
      (OracleAdv.run (nmCdhRedOracle Sy Rr X Yc ra rb) B []).bind fun z =>
        (PMF.uniformFintype (Fin (qt + 1))).map fun k => z.2.getD k.val (Sy.wOf S.dfltVal)

/-- **The reduction of `n x m` CDH to the CDH game**, guessing one of `qt + 1` tests. -/
noncomputable def nmCdhRed (qt : ℕ) (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    CDH_Adversary W :=
  fun X Yc => liftPMF (nmCdhOut Sy Rr qt X Yc B)

/-- **The CDH advantage of the reduction** as a probability over the key pairs, when the key
generation of `G` is the lift of `μ`. -/
theorem cdh_advantage_nmCdhRed (hkg : G.keygen = liftPMF μ) (qt : ℕ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr qt B) =
      (μ.bind fun a => μ.bind fun b =>
        (nmCdhOut Sy Rr qt a.2 b.2 B).map fun z => decide (z = G.dh a.1 b.2)) true := by
  unfold CDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold CDH_Game
  simp only [SPComp.monad_bind_eq, nmCdhRed, GapDHDef.toDDHDef, hkg]
  rw [liftPMF_bind_apply]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [liftPMF_bind_apply, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [liftPMF_bind_apply, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-! ## The flag and the log -/

/-- **The oracle of the reduction with the flag** of a test at a CDH value of the rerandomised
public values. -/
noncomputable def nmCdhLogOracle (X Yc : W) (ra : Fin n → Rr.R × W) (rb : Fin m → Rr.R × W)
    (s : List W × Bool) (q : GdhOp × List (Val S)) : PMF (List (Val S) × (List W × Bool)) :=
  PMF.pure (nmAns Sy false (fun _ _ _ => false) (fun i => (ra i).2) (fun j => (rb j).2) q,
    if q.1 = .test then
      (s.1 ++ [nmUnblind Sy Rr X Yc ra rb q],
        s.2 || nmHit Sy (G := G) (fun i => (ra i).2) (fun j => (rb j).2) q)
    else s)

/-- **The flag is at most `qt + 1` times the success of the run of the reduction** at
rerandomised tables in the supports, for an adversary with at most `q .test` tests and no call of
the decision oracle. -/
theorem nmCdhFlag_le_run (X Yc : W) (ra : Fin n → Rr.R × W) (rb : Fin m → Rr.R × W)
    (hra : ∀ i, ra i ∈ (Rr.rer X).support) (hrb : ∀ j, rb j ∈ (Rr.rer Yc).support)
    (q : GdhOp → ℕ) (hq : q .ddh = 0)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((OracleAdv.run (nmFlagOracle Sy false (fun i => (ra i).2) (fun j => (rb j).2)) B
      false).map Prod.snd) true ≤
      ((q .test + 1 : ℕ) : ℝ≥0∞) * ((OracleAdv.run (nmCdhRedOracle Sy Rr X Yc ra rb) B []).bind
        fun z => (PMF.uniformFintype (Fin (q .test + 1))).map fun k =>
          decide (z.2.getD k.val (Sy.wOf S.dfltVal) = G.cdh X Yc)) true := by
  -- the log oracle maps to the flagged oracle within the budget (no decision query)
  have hflag : (OracleAdv.run (nmCdhLogOracle Sy Rr X Yc ra rb) B ([], false)).map
      (Prod.map id Prod.snd) =
      OracleAdv.run (nmFlagOracle Sy false (fun i => (ra i).2) (fun j => (rb j).2)) B false :=
    OracleAdv.run_map_state_budget Prod.fst (nmCdhLogOracle Sy Rr X Yc ra rb)
      (nmFlagOracle Sy false (fun i => (ra i).2) (fun j => (rb j).2)) Prod.snd
      (fun r _ => r .ddh = 0)
      (fun r s d hr hd => by
        obtain ⟨o, vs⟩ := d
        cases o <;> simp_all [nmCdhLogOracle, nmFlagOracle, nmAns, nmHit, PMF.pure_map])
      (fun r s d hr hd z _ => by
        grind)
      B q ([], false) hB hq
  -- the log oracle maps to the oracle of the reduction
  have hred : (OracleAdv.run (nmCdhLogOracle Sy Rr X Yc ra rb) B ([], false)).map
      (Prod.map id Prod.fst) = OracleAdv.run (nmCdhRedOracle Sy Rr X Yc ra rb) B [] :=
    OracleAdv.run_map_state (nmCdhLogOracle Sy Rr X Yc ra rb) (nmCdhRedOracle Sy Rr X Yc ra rb)
      Prod.fst (fun s d => by
        obtain ⟨o, vs⟩ := d
        cases o <;> simp [nmCdhLogOracle, nmCdhRedOracle, PMF.pure_map]) B ([], false)
  -- the invariant: at most `q .test` logged tests, and the flag only after a CDH value is logged
  have hinv := OracleAdv.run_support_inv_budget Prod.fst (nmCdhLogOracle Sy Rr X Yc ra rb)
    (fun r s => s.1.length + r .test ≤ q .test ∧ (s.2 = true → G.cdh X Yc ∈ s.1))
    (fun r s d hs hd z hz => by
      obtain ⟨hlen, hmem⟩ := hs
      simp only [nmCdhLogOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨o, vs⟩ := d
      cases o
      case test =>
        refine ⟨?_, fun hf => ?_⟩
        · simp only [↓reduceIte, List.length_append, List.length_singleton,
            Function.update_self]
          simp only at hd
          omega
        · simp only [↓reduceIte, Bool.or_eq_true] at hf ⊢
          rw [List.mem_append]
          rcases hf with hf | hf
          · exact Or.inl (hmem hf)
          · right
            simp only [nmHit, ddhOracle, Bool.and_eq_true, decide_eq_true_eq] at hf
            rw [List.mem_singleton, nmUnblind, hf.2]
            exact (Rr.unblind_cdh X Yc _ (hra _) _ (hrb _)).symm
      all_goals
        simp only [reduceCtorEq, ↓reduceIte]
        exact ⟨by rw [Function.update_of_ne (by decide)]; exact hlen, hmem⟩)
    B q ([], false) hB (by simp)
  rw [← hflag, ← hred, PMF.map_comp, PMF.bind_map]
  have hpure : ((OracleAdv.run (nmCdhLogOracle Sy Rr X Yc ra rb) B ([], false)).map
      (Prod.snd ∘ Prod.map id Prod.snd)) =
      (OracleAdv.run (nmCdhLogOracle Sy Rr X Yc ra rb) B ([], false)).bind
        fun z => PMF.pure z.2.2 := by
    rw [← PMF.bind_pure_comp]
    rfl
  rw [hpure, ← one_mul (PMF.bind _ _ true)]
  refine bind_true_mul_le _ _ _ _ _ fun z hz => ?_
  obtain ⟨r', hlen, hmem⟩ := hinv z hz
  cases hf : z.2.2
  · simp
  · obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 (hmem hf)
    rw [one_mul, PMF.pure_apply_self]
    refine one_le_mul_uniform_map (q .test)
      (fun k => decide ((Function.comp Prod.fst Prod.snd z).getD k (Sy.wOf S.dfltVal) =
        G.cdh X Yc)) k (by omega) ?_
    simp [List.getElem?_eq_getElem hk, hkz]

/-- **The flag in the ideal game over fresh tables is at most `q .test + 1` times the success of
the reduction** over a fresh challenge, for an adversary with at most `q .test` tests and no call
of the decision oracle. -/
theorem nmCdhFlag_le_out (q : GdhOp → ℕ) (hq : q .ddh = 0)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((nmPub μ n m).bind fun p =>
      (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) true ≤
      ((q .test + 1 : ℕ) : ℝ≥0∞) * (μ.bind fun a => μ.bind fun b =>
        (nmCdhOut Sy Rr (q .test) a.2 b.2 B).map fun z => decide (z = G.cdh a.2 b.2)) true := by
  have hconst : (nmPub μ n m).bind (fun p =>
      (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) =
      μ.bind fun _ => μ.bind fun _ => (nmPub μ n m).bind (fun p =>
        (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) := by
    simp only [PMF.bind_const]
  rw [hconst, ← one_mul (PMF.bind μ _ true)]
  refine bind_true_mul_le _ _ _ _ _ fun a ha => bind_true_mul_le _ _ _ _ _ fun b hb => ?_
  have hX : a.2 ∈ (μ.map Prod.snd).support := by
    rw [PMF.support_map]
    exact ⟨a, ha, rfl⟩
  have hY : b.2 ∈ (μ.map Prod.snd).support := by
    rw [PMF.support_map]
    exact ⟨b, hb, rfl⟩
  rw [← nmPub_rer Rr a.2 b.2 hX hY]
  simp only [nmCdhOut, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_true_mul_le _ _ _ _ _ fun ra hra => bind_true_mul_le _ _ _ _ _ fun rb hrb => ?_
  rw [one_mul]
  exact nmCdhFlag_le_run Sy Rr a.2 b.2 ra rb (mem_support_piFin hra) (mem_support_piFin hrb) q hq
    B hB

/-- The CDH advantage of the reduction with the CDH value of the public values, when `dh` and
`cdh` agree on the key pairs of `μ`. -/
theorem cdh_advantage_nmCdhRed_cdh (hkg : G.keygen = liftPMF μ)
    (hdh : ∀ a ∈ μ.support, ∀ b ∈ μ.support, G.dh a.1 b.2 = G.cdh a.2 b.2) (qt : ℕ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr qt B) =
      (μ.bind fun a => μ.bind fun b =>
        (nmCdhOut Sy Rr qt a.2 b.2 B).map fun z => decide (z = G.cdh a.2 b.2)) true := by
  rw [cdh_advantage_nmCdhRed Sy Rr hkg]
  congr 1
  refine PMF.bind_congr_support _ _ _ fun a ha => PMF.bind_congr_support _ _ _ fun b hb => ?_
  rw [hdh a ha b hb]

/-! ## The bound and the equivalence -/

/-- **`n x m` CDH from one pair, with the loss factor `q .test + 1`.** For an adversary with at
most `q .test` tests and no call of the decision oracle, the advantage between the keyed games of
the `n x m` sides is at most `q .test + 1` times the CDH advantage of `nmCdhRed (q .test)`, when
the key generation of `G` is the lift of `μ` and `dh` agrees with `cdh` on its key pairs. -/
theorem nmCdh_keyed_adv_le (hkg : G.keygen = liftPMF μ)
    (hdh : ∀ a ∈ μ.support, ∀ b ∈ μ.support, G.dh a.1 b.2 = G.cdh a.2 b.2)
    (q : GdhOp → ℕ) (hq : q .ddh = 0)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (nmRealSide Sy).keyed (nmIdealSide Sy).keyed B ≤
      ((q .test + 1 : ℕ) : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr (q .test) B) := by
  rw [cdh_advantage_nmCdhRed_cdh Sy Rr hkg hdh]
  exact (nm_adv_le_flag Sy B).trans (nmCdhFlag_le_out Sy Rr q hq B hB)

/-- The scaled CDH advantage of the reduction grows with the number of guesses. -/
theorem nmCdhRed_mul_mono (hkg : G.keygen = liftPMF μ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) {qt qt' : ℕ} (h : qt ≤ qt') :
    ((qt + 1 : ℕ) : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr qt B) ≤
      ((qt' + 1 : ℕ) : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr qt' B) := by
  rw [cdh_advantage_nmCdhRed Sy Rr hkg, cdh_advantage_nmCdhRed Sy Rr hkg]
  simp only [nmCdhOut, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_true_mul_le _ _ _ _ _ fun a _ => bind_true_mul_le _ _ _ _ _ fun b _ =>
    bind_true_mul_le _ _ _ _ _ fun ra _ => bind_true_mul_le _ _ _ _ _ fun rb _ =>
      bind_true_mul_le _ _ _ _ _ fun z _ => ?_
  exact mul_uniform_map_mono
    (fun k => decide (z.2.getD k (Sy.wOf S.dfltVal) = G.dh a.1 b.2)) h

/-- **The bound of `n x m` CDH at a grade**: `q .test + 1` times the CDH advantage of
`nmCdhRed (q .test)` when the grade has no call of the decision oracle, and `⊤` otherwise. -/
noncomputable def nmCdhBound (q : GdhOp → ℕ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) : ℝ≥0∞ :=
  if q .ddh = 0 then
    ((q .test + 1 : ℕ) : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr (q .test) B)
  else ⊤

/-- The bound of `n x m` CDH is monotone in the grade. -/
theorem nmCdhBound_mono (hkg : G.keygen = liftPMF μ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    Monotone fun q => nmCdhBound Sy Rr q B := by
  intro q q' hqq
  by_cases h' : q' .ddh = 0
  · have h : q .ddh = 0 := by
      have := hqq .ddh
      grind
    simp only [nmCdhBound, h, h', ↓reduceIte]
    exact nmCdhRed_mul_mono Sy Rr hkg B (hqq .test)
  · simp only [nmCdhBound, h', ↓reduceIte]
    exact le_top

variable (nq : GdhOp → ParamId)

/-- **The advantage of the `n x m` CDH game of the library.** Against every adversary within a
grade without calls of the decision oracle, admitted by the replication parameters, the advantage
between the replications of the `n x m` sides is at most `q .test + 1` times the CDH advantage of
`nmCdhRed (q .test)`. -/
theorem nmCdh_adv_le (hkg : G.keygen = liftPMF μ)
    (hdh : ∀ a ∈ μ.support, ∀ b ∈ μ.support, G.dh a.1 b.2 = G.cdh a.2 b.2)
    (q : GdhOp → ℕ) (hq : q .ddh = 0) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((((nmRealSide Sy).game gdhOps (nmArgTy Sy)).reuse q 0 nq).repl ρ dflt)
      ((((nmIdealSide Sy).game gdhOps (nmArgTy Sy)).reuse q 0 nq).repl ρ dflt) B ≤
      ((q .test + 1 : ℕ) : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmCdhRed Sy Rr (q .test) B) := by
  rw [Side.reuse_game, Side.reuse_game]
  simp only [KeyedGame.advantage]
  rw [(nmRealSide Sy).accept_toPkg gdhOps (nmArgTy Sy) nq q ρ hρ mem_gdhOps
      (nmRealSide_toPkgOk Sy) dflt B hB,
    (nmIdealSide Sy).accept_toPkg gdhOps (nmArgTy Sy) nq q ρ hρ mem_gdhOps
      (nmIdealSide_toPkgOk Sy) dflt B hB]
  exact nmCdh_keyed_adv_le Sy Rr hkg hdh q hq B hB

/-- **The `n x m` CDH equivalence of the library** (CryptoVerif's `CDH` without compromise of
exponents): the replications of the one-shot games of `nmRealSide` and `nmIdealSide` with the
injective replication parameters `nq`, with the bound `nmCdhBound`, `q .test + 1` times the CDH
advantage of `nmCdhRed (q .test)` at the grades without calls of the decision oracle. -/
noncomputable def nmCdhLib (hkg : G.keygen = liftPMF μ)
    (hdh : ∀ a ∈ μ.support, ∀ b ∈ μ.support, G.dh a.1 b.2 = G.cdh a.2 b.2)
    (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (J := slotIface S GdhOp fun _ => 1) (nmArgTy Sy) (nmResTy Sy)
    ((nmRealSide Sy).game gdhOps (nmArgTy Sy)) ((nmIdealSide Sy).game gdhOps (nmArgTy Sy)) 0 nq
    hnq dflt
    (fun q => by
      rw [Side.reuse_game]
      exact (nmRealSide Sy).sideB_toPkg gdhOps (nmArgTy Sy) nq q (nmRealSide_toPkgOk Sy))
    (fun o => by
      rw [Side.reuse_game]
      exact (nmRealSide Sy).sideDecl?_oset (nmArgTy Sy) nq 0 o gdhOps (mem_gdhOps o))
    (fun q => by
      rw [Side.reuse_game]
      exact (nmIdealSide Sy).sideB_toPkg gdhOps (nmArgTy Sy) nq q (nmIdealSide_toPkgOk Sy))
    (fun o => by
      rw [Side.reuse_game]
      exact (nmIdealSide Sy).sideDecl?_oset (nmArgTy Sy) nq 0 o gdhOps (mem_gdhOps o))
    (nmCdhBound Sy Rr) (nmCdhBound_mono Sy Rr hkg)
    (fun q ρ hρ B hB => by
      by_cases hq : q .ddh = 0
      · simp only [nmCdhBound, hq, ↓reduceIte]
        exact nmCdh_adv_le Sy Rr nq hkg hdh q hq ρ (fun o => (hρ o).ge) dflt B hB
      · simp only [nmCdhBound, hq, ↓reduceIte]
        exact le_top)

end CatCrypt.GameLang.Lib.NMDH
