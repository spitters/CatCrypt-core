/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.HintSim

/-!
# The hinted games at the unhinted stream

At `HintStream.unhinted`, whose simulator ignores the hint, the hinted simulated game, the forking
run, the relation reduction and the relation game are the unhinted ones, and under statistical
HVZK at distance `0` the hint-HVZK advantage is `0`. The forking bound of the unhinted games
follows from the forking bound with hints.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM


open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.OracleForking
open scoped ENNReal

variable {P : Sigma} {M : Type} [DecidableEq M] {qH qS : ℕ}

/-! ## The unhinted stream reproduces the unhinted games -/

/-- The transcript source of the unhinted stream is the simulated oracle of the protocol of
`P` at `x`. -/
theorem srcStep_unhinted (x : P.Stmt) :
    srcStep (P := P) (M := M) (fun _ => (HintStream.unhinted P).src x ()) =
      simStep (G := P.toProtocol M) x := by
  funext s q
  cases q with
  | inl k => rfl
  | inr m =>
    simp only [srcStep, simStep, sampleVec]
    congr 1
    rw [← PMF.uniformFintype_map_equiv (Equiv.funUnique (Fin 1) P.Ch).symm, PMF.bind_map]
    simp only [HintStream.src, HintStream.unhinted, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun e => congrArg _ (funext fun s => ?_))
    simp [srcOut, simSignOut, traceOut, Sigma.simTrace_toProtocol]

/-- Sampling the hints of the unhinted stream reads the constant stream of `()`. -/
theorem bind_hints_unhinted {γ : Type} (xw : P.Stmt × P.Wit)
    (F : (ℕ → (HintStream.unhinted P).Hint) → PMF γ) :
    ((HintStream.unhinted P).hints xw).bind F = F fun _ => () :=
  PMF.pure_bind _ _

/-- At the unhinted stream the hinted simulated game is the simulated game. -/
theorem hintSimGame_unhinted (A : Adversary P M qH qS) :
    hintSimGame (HintStream.unhinted P) A = simGame A := by
  unfold hintSimGame simGame gameDist
  simp only [bind_hints_unhinted, srcStep_unhinted]

/-- At the unhinted stream the hinted simulated advantage is the simulated advantage. -/
theorem hintSimAdvantage_unhinted (A : Adversary P M qH qS) :
    hintSimAdvantage (HintStream.unhinted P) A = simAdvantage A := by
  unfold hintSimAdvantage simAdvantage
  rw [hintSimGame_unhinted]

/-- At the unhinted stream the hinted forking run is the forking run. -/
theorem hintForkGame_unhinted (A : Adversary P M qH qS) (x : P.Stmt) (hs : ℕ → Unit) :
    hintForkGame (HintStream.unhinted P) A x hs = forkGame A x := by
  unfold hintForkGame forkGame
  rw [← srcStep_unhinted]

/-- At the unhinted stream the hinted reduction is the reduction, ignoring the hints. -/
theorem hintExtractReduction_unhinted (A : Adversary P M qH qS) (x : P.Stmt) (hs : ℕ → Unit) :
    hintExtractReduction (HintStream.unhinted P) A x hs = extractReduction A x := by
  unfold hintExtractReduction extractReduction
  rw [hintForkGame_unhinted]

/-- At the unhinted stream the relation game with hints is the relation game. -/
theorem hintRelAdvantage_unhinted (B : P.Stmt → PMF P.Wit) :
    hintRelAdvantage (HintStream.unhinted P) (fun x _ => B x) = P.relAdvantage B := by
  unfold hintRelAdvantage hintRelGame Sigma.relAdvantage Sigma.relGame
  simp only [bind_hints_unhinted]

/-- The relation advantage of the hinted reduction at the unhinted stream is the relation
advantage of `extractReduction A`. -/
theorem hintRelAdvantage_hintExtractReduction_unhinted (A : Adversary P M qH qS) :
    hintRelAdvantage (HintStream.unhinted P) (hintExtractReduction (HintStream.unhinted P) A) =
      P.relAdvantage (extractReduction A) := by
  rw [← hintRelAdvantage_unhinted]
  exact congrArg _ (funext fun x => funext fun hs => hintExtractReduction_unhinted A x hs)

/-- The forking bound of the unhinted games from the forking bound with hints. -/
theorem simAdvantage_sq_div_sub_le_of_hint (hSS : P.SpecialSound) (A : Adversary P M qH qS) :
    simAdvantage A ^ 2 / ((qH + 1 : ℕ) : ℝ≥0∞) - simAdvantage A / Fintype.card P.Ch ≤
      P.relAdvantage (extractReduction A) := by
  have h := hintSimAdvantage_sq_div_sub_le hSS (HintStream.unhinted P) A
  rwa [hintSimAdvantage_unhinted, hintRelAdvantage_hintExtractReduction_unhinted] at h

/-! ## Hint-HVZK at the unhinted stream -/

/-- An expectation over the honest transcript source is the expectation over a uniform
challenge and uniform prover randomness. -/
theorem tsum_honestSrc (x : P.Stmt) (w : P.Wit) (g : P.Ch × (P.Com × P.Resp) → ℝ≥0∞) :
    ∑' q, P.honestSrc x w q * g q = ∑' e, PMF.uniformFintype P.Ch e *
      ∑' r, PMF.uniformFintype P.Rand r * g (e, (P.commit x w r, P.respond x w r e)) := by
  unfold Sigma.honestSrc
  rw [PMF.tsum_bind_mul]
  simp only [tsum_map_mul']

/-- An expectation over the unhinted transcript source is the expectation over a uniform
challenge and uniform simulator randomness. -/
theorem tsum_unhinted_src (x : P.Stmt) (g : P.Ch × (P.Com × P.Resp) → ℝ≥0∞) :
    ∑' q, (HintStream.unhinted P).src x () q * g q = ∑' e, PMF.uniformFintype P.Ch e *
      ∑' s, PMF.uniformFintype P.SimRand s * g (e, P.simulate x e s) := by
  unfold HintStream.src
  rw [PMF.tsum_bind_mul]
  simp only [tsum_map_mul', HintStream.unhinted]

/-- Expectations over the transcript oracle: with statistical HVZK at distance `0` at `(x, w)`,
every distinguisher's expected `[0, 1]`-valued output is at most as large on the simulated
transcripts as on the honest ones. -/
theorem trOracle_run_le {β : Type} (x : P.Stmt) (w : P.Wit) (hZK : P.StatHVZKAt x w 0)
    (D : OracleAdv Unit (Option (P.Ch × P.Com × P.Resp)) β) (f : β → ℝ≥0∞)
    (hf : ∀ b, f b ≤ 1) (n : ℕ) :
    ∑' y, (OracleAdv.run (trOracle fun _ => P.honestSrc x w) D n) y * f y.1 ≤
      ∑' y, (OracleAdv.run (trOracle fun _ => (HintStream.unhinted P).src x ()) D n) y *
        f y.1 := by
  induction D generalizing n with
  | ret a => simp
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.tsum_bind_mul]
    exact tsum_le_tsum fun b => mul_le_mul_right (ih b n) _
  | query d k ih =>
    set Es : ℕ → (Option (P.Ch × P.Com × P.Resp)) → ℝ≥0∞ := fun m o =>
      ∑' y, (OracleAdv.run (trOracle fun _ => (HintStream.unhinted P).src x ()) (k o) m) y *
        f y.1 with hEs
    set Eh : ℕ → (Option (P.Ch × P.Com × P.Resp)) → ℝ≥0∞ := fun m o =>
      ∑' y, (OracleAdv.run (trOracle fun _ => P.honestSrc x w) (k o) m) y * f y.1 with hEh
    have hle1 : ∀ m o, Es m o ≤ 1 := by
      intro m o
      calc Es m o ≤ ∑' y, (OracleAdv.run
            (trOracle fun _ => (HintStream.unhinted P).src x ()) (k o) m) y * 1 :=
            tsum_le_tsum fun y => mul_le_mul_right (hf y.1) _
        _ = 1 := by simp
    have hrun : ∀ (src : ℕ → PMF (P.Ch × (P.Com × P.Resp)))
        (E : ℕ → Option (P.Ch × P.Com × P.Resp) → ℝ≥0∞),
        (∀ m o, E m o = ∑' y, (OracleAdv.run (trOracle src) (k o) m) y * f y.1) →
        ∑' y, (OracleAdv.run (trOracle src) (OracleAdv.query d k) n) y * f y.1 =
          ∑' q, src n q * E (n + 1) (P.maskT q) := by
      intro src E h
      rw [OracleAdv.run_query, PMF.tsum_bind_mul]
      simp only [trOracle, tsum_map_mul', h]
    rw [hrun _ Eh fun _ _ => rfl, hrun _ Es fun _ _ => rfl]
    calc ∑' q, P.honestSrc x w q * Eh (n + 1) (P.maskT q)
        ≤ ∑' q, P.honestSrc x w q * Es (n + 1) (P.maskT q) :=
          tsum_le_tsum fun q => mul_le_mul_right (ih _ _) _
      _ ≤ ∑' q, (HintStream.unhinted P).src x () q * Es (n + 1) (P.maskT q) := by
          rw [tsum_honestSrc, tsum_unhinted_src]
          refine tsum_le_tsum fun e => mul_le_mul_right ?_ _
          have h := hZK e (fun az => Es (n + 1) (P.maskT (e, az))) (fun _ => hle1 _ _) ?_
          · simpa using h
          · intro a a' z hz
            simp [Sigma.maskT, hz]

/-- The probability of `true` in the first component is an expectation of an indicator. -/
theorem map_fst_true {ι : Type} (q : PMF (Bool × ι)) :
    (PMF.map Prod.fst q) true = ∑' y, q y * (if y.1 = true then 1 else 0) := by
  rw [PMF.map_apply]
  refine tsum_congr fun y => ?_
  by_cases h : y.1 = true <;> simp [h, eq_comm]

/-- Under statistical HVZK at distance `0`, the hint-HVZK advantage at the unhinted stream is
`0`. -/
theorem hintZKAdvantage_unhinted (hZK : P.StatHVZK 0) (D : HintDistinguisher P) :
    hintZKAdvantage (HintStream.unhinted P) D = 0 := by
  unfold hintZKAdvantage
  rw [tsub_eq_zero_iff_le]
  unfold hintZKRealGame hintZKSimGame
  rw [prTrue_liftPMF, prTrue_liftPMF, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun xw => ?_
  by_cases hxw : xw ∈ P.gen.support
  · refine mul_le_mul_right ?_ _
    rw [bind_hints_unhinted, map_fst_true, map_fst_true]
    exact trOracle_run_le xw.1 xw.2 (hZK _ _ hxw) (D xw.1) (fun b => if b = true then 1 else 0)
      (fun b => by split <;> simp) 0
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hxw]

/-- **Signing-oracle simulation from the hint version.** Under statistical HVZK at distance `0`
and commitment bounds `γ` at the generated pairs, the EUF-CMA advantage is at most the
simulated advantage plus the commitment loss. -/
theorem eufcmaAdvantage_le_simAdvantage_of_hint (hZK : P.StatHVZK 0)
    {γ : P.Stmt × P.Wit → ℝ≥0∞} (hγ : ∀ xw ∈ P.gen.support, P.CommitBoundAt xw.1 xw.2 (γ xw))
    (A : Adversary P M qH qS) :
    eufcmaAdvantage A ≤ simAdvantage A +
      ∑' xw, P.gen xw * (((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * γ xw) := by
  have h := eufcmaAdvantage_le_hintSimAdvantage_perKey (HintStream.unhinted P) hγ A
  rwa [hintSimAdvantage_unhinted, hintZKAdvantage_unhinted hZK, add_zero] at h

end CatCrypt.Crypto.FiatShamirROM
