/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.UCConcreteTimed
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reductions of `euf`

The costed forms of the reductions of the `euf` rule that `derive_timed` accepts, and their time.
The costed form of `EUFCheck.checkSim`, `EUFCheck.track`, `EUFCheck.prfAdv` and
`SqProto.eufAdv` is derived with its erasure theorem. No module imports this file.

## Main results

* `EUFCheck.checkSim.timed`, `EUFCheck.track.timed`, `EUFCheck.prfAdv.timed`,
  `SqProto.eufAdv.timed` — the costed forms, with the erasure theorems `*.erase_timed`.
* `checkSim_timeBound` — the check simulation takes `(8 + ce) * T + 1` for an adversary of time
  `T` and an encoding of cost at most `ce`.
* `track_timeBound` — the record tracking takes `(16 + 4 * W) * T + 1` when the record and the
  time of the adversary are at most `W` together; the search of the revealed points makes the
  bound quadratic.
* `prfAdv_timeBound` — the PRF reduction takes time polynomial in the time of the adversary.
* `eufAdv_timeBound` — the check adversary takes the time of the environment against the
  protocol over the hash with checks, plus the draw of the names.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto OracleAdv OracleAdv.Timed EUFCheck

derive_timed EUFCheck.checkSim

derive_timed EUFCheck.track

derive_timed EUFCheck.prfAdv

derive_timed SqProto.eufAdv

/-- A query node reached after a delay `D₀` takes time at most `N` when each continuation, after
its step cost `e r`, takes time at most the remaining `N - D₀ - 1`. -/
theorem stepTimeBound_delay_query {D R α : Type} (d : D) (D₀ : ℕ) (e : R → ℕ)
    (inner : R → ℕ × OracleAdv.Timed D R α) (N : ℕ) (hN : D₀ + 1 ≤ N)
    (he : ∀ r, e r ≤ N - D₀ - 1) (hin : ∀ r, StepTimeBound (inner r) (N - D₀ - 1 - e r)) :
    StepTimeBound (delay D₀ (0, .query d (fun r => e r + (inner r).1) fun r => (inner r).2)) N := by
  refine ⟨by simp only [delay]; omega, ?_⟩
  simp only [delay, TimeBound]
  refine ⟨by omega, fun r => ?_⟩
  have h0 := he r
  have h1 := (hin r).1
  have h2 := (hin r).2
  refine ⟨by omega, h2.mono (by omega)⟩

/-- A sample node preceded by the step cost `D₀`, as `stepTimeBound_delay_query`. -/
theorem stepTimeBound_delay_rand {D R α β : Type} (p : PMF β) (D₀ : ℕ) (e : β → ℕ)
    (inner : β → ℕ × OracleAdv.Timed D R α) (N : ℕ) (hN : D₀ + 1 ≤ N)
    (he : ∀ r, e r ≤ N - D₀ - 1) (hin : ∀ r, StepTimeBound (inner r) (N - D₀ - 1 - e r)) :
    StepTimeBound (delay D₀ (0, .rand p (fun r => e r + (inner r).1) fun r => (inner r).2)) N := by
  refine ⟨by simp only [delay]; omega, ?_⟩
  simp only [delay, TimeBound]
  refine ⟨by omega, fun r => ?_⟩
  have h0 := he r
  have h1 := (hin r).1
  have h2 := (hin r).2
  refine ⟨by omega, h2.mono (by omega)⟩

/-- Arithmetic of a node: at the multiplier `K ≥ D₀ + e₀ + 1`, a node after the delay `D₀` with
step cost `e₀ + c` and remaining time `T'` fits in `K * T + 1`, `T = T' + 1 + c`. -/
theorem node_arith (K T c T' D₀ e₀ : ℕ) (hT : T = T' + 1 + c) (hK : D₀ + e₀ + 1 ≤ K) :
    D₀ + 1 ≤ K * T + 1 ∧ e₀ + c ≤ K * T + 1 - D₀ - 1 ∧
      K * T' + 1 ≤ K * T + 1 - D₀ - 1 - (e₀ + c) := by
  subst hT
  have h1 : c ≤ K * c := Nat.le_mul_of_pos_left c (by omega)
  have h2 : K * (T' + 1 + c) = K * T' + K + K * c := by ring
  omega

/-- **Running time of the check simulation.** If the encoding costs at most `ce` and the
adversary `B` has time `T`, then `checkSim` of `B` has time at most `(8 + ce) * T + 1`. -/
theorem checkSim_timeBound {D R M α : Type} [DecidableEq M] (enc : R → M) (encCost : R → ℕ)
    {ce : ℕ} (hce : ∀ r, encCost r ≤ ce) :
    ∀ (B : OracleAdv.Timed (RFCheck.Query D M) (Option R) α) {T : ℕ}, B.TimeBound T →
      StepTimeBound (EUFCheck.checkSim.timed enc encCost B) ((8 + ce) * T + 1) := by
  intro B
  induction B with
  | ret a =>
    intro T _
    rw [EUFCheck.checkSim.timed.eq_1]
    dsimp only
    exact ⟨by omega, trivial⟩
  | rand p c k ih =>
    intro T hT
    rw [EUFCheck.checkSim.timed.eq_1]
    dsimp only
    have h1 := hT.1
    have hK : 8 + ce ≤ (8 + ce) * T := Nat.le_mul_of_pos_right _ h1
    refine stepTimeBound_delay_rand p 1 (fun b => 2 + c b)
      (fun b => EUFCheck.checkSim.timed enc encCost (k b)) _ (by omega) (fun b => ?_)
      (fun b => ?_)
    · have := (node_arith (8 + ce) T (c b) (T - 1 - c b) 1 2 (by have := (hT.2 b).1; omega)
        (by omega)).2.1
      omega
    · have := (node_arith (8 + ce) T (c b) (T - 1 - c b) 1 2 (by have := (hT.2 b).1; omega)
        (by omega)).2.2
      exact (ih b (hT.2 b).2).mono (by omega)
  | query d c k ih =>
    intro T hT
    rw [EUFCheck.checkSim.timed.eq_1]
    have h1 := hT.1
    rcases d with d | q
    · dsimp only
      refine stepTimeBound_delay_query d 2 (fun r => 2 + c (some r))
        (fun r => EUFCheck.checkSim.timed enc encCost (k (some r))) _
        (by have := Nat.le_mul_of_pos_right (8 + ce) h1; omega) (fun r => ?_) (fun r => ?_)
      · have := (node_arith (8 + ce) T (c (some r)) (T - 1 - c (some r)) 2 2
          (by have := (hT.2 (some r)).1; omega) (by omega)).2.1
        omega
      · have := (node_arith (8 + ce) T (c (some r)) (T - 1 - c (some r)) 2 2
          (by have := (hT.2 (some r)).1; omega) (by omega)).2.2
        exact (ih (some r) (hT.2 (some r)).2).mono (by omega)
    · dsimp only
      refine stepTimeBound_delay_query q.1 2
        (fun r => 2 + (c (if enc r = q.2 then some r else none) + (2 + encCost r)))
        (fun r => EUFCheck.checkSim.timed enc encCost (k (if enc r = q.2 then some r else none)))
        _ (by have := Nat.le_mul_of_pos_right (8 + ce) h1; omega) (fun r => ?_) (fun r => ?_)
      · have := (node_arith (8 + ce) T (c (if enc r = q.2 then some r else none))
          (T - 1 - c (if enc r = q.2 then some r else none)) 2 (4 + ce)
          (by have := (hT.2 (if enc r = q.2 then some r else none)).1; omega) (by omega)).2.1
        have := hce r
        omega
      · have := (node_arith (8 + ce) T (c (if enc r = q.2 then some r else none))
          (T - 1 - c (if enc r = q.2 then some r else none)) 2 (4 + ce)
          (by have := (hT.2 (if enc r = q.2 then some r else none)).1; omega) (by omega)).2.2
        have := hce r
        exact (ih _ (hT.2 (if enc r = q.2 then some r else none)).2).mono (by omega)

/-- **Running time of the record tracking.** From a record whose revealed points number `ℓ`, an
adversary of time `T` with `ℓ + T ≤ W` is tracked in time at most `(16 + 4 * W) * T + 1`: a check
costs a search of the revealed points, at most `W` of them. -/
theorem track_timeBound {D R M α : Type} [DecidableEq D] (W : ℕ) :
    ∀ (B : OracleAdv.Timed (RFCheck.Query D M) (Option R) α) (s : EUFCheck.Rec D) {T : ℕ},
      s.1.length + T ≤ W → B.TimeBound T →
        StepTimeBound (EUFCheck.track.timed B s) ((16 + 4 * W) * T + 1) := by
  intro B
  induction B with
  | ret a =>
    intro s T _ _
    rw [EUFCheck.track.timed.eq_1]
    dsimp only
    exact ⟨by omega, trivial⟩
  | rand p c k ih =>
    intro s T hW hT
    rw [EUFCheck.track.timed.eq_1]
    dsimp only
    have h1 := hT.1
    have hK : 16 + 4 * W ≤ (16 + 4 * W) * T := Nat.le_mul_of_pos_right _ h1
    refine stepTimeBound_delay_rand p 1 (fun b => 2 + c b)
      (fun b => EUFCheck.track.timed (k b) s) _ (by omega) (fun b => ?_) (fun b => ?_)
    · have := (node_arith (16 + 4 * W) T (c b) (T - 1 - c b) 1 2
        (by have := (hT.2 b).1; omega) (by omega)).2.1
      omega
    · have := (node_arith (16 + 4 * W) T (c b) (T - 1 - c b) 1 2
        (by have := (hT.2 b).1; omega) (by omega)).2.2
      exact (ih b s (by have := (hT.2 b).1; omega) (hT.2 b).2).mono (by omega)
  | query d c k ih =>
    intro s T hW hT
    rw [EUFCheck.track.timed.eq_1]
    have h1 := hT.1
    have hK : 16 + 4 * W ≤ (16 + 4 * W) * T := Nat.le_mul_of_pos_right _ h1
    rcases d with d | q
    · dsimp only
      refine stepTimeBound_delay_query (Sum.inl d) 2 (fun o => 1 + (1 + c o + 1))
        (fun o => EUFCheck.track.timed (k o) (EUFCheck.Rec.reveal d s)) _ (by omega)
        (fun o => ?_) (fun o => ?_)
      · have := (node_arith (16 + 4 * W) T (c o) (T - 1 - c o) 2 3
          (by have := (hT.2 o).1; omega) (by omega)).2.1
        omega
      · have := (node_arith (16 + 4 * W) T (c o) (T - 1 - c o) 2 3
          (by have := (hT.2 o).1; omega) (by omega)).2.2
        refine (ih o (EUFCheck.Rec.reveal d s) (T := T - 1 - c o) ?_ (hT.2 o).2).mono (by omega)
        have := (hT.2 o).1
        simp only [EUFCheck.Rec.reveal, List.length_cons]
        omega
    · dsimp only
      have he := List.elem.timedCost_le q.1 s.1
      have hl : s.1.length ≤ W := by omega
      refine stepTimeBound_delay_query (Sum.inr q) 2
        (fun o => 1 + (1 + c o + (4 + (1 + (2 + List.elem.timedCost q.1 s.1 + 1) + 1))))
        (fun o => EUFCheck.track.timed (k o) (EUFCheck.Rec.check q.1 o.isSome s)) _ (by omega)
        (fun o => ?_) (fun o => ?_)
      · have := (node_arith (16 + 4 * W) T (c o) (T - 1 - c o) 2 (11 + (4 * W + 1))
          (by have := (hT.2 o).1; omega) (by omega)).2.1
        omega
      · have := (node_arith (16 + 4 * W) T (c o) (T - 1 - c o) 2 (11 + (4 * W + 1))
          (by have := (hT.2 o).1; omega) (by omega)).2.2
        refine (ih o (EUFCheck.Rec.check q.1 o.isSome s) (T := T - 1 - c o) ?_
          (hT.2 o).2).mono (by omega)
        have := (hT.2 o).1
        simp only [EUFCheck.Rec.check]
        omega

/-- **Running time of the PRF reduction of `euf`.** If the check adversary `B` has time `T` and
the encoding costs at most `ce`, then `prfAdv` of `B` takes time at most
`3 + M + (8 + ce) * M`, `M = (16 + 4 * T) * T + 1` the time of the record tracking of `B`. -/
theorem prfAdv_timeBound {D R M α : Type} [DecidableEq D] [DecidableEq M] (enc : R → M)
    (encCost : R → ℕ) {ce : ℕ} (hce : ∀ r, encCost r ≤ ce)
    (B : OracleAdv.Timed (RFCheck.Query D M) (Option R) α) {T : ℕ} (hB : B.TimeBound T) :
    StepTimeBound (EUFCheck.prfAdv.timed enc encCost B)
      (3 + ((16 + 4 * T) * T + 1) + (8 + ce) * ((16 + 4 * T) * T + 1)) := by
  have h1 := track_timeBound (R := R) T B ([], false) (by simp) hB
  have h2 := checkSim_timeBound enc encCost hce (EUFCheck.track.timed B ([], false)).2 h1.2
  have h3 := timeBound_bind (f := fun x => (0, (OracleAdv.Timed.ret x.2.2 :
    OracleAdv.Timed D R Bool))) h2.2 (fun _ => ⟨le_rfl, trivial⟩)
  have h4 := stepTimeBound_delay (c := 2 + (EUFCheck.track.timed B ([], false)).1 +
    (EUFCheck.checkSim.timed enc encCost (EUFCheck.track.timed B ([], false)).2).1) h3
  unfold EUFCheck.prfAdv.timed
  refine h4.mono ?_
  have h5 := h1.1
  have h6 := Nat.mul_le_mul_left (8 + ce)
    (Nat.sub_le ((16 + 4 * T) * T + 1) (EUFCheck.track.timed B ([], false)).1)
  have h7 := h2.1
  grind

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the check adversary of `euf`.** If the distinguisher of `Z` is charged one
step, its steps `next` and `obs` cost at most `cn` and `co`, the cost companion `stepCost` of the
steps of `P.toOProtC k enc` at most `cs`, and the oracle program of each step runs in time `s`,
then the costed check adversary takes
`4 + Z.input.rounds * (cn + cs + s + co + 12) + 7` steps: the draw of the names and, per
activation of `Z`, the time of its steps, of a step of `P` and the constant `12`. -/
theorem eufAdv_timeBound {N : NameSig} {F : FunSig N} {A : ActSig} {R : Type} [Nonempty R]
    (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) (encCost : R → ℕ) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (nextCost : ζ → ℕ)
    (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ) (obsCost : ζ → SqOut F → ℕ)
    {cn cs co s : ℕ} (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs)
    (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.toOProtC k enc).step t e)).TimeBound s) :
    StepTimeBound (SqProto.eufAdv.timed P k enc encCost Z nextCost stepCost obsCost)
      (4 + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) := by
  have H := fun ν => OProt.reduce.timeBound_timed (P.toOProtC k enc) Z.input
    (fun _ => Core.SPComp.pure true) (fun _ => 1) nextCost stepCost obsCost (cd := 1)
    (fun _ => le_rfl) hn hs ho hP Z.input.rounds Z.input.init
    (some (Function.update ν k (Classical.arbitrary _)), []) Z.heap
  unfold SqProto.eufAdv.timed
  simp only [Function.update.timedCost_eq]
  refine stepTimeBound_delay_rand (D₀ := 0) _ _ _ _ (by omega) (fun ν => ?_) (fun ν => ?_)
  · have := (H ν).1
    omega
  · have := (H ν).1
    exact (H ν).mono (by omega)

end CatCrypt.Crypto.SquirrelLogic
