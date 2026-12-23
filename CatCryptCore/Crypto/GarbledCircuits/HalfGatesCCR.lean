/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.GarbledCircuits.HalfGatesScheme
public import CatCryptCore.Crypto.Assumptions.CircularCR
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Privacy of half-gates garbling from circular correlation robustness

The privacy advantage of the half-gates scheme `hgGarble` against its simulator `hgSim` is at
most the circular correlation robustness advantage (`ccrAdvantage`) of the explicit reduction
`hgCcrRed`, for every circuit, input and distinguisher.

The reduction samples the active labels `E0` of all wires and runs the gates in order on the
plain wire values, the active labels and the table. At AND gate `k` with active input labels
`a`, `b` and plain input values `va`, `vb` it asks the oracle at `(a, 2k, lsb b ^^ vb)` and
`(b, 2k + 1, va)`, sets the halves `(H a (2k) ⊕ u, H b (2k + 1) ⊕ u' ⊕ a)` from the answers
`u`, `u'`, and evaluates the gate. It publishes the table, decoding bits computed from the plain
output, and the active labels, and runs the distinguisher.

Against the real oracle with offset `R`, the halves are the garbler's halves on the zero labels
`L0 = E0 ⊕ v0 · R` (`hgHalves_real`), so the reduction outputs the real garbling. Against the
random function every query is fresh, because the tweaks `2k`, `2k + 1` are distinct, so every
pair of halves is uniform and the reduction outputs the simulation (`run_ideal_steps`).

## Main definitions

* `hgCcrStep`, `hgCcrSteps` — the oracle part of the reduction, gate by gate
* `hgCcrRed` — the reduction

## Main results

* `hg_prv_le_ccr` — the privacy advantage is at most the CCR advantage of `hgCcrRed`
* `hg_e2e_uc_secure_ccr` — the half-gates scheme concretely UC-emulates its simulator with
  that bound
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GarbledCircuits.HalfGatesCCR

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.MPC.YaoGC
open CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
open CatCrypt.Crypto.GarbledCircuits.Bridge
open CatCrypt.Crypto.GarbledCircuits.HalfGates
open CatCrypt.Crypto.GarbledCircuits.HalfGatesScheme
open scoped ENNReal

variable {W : Type} {m g o : Nat}

/-! ## The reduction -/

/-- The state of the reduction: the plain wire values, the active labels and the table. -/
abbrev HgState (W : Type) (m g : Nat) := (Fin m → Bool) × (Fin m → W) × (Fin g → W × W)

/-- The table `tab` with the halves `tt` at gate `k` if it is an AND gate. -/
def hgTabAt (C : Circ m g o) (k : Nat) (tt : W × W) (tab : Fin g → W × W) : Fin g → W × W :=
  if hk : k < g then
    if (C.gates ⟨k, hk⟩).isAnd then Function.update tab ⟨k, hk⟩ tt else tab
  else tab

/-- The step of gate `k` with the halves `tt`: the plain step, the table with `tt` at an AND
gate, and the evaluation step on that table. -/
def hgSimStep (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (k : Nat) (tt : W × W) (st : HgState W m g) : HgState W m g :=
  (plainStep C k st.1, evalStep xor lsb H zero C (hgTabAt C k tt st.2.2) k st.2.1,
    hgTabAt C k tt st.2.2)

/-- The halves of AND gate `k` with active input labels `a`, `b` from the oracle answers `u`,
`u'`. -/
def hgHalves (xor : W → W → W) (H : W → Nat → W) (a b : W) (k : Nat) (u u' : W) : W × W :=
  (xor (H a (2 * k)) u, xor (xor (H b (2 * k + 1)) u') a)

/-- The reduction at gate `k`: at an AND gate, two oracle queries at the tweaks `2k` and
`2k + 1`, and the step with the halves from the answers. -/
def hgCcrStep (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (k : Nat) (st : HgState W m g) :
    OracleAdv (W × ℕ × Bool) W (HgState W m g) :=
  if hk : k < g then
    if (C.gates ⟨k, hk⟩).isAnd then
      .query (st.2.1 (C.gates ⟨k, hk⟩).inA, 2 * k,
          lsb (st.2.1 (C.gates ⟨k, hk⟩).inB) ^^ st.1 (C.gates ⟨k, hk⟩).inB) fun u =>
        .query (st.2.1 (C.gates ⟨k, hk⟩).inB, 2 * k + 1, st.1 (C.gates ⟨k, hk⟩).inA) fun u' =>
          .ret (hgSimStep xor lsb H zero C k
            (hgHalves xor H (st.2.1 (C.gates ⟨k, hk⟩).inA) (st.2.1 (C.gates ⟨k, hk⟩).inB) k
              u u') st)
    else .ret (hgSimStep xor lsb H zero C k (zero, zero) st)
  else .ret (hgSimStep xor lsb H zero C k (zero, zero) st)

/-- The reduction at the `n` gates from gate `k`, from the state `st`. -/
def hgCcrSteps (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (k : ℕ) (st : HgState W m g) :
    ℕ → OracleAdv (W × ℕ × Bool) W (HgState W m g)
  | 0 => .ret st
  | n + 1 => (hgCcrSteps xor lsb H zero C k st n).bind fun st' =>
    hgCcrStep xor lsb H zero C (k + n) st'

/-- The steps from gate `k` are the step of gate `k` followed by the steps from gate
`k + 1`. -/
theorem hgCcrSteps_succ' (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (k : ℕ) (st : HgState W m g) (n : ℕ) :
    hgCcrSteps xor lsb H zero C k st (n + 1) =
      (hgCcrStep xor lsb H zero C k st).bind fun st' =>
        hgCcrSteps xor lsb H zero C (k + 1) st' n := by
  induction n with
  | zero =>
    have hr : ∀ X : OracleAdv (W × ℕ × Bool) W (HgState W m g), X.bind OracleAdv.ret = X := by
      intro X
      induction X <;> simp_all [OracleAdv.bind]
    simp only [hgCcrSteps, OracleAdv.bind_ret, Nat.add_zero]
    exact (hr _).symm
  | succ n ih =>
    rw [hgCcrSteps, ih, OracleAdv.bind_assoc]
    simp only [hgCcrSteps, show k + (n + 1) = k + 1 + n by omega]

/-- The bit of an outcome of a distinguisher, and `false` on failure. -/
def guessBit : Option (Bool × Heap) → Bool
  | some (b, _) => b
  | none => false

/-- A sample of the outcome distribution `p` of a distinguisher and its bit, as an oracle
adversary without queries. -/
noncomputable def hgCcrGuess {D R : Type} (p : SDistr (Bool × Heap)) : OracleAdv D R Bool :=
  .rand p fun o => .ret (guessBit o)

/-- The view of the reduction from the active labels `E0` and the final state: the garbled
circuit of the table with the decoding bits of the plain output, and the active labels. -/
def hgCcrView (zero one : W) (lsb : W → Bool) (C : Circ m g o) (E0 : Fin m → W)
    (st : HgState W m g) : GarbledCircuit W × List W :=
  (mkGC zero st.2.2 fun i => decodeWord zero one (lsb (st.2.1 (C.outs i)) ^^ st.1 (C.outs i)),
    List.ofFn E0)

/-- **The reduction from half-gates privacy to circular correlation robustness.** Sample the
active labels `E0` of all wires uniformly, run the gates from the plain values of the input
bits `x` (two oracle queries per AND gate), and run `A` on the view. -/
noncomputable def hgCcrRed [SampleableType W] (xor : W → W → W) (zero one : W)
    (lsb : W → Bool) (H : W → Nat → W) (C : Circ m g o) (x : List Bool)
    (A : GarbledCircuit W × List W → SPComp Bool) : CCRAdversary W :=
  .rand (PMF.uniformFintype (Fin m → W)) fun E0 =>
    (hgCcrSteps xor lsb H zero C 0 (inputBits x, E0, fun _ => (zero, zero)) g).bind fun st =>
      hgCcrGuess (A (hgCcrView zero one lsb C E0 st) Heap.empty)

/-! ## The simulation gate by gate -/

/-- The state after `k` gates of the simulation with table `T`, plain input values `v0` and
active labels `E0`: the table is `T` at the AND gates before `k` and `(zero, zero)`
elsewhere. -/
def hgSimState (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (v0 : Fin m → Bool) (E0 : Fin m → W) (T : Fin g → W × W) (k : Nat) :
    HgState W m g :=
  (foldN (plainStep C) k v0, foldN (evalStep xor lsb H zero C T) k E0,
    fun i => if i.val < k ∧ (C.gates i).isAnd = true then T i else (zero, zero))

/-- The `n` steps from gate `k` with the halves of the table `T`. -/
def hgSimFrom (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (T : Fin g → W × W) : ℕ → ℕ → HgState W m g → HgState W m g
  | _, 0, st => st
  | k, n + 1, st => hgSimFrom xor lsb H zero C T (k + 1) n
      (hgSimStep xor lsb H zero C k (if hk : k < g then T ⟨k, hk⟩ else (zero, zero)) st)

section Det

variable {xor : W → W → W} {lsb : W → Bool} {H : W → Nat → W} {zero : W} {C : Circ m g o}

/-- The evaluation step of gate `k` reads the table only at `k`, and only at an AND gate. -/
theorem evalStep_congr_tab {tab tab' : Fin g → W × W} (k : Nat)
    (htab : ∀ hk : k < g, (C.gates ⟨k, hk⟩).isAnd = true → tab ⟨k, hk⟩ = tab' ⟨k, hk⟩)
    (E : Fin m → W) :
    evalStep xor lsb H zero C tab k E = evalStep xor lsb H zero C tab' k E := by
  unfold evalStep
  split
  · grind
  · rfl

/-- The step of gate `k` with halves equal to those of `T` at an AND gate takes the
simulation state after `k` gates to the state after `k + 1` gates. -/
theorem hgSimStep_state (v0 : Fin m → Bool) (E0 : Fin m → W) (T : Fin g → W × W) (k : Nat)
    (tt : W × W) (htt : ∀ hk : k < g, (C.gates ⟨k, hk⟩).isAnd = true → tt = T ⟨k, hk⟩) :
    hgSimStep xor lsb H zero C k tt (hgSimState xor lsb H zero C v0 E0 T k) =
      hgSimState xor lsb H zero C v0 E0 T (k + 1) := by
  have htab : hgTabAt C k tt (hgSimState xor lsb H zero C v0 E0 T k).2.2 =
      (hgSimState xor lsb H zero C v0 E0 T (k + 1)).2.2 := by
    funext i
    have hi := i.isLt
    unfold hgTabAt hgSimState
    by_cases hk : k < g
    · by_cases hik : i = ⟨k, hk⟩
      · subst hik
        cases ha : (C.gates ⟨k, hk⟩).isAnd <;> simp [hk, ha, htt hk]
      · have hlt : i.val < k + 1 ↔ i.val < k := by
          have hne : i.val ≠ k := fun h => hik (Fin.ext h)
          omega
        cases ha : (C.gates ⟨k, hk⟩).isAnd <;>
          simp only [hk, ha, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
            Function.update_of_ne hik, hlt]
    · simp only [hk, ↓reduceDIte]
      grind
  simp only [hgSimStep, htab]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact evalStep_congr_tab k (fun hk ha => by simp [hgSimState, ha]) _

/-- The steps from gate `k` take the simulation state after `k` gates to the state after
`k + n` gates. -/
theorem hgSimFrom_state (v0 : Fin m → Bool) (E0 : Fin m → W) (T : Fin g → W × W) :
    ∀ n k, hgSimFrom xor lsb H zero C T k n (hgSimState xor lsb H zero C v0 E0 T k) =
      hgSimState xor lsb H zero C v0 E0 T (k + n)
  | 0, k => rfl
  | n + 1, k => by
    rw [hgSimFrom, hgSimStep_state v0 E0 T k _ (fun hk _ => by simp [hk]),
      hgSimFrom_state v0 E0 T n (k + 1), show k + 1 + n = k + (n + 1) by omega]

/-- The steps from gate `k` do not read the table before `k`. -/
theorem hgSimFrom_update (T : Fin g → W × W) :
    ∀ n k (st : HgState W m g) (j : Fin g), j.val < k → ∀ tt : W × W,
      hgSimFrom xor lsb H zero C (Function.update T j tt) k n st =
        hgSimFrom xor lsb H zero C T k n st
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, st, j, hj, tt => by
    have hk : (if hk : k < g then Function.update T j tt ⟨k, hk⟩ else (zero, zero)) =
        (if hk : k < g then T ⟨k, hk⟩ else (zero, zero)) := by
      split
      · next hk =>
        exact Function.update_of_ne
          (fun h => by have := congrArg Fin.val h; simp only at this; omega) _ _
      · rfl
    simp only [hgSimFrom, hk]
    exact hgSimFrom_update T n (k + 1) _ j (by omega) tt

/-- The step of a gate that is not an AND gate does not read its halves. -/
theorem hgSimStep_of_not_and (k : Nat) (hk : ∀ hk : k < g, (C.gates ⟨k, hk⟩).isAnd = false)
    (tt tt' : W × W) (st : HgState W m g) :
    hgSimStep xor lsb H zero C k tt st = hgSimStep xor lsb H zero C k tt' st := by
  unfold hgSimStep hgTabAt
  grind

/-- The simulation state before the first gate. -/
theorem hgSimState_zero (v0 : Fin m → Bool) (E0 : Fin m → W) (T : Fin g → W × W) :
    hgSimState xor lsb H zero C v0 E0 T 0 = (v0, E0, fun _ => (zero, zero)) := by
  simp [hgSimState, foldN]

end Det

/-! ## The real oracle -/

section Real

variable {xor : W → W → W} {zero one : W} {lsb : W → Bool}

/-- **The halves from the real answers** are the garbler's halves: on the active labels of the
values `x`, `y` over the zero labels `a0`, `b0`, the answers of the real oracle with offset `R`
at `(a, 2k, lsb b ^^ y)` and `(b, 2k + 1, x)` give the halves of `garbleAnd`. -/
theorem hgHalves_real (hL : XorLaws xor zero one lsb) (H : W → Nat → W) {R : W}
    (hR : lsb R = true) (a0 b0 : W) (x y : Bool) (k : Nat) :
    hgHalves xor H (xor a0 (sel zero x R)) (xor b0 (sel zero y R)) k
        (xor (H (xor (xor a0 (sel zero x R)) R) (2 * k))
          (if (lsb (xor b0 (sel zero y R)) ^^ y) then R else zero))
        (xor (H (xor (xor b0 (sel zero y R)) R) (2 * k + 1)) (if x then R else zero)) =
      (garbleAnd xor lsb H zero R a0 b0 (2 * k) (2 * k + 1)).2 := by
  rw [lsb_xor_sel hL hR]
  cases x <;> cases y <;> cases hb : lsb b0 <;>
    simp only [hgHalves, garbleAnd, sel, hb, hL.xor_zero, hL.xor_assoc, hL.xor_self,
      hL.xor_self_left, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    simp only [hL.xor_comm, hL.xor_left_comm, hL.xor_assoc, hL.xor_self_left]

/-- The garbler leaves the table entry of a gate that is not an AND gate at `(zero, zero)`. -/
theorem garbleRun_tab_of_not_and (H : W → Nat → W) (R : W) (C : Circ m g o) (L0 : Fin m → W)
    (j : Fin g) (hj : (C.gates j).isAnd = false) :
    (garbleRun xor lsb H zero R C L0).2 j = (zero, zero) := by
  have h0 : ∀ k, k ≤ j.val →
      (foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero))).2 j =
        (zero, zero) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [foldN, garbleStep_snd_of_ne xor lsb H zero R C k _ j (by omega)]
      exact ih (by omega)
  rw [garbleRun, garble_tab_stable xor lsb H zero R C _ j g j.isLt, foldN]
  unfold garbleStep
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hj, Bool.false_eq_true, ↓reduceIte]
  exact h0 j le_rfl

variable [SampleableType W]

/-- A query whose tweak exceeds every recorded tweak is legal. -/
theorem ccrIllegal_of_lt {t : List (W × ℕ × Bool)} {j : ℕ} (ht : ∀ e ∈ t, e.2.1 < j)
    (x : W) (b : Bool) : ccrIllegal t (x, j, b) = false := by
  unfold ccrIllegal
  grind

/-- One step of the real run: the step of gate `k` on the simulation state of the garbler's
table after `k` gates gives the state after `k + 1` gates, and records tweaks below
`2 (k + 1)`. -/
theorem run_real_step (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o)
    {R : W} (hR : lsb R = true) (v0 : Fin m → Bool) (L0 : Fin m → W) (k : Nat)
    (t : List (W × ℕ × Bool)) (ht : ∀ e ∈ t, e.2.1 < 2 * k) :
    ∃ t1, OracleAdv.run (ccrRealOracle xor zero H R)
          (hgCcrStep xor lsb H zero C k (hgSimState xor lsb H zero C v0
            (encode xor zero R L0 v0) (garbleRun xor lsb H zero R C L0).2 k)) t =
        PMF.pure (hgSimState xor lsb H zero C v0 (encode xor zero R L0 v0)
          (garbleRun xor lsb H zero R C L0).2 (k + 1), t1) ∧
      ∀ e ∈ t1, e.2.1 < 2 * (k + 1) := by
  by_cases hk : k < g
  · cases ha : (C.gates ⟨k, hk⟩).isAnd
    · refine ⟨t, ?_, fun e he => by have := ht e he; omega⟩
      simp only [hgCcrStep, hk, ha, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        OracleAdv.run_ret]
      rw [hgSimStep_state v0 _ _ k _ (fun hk' h => by simp_all)]
    · have hE := evalStep_garbleStep_foldN hL H hR C L0 v0 k
      have hT : (garbleRun xor lsb H zero R C L0).2 ⟨k, hk⟩ =
          (garbleAnd xor lsb H zero R
            ((foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero))).1
              (C.gates ⟨k, hk⟩).inA)
            ((foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero))).1
              (C.gates ⟨k, hk⟩).inB) (2 * k) (2 * k + 1)).2 := by
        rw [garbleRun, garble_tab_stable xor lsb H zero R C _ ⟨k, hk⟩ g hk, foldN]
        unfold garbleStep
        simp only [hk, ha, ↓reduceDIte, ↓reduceIte, Function.update_self]
      refine ⟨?t1, ?eq, ?tw⟩
      case eq =>
        have hEw : ∀ w, (hgSimState xor lsb H zero C v0 (encode xor zero R L0 v0)
            (garbleRun xor lsb H zero R C L0).2 k).2.1 w =
            xor ((foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero))).1 w)
              (sel zero (foldN (plainStep C) k v0 w) R) := by
          intro w
          simp only [hgSimState]
          rw [hE]
          rfl
        have ht2 : ∀ q : W × ℕ × Bool, q.2.1 = 2 * k → ∀ e ∈ q :: t, e.2.1 < 2 * k + 1 := by
          intro q hq e he
          rcases List.mem_cons.mp he with rfl | he
          · omega
          · have := ht e he
            omega
        have hv : (hgSimState xor lsb H zero C v0 (encode xor zero R L0 v0)
            (garbleRun xor lsb H zero R C L0).2 k).1 = foldN (plainStep C) k v0 := rfl
        simp only [hgCcrStep, hk, ha, ↓reduceDIte, ↓reduceIte, OracleAdv.run_query, hEw, hv]
        rw [ccrRealOracle_of_legal _ _ _ _ (ccrIllegal_of_lt ht _ _), PMF.pure_bind]
        rw [ccrRealOracle_of_legal _ _ _ _ (ccrIllegal_of_lt (ht2 _ rfl) _ _), PMF.pure_bind,
          OracleAdv.run_ret]
        dsimp only
        rw [hgHalves_real hL H hR, ← hT, hgSimStep_state v0 _ _ k _ (fun _ _ => rfl)]
      case tw =>
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · simp only
          omega
        · rcases List.mem_cons.mp he with rfl | he
          · simp only
            omega
          · have := ht e he
            omega
  · refine ⟨t, ?_, fun e he => by have := ht e he; omega⟩
    simp only [hgCcrStep, hk, ↓reduceDIte, OracleAdv.run_ret]
    rw [hgSimStep_state v0 _ _ k _ (fun hk' => absurd hk' hk)]

/-- **The real run**: against the real oracle with offset `R`, the steps from gate `k` on the
simulation state of the garbler's table and the active labels of `v0` over `L0` end in the
simulation state after `k + n` gates. -/
theorem run_real_steps (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o)
    {R : W} (hR : lsb R = true) (v0 : Fin m → Bool) (L0 : Fin m → W) :
    ∀ n k (t : List (W × ℕ × Bool)), (∀ e ∈ t, e.2.1 < 2 * k) →
      ∃ t', OracleAdv.run (ccrRealOracle xor zero H R)
          (hgCcrSteps xor lsb H zero C k (hgSimState xor lsb H zero C v0
            (encode xor zero R L0 v0) (garbleRun xor lsb H zero R C L0).2 k) n) t =
        PMF.pure (hgSimState xor lsb H zero C v0 (encode xor zero R L0 v0)
          (garbleRun xor lsb H zero R C L0).2 (k + n), t')
  | 0, k, t, _ => ⟨t, by simp [hgCcrSteps]⟩
  | n + 1, k, t, ht => by
    obtain ⟨t1, h1, ht1⟩ := run_real_step hL H C hR v0 L0 k t ht
    obtain ⟨t', h'⟩ := run_real_steps hL H C hR v0 L0 n (k + 1) t1 ht1
    refine ⟨t', ?_⟩
    rw [hgCcrSteps_succ', OracleAdv.run_bind, h1, PMF.pure_bind, h',
      show k + 1 + n = k + (n + 1) by omega]

end Real

/-! ## The random function -/

section Ideal

variable [SampleableType W] {xor : W → W → W} {zero one : W} {lsb : W → Bool}

/-- A key whose tweak exceeds every recorded tweak is not in the table. -/
theorem lookup_of_lt {t : List ((W × ℕ × Bool) × W)} {j : ℕ} (ht : ∀ e ∈ t, e.1.2.1 < j)
    (x : W) (b : Bool) : t.lookup (x, j, b) = none := by
  induction t with
  | nil => rfl
  | cons e t ih => grind [List.lookup]

/-- A query whose tweak exceeds every recorded tweak is answered by a fresh uniform label. -/
theorem ccrIdealOracle_fresh {t : List ((W × ℕ × Bool) × W)} {j : ℕ}
    (ht : ∀ e ∈ t, e.1.2.1 < j) (x : W) (b : Bool) :
    ccrIdealOracle zero t (x, j, b) =
      (PMF.uniformFintype W).map fun r => (r, ((x, j, b), r) :: t) := by
  have hl : ∀ e ∈ t.map Prod.fst, e.2.1 < j := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ht e' he'
  rw [ccrIdealOracle_of_legal zero (ccrIllegal_of_lt hl x b)]
  simp only [PRPPRF.rfOracle, lookup_of_lt ht]

/-- XOR with a fixed label, as an equivalence. -/
def xorEquiv (hL : XorLaws xor zero one lsb) (c : W) : W ≃ W where
  toFun := xor c
  invFun := xor c
  left_inv := hL.xor_self_left c
  right_inv := hL.xor_self_left c

/-- A uniform label XORed with a fixed label is uniform. -/
theorem bind_uniform_xor (hL : XorLaws xor zero one lsb) (c : W) {β : Type}
    (F : W → PMF β) :
    (PMF.uniformFintype W).bind (fun u => F (xor c u)) = (PMF.uniformFintype W).bind F := by
  conv_rhs => rw [← PMF.uniformFintype_map_equiv (xorEquiv hL c), PMF.bind_map]
  rfl

/-- **Change of variables at an AND gate**: the halves from two uniform answers are a uniform
pair. -/
theorem bind_hgHalves (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (a b : W) (k : Nat)
    {β : Type} (G : W × W → PMF β) :
    (PMF.uniformFintype W).bind (fun u => (PMF.uniformFintype W).bind fun u' =>
        G (hgHalves xor H a b k u u')) = (PMF.uniformFintype (W × W)).bind G := by
  have hh : ∀ u u', hgHalves xor H a b k u u' =
      (xor (H a (2 * k)) u, xor (xor (H b (2 * k + 1)) a) u') := by
    intro u u'
    simp only [hgHalves, hL.xor_assoc, hL.xor_comm u' a]
  simp only [hh, bind_uniform_xor hL (H a (2 * k)) (fun u =>
    (PMF.uniformFintype W).bind fun u' => G (u, xor (xor (H b (2 * k + 1)) a) u'))]
  have h2 : ∀ u, (PMF.uniformFintype W).bind (fun u' => G (u, xor (xor (H b (2 * k + 1)) a) u'))
      = (PMF.uniformFintype W).bind fun u' => G (u, u') :=
    fun u => bind_uniform_xor hL _ (fun u' => G (u, u'))
  simp only [h2]
  rw [PMF.uniform_prod_eq_bind, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

/-- **The simulation at gate `k`** with a uniform table is the simulation with a fresh uniform
pair of halves at gate `k`. -/
theorem uniform_map_hgSimFrom (H : W → Nat → W) (C : Circ m g o) (n k : Nat) (hk : k < g)
    (st : HgState W m g) :
    (PMF.uniformFintype (Fin g → W × W)).map (fun T => hgSimFrom xor lsb H zero C T (k + 1) n
        (hgSimStep xor lsb H zero C k (T ⟨k, hk⟩) st)) =
      (PMF.uniformFintype (W × W)).bind fun tt =>
        (PMF.uniformFintype (Fin g → W × W)).map fun T =>
          hgSimFrom xor lsb H zero C T (k + 1) n (hgSimStep xor lsb H zero C k tt st) := by
  rw [← Constructions.ECBCPRF.uniform_bind_update (⟨k, hk⟩ : Fin g), PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Function.update_self,
    hgSimFrom_update _ n (k + 1) _ ⟨k, hk⟩ (Nat.lt_succ_self k)]
  rw [Constructions.ECBCPRF.uniform_bind_update (⟨k, hk⟩ : Fin g)]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]

/-- **The ideal run**: against the random function, from a table with tweaks below `2k`, the
final states of the steps from gate `k` are those of the simulation with a uniform table. -/
theorem run_ideal_steps (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o) :
    ∀ n k (st : HgState W m g) (t : List ((W × ℕ × Bool) × W)), (∀ e ∈ t, e.1.2.1 < 2 * k) →
      (OracleAdv.run (ccrIdealOracle zero) (hgCcrSteps xor lsb H zero C k st n) t).map
          Prod.fst =
        (PMF.uniformFintype (Fin g → W × W)).map fun T =>
          hgSimFrom xor lsb H zero C T k n st
  | 0, k, st, t, _ => by
    simp only [hgCcrSteps, hgSimFrom, OracleAdv.run_ret, PMF.pure_map]
    exact (PMF.map_const _ _).symm
  | n + 1, k, st, t, ht => by
    rw [hgCcrSteps_succ', OracleAdv.run_bind, PMF.map_bind]
    by_cases hk : k < g
    · cases ha : (C.gates ⟨k, hk⟩).isAnd
      · simp only [hgCcrStep, hk, ha, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
          OracleAdv.run_ret, PMF.pure_bind]
        rw [run_ideal_steps hL H C n (k + 1) _ t (fun e he => by have := ht e he; omega)]
        simp only [hgSimFrom, hk, ↓reduceDIte]
        congr 1
        funext T
        rw [hgSimStep_of_not_and k (fun _ => ha) (zero, zero)]
      · have hq2 : ∀ (x : W) (b : Bool) (q : W × ℕ × Bool) (r : W), q.2.1 = 2 * k →
            ccrIdealOracle zero ((q, r) :: t) (x, 2 * k + 1, b) =
              (PMF.uniformFintype W).map fun r' =>
                (r', ((x, 2 * k + 1, b), r') :: (q, r) :: t) := by
          intro x b q r hq
          refine ccrIdealOracle_fresh (fun e he => ?_) x b
          rcases List.mem_cons.mp he with rfl | he
          · simp only [hq]
            omega
          · have := ht e he
            omega
        have hIH : ∀ (s : HgState W m g) (q q' : W × ℕ × Bool) (r r' : W), q.2.1 = 2 * k →
            q'.2.1 = 2 * k + 1 →
            (OracleAdv.run (ccrIdealOracle zero) (hgCcrSteps xor lsb H zero C (k + 1) s n)
                ((q', r') :: (q, r) :: t)).map Prod.fst =
              (PMF.uniformFintype (Fin g → W × W)).map fun T =>
                hgSimFrom xor lsb H zero C T (k + 1) n s := by
          intro s q q' r r' hq hq'
          refine run_ideal_steps hL H C n (k + 1) s _ (fun e he => ?_)
          rcases List.mem_cons.mp he with rfl | he
          · simp only [hq']
            omega
          · rcases List.mem_cons.mp he with rfl | he
            · simp only [hq]
              omega
            · have := ht e he
              omega
        simp only [hgCcrStep, hk, ha, ↓reduceDIte, ↓reduceIte, OracleAdv.run_query,
          ccrIdealOracle_fresh ht, PMF.bind_map, Function.comp_def, hq2, OracleAdv.run_ret,
          PMF.bind_bind, PMF.pure_bind, hIH]
        rw [bind_hgHalves hL H _ _ k (fun tt => (PMF.uniformFintype (Fin g → W × W)).map
          fun T => hgSimFrom xor lsb H zero C T (k + 1) n (hgSimStep xor lsb H zero C k tt st))]
        simp only [hgSimFrom, hk, ↓reduceDIte]
        rw [uniform_map_hgSimFrom H C n k hk st]
    · simp only [hgCcrStep, hk, ↓reduceDIte, OracleAdv.run_ret, PMF.pure_bind]
      rw [run_ideal_steps hL H C n (k + 1) _ t (fun e he => by have := ht e he; omega)]
      simp only [hgSimFrom, hk, ↓reduceDIte]

end Ideal

/-! ## The games -/

section Games

variable [SampleableType W] {xor : W → W → W} {zero one : W} {lsb : W → Bool}

/-- The output of a run of `X` followed by the distinguisher `F st` is the image of the final
state under the distinguisher's bit. -/
theorem run_bind_hgCcrGuess {D R α S : Type} (O : S → D → PMF (R × S)) (X : OracleAdv D R α)
    (F : α → SPComp Bool) (s : S) :
    (OracleAdv.run O (X.bind fun st => hgCcrGuess (F st Heap.empty)) s).map Prod.fst =
      ((OracleAdv.run O X s).map Prod.fst).bind fun st => (F st Heap.empty).map guessBit := by
  rw [OracleAdv.run_bind, PMF.map_bind, PMF.bind_map]
  congr 1
  funext x
  simp only [Function.comp_def, hgCcrGuess, OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind,
    PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

/-- The distinguisher's bit is `true` with its acceptance probability. -/
theorem map_guessBit_apply_true (c : SPComp Bool) (h : Heap) :
    ((c h).map guessBit) true = prTrue c h := by
  rw [PMF.map_apply, prTrue]
  symm
  have hinj : Function.Injective (fun h' : Heap => (some (true, h') : Option (Bool × Heap))) := by
    intro a b hab
    simpa using hab
  rw [← hinj.tsum_eq]
  · simp [guessBit]
  · intro a ha
    rcases a with _ | ⟨b, h'⟩
    · simp [guessBit] at ha
    · cases b
      · simp [guessBit] at ha
      · exact ⟨h', rfl⟩

/-- A lifted distribution on `Bool` accepts with its probability of `true`. -/
theorem prTrue_liftPMF_apply (p : PMF Bool) (h : Heap) : prTrue (liftPMF p) h = p true := by
  simp [prTrue, liftPMF, PMF.map_apply]

/-- The active labels of `v0` over the zero labels, as an involution of the labels. -/
def encodeEquiv (hL : XorLaws xor zero one lsb) (R : W) (v0 : Fin m → Bool) :
    (Fin m → W) ≃ (Fin m → W) where
  toFun L := encode xor zero R L v0
  invFun L := encode xor zero R L v0
  left_inv L := by
    funext w
    simp only [encode, hL.xor_assoc, hL.xor_self, hL.xor_zero]
  right_inv L := by
    funext w
    simp only [encode, hL.xor_assoc, hL.xor_self, hL.xor_zero]

omit [SampleableType W] in
/-- The view of the reduction at the end of the real run is the garbling. -/
theorem hgCcrView_real (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o)
    (x : List Bool) (r : W) (L0 : Fin m → W) :
    hgCcrView zero one lsb C (encode xor zero (offsetOf xor one lsb r) L0 (inputBits x))
        (hgSimState xor lsb H zero C (inputBits x)
          (encode xor zero (offsetOf xor one lsb r) L0 (inputBits x))
          (garbleRun xor lsb H zero (offsetOf xor one lsb r) C L0).2 g) =
      hgGarbleDet xor zero one lsb H C x r L0 := by
  have hR := lsb_offsetOf hL r
  have hmask : (fun i : Fin g => if i.val < g ∧ (C.gates i).isAnd = true then
      (garbleRun xor lsb H zero (offsetOf xor one lsb r) C L0).2 i else (zero, zero)) =
      (garbleRun xor lsb H zero (offsetOf xor one lsb r) C L0).2 := by
    funext i
    cases ha : (C.gates i).isAnd
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
      exact (garbleRun_tab_of_not_and H _ C L0 i ha).symm
    · simp only [i.isLt, and_self, ↓reduceIte]
  have hE := evalRun_garbleRun hL H hR C L0 (inputBits x)
  simp only [hgCcrView, hgSimState, hgGarbleDet, hmask]
  congr 2
  funext i
  change decodeWord zero one (lsb (evalRun xor lsb H zero C _ _ (C.outs i)) ^^
    plainRun C (inputBits x) (C.outs i)) = _
  rw [hE]
  simp only [encode, decodeBits, lsb_xor_sel hL hR, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false]

omit [SampleableType W] in
/-- The view of the reduction at the end of the simulation is the simulator's output. -/
theorem hgCcrView_ideal (H : W → Nat → W) (C : Circ m g o) (x : List Bool) (E0 : Fin m → W)
    (T : Fin g → W × W) :
    hgCcrView zero one lsb C E0 (hgSimState xor lsb H zero C (inputBits x) E0 T g) =
      hgSimDet xor zero one lsb H C (List.ofFn fun i => plainRun C (inputBits x) (C.outs i))
        T E0 := by
  simp only [hgCcrView, hgSimState, hgSimDet, getD_ofFn, Fin.is_lt, true_and, ↓reduceDIte]
  rfl

/-- The output of the reduction against the real oracle with the offset of `r`: the
distinguisher on the garbling with uniform zero labels. -/
theorem run_hgCcrRed_real (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o)
    (x : List Bool) (A : GarbledCircuit W × List W → SPComp Bool) (r : W) :
    (OracleAdv.run (ccrRealOracle xor zero H (offsetOf xor one lsb r))
        (hgCcrRed xor zero one lsb H C x A) []).map Prod.fst =
      (PMF.uniformFintype (Fin m → W)).bind fun L0 =>
        (A (hgGarbleDet xor zero one lsb H C x r L0) Heap.empty).map guessBit := by
  have hR := lsb_offsetOf hL r
  have hpt : ∀ L0 : Fin m → W, (OracleAdv.run (ccrRealOracle xor zero H (offsetOf xor one lsb r))
      ((hgCcrSteps xor lsb H zero C 0 (inputBits x,
          encode xor zero (offsetOf xor one lsb r) L0 (inputBits x), fun _ => (zero, zero)) g).bind
        fun st => hgCcrGuess (A (hgCcrView zero one lsb C
          (encode xor zero (offsetOf xor one lsb r) L0 (inputBits x)) st) Heap.empty)) []).map
        Prod.fst =
      (A (hgGarbleDet xor zero one lsb H C x r L0) Heap.empty).map guessBit := by
    intro L0
    obtain ⟨t', h⟩ := run_real_steps hL H C hR (inputBits x) L0 g 0 [] (by simp)
    rw [run_bind_hgCcrGuess, ← hgSimState_zero (xor := xor) (lsb := lsb) (H := H) (C := C)
      (T := (garbleRun xor lsb H zero (offsetOf xor one lsb r) C L0).2), h, PMF.pure_map,
      PMF.pure_bind, Nat.zero_add, hgCcrView_real hL H C x r L0]
  simp only [hgCcrRed, OracleAdv.run_rand, PMF.map_bind]
  conv_lhs => rw [← PMF.uniformFintype_map_equiv
    (encodeEquiv hL (offsetOf xor one lsb r) (inputBits x)), PMF.bind_map]
  simp only [Function.comp_def, encodeEquiv, Equiv.coe_fn_mk, hpt]

/-- The output of the reduction against the random function: the distinguisher on the
simulation with a uniform table and uniform active labels. -/
theorem run_hgCcrRed_ideal (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o)
    (x : List Bool) (A : GarbledCircuit W × List W → SPComp Bool) :
    (OracleAdv.run (ccrIdealOracle zero) (hgCcrRed xor zero one lsb H C x A) []).map
        Prod.fst =
      (PMF.uniformFintype (Fin g → W × W)).bind fun T =>
        (PMF.uniformFintype (Fin m → W)).bind fun E0 =>
          (A (hgSimDet xor zero one lsb H C
            (List.ofFn fun i => plainRun C (inputBits x) (C.outs i)) T E0) Heap.empty).map
            guessBit := by
  simp only [hgCcrRed, OracleAdv.run_rand, PMF.map_bind]
  rw [PMF.bind_comm]
  congr 1
  funext E0
  rw [run_bind_hgCcrGuess, run_ideal_steps hL H C g 0 _ [] (by simp), PMF.bind_map]
  congr 1
  funext T
  rw [Function.comp_apply, ← hgSimState_zero (xor := xor) (lsb := lsb) (H := H) (C := C)
    (T := T), hgSimFrom_state, Nat.zero_add, hgCcrView_ideal]

/-- **Privacy of half-gates garbling from circular correlation robustness**: for every
circuit `C`, input `x` and distinguisher `A`, the privacy advantage of the half-gates scheme
against its simulator on the plain output is at most the CCR advantage of `hgCcrRed`. -/
theorem hg_prv_le_ccr (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o)
    (c : ECCircuit) (x : List Bool) (A : GarbledCircuit W × List W → SPComp Bool) :
    ec_prv_sim (hgGarble xor zero one lsb H C) (hgSim xor zero one lsb H C) c x
        (List.ofFn fun i => plainRun C (inputBits x) (C.outs i)) A ≤
      ccrAdvantage xor zero one lsb H (hgCcrRed xor zero one lsb H C x A) := by
  have hΔ : ∀ r : W, (if lsb r then r else xor r one) = offsetOf xor one lsb r := fun _ => rfl
  have hreal : prTrue (SPComp.bind (ec_prv_real (hgGarble xor zero one lsb H C) c x) A)
      Heap.empty = prTrue (ccrReal xor zero one lsb H (hgCcrRed xor zero one lsb H C x A))
        Heap.empty := by
    simp only [ccrReal, prTrue_liftPMF_apply, PMF.bind_apply, hΔ, run_hgCcrRed_real hL H C x A,
      map_guessBit_apply_true]
    simp only [ec_prv_real, hgGarble, sample_eq_liftPMF, SPComp.bind_assoc,
      UCTransparent.prTrue_bind_liftPMF, SPComp.monad_pure_eq, SPComp.pure_bind]
  have hideal : prTrue (SPComp.bind (ec_prv_ideal (hgSim xor zero one lsb H C) c
      (List.ofFn fun i => plainRun C (inputBits x) (C.outs i))) A) Heap.empty =
      prTrue (ccrIdeal zero (hgCcrRed xor zero one lsb H C x A)) Heap.empty := by
    simp only [ccrIdeal, prTrue_liftPMF_apply, PMF.bind_apply, run_hgCcrRed_ideal hL H C x A,
      map_guessBit_apply_true]
    simp only [ec_prv_ideal, hgSim, sample_eq_liftPMF, SPComp.bind_assoc,
      UCTransparent.prTrue_bind_liftPMF, SPComp.monad_pure_eq, SPComp.pure_bind]
  simp only [ec_prv_sim, AdvantageA, ccrAdvantage, Advantage, hreal, hideal, le_refl]

/-- **Half-gates end-to-end UC security from circular correlation robustness**, by
`UCFromGameC.uc` at the game bound `hg_prv_le_ccr`: the bound for adversary `A` and
environment `Z` is the CCR advantage of `hgCcrRed` at the environment's circuit and
`envReduction A Z`, when `computeF` is the plain output of `C`. -/
theorem hg_e2e_uc_secure_ccr (hL : XorLaws xor zero one lsb) (H : W → Nat → W)
    (C : Circ m g o) (x : ECCircuit → List Bool) (computeF : ECCircuit → List Bool) (V : Type)
    (hF : ∀ c, computeF c = List.ofFn fun i => plainRun C (inputBits (x c)) (C.outs i)) :
    UCConcrete.UCEmulatesCSim (ecGCSpec W V)
      (UCProtocol.ofGame (ec_gc_real (hgGarble xor zero one lsb H C) x))
      (UCProtocol.ofGame (ec_gc_ideal (hgSim xor zero one lsb H C) computeF)) id
      (fun A Z => ccrAdvantage xor zero one lsb H
        (hgCcrRed xor zero one lsb H C (x Z.input) (UCConcrete.envReduction A Z))) := by
  have : UCConcrete.GameAdvBoundC (ec_gc_real (hgGarble xor zero one lsb H C) x)
      (ec_gc_ideal (hgSim xor zero one lsb H C) computeF)
      (fun c D => ccrAdvantage xor zero one lsb H (hgCcrRed xor zero one lsb H C (x c) D)) :=
    ⟨fun c D => by
      simp only [ec_gc_real, ec_gc_ideal, hF]
      exact hg_prv_le_ccr hL H C c (x c) D⟩
  exact (inferInstance : UCConcrete.UCFromGameC (ec_gc_real (hgGarble xor zero one lsb H C) x)
    (ec_gc_ideal (hgSim xor zero one lsb H C) computeF) V
    (fun c D => ccrAdvantage xor zero one lsb H (hgCcrRed xor zero one lsb H C (x c) D))).uc

end Games

end CatCrypt.Crypto.GarbledCircuits.HalfGatesCCR
