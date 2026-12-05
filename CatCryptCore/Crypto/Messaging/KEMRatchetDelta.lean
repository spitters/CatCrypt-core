/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.KEMRatchetConcrete
public import CatCryptCore.Crypto.Messaging.KEMCKACorrupt
public import CatCryptCore.Crypto.OracleRunMapBad

/-!
# The KEM ratchet over a KEM with a decapsulation failure probability

The module has no counterpart in ACD19 (Alwen, Coretti and Dodis, EUROCRYPT 2019), which
treats a Diffie-Hellman CKA without decryption failures.

The corruption bound `kemRatchet_corruptAdvantage_le` holds for a perfectly correct KEM. This
module states it for a KEM that is correct up to `δ` (`KEMCoins.CorrectUpTo`): the average,
over the randomness of key generation, of the probability over the randomness of encapsulation
that decapsulation fails is at most `δ`. The bound gains the statistical term `2 (q + 1) δ` for
an adversary asking at most `q` queries.

## Correctness up to a risk

`CKACorrectUpTo C J risk δ` weakens `CKACorrect C J`: `J` is kept by every send, and from
states related by `J` the probability that the receiver fails to derive the key of a send
(`ckaFail`), plus the expected risk of the next pair of states, is at most the risk of the
current pair plus `δ`. A perfectly correct CKA is correct up to the risk `0` and `δ = 0`
(`ckaCorrectUpTo_of_ckaCorrect`).

## The proof

The game over `acdSM C R G D` and `sm_corrupt_game` agree until the first failed derivation.
Both oracles are given a flag (`acdFlagOracle`, `smFlagOracle`); the flag of the second also
records a violation of the invariant `ACDInv`. The runs agree off the flag
(`OracleAdv.run_map_eq_off_bad`), and the probability that the flag is set is at most the
initial risk plus `q δ` by a potential argument (`OracleAdv.run_bad_le_potential`) with the risk
of the pair of states in use (`ckaGameRisk`) as potential.

## Main results

* `acdSM_corruptAdvantage_le_upTo` — the bound of `acdSM_corruptAdvantage_le` for a CKA correct
  up to a risk, with the additive term `2 (δ₀ + q δ)`.
* `KEMCoins.CorrectUpTo`, `kemCKA_ckaCorrectUpTo` — `δ`-correctness of a KEM with explicit
  randomness, and the correctness of `kemCKA` up to the failure probability of its key pair.
* `kemRatchet_corruptAdvantage_le_upTo` — the KEM ratchet with state corruption over a KEM
  correct up to `δ`.
* `mlkem768_kemRatchet_corruptAdvantage_le_upTo` — the same at ML-KEM-768, with `δ` a
  parameter of the statement.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.OracleAdv

open scoped ENNReal

/-- **Bad states by a potential.** Let every call `O s d` from a state `s` that is not bad
reach a bad state or the potential `ρ` of the next state with expectation at most `ρ s + ε`.
A run of an adversary asking at most `n` queries, started from a state that is not bad, ends in
a bad state with probability at most `ρ s + n ε`. -/
theorem run_bad_le_potential {D R α S : Type} (O : S → D → PMF (R × S)) (bad : S → Prop)
    [DecidablePred bad] (ρ : S → ℝ≥0∞) (ε : ℝ≥0∞)
    (hstep : ∀ s d, ¬ bad s → ∑' x, O s d x * (if bad x.2 then 1 else ρ x.2) ≤ ρ s + ε)
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBound n) (s : S) (hs : ¬ bad s) :
    (run O A s).toOuterMeasure {y | bad y.2} ≤ ρ s + n * ε := by
  induction A generalizing n s with
  | ret a => simp [PMF.toOuterMeasure_pure_apply, hs]
  | rand p k ih =>
    rw [run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (run O (k b) s).toOuterMeasure {y | bad y.2}
        ≤ ∑' b, p b * (ρ s + n * ε) :=
          ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b n (hA b) s hs
      _ = ρ s + n * ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    cases n with
    | zero => exact hA.elim
    | succ n =>
      rw [run_query, PMF.toOuterMeasure_bind_apply]
      calc ∑' x, O s d x * (run O (k x.1) x.2).toOuterMeasure {y | bad y.2}
          ≤ ∑' x, (O s d x * (if bad x.2 then 1 else ρ x.2) + O s d x * (n * ε)) := by
            refine ENNReal.tsum_le_tsum fun x => ?_
            by_cases hx : bad x.2
            · simp only [hx, ite_true, mul_one]
              refine (mul_le_of_le_one_right' ?_).trans le_self_add
              exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
                ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
            · simp only [hx, ite_false, ← mul_add]
              gcongr
              exact ih x.1 n (hA x.1) x.2 hx
        _ = ∑' x, O s d x * (if bad x.2 then 1 else ρ x.2) + n * ε := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ ρ s + ε + n * ε := by gcongr; exact hstep s d hs
        _ = ρ s + ((n + 1 : ℕ) : ℝ≥0∞) * ε := by push_cast; ring

/-- **Agreement off bad, the two inequalities.** Two distributions over pairs of a bit and a
state that agree at every pair whose state is not bad give probabilities of the bit `true` that
differ, in either direction, by at most the probability under the first of a bad state. -/
theorem fst_true_le_of_eq_off_bad {T : Type} (bad : T → Bool) (P₁ P₂ : PMF (Bool × T))
    (h : ∀ (a : Bool) (t : T), bad t = false → P₁ (a, t) = P₂ (a, t)) :
    (P₂.map Prod.fst) true ≤ (P₁.map Prod.fst) true + P₁.toOuterMeasure {w | bad w.2 = true} ∧
      (P₁.map Prod.fst) true ≤
        (P₂.map Prod.fst) true + P₁.toOuterMeasure {w | bad w.2 = true} := by
  classical
  set Bs : Set (Bool × T) := {w | bad w.2 = true}
  have hsplit : ∀ P : PMF (Bool × T), P.toOuterMeasure Bs + P.toOuterMeasure Bsᶜ = 1 := by
    intro P
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    simp_all
  have hG : P₁.toOuterMeasure Bsᶜ = P₂.toOuterMeasure Bsᶜ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ Bsᶜ
    · have hb : bad w.2 = false := by simpa [Bs] using hw
      simp only [Set.indicator_of_mem hw, h w.1 w.2 hb]
    · simp only [Set.indicator_of_notMem hw]
  have hne : P₁.toOuterMeasure Bsᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsplit P₁ ▸ le_add_self)
  have hB : P₂.toOuterMeasure Bs = P₁.toOuterMeasure Bs := by
    have h2 := hsplit P₂
    rw [← hsplit P₁, ← hG] at h2
    exact (ENNReal.add_left_inj hne).mp h2
  have hpt : ∀ (Pa Pb : PMF (Bool × T)), (∀ w, w ∉ Bs → Pa w = Pb w) →
      (Pa.map Prod.fst) true ≤ (Pb.map Prod.fst) true + Pa.toOuterMeasure Bs := by
    intro Pa Pb hab
    rw [PMF.map_apply, PMF.map_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    by_cases hw : w ∈ Bs
    · rw [Set.indicator_of_mem hw]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hw, add_zero, hab w hw]
  refine ⟨?_, hpt P₁ P₂ fun w hw => h w.1 w.2 (by simpa [Bs] using hw)⟩
  rw [← hB]
  exact hpt P₂ P₁ fun w hw => (h w.1 w.2 (by simpa [Bs] using hw)).symm

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
  CatCrypt.Examples.KEMDEM
open scoped ENNReal

/-! ## Correctness of a CKA up to a risk -/

section UpTo

variable {Sc Msg Key Rand : Type} [Fintype Rand] [Nonempty Rand]

/-- The receiver in state `r` fails to derive the key of the send from state `s` with the
randomness `x`. -/
def ckaFail (C : CKADef Sc Msg Key) [CKACoins C Rand] (s r : Sc) (x : Rand) : Prop :=
  (C.recv r (CKACoins.sendR (C := C) s x).2.1).2 ≠ (CKACoins.sendR (C := C) s x).2.2

open Classical in
/-- **Correctness of a CKA up to a risk.** `J s r` relates the state `s` of the next sender to
the state `r` of the next receiver and `risk s r` bounds the failure of the pair. `J` holds with
the roles exchanged after every send, and from states related by `J` the probability of a
failed derivation plus the expected risk of the next pair is at most `risk s r + δ`. -/
structure CKACorrectUpTo (C : CKADef Sc Msg Key) [CKACoins C Rand] (J : Sc → Sc → Prop)
    (risk : Sc → Sc → ℝ≥0∞) (δ : ℝ≥0∞) : Prop where
  /-- The relation holds with the roles exchanged. -/
  next : ∀ s r x, J s r →
    J (C.recv r (CKACoins.sendR (C := C) s x).2.1).1 (CKACoins.sendR (C := C) s x).1
  /-- A failed derivation, or the risk of the next pair, has expectation at most
  `risk s r + δ`. -/
  step : ∀ s r, J s r →
    ∑' x, PMF.uniformFintype Rand x * (if ckaFail C s r x then 1 else
      risk (C.recv r (CKACoins.sendR (C := C) s x).2.1).1 (CKACoins.sendR (C := C) s x).1) ≤
      risk s r + δ

/-- A perfectly correct CKA is correct up to the risk `0` with `δ = 0`. -/
theorem ckaCorrectUpTo_of_ckaCorrect (C : CKADef Sc Msg Key) [CKACoins C Rand]
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) : CKACorrectUpTo C J (fun _ _ => 0) 0 where
  next := hJ.next
  step s r h := by
    have : ∀ x, ¬ ckaFail C s r x := fun x hx => hx (hJ.key s r x h)
    simp [this]

/-- The risk of the pair of states in use in the CKA game state `c`: the states of the next
sender and receiver, with the message in transit received. -/
def ckaGameRisk (C : CKADef Sc Msg Key) (risk : Sc → Sc → ℝ≥0∞) (c : CKAGameSt Sc Msg) :
    ℝ≥0∞ :=
  (if c.canSend .A then risk (c.st .A) (c.st .B) else 0) +
    (if c.canSend .B then risk (c.st .B) (c.st .A) else 0) +
    (if c.canRecv .A then risk (C.recv (c.st .A) c.msg).1 (c.st .B) else 0) +
    (if c.canRecv .B then risk (C.recv (c.st .B) c.msg).1 (c.st .A) else 0)

omit [Fintype Rand] [Nonempty Rand] in
theorem le_ckaGameRisk_send (C : CKADef Sc Msg Key) (risk : Sc → Sc → ℝ≥0∞)
    {c : CKAGameSt Sc Msg} {p : CKAParty} (hc : c.canSend p = true) :
    risk (c.st p) (c.st p.other) ≤ ckaGameRisk C risk c := by
  unfold ckaGameRisk
  cases p
  · simp only [hc, ↓reduceIte]; exact le_add_right (le_add_right (le_add_right le_rfl))
  · simp only [hc, ↓reduceIte]; exact le_add_right (le_add_right le_add_self)

omit [Fintype Rand] [Nonempty Rand] in
theorem le_ckaGameRisk_recv (C : CKADef Sc Msg Key) (risk : Sc → Sc → ℝ≥0∞)
    {c : CKAGameSt Sc Msg} {q : CKAParty} (hc : c.canRecv q = true) :
    risk (C.recv (c.st q) c.msg).1 (c.st q.other) ≤ ckaGameRisk C risk c := by
  unfold ckaGameRisk
  cases q
  · simp only [hc, ↓reduceIte]; exact le_add_right le_add_self
  · simp only [hc, ↓reduceIte]; exact le_add_self

omit [Fintype Rand] [Nonempty Rand] in
theorem ckaGameRisk_sent (C : CKADef Sc Msg Key) (risk : Sc → Sc → ℝ≥0∞)
    {c : CKAGameSt Sc Msg} {p : CKAParty} (hc : c.canSend p = true) (x : Sc) (T : Msg) :
    ckaGameRisk C risk (c.sent p x T) = risk (C.recv (c.st p.other) T).1 x := by
  rw [CKAGameSt.canSend_iff] at hc
  obtain ⟨h1, h2⟩ := hc
  have h3 : c.t CKAParty.B + 1 + 1 ≠ c.t CKAParty.B := by omega
  cases p <;> simp [ckaGameRisk, CKAGameSt.canSend_iff, CKAGameSt.canRecv_iff, h1, h3]

omit [Fintype Rand] [Nonempty Rand] in
theorem ckaGameRisk_recvd (C : CKADef Sc Msg Key) (risk : Sc → Sc → ℝ≥0∞)
    {c : CKAGameSt Sc Msg} (hr : ckaReach c) {q : CKAParty} (hc : c.canRecv q = true) (x : Sc) :
    ckaGameRisk C risk (c.recvd q x) = risk x (c.st q.other) := by
  obtain ⟨ht, hs⟩ := ckaReach_recv hr hc
  rw [ht, ckaSender_succ] at hs
  cases q
  · simp only [CKAParty.other_A] at ht hs
    have hA : ckaSender (c.t CKAParty.A) = CKAParty.A := by
      cases h : ckaSender (c.t CKAParty.A) <;> simp_all
    simp [ckaGameRisk, CKAGameSt.canSend_iff, CKAGameSt.canRecv_iff, ht, ckaSender_succ, hA]
  · simp only [CKAParty.other_B] at ht hs
    have hB : ckaSender (c.t CKAParty.B) = CKAParty.B := by
      cases h : ckaSender (c.t CKAParty.B) <;> simp_all
    simp [ckaGameRisk, CKAGameSt.canSend_iff, CKAGameSt.canRecv_iff, ht, ckaSender_succ, hB]

omit [Fintype Rand] [Nonempty Rand] in
theorem ckaGameRisk_init (C : CKADef Sc Msg Key) (risk : Sc → Sc → ℝ≥0∞) (pub : Msg)
    (sA sB : Sc) : ckaGameRisk C risk (CKAGameSt.init pub sA sB) = risk sA sB := by
  simp [ckaGameRisk, CKAGameSt.init, CKAGameSt.canSend, CKAGameSt.canRecv, ckaSender]

end UpTo

/-! ## The flagged oracles -/

section Flag

variable {Sc Msg Key Rand RK Sa W Ct : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK]

open Classical in
/-- The oracle of the game over `acdSM C R G D` with a flag: an epoch whose receiver will fail
to derive its key sets the flag. -/
noncomputable def acdFlagOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool) :
    SMQuery W → PMF (SMSchemeAns Msg Ct (SMPartySt Sc RK Sa) ×
      (SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool))
  | .ratchet p =>
    if x.1.ck.canSend p then
      (PMF.uniformFintype Rand).bind fun r =>
        PMF.pure (.msg ((acdSM C R G D).ratchet (x.1.ck.st p) r).2,
          (⟨x.1.ck.sent p ((acdSM C R G D).ratchet (x.1.ck.st p) r).1
              ((acdSM C R G D).ratchet (x.1.ck.st p) r).2, x.1.done⟩,
            x.2 || decide (ckaFail C (x.1.ck.st p).ck (x.1.ck.st p.other).ck r)))
    else PMF.pure (.none, x)
  | q => (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal x.1 q).map fun y => (y.1, (y.2, x.2))

open Classical in
/-- The oracle of `sm_corrupt_game` at the real root step with answers read as answers of the
game over `acdSM`, and with a flag: a state violating `ACDInv C R J`, or an epoch whose receiver
will fail to derive its key, sets the flag. -/
noncomputable def smFlagOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSt Sc Msg RK Sa × Bool) :
    SMQuery W → PMF (SMSchemeAns Msg Ct (SMPartySt Sc RK Sa) × (SMSt Sc Msg RK Sa × Bool))
  | .ratchet p =>
    if x.1.ck.canSend p then
      (PMF.uniformFintype Rand).bind fun r =>
        PMF.pure (.msg (CKACoins.sendR (C := C) (x.1.ck.st p) r).2.1,
          (⟨x.1.ck.sent p (CKACoins.sendR (C := C) (x.1.ck.st p) r).1
              (CKACoins.sendR (C := C) (x.1.ck.st p) r).2.1,
            x.1.loc.opened p
              (R.stretch (x.1.loc.rk p, (CKACoins.sendR (C := C) (x.1.ck.st p) r).2.2))⟩,
           x.2 || decide (¬ ACDInv C R J x.1) ||
             decide (ckaFail C (x.1.ck.st p) (x.1.ck.st p.other) r)))
    else PMF.pure (.none, (x.1, x.2 || decide (¬ ACDInv C R J x.1)))
  | q => (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) x.1 q).map
      fun y => (SMAns.toScheme y.1, (y.2, x.2 || decide (¬ ACDInv C R J x.1)))

open Classical in
/-- The image of a flagged state of `sm_corrupt_game` in the flagged states of the game over
`acdSM`: the state forgets the root output in transit, and a violation of `ACDInv C R J`
counts as a set flag. -/
noncomputable def smFlagMap (C : CKADef Sc Msg Key) (R : PRGDef (RK × Key) (RK × Sa))
    (J : Sc → Sc → Prop) (x : SMSt Sc Msg RK Sa × Bool) :
    SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool :=
  (x.1.toScheme, x.2 || decide (¬ ACDInv C R J x.1))

/-- Forgetting the flag of `acdFlagOracle` gives the oracle of the game over `acdSM`. -/
theorem acdFlagOracle_map_fst (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool)
    (q : SMQuery W) :
    (acdFlagOracle C R G D ΔFS ΔPCS t ideal x q).map (Prod.map id Prod.fst) =
      smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal x.1 q := by
  cases q with
  | ratchet p =>
    simp only [acdFlagOracle, smSchemeOracle]
    split_ifs <;> simp [PMF.map_bind, PMF.pure_map]
  | _ => simp only [acdFlagOracle, PMF.map_comp]; exact PMF.map_id _

omit [Fintype RK] [Nonempty RK] in
/-- Forgetting the flag of `smFlagOracle` gives the oracle of `sm_corrupt_game` at the real
root step, with its answers read as answers of the game over `acdSM`. -/
theorem smFlagOracle_map_fst (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSt Sc Msg RK Sa × Bool)
    (q : SMQuery W) :
    (smFlagOracle C R G D J ΔFS ΔPCS t ideal x q).map (Prod.map id Prod.fst) =
      (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) x.1 q).map
        fun y => (SMAns.toScheme y.1, y.2) := by
  cases q with
  | ratchet p =>
    simp only [smFlagOracle, smOracleOf, realRoot, ite_self, PMF.pure_bind]
    split_ifs <;> simp [PMF.map_bind, PMF.pure_map, SMAns.toScheme]
  | _ => simp only [smFlagOracle, PMF.map_comp]; rfl

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] in
/-- **`ACDInv` after an epoch without a failed derivation.** From a state satisfying
`ACDInv C R J`, an epoch opened by a party that may send, with a randomness at which its
receiver derives its key, leads to a state satisfying `ACDInv C R J`, when `J` holds with the
roles exchanged after every send. -/
theorem acdInv_ratchet_of_not_fail (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) {J : Sc → Sc → Prop}
    (hnext : ∀ s r x, J s r →
      J (C.recv r (CKACoins.sendR (C := C) s x).2.1).1 (CKACoins.sendR (C := C) s x).1)
    (s : SMSt Sc Msg RK Sa) (hs : ACDInv C R J s) {p : CKAParty} (hc : s.ck.canSend p = true)
    (r : Rand) (hr : ¬ ckaFail C (s.ck.st p) (s.ck.st p.other) r) :
    ACDInv C R J ⟨s.ck.sent p (CKACoins.sendR (C := C) (s.ck.st p) r).1
        (CKACoins.sendR (C := C) (s.ck.st p) r).2.1,
      s.loc.opened p (R.stretch (s.loc.rk p, (CKACoins.sendR (C := C) (s.ck.st p) r).2.2))⟩ := by
  have hkey : (C.recv (s.ck.st p.other) (CKACoins.sendR (C := C) (s.ck.st p) r).2.1).2 =
      (CKACoins.sendR (C := C) (s.ck.st p) r).2.2 := not_not.mp hr
  obtain ⟨hsJ, hsrk⟩ := hs.send p hc
  have ht := CKAGameSt.canSend_iff s.ck p |>.mp hc
  refine ⟨ckaReach_sent hc _ _, fun p' hp' => ?_, fun q' hq' => ?_⟩
  · exfalso
    have := (CKAGameSt.canSend_iff _ p').mp hp'
    cases p <;> simp at this <;> omega
  · have hq : q' = p.other := by
      rw [CKAGameSt.canRecv_iff] at hq'
      rcases CKAParty.eq_or_eq_other q' p with h | h
      · subst h
        cases q' <;> simp at hq' <;> omega
      · exact h
    subst hq
    simp only [CKAGameSt.sent_st, CKAParty.other_ne, ite_false, CKAParty.other_other,
      ite_true, CKAGameSt.sent_msg, SMLoc.opened, Function.update_of_ne (CKAParty.other_ne p),
      Function.update_self, hsrk, hkey]
    exact ⟨trivial, hnext _ _ r hsJ, trivial⟩

omit [Fintype RK] [Nonempty RK] in
/-- **The steps other than an epoch** keep `ACDInv C R J` and do not increase the risk of the
pair of states in use. -/
theorem acdInv_step_of_ne_ratchet (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    {J : Sc → Sc → Prop} (risk : Sc → Sc → ℝ≥0∞) (ΔFS ΔPCS t : ℕ) (ideal : Bool)
    (s : SMSt Sc Msg RK Sa) (hs : ACDInv C R J s) (q : SMQuery W)
    (hq : ∀ p, q ≠ .ratchet p) :
    ∀ x ∈ (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) s q).support,
      ACDInv C R J x.2 ∧ ckaGameRisk C risk x.2.ck ≤ ckaGameRisk C risk s.ck := by
  intro x hx
  cases q with
  | ratchet p => exact absurd rfl (hq p)
  | recv p =>
    simp only [smOracleOf] at hx
    split at hx
    · rename_i hc
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨hout, hJn, hrk⟩ := hs.recv p hc
      obtain ⟨ht, hsend⟩ := ckaReach_recv hs.reach hc
      refine ⟨⟨ckaReach_recvd hc _, fun p' hp' => ?_, fun q' hq' => ?_⟩, ?_⟩
      · have hp : p' = p := by
          have hA : (s.ck.recvd p (C.recv (s.ck.st p) s.ck.msg).1).t .A = s.ck.t p.other := by
            rw [CKAGameSt.recvd_t]
            cases p
            · simp only [CKAParty.other_A] at ht ⊢; simp; omega
            · simp
          have h := ((CKAGameSt.canSend_iff _ p').mp hp').2
          rw [hA, ckaSender_succ, hsend, CKAParty.other_other] at h
          exact h.symm
        subst hp
        simp only [CKAGameSt.recvd_st, ite_true, CKAParty.other_ne, ite_false, SMLoc.received,
          hout, SMLoc.recvY, Function.update_self, Function.update_of_ne (CKAParty.other_ne p'),
          hrk]
        exact ⟨hJn, trivial⟩
      · exfalso
        rw [CKAGameSt.canRecv_iff] at hq'
        cases p <;> cases q' <;> simp at hq' ht <;> omega
      · rw [ckaGameRisk_recvd C risk hs.reach hc]
        exact le_ckaGameRisk_recv C risk hc
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [hx]; exact ⟨hs, le_rfl⟩
  | send p m =>
    simp only [smOracleOf] at hx
    split at hx
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact ⟨hs.of_eq rfl rfl rfl, le_rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact ⟨hs, le_rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [hx]; exact ⟨hs, le_rfl⟩
  | chall p m =>
    simp only [smOracleOf] at hx
    split at hx
    · split at hx
      · simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff]
          at hx
        obtain ⟨c, -, rfl⟩ := hx
        exact ⟨hs.of_eq rfl rfl rfl, le_rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        rw [hx]; exact ⟨hs, le_rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [hx]; exact ⟨hs, le_rfl⟩
  | corrupt p =>
    simp only [smOracleOf, PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact ⟨hs, le_rfl⟩

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] in
/-- A query opens an epoch or is no epoch at all. -/
theorem ratchet_or_ne (d : SMQuery W) : (∃ p, d = .ratchet p) ∨ ∀ p, d ≠ .ratchet p := by
  cases d <;> simp

omit [Fintype RK] [Nonempty RK] in
/-- `smFlagOracle` at a query other than an epoch. -/
theorem smFlagOracle_of_ne_ratchet (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSt Sc Msg RK Sa × Bool)
    (d : SMQuery W) (hq : ∀ p, d ≠ .ratchet p) :
    open Classical in
    smFlagOracle C R G D J ΔFS ΔPCS t ideal x d =
      (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) x.1 d).map
        fun y => (SMAns.toScheme y.1, (y.2, x.2 || decide (¬ ACDInv C R J x.1))) := by
  cases d with
  | ratchet p => exact absurd rfl (hq p)
  | _ => rfl

/-- `acdFlagOracle` at a query other than an epoch. -/
theorem acdFlagOracle_of_ne_ratchet (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool)
    (d : SMQuery W) (hq : ∀ p, d ≠ .ratchet p) :
    acdFlagOracle C R G D ΔFS ΔPCS t ideal x d =
      (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal x.1 d).map
        fun y => (y.1, (y.2, x.2)) := by
  cases d with
  | ratchet p => exact absurd rfl (hq p)
  | _ => rfl

/-- **The flagged oracles agree off the flag.** From a state satisfying `ACDInv C R J` with the
flag down, a call of `smFlagOracle`, read through `smFlagMap`, and the call of `acdFlagOracle`
from the image state give equal probabilities to every outcome with the flag down. -/
theorem smFlag_step_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    {J : Sc → Sc → Prop}
    (hnext : ∀ s r x, J s r →
      J (C.recv r (CKACoins.sendR (C := C) s x).2.1).1 (CKACoins.sendR (C := C) s x).1)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (s : SMSt Sc Msg RK Sa) (hs : ACDInv C R J s)
    (d : SMQuery W) (a : SMSchemeAns Msg Ct (SMPartySt Sc RK Sa))
    (u : SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool) (hu : u.2 = false) :
    (smFlagOracle C R G D J ΔFS ΔPCS t ideal (s, false) d).map
        (Prod.map id (smFlagMap C R J)) (a, u) =
      acdFlagOracle C R G D ΔFS ΔPCS t ideal (s.toScheme, false) d (a, u) := by
  classical
  rcases ratchet_or_ne d with ⟨p, rfl⟩ | hq
  · by_cases hc : s.ck.canSend p = true
    · simp only [smFlagOracle, acdFlagOracle, SMSt.toScheme_ck_canSend, hc, ↓reduceIte,
        PMF.map_bind, PMF.pure_map, PMF.bind_apply]
      refine tsum_congr fun r => ?_
      congr 1
      by_cases hf : ckaFail C (s.ck.st p) (s.ck.st p.other) r
      · obtain ⟨u1, u2⟩ := u
        simp only at hu
        subst hu
        simp [PMF.pure_apply, hf, SMSt.toScheme_ck_st, smFlagMap]
      · have hI' := acdInv_ratchet_of_not_fail C R hnext s hs hc r hf
        simp [PMF.pure_apply, hf, hI', hs, smFlagMap, SMSt.toScheme_opened, acdSM, acdSMAD,
          SMSt.toScheme_ck_st, SMSt.toScheme_done]
    · simp [smFlagOracle, acdFlagOracle, SMSt.toScheme_ck_canSend, hc, hs, smFlagMap,
        PMF.pure_map]
  · rw [smFlagOracle_of_ne_ratchet C R G D J ΔFS ΔPCS t ideal _ d hq,
      acdFlagOracle_of_ne_ratchet C R G D ΔFS ΔPCS t ideal _ d hq, PMF.map_comp,
      ← acd_step C R G D J ΔFS ΔPCS t ideal s hs d, PMF.map_comp]
    simp only [PMF.map_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) s d).support
    · have hI := (acdInv_step_of_ne_ratchet C R G D (fun _ _ => 0) ΔFS ΔPCS t ideal s hs d hq
        y hy).1
      simp [smFlagMap, hI, hs]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

omit [Fintype RK] [Nonempty RK] in
/-- Once the flag of `smFlagOracle`, read through `smFlagMap`, is up, it stays up. -/
theorem smFlagOracle_mono (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSt Sc Msg RK Sa × Bool)
    (d : SMQuery W) (hx : (smFlagMap C R J x).2 = true) :
    ∀ z ∈ (smFlagOracle C R G D J ΔFS ΔPCS t ideal x d).support,
      (smFlagMap C R J z.2).2 = true := by
  intro z hz
  simp only [smFlagMap] at hx ⊢
  cases d <;> simp only [smFlagOracle] at hz <;> (try split_ifs at hz) <;>
    simp_all [PMF.support_bind, PMF.support_map]
  all_goals grind

/-- Once the flag of `acdFlagOracle` is up, it stays up. -/
theorem acdFlagOracle_mono (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSchemeSt (SMPartySt Sc RK Sa) Msg × Bool)
    (d : SMQuery W) (hx : x.2 = true) :
    ∀ z ∈ (acdFlagOracle C R G D ΔFS ΔPCS t ideal x d).support, z.2.2 = true := by
  intro z hz
  cases d <;> simp only [acdFlagOracle] at hz <;> (try split_ifs at hz) <;>
    simp_all [PMF.support_bind, PMF.support_map]
  all_goals grind

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] in
/-- A sum against a distribution of the form `μ.bind (pure ∘ h)` is the sum against `μ` of the
composite. -/
theorem tsum_bind_pure_mul {X Y : Type} (μ : PMF X) (h : X → Y) (F : Y → ℝ≥0∞) :
    ∑' y, (μ.bind fun x => PMF.pure (h x)) y * F y = ∑' x, μ x * F (h x) :=
  OracleAdv.tsum_map_mul μ h F

omit [Fintype RK] [Nonempty RK] in
/-- **The potential step.** For a CKA correct up to `risk` and `δ`, a call of `smFlagOracle`
from a state with the flag down, read through `smFlagMap`, sets the flag or reaches the risk of
the next pair of states in use with expectation at most the current risk plus `δ`. -/
theorem smFlag_potential_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    {J : Sc → Sc → Prop} {risk : Sc → Sc → ℝ≥0∞} {δ : ℝ≥0∞} (hC : CKACorrectUpTo C J risk δ)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (x : SMSt Sc Msg RK Sa × Bool)
    (hx : ¬ (smFlagMap C R J x).2 = true) (d : SMQuery W) :
    ∑' z, smFlagOracle C R G D J ΔFS ΔPCS t ideal x d z *
        (if (smFlagMap C R J z.2).2 = true then 1 else ckaGameRisk C risk z.2.1.ck) ≤
      ckaGameRisk C risk x.1.ck + δ := by
  classical
  obtain ⟨s, b⟩ := x
  have hb : b = false ∧ ACDInv C R J s := by simpa [smFlagMap] using hx
  obtain ⟨rfl, hs⟩ := hb
  rcases ratchet_or_ne d with ⟨p, rfl⟩ | hq
  · by_cases hc : s.ck.canSend p = true
    · simp only [smFlagOracle, hc, ↓reduceIte]
      rw [tsum_bind_pure_mul]
      calc _ ≤ ∑' r, PMF.uniformFintype Rand r *
            (if ckaFail C (s.ck.st p) (s.ck.st p.other) r then 1 else
              risk (C.recv (s.ck.st p.other) (CKACoins.sendR (C := C) (s.ck.st p) r).2.1).1
                (CKACoins.sendR (C := C) (s.ck.st p) r).1) := by
            refine ENNReal.tsum_le_tsum fun r => ?_
            gcongr
            by_cases hf : ckaFail C (s.ck.st p) (s.ck.st p.other) r
            · simp [hf, smFlagMap]
            · have hI' := acdInv_ratchet_of_not_fail C R hC.next s hs hc r hf
              simp [hf, hI', hs, smFlagMap, ckaGameRisk_sent C risk hc]
        _ ≤ risk (s.ck.st p) (s.ck.st p.other) + δ := hC.step _ _ (hs.send p hc).1
        _ ≤ ckaGameRisk C risk s.ck + δ := by gcongr; exact le_ckaGameRisk_send C risk hc
    · simp only [smFlagOracle, hc, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, ite_mul,
        one_mul, zero_mul, tsum_ite_eq]
      simp [smFlagMap, hs]
  · rw [smFlagOracle_of_ne_ratchet C R G D J ΔFS ΔPCS t ideal _ d hq, OracleAdv.tsum_map_mul]
    calc _ ≤ ∑' y, smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) s d y *
          ckaGameRisk C risk s.ck := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          by_cases hy : y ∈ (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) s d).support
          · obtain ⟨hI, hr⟩ :=
              acdInv_step_of_ne_ratchet C R G D risk ΔFS ΔPCS t ideal s hs d hq y hy
            gcongr
            simpa [smFlagMap, hI, hs] using hr
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]
      _ = ckaGameRisk C risk s.ck := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ckaGameRisk C risk s.ck + δ := le_self_add

/-- **One run, up to a failed derivation.** For a CKA correct up to `risk` and `δ`, an
adversary `B` asking at most `q` queries, and a state `s` satisfying `ACDInv C R J`, the
probabilities that `B` outputs `true` against the game over `acdSM` from `s.toScheme` and
against `sm_corrupt_game` from `s` differ, in either direction, by at most the risk of the pair
of states in use in `s` plus `q δ`. -/
theorem acd_run_true_le_upTo (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct)
    {J : Sc → Sc → Prop} {risk : Sc → Sc → ℝ≥0∞} {δ : ℝ≥0∞} (hC : CKACorrectUpTo C J risk δ)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool)
    (B : OracleAdv (SMQuery W) (SMSchemeAns Msg Ct (SMPartySt Sc RK Sa)) Bool) (q : ℕ)
    (hB : B.IsQueryBound q) (s : SMSt Sc Msg RK Sa) (hs : ACDInv C R J s) :
    ((OracleAdv.run (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal) B s.toScheme).map
        Prod.fst) true ≤
      ((OracleAdv.run (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R))
          (B.mapQueryAnswer id SMAns.toScheme) s).map Prod.fst) true +
        (ckaGameRisk C risk s.ck + q * δ) ∧
    ((OracleAdv.run (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R))
          (B.mapQueryAnswer id SMAns.toScheme) s).map Prod.fst) true ≤
      ((OracleAdv.run (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal) B s.toScheme).map
        Prod.fst) true + (ckaGameRisk C risk s.ck + q * δ) := by
  classical
  set O₁ := smFlagOracle C R G D J ΔFS ΔPCS t ideal
  set O₂ := acdFlagOracle C R G D ΔFS ΔPCS t ideal
  have hsm : (OracleAdv.run (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R))
      (B.mapQueryAnswer id SMAns.toScheme) s).map Prod.fst =
      (OracleAdv.run O₁ B (s, false)).map Prod.fst := by
    rw [OracleAdv.run_mapQueryAnswer, ← OracleAdv.run_map_state O₁ _ Prod.fst
      (fun x d => smFlagOracle_map_fst C R G D J ΔFS ΔPCS t ideal x d) B (s, false),
      PMF.map_comp]
    rfl
  have hsch : (OracleAdv.run (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal) B
      s.toScheme).map Prod.fst = (OracleAdv.run O₂ B (s.toScheme, false)).map Prod.fst := by
    rw [← OracleAdv.run_map_state O₂ _ Prod.fst
      (fun x d => acdFlagOracle_map_fst C R G D ΔFS ΔPCS t ideal x d) B (s.toScheme, false),
      PMF.map_comp]
    rfl
  have hf₀ : smFlagMap C R J (s, false) = id (s.toScheme, false) := by
    simp [smFlagMap, hs]
  have hagree := OracleAdv.run_map_eq_off_bad O₁ O₂ (smFlagMap C R J) id Prod.snd
    (fun x d hx z hz => smFlagOracle_mono C R G D J ΔFS ΔPCS t ideal x d hx z hz)
    (fun x d hx z hz => acdFlagOracle_mono C R G D ΔFS ΔPCS t ideal x d hx z hz)
    (by
      rintro ⟨s₁, b₁⟩ s₂ d h₁₂ hb r u hu
      have hb' : b₁ = false ∧ ACDInv C R J s₁ := by simpa [smFlagMap] using hb
      obtain ⟨rfl, hs₁⟩ := hb'
      have h₂ : s₂ = (s₁.toScheme, false) := by simpa [smFlagMap, hs₁] using h₁₂.symm
      subst h₂
      rw [Prod.map_id, PMF.map_id]
      exact smFlag_step_eq C R G D hC.next ΔFS ΔPCS t ideal s₁ hs₁ d r u hu)
    B (s, false) (s.toScheme, false) hf₀
  have hle := OracleAdv.fst_true_le_of_eq_off_bad Prod.snd _ _ hagree
  rw [PMF.map_comp, PMF.map_comp] at hle
  simp only [Prod.map_fst', Function.id_comp] at hle
  rw [← hsm, ← hsch] at hle
  have hbad : ((OracleAdv.run O₁ B (s, false)).map (Prod.map id (smFlagMap C R J))).toOuterMeasure
      {w | w.2.2 = true} ≤ ckaGameRisk C risk s.ck + q * δ := by
    rw [PMF.toOuterMeasure_map_apply]
    exact OracleAdv.run_bad_le_potential O₁ (fun y => (smFlagMap C R J y).2 = true)
      (fun y => ckaGameRisk C risk y.1.ck) δ
      (fun x d hx => smFlag_potential_step C R G D hC ΔFS ΔPCS t ideal x hx d) B q hB
      (s, false) (by simp [smFlagMap, hs])
  exact ⟨hle.1.trans (by gcongr), hle.2.trans (by gcongr)⟩

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] in
/-- A bound on the probability of `true` under each branch of a bind gives a bound on the
probability of `true` under the bind, with the average of the additive terms. -/
theorem bind_true_le_add {X : Type} (μ : PMF X) (F G : X → PMF Bool) (c : X → ℝ≥0∞)
    (h : ∀ x ∈ μ.support, F x true ≤ G x true + c x) :
    (μ.bind F) true ≤ (μ.bind G) true + ∑' x, μ x * c x := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · rw [← mul_add]; gcongr; exact h x hx
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] in
/-- `bind_true_le_add` with a constant additive term. -/
theorem bind_true_le_add_const {X : Type} (μ : PMF X) (F G : X → PMF Bool) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, F x true ≤ G x true + c) :
    (μ.bind F) true ≤ (μ.bind G) true + c := by
  have := bind_true_le_add μ F G (fun _ => c) h
  rwa [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at this

end Flag

/-! ## The corruption bound up to a failed derivation -/

section Bound

variable {Sc Msg Key Rand RK Sa W Ct : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK]

/-- **The game over `acdSM` and `sm_corrupt_game`, up to a failed derivation.** For a CKA
correct up to `risk` and `δ`, an initialisation that is the lift of `initP` with initial states
related by `J` and of average risk at most `δ₀`, and an adversary asking at most `q` queries,
the probabilities of `true` in the two games differ, in either direction, by at most
`δ₀ + q δ`. -/
theorem smCorruptGame_acd_true_le_upTo (C : CKADef Sc Msg Key) [CKACoins C Rand]
    {J : Sc → Sc → Prop} {risk : Sc → Sc → ℝ≥0∞} {δ δ₀ : ℝ≥0∞}
    (hC : CKACorrectUpTo C J risk δ) (initP : PMF (Msg × Sc × Sc))
    (hinit : C.init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (hrisk : ∑' i, initP i * risk i.2.1 i.2.2 ≤ δ₀) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct) (ΔFS ΔPCS : ℕ) (ideal : Bool)
    (A : SMSchemeAdv Msg W Ct (SMPartySt Sc RK Sa)) {q : ℕ}
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    prTrue (smCorruptGame (acdSM C R G D) ΔFS ΔPCS ideal A) Heap.empty ≤
        prTrue (sm_corrupt_game C R G D ΔFS ΔPCS ideal A.toSM) Heap.empty + (δ₀ + q * δ) ∧
      prTrue (sm_corrupt_game C R G D ΔFS ΔPCS ideal A.toSM) Heap.empty ≤
        prTrue (smCorruptGame (acdSM C R G D) ΔFS ΔPCS ideal A) Heap.empty + (δ₀ + q * δ) := by
  have hsch : smCorruptGame (acdSM C R G D) ΔFS ΔPCS ideal A =
      liftPMF (A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal) (A.play t i.1)
          (smInit (Sa := Sa) i rk).toScheme).map Prod.fst) := by
    simp only [smCorruptGame, acdSM, acdSMAD, hinit, sample_eq_liftPMF, SPComp.bind_assoc,
      SPComp.pure_bind, liftPMF_bind_liftPMF, SMSt.toScheme_smInit]
  have hsm : sm_corrupt_game C R G D ΔFS ΔPCS ideal A.toSM =
      liftPMF (A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R))
          ((A.play t i.1).mapQueryAnswer id SMAns.toScheme) (smInit i rk)).map Prod.fst) := by
    rw [sm_corrupt_game, sm_corrupt_gameOf_eq_liftPMF C initP hinit]
    rfl
  have hrun : ∀ t, ∀ i ∈ initP.support, ∀ rk : RK,
      ((OracleAdv.run (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal) (A.play t i.1)
          (smInit (Sa := Sa) i rk).toScheme).map Prod.fst) true ≤
        ((OracleAdv.run (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R))
          ((A.play t i.1).mapQueryAnswer id SMAns.toScheme) (smInit i rk)).map Prod.fst) true +
          (risk i.2.1 i.2.2 + q * δ) ∧
      ((OracleAdv.run (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R))
          ((A.play t i.1).mapQueryAnswer id SMAns.toScheme) (smInit i rk)).map Prod.fst) true ≤
        ((OracleAdv.run (smSchemeOracle (acdSM C R G D) ΔFS ΔPCS t ideal) (A.play t i.1)
          (smInit (Sa := Sa) i rk).toScheme).map Prod.fst) true +
          (risk i.2.1 i.2.2 + q * δ) := by
    intro t i hi rk
    have h := acd_run_true_le_upTo C R G D hC ΔFS ΔPCS t ideal (A.play t i.1) q (hA t i.1)
      (smInit i rk) (acdInv_smInit C R i (hJi i hi) rk)
    simpa [smInit, ckaGameRisk_init] using h
  have hbound : ∀ (F₁ F₂ : ℕ → (Msg × Sc × Sc) → RK → PMF Bool),
      (∀ t, ∀ i ∈ initP.support, ∀ rk, F₁ t i rk true ≤ F₂ t i rk true +
        (risk i.2.1 i.2.2 + q * δ)) →
      (A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
          F₁ t i rk) true ≤
        (A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
          F₂ t i rk) true + (δ₀ + q * δ) := by
    intro F₁ F₂ hF
    refine bind_true_le_add_const _ _ _ _ fun t _ => ?_
    refine (bind_true_le_add _ _ _ (fun i => risk i.2.1 i.2.2 + q * δ) fun i hi =>
      bind_true_le_add_const _ _ _ _ fun rk _ => hF t i hi rk).trans ?_
    gcongr
    calc ∑' i, initP i * (risk i.2.1 i.2.2 + q * δ)
        = ∑' i, initP i * risk i.2.1 i.2.2 + q * δ := by
          simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ δ₀ + q * δ := by gcongr
  rw [hsch, hsm, prTrue_liftPMF, prTrue_liftPMF]
  exact ⟨hbound _ _ fun t i hi rk => (hrun t i hi rk).1,
    hbound _ _ fun t i hi rk => (hrun t i hi rk).2⟩

/-- **The corruption game over `acdSM` for a CKA correct up to a risk.** For a CKA correct up
to `risk` and `δ` with a sound explicit-randomness sending algorithm, an initialisation that is
the lift of `initP` with initial states related by `J` and of average risk at most `δ₀`, the
delays `2 ≤ ΔFS`, `1 ≤ ΔPCS`, and every adversary `A` asking at most `q` queries, the advantage
against the ACD construction is at most the bound of `acdSM_corruptAdvantage_le` plus the
statistical term `2 (δ₀ + q δ)`. -/
theorem acdSM_corruptAdvantage_le_upTo [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa]
    [DecidableEq RK] [DecidableEq Key] (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} {risk : Sc → Sc → ℝ≥0∞} {δ δ₀ : ℝ≥0∞}
    (hC : CKACorrectUpTo C J risk δ) (initP : PMF (Msg × Sc × Sc))
    (hinit : C.init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (hrisk : ∑' i, initP i * risk i.2.1 i.2.2 ≤ δ₀) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 1 ≤ ΔPCS) (A : SMSchemeAdv Msg W Ct (SMPartySt Sc RK Sa)) {q : ℕ}
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdSM C R G D).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b A.toSM) +
        ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G D ΔFS ΔPCS b initP A.toSM) +
        FSAEAD_Corrupt_Advantage G D (smcFSRed C R G D ΔFS ΔPCS initP A.toSM) +
        2 * (δ₀ + q * δ) := by
  have hb : ∀ b, Advantage (smCorruptGame (acdSM C R G D) ΔFS ΔPCS b A)
      (sm_corrupt_game C R G D ΔFS ΔPCS b A.toSM) ≤ δ₀ + q * δ ∧
      Advantage (sm_corrupt_game C R G D ΔFS ΔPCS b A.toSM)
        (smCorruptGame (acdSM C R G D) ΔFS ΔPCS b A) ≤ δ₀ + q * δ := fun b => by
    obtain ⟨h1, h2⟩ :=
      smCorruptGame_acd_true_le_upTo C hC initP hinit hJi hrisk R G D ΔFS ΔPCS b A hA
    exact ⟨max_le (tsub_le_iff_left.2 h1) (tsub_le_iff_left.2 h2),
      max_le (tsub_le_iff_left.2 h2) (tsub_le_iff_left.2 h1)⟩
  have hM := sm_corrupt_advantage_le C hS initP hinit R G D hFS hPCS A.toSM
  unfold SMScheme.corruptAdvantage
  unfold SM_Corrupt_Advantage at hM
  refine (advantage_triangle _ (sm_corrupt_game C R G D ΔFS ΔPCS false A.toSM) _).trans ?_
  refine (add_le_add (hb false).1
    (advantage_triangle _ (sm_corrupt_game C R G D ΔFS ΔPCS true A.toSM) _)).trans ?_
  refine (add_le_add le_rfl (add_le_add hM (hb true).2)).trans (le_of_eq ?_)
  generalize ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b A.toSM) +
    ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G D ΔFS ΔPCS b initP A.toSM) +
    FSAEAD_Corrupt_Advantage G D (smcFSRed C R G D ΔFS ΔPCS initP A.toSM) = X
  generalize δ₀ + q * δ = ε
  ring

end Bound

/-! ## A KEM correct up to `δ` -/

section KEM

variable {PK SK K E Rg Re : Type} [Fintype Rg] [Nonempty Rg] [Fintype Re] [Nonempty Re]

open Classical in
/-- The decapsulation failure probability of the pair of states `(s, r)` of `kemCKA`: the
probability over the randomness of encapsulation under the encapsulation key `s.1` that
decapsulation with the decapsulation key `r.2` does not return the encapsulated key. -/
noncomputable def kemRisk (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re] (s r : PK × SK) :
    ℝ≥0∞ :=
  ∑' re, PMF.uniformFintype Re re *
    (if KEM.decap r.2 (KEMCoins.encapR (KEM := KEM) s.1 re).2 ≠
      (KEMCoins.encapR (KEM := KEM) s.1 re).1 then 1 else 0)

/-- **Correctness of a KEM up to `δ`.** The average, over the randomness of key generation, of
the probability over the randomness of encapsulation that decapsulation fails is at most `δ`. -/
def KEMCoins.CorrectUpTo (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re] (δ : ℝ≥0∞) : Prop :=
  ∑' rg, PMF.uniformFintype Rg rg *
    kemRisk KEM (KEMCoins.kgenR (KEM := KEM) rg) (KEMCoins.kgenR (KEM := KEM) rg) ≤ δ

/-- A perfectly correct KEM is correct up to `0`. -/
theorem KEMCoins.correctUpTo_of_correct (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re]
    (hC : KEMCoins.Correct KEM) : KEMCoins.CorrectUpTo KEM 0 := by
  simp [KEMCoins.CorrectUpTo, kemRisk, hC _ _]

/-- The uniform distribution on a product is the product of the uniform distributions. -/
theorem uniformFintype_prod_apply (x : Re × Rg) :
    PMF.uniformFintype (Re × Rg) x = PMF.uniformFintype Re x.1 * PMF.uniformFintype Rg x.2 := by
  simp [PMF.uniformFintype_apply, Fintype.card_prod, ENNReal.mul_inv]

/-- **`kemCKA` is correct up to its decapsulation failure probability.** For a KEM correct up
to `δ`, the CKA `kemCKA KEM` is correct up to the risk `kemRisk KEM` and `δ` along
`kemCKARel KEM`. -/
theorem kemCKA_ckaCorrectUpTo [Inhabited K] (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re]
    {δ : ℝ≥0∞} (hC : KEMCoins.CorrectUpTo KEM δ) :
    CKACorrectUpTo (kemCKA KEM) (kemCKARel KEM) (kemRisk KEM) δ where
  next s r x _ := ⟨x.2, rfl, rfl⟩
  step s r _ := by
    classical
    have hm1 : ∀ f : Re → ℝ≥0∞, ∑' x : Re × Rg, PMF.uniformFintype (Re × Rg) x * f x.1 =
        ∑' re, PMF.uniformFintype Re re * f re := by
      intro f
      rw [ENNReal.tsum_prod (f := fun a b => PMF.uniformFintype (Re × Rg) (a, b) * f a)]
      refine tsum_congr fun re => ?_
      simp only [uniformFintype_prod_apply, mul_right_comm _ _ (f re), ENNReal.tsum_mul_left,
        PMF.tsum_coe, mul_one]
    have hm2 : ∀ g : Rg → ℝ≥0∞, ∑' x : Re × Rg, PMF.uniformFintype (Re × Rg) x * g x.2 =
        ∑' rg, PMF.uniformFintype Rg rg * g rg := by
      intro g
      rw [ENNReal.tsum_prod (f := fun a b => PMF.uniformFintype (Re × Rg) (a, b) * g b),
        ENNReal.tsum_comm]
      refine tsum_congr fun rg => ?_
      simp only [uniformFintype_prod_apply, mul_comm (PMF.uniformFintype Re _), mul_assoc,
        ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    calc _ ≤ ∑' x : Re × Rg, (PMF.uniformFintype (Re × Rg) x *
            (if KEM.decap r.2 (KEMCoins.encapR (KEM := KEM) s.1 x.1).2 ≠
              (KEMCoins.encapR (KEM := KEM) s.1 x.1).1 then 1 else 0) +
          PMF.uniformFintype (Re × Rg) x * kemRisk KEM (KEMCoins.kgenR (KEM := KEM) x.2)
            (KEMCoins.kgenR (KEM := KEM) x.2)) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [← mul_add]
          gcongr
          have hf : ckaFail (kemCKA KEM) s r x ↔ KEM.decap r.2
              (KEMCoins.encapR (KEM := KEM) s.1 x.1).2 ≠
                (KEMCoins.encapR (KEM := KEM) s.1 x.1).1 := Iff.rfl
          have hk : kemRisk KEM ((kemCKA KEM).recv r
                (CKACoins.sendR (C := kemCKA KEM) s x).2.1).1
              (CKACoins.sendR (C := kemCKA KEM) s x).1 =
              kemRisk KEM (KEMCoins.kgenR (KEM := KEM) x.2)
                (KEMCoins.kgenR (KEM := KEM) x.2) := rfl
          rw [hk]
          split_ifs with h1 h2
          · exact le_self_add
          · exact absurd (hf.mp h1) h2
          · exact le_add_self
          · exact le_add_self
      _ = kemRisk KEM s r + ∑' rg, PMF.uniformFintype Rg rg *
            kemRisk KEM (KEMCoins.kgenR (KEM := KEM) rg) (KEMCoins.kgenR (KEM := KEM) rg) := by
          rw [ENNReal.tsum_add, hm1 (fun re => if KEM.decap r.2
            (KEMCoins.encapR (KEM := KEM) s.1 re).2 ≠ (KEMCoins.encapR (KEM := KEM) s.1 re).1
            then 1 else 0), hm2 (fun rg => kemRisk KEM (KEMCoins.kgenR (KEM := KEM) rg)
              (KEMCoins.kgenR (KEM := KEM) rg))]
          rfl
      _ ≤ kemRisk KEM s r + δ := add_le_add le_rfl hC

/-- The initial states of `kemCKA` have average risk at most `δ` for a KEM correct up to
`δ`. -/
theorem kemInitP_risk_le (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re] {δ : ℝ≥0∞}
    (hC : KEMCoins.CorrectUpTo KEM δ) :
    ∑' i, kemInitP KEM i * kemRisk KEM i.2.1 i.2.2 ≤ δ := by
  unfold kemInitP
  rw [OracleAdv.tsum_map_mul]
  exact hC

end KEM

/-! ## The KEM ratchet over a KEM correct up to `δ` -/

section Ratchet

variable {PK SK K E Rg Re RK Sa W Ct : Type} [Fintype Rg] [Nonempty Rg] [Fintype Re]
  [Nonempty Re] [Fintype K] [Nonempty K] [Inhabited K] [DecidableEq K] [Fintype RK]
  [Nonempty RK] [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [SampleableType W]
  [SampleableType Ct]

/-- **The KEM ratchet with state corruption over a KEM correct up to `δ`.** Let `KEM` be a sound
KEM with explicit randomness, correct up to `δ`. For the delays `2 ≤ ΔFS`, `2 ≤ ΔPCS` and every
adversary `A` against `acdSM (kemCKA KEM) R G D` asking at most `q` queries, the advantage is at
most the bound of `kemRatchet_corruptAdvantage_le` plus the statistical term `2 (δ + q δ)`. -/
theorem kemRatchet_corruptAdvantage_le_upTo (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re]
    (hS : KEMCoins.Sound KEM) {δ : ℝ≥0∞} (hC : KEMCoins.CorrectUpTo KEM δ)
    (R : PRGDef (RK × K) (RK × Sa)) (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct) {ΔFS ΔPCS : ℕ}
    (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (A : SMSchemeAdv (Option E × PK) W Ct (SMPartySt (PK × SK) RK Sa)) {q : ℕ}
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdSM (kemCKA KEM) R G D).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, KEM_CPA_Advantage KEM (kemCorruptRed KEM ΔFS ΔPCS (smcCKARed R G D b A.toSM)) +
        ∑ b : Bool, PRFPRNG_Advantage R
          (smcRootRed (kemCKA KEM) R G D ΔFS ΔPCS b (kemInitP KEM) A.toSM) +
        FSAEAD_Corrupt_Advantage G D
          (smcFSRed (kemCKA KEM) R G D ΔFS ΔPCS (kemInitP KEM) A.toSM) +
        2 * (δ + q * δ) := by
  refine (acdSM_corruptAdvantage_le_upTo (kemCKA KEM) (kemCKACoins_sound KEM hS)
    (kemCKA_ckaCorrectUpTo KEM hC) (kemInitP KEM) (kemCKA_init_eq KEM hS) (kemInitP_rel KEM)
    (kemInitP_risk_le KEM hC) R G D hFS (by omega) A hA).trans ?_
  gcongr with b _
  exact kemCKA_corrupt_advantage_le KEM hS (by omega) hPCS _

end Ratchet

namespace KEMRatchetConcrete

open CatCrypt.Crypto.Libcrux.Bridge_MLKEM CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps

/-- **The concrete KEM ratchet with state corruption, for ML-KEM-768 correct up to `δ`.** For
ML-KEM-768 at the randomness of `mlkemCoins768` correct up to `δ`, the delays `2 ≤ ΔFS`,
`2 ≤ ΔPCS`, and every adversary `A` asking at most `q` queries, the advantage is at most the
bound of `mlkem768_kemRatchet_corruptAdvantage_le` plus the statistical term `2 (δ + q δ)`. The
failure probability `δ` is a parameter of the statement. -/
theorem mlkem768_kemRatchet_corruptAdvantage_le_upTo {δ : ℝ≥0∞}
    (hC : KEMCoins.CorrectUpTo concreteMLKEM_768 δ) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 2 ≤ ΔPCS)
    (A : SMSchemeAdv (Option (Vector UInt8 1088) × Vector UInt8 1184) B32 B32
      (SMPartySt (Vector UInt8 1184 × Vector UInt8 2400) B32 B32)) {q : ℕ}
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    kemRatchetMLKEM768.corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, KEM_CPA_Advantage concreteMLKEM_768 (kemCorruptRed concreteMLKEM_768 ΔFS ΔPCS
          (smcCKARed (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD B32) b A.toSM)) +
        ∑ b : Bool, PRFPRNG_Advantage (hkdfRoot libcruxKdfRk)
          (smcRootRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
            (libcruxAEAD B32) ΔFS ΔPCS b (kemInitP concreteMLKEM_768) A.toSM) +
        FSAEAD_Corrupt_Advantage libcrux_prg.core (libcruxAEAD B32)
          (smcFSRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
            (libcruxAEAD B32) ΔFS ΔPCS (kemInitP concreteMLKEM_768) A.toSM) +
        2 * (δ + q * δ) :=
  kemRatchet_corruptAdvantage_le_upTo concreteMLKEM_768 mlkemCoins768_sound hC
    (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD B32) hFS hPCS A hA

end KEMRatchetConcrete

end CatCrypt.Crypto.Messaging
