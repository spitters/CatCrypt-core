/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitH
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.ForMathlib.PMFUniform

/-!
# Five-round MPC-in-the-head signatures in the random-oracle model

The Fiat–Shamir signatures of a five-round MPC-in-the-head proof with all-but-one opening
(the shape of SDitH, Limbo, BN++, MQOM, RYDE, Mirath and PERK): the prover commits to the
states of the parties, the verifier sends an MPC challenge, the prover sends the broadcast
messages of the parties at that challenge, the verifier sends the hidden party, and the
prover opens the other states. A false witness passes the MPC test with probability at most
the false-positive rate `p` over the MPC challenge.

A signing attempt has `T(K + 1)` commitment entries, a first challenge entry at the point
`(y, m, C)` whose value carries the MPC challenges of the `T` repetitions, and a second
challenge entry at the point `((y, m, C), chs, msgs)` whose value carries the hidden parties.

The soundness term follows the analysis of the attack of Kales and Zaverucha on five-round
Fiat–Shamir: for a threshold `τ`, an answer at a first challenge point is bad when at least
`τ` repetitions are false positives, with probability at most the binomial tail
`binTail T p τ`, and an answer at a second challenge point is bad when fewer than `τ`
repetitions are false positives and every hidden party can be answered, with probability at
most `(a/(K + 1))^(T + 1 - τ)`, where `a` bounds the hidden parties that can be answered
without consistent messages (`a = 1` for a party-wise test, `a = K` for
`(K + 1)`-special soundness). The interactive soundness error `(p + (1 - p)/(K + 1))^T` is
not a bound per random-oracle query of the signature.

## Main definitions

* `Decomp5` — a five-round MPC decomposition with all-but-one opening, with
  `Decomp5.Correct`, `Decomp5.Sound p a` and `Decomp5.Private`
* `Decomp.toDecomp5` — a three-round decomposition as the case of the one-point MPC challenge
* `Params5`, `Params5.protocol` — the parameters and the Fiat–Shamir protocol
* `Params5.Bad`, `Params5.epsCls`, `Params5.logExtractor`, `Params5.inverter` — the bad
  answers, their bounds, the class-wise log extractor and the inverter
* `Params5.statTerm` — the statistical terms of the bound

## Main results

* `Decomp.toDecomp5_sound` — `(K + 1)`-special soundness gives `Sound 0 K`
* `uniform_count_le` — at least `τ` of `T` independent uniform coordinates lie in sets of
  uniform probability at most `p` with probability at most `binTail T p τ`
* `Params5.keyBoundClsAt` — the class-wise bound of a key collision in an attempt
* `Params5.eufcma_le5` — for every forger `A` and threshold `0 < τ ≤ T`,
  `eufcmaAdvantage A ≤ relAdvantage (F w = y) (inverter τ A) + statTerm p a τ qH qS`

## References

* D. Kales, G. Zaverucha, *An attack on some signature schemes constructed from five-pass
  identification schemes*, CANS 2020, ePrint 2020/837.
* C. Baum, A. Nof, *Concretely-efficient zero-knowledge arguments for arithmetic circuits
  and their application to lattice-based cryptography*, PKC 2020.
* T. Feneuil, A. Joux, M. Rivain, *Syndrome decoding in the head: shorter signatures from
  zero-knowledge proofs*, CRYPTO 2022.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.OracleForking
open scoped ENNReal
open PMF (tsum_mul_comp_eq_map map_uniform_prod_fst_congr map_uniform_pi_congr
  uniform_prod_fst_apply uniform_mem_list_le)

/-! ## Five-round MPC decompositions -/

/-- A five-round MPC decomposition of a map `F : X → Y` with `K + 1` parties and
all-but-one opening: the committed states (views) of the parties from the preimage and a
uniform tape, their broadcast messages at an MPC challenge, the verifier's test for the
hidden party `c` on the views of the opened parties and the messages of all parties, the
auxiliary value of a repetition that is hashed into the first challenge (`Unit` for a protocol
without one), the reconstruction of a preimage from the auxiliary value and the views of all
parties, the simulator of the opened views, the messages and the auxiliary value, and the
encoding of the opened views of one repetition (by default the
opened views themselves; for a seed tree, the co-path). -/
structure Decomp5 : Type 1 where
  /-- Preimages (secret keys). -/
  X : Type
  /-- Images (public keys). -/
  Y : Type
  [neX : Nonempty X]
  [decY : DecidableEq Y]
  /-- The key distribution of the preimage. -/
  gen : PMF X
  /-- The map. -/
  F : X → Y
  /-- The number of opened parties; the parties are `Fin (K + 1)`. -/
  K : ℕ
  /-- Committed views of a party. -/
  View : Type
  [decView : DecidableEq View]
  /-- MPC challenges of one repetition. -/
  Chal : Type
  [finChal : Fintype Chal]
  [neChal : Nonempty Chal]
  [decChal : DecidableEq Chal]
  /-- Broadcast messages of a party. -/
  Msg : Type
  [decMsg : DecidableEq Msg]
  /-- Tapes of one repetition. -/
  Tape : Type
  [finTape : Fintype Tape]
  [neTape : Nonempty Tape]
  /-- Simulator tapes of one repetition. -/
  SimTape : Type
  [finSimTape : Fintype SimTape]
  [neSimTape : Nonempty SimTape]
  /-- Auxiliary values of one repetition, hashed into the first challenge. -/
  Aux : Type
  [decAux : DecidableEq Aux]
  /-- The committed views of the parties from the preimage and the tape. -/
  views : X → Tape → Fin (K + 1) → View
  /-- The auxiliary value from the preimage and the tape. -/
  aux : X → Tape → Aux
  /-- The broadcast messages of the parties at an MPC challenge. -/
  msgs : X → Tape → Chal → Fin (K + 1) → Msg
  /-- The verifier's test, for the image, the auxiliary value, the MPC challenge and the hidden
  party `c`, on the views of the opened parties `c.succAbove i` and the messages of all
  parties. -/
  check : Y → Aux → Chal → Fin (K + 1) → (Fin K → View) → (Fin (K + 1) → Msg) → Bool
  /-- The reconstruction of a preimage from the auxiliary value and the views of all parties. -/
  recon : Y → Aux → (Fin (K + 1) → View) → X
  /-- The simulated views of the opened parties, messages of all parties and auxiliary value. -/
  sim : Y → Chal → Fin (K + 1) → SimTape → (Fin K → View) × (Fin (K + 1) → Msg) × Aux
  /-- Encoded openings of one repetition. -/
  OpenEnc : Type
  /-- The encoded opening of the views of the parties other than the hidden party `c`. -/
  openEnc : X → Tape → Fin (K + 1) → OpenEnc
  /-- The simulated encoded opening for the image, the MPC challenge and the hidden party. -/
  simOpenEnc : Y → Chal → Fin (K + 1) → SimTape → OpenEnc
  /-- The views of the opened parties `c.succAbove i` decoded from an encoded opening. -/
  openDec : Fin (K + 1) → OpenEnc → Fin K → View
  /-- Decoding an encoded opening gives the opened views. -/
  openDec_openEnc : ∀ x t c i, openDec c (openEnc x t c) i = views x t (c.succAbove i)
  /-- Decoding a simulated encoded opening gives the simulated opened views. -/
  openDec_simOpenEnc : ∀ y ch c s i, openDec c (simOpenEnc y ch c s) i = (sim y ch c s).1 i

attribute [instance] Decomp5.neX Decomp5.decY Decomp5.decView Decomp5.finChal Decomp5.neChal
  Decomp5.decChal Decomp5.decMsg Decomp5.finTape Decomp5.neTape Decomp5.finSimTape
  Decomp5.neSimTape Decomp5.decAux

namespace Decomp5

variable (D : Decomp5)

/-- **Correctness.** For every MPC challenge and hidden party, the honest views of the
opened parties and the honest messages pass the test. -/
def Correct : Prop :=
  ∀ x t ch c, D.check (D.F x) (D.aux x t) ch c (fun i => D.views x t (c.succAbove i))
    (D.msgs x t ch) = true

/-- The views `v` of all parties pass at the auxiliary value `u` and the MPC challenge `ch`:
some messages pass the test for every hidden party. -/
def Pass (y : D.Y) (u : D.Aux) (ch : D.Chal) (v : Fin (D.K + 1) → D.View) : Prop :=
  ∃ m, ∀ c, D.check y u ch c (fun i => v (c.succAbove i)) m = true

/-- **False-positive rate `p`.** An auxiliary value and views of all parties that do not
reconstruct a preimage of `y` pass at a uniform MPC challenge with probability at most `p`. -/
def FalsePos (p : ℝ≥0∞) : Prop :=
  ∀ y u v, D.F (D.recon y u v) ≠ y →
    (PMF.uniformFintype D.Chal).toOuterMeasure {ch | D.Pass y u ch v} ≤ p

/-- **Threshold `a`.** Views and messages that pass the test for more than `a` hidden
parties pass it for every hidden party. -/
def Thresh (a : ℕ) : Prop :=
  ∀ y u ch (v : Fin (D.K + 1) → D.View) m,
    a < (Finset.univ.filter fun c => D.check y u ch c (fun i => v (c.succAbove i)) m = true).card →
      ∀ c, D.check y u ch c (fun i => v (c.succAbove i)) m = true

/-- **Soundness** with false-positive rate `p` and threshold `a`. -/
def Sound (p : ℝ≥0∞) (a : ℕ) : Prop := D.FalsePos p ∧ D.Thresh a

/-- **Perfect `K`-privacy.** For every preimage, MPC challenge and hidden party, the honest
encoded opening, the honest messages and the honest auxiliary value on a uniform tape have the
distribution of the simulated ones on a uniform simulator tape. -/
def Private : Prop :=
  ∀ x ch c, (PMF.uniformFintype D.Tape).map
      (fun t => (D.openEnc x t c, D.msgs x t ch, D.aux x t)) =
    (PMF.uniformFintype D.SimTape).map
      (fun s => (D.simOpenEnc (D.F x) ch c s, (D.sim (D.F x) ch c s).2))

/-- **The guessing bound of the view of the hidden party.** The supremum, over preimages, hidden
parties `c`, MPC challenges and randomized guesses from the encoded opening, the messages and the
auxiliary value of a repetition, of the probability over a uniform tape that the guess is the view
of the party `c`. -/
noncomputable def betaView : ℝ≥0∞ :=
  ⨆ (x : D.X) (c : Fin (D.K + 1)) (ch : D.Chal)
    (q : D.OpenEnc × (Fin (D.K + 1) → D.Msg) × D.Aux → PMF D.View),
    ∑' t, PMF.uniformFintype D.Tape t * q (D.openEnc x t c, D.msgs x t ch, D.aux x t)
      (D.views x t c)

end Decomp5

/-- A three-round decomposition as a five-round decomposition with the one-point MPC
challenge, trivial messages and the trivial auxiliary value. -/
def Decomp.toDecomp5 (D : Decomp) : Decomp5 where
  X := D.X
  Y := D.Y
  gen := D.gen
  F := D.F
  K := D.K
  View := D.View
  Chal := Unit
  Msg := Unit
  Tape := D.Tape
  SimTape := D.SimTape
  Aux := Unit
  views := D.views
  aux _ _ := ()
  msgs _ _ _ _ := ()
  check y _ _ c a _ := D.check y c a
  recon y _ := D.recon y
  sim y _ c s := (D.sim y c s, fun _ => (), ())
  OpenEnc := Fin D.K → D.View
  openEnc x t c i := D.views x t (c.succAbove i)
  simOpenEnc y _ c s := D.sim y c s
  openDec _ o := o
  openDec_openEnc _ _ _ _ := rfl
  openDec_simOpenEnc _ _ _ _ _ := rfl

/-- Correctness of a three-round decomposition is correctness of its five-round form. -/
theorem Decomp.toDecomp5_correct (D : Decomp) (hC : D.Correct) : D.toDecomp5.Correct :=
  fun x t _ c => hC x t c

/-- `(K + 1)`-special soundness is soundness with false-positive rate `0` and
threshold `K`. -/
theorem Decomp.toDecomp5_sound (D : Decomp) (hS : D.Sound) : D.toDecomp5.Sound 0 D.K := by
  refine ⟨fun y u v hv => ?_, fun y u ch v m h c => ?_⟩
  · have he : {ch | D.toDecomp5.Pass y u ch v} = ∅ := by
      ext ch
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, hm⟩
      exact hv (hS y v hm)
    simp [he]
  · by_contra hc
    have hle : (Finset.univ.filter fun c =>
        D.toDecomp5.check y u ch c (fun i => v (c.succAbove i)) m = true).card ≤
        (Finset.univ.erase c).card :=
      Finset.card_le_card fun c' hc' => Finset.mem_erase.mpr
        ⟨fun e => hc (e ▸ (Finset.mem_filter.mp hc').2), Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at hle
    exact absurd h (not_lt.mpr hle)

/-- Perfect privacy of a three-round decomposition is privacy of its five-round form. -/
theorem Decomp.toDecomp5_private (D : Decomp) (hP : D.Private) : D.toDecomp5.Private := by
  intro x ch c
  have h := congrArg (PMF.map fun a => (a, fun _ : Fin (D.K + 1) => (), ())) (hP x c)
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h

/-- The binomial tail: the probability of at least `τ` successes among `T` independent
trials of success probability `p`. -/
noncomputable def binTail (T : ℕ) (p : ℝ≥0∞) (τ : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.Icc τ T, (T.choose i : ℝ≥0∞) * p ^ i * (1 - p) ^ (T - i)

section Binomial

variable {C : Type} [Fintype C] [Nonempty C]

/-- The binomial tail vanishes above the number of trials. -/
theorem binTail_eq_zero {T τ : ℕ} (p : ℝ≥0∞) (h : T < τ) : binTail T p τ = 0 := by
  simp [binTail, Finset.Icc_eq_empty_of_lt h]

/-- The binomial tail at `0` is `1` for a success probability `p ≤ 1`. -/
theorem binTail_zero {p : ℝ≥0∞} (hp : p ≤ 1) (T : ℕ) : binTail T p 0 = 1 := by
  have h := (add_pow p (1 - p) T).symm
  rw [add_tsub_cancel_of_le hp, one_pow] at h
  rw [← h, binTail]
  have hr : Finset.Icc 0 T = Finset.range (T + 1) := by ext i; simp
  rw [hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The binomial tail is antitone in the threshold. -/
theorem binTail_succ_le (T σ : ℕ) (p : ℝ≥0∞) : binTail T p (σ + 1) ≤ binTail T p σ := 
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.le_succ σ))

/-- The binomial tail for `p ≥ 1` and a threshold at most the number of trials is at
least `1`. -/
theorem one_le_binTail {T τ : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (h : τ ≤ T) : 1 ≤ binTail T p τ := by
  unfold binTail
  calc (1 : ℝ≥0∞) ≤ (T.choose T : ℝ≥0∞) * p ^ T * (1 - p) ^ (T - T) := by
        simp [one_le_pow₀ hp]
    _ ≤ _ := Finset.single_le_sum (f := fun i => (T.choose i : ℝ≥0∞) * p ^ i * (1 - p) ^ (T - i))
        (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)

/-- Pascal's rule for the binomial tail: the first trial succeeds with probability `p`. -/
theorem binTail_succ_succ (T σ : ℕ) (p : ℝ≥0∞) :
    binTail (T + 1) p (σ + 1) = p * binTail T p σ + (1 - p) * binTail T p (σ + 1) := by
  have key : ∀ k ∈ Finset.Icc σ T, ((T + 1).choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) *
      (1 - p) ^ (T + 1 - (k + 1)) = p * ((T.choose k : ℝ≥0∞) * p ^ k * (1 - p) ^ (T - k)) +
      (1 - p) * ((T.choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) * (1 - p) ^ (T - (k + 1))) := by
    intro k hk
    have hkT := (Finset.mem_Icc.mp hk).2
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    rcases hkT.lt_or_eq with h | rfl
    · obtain ⟨d, rfl⟩ : ∃ d, T = k + 1 + d := ⟨T - (k + 1), by omega⟩
      rw [show k + 1 + d - k = d + 1 by omega, show k + 1 + d - (k + 1) = d by omega]
      ring
    · simp [pow_succ, mul_comm]
  have hsh : ∀ g : ℕ → ℝ≥0∞, ∑ k ∈ Finset.Icc σ T, g (k + 1) =
      ∑ j ∈ Finset.Icc (σ + 1) (T + 1), g j := by
    intro g
    rw [← Finset.map_add_right_Icc σ T 1, Finset.sum_map]
    rfl
  unfold binTail
  rw [← hsh, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsh (fun j => (T.choose j : ℝ≥0∞) * p ^ j * (1 - p) ^ (T - j))]
  congr 2
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ T)) fun j hj hj' => ?_).symm
  have : j = T + 1 := by simp only [Finset.mem_Icc] at hj hj'; omega
  simp [this]

/-- A uniform vector of length `n + 1` is a uniform head and a uniform tail. -/
theorem uniform_pi_succ_apply (n : ℕ) (E : Set (Fin (n + 1) → C)) :
    (PMF.uniformFintype (Fin (n + 1) → C)).toOuterMeasure E =
      ∑' c, PMF.uniformFintype C c *
        (PMF.uniformFintype (Fin n → C)).toOuterMeasure {f | Fin.cons c f ∈ E} := by
  rw [← PMF.uniformFintype_map_equiv (Fin.consEquiv fun _ => C), PMF.toOuterMeasure_map_apply,
    PMF.uniform_prod_eq_bind, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun c => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

open Classical in
/-- **Binomial tail bound.** If each coordinate `f j` of a uniform vector lies in `S j` with
probability at most `p`, then at least `τ` coordinates do so with probability at most the
binomial tail `binTail T p τ`. -/
theorem uniform_count_le {p : ℝ≥0∞} (T : ℕ) (S : Fin T → Set C)
    (hS : ∀ j, (PMF.uniformFintype C).toOuterMeasure (S j) ≤ p) (τ : ℕ) :
    (PMF.uniformFintype (Fin T → C)).toOuterMeasure
        {f | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card} ≤ binTail T p τ := by
  by_cases hp : p ≤ 1
  · induction T generalizing τ with
    | zero =>
      rcases Nat.eq_zero_or_pos τ with rfl | hτ
      · rw [binTail_zero hp]
        exact toOuterMeasure_le_one _ _
      · have : {f : Fin 0 → C | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card} = ∅ := by
          ext f
          simp
          omega
        rw [this]
        simp
    | succ T ih =>
      rcases Nat.eq_zero_or_pos τ with rfl | hτ
      · rw [binTail_zero hp]
        exact toOuterMeasure_le_one _ _
      · obtain ⟨σ, rfl⟩ : ∃ σ, τ = σ + 1 := ⟨τ - 1, by omega⟩
        obtain ⟨d, hd⟩ : ∃ d, binTail T p σ = binTail T p (σ + 1) + d :=
          exists_add_of_le (binTail_succ_le T σ p)
        have hint : ∀ c : C, (PMF.uniformFintype (Fin T → C)).toOuterMeasure
            {f | Fin.cons c f ∈ {f : Fin (T + 1) → C |
              σ + 1 ≤ (Finset.univ.filter fun j => f j ∈ S j).card}} ≤
            binTail T p (σ + 1) + (S 0).indicator (fun _ => d) c := by
          intro c
          by_cases hc : c ∈ S 0
          · have hsub : {f : Fin T → C | Fin.cons c f ∈ {f : Fin (T + 1) → C |
                σ + 1 ≤ (Finset.univ.filter fun j => f j ∈ S j).card}} ⊆
                {f | σ ≤ (Finset.univ.filter fun j => f j ∈ S j.succ).card} := by
              intro f hf
              simp only [Set.mem_ofPred_eq, Fin.card_filter_univ_succ, Fin.cons_zero,
                Fin.cons_succ, hc, ite_true] at hf ⊢
              omega
            calc _ ≤ binTail T p σ :=
                  (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub)).trans
                    (ih (fun j => S j.succ) (fun j => hS j.succ) σ)
              _ = _ := by simp [Set.indicator_of_mem hc, hd]
          · have hsub : {f : Fin T → C | Fin.cons c f ∈ {f : Fin (T + 1) → C |
                σ + 1 ≤ (Finset.univ.filter fun j => f j ∈ S j).card}} ⊆
                {f | σ + 1 ≤ (Finset.univ.filter fun j => f j ∈ S j.succ).card} := by
              intro f hf
              simp only [Set.mem_ofPred_eq, Fin.card_filter_univ_succ, Fin.cons_zero,
                Fin.cons_succ, hc, ite_false] at hf ⊢
              omega
            calc _ ≤ binTail T p (σ + 1) :=
                  (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub)).trans
                    (ih (fun j => S j.succ) (fun j => hS j.succ) (σ + 1))
              _ ≤ _ := by simp [Set.indicator_of_notMem hc]
        have hsum : ∑' c, PMF.uniformFintype C c * (binTail T p (σ + 1) +
            (S 0).indicator (fun _ => d) c) =
            binTail T p (σ + 1) + d * (PMF.uniformFintype C).toOuterMeasure (S 0) := by
          simp only [mul_add]
          rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply,
            ← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun c => ?_
          by_cases hc : c ∈ S 0 <;> simp [Set.indicator, hc, mul_comm]
        rw [uniform_pi_succ_apply, binTail_succ_succ, hd]
        calc _ ≤ ∑' c, PMF.uniformFintype C c * (binTail T p (σ + 1) +
              (S 0).indicator (fun _ => d) c) := by
              gcongr with c
              exact hint c
          _ = binTail T p (σ + 1) + d * (PMF.uniformFintype C).toOuterMeasure (S 0) := hsum
          _ ≤ binTail T p (σ + 1) + d * p := by gcongr; exact hS 0
          _ = _ := by
              have h1 : p * (binTail T p (σ + 1) + d) + (1 - p) * binTail T p (σ + 1) =
                  (p + (1 - p)) * binTail T p (σ + 1) + p * d := by ring
              rw [h1, add_tsub_cancel_of_le hp, one_mul, mul_comm]
  · by_cases hτ : τ ≤ T
    · exact (toOuterMeasure_le_one _ _).trans (one_le_binTail (not_le.mp hp).le hτ)
    · have : {f : Fin T → C | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card} = ∅ := by
        ext f
        have := Finset.card_filter_le (Finset.univ : Finset (Fin T)) fun j => f j ∈ S j
        simp only [Finset.card_univ, Fintype.card_fin] at this
        simp
        omega
      rw [this]
      simp

end Binomial

/-- A uniform vector in `Fin T → Fin (K + 1)` lies in a box with the product of the
proportions of its sides. -/
theorem uniform_box_eq (T K : ℕ) (S : Fin T → Finset (Fin (K + 1))) :
    (PMF.uniformFintype (Fin T → Fin (K + 1))).toOuterMeasure {f | ∀ j, f j ∈ S j} =
      ∏ j, ((S j).card : ℝ≥0∞) / ((K : ℝ≥0∞) + 1) := by
  classical
  rw [PMF.toOuterMeasure_uniformFintype_apply]
  have hcard : Fintype.card {f : Fin T → Fin (K + 1) | ∀ j, f j ∈ S j} = ∏ j, (S j).card := by
    rw [← Fintype.card_piFinset]
    rw [← Set.toFinset_card]
    congr 1
    ext f
    simp [Fintype.mem_piFinset]
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.inv_pow]

/-- The classes of the oracle points: commitments, first and second challenge. -/
inductive Cls5 : Type
  | com
  | h1
  | h2
  deriving DecidableEq

/-- `Cls5` is finite, with the three classes `com`, `h1` and `h2` as its elements. -/
instance : Fintype Cls5 := ⟨{.com, .h1, .h2}, fun c => by cases c <;> simp⟩

/-! ## Parameters and the protocol -/

/-- The parameters of the five-round MPC-in-the-head signature: a decomposition, the number
of repetitions, the salts of the signatures, the digests, and the grinding counter (the number
of counter values and the acceptance test of the hidden parties). -/
structure Params5 : Type 1 where
  /-- The decomposition. -/
  D : Decomp5
  /-- The number of parallel repetitions. -/
  T : ℕ
  /-- Salts: one per signature, read by every commitment point of the signature. -/
  Salt : Type
  /-- Commitment digests. -/
  Dig : Type
  [finSalt : Fintype Salt]
  [neSalt : Nonempty Salt]
  [decSalt : DecidableEq Salt]
  [finDig : Fintype Dig]
  [neDig : Nonempty Dig]
  [decDig : DecidableEq Dig]
  /-- The number of counter values: the second challenge has one entry per counter value. -/
  nCtr : ℕ := 1
  /-- The acceptance test of the hidden parties of a second challenge; the signer answers at the
  first counter value whose hidden parties pass it. -/
  acc : (Fin T → Fin (D.K + 1)) → Bool := fun _ => true

attribute [instance] Params5.finSalt Params5.neSalt Params5.decSalt Params5.finDig
  Params5.neDig Params5.decDig

namespace Params5

variable (P : Params5) (M : Type) [DecidableEq M]

/-- Oracle values: a digest, the MPC challenges and the hidden parties. -/
abbrev Ch := P.Dig × (Fin P.T → P.D.Chal) × (Fin P.T → Fin (P.D.K + 1))

/-- Commitment points: repetition, party, salt and view. -/
abbrev CKey := Fin P.T × Fin (P.D.K + 1) × P.Salt × P.D.View

/-- First challenge points: statement, message, commitment digests and auxiliary values. -/
abbrev H1Key := P.D.Y × M × (Fin P.T → Fin (P.D.K + 1) → P.Dig) × (Fin P.T → P.D.Aux)

/-- Second challenge points: the first challenge point, the MPC challenges, the
messages of all parties and the counter value. -/
abbrev H2Key :=
  P.H1Key M × (Fin P.T → P.D.Chal) × (Fin P.T → Fin (P.D.K + 1) → P.D.Msg) × ℕ

/-- Oracle points. -/
abbrev Key := P.CKey ⊕ (P.H1Key M ⊕ P.H2Key M)

/-- The salts and views of the opened parties of the hidden party `c` for the salt `s` of the
signature and the encoded opening `o`. -/
def opView (c : Fin (P.D.K + 1)) (s : P.Salt) (o : P.D.OpenEnc) : Fin P.D.K → P.Salt × P.D.View :=
  fun i => (s, P.D.openDec c o i)

/-- Signatures: the hidden parties, per repetition the encoded opening, the digest of the
hidden commitment, the messages of all parties and the auxiliary value, the counter and the
salt. -/
abbrev Sig := (Fin P.T → Fin (P.D.K + 1)) ×
  (Fin P.T → P.D.OpenEnc × P.Dig × (Fin (P.D.K + 1) → P.D.Msg) × P.D.Aux) × Fin P.nCtr × P.Salt

/-- Signing randomness: tapes and the salt. -/
abbrev Rand := (Fin P.T → P.D.Tape) × P.Salt

/-- Simulator randomness: simulator tapes and the salt. -/
abbrev SimRand := (Fin P.T → P.D.SimTape) × P.Salt

/-- The entries of an attempt: the commitments, the first challenge and one second challenge
per counter value. -/
abbrev nEnt : ℕ := P.T * (P.D.K + 1) + 1 + P.nCtr

/-- The oracle values of an attempt. -/
abbrev Vals := Fin P.nEnt → P.Ch

/-- The views of a decomposition have decidable equality. -/
instance : DecidableEq P.D.View := P.D.decView
/-- The statements of a decomposition have decidable equality. -/
instance : DecidableEq P.D.Y := P.D.decY
/-- The MPC challenges of a decomposition have decidable equality. -/
instance : DecidableEq P.D.Chal := P.D.decChal
/-- The broadcast messages of a decomposition have decidable equality. -/
instance : DecidableEq P.D.Msg := P.D.decMsg
/-- The auxiliary values of a decomposition have decidable equality. -/
instance : DecidableEq P.D.Aux := P.D.decAux

/-- The first challenge points have decidable equality. -/
instance : DecidableEq (P.H1Key M) :=
  @instDecidableEqProd _ _ P.D.decY (@instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance inferInstance))

/-- The second challenge points have decidable equality. -/
instance : DecidableEq (P.H2Key M) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance inferInstance))

/-- The random-oracle points have decidable equality. -/
instance : DecidableEq (P.Key M) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)

/-- A fixed view. -/
noncomputable def dView : P.D.View :=
  P.D.views (Classical.arbitrary _) (Classical.arbitrary _) 0

/-- The repetition and party of a commitment entry. -/
def com (i : Fin P.nEnt) : Option (Fin P.T × Fin (P.D.K + 1)) :=
  if h : i.val < P.T * (P.D.K + 1) then some (finProdFinEquiv.symm ⟨i.val, h⟩) else none

/-- The entry of the commitment of the party `p` of repetition `j`. -/
def cIdx (j : Fin P.T) (p : Fin (P.D.K + 1)) : Fin P.nEnt :=
  ⟨(finProdFinEquiv (j, p)).val, by have := (finProdFinEquiv (j, p)).isLt; unfold nEnt; omega⟩

/-- The entry of the first challenge. -/
def i1 : Fin P.nEnt := ⟨P.T * (P.D.K + 1), by unfold nEnt; omega⟩

/-- The entry of the second challenge at the counter value `k`. -/
def c2Idx (k : Fin P.nCtr) : Fin P.nEnt :=
  ⟨P.T * (P.D.K + 1) + 1 + k.val, by have := k.isLt; unfold nEnt; omega⟩

/-- The counter value of an entry after the first challenge. -/
def ctrOf (i : Fin P.nEnt) : ℕ := i.val - (P.T * (P.D.K + 1) + 1)

/-- The commitment digests of the values. -/
def digMat (v : P.Vals) : Fin P.T → Fin (P.D.K + 1) → P.Dig := fun j p => (v (P.cIdx j p)).1

/-- The MPC challenges of the values. -/
def chalOf (v : P.Vals) : Fin P.T → P.D.Chal := (v P.i1).2.1

/-- The hidden parties of the second challenge at the counter value `k`. -/
def hidAt (v : P.Vals) (k : Fin P.nCtr) : Fin P.T → Fin (P.D.K + 1) := (v (P.c2Idx k)).2.2

/-- The counter value of the signer: the first one whose hidden parties pass `acc`. -/
def selOf (v : P.Vals) : Option (Fin P.nCtr) :=
  (List.finRange P.nCtr).find? fun k => P.acc (P.hidAt v k)

/-- The hidden parties of the values: those at the counter value of the signer, and the
party `0` when no counter value passes. -/
def hidOf (v : P.Vals) : Fin P.T → Fin (P.D.K + 1) :=
  match P.selOf v with
  | some k => P.hidAt v k
  | none => fun _ => 0

/-- The point of entry `i` for the salts and views `vf`, the messages `mf` and the
auxiliary values `af`. -/
def keyOf (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (af : Fin P.T → P.D.Aux)
    (v : P.Vals) (i : Fin P.nEnt) : P.Key M :=
  match P.com i with
  | some (j, p) => .inl (j, p, (vf j p).1, (vf j p).2)
  | none => if i = P.i1 then .inr (.inl (y, m, P.digMat v, af))
      else .inr (.inr ((y, m, P.digMat v, af), P.chalOf v, mf (P.chalOf v), P.ctrOf i))

omit [DecidableEq M] in
/-- The commitment entry at index `cIdx j p` is the pair `(j, p)`. -/
theorem com_cIdx (j : Fin P.T) (p : Fin (P.D.K + 1)) : P.com (P.cIdx j p) = some (j, p) := by
  have h := (finProdFinEquiv (j, p)).isLt
  unfold com cIdx
  simp only [h, ↓reduceDIte]
  exact congrArg some (finProdFinEquiv.symm_apply_apply (j, p))

omit [DecidableEq M] in
/-- A commitment entry equal to `(j, p)` has the index `cIdx j p`. -/
theorem com_eq_some {i : Fin P.nEnt} {j : Fin P.T} {p : Fin (P.D.K + 1)}
    (h : P.com i = some (j, p)) : i = P.cIdx j p := by
  grind [com, cIdx]

omit [DecidableEq M] in
/-- An index that is not a commitment entry is at least `T * (K + 1)`. -/
theorem com_none_ge {i : Fin P.nEnt} (h : P.com i = none) :
    P.T * (P.D.K + 1) ≤ i.val := by
  grind [com]

omit [DecidableEq M] in
/-- Every commitment index precedes the first challenge index. -/
theorem cIdx_lt_i1 (j : Fin P.T) (p : Fin (P.D.K + 1)) : P.cIdx j p < P.i1 := by
  have h := (finProdFinEquiv (j, p)).isLt
  simp only [cIdx, i1, Fin.lt_def]
  exact h

omit [DecidableEq M] in
/-- An index that is neither a commitment entry nor the first challenge index follows the
first challenge index. -/
theorem i1_lt_of_ne {i : Fin P.nEnt} (h : P.com i = none) (h1 : i ≠ P.i1) :
    P.i1 < i := by
  grind [com_none_ge, i1, Fin.lt_def, Fin.ext_iff]

omit [DecidableEq M] in
/-- The point of an entry reads only the values of the entries before it. -/
theorem keyOf_causal (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (af : Fin P.T → P.D.Aux)
    (v v' : P.Vals) (i : Fin P.nEnt) (h : ∀ j, j < i → v j = v' j) :
    P.keyOf M y m vf mf af v i = P.keyOf M y m vf mf af v' i := by
  unfold keyOf
  split
  · rfl
  · rename_i hc
    have hdig : i ≥ P.i1 → P.digMat v = P.digMat v' := fun hi =>
      funext fun j => funext fun p => by
        simp only [digMat]; rw [h _ (lt_of_lt_of_le (P.cIdx_lt_i1 j p) hi)]
    by_cases h1 : i = P.i1
    · subst h1
      simp [hdig le_rfl]
    · have hi := P.i1_lt_of_ne hc h1
      have hdg := hdig hi.le
      have hch : P.chalOf v = P.chalOf v' := by simp [chalOf, h _ hi]
      simp [h1, hdg, hch]

omit [DecidableEq M] in
/-- The entries of an attempt are at distinct points. -/
theorem keyOf_inj (y : P.D.Y) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (af : Fin P.T → P.D.Aux)
    (v : P.Vals) (i i' : Fin P.nEnt)
    (h : P.keyOf M y m vf mf af v i = P.keyOf M y m vf mf af v i') : i = i' := by
  unfold keyOf at h
  rcases hc : P.com i with _ | ⟨j, p⟩ <;> rcases hc' : P.com i' with _ | ⟨j', p'⟩ <;>
    simp only [hc, hc'] at h
  · by_cases h1 : i = P.i1 <;> by_cases h2 : i' = P.i1
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at h
      exact absurd h (by simp)
    · simp only [h1, h2, ↓reduceIte] at h
      exact absurd h (by simp)
    · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
      apply Fin.ext
      have := P.com_none_ge hc
      have := P.com_none_ge hc'
      have : i.val ≠ P.T * (P.D.K + 1) := fun e => h1 (Fin.ext e)
      have : i'.val ≠ P.T * (P.D.K + 1) := fun e => h2 (Fin.ext e)
      have := h.2.2.2
      unfold ctrOf at this
      omega
  · split_ifs at h
  · split_ifs at h
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    rw [P.com_eq_some hc, P.com_eq_some hc', h.1, h.2.1]

/-- Entry `i` is public: when some counter value passes, every entry except the commitments
of the hidden parties; when none passes, no entry. -/
def pubOf (v : P.Vals) (i : Fin P.nEnt) : Bool :=
  (P.selOf v).isSome &&
    match P.com i with
    | some (j, p) => decide (p ≠ P.hidOf v j)
    | none => true

/-- The signature at the counter value `k` for the values, the salt `s`, the messages `mf`,
the encoded openings `oe` and the auxiliary values `af`. -/
def sigOf (v : P.Vals) (s : P.Salt)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (af : Fin P.T → P.D.Aux) (k : Fin P.nCtr) : P.Sig :=
  (P.hidOf v, fun j => (oe (P.chalOf v) j (P.hidOf v j),
    P.digMat v j (P.hidOf v j), mf (P.chalOf v) j, af j), k, s)

/-- The honest salts and views: the salt of the signature and the views from the tapes. -/
def vfR (w : P.D.X) (r : P.Rand) : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View :=
  fun j p => (r.2, P.D.views w (r.1 j) p)

/-- The honest auxiliary values. -/
def afR (w : P.D.X) (r : P.Rand) : Fin P.T → P.D.Aux := fun j => P.D.aux w (r.1 j)

/-- The honest messages at the MPC challenges. -/
def mfR (w : P.D.X) (r : P.Rand) (chs : Fin P.T → P.D.Chal) :
    Fin P.T → Fin (P.D.K + 1) → P.D.Msg := fun j => P.D.msgs w (r.1 j) (chs j)

/-- The honest encoded openings. -/
def oeR (w : P.D.X) (r : P.Rand) (_chs : Fin P.T → P.D.Chal) :
    Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc := fun j c => P.D.openEnc w (r.1 j) c

/-- The simulated salts and views for the MPC challenges `chs` and the hidden parties `c`. -/
noncomputable def vfS (y : P.D.Y) (chs : Fin P.T → P.D.Chal) (c : Fin P.T → Fin (P.D.K + 1))
    (s : P.SimRand) : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View :=
  fun j p => (s.2, Fin.insertNth (α := fun _ => P.D.View) (c j) P.dView
    (P.D.sim y (chs j) (c j) (s.1 j)).1 p)

/-- The simulated messages for the hidden parties `c` at the MPC challenges. -/
def mfS (y : P.D.Y) (c : Fin P.T → Fin (P.D.K + 1)) (s : P.SimRand)
    (chs : Fin P.T → P.D.Chal) : Fin P.T → Fin (P.D.K + 1) → P.D.Msg :=
  fun j => (P.D.sim y (chs j) (c j) (s.1 j)).2.1

/-- The simulated auxiliary values for the MPC challenges `chs` and the hidden parties `c`. -/
def afS (y : P.D.Y) (chs : Fin P.T → P.D.Chal) (c : Fin P.T → Fin (P.D.K + 1)) (s : P.SimRand) :
    Fin P.T → P.D.Aux :=
  fun j => (P.D.sim y (chs j) (c j) (s.1 j)).2.2

/-- The simulated encoded openings at the MPC challenges. -/
def oeS (y : P.D.Y) (s : P.SimRand) (chs : Fin P.T → P.D.Chal) :
    Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc := fun j c => P.D.simOpenEnc y (chs j) c (s.1 j)

/-- The position of the opened commitment `(j, i)` among the values the verifier reads. -/
def oIdx (j : Fin P.T) (i : Fin P.D.K) : ℕ := (finProdFinEquiv (j, i)).val

/-- The digests of the commitments that the verifier reads for the signature `σ`. -/
def vmat (σ : P.Sig) (vs : List P.Ch) : Fin P.T → Fin (P.D.K + 1) → P.Dig := fun j =>
  Fin.insertNth (α := fun _ => P.Dig) (σ.1 j) (σ.2.1 j).2.1
    (fun i => ((vs[P.oIdx j i]?).map Prod.fst).getD (σ.2.1 j).2.1)

/-- The auxiliary values of the signature `σ`. -/
def saux (σ : P.Sig) : Fin P.T → P.D.Aux := fun j => (σ.2.1 j).2.2.2

/-- The MPC challenges that the verifier reads at the first challenge point. -/
noncomputable def vchal (vs : List P.Ch) : Fin P.T → P.D.Chal :=
  ((vs[P.T * P.D.K]?).map fun c => c.2.1).getD fun _ => Classical.arbitrary _

/-- The next point the verifier reads after the values `vs`: the commitments of the opened
parties, the first challenge point, and the second challenge point at the MPC challenges
read, at the counter value of the signature. -/
noncomputable def vkey (y : P.D.Y) (m : M) (σ : P.Sig) (vs : List P.Ch) : P.Key M :=
  if h : vs.length < P.T * P.D.K then
    .inl ((finProdFinEquiv.symm ⟨vs.length, h⟩).1,
      (σ.1 (finProdFinEquiv.symm ⟨vs.length, h⟩).1).succAbove
        (finProdFinEquiv.symm ⟨vs.length, h⟩).2,
      (P.opView (σ.1 (finProdFinEquiv.symm ⟨vs.length, h⟩).1) σ.2.2.2
        (σ.2.1 (finProdFinEquiv.symm ⟨vs.length, h⟩).1).1
        (finProdFinEquiv.symm ⟨vs.length, h⟩).2).1,
      (P.opView (σ.1 (finProdFinEquiv.symm ⟨vs.length, h⟩).1) σ.2.2.2
        (σ.2.1 (finProdFinEquiv.symm ⟨vs.length, h⟩).1).1
        (finProdFinEquiv.symm ⟨vs.length, h⟩).2).2)
  else if vs.length = P.T * P.D.K then .inr (.inl (y, m, P.vmat σ vs, P.saux σ))
  else .inr (.inr ((y, m, P.vmat σ vs, P.saux σ), P.vchal vs, fun j => (σ.2.1 j).2.2.1,
    σ.2.2.1.val))

/-- The verifier on the values read: the second challenge value carries the hidden parties
of the signature, which pass `acc`, and the opened views and the messages of every repetition
pass the test at the auxiliary value of the signature and the MPC challenge read. -/
noncomputable def verify (y : P.D.Y) (σ : P.Sig) (vs : List P.Ch) : Bool :=
  (match vs[P.T * P.D.K + 1]? with
    | some c => decide (c.2.2 = σ.1)
    | none => false) &&
    P.acc σ.1 &&
    decide (∀ j, P.D.check y (P.saux σ j) (P.vchal vs j) (σ.1 j)
      (fun i => (P.opView (σ.1 j) σ.2.2.2 (σ.2.1 j).1 i).2) (σ.2.1 j).2.2.1 = true)

/-- **The Fiat–Shamir protocol of the five-round MPC-in-the-head proof.** An attempt has
the `T(K + 1)` commitment entries, the first challenge entry and one second challenge entry per
counter value, all programmed. The signer answers at the first counter value whose hidden
parties pass `acc`, and nothing when none passes; the simulator answers at the same counter
value. -/
@[reducible] noncomputable def protocol : Protocol where
  Stmt := P.D.Y
  Wit := P.D.X
  Msg := M
  Key := P.Key M
  Ch := P.Ch
  Sig := P.Sig
  Rand := P.Rand
  SimRand := P.SimRand
  gen := P.D.gen.map fun x => (P.D.F x, x)
  μ := P.nEnt
  key x w m r v i := P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) v i
  key_causal x w m r v v' i h := P.keyOf_causal M x m _ _ _ v v' i h
  key_inj x w m r v i i' h := P.keyOf_inj M x m _ _ _ v i i' h
  pub _ _ _ _ v i := P.pubOf v i
  sign _ w _ r v := (P.selOf v).map (P.sigOf v r.2 (P.mfR w r) (P.oeR w r) (P.afR w r))
  simulate y m v s :=
    (((List.finRange P.nEnt).filter (P.pubOf v)).map fun i =>
        (P.keyOf M y m (P.vfS y (P.chalOf v) (P.hidOf v) s) (P.mfS y (P.hidOf v) s)
          (P.afS y (P.chalOf v) (P.hidOf v) s) v i, v i),
      (P.selOf v).map (P.sigOf v s.2 (P.mfS y (P.hidOf v) s)
        (P.oeS y s) (P.afS y (P.chalOf v) (P.hidOf v) s)))
  V := P.T * P.D.K + 2
  vkey := P.vkey M
  verify y _ σ vs := P.verify y σ vs

/-- The class of an oracle point. -/
def clsOf : P.Key M → Cls5
  | .inl _ => .com
  | .inr (.inl _) => .h1
  | .inr (.inr _) => .h2

/-- The key classes: commitment points, first and second challenge points. -/
noncomputable def classes : (P.protocol M).Classes where
  ι := Cls5
  cls := P.clsOf M
  ecls i := if (P.com i).isSome then .com else if i = P.i1 then .h1 else .h2
  key_cls x w m r v i := by
    change P.clsOf M (P.keyOf M x m _ _ _ v i) = _
    unfold keyOf
    split <;> rename_i hc
    · simp [clsOf, hc]
    · split_ifs <;> simp_all [clsOf]
  vcls j := if j.val < P.T * P.D.K then .com else if j.val = P.T * P.D.K then .h1 else .h2
  vkey_cls x m σ vs h := by
    change P.clsOf M (P.vkey M x m σ vs) = _
    unfold vkey clsOf
    split_ifs <;> simp

/-! ## Tables, bad answers and their bounds -/

/-- The visible entries of the tables. -/
def ents (t : (P.protocol M).Tables) : List (P.Key M × P.Ch) := t.hash ++ t.prog

/-- The digests of a matrix of commitment digests. -/
def matDigs (C : Fin P.T → Fin (P.D.K + 1) → P.Dig) : List P.Dig :=
  List.ofFn fun q : Fin (P.T * (P.D.K + 1)) =>
    C (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-- The digests carried by an entry: the digest of a commitment entry, and the digests in
the point of a challenge entry. -/
def entDigs : P.Key M × P.Ch → List P.Dig
  | (.inl _, c) => [c.1]
  | (.inr (.inl (_, _, C, _)), _) => P.matDigs C
  | (.inr (.inr ((_, _, C, _), _, _, _)), _) => P.matDigs C

/-- The digests carried by the visible entries of the tables. -/
def digs (t : (P.protocol M).Tables) : List P.Dig := (P.ents M t).flatMap (P.entDigs M)

/-- The view `v` of the party `p` of repetition `j` has a visible commitment entry with
digest `d`. -/
def InPre (t : (P.protocol M).Tables) (j : Fin P.T) (p : Fin (P.D.K + 1)) (d : P.Dig)
    (v : P.D.View) : Prop :=
  ∃ s c, (Sum.inl (j, p, s, v), c) ∈ P.ents M t ∧ c.1 = d

/-- The visible commitment entries with equal repetition, party and digest have equal
views. -/
def Uniq (t : (P.protocol M).Tables) : Prop :=
  ∀ j p d v v', P.InPre M t j p d v → P.InPre M t j p d v' → v = v'

/-- Some repetition of the digests `C` has committed views of all parties that reconstruct
a preimage of `y` at the auxiliary value `A j`. -/
def Ext (t : (P.protocol M).Tables) (y : P.D.Y) (C : Fin P.T → Fin (P.D.K + 1) → P.Dig)
    (A : Fin P.T → P.D.Aux) : Prop :=
  ∃ j v, (∀ p, P.InPre M t j p (C j p) (v p)) ∧ P.D.F (P.D.recon y (A j) v) = y

/-- Repetition `j` of the digests `C` has committed views of all parties that pass at the
auxiliary value `u` and the MPC challenge `ch`. -/
def FPAt (t : (P.protocol M).Tables) (y : P.D.Y) (C : Fin P.T → Fin (P.D.K + 1) → P.Dig)
    (j : Fin P.T) (u : P.D.Aux) (ch : P.D.Chal) : Prop :=
  ∃ v, (∀ p, P.InPre M t j p (C j p) (v p)) ∧ P.D.Pass y u ch v

open Classical in
/-- The number of repetitions whose committed views pass at the auxiliary values `A` and the
MPC challenges `chs`. -/
noncomputable def fpCount (t : (P.protocol M).Tables) (y : P.D.Y)
    (C : Fin P.T → Fin (P.D.K + 1) → P.Dig) (A : Fin P.T → P.D.Aux)
    (chs : Fin P.T → P.D.Chal) : ℕ :=
  (Finset.univ.filter fun j => P.FPAt M t y C j (A j) (chs j)).card

/-- The hidden party `c` of repetition `j` can be answered from the visible commitment
entries at the auxiliary value `u` and the MPC challenge `ch` with the messages `ms`. -/
def Good (t : (P.protocol M).Tables) (y : P.D.Y) (C : Fin P.T → Fin (P.D.K + 1) → P.Dig)
    (j : Fin P.T) (u : P.D.Aux) (ch : P.D.Chal) (c : Fin (P.D.K + 1))
    (ms : Fin (P.D.K + 1) → P.D.Msg) : Prop :=
  ∃ a : Fin P.D.K → P.D.View,
    (∀ i, P.InPre M t j (c.succAbove i) (C j (c.succAbove i)) (a i)) ∧
      P.D.check y u ch c a ms = true

open Classical in
/-- The bad answers for the threshold `τ`, on tables with unique commitment views and
without committed views that reconstruct a preimage: a commitment digest that is a digest of
a visible entry; MPC challenges with at least `τ` passing repetitions; hidden parties that
can all be answered at MPC challenges with fewer than `τ` passing repetitions. -/
noncomputable def Bad (τ : ℕ) (_x : P.D.Y) (t : (P.protocol M).Tables) :
    P.Key M → P.Ch → Bool
  | .inl _, c => decide (c.1 ∈ P.digs M t)
  | .inr (.inl (y, _, C, A)), c =>
    decide (P.Uniq M t ∧ ¬ P.Ext M t y C A ∧ τ ≤ P.fpCount M t y C A c.2.1)
  | .inr (.inr ((y, _, C, A), chs, ms, _)), c =>
    decide (P.Uniq M t ∧ ¬ P.Ext M t y C A ∧ P.fpCount M t y C A chs < τ ∧
      ∀ j, P.Good M t y C j (A j) (chs j) (c.2.2 j) (ms j))

/-- The bad-answer bounds: `(T(K + 1) + 1)·N/|Dig|` for a commitment digest, the binomial
tail at `τ` for the MPC challenges and `(a/(K + 1))^(T + 1 - τ)` for the hidden parties. -/
noncomputable def epsCls (p : ℝ≥0∞) (a τ N : ℕ) : Cls5 → ℝ≥0∞
  | .com => (((P.T * (P.D.K + 1) + 1) * N : ℕ) : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹
  | .h1 => binTail P.T p τ
  | .h2 => ((a : ℝ≥0∞) / ((P.D.K : ℝ≥0∞) + 1)) ^ (P.T + 1 - τ)

/-- The bound of the programmed entries of one simulated attempt. -/
noncomputable def simEps (p : ℝ≥0∞) (a τ N : ℕ) : ℝ≥0∞ :=
  ((P.T * (P.D.K + 1) : ℕ) : ℝ≥0∞) * P.epsCls p a τ N .com + P.epsCls p a τ N .h1 +
    P.epsCls p a τ N .h2

/-- The class-wise key bound: `T(K + 1)·(2/|Salt| + betaView)` for the commitment points and
`1/|Dig|` for each challenge point. -/
noncomputable def gammaCls : Cls5 → ℝ≥0∞
  | .com => ((P.T * (P.D.K + 1) : ℕ) : ℝ≥0∞) *
      (2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + P.D.betaView)
  | .h1 => (Fintype.card P.Dig : ℝ≥0∞)⁻¹
  | .h2 => (P.nCtr : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹

omit [DecidableEq M] in
/-- The commitment digests recorded in one table entry number at most `T * (K + 1) + 1`. -/
theorem length_entDigs_le (e : P.Key M × P.Ch) :
    (P.entDigs M e).length ≤ P.T * (P.D.K + 1) + 1 := by
  rcases e with ⟨k | ⟨y, m', C⟩ | ⟨y, C⟩, c⟩ <;> simp [entDigs, matDigs]

/-- The commitment digests recorded in the tables number at most `(T * (K + 1) + 1)` times the
table size. -/
theorem length_digs_le (t : (P.protocol M).Tables) :
    (P.digs M t).length ≤ (P.T * (P.D.K + 1) + 1) * t.size := by
  unfold digs
  rw [List.length_flatMap]
  calc ((P.ents M t).map fun e => (P.entDigs M e).length).sum
      ≤ ((P.ents M t).map fun _ => P.T * (P.D.K + 1) + 1).sum :=
        List.sum_le_sum fun e _ => P.length_entDigs_le M e
    _ = (P.ents M t).length * (P.T * (P.D.K + 1) + 1) := by simp
    _ ≤ (P.T * (P.D.K + 1) + 1) * t.size := by
        rw [mul_comm]
        gcongr
        simp [ents, Protocol.Tables.size]
        omega

/-- A uniform challenge value has a first component among the recorded digests with
probability at most the number of digests divided by the digest space size. -/
theorem digs_mem_le (t : (P.protocol M).Tables) {N : ℕ} (ht : t.size ≤ N) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | decide (c.1 ∈ P.digs M t) = true} ≤
      (((P.T * (P.D.K + 1) + 1) * N : ℕ) : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
  have hset : {c : P.Ch | decide (c.1 ∈ P.digs M t) = true} =
      {c : P.Ch | c.1 ∈ {d | d ∈ P.digs M t}} := by
    ext c; simp
  rw [hset, uniform_prod_fst_apply]
  refine (uniform_mem_list_le _).trans ?_
  gcongr
  exact (P.length_digs_le M t).trans (Nat.mul_le_mul_left _ ht)

/-- Hop 4a (port of `Params.bad_inl_le`): a fresh commitment digest is a visible digest
with probability at most `(T(K + 1) + 1)·N/|Dig|`. -/
theorem bad_com_le (p : ℝ≥0∞) (a τ : ℕ) (x : P.D.Y) (t : (P.protocol M).Tables) {N : ℕ}
    (ht : t.size ≤ N) (k : P.CKey) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | P.Bad M τ x t (.inl k) c = true} ≤
      P.epsCls p a τ N .com :=
  P.digs_mem_le M t ht

/-- Hop 4b: uniform MPC challenges have at least `τ` passing repetitions with probability
at most the binomial tail, for false-positive rate `p`. -/
theorem bad_h1_le {p : ℝ≥0∞} (hS : P.D.FalsePos p) (τ : ℕ) (x : P.D.Y)
    (t : (P.protocol M).Tables) (k : P.H1Key M) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | P.Bad M τ x t (.inr (.inl k)) c = true} ≤
      binTail P.T p τ := by
  classical
  rcases k with ⟨y, m', C, A⟩
  by_cases h : P.Uniq M t ∧ ¬ P.Ext M t y C A
  · let S : Fin P.T → Set P.D.Chal := fun j => {ch | P.FPAt M t y C j (A j) ch}
    have hSj : ∀ j, (PMF.uniformFintype P.D.Chal).toOuterMeasure (S j) ≤ p := by
      intro j
      by_cases hex : ∃ v : Fin (P.D.K + 1) → P.D.View, ∀ q, P.InPre M t j q (C j q) (v q)
      · obtain ⟨v0, hv0⟩ := hex
        have hne : P.D.F (P.D.recon y (A j) v0) ≠ y := fun hF => h.2 ⟨j, v0, hv0, hF⟩
        have hsub : S j ⊆ {ch | P.D.Pass y (A j) ch v0} := by
          rintro ch ⟨v, hv, hpass⟩
          have : v = v0 := funext fun q => h.1 j q _ _ _ (hv q) (hv0 q)
          subst this
          exact hpass
        exact (MeasureTheory.measure_mono hsub).trans (hS y (A j) v0 hne)
      · have : S j = ∅ := by
          ext ch
          simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨v, hv, _⟩ => hex ⟨v, hv⟩
        rw [this, MeasureTheory.measure_empty]
        exact zero_le
    calc _ ≤ (PMF.uniformFintype P.Ch).toOuterMeasure
          {c | c.2.1 ∈ {f | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card}} := by
          refine MeasureTheory.measure_mono fun c hc => ?_
          simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq] at hc
          exact hc.2.2
      _ = (PMF.uniformFintype (Fin P.T → P.D.Chal)).toOuterMeasure
          {f | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card} :=
        (PMF.uniform_prod_snd_apply (A := P.Dig)
          (B := (Fin P.T → P.D.Chal) × (Fin P.T → Fin (P.D.K + 1)))
          {q | q.1 ∈ {f | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card}}).trans
          (uniform_prod_fst_apply (A := Fin P.T → P.D.Chal) (B := Fin P.T → Fin (P.D.K + 1))
            {f | τ ≤ (Finset.univ.filter fun j => f j ∈ S j).card})
      _ ≤ _ := uniform_count_le P.T S hSj τ
  · have : {c : P.Ch | P.Bad M τ x t (.inr (.inl (y, m', C, A))) c = true} = ∅ := by
      ext c
      simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
    rw [this, MeasureTheory.measure_empty]
    exact zero_le

/-- Hop 4c (extends `Params.bad_inr_le`): with fewer than `τ` passing repetitions, uniform
hidden parties can all be answered with probability at most `(a/(K + 1))^(T + 1 - τ)`. -/
theorem bad_h2_le {a : ℕ} (hS : P.D.Thresh a) (_hK : 0 < P.D.K) (ha : 0 < a) {τ : ℕ}
    (_hτ : 0 < τ) (hτT : τ ≤ P.T) (x : P.D.Y) (t : (P.protocol M).Tables) (k : P.H2Key M) :
    (PMF.uniformFintype P.Ch).toOuterMeasure {c | P.Bad M τ x t (.inr (.inr k)) c = true} ≤
      ((a : ℝ≥0∞) / ((P.D.K : ℝ≥0∞) + 1)) ^ (P.T + 1 - τ) := by
  classical
  rcases k with ⟨⟨y, m', C, A⟩, chs, ms, n⟩
  by_cases h : P.Uniq M t ∧ ¬ P.Ext M t y C A ∧ P.fpCount M t y C A chs < τ
  · let NP : Finset (Fin P.T) := Finset.univ.filter fun j => ¬ P.FPAt M t y C j (A j) (chs j)
    have hNP : P.T + 1 - τ ≤ NP.card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.T)))
        (fun j => P.FPAt M t y C j (A j) (chs j))
      have h3 := h.2.2
      unfold fpCount at h3
      simp only [Finset.card_univ, Fintype.card_fin] at this
      simp only [NP]
      omega
    let G : Fin P.T → Finset (Fin (P.D.K + 1)) := fun j =>
      Finset.univ.filter fun c => P.Good M t y C j (A j) (chs j) c (ms j)
    have hG : ∀ j ∈ NP, (G j).card ≤ a := by
      intro j hj
      have hj' : ¬ P.FPAt M t y C j (A j) (chs j) := by simpa [NP] using hj
      by_cases hall : ∃ v : Fin (P.D.K + 1) → P.D.View, ∀ q, P.InPre M t j q (C j q) (v q)
      · obtain ⟨v, hv⟩ := hall
        have hsub : G j ⊆ Finset.univ.filter fun c =>
            P.D.check y (A j) (chs j) c (fun i => v (c.succAbove i)) (ms j) = true := by
          intro c hc
          obtain ⟨w, hw, hchk⟩ := (Finset.mem_filter.mp hc).2
          have : w = fun i => v (c.succAbove i) :=
            funext fun i => h.1 j _ _ _ _ (hw i) (hv _)
          subst this
          simpa using hchk
        refine (Finset.card_le_card hsub).trans ?_
        by_contra hlt
        have hall' := hS y (A j) (chs j) v (ms j) (not_le.mp hlt)
        exact hj' ⟨v, hv, ms j, hall'⟩
      · push Not at hall
        obtain ⟨q0, hq0⟩ : ∃ q0, ∀ w, ¬ P.InPre M t j q0 (C j q0) w := by
          by_contra hcon
          push Not at hcon
          choose w hw using hcon
          obtain ⟨q, hq⟩ := hall w
          exact hq (hw q)
        have hsub : G j ⊆ {q0} := by
          intro c hc
          obtain ⟨w, hw, _⟩ := (Finset.mem_filter.mp hc).2
          by_contra hne
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := q0) (y := c)
            (fun e => hne (by simp [e]))
          exact hq0 _ (hi ▸ hw i)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; exact ha)
    let S : Fin P.T → Finset (Fin (P.D.K + 1)) := fun j => if j ∈ NP then G j else Finset.univ
    by_cases hr : (a : ℝ≥0∞) / ((P.D.K : ℝ≥0∞) + 1) ≤ 1
    swap
    · exact (OracleForking.toOuterMeasure_le_one _ _).trans (one_le_pow₀ (not_le.mp hr).le)
    calc _ ≤ (PMF.uniformFintype P.Ch).toOuterMeasure {c | c.2.2 ∈ {f | ∀ j, f j ∈ S j}} := by
          refine MeasureTheory.measure_mono fun c hc => ?_
          simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq] at hc
          intro j
          by_cases hj : j ∈ NP
          · simp [S, hj, G, hc.2.2.2 j]
          · simp [S, hj]
      _ = (PMF.uniformFintype (Fin P.T → Fin (P.D.K + 1))).toOuterMeasure
            {f | ∀ j, f j ∈ S j} :=
        (PMF.uniform_prod_snd_apply (A := P.Dig)
          (B := (Fin P.T → P.D.Chal) × (Fin P.T → Fin (P.D.K + 1)))
          {q | q.2 ∈ {f | ∀ j, f j ∈ S j}}).trans
          (PMF.uniform_prod_snd_apply (A := Fin P.T → P.D.Chal)
            (B := Fin P.T → Fin (P.D.K + 1)) {f | ∀ j, f j ∈ S j})
      _ = ∏ j, ((S j).card : ℝ≥0∞) / ((P.D.K : ℝ≥0∞) + 1) := uniform_box_eq P.T P.D.K S
      _ ≤ ∏ j, (if j ∈ NP then (a : ℝ≥0∞) / ((P.D.K : ℝ≥0∞) + 1) else 1) := by
        refine Finset.prod_le_prod fun j _ => ?_
        by_cases hj : j ∈ NP
        · simp only [S, hj, ite_true]
          gcongr
          exact_mod_cast hG j hj
        · simp only [S, hj, ite_false, Finset.card_univ, Fintype.card_fin]
          rw [Nat.cast_add_one]
          exact (ENNReal.div_self (by simp) (by simp)).le
      _ = (a / ((P.D.K : ℝ≥0∞) + 1)) ^ NP.card := by
        rw [Finset.prod_ite_mem]
        simp
      _ ≤ _ := pow_le_pow_right_of_le_one hr hNP
  · have : {c : P.Ch | P.Bad M τ x t (.inr (.inr ((y, m', C, A), chs, ms, n))) c = true} = ∅ := by
      ext c
      simp only [Bad, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [this, MeasureTheory.measure_empty]
    exact zero_le

/-! ## Zero knowledge and the key bound -/

/-- The opened data of the salts and views `vf` and the encoded openings `oe` for the hidden
parties `c` at the MPC challenges `chs`. -/
def openOf (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (c : Fin P.T → Fin (P.D.K + 1)) (chs : Fin P.T → P.D.Chal) : Fin P.T → P.D.OpenEnc :=
  fun j => oe chs j (c j)

/-- A fixed salt and view. -/
noncomputable def dflt : P.Salt × P.D.View := (Classical.arbitrary _, P.dView)

/-- The salts and views decoded from the opened data `o`, with the fixed entry at the hidden
party. -/
noncomputable def vfO (c : Fin P.T → Fin (P.D.K + 1)) (s : P.Salt) (o : Fin P.T → P.D.OpenEnc) :
    Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View :=
  fun j => Fin.insertNth (α := fun _ => P.Salt × P.D.View) (c j) P.dflt (P.opView (c j) s (o j))

omit [DecidableEq M] in
/-- The random-oracle point of a public entry of an attempt depends on the opening data only
through the opened data, when the encoded openings `oe` decode to the opened views of `vf`,
so replacing the message function by the constant function at the given messages leaves it
unchanged. -/
theorem keyOf_of_pub {y : P.D.Y} {m : M} (s : P.Salt)
    (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (ms : Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (af : Fin P.T → P.D.Aux) {v : P.Vals}
    (hm : mf (P.chalOf v) = ms)
    (hv : ∀ j i, vf j ((P.hidOf v j).succAbove i) =
      (s, P.D.openDec (P.hidOf v j) (oe (P.chalOf v) j (P.hidOf v j)) i))
    {i : Fin P.nEnt} (h : P.pubOf v i = true) :
    P.keyOf M y m vf mf af v i =
      P.keyOf M y m (P.vfO (P.hidOf v) s (P.openOf oe (P.hidOf v) (P.chalOf v)))
        (fun _ => ms) af v i := by
  simp only [pubOf, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  unfold keyOf
  rcases hc : P.com i with _ | ⟨j, p⟩
  · simp [hm]
  · simp only [hc] at h ⊢
    have hp : p ≠ P.hidOf v j := by simpa using h
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hp
    simp [vfO, openOf, opView, Fin.insertNth_apply_succAbove, hv]

omit [DecidableEq M] in
/-- The signature of an attempt is unchanged when the message function is replaced by the
constant function at its value on the challenge. -/
theorem sigOf_eq (v : P.Vals) (s : P.Salt)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc)
    (af : Fin P.T → P.D.Aux) (ms : Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (k : Fin P.nCtr)
    (hm : mf (P.chalOf v) = ms) :
    P.sigOf v s mf oe af k =
      P.sigOf v s (fun _ => ms) (fun _ j _ => P.openOf oe (P.hidOf v) (P.chalOf v) j) af k := by
  simp [sigOf, openOf, hm]

/-- The trace of an attempt from the opened data `o`, the messages `ms` and the auxiliary
values `af`. -/
noncomputable def traceOf (y : P.D.Y) (m : M) (v : P.Vals) (s : P.Salt) (o : Fin P.T → P.D.OpenEnc)
    (ms : Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (af : Fin P.T → P.D.Aux) :
    (P.protocol M).Trace :=
  ([], (((List.finRange P.nEnt).filter (P.pubOf v)).map fun i =>
      (P.keyOf M y m (P.vfO (P.hidOf v) s o) (fun _ => ms) af v i, v i),
    (P.selOf v).map (P.sigOf v s (fun _ => ms) (fun _ j _ => o j) af)))

/-- The honest transcript of the protocol is the trace of the attempt with the honest opening
data and message function. -/
theorem trace_eq (x : P.D.Y) (w : P.D.X) (m : M) (r : P.Rand) (v : P.Vals) :
    (P.protocol M).trace x w m r v =
      P.traceOf M x m v r.2 (P.openOf (P.oeR w r) (P.hidOf v) (P.chalOf v))
        (P.mfR w r (P.chalOf v)) (P.afR w r) := by
  simp only [Protocol.trace, Protocol.view, Protocol.evEntries_of_ev_false (G := P.protocol M)
    (fun _ => rfl), traceOf, Protocol.pubEntries, Protocol.entries]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [Bool.not_false, Bool.true_and]
    refine List.map_congr_left fun i hi => ?_
    rw [P.keyOf_of_pub M r.2 _ _ (P.mfR w r (P.chalOf v)) (P.oeR w r) _ rfl
      (fun j i => Prod.ext rfl (P.D.openDec_openEnc _ _ _ _).symm) (List.of_mem_filter hi)]
  · exact congrArg (fun f => Option.map f (P.selOf v))
      (funext fun k => P.sigOf_eq v _ _ _ _ _ k rfl)

/-- The simulated transcript of the protocol is the trace of the attempt with the simulator's
opening data and message function. -/
theorem simTrace_eq (look : P.Key M → Option P.Ch) (x : P.D.Y) (m : M) (e : P.Vals)
    (s : P.SimRand) :
    (P.protocol M).simTrace look x m e s =
      P.traceOf M x m e s.2
        (P.openOf (P.oeS x s) (P.hidOf e) (P.chalOf e))
        (P.mfS x (P.hidOf e) s (P.chalOf e)) (P.afS x (P.chalOf e) (P.hidOf e) s) := by
  rw [Protocol.simTrace_of_simKey_none (G := P.protocol M) (fun _ _ => rfl)]
  simp only [traceOf]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine List.map_congr_left fun i hi => ?_
    rw [P.keyOf_of_pub M s.2 _ _ (P.mfS x (P.hidOf e) s (P.chalOf e)) (P.oeS x s) _ rfl
      (fun j i => by simp [vfS, oeS, Fin.insertNth_apply_succAbove, P.D.openDec_simOpenEnc])
      (List.of_mem_filter hi)]
  · exact congrArg (fun f => Option.map f (P.selOf e))
      (funext fun k => P.sigOf_eq e _ _ _ _ _ k rfl)

/-- Hop 4d (port of `Params.simBad_le`): the programmed entries of a simulated attempt
contain a bad one with probability at most `simEps`. -/
theorem simBad_le {p : ℝ≥0∞} {a : ℕ} (_hS : P.D.Sound p a) (hK : 0 < P.D.K) (_ha : 0 < a)
    {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ P.T) (x : P.D.Y) (t : (P.protocol M).Tables) (m : M)
    {N : ℕ} (ht : t.size ≤ N) :
    (sampleVec (P.protocol M) fun e (s : P.SimRand) =>
      ((P.protocol M).simTrace t.lookup x m e s).2.1.any fun q =>
        P.Bad M τ x (hashAll t ((P.protocol M).simTrace t.lookup x m e s).1)
          q.1 q.2).toOuterMeasure {c | c = true} ≤ P.simEps p a τ N := by
  refine sampleVec_le_of_forall _ fun s => ?_
  simp only [simTrace_eq, traceOf, hashAll_nil (G := P.protocol M)]
  have hT : 0 < P.T := lt_of_lt_of_le hτ hτT
  let D : Fin P.T × Fin (P.D.K + 1) → Set P.Vals := fun jp =>
    {e | decide ((e (P.cIdx jp.1 jp.2)).1 ∈ P.digs M t) = true}
  have hdig : ∀ (e : P.Vals) j (q : Fin (P.D.K + 1)) w, P.InPre M t j q (P.digMat e j q) w →
      e ∈ ⋃ jp, D jp := by
    rintro e j q w ⟨s', c', hm, hd⟩
    have hm' : c'.1 ∈ P.digs M t := List.mem_flatMap.mpr ⟨_, hm, by simp [entDigs]⟩
    rw [hd] at hm'
    exact Set.mem_iUnion.mpr ⟨(j, q), by simpa [D, digMat] using hm'⟩
  refine (MeasureTheory.measure_mono (?_ : _ ⊆ ⋃ jp, D jp)).trans ?_
  · intro e he
    simp only [Set.mem_ofPred_eq, List.any_eq_true, List.mem_map, List.mem_filter] at he
    obtain ⟨_, ⟨i, _, rfl⟩, h⟩ := he
    rcases hc : P.com i with _ | ⟨j, q⟩
    · by_cases hi : i = P.i1
      · subst hi
        simp only [keyOf, hc, ↓reduceIte, Bad, decide_eq_true_eq] at h
        obtain ⟨-, -, hcnt⟩ := h
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le hτ hcnt)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨vv, hvv, -⟩ := hj
        exact hdig e j 0 _ (hvv 0)
      · simp only [keyOf, hc, hi, Bad, decide_eq_true_eq, ite_false] at h
        obtain ⟨-, -, -, hg⟩ := h
        obtain ⟨av, hav, -⟩ := hg ⟨0, hT⟩
        exact hdig e _ _ _ (hav ⟨0, hK⟩)
    · rw [P.com_eq_some hc] at h
      refine Set.mem_iUnion.mpr ⟨(j, q), ?_⟩
      simpa [D, keyOf, P.com_cIdx, Bad] using h
  · have hD : ∀ jp, (PMF.uniformFintype (Fin P.nEnt → P.Ch)).toOuterMeasure
        (D jp) ≤ P.epsCls p a τ N .com := fun jp =>
      uniform_pi_le_of_update_invariant (P.cIdx jp.1 jp.2) (fun _ => ()) (fun _ _ => rfl)
        (fun _ (c : P.Ch) => decide (c.1 ∈ P.digs M t)) fun _ => P.digs_mem_le M t ht
    calc _ ≤ ∑ jp, (PMF.uniformFintype (Fin P.nEnt → P.Ch)).toOuterMeasure (D jp) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _jp : Fin P.T × Fin (P.D.K + 1), P.epsCls p a τ N .com := by
        gcongr with jp
        exact hD jp
      _ ≤ _ := by
        simp only [simEps, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        exact le_add_right (le_add_right le_rfl)

/-- By perfect `K`-privacy, the opened data, messages and auxiliary values of an honest attempt
on uniform randomness have the distribution of the simulated ones on uniform simulator
randomness. -/
theorem open_dist (hP : P.D.Private) (w : P.D.X) (c : Fin P.T → Fin (P.D.K + 1))
    (chs : Fin P.T → P.D.Chal) :
    (PMF.uniformFintype P.Rand).map
        (fun r => (r.2, P.openOf (P.oeR w r) c chs, P.mfR w r chs, P.afR w r)) =
      (PMF.uniformFintype P.SimRand).map
        (fun s => (s.2, P.openOf (P.oeS (P.D.F w) s) c chs,
          P.mfS (P.D.F w) c s chs, P.afS (P.D.F w) chs c s)) := by
  let H : (Fin P.T → P.D.OpenEnc × (Fin (P.D.K + 1) → P.D.Msg) × P.D.Aux) × P.Salt →
      P.Salt × (Fin P.T → P.D.OpenEnc) × (Fin P.T → Fin (P.D.K + 1) → P.D.Msg) ×
        (Fin P.T → P.D.Aux) :=
    fun q => (q.2, fun j => (q.1 j).1, fun j => (q.1 j).2.1, fun j => (q.1 j).2.2)
  have hR : (fun r : P.Rand =>
      (r.2, P.openOf (P.oeR w r) c chs, P.mfR w r chs, P.afR w r)) =
      H ∘ fun r => ((fun j => (P.D.openEnc w (r.1 j) (c j), P.D.msgs w (r.1 j) (chs j),
        P.D.aux w (r.1 j))), r.2) := by
    funext r; rfl
  have hS : (fun s : P.SimRand => (s.2, P.openOf (P.oeS (P.D.F w) s) c chs,
      P.mfS (P.D.F w) c s chs, P.afS (P.D.F w) chs c s)) =
      H ∘ fun s => ((fun j => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (s.1 j),
        (P.D.sim (P.D.F w) (chs j) (c j) (s.1 j)).2)), s.2) := by
    funext s; rfl
  rw [hR, hS, ← PMF.map_comp, ← PMF.map_comp]
  congr 1
  refine map_uniform_prod_fst_congr
    (f := fun τ : Fin P.T → P.D.Tape => fun j =>
      (P.D.openEnc w (τ j) (c j), P.D.msgs w (τ j) (chs j), P.D.aux w (τ j)))
    (g := fun τ : Fin P.T → P.D.SimTape => fun j =>
      (P.D.simOpenEnc (P.D.F w) (chs j) (c j) (τ j), (P.D.sim (P.D.F w) (chs j) (c j) (τ j)).2))
    ?_
  classical
  exact map_uniform_pi_congr
    (fun j t => (P.D.openEnc w t (c j), P.D.msgs w t (chs j), P.D.aux w t))
    (fun j t => (P.D.simOpenEnc (P.D.F w) (chs j) (c j) t, (P.D.sim (P.D.F w) (chs j) (c j) t).2))
    fun j => hP w (chs j) (c j)

/-- Hop 1 (port of `Params.statHVZKAt`): statistical HVZK with distance `0` from perfect
`K`-privacy. -/
theorem statHVZKAt (hP : P.D.Private) (w : P.D.X) :
    (P.protocol M).StatHVZKAt (P.D.F w) w 0 := by
  intro m look g _
  rw [add_zero]
  refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
  simp only [Protocol.vals_of_ev_false (G := P.protocol M) (fun _ => rfl)]
  calc _ ≤ ∑' r, PMF.uniformFintype P.Rand r *
        g ((P.protocol M).trace (P.D.F w) w m r e) := by
        refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
        split_ifs <;> simp
    _ = ∑' r, PMF.uniformFintype P.Rand r *
          g (P.traceOf M (P.D.F w) m e r.2
            (P.openOf (P.oeR w r) (P.hidOf e) (P.chalOf e))
            (P.mfR w r (P.chalOf e)) (P.afR w r)) := by
        simp only [trace_eq]
    _ = ∑' s, PMF.uniformFintype P.SimRand s *
          g (P.traceOf M (P.D.F w) m e s.2
            (P.openOf (P.oeS (P.D.F w) s) (P.hidOf e) (P.chalOf e))
            (P.mfS (P.D.F w) (P.hidOf e) s (P.chalOf e))
            (P.afS (P.D.F w) (P.chalOf e) (P.hidOf e) s)) := by
        rw [tsum_mul_comp_eq_map _ (fun r =>
            (r.2, P.openOf (P.oeR w r) (P.hidOf e) (P.chalOf e),
            P.mfR w r (P.chalOf e), P.afR w r))
            (fun o => g (P.traceOf M (P.D.F w) m e o.1 o.2.1 o.2.2.1 o.2.2.2)),
          tsum_mul_comp_eq_map _ (fun s =>
            (s.2, P.openOf (P.oeS (P.D.F w) s) (P.hidOf e) (P.chalOf e),
            P.mfS (P.D.F w) (P.hidOf e) s (P.chalOf e),
            P.afS (P.D.F w) (P.chalOf e) (P.hidOf e) s))
            (fun o => g (P.traceOf M (P.D.F w) m e o.1 o.2.1 o.2.2.1 o.2.2.2)), open_dist P hP]
    _ = _ := by simp only [simTrace_eq]

omit [DecidableEq M] in
/-- The first challenge index is not a commitment entry. -/
theorem com_i1 : P.com P.i1 = none := by
  simp [com, i1]

omit [DecidableEq M] in
/-- A second challenge index is not a commitment entry. -/
theorem com_c2Idx (k : Fin P.nCtr) : P.com (P.c2Idx k) = none := by
  simp [com, c2Idx]
  grind

omit [DecidableEq M] in
/-- A second challenge index differs from the first challenge index. -/
theorem c2Idx_ne_i1 (k : Fin P.nCtr) : P.c2Idx k ≠ P.i1 := by
  simp [i1, c2Idx, Fin.ext_iff]
  grind

omit [DecidableEq M] in
/-- The counter value of the second challenge index at `k` is `k`. -/
theorem ctrOf_c2Idx (k : Fin P.nCtr) : P.ctrOf (P.c2Idx k) = k.val := by
  simp [ctrOf, c2Idx]

/-- An index of class `com` is a commitment entry. -/
theorem com_of_ecls {i : Fin (P.protocol M).μ} (h : (P.classes M).ecls i = .com) :
    ∃ jp, P.com i = some jp := by
  change (if (P.com i).isSome then Cls5.com else
    if i = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.com at h
  split_ifs at h with h'
  exact Option.isSome_iff_exists.mp h'

/-- The first challenge index has class `h1`. -/
theorem ecls_i1 : (P.classes M).ecls P.i1 = .h1 := by
  change (if (P.com P.i1).isSome then Cls5.com else
    if P.i1 = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.h1
  simp [com_i1]

/-- The only index of class `h1` is the first challenge index. -/
theorem ecls_h1 {i : Fin (P.protocol M).μ} (h : (P.classes M).ecls i = .h1) : i = P.i1 := by
  change (if (P.com i).isSome then Cls5.com else
    if i = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.h1 at h
  split_ifs at h with h1 h2
  exact h2

/-- A second challenge index has class `h2`. -/
theorem ecls_c2Idx (k : Fin P.nCtr) : (P.classes M).ecls (P.c2Idx k) = .h2 := by
  change (if (P.com (P.c2Idx k)).isSome then Cls5.com else
    if P.c2Idx k = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.h2
  simp [com_c2Idx, c2Idx_ne_i1]

/-- The indices of class `h2` are the second challenge indices. -/
theorem ecls_h2 {i : Fin (P.protocol M).μ} (h : (P.classes M).ecls i = .h2) :
    ∃ k, i = P.c2Idx k := by
  change (if (P.com i).isSome then Cls5.com else
    if i = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.h2 at h
  split_ifs at h with h1 h2
  have hc := P.com_none_ge (Option.not_isSome_iff_eq_none.mp h1)
  have hi : i.val < P.nEnt := i.isLt
  have : i.val ≠ P.T * (P.D.K + 1) := fun e => h2 (Fin.ext e)
  unfold nEnt at hi
  exact ⟨⟨i.val - (P.T * (P.D.K + 1) + 1), by omega⟩, Fin.ext (by simp [c2Idx]; omega)⟩

omit [DecidableEq M] in
/-- A uniform challenge vector has a given digest matrix with probability at most the inverse of
the digest space size. -/
theorem digMat_hit_le (hT : 0 < P.T) (C : Fin P.T → Fin (P.D.K + 1) → P.Dig) :
    (PMF.uniformFintype P.Vals).toOuterMeasure {e | P.digMat e = C} ≤
      (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
  let j0 : Fin P.T := ⟨0, hT⟩
  calc _ ≤ (PMF.uniformFintype P.Vals).toOuterMeasure
        {e | (fun c : P.Ch => decide (c.1 = C j0 0)) (e (P.cIdx j0 0)) = true} := by
        refine MeasureTheory.measure_mono fun e he => ?_
        simp only [Set.mem_ofPred_eq] at he
        simp [← he, digMat]
    _ ≤ _ := by
        refine uniform_pi_le_of_update_invariant (P.cIdx j0 0) (fun _ => ())
          (fun _ _ => rfl) (fun _ (c : P.Ch) => decide (c.1 = C j0 0)) fun _ => ?_
        have hset : {c : P.Ch | decide (c.1 = C j0 0) = true} =
            {c : P.Ch | c.1 ∈ ({C j0 0} : Set P.Dig)} := by
          ext c; simp
        rw [hset, uniform_prod_fst_apply, PMF.toOuterMeasure_uniformFintype_apply]
        simp

omit [DecidableEq M] in
/-- Averaging over the salt: a guess from `q r` that does not depend on the salt hits a point
that determines it with probability at most `1/|Salt|`. -/
theorem salt_guess_le {Kt : Type} (q : P.Rand → PMF Kt) (k : P.Rand → Kt)
    (hq : ∀ (r : P.Rand) s, q (r.1, s) = q r)
    (hk : ∀ (r : P.Rand) s s', k (r.1, s) = k (r.1, s') → s = s') :
    ∑' r, PMF.uniformFintype P.Rand r * q r (k r) ≤ (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniform_prod_eq_bind, PMF.tsum_bind_mul]
  calc _ ≤ ∑' τ, PMF.uniformFintype (Fin P.T → P.D.Tape) τ *
        (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun τ => mul_le_mul' le_rfl ?_
        rw [← tsum_mul_comp_eq_map]
        simp only [PMF.uniformFintype_apply, ENNReal.tsum_mul_left]
        refine mul_le_of_le_one_right' ?_
        obtain ⟨s0⟩ := (inferInstance : Nonempty P.Salt)
        calc ∑' s, q (τ, s) (k (τ, s)) = ∑' s, q (τ, s0) (k (τ, s)) :=
              tsum_congr fun s => by rw [← hq (τ, s0) s]
          _ ≤ ∑' y, q (τ, s0) y :=
              tsum_comp_le_tsum_of_injective (fun s s' h => hk (τ, s0) s s' h) _
          _ = 1 := PMF.tsum_coe _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [DecidableEq M] in
/-- At a commitment index, the honest random-oracle point holds the repetition, the position,
the salt and the view of that party. -/
theorem key_cIdx (x : P.D.Y) (w : P.D.X) (m : M) (r : P.Rand) (v : P.Vals) (j : Fin P.T)
    (p : Fin (P.D.K + 1)) :
    P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) v (P.cIdx j p) =
      .inl (j, p, r.2, P.D.views w (r.1 j) p) := by
  simp [keyOf, vfR, com_cIdx]

/-- The guess of the point of the commitment entry of the hidden party of an attempt, from the
trace, hits it with probability at most `betaView`. -/
theorem hid_guess_le (x : P.D.Y) (w : P.D.X) (m : M)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (j : Fin P.T) :
    ∑' r, PMF.uniformFintype P.Rand r *
      Q ((P.protocol M).trace x w m r e) ((P.protocol M).key x w m r e (P.cIdx j (P.hidOf e j))) ≤
      P.D.betaView := by
  simp only [trace_eq, key_cIdx]
  have hinner : ∀ (f : Fin P.T → P.D.Tape) (σ : P.Salt),
      ∑' t, PMF.uniformFintype P.D.Tape t *
        (Q (P.traceOf M x m e σ
          (P.openOf (P.oeR w (Function.update f j t, σ)) (P.hidOf e) (P.chalOf e))
          (P.mfR w (Function.update f j t, σ) (P.chalOf e)) (P.afR w (Function.update f j t, σ))))
          (Sum.inl (j, P.hidOf e j, σ, P.D.views w t (P.hidOf e j))) ≤ P.D.betaView := by
    intro f σ
    let H : P.D.OpenEnc × (Fin (P.D.K + 1) → P.D.Msg) × P.D.Aux → (P.protocol M).Trace :=
      fun z => P.traceOf M x m e σ
        (Function.update (fun j' => P.D.openEnc w (f j') (P.hidOf e j')) j z.1)
        (Function.update (fun j' => P.D.msgs w (f j') (P.chalOf e j')) j z.2.1)
        (Function.update (fun j' => P.D.aux w (f j')) j z.2.2)
    let π : P.Key M → P.D.View := fun k => match k with
      | .inl (_, _, _, v) => v
      | _ => P.dView
    have hH : ∀ t, P.traceOf M x m e σ
          (P.openOf (P.oeR w (Function.update f j t, σ)) (P.hidOf e) (P.chalOf e))
          (P.mfR w (Function.update f j t, σ) (P.chalOf e)) (P.afR w (Function.update f j t, σ)) =
        H (P.D.openEnc w t (P.hidOf e j), P.D.msgs w t (P.chalOf e j), P.D.aux w t) := by
      intro t
      simp only [H]
      congr 1 <;> funext j' <;> by_cases h : j' = j <;> simp [openOf, oeR, mfR, afR, h]
    have hle : ∀ t, (Q (H (P.D.openEnc w t (P.hidOf e j), P.D.msgs w t (P.chalOf e j),
          P.D.aux w t))) (Sum.inl (j, P.hidOf e j, σ, P.D.views w t (P.hidOf e j))) ≤
        ((Q (H (P.D.openEnc w t (P.hidOf e j), P.D.msgs w t (P.chalOf e j),
          P.D.aux w t))).map π) (P.D.views w t (P.hidOf e j)) := by
      intro t
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ (Sum.inl (j, P.hidOf e j, σ, P.D.views w t (P.hidOf e j))))
      simp [π]
    simp only [hH]
    calc _ ≤ ∑' t, PMF.uniformFintype P.D.Tape t *
          ((Q (H (P.D.openEnc w t (P.hidOf e j), P.D.msgs w t (P.chalOf e j), P.D.aux w t))).map π)
            (P.D.views w t (P.hidOf e j)) := tsum_le_tsum fun t => mul_le_mul' le_rfl (hle t)
      _ ≤ _ := by
        unfold Decomp5.betaView
        refine le_iSup_of_le w (le_iSup_of_le (P.hidOf e j) (le_iSup_of_le (P.chalOf e j)
          (le_iSup_of_le (fun z => (Q (H z)).map π) le_rfl)))
  rw [PMF.uniform_prod_eq_bind, PMF.tsum_bind_mul]
  simp_rw [← PMF.tsum_mul_comp_eq_map]
  calc _ = ∑' σ, PMF.uniformFintype P.Salt σ * ∑' τ, PMF.uniformFintype (Fin P.T → P.D.Tape) τ *
          (Q (P.traceOf M x m e (τ, σ).2 (P.openOf (P.oeR w (τ, σ)) (P.hidOf e) (P.chalOf e))
            (P.mfR w (τ, σ) (P.chalOf e)) (P.afR w (τ, σ))))
            (Sum.inl (j, P.hidOf e j, (τ, σ).2, P.D.views w ((τ, σ).1 j) (P.hidOf e j))) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun σ => tsum_congr fun τ => mul_left_comm _ _ _
    _ ≤ ∑' σ, PMF.uniformFintype P.Salt σ * P.D.betaView := by
        refine tsum_le_tsum fun σ => mul_le_mul' le_rfl ?_
        conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update j]
        rw [PMF.tsum_bind_mul]
        calc _ ≤ ∑' f, PMF.uniformFintype (Fin P.T → P.D.Tape) f * P.D.betaView := by
              refine tsum_le_tsum fun f => mul_le_mul' le_rfl ?_
              rw [← PMF.tsum_mul_comp_eq_map]
              simpa using hinner f σ
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The guess of the point of the commitment entry `(j, p)` of an attempt hits it with
probability at most `2/|Salt| + betaView`: the salt bounds the guess without the trace and the
guess at a party other than the hidden one, and `betaView` bounds the guess of the view of the
hidden party from the trace. -/
theorem commit_guess_le (x : P.D.Y) (w : P.D.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (j : Fin P.T)
    (p : Fin (P.D.K + 1)) :
    ∑' r, PMF.uniformFintype P.Rand r *
      Q ((P.protocol M).guessView look x w m r e (P.cIdx j p))
        ((P.protocol M).key x w m r e (P.cIdx j p)) ≤
      2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + P.D.betaView := by
  have hk : ∀ (r : P.Rand) s s', (P.protocol M).key x w m (r.1, s) e (P.cIdx j p) =
      (P.protocol M).key x w m (r.1, s') e (P.cIdx j p) → s = s' := by
    intro r s s' h
    simp only [key_cIdx, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2.2.1
  have h0 := P.salt_guess_le (fun _ => Q ([], [], none))
    (fun r => (P.protocol M).key x w m r e (P.cIdx j p)) (fun _ _ => rfl) hk
  simp only [Protocol.guessView, Protocol.vals_of_ev_false (G := P.protocol M) (fun _ => rfl)]
  by_cases hp : P.pubOf e (P.cIdx j p) = true
  · simp only [hp, Bool.true_or, ite_true]
    exact h0.trans (le_add_right (le_mul_of_one_le_left' (by norm_num)))
  · have htr : ∑' r, PMF.uniformFintype P.Rand r *
        Q ((P.protocol M).trace x w m r e) ((P.protocol M).key x w m r e (P.cIdx j p)) ≤
        (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + P.D.betaView := by
      by_cases hsel : (P.selOf e).isSome = true
      · have hc : p = P.hidOf e j := by
          simp only [pubOf, com_cIdx, hsel, Bool.true_and, decide_eq_true_eq, not_not] at hp
          simpa using hp
        subst hc
        exact le_add_left (P.hid_guess_le M x w m Q e j)
      · refine le_add_right (P.salt_guess_le (fun r => Q ((P.protocol M).trace x w m r e))
          (fun r => (P.protocol M).key x w m r e (P.cIdx j p)) (fun r s => ?_) hk)
        have hn : P.selOf e = none := by simpa using hsel
        have hpf : ∀ i, P.pubOf e i = false := fun i => by simp [pubOf, hn]
        have hnil : List.filter (P.pubOf e) (List.finRange P.nEnt) = [] := by
          simp [List.filter_eq_nil_iff, hpf]
        simp [trace_eq, traceOf, hnil, hn]
    calc _ ≤ ∑' r, PMF.uniformFintype P.Rand r *
          (Q ([], [], none) ((P.protocol M).key x w m r e (P.cIdx j p)) +
            Q ((P.protocol M).trace x w m r e) ((P.protocol M).key x w m r e (P.cIdx j p))) := by
          refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
          split_ifs
          · exact le_self_add
          · exact le_add_self
      _ = ∑' r, PMF.uniformFintype P.Rand r *
            Q ([], [], none) ((P.protocol M).key x w m r e (P.cIdx j p)) +
          ∑' r, PMF.uniformFintype P.Rand r *
            Q ((P.protocol M).trace x w m r e) ((P.protocol M).key x w m r e (P.cIdx j p)) := by
          simp only [mul_add]; exact CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ ≤ (Fintype.card P.Salt : ℝ≥0∞)⁻¹ +
          ((Fintype.card P.Salt : ℝ≥0∞)⁻¹ + P.D.betaView) := add_le_add h0 htr
      _ = _ := by rw [two_mul, add_assoc]

omit [DecidableEq M] in
/-- At most `k` elements of `Fin n` have value below `k`. -/
theorem card_val_lt_le (n k : ℕ) : (Finset.univ.filter fun j : Fin n => j.val < k).card ≤ k := by
  calc _ ≤ (Finset.range k).card :=
        Finset.card_le_card_of_injOn (fun j => j.val) (fun j hj => by simp_all)
          (fun a _ b _ h => Fin.ext h)
    _ = k := Finset.card_range k

/-- The class-wise entry count of the extractor classes vanishes. -/
theorem classes_μe (c : Cls5) : (P.classes M).μe c = 0 := by
  simp [Protocol.Classes.μe]

omit [DecidableEq M] in
/-- A sum over `Cls5` is the sum of its values at `com`, `h1` and `h2`. -/
theorem sum_cls5 (f : Cls5 → ℝ≥0∞) : ∑ c, f c = f .com + f .h1 + f .h2 := by
  rw [show (Finset.univ : Finset Cls5) = {.com, .h1, .h2} from rfl]
  simp [add_assoc]

/-- A sum over the extractor classes is the sum of its values at `com`, `h1` and `h2`. -/
theorem sum_classes (f : (P.classes M).ι → ℝ≥0∞) : ∑ c, f c = f .com + f .h1 + f .h2 :=
  sum_cls5 f

/-- The `com` class has at most `T * K` open positions. -/
theorem classes_Vc_com : (P.classes M).Vc .com ≤ P.T * P.D.K := by
  unfold Protocol.Classes.Vc
  refine (Finset.card_le_card ?_).trans (card_val_lt_le (P.T * P.D.K + 2) (P.T * P.D.K))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  change (if j.val < P.T * P.D.K then Cls5.com else
    if j.val = P.T * P.D.K then Cls5.h1 else Cls5.h2) = Cls5.com at hj
  split_ifs at hj
  simp_all

/-- The `h1` class has at most one open position. -/
theorem classes_Vc_h1 : (P.classes M).Vc .h1 ≤ 1 := by
  unfold Protocol.Classes.Vc
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  change (if a.val < P.T * P.D.K then Cls5.com else
    if a.val = P.T * P.D.K then Cls5.h1 else Cls5.h2) = Cls5.h1 at ha
  change (if b.val < P.T * P.D.K then Cls5.com else
    if b.val = P.T * P.D.K then Cls5.h1 else Cls5.h2) = Cls5.h1 at hb
  split_ifs at ha hb
  ext; omega

/-- The `h2` class has at most one open position. -/
theorem classes_Vc_h2 : (P.classes M).Vc .h2 ≤ 1 := by
  unfold Protocol.Classes.Vc
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  change (if a.val < P.T * P.D.K then Cls5.com else
    if a.val = P.T * P.D.K then Cls5.h1 else Cls5.h2) = Cls5.h2 at ha
  change (if b.val < P.T * P.D.K then Cls5.com else
    if b.val = P.T * P.D.K then Cls5.h1 else Cls5.h2) = Cls5.h2 at hb
  have : a.val < P.T * P.D.K + 2 := a.isLt
  have : b.val < P.T * P.D.K + 2 := b.isLt
  split_ifs at ha hb
  ext; omega

/-- The `com` class has at most `T * (K + 1)` entries per attempt. -/
theorem classes_μc_com : (P.classes M).μc .com ≤ P.T * (P.D.K + 1) := by
  unfold Protocol.Classes.μc
  refine (Finset.card_le_card ?_).trans
    (card_val_lt_le P.nEnt (P.T * (P.D.K + 1)))
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  change (if (P.com i).isSome then Cls5.com else
    if i = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.com at hi
  split_ifs at hi with h
  grind [com]

/-- The `h1` class has at most one entry per attempt. -/
theorem classes_μc_h1 : (P.classes M).μc .h1 ≤ 1 := by
  unfold Protocol.Classes.μc
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  change (if (P.com a).isSome then Cls5.com else
    if a = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.h1 at ha
  change (if (P.com b).isSome then Cls5.com else
    if b = P.i1 then Cls5.h1 else Cls5.h2) = Cls5.h1 at hb
  split_ifs at ha hb
  ext; omega

/-- The `h2` class has at most `nCtr` entries per attempt. -/
theorem classes_μc_h2 : (P.classes M).μc .h2 ≤ P.nCtr := by
  unfold Protocol.Classes.μc
  calc _ ≤ (Finset.univ.image P.c2Idx).card := by
        refine Finset.card_le_card fun i hi => ?_
        obtain ⟨k, rfl⟩ := P.ecls_h2 M (by simpa using hi)
        simp
    _ ≤ _ := Finset.card_image_le.trans (by simp)

/-- The guess of the point of a challenge entry of an attempt reads the empty trace. -/
theorem guessView_chal (look : P.Key M → Option P.Ch) (x : P.D.Y) (w : P.D.X) (m : M)
    (r : P.Rand) (e : P.Vals) {i : Fin P.nEnt} (hi : P.com i = none) :
    (P.protocol M).guessView look x w m r e i = ([], [], none) := by
  simp only [Protocol.guessView, Protocol.vals_of_ev_false (G := P.protocol M) (fun _ => rfl)]
  by_cases hs : (P.selOf e).isSome = true
  · have hp : P.pubOf e i = true := by simp [pubOf, hs, hi]
    simp [hp]
  · have hn : P.selOf e = none := by simpa using hs
    have hp : ∀ i', P.pubOf e i' = false := fun i' => by simp [pubOf, hn]
    split_ifs
    · rfl
    · simp [Protocol.trace, Protocol.view, Protocol.pubEntries, Protocol.entries,
        Protocol.evEntries_of_ev_false (G := P.protocol M) (fun _ => rfl), hp, hn]

omit [DecidableEq M] in
/-- For fixed randomness, a guess hits the point of a challenge entry of uniform values with
probability at most `1/|Dig|`. -/
theorem chal_guess_le (hT : 0 < P.T) (x : P.D.Y) (w : P.D.X) (m : M) (q : PMF (P.Key M))
    (r : P.Rand) {i : Fin P.nEnt} (hi : P.com i = none) :
    ∑' e, PMF.uniformFintype P.Vals e *
      q (P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) e i) ≤
      (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
  refine PMF.tsum_map_guess_le _
    (fun e => P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) e i) _ ?_
  intro k
  rcases k with k | ⟨y, m', C, A⟩ | ⟨⟨y, m', C, A⟩, chs, ms, n⟩
  · have hs : {a : P.Vals |
        P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) a i = Sum.inl k} = ∅ := by
      ext a
      simp only [keyOf, hi, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> simp
    rw [hs]
    simp
  · refine (MeasureTheory.measure_mono fun e he => ?_).trans (P.digMat_hit_le hT C)
    simp only [Set.mem_ofPred_eq, keyOf, hi] at he ⊢
    split_ifs at he <;> grind
  · refine (MeasureTheory.measure_mono fun e he => ?_).trans (P.digMat_hit_le hT C)
    simp only [Set.mem_ofPred_eq, keyOf, hi] at he ⊢
    split_ifs at he <;> grind

/-- The class-wise key bound of a challenge class: the expected number of charged entries of
the class whose point the guess hits is at most the number of entries of the class over
`|Dig|`. -/
theorem keyBound_chal (hT : 0 < P.T) (x : P.D.Y) (w : P.D.X) (m : M)
    (look : P.Key M → Option P.Ch) (Q : (P.protocol M).Trace → PMF (P.Key M))
    (c : (P.classes M).ι) (hc : c ≠ (Cls5.com : Cls5)) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype P.Rand r *
      ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
        (if (P.protocol M).charged look x w m r ((P.protocol M).vals look x w m r e) i then
          Q ((P.protocol M).guessView look x w m r e i)
            ((P.protocol M).key x w m r ((P.protocol M).vals look x w m r e) i) else 0) ≤
      ((P.classes M).μc c : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
  have hcom : ∀ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c), P.com i = none := by
    intro i hi
    have hi' : (P.classes M).ecls i = c := by simpa using hi
    change (if (P.com i).isSome then Cls5.com else
      if i = P.i1 then Cls5.h1 else Cls5.h2) = c at hi'
    split_ifs at hi' with h1
    · exact absurd hi'.symm hc
    all_goals exact Option.not_isSome_iff_eq_none.mp h1
  simp only [Protocol.vals_of_ev_false (G := P.protocol M) (fun _ => rfl)]
  calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * ∑' r, PMF.uniformFintype P.Rand r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          Q ([], [], none) (P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) e i) := by
        gcongr with e r i hi
        rw [P.guessView_chal M look x w m r e (hcom i hi)]
        split_ifs <;> simp
    _ = ∑' r, PMF.uniformFintype P.Rand r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          ∑' e, PMF.uniformFintype P.Vals e *
            Q ([], [], none) (P.keyOf M x m (P.vfR w r) (P.mfR w r) (P.afR w r) e i) := by
        simp only [Finset.mul_sum, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun r => ?_
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        exact tsum_congr fun e => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑' r, PMF.uniformFintype P.Rand r *
        ∑ i ∈ Finset.univ.filter (fun i => (P.classes M).ecls i = c),
          (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
        gcongr with r i hi
        exact P.chal_guess_le M hT x w m _ r (hcom i hi)
    _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rfl

/-- Hop 2 (port of `Params.keyBoundClsAt`): the class-wise key bound. -/
theorem keyBoundClsAt (hT : 0 < P.T) (x : P.D.Y) (w : P.D.X) :
    (P.protocol M).KeyBoundClsAt (P.classes M) x w P.gammaCls := by
  intro c m look Q
  change Cls5 at c
  cases c with
  | com =>
    calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * P.gammaCls .com := by
          refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
          simp only [Protocol.vals_of_ev_false (G := P.protocol M) (fun _ => rfl)]
          rw [tsum_fintype]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          calc _ ≤ _ • (2 * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + P.D.betaView) := by
                refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
                obtain ⟨⟨j, p⟩, hjp⟩ := P.com_of_ecls M (by simpa using hi)
                rw [P.com_eq_some hjp, ← tsum_fintype (L := SummationFilter.unconditional _)]
                refine le_trans ?_ (P.commit_guess_le M x w m look Q e j p)
                refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
                split_ifs <;> simp
            _ ≤ _ := by
                rw [nsmul_eq_mul]
                simp only [gammaCls]
                gcongr
                exact_mod_cast P.classes_μc_com M
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | h1 =>
    refine (P.keyBound_chal M hT x w m look Q (Cls5.h1 : Cls5) (by intro h; cases h)).trans ?_
    simp only [gammaCls]
    calc _ ≤ (1 : ℝ≥0∞) * (Fintype.card P.Dig : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast P.classes_μc_h1 M
      _ = _ := one_mul _
  | h2 =>
    refine (P.keyBound_chal M hT x w m look Q (Cls5.h2 : Cls5) (by intro h; cases h)).trans ?_
    simp only [gammaCls]
    gcongr
    exact_mod_cast P.classes_μc_h2 M

/-- Hop 3 (port of `Params.simTrace_length_le`): the simulated traces have at most
`T(K + 1) + 2` entries. -/
theorem simTrace_length_le (look : P.Key M → Option P.Ch) (x : P.D.Y) (m : M) (e : P.Vals)
    (s : P.SimRand) :
    ((P.protocol M).simTrace look x m e s).1.length +
      ((P.protocol M).simTrace look x m e s).2.1.length ≤ (P.protocol M).μ := by
  rw [simTrace_eq]
  simp only [traceOf, List.length_nil, zero_add, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## The invariant and the extractor -/

/-- The invariant of the reachable states without the extraction flag, for the threshold
`τ`: commitment views are unique; a first challenge hash entry has committed views that
reconstruct a preimage or fewer than `τ` passing repetitions; a second challenge hash entry
has such views, at least `τ` passing repetitions at its MPC challenges, or a hidden party
that cannot be answered; every programmed challenge entry is on a signed message. -/
def Inv (τ : ℕ) (t : (P.protocol M).Tables) : Prop :=
  P.Uniq M t ∧
  (∀ y m' C A c, ((Sum.inr (Sum.inl (y, m', C, A)) : P.Key M), c) ∈ t.hash →
    P.Ext M t y C A ∨ P.fpCount M t y C A c.2.1 < τ) ∧
  (∀ y m' C A chs ms n c,
    ((Sum.inr (Sum.inr ((y, m', C, A), chs, ms, n)) : P.Key M), c) ∈ t.hash →
    P.Ext M t y C A ∨ τ ≤ P.fpCount M t y C A chs ∨
      ∃ j, ¬ P.Good M t y C j (A j) (chs j) (c.2.2 j) (ms j)) ∧
  (∀ y m' C A c, ((Sum.inr (Sum.inl (y, m', C, A)) : P.Key M), c) ∈ t.prog → m' ∈ t.signed) ∧
  (∀ y m' C A chs ms n c,
    ((Sum.inr (Sum.inr ((y, m', C, A), chs, ms, n)) : P.Key M), c) ∈ t.prog → m' ∈ t.signed)

/-- A digest with a preimage in the tables is among the recorded digests. -/
theorem mem_digs_of_inPre {t : (P.protocol M).Tables} {j : Fin P.T} {p : Fin (P.D.K + 1)}
    {d : P.Dig} {v : P.D.View} (h : P.InPre M t j p d v) : d ∈ P.digs M t := by
  obtain ⟨s, c, hm, rfl⟩ := h
  exact List.mem_flatMap.mpr ⟨_, hm, by simp [entDigs]⟩

/-- Every digest of the matrix in a first challenge entry is among the recorded digests. -/
theorem mem_digs_of_h1 {t : (P.protocol M).Tables} {y : P.D.Y} {m' : M}
    {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {A : Fin P.T → P.D.Aux} {c : P.Ch}
    (h : ((Sum.inr (Sum.inl (y, m', C, A)) : P.Key M), c) ∈ P.ents M t) (j : Fin P.T)
    (p : Fin (P.D.K + 1)) : C j p ∈ P.digs M t := by
  refine List.mem_flatMap.mpr ⟨_, h, ?_⟩
  simp only [entDigs, matDigs, List.mem_ofFn]
  exact ⟨finProdFinEquiv (j, p), by simp⟩

/-- Every digest of the matrix in a second challenge entry is among the recorded digests. -/
theorem mem_digs_of_h2 {t : (P.protocol M).Tables} {y : P.D.Y} {m' : M}
    {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {chs : Fin P.T → P.D.Chal}
    {ms : Fin P.T → Fin (P.D.K + 1) → P.D.Msg} {A : Fin P.T → P.D.Aux} {n : ℕ} {c : P.Ch}
    (h : ((Sum.inr (Sum.inr ((y, m', C, A), chs, ms, n)) : P.Key M), c) ∈ P.ents M t)
    (j : Fin P.T) (p : Fin (P.D.K + 1)) : C j p ∈ P.digs M t := by
  refine List.mem_flatMap.mpr ⟨_, h, ?_⟩
  simp only [entDigs, matDigs, List.mem_ofFn]
  exact ⟨finProdFinEquiv (j, p), by simp⟩

/-- A preimage in the tables stays a preimage in tables with more entries. -/
theorem inPre_mono {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    {j : Fin P.T} {p : Fin (P.D.K + 1)} {d : P.Dig} {v : P.D.View} (h : P.InPre M t j p d v) :
    P.InPre M t' j p d v := by
  obtain ⟨s, c, hm, hd⟩ := h
  exact ⟨s, c, hold _ hm, hd⟩

/-- An extraction at a statement and digest matrix stays valid in tables with more entries. -/
theorem ext_mono {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    {y : P.D.Y} {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {A : Fin P.T → P.D.Aux}
    (h : P.Ext M t y C A) : P.Ext M t' y C A := by
  obtain ⟨j, v, hv, hc⟩ := h
  exact ⟨j, v, fun p => P.inPre_mono M hold (hv p), hc⟩

/-- New commitment entries whose digests are not digests of `t` give no new committed view
for a digest of `t`. -/
theorem inPre_of_new {t t' : (P.protocol M).Tables}
    (hnew : ∀ k c, (Sum.inl k, c) ∈ P.ents M t' → (Sum.inl k, c) ∉ P.ents M t →
      c.1 ∉ P.digs M t)
    {j : Fin P.T} {p : Fin (P.D.K + 1)} {d : P.Dig} {v : P.D.View} (h : P.InPre M t' j p d v)
    (hd : d ∈ P.digs M t) : P.InPre M t j p d v := by
  obtain ⟨s, c, hm, rfl⟩ := h
  by_cases ho : (Sum.inl (j, p, s, v), c) ∈ P.ents M t
  · exact ⟨s, c, ho, rfl⟩
  · exact absurd hd (hnew _ c hm ho)

/-- The passing repetitions of the digests `C` are the same on two tables when the committed
views of the digests of `C` of the larger table are committed views of the smaller one. -/
theorem fpCount_eq {t t' : (P.protocol M).Tables} (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    {y : P.D.Y} {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {A : Fin P.T → P.D.Aux}
    {chs : Fin P.T → P.D.Chal}
    (hpre : ∀ j p v, P.InPre M t' j p (C j p) v → P.InPre M t j p (C j p) v) :
    P.fpCount M t' y C A chs = P.fpCount M t y C A chs := by
  unfold fpCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, fun p => hpre j p _ (hv p), hp⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, fun p => P.inPre_mono M hold (hv p), hp⟩

/-- An answerable hidden party on a larger table is answerable on the smaller one. -/
theorem good_of_pre {t t' : (P.protocol M).Tables} {y : P.D.Y}
    {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {j : Fin P.T} {u : P.D.Aux} {ch : P.D.Chal}
    {c : Fin (P.D.K + 1)} {ms : Fin (P.D.K + 1) → P.D.Msg}
    (hpre : ∀ j p v, P.InPre M t' j p (C j p) v → P.InPre M t j p (C j p) v)
    (h : P.Good M t' y C j u ch c ms) : P.Good M t y C j u ch c ms := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun i => hpre _ _ _ (ha i), hc⟩

/-- **Extension of the invariant.** Tables that keep the visible entries, whose new
commitment entries carry digests that are not digests of `t` and have one view for each
repetition and party, whose new challenge hash entries satisfy the challenge conditions and
whose programmed challenge entries are on signed messages satisfy the invariant. -/
theorem inv_extend {τ : ℕ} {t t' : (P.protocol M).Tables} (hI : P.Inv M τ t)
    (hold : ∀ e ∈ P.ents M t, e ∈ P.ents M t')
    (hnew : ∀ k c, (Sum.inl k, c) ∈ P.ents M t' → (Sum.inl k, c) ∉ P.ents M t →
      c.1 ∉ P.digs M t)
    (hsame : ∀ j p s s' v v' c c', (Sum.inl (j, p, s, v), c) ∈ P.ents M t' →
      (Sum.inl (j, p, s', v'), c') ∈ P.ents M t' → (Sum.inl (j, p, s, v), c) ∉ P.ents M t →
      (Sum.inl (j, p, s', v'), c') ∉ P.ents M t → v = v')
    (hh1 : ∀ y m' C A c, ((Sum.inr (Sum.inl (y, m', C, A)) : P.Key M), c) ∈ t'.hash →
      ((Sum.inr (Sum.inl (y, m', C, A)) : P.Key M), c) ∈ t.hash ∨ P.Ext M t' y C A ∨
        P.fpCount M t' y C A c.2.1 < τ)
    (hh2 : ∀ y m' C A chs ms n c,
      ((Sum.inr (Sum.inr ((y, m', C, A), chs, ms, n)) : P.Key M), c) ∈ t'.hash →
      ((Sum.inr (Sum.inr ((y, m', C, A), chs, ms, n)) : P.Key M), c) ∈ t.hash ∨
        P.Ext M t' y C A ∨ τ ≤ P.fpCount M t' y C A chs ∨
        ∃ j, ¬ P.Good M t' y C j (A j) (chs j) (c.2.2 j) (ms j))
    (hp1 : ∀ y m' C A c, ((Sum.inr (Sum.inl (y, m', C, A)) : P.Key M), c) ∈ t'.prog →
      m' ∈ t'.signed)
    (hp2 : ∀ y m' C A chs ms n c,
      ((Sum.inr (Sum.inr ((y, m', C, A), chs, ms, n)) : P.Key M), c) ∈ t'.prog →
        m' ∈ t'.signed) :
    P.Inv M τ t' := by
  refine ⟨?_, ?_, ?_, hp1, hp2⟩
  · intro j p d v v' h1 h2
    obtain ⟨s, c, hm, hd⟩ := h1
    obtain ⟨s', c', hm', hd'⟩ := h2
    by_cases o1 : (Sum.inl (j, p, s, v), c) ∈ P.ents M t <;>
      by_cases o2 : (Sum.inl (j, p, s', v'), c') ∈ P.ents M t
    · exact hI.1 j p d v v' ⟨s, c, o1, hd⟩ ⟨s', c', o2, hd'⟩
    · exact absurd (hd' ▸ P.mem_digs_of_inPre M ⟨s, c, o1, hd⟩) (hnew _ c' hm' o2)
    · exact absurd (hd ▸ P.mem_digs_of_inPre M ⟨s', c', o2, hd'⟩) (hnew _ c hm o1)
    · exact hsame j p s s' v v' c c' hm hm' o1 o2
  · intro y m' C A c hmem
    rcases hh1 y m' C A c hmem with hold' | hnew'
    · have hC := P.mem_digs_of_h1 M (List.mem_append_left _ hold')
      have hpre : ∀ j p v, P.InPre M t' j p (C j p) v → P.InPre M t j p (C j p) v :=
        fun j p v h => P.inPre_of_new M hnew h (hC j p)
      rcases hI.2.1 y m' C A c hold' with hE | hf
      · exact Or.inl (P.ext_mono M hold hE)
      · exact Or.inr (by rw [P.fpCount_eq M hold hpre]; exact hf)
    · exact hnew'
  · intro y m' C A chs ms n c hmem
    rcases hh2 y m' C A chs ms n c hmem with hold' | hnew'
    · have hC := P.mem_digs_of_h2 M (List.mem_append_left _ hold')
      have hpre : ∀ j p v, P.InPre M t' j p (C j p) v → P.InPre M t j p (C j p) v :=
        fun j p v h => P.inPre_of_new M hnew h (hC j p)
      rcases hI.2.2.1 y m' C A chs ms n c hold' with hE | hf | ⟨j, hj⟩
      · exact Or.inl (P.ext_mono M hold hE)
      · exact Or.inr (Or.inl (by rw [P.fpCount_eq M hold hpre]; exact hf))
      · exact Or.inr (Or.inr ⟨j, fun hg => hj (P.good_of_pre M hpre hg)⟩)
    · exact hnew'

omit [DecidableEq M] in
/-- A first challenge point produced by an attempt for the message `m` carries the message `m`. -/
theorem keyOf_eq_h1 {y : P.D.Y} {m : M}
    {vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View}
    {mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg}
    {af : Fin P.T → P.D.Aux} {v : P.Vals} {i : Fin P.nEnt} {y' : P.D.Y} {m' : M}
    {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {A : Fin P.T → P.D.Aux}
    (h : P.keyOf M y m vf mf af v i = .inr (.inl (y', m', C, A))) : m' = m := by
  unfold keyOf at h
  split at h
  · simp at h
  · split_ifs at h
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
    · simp at h

omit [DecidableEq M] in
/-- A second challenge point produced by an attempt for the message `m` carries the message `m`. -/
theorem keyOf_eq_h2 {y : P.D.Y} {m : M}
    {vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View}
    {mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg}
    {af : Fin P.T → P.D.Aux} {v : P.Vals} {i : Fin P.nEnt} {y' : P.D.Y} {m' : M}
    {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {A : Fin P.T → P.D.Aux} {chs : Fin P.T → P.D.Chal}
    {ms : Fin P.T → Fin (P.D.K + 1) → P.D.Msg} {n : ℕ}
    (h : P.keyOf M y m vf mf af v i = .inr (.inr ((y', m', C, A), chs, ms, n))) : m' = m := by
  unfold keyOf at h
  split at h
  · simp at h
  · split_ifs at h
    · simp at h
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.1.2.1.symm

omit [DecidableEq M] in
/-- A commitment point produced by an attempt holds the salt and view given by the opening data. -/
theorem keyOf_eq_inl {y : P.D.Y} {m : M}
    {vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View}
    {mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg}
    {af : Fin P.T → P.D.Aux} {v : P.Vals} {i : Fin P.nEnt} {j : Fin P.T}
    {p : Fin (P.D.K + 1)} {s : P.Salt} {w : P.D.View}
    (h : P.keyOf M y m vf mf af v i = .inl (j, p, s, w)) : vf j p = (s, w) := by
  unfold keyOf at h
  split at h
  · next j' p' hk =>
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact Prod.ext h1 h2
  · split_ifs at h

/-- An entry of the tables extended by a hash query is an old entry or the new query. -/
theorem mem_ents_hash {t : (P.protocol M).Tables} {q e : P.Key M × P.Ch} :
    e ∈ P.ents M { t with hash := t.hash ++ [q] } ↔ e ∈ P.ents M t ∨ e = q := by
  simp only [ents, List.mem_append, List.mem_singleton]
  tauto

/-- A fresh commitment answer that is not bad keeps the invariant. -/
theorem inv_hash_inl {τ : ℕ} {x : P.D.Y} {t : (P.protocol M).Tables} (hI : P.Inv M τ t)
    (k : P.CKey) (c : P.Ch) (hbad : P.Bad M τ x t (.inl k) c = false) :
    P.Inv M τ { t with hash := t.hash ++ [(.inl k, c)] } := by
  simp only [Bad, decide_eq_false_iff_not] at hbad
  refine P.inv_extend M hI (fun e he => P.mem_ents_hash M |>.mpr (Or.inl he)) ?_ ?_ ?_ ?_
    hI.2.2.2.1 hI.2.2.2.2
  · intro k' c' hm ho
    rcases (P.mem_ents_hash M).mp hm with h | h
    · exact absurd h ho
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      rw [h.2]; exact hbad
  · intro j p s s' v v' c₁ c₂ h1 h2 o1 o2
    rcases (P.mem_ents_hash M).mp h1 with h1 | h1
    · exact absurd h1 o1
    rcases (P.mem_ents_hash M).mp h2 with h2 | h2
    · exact absurd h2 o2
    rw [← h2] at h1
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h1
    exact h1.1.2.2.2
  · intro y m' C A c' hm
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
      or_false] at hm
    exact Or.inl hm
  · intro y m' C A chs ms n c' hm
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and,
      or_false] at hm
    exact Or.inl hm

/-- A fresh first challenge answer that is not bad keeps the invariant. -/
theorem inv_hash_h1 {τ : ℕ} {x : P.D.Y} {t : (P.protocol M).Tables} (hI : P.Inv M τ t)
    (y : P.D.Y) (m' : M) (C : Fin P.T → Fin (P.D.K + 1) → P.Dig) (A : Fin P.T → P.D.Aux)
    (c : P.Ch) (hbad : P.Bad M τ x t (.inr (.inl (y, m', C, A))) c = false) :
    P.Inv M τ { t with hash := t.hash ++ [(.inr (.inl (y, m', C, A)), c)] } := by
  simp only [Bad, decide_eq_false_iff_not] at hbad
  have hinl : ∀ k c', (Sum.inl k, c') ∈ P.ents M { t with hash := t.hash ++
      [(.inr (.inl (y, m', C, A)), c)] } → (Sum.inl k, c') ∈ P.ents M t := by
    intro k c' hm
    rcases (P.mem_ents_hash M).mp hm with h | h
    · exact h
    · simp at h
  have hpre : ∀ j p d v, P.InPre M { t with hash := t.hash ++
      [(.inr (.inl (y, m', C, A)), c)] } j p d v → P.InPre M t j p d v := by
    rintro j p d v ⟨s, c', hm, hd⟩
    exact ⟨s, c', hinl _ _ hm, hd⟩
  have hold : ∀ e ∈ P.ents M t, e ∈ P.ents M { t with hash := t.hash ++
      [(.inr (.inl (y, m', C, A)), c)] } := fun e he => P.mem_ents_hash M |>.mpr (Or.inl he)
  refine P.inv_extend M hI hold (fun k c' hm ho => absurd (hinl k c' hm) ho)
    (fun _ _ _ _ _ _ _ _ h1 _ o1 _ => absurd (hinl _ _ h1) o1) ?_ ?_ hI.2.2.2.1 hI.2.2.2.2
  · intro y' m'' C' A' c' hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact Or.inl hm
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at hm
      obtain ⟨⟨hy, -, hC, hA⟩, hc⟩ := hm
      rw [hy, hC, hA, hc]
      right
      by_cases hE : P.Ext M t y C A
      · exact Or.inl (P.ext_mono M hold hE)
      · refine Or.inr ?_
        rw [P.fpCount_eq M hold fun j p v h => hpre j p _ v h]
        by_contra hlt
        exact hbad ⟨hI.1, hE, not_lt.mp hlt⟩
  · intro y' m'' C' A' chs ms n c' hm
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and, or_false] at hm
    exact Or.inl hm

/-- A fresh second challenge answer that is not bad keeps the invariant. -/
theorem inv_hash_h2 {τ : ℕ} {x : P.D.Y} {t : (P.protocol M).Tables} (hI : P.Inv M τ t)
    (y : P.D.Y) (m' : M) (C : Fin P.T → Fin (P.D.K + 1) → P.Dig) (A : Fin P.T → P.D.Aux)
    (chs : Fin P.T → P.D.Chal) (ms : Fin P.T → Fin (P.D.K + 1) → P.D.Msg) (n : ℕ) (c : P.Ch)
    (hbad : P.Bad M τ x t (.inr (.inr ((y, m', C, A), chs, ms, n))) c = false) :
    P.Inv M τ { t with hash := t.hash ++ [(.inr (.inr ((y, m', C, A), chs, ms, n)), c)] } := by
  simp only [Bad, decide_eq_false_iff_not] at hbad
  have hinl : ∀ k c', (Sum.inl k, c') ∈ P.ents M { t with hash := t.hash ++
      [(.inr (.inr ((y, m', C, A), chs, ms, n)), c)] } → (Sum.inl k, c') ∈ P.ents M t := by
    intro k c' hm
    rcases (P.mem_ents_hash M).mp hm with h | h
    · exact h
    · simp at h
  have hpre : ∀ j p d v, P.InPre M { t with hash := t.hash ++
      [(.inr (.inr ((y, m', C, A), chs, ms, n)), c)] } j p d v → P.InPre M t j p d v := by
    rintro j p d v ⟨s, c', hm, hd⟩
    exact ⟨s, c', hinl _ _ hm, hd⟩
  have hold : ∀ e ∈ P.ents M t, e ∈ P.ents M { t with hash := t.hash ++
      [(.inr (.inr ((y, m', C, A), chs, ms, n)), c)] } :=
      fun e he => P.mem_ents_hash M |>.mpr (Or.inl he)
  refine P.inv_extend M hI hold (fun k c' hm ho => absurd (hinl k c' hm) ho)
    (fun _ _ _ _ _ _ _ _ h1 _ o1 _ => absurd (hinl _ _ h1) o1) ?_ ?_ hI.2.2.2.1 hI.2.2.2.2
  · intro y' m'' C' A' c' hm
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and, or_false] at hm
    exact Or.inl hm
  · intro y' m'' C' A' chs' ms' n' c' hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact Or.inl hm
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at hm
      obtain ⟨⟨⟨hy, -, hC, hA⟩, hchs, hms, -⟩, hc⟩ := hm
      rw [hy, hC, hA, hchs, hms, hc]
      right
      by_cases hE : P.Ext M t y C A
      · exact Or.inl (P.ext_mono M hold hE)
      · refine Or.inr ?_
        rw [P.fpCount_eq M hold fun j p v h => hpre j p _ v h]
        by_cases hτ : τ ≤ P.fpCount M t y C A chs
        · exact Or.inl hτ
        · refine Or.inr ?_
          have : ¬ ∀ j, P.Good M t y C j (A j) (chs j) (c.2.2 j) (ms j) := fun h =>
            hbad ⟨hI.1, hE, not_le.mp hτ, h⟩
          push Not at this
          obtain ⟨j, hj⟩ := this
          exact ⟨j, fun hg => hj (P.good_of_pre M (fun j p v h => hpre j p _ v h) hg)⟩

/-- A simulated signing attempt whose programmed entries are not bad keeps the
invariant. -/
theorem inv_sign {τ : ℕ} {x : P.D.Y} {t : (P.protocol M).Tables} (hI : P.Inv M τ t)
    (b : Bool) (m : M) (vf : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (af : Fin P.T → P.D.Aux) (e : P.Vals)
    (hbad : ∀ q ∈ ((List.finRange P.nEnt).filter (P.pubOf e)).map
      (fun i => (P.keyOf M x m vf mf af e i, e i)), P.Bad M τ x t q.1 q.2 = false) :
    P.Inv M τ { (programAll t b (((List.finRange P.nEnt).filter
      (P.pubOf e)).map (fun i => (P.keyOf M x m vf mf af e i, e i)))).1 with
      signed := t.signed ++ [m] } := by
  set L := ((List.finRange P.nEnt).filter (P.pubOf e)).map
    (fun i => (P.keyOf M x m vf mf af e i, e i)) with hL
  obtain ⟨hh, -, -, hpre, hsub⟩ := programAll_tables t b L
  have hents : ∀ q, q ∈ P.ents M { (programAll t b L).1 with signed := t.signed ++ [m] } →
      q ∈ P.ents M t ∨ q ∈ L := by
    intro q hq
    simp only [ents, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · rw [hh] at hq; exact Or.inl (Or.inl hq)
    · rcases hsub q hq with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hmemL : ∀ q ∈ L, ∃ i, q = (P.keyOf M x m vf mf af e i, e i) := by
    intro q hq
    simp only [hL, List.mem_map, List.mem_filter] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact ⟨i, rfl⟩
  refine P.inv_extend M hI ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [ents, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · left; rw [hh]; exact hq
    · right; exact hpre.subset hq
  · intro k c hm ho
    rcases hents _ hm with h | h
    · exact absurd h ho
    · have := hbad _ h
      simpa [Bad] using this
  · intro j p s s' v v' c c' h1 h2 o1 o2
    rcases hents _ h1 with h1 | h1
    · exact absurd h1 o1
    rcases hents _ h2 with h2 | h2
    · exact absurd h2 o2
    obtain ⟨i, hi⟩ := hmemL _ h1
    obtain ⟨i', hi'⟩ := hmemL _ h2
    simp only [Prod.mk.injEq] at hi hi'
    have hv1 := P.keyOf_eq_inl M hi.1.symm
    have hv2 := P.keyOf_eq_inl M hi'.1.symm
    rw [hv1] at hv2
    simp only [Prod.mk.injEq] at hv2
    exact hv2.2
  · intro y m' C A c hm
    left
    simpa [hh] using hm
  · intro y m' C A chs ms n c hm
    left
    simpa [hh] using hm
  · intro y m' C A c hm
    simp only [List.mem_append, List.mem_singleton]
    rcases hsub _ hm with h | h
    · exact Or.inl (hI.2.2.2.1 y m' C A c h)
    · obtain ⟨i, hi⟩ := hmemL _ h
      simp only [Prod.mk.injEq] at hi
      exact Or.inr (P.keyOf_eq_h1 M hi.1.symm)
  · intro y m' C A chs ms n c hm
    simp only [List.mem_append, List.mem_singleton]
    rcases hsub _ hm with h | h
    · exact Or.inl (hI.2.2.2.2 y m' C A chs ms n c h)
    · obtain ⟨i, hi⟩ := hmemL _ h
      simp only [Prod.mk.injEq] at hi
      exact Or.inr (P.keyOf_eq_h2 M hi.1.symm)

/-- The invariant holds for the empty tables. -/
theorem inv_empty {τ : ℕ} : P.Inv M τ Protocol.Tables.empty := by
  simp [Inv, Uniq, InPre, ents, Protocol.Tables.empty]

/-- Hop 5a (port of `Params.inv_of_reach` with `inv_extend`, `inv_hash_inl`,
`inv_hash_inr`, `inv_sign`): the reachable states without the extraction flag satisfy the
invariant. -/
theorem inv_of_reach {τ N : ℕ} {x : P.D.Y} {s : SLState (P.protocol M)}
    (h : SLReach N (P.Bad M τ) x s) (hf : s.2 = false) : P.Inv M τ s.1.1 := by
  induction h with
  | empty => exact P.inv_empty M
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
        have hbad : P.Bad M τ x t k c = false := hf.2.resolve_left (not_not.mpr hsz)
        have hI := ih hf.1
        rcases k with k | ⟨y, m', C, A⟩ | ⟨⟨y, m', C, A⟩, chs, ms, n⟩
        · exact P.inv_hash_inl M hI k c hbad
        · exact P.inv_hash_h1 M hI y m' C A c hbad
        · exact P.inv_hash_h2 M hI y m' C A chs ms n c hbad
    | inr m =>
      simp only [toOracle, slStep, Step.toPMF] at ho
      obtain ⟨e, s', rfl⟩ := mem_support_sampleVec ho
      simp only [slSignOut, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hf
      have hI := ih hf.1.1
      have hany := hf.2.resolve_left (not_not.mpr hsz)
      simp only [simTrace_eq, traceOf, hashAll_nil (G := P.protocol M), List.any_eq_false,
        Bool.not_eq_true] at hany
      simp only [slSignOut, simSignOut, traceOut, programOut, simTrace_eq, traceOf,
        hashAll_nil (G := P.protocol M)]
      exact P.inv_sign M hI b m _ _ _ e hany

open Classical in
/-- The preimage reconstructed from committed views of all parties of some repetition of
the digests `C` that reconstruct a preimage, if there are such views. -/
noncomputable def extFrom (t : (P.protocol M).Tables) (y : P.D.Y)
    (C : Fin P.T → Fin (P.D.K + 1) → P.Dig) (A : Fin P.T → P.D.Aux) : P.D.X :=
  if h : P.Ext M t y C A then
    P.D.recon y (A (Classical.choose h)) (Classical.choose (Classical.choose_spec h))
  else Classical.arbitrary _

/-- The reconstructed preimage is a preimage when the committed views reconstruct one. -/
theorem extFrom_spec {t : (P.protocol M).Tables} {y : P.D.Y}
    {C : Fin P.T → Fin (P.D.K + 1) → P.Dig} {A : Fin P.T → P.D.Aux} (h : P.Ext M t y C A) :
    P.D.F (P.extFrom M t y C A) = y := by
  unfold extFrom
  rw [dite_eq_left h]
  exact (Classical.choose_spec (Classical.choose_spec h)).2

/-- **The straight-line extractor.** It reads the verifier's values of the forgery from the
tables and reconstructs a preimage from the committed views of the digests of its first
challenge point. -/
noncomputable def ext (x : P.D.Y) (t : (P.protocol M).Tables) (f : (P.protocol M).Forgery) :
    P.D.X :=
  match verifyVals t.lookup x f.1 f.2 (P.T * P.D.K + 2) [] with
  | some vs => P.extFrom M t x (P.vmat f.2 (vs.take (P.T * P.D.K))) (P.saux f.2)
  | none => Classical.arbitrary _

/-- The index of an opened position is below `T * K`. -/
theorem oIdx_lt (j : Fin P.T) (i : Fin P.D.K) : P.oIdx j i < P.T * P.D.K :=
  (finProdFinEquiv (j, i)).isLt

omit [DecidableEq M] in
/-- At a verifier query list of length `T * K`, the random-oracle point is the first challenge
point at the digest matrix of the signature. -/
theorem vkey_chal {y : P.D.Y} {m : M} {σ : P.Sig} {vs : List P.Ch}
    (h : vs.length = P.T * P.D.K) :
    P.vkey M y m σ vs = .inr (.inl (y, m, P.vmat σ vs, P.saux σ)) := by
  unfold vkey
  rw [dite_eq_right (by omega)]
  simp [h]

omit [DecidableEq M] in
/-- At a verifier query list of length `T * K + 1`, the random-oracle point is the second
challenge point. -/
theorem vkey_h2 {y : P.D.Y} {m : M} {σ : P.Sig} {vs : List P.Ch}
    (h : vs.length = P.T * P.D.K + 1) : P.vkey M y m σ vs =
      .inr (.inr ((y, m, P.vmat σ vs, P.saux σ), P.vchal vs, fun j => (σ.2.1 j).2.2.1,
        σ.2.2.1.val)) := by
  unfold vkey
  rw [dite_eq_right (by omega)]
  simp [show ¬ vs.length = P.T * P.D.K by omega]

omit [DecidableEq M] in
/-- At a verifier query list of length `oIdx j i`, the random-oracle point is the commitment
point of the opened position. -/
theorem vkey_open {y : P.D.Y} {m : M} {σ : P.Sig} {vs : List P.Ch} (j : Fin P.T)
    (i : Fin P.D.K) (h : vs.length = P.oIdx j i) :
    P.vkey M y m σ vs = .inl (j, (σ.1 j).succAbove i, (P.opView (σ.1 j) σ.2.2.2 (σ.2.1 j).1 i).1,
      (P.opView (σ.1 j) σ.2.2.2 (σ.2.1 j).1 i).2) := by
  unfold vkey
  have hlt : vs.length < P.T * P.D.K := h ▸ P.oIdx_lt j i
  rw [dite_eq_left hlt]
  have hji : finProdFinEquiv.symm (⟨vs.length, hlt⟩ : Fin (P.T * P.D.K)) = (j, i) := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext h
  rw [hji]

/-- A table lookup that succeeds returns an entry of the hash table or of the programmed table. -/
theorem lookup_cases {t : (P.protocol M).Tables} {k : P.Key M} {c : P.Ch}
    (h : t.lookup k = some c) : (k, c) ∈ t.hash ∨ (k, c) ∈ t.prog := by
  unfold Protocol.Tables.lookup at h
  cases hp : lookupIn t.prog k with
  | some c' =>
    rw [hp] at h
    simp only [Option.some_or, Option.some.injEq] at h
    exact Or.inr (h ▸ mem_of_lookupIn_eq_some hp)
  | none =>
    rw [hp, Option.none_or] at h
    exact Or.inl (mem_of_lookupIn_eq_some h)

/-- Hop 5b (port of `Params.ext_sound`): at a reachable state without the extraction flag,
a winning forgery gives a preimage of the statement. -/
theorem ext_sound {τ N : ℕ} (x : P.D.Y) (s : SLState (P.protocol M))
    (f : (P.protocol M).Forgery) (hr : SLReach N (P.Bad M τ) x s) (hf : s.2 = false)
    (hw : wins x (f, s.1) = true) : P.D.F (P.ext M x s.1.1 f) = x := by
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
    change rest.length = P.T * P.D.K + 2 at hlen
    change P.verify x σ rest = true at hv
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hc, hchk⟩ := hv
    have hT1 : P.T * P.D.K < rest.length := by omega
    have hT2 : P.T * P.D.K + 1 < rest.length := by omega
    have hcl1 := hlook (P.T * P.D.K) hT1
    have hcl2 := hlook (P.T * P.D.K + 1) hT2
    change s.1.1.lookup (P.vkey M x m σ _) = _ at hcl1 hcl2
    rw [P.vkey_chal M (by simp; omega)] at hcl1
    rw [P.vkey_h2 M (by simp; omega)] at hcl2
    rw [List.getElem?_eq_getElem hT2] at hc
    simp only [decide_eq_true_eq] at hc
    have hvm : P.vmat σ (rest.take (P.T * P.D.K + 1)) = P.vmat σ (rest.take (P.T * P.D.K)) := by
      funext j
      unfold vmat
      congr 1
      funext i
      have := P.oIdx_lt j i
      simp [this, show P.oIdx j i < P.T * P.D.K + 1 by omega]
    have hch2 : P.vchal (rest.take (P.T * P.D.K + 1)) = rest[P.T * P.D.K].2.1 := by
      simp [vchal, List.getElem?_eq_getElem hT1]
    have hch3 : P.vchal rest = rest[P.T * P.D.K].2.1 := by
      simp [vchal, List.getElem?_eq_getElem hT1]
    rw [hvm, hch2] at hcl2
    rw [hch3] at hchk
    have hh1 : ((Sum.inr (Sum.inl (x, m, P.vmat σ (rest.take (P.T * P.D.K)), P.saux σ)) : P.Key M),
        rest[P.T * P.D.K]) ∈ s.1.1.hash := by
      rcases P.lookup_cases M hcl1 with h | h
      · exact h
      · have := hI.2.2.2.1 _ _ _ _ _ h
        simp [this] at hsig
    have hh2 : ((Sum.inr (Sum.inr ((x, m, P.vmat σ (rest.take (P.T * P.D.K)), P.saux σ),
        rest[P.T * P.D.K].2.1, fun j => (σ.2.1 j).2.2.1, σ.2.2.1.val)) : P.Key M),
        rest[P.T * P.D.K + 1]) ∈ s.1.1.hash := by
      rcases P.lookup_cases M hcl2 with h | h
      · exact h
      · have := hI.2.2.2.2 _ _ _ _ _ _ _ _ h
        simp [this] at hsig
    have hEx : P.Ext M s.1.1 x (P.vmat σ (rest.take (P.T * P.D.K))) (P.saux σ) →
        P.D.F (P.ext M x s.1.1 (m, σ)) = x := by
      intro hE
      unfold ext
      simp only
      rw [hvv]
      exact P.extFrom_spec M hE
    have hgood : ∀ j, P.Good M s.1.1 x (P.vmat σ (rest.take (P.T * P.D.K))) j
        (P.saux σ j) (rest[P.T * P.D.K].2.1 j) (rest[P.T * P.D.K + 1].2.2 j)
        ((σ.2.1 j).2.2.1) := by
      intro j
      rw [hc.1]
      refine ⟨fun i => (P.opView (σ.1 j) σ.2.2.2 (σ.2.1 j).1 i).2, fun i => ?_, hchk j⟩
      have hj1 : P.oIdx j i < rest.length := by have := P.oIdx_lt j i; omega
      have h1 := hlook (P.oIdx j i) hj1
      change s.1.1.lookup (P.vkey M x m σ _) = _ at h1
      rw [P.vkey_open M j i (by simp; have := P.oIdx_lt j i; omega)] at h1
      refine ⟨(P.opView (σ.1 j) σ.2.2.2 (σ.2.1 j).1 i).1, rest[P.oIdx j i], ?_, ?_⟩
      · have := P.lookup_cases M h1
        simp only [ents, List.mem_append]
        exact this
      · simp [vmat, Fin.insertNth_apply_succAbove, P.oIdx_lt j i,
          List.getElem?_eq_getElem hj1]
    rcases hI.2.2.1 x m _ _ _ _ _ _ hh2 with hE | hτ | ⟨j, hj⟩
    · exact hEx hE
    · rcases hI.2.1 x m _ _ _ hh1 with hE | hlt
      · exact hEx hE
      · exact absurd hτ (not_le.mpr hlt)
    · exact absurd (hgood j) hj
  · simp at hv

/-- **The class-wise log extractor** of the five-round signature for the threshold `τ`. -/
noncomputable def logExtractor {p : ℝ≥0∞} {a : ℕ} (hS : P.D.Sound p a) (hK : 0 < P.D.K)
    (ha : 0 < a) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ P.T) (N : ℕ) :
    (P.protocol M).LogExtractorCls (fun y w => P.D.F w = y) N (P.classes M)
      (P.epsCls p a τ N) (P.simEps p a τ N) where
  ext := P.ext M
  Bad := P.Bad M τ
  simKey_cls _ _ _ _ _ _ h := by simp at h
  bad_le x t k ht := by
    rcases k with k | k | k
    · exact P.bad_com_le M p a τ x t ht k
    · exact P.bad_h1_le M hS.1 τ x t k
    · exact P.bad_h2_le M hS.2 hK ha hτ hτT x t k
  simBad_le x t m ht := P.simBad_le M hS hK ha hτ hτT x t m ht
  sound x s f hr hf _ hw := P.ext_sound M x s f hr hf hw

/-! ## The bound -/

/-- The number of table entries of a run with `qH` hash and `qS` signing queries, the
verifier's queries included. -/
def tableBound (qH qS : ℕ) : ℕ := qH + (P.T * P.D.K + 2) + P.nEnt * qS

/-- Hop 6: `fiatShamir_rom_eufcma_slCls` at the log extractor, HVZK and the key bound. -/
theorem eufcma_le5_raw {p : ℝ≥0∞} {a : ℕ} (hS : P.D.Sound p a) (hP : P.D.Private)
    (hK : 0 < P.D.K) (ha : 0 < a) (hT : 0 < P.T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ P.T)
    {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (P.protocol M).relAdvantage (fun y w => P.D.F w = y)
        (slReductionCls (P.logExtractor M hS hK ha hτ hτT (P.tableBound qH qS)) A) +
      (∑ c, ((qH + (P.classes M).Vc c + (P.classes M).μe c * qS : ℕ) : ℝ≥0∞) *
          P.epsCls p a τ (P.tableBound qH qS) c +
        qS * P.simEps p a τ (P.tableBound qH qS)) +
      ∑' xw, (P.protocol M).gen xw * (qS * 0 +
        ∑ c, ((qS * (qH + (P.classes M).Vc c + (P.classes M).μc c * qS) : ℕ) : ℝ≥0∞) *
          P.gammaCls c) :=
  fiatShamir_rom_eufcma_slCls (P.logExtractor M hS hK ha hτ hτT _) le_rfl
    (P.simTrace_length_le M) (δ := fun _ => 0) (Γ := fun _ => P.gammaCls)
    (fun xw hxw => by
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxw
      exact P.statHVZKAt M hP w)
    (fun xw _ => P.keyBoundClsAt M hT xw.1 xw.2) A (fun _ => qH)
    (fun x c => (A.isQueryBound x).isQueryBoundBy_left
      (fun k => by simp only [Protocol.Classes.hashCost, Sum.elim_inl]; split_ifs <;> simp)
      fun _ => rfl)

/-- **The inverter of the five-round signature** for the threshold `τ`. On the statement
`y`, it runs the forger once in the instrumented simulated game and returns the preimage
that the straight-line extractor reconstructs from the committed views in the
random-oracle log. -/
noncomputable def inverter (τ : ℕ) {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    P.D.Y → PMF P.D.X :=
  fun x => (OracleAdv.run (toOracle (slStep (P.tableBound qH qS) (P.Bad M τ) x))
    (withVerify x (A.run x)) ((Protocol.Tables.empty, false), false)).map
      fun y => P.ext M x y.2.1.1 y.1

time_cert_try derive_reduction inverter

/-- The statistical terms of the bound for the false-positive rate `p`, the threshold `a`
of the test, the threshold `τ` of passing repetitions, `qH` hash and `qS` signing queries,
with `N = tableBound qH qS`, `ε_C = (T(K + 1) + 1)·N/|Dig|`, `ε_1 = binTail T p τ`,
`ε_2 = (a/(K + 1))^(T + 1 - τ)`, `Γ_C = T(K + 1)·(2/|Salt| + betaView)`, `Γ_1 = 1/|Dig|` and
`Γ_2 = nCtr/|Dig|`:
`(qH + 1)·(ε_1 + ε_2) + (qH + TK)·ε_C + qS·(T(K + 1)·ε_C + ε_1 + ε_2)
  + qS·(qH + 1 + qS)·Γ_1 + qS·(qH + 1 + nCtr·qS)·Γ_2 + qS·(qH + TK + T(K + 1)·qS)·Γ_C`. -/
noncomputable def statTerm (p : ℝ≥0∞) (a τ qH qS : ℕ) : ℝ≥0∞ :=
  ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h1 +
    ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h2 +
    ((qH + P.T * P.D.K : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .com +
    qS * P.simEps p a τ (P.tableBound qH qS) +
    ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h1 +
    ((qS * (qH + 1 + P.nCtr * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h2 +
    ((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .com

/-- **EUF-CMA of the five-round MPC-in-the-head signature from one-wayness.** For a
decomposition that is sound with false-positive rate `p` and threshold `a > 0` and
`K`-private, with `K > 0`, every threshold `0 < τ ≤ T` and every forger `A` with at most
`qH` hash and `qS` signing queries,

`eufcmaAdvantage A ≤ relAdvantage (F w = y) (inverter τ A) + statTerm p a τ qH qS`,

where `inverter τ A` runs `A` once in the instrumented simulated game and reconstructs a
preimage from the committed views in the random-oracle log, without rewinding. -/
theorem eufcma_le5 {p : ℝ≥0∞} {a : ℕ} (hS : P.D.Sound p a) (hP : P.D.Private)
    (hK : 0 < P.D.K) (ha : 0 < a) (hT : 0 < P.T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ P.T)
    {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (P.protocol M).relAdvantage (fun y w => P.D.F w = y) (P.inverter M τ A) +
        P.statTerm p a τ qH qS := by
  refine (P.eufcma_le5_raw M hS hP hK ha hT hτ hτT A).trans ?_
  change (P.protocol M).relAdvantage (fun y w => P.D.F w = y) (P.inverter M τ A) + _ + _ ≤ _
  simp only [mul_zero, zero_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, sum_classes,
    classes_μe, zero_mul, add_zero]
  rw [add_assoc]
  unfold statTerm
  have h1 := P.classes_Vc_com M
  have h2 := P.classes_Vc_h1 M
  have h3 := P.classes_Vc_h2 M
  have h4 := P.classes_μc_com M
  have h5 := P.classes_μc_h1 M
  have h6 := P.classes_μc_h2 M
  refine add_le_add le_rfl ?_
  calc _ ≤ ((qH + P.T * P.D.K : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .com +
          ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h1 +
          ((qH + 1 : ℕ) : ℝ≥0∞) * P.epsCls p a τ (P.tableBound qH qS) .h2 +
          qS * P.simEps p a τ (P.tableBound qH qS) +
          (((qS * (qH + P.T * P.D.K + P.T * (P.D.K + 1) * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .com +
            ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h1 +
            ((qS * (qH + 1 + P.nCtr * qS) : ℕ) : ℝ≥0∞) * P.gammaCls .h2) := by
        gcongr
        first | grind | simpa using Nat.mul_le_mul_right qS h5
    _ = _ := by ring

end Params5

end CatCrypt.Crypto.FiatShamirROM.MPCitH
