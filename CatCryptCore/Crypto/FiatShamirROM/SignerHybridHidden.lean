/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.SignerHybrid

/-!
# Signers that differ only at the points of their hidden entries

Two attempts agree up to hidden points (`Protocol.Attempt.HidAgree`) when they have the same
public marks and answer and the same point at every public or evaluated entry; only the points
of the hidden programmed entries may differ. Agreement at the values `e`
(`Protocol.Attempt.HidAgreeAt`) asks this only at the values the attempt takes from `e`, with
the evaluated points equal at all values. In the game of `SignerHybrid` these points are
read only by the hidden-entry table `rej` and by the flag: a hash query at a hidden point sets
the flag, and so does a signing attempt whose hidden entry lands on a defined point or whose
evaluated public entry lands on a hidden point.

So two runs of the hybrid game whose signing queries use samplers coupled up to hidden points
(`Protocol.HidCoupledAt`) agree on every outcome with the flag cleared, up to the hidden-entry
table. The hybrid term between two such samplers is at most the probabilities that the two
hybrid runs set the flag.

## Main definitions

* `Protocol.Attempt.HidAgree` — two attempts that agree up to hidden points
* `Protocol.Attempt.HidAgreeAt` — two attempts that agree up to hidden points at the values `e`
* `Protocol.HidCoupledAt` — two samplers coupled up to hidden points
* `Protocol.Tables.RejEq` — two tables that agree up to the hidden entries
* `hybFlagProb` — the probability that the run of the hybrid game sets the flag

## Main statements

* `run_hyb_offFlag_le` — the run comparison up to the flag
* `Protocol.advantage_chalGame_hidCoupled` — the hybrid term between two samplers coupled up
  to hidden points is at most the two flag probabilities
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.OracleForking
open CatCrypt.Crypto.Constructions.ECBCPRF (tsum_pure_mul)
open PMF (tsum_bind_mul)
open scoped ENNReal

section HidAgree

variable {G : Protocol}

/-- Two attempts agree up to hidden points: the same public marks, the same answer, and the
same point at every entry that is public or evaluated. -/
def Protocol.Attempt.HidAgree (a₁ a₂ : G.Attempt) : Prop :=
  a₁.pub = a₂.pub ∧ a₁.sign = a₂.sign ∧
    ∀ v i, (a₁.pub v i = true ∨ G.ev i = true) → a₁.key v i = a₂.key v i

/-- Agreement up to hidden points is reflexive. -/
theorem Protocol.Attempt.HidAgree.refl (a : G.Attempt) : a.HidAgree a :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Agreement up to hidden points is symmetric. -/
theorem Protocol.Attempt.HidAgree.symm {a₁ a₂ : G.Attempt} (h : a₁.HidAgree a₂) :
    a₂.HidAgree a₁ := by
  refine ⟨h.1.symm, h.2.1.symm, fun v i hi => (h.2.2 v i ?_).symm⟩
  rw [h.1]
  exact hi

/-- Attempts that agree up to hidden points take the same values. -/
theorem Protocol.Attempt.HidAgree.vals_eq {a₁ a₂ : G.Attempt} (h : a₁.HidAgree a₂)
    (look : G.Key → Option G.Ch) (e : Fin G.μ → G.Ch) : a₁.vals look e = a₂.vals look e := by
  unfold Protocol.Attempt.vals
  refine effVec_unique _ a₂.key a₂.key_causal e _ fun i => ?_
  change effVal _ a₁.key e i = _
  rw [effVal_eq _ a₁.key a₁.key_causal e i]
  by_cases hev : G.ev i = true
  · simp only [hev, ite_true]
    rw [h.2.2 _ i (Or.inr hev)]
  · simp [hev]

/-- Attempts that agree up to hidden points have the same trace. -/
theorem Protocol.Attempt.HidAgree.trace_eq {a₁ a₂ : G.Attempt} (h : a₁.HidAgree a₂)
    (v : Fin G.μ → G.Ch) : a₁.trace v = a₂.trace v := by
  obtain ⟨hp, hs, hk⟩ := h
  simp only [Protocol.Attempt.trace, Protocol.Attempt.evEntries, Protocol.Attempt.pubEntries,
    Protocol.Attempt.entries, hs]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [← hp]
    refine List.map_congr_left fun i hi => Prod.ext (hk v i (Or.inr ?_)) rfl
    simp only [List.mem_filter, Bool.and_eq_true] at hi
    exact hi.2.1
  · rw [← hp]
    refine List.map_congr_left fun i hi => Prod.ext (hk v i (Or.inl ?_)) rfl
    simp only [List.mem_filter, Bool.and_eq_true] at hi
    exact hi.2.2

/-- Two attempts agree up to hidden points at the values `e`: the same point at every evaluated
entry for all values and, at the values `v` that the first attempt takes from `e` against any
oracle, the same public marks, the same answer and the same point at every public entry. -/
def Protocol.Attempt.HidAgreeAt (e : Fin G.μ → G.Ch) (a₁ a₂ : G.Attempt) : Prop :=
  (∀ v i, G.ev i = true → a₁.key v i = a₂.key v i) ∧
    ∀ look, a₁.pub (a₁.vals look e) = a₂.pub (a₁.vals look e) ∧
      a₁.sign (a₁.vals look e) = a₂.sign (a₁.vals look e) ∧
      ∀ i, a₁.pub (a₁.vals look e) i = true →
        a₁.key (a₁.vals look e) i = a₂.key (a₁.vals look e) i

/-- Agreement up to hidden points at `e` is reflexive. -/
theorem Protocol.Attempt.HidAgreeAt.refl (e : Fin G.μ → G.Ch) (a : G.Attempt) :
    a.HidAgreeAt e a :=
  ⟨fun _ _ _ => rfl, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩

/-- Attempts that agree up to hidden points at `e` take the same values from `e`. -/
theorem Protocol.Attempt.HidAgreeAt.vals_eq {e : Fin G.μ → G.Ch} {a₁ a₂ : G.Attempt}
    (h : a₁.HidAgreeAt e a₂) (look : G.Key → Option G.Ch) :
    a₁.vals look e = a₂.vals look e := by
  unfold Protocol.Attempt.vals
  refine effVec_unique _ a₂.key a₂.key_causal e _ fun i => ?_
  change effVal _ a₁.key e i = _
  rw [effVal_eq _ a₁.key a₁.key_causal e i]
  by_cases hev : G.ev i = true
  · simp only [hev, ite_true]
    rw [h.1 _ i hev]
  · simp [hev]

/-- Agreement up to hidden points at `e` is symmetric. -/
theorem Protocol.Attempt.HidAgreeAt.symm {e : Fin G.μ → G.Ch} {a₁ a₂ : G.Attempt}
    (h : a₁.HidAgreeAt e a₂) : a₂.HidAgreeAt e a₁ := by
  refine ⟨fun v i hi => (h.1 v i hi).symm, fun look => ?_⟩
  rw [← h.vals_eq look]
  obtain ⟨hp, hs, hk⟩ := h.2 look
  refine ⟨hp.symm, hs.symm, fun i hi => (hk i ?_).symm⟩
  rw [hp]
  exact hi

/-- Attempts that agree up to hidden points at `e` have the same trace at the values taken
from `e`. -/
theorem Protocol.Attempt.HidAgreeAt.trace_eq {e : Fin G.μ → G.Ch} {a₁ a₂ : G.Attempt}
    (h : a₁.HidAgreeAt e a₂) (look : G.Key → Option G.Ch) :
    a₁.trace (a₁.vals look e) = a₂.trace (a₁.vals look e) := by
  obtain ⟨hk, hv⟩ := h
  obtain ⟨hp, hs, hpk⟩ := hv look
  simp only [Protocol.Attempt.trace, Protocol.Attempt.evEntries, Protocol.Attempt.pubEntries,
    Protocol.Attempt.entries, hs]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [← hp]
    refine List.map_congr_left fun i hi => Prod.ext (hk _ i ?_) rfl
    simp only [List.mem_filter, Bool.and_eq_true] at hi
    exact hi.2.1
  · rw [← hp]
    refine List.map_congr_left fun i hi => Prod.ext (hpk i ?_) rfl
    simp only [List.mem_filter, Bool.and_eq_true] at hi
    exact hi.2.2

/-- Attempts that agree up to hidden points agree up to hidden points at all values. -/
theorem Protocol.Attempt.HidAgree.hidAgreeAt {a₁ a₂ : G.Attempt} (h : a₁.HidAgree a₂)
    (e : Fin G.μ → G.Ch) : a₁.HidAgreeAt e a₂ :=
  ⟨fun v i hi => h.2.2 v i (Or.inr hi),
    fun _ => ⟨congrFun h.1 _, congrFun h.2.1 _, fun i hi => h.2.2 _ i (Or.inl hi)⟩⟩

/-- Two samplers are coupled up to hidden points at the pair `xw`: for every message and values,
a joint distribution of attempts with the two samplers as marginals whose pairs agree up to
hidden points at the values. -/
def Protocol.HidCoupledAt (C₁ C₂ : G.Sampler) (xw : G.Stmt × G.Wit) : Prop :=
  ∀ m e, ∃ Q : PMF (G.Attempt × G.Attempt), Q.map Prod.fst = C₁ xw m e ∧
    Q.map Prod.snd = C₂ xw m e ∧ ∀ p ∈ Q.support, p.1.HidAgreeAt e p.2

/-- A sampler is coupled with itself up to hidden points. -/
theorem Protocol.HidCoupledAt.refl (C : G.Sampler) (xw : G.Stmt × G.Wit) :
    G.HidCoupledAt C C xw := fun m e =>
  ⟨(C xw m e).map fun a => (a, a), by rw [PMF.map_comp]; exact PMF.map_id _,
    by rw [PMF.map_comp]; exact PMF.map_id _,
    fun p hp => by
      simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨a, -, rfl⟩ := hp
      exact Protocol.Attempt.HidAgreeAt.refl e a⟩

/-- Coupling up to hidden points is symmetric. -/
theorem Protocol.HidCoupledAt.symm {C₁ C₂ : G.Sampler} {xw : G.Stmt × G.Wit}
    (h : G.HidCoupledAt C₁ C₂ xw) : G.HidCoupledAt C₂ C₁ xw := fun m e => by
  obtain ⟨Q, h1, h2, h3⟩ := h m e
  refine ⟨Q.map Prod.swap, by rw [PMF.map_comp]; exact h2, by rw [PMF.map_comp]; exact h1,
    fun p hp => ?_⟩
  simp only [PMF.support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (h3 q hq).symm

end HidAgree

section RejEq

variable {G : Protocol}

/-- Two tables that agree up to the hidden entries. -/
def Protocol.Tables.RejEq (t₁ t₂ : G.Tables) : Prop :=
  t₁.hash = t₂.hash ∧ t₁.prog = t₂.prog ∧ t₁.signed = t₂.signed

/-- Tables that agree up to the hidden entries differ only in `rej`. -/
theorem Protocol.Tables.RejEq.eq_setRej {t₁ t₂ : G.Tables} (h : t₁.RejEq t₂) :
    t₁ = { t₂ with rej := t₁.rej } := by
  obtain ⟨h1, h2, h3⟩ := h
  cases t₁
  cases t₂
  simp_all

/-- Tables that agree up to the hidden entries have the same visible oracle. -/
theorem Protocol.Tables.RejEq.lookup_eq {t₁ t₂ : G.Tables} (h : t₁.RejEq t₂) :
    t₁.lookup = t₂.lookup := by
  unfold Protocol.Tables.lookup
  rw [h.1, h.2.1]

/-- Two outcomes related up to the flag: one of them has the flag set, or they have the same
answer and tables that agree up to the hidden entries. -/
def FlagRel {β : Type} (o₁ o₂ : β × (G.Tables × Bool)) : Prop :=
  o₁.2.2 = true ∨ o₂.2.2 = true ∨ (o₁.1 = o₂.1 ∧ o₁.2.1.RejEq o₂.2.1)

/-- Two tests on outcomes coupled through the flag: the first vanishes and the second is `1`
on outcomes with the flag set, the first is at most `1`, and on outcomes with the flag cleared
and tables that agree up to the hidden entries the first is at most the second. -/
structure FlagCoupledTests {β : Type} (F₁ F₂ : β × (G.Tables × Bool) → ℝ≥0∞) : Prop where
  /-- The first test vanishes when the flag is set. -/
  zero : ∀ a t, F₁ (a, (t, true)) = 0
  /-- The second test is `1` when the flag is set. -/
  one : ∀ a t, F₂ (a, (t, true)) = 1
  /-- The first test is at most `1`. -/
  le_one : ∀ o, F₁ o ≤ 1
  /-- With the flag cleared, the first test is at most the second up to the hidden entries. -/
  rel : ∀ a t₁ t₂, t₁.RejEq t₂ → F₁ (a, (t₁, false)) ≤ F₂ (a, (t₂, false))

/-- Coupled tests compare outcomes related up to the flag. -/
theorem FlagCoupledTests.le_of_rel {β : Type} {F₁ F₂ : β × (G.Tables × Bool) → ℝ≥0∞}
    (hF : FlagCoupledTests F₁ F₂) {o₁ o₂ : β × (G.Tables × Bool)} (h : FlagRel o₁ o₂) :
    F₁ o₁ ≤ F₂ o₂ := by
  obtain ⟨a₁, t₁, b₁⟩ := o₁
  obtain ⟨a₂, t₂, b₂⟩ := o₂
  rcases h with h | h | ⟨rfl, h⟩
  · simp only at h
    subst h
    rw [hF.zero]
    exact zero_le
  · simp only at h
    subst h
    rw [hF.one]
    exact hF.le_one _
  · cases b₁ with
    | true => rw [hF.zero]; exact zero_le
    | false =>
      cases b₂ with
      | true => rw [hF.one]; exact hF.le_one _
      | false => exact hF.rel _ _ _ h

/-- Expectations under images of one distribution by two maps whose values are related
pointwise. -/
theorem tsum_map_le_of_forall {γ β : Type} (Q : PMF γ) (g₁ g₂ : γ → β) (F₁ F₂ : β → ℝ≥0∞)
    (h : ∀ q ∈ Q.support, F₁ (g₁ q) ≤ F₂ (g₂ q)) :
    ∑' y, (Q.map g₁) y * F₁ y ≤ ∑' y, (Q.map g₂) y * F₂ y := by
  rw [tsum_map_mul', tsum_map_mul']
  refine tsum_le_tsum fun q => ?_
  by_cases hq : Q q = 0
  · simp [hq]
  · exact mul_le_mul_right (h q ((PMF.mem_support_iff _ _).mpr hq)) _

/-- Answering the same trace from tables that agree up to the hidden entries. -/
theorem traceOut_rejEq {t₁ t₂ : G.Tables} (h : t₁.RejEq t₂) (b : Bool) (m : G.Msg)
    (tr : G.Trace) :
    (traceOut t₁ b m tr).1 = (traceOut t₂ b m tr).1 ∧
      (traceOut t₁ b m tr).2.1.RejEq (traceOut t₂ b m tr).2.1 ∧
      (traceOut t₁ b m tr).2.2 = (traceOut t₂ b m tr).2.2 := by
  rw [h.eq_setRej, traceOut_setRej]
  exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- Signing answers of attempts that agree up to hidden points from tables that agree up to the
hidden entries are related up to the flag. -/
theorem attSignOut_flagRel {t₁ t₂ : G.Tables} (ht : t₁.RejEq t₂) {a₁ a₂ : G.Attempt}
    {e : Fin G.μ → G.Ch} (ha : a₁.HidAgreeAt e a₂) (m : G.Msg) :
    FlagRel (attSignOut t₁ false m e a₁) (attSignOut t₂ false m e a₂) := by
  cases h₁ : (attSignOut t₁ false m e a₁).2.2
  · cases h₂ : (attSignOut t₂ false m e a₂).2.2
    · refine Or.inr (Or.inr ?_)
      obtain ⟨-, f1, f2⟩ := fresh_of_attSignOut t₁ false m e a₁ h₁
      obtain ⟨-, g1, g2⟩ := fresh_of_attSignOut t₂ false m e a₂ h₂
      rw [attSignOut_of_fresh t₁ false m e a₁ f1 f2, attSignOut_of_fresh t₂ false m e a₂ g1 g2]
      have htr : a₁.trace (a₁.vals t₁.lookup e) = a₂.trace (a₂.vals t₂.lookup e) := by
        rw [ht.lookup_eq, ← ha.vals_eq t₂.lookup, ha.trace_eq t₂.lookup]
      obtain ⟨o1, o2, -⟩ := traceOut_rejEq ht false m (a₂.trace (a₂.vals t₂.lookup e))
      rw [htr]
      exact ⟨o1, o2⟩
    · exact Or.inr (Or.inl h₂)
  · exact Or.inl h₁

end RejEq

section HybRun

variable {G : Protocol} {α : Type}

/-- The flag of a transition of the hybrid oracle stays set. -/
theorem hybStep_flag (Ds : ℕ → G.Sampler) (xw : G.Stmt × G.Wit) (t : G.Tables) (d : G.Query)
    (o : G.Answer × (G.Tables × Bool))
    (ho : o ∈ (toOracle (hybStep Ds xw) (t, true) d).support) : o.2.2 = true := by
  cases d with
  | inl k => exact realStep_flag xw t (.inl k) o ho
  | inr m =>
    simp only [toOracle, hybStep, hybStepOf, Step.toPMF, attSign, PMF.mem_support_bind_iff,
      PMF.support_map, Set.mem_image] at ho
    obtain ⟨e, _, a, _, rfl⟩ := ho
    simp [attSignOut]

/-- A run of the hybrid oracle started with the flag set gives every test of `offFlag` the
value `0`. -/
theorem run_hyb_offFlag_true (Ds : ℕ → G.Sampler) (xw : G.Stmt × G.Wit)
    (A : OracleAdv G.Query G.Answer α) (t : G.Tables) (g : α × (G.Tables × Bool) → ℝ≥0∞) :
    ∑' y, OracleAdv.run (toOracle (hybStep Ds xw)) A (t, true) y * offFlag g y = 0 := by
  refine tsum_eq_zero_iff.mpr fun y => ?_
  obtain ⟨a, t', fl⟩ := y
  cases fl with
  | true => simp [offFlag]
  | false =>
    rw [OracleAdv.run_flag_apply_false_of_true _ (fun t d r t' =>
      (PMF.apply_eq_zero_iff _ _).mpr fun hx => Bool.noConfusion (hybStep_flag Ds xw t d _ hx)),
      zero_mul]

/-- The test `g` on outcomes with the flag cleared, `1` on the others. -/
def onFlag {β σ : Type} (g : β × (σ × Bool) → ℝ≥0∞) (y : β × (σ × Bool)) : ℝ≥0∞ :=
  if y.2.2 = true then 1 else g y

/-- A run of the hybrid oracle started with the flag set gives every test of `onFlag` the
value `1`. -/
theorem run_hyb_onFlag_true (Ds : ℕ → G.Sampler) (xw : G.Stmt × G.Wit)
    (A : OracleAdv G.Query G.Answer α) (t : G.Tables) (g : α × (G.Tables × Bool) → ℝ≥0∞) :
    ∑' y, OracleAdv.run (toOracle (hybStep Ds xw)) A (t, true) y * onFlag g y = 1 := by
  rw [← PMF.tsum_coe (OracleAdv.run (toOracle (hybStep Ds xw)) A (t, true))]
  refine tsum_congr fun y => ?_
  obtain ⟨a, t', fl⟩ := y
  cases fl with
  | true => simp [onFlag]
  | false =>
    rw [OracleAdv.run_flag_apply_false_of_true _ (fun t d r t' =>
      (PMF.apply_eq_zero_iff _ _).mpr fun hx => Bool.noConfusion (hybStep_flag Ds xw t d _ hx)),
      zero_mul]

/-- **One transition up to the flag.** For sampler families coupled up to hidden points and
tables that agree up to the hidden entries, with the flag cleared, a test of one transition of
the first hybrid oracle is at most the coupled test of one transition of the second. -/
theorem hybStep_coupled_le (Ds₁ Ds₂ : ℕ → G.Sampler) (xw : G.Stmt × G.Wit)
    (hD : ∀ n, G.HidCoupledAt (Ds₁ n) (Ds₂ n) xw) {t₁ t₂ : G.Tables} (ht : t₁.RejEq t₂)
    (d : G.Query) {F₁ F₂ : G.Answer × (G.Tables × Bool) → ℝ≥0∞} (hF : FlagCoupledTests F₁ F₂) :
    ∑' o, toOracle (hybStep Ds₁ xw) (t₁, false) d o * F₁ o ≤
      ∑' o, toOracle (hybStep Ds₂ xw) (t₂, false) d o * F₂ o := by
  cases d with
  | inl k =>
    simp only [toOracle, hybStep, hybStepOf, realHashStep]
    rw [ht.lookup_eq]
    cases hl : t₂.lookup k with
    | some c =>
      simp only [Step.toPMF, tsum_pure_mul]
      exact hF.rel _ _ _ ht
    | none =>
      cases hr₁ : lookupIn t₁.rej k with
      | some c =>
        simp only [Step.toPMF, tsum_pure_mul, hF.zero]
        exact zero_le
      | none =>
        cases hr₂ : lookupIn t₂.rej k with
        | some c =>
          simp only [Step.toPMF, tsum_pure_mul, hF.one]
          refine le_trans (tsum_le_tsum fun o => mul_le_mul_right (hF.le_one o) _) ?_
          simp only [mul_one, PMF.tsum_coe, le_refl]
        | none =>
          simp only [Step.toPMF]
          exact tsum_map_le_of_forall _ _ _ F₁ F₂ fun c _ =>
            hF.rel _ _ _ ⟨congrArg (· ++ [(k, c)]) ht.1, ht.2.1, ht.2.2⟩
  | inr m =>
    simp only [toOracle, hybStep, hybStepOf, Step.toPMF, attSign, tsum_bind_mul]
    rw [ht.2.2]
    refine tsum_le_tsum fun e => mul_le_mul_right ?_ _
    obtain ⟨Q, h1, h2, h3⟩ := hD t₂.signed.length m e
    rw [← h1, ← h2, PMF.map_comp, PMF.map_comp]
    exact tsum_map_le_of_forall Q _ _ F₁ F₂ fun q hq =>
      hF.le_of_rel (attSignOut_flagRel ht (h3 q hq) m)

/-- **Runs up to the flag.** For sampler families coupled up to hidden points, tables that agree
up to the hidden entries and a test `g` with values in `[0, 1]` that does not read the hidden
entries, the test on the outcomes of the first hybrid run with the flag cleared is at most the
test on the second run with the outcomes with the flag set counted as `1`. -/
theorem run_hyb_offFlag_le (Ds₁ Ds₂ : ℕ → G.Sampler) (xw : G.Stmt × G.Wit)
    (hD : ∀ n, G.HidCoupledAt (Ds₁ n) (Ds₂ n) xw) (A : OracleAdv G.Query G.Answer α)
    (g : α × (G.Tables × Bool) → ℝ≥0∞) (hg : ∀ y, g y ≤ 1) (hgr : RejInsensitive g)
    (t₁ t₂ : G.Tables) (ht : t₁.RejEq t₂) :
    ∑' y, OracleAdv.run (toOracle (hybStep Ds₁ xw)) A (t₁, false) y * offFlag g y ≤
      ∑' y, OracleAdv.run (toOracle (hybStep Ds₂ xw)) A (t₂, false) y * onFlag g y := by
  induction A generalizing t₁ t₂ with
  | ret a =>
    simp only [OracleAdv.run_ret, tsum_pure_mul, offFlag, onFlag]
    have h := hgr (a, (t₂, false)) t₁.rej
    simp only [setRej] at h
    rw [← ht.eq_setRej] at h
    simp [h]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, tsum_bind_mul]
    exact tsum_le_tsum fun b => mul_le_mul_right (ih b t₁ t₂ ht) _
  | query d k ih =>
    simp only [OracleAdv.run_query, tsum_bind_mul]
    refine hybStep_coupled_le Ds₁ Ds₂ xw hD ht d
      (F₁ := fun o => ∑' y, OracleAdv.run (toOracle (hybStep Ds₁ xw)) (k o.1) o.2 y * offFlag g y)
      (F₂ := fun o => ∑' y, OracleAdv.run (toOracle (hybStep Ds₂ xw)) (k o.1) o.2 y * onFlag g y)
      ⟨fun a t => run_hyb_offFlag_true Ds₁ xw (k a) t g,
        fun a t => run_hyb_onFlag_true Ds₂ xw (k a) t g, fun o => ?_,
        fun a t₁ t₂ h => ih a t₁ t₂ h⟩
    calc _ ≤ ∑' y, OracleAdv.run (toOracle (hybStep Ds₁ xw)) (k o.1) o.2 y * 1 :=
          tsum_le_tsum fun y => mul_le_mul_right ((offFlag_le g y).trans (hg y)) _
      _ = 1 := by simp

end HybRun

section HybGame

variable {G : Protocol}

/-- The probability that the run of the hybrid game whose signing query `j` uses `D'` for
`j < k`, `C` for `j = k` and `D` for `j > k` sets the flag: a hash query at a hidden point, a
hidden entry at a defined point or an evaluated public entry at a hidden point. -/
noncomputable def hybFlagProb (D D' C : G.Sampler) (k : ℕ) {qH qS : ℕ}
    (A : G.Adversary qH qS) : ℝ≥0∞ :=
  ∑' xw, G.gen xw *
    (OracleAdv.run (toOracle (hybStep (fun n => if n < k then D' else if n = k then C else D)
      xw)) (withVerify xw.1 (A.run xw.1)) (Protocol.Tables.empty, false)).toOuterMeasure
      {y | y.2.2 = true}

/-- Winning or setting the flag in the first hybrid run has probability at most the same in the
second run plus the probability that the first run sets the flag. -/
theorem run_hyb_winsOrFlag_le (Ds₁ Ds₂ : ℕ → G.Sampler) (xw : G.Stmt × G.Wit)
    (hD : ∀ n, G.HidCoupledAt (Ds₁ n) (Ds₂ n) xw) (A : OracleAdv G.Query G.Answer G.Forgery)
    (t : G.Tables) (x : G.Stmt) :
    (OracleAdv.run (toOracle (hybStep Ds₁ xw)) A (t, false)).toOuterMeasure
        {y | winsOrFlag x y = true} ≤
      (OracleAdv.run (toOracle (hybStep Ds₂ xw)) A (t, false)).toOuterMeasure
        {y | winsOrFlag x y = true} +
      (OracleAdv.run (toOracle (hybStep Ds₁ xw)) A (t, false)).toOuterMeasure
        {y | y.2.2 = true} := by
  set g : G.Forgery × (G.Tables × Bool) → ℝ≥0∞ := fun y => if wins x y = true then 1 else 0
  have hg : ∀ y, g y ≤ 1 := fun y => by simp only [g]; split_ifs <;> simp
  have hgr : RejInsensitive g := fun _ _ => rfl
  have hon : ∀ y, onFlag g y = if winsOrFlag x y = true then 1 else 0 := fun y => by
    by_cases hf : y.2.2 = true <;> by_cases hw : wins x y = true <;>
      simp [onFlag, g, winsOrFlag, hf, hw]
  rw [toOuterMeasure_eq_tsum_ite, toOuterMeasure_eq_tsum_ite, toOuterMeasure_eq_tsum_ite]
  calc _ ≤ ∑' y, OracleAdv.run (toOracle (hybStep Ds₁ xw)) A (t, false) y *
          (offFlag g y + if y.2.2 = true then 1 else 0) := by
        refine tsum_le_tsum fun y => mul_le_mul_right ?_ _
        by_cases hf : y.2.2 = true <;> by_cases hw : wins x y = true <;>
          simp [offFlag, g, winsOrFlag, hf, hw]
    _ = ∑' y, OracleAdv.run (toOracle (hybStep Ds₁ xw)) A (t, false) y * offFlag g y +
          ∑' y, OracleAdv.run (toOracle (hybStep Ds₁ xw)) A (t, false) y *
            (if y.2.2 = true then 1 else 0) := by
        simp only [mul_add]
        rw [tsum_add]
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        refine (run_hyb_offFlag_le Ds₁ Ds₂ xw hD A g hg hgr t t ⟨rfl, rfl, rfl⟩).trans
          (le_of_eq ?_)
        simp only [hon]

/-- The sampler families of the hybrid game at two challenge samplers coupled up to hidden
points are coupled up to hidden points. -/
theorem hidCoupledAt_hybSamplers (D D' C₁ C₂ : G.Sampler) (k : ℕ) (xw : G.Stmt × G.Wit)
    (hC : G.HidCoupledAt C₁ C₂ xw) (n : ℕ) :
    G.HidCoupledAt (if n < k then D' else if n = k then C₁ else D)
      (if n < k then D' else if n = k then C₂ else D) xw := by
  split_ifs
  · exact Protocol.HidCoupledAt.refl D' xw
  · exact hC
  · exact Protocol.HidCoupledAt.refl D xw

/-- **The hybrid term at samplers coupled up to hidden points.** For two challenge samplers
coupled up to hidden points at every generated pair, the advantage of the `k`-th hybrid
distinguisher with the predicate `winsOrFlag` between their challenge oracles is at most the
probabilities that the two hybrid runs set the flag. -/
theorem Protocol.advantage_chalGame_hidCoupled (C₁ C₂ D D' : G.Sampler) (k : ℕ) {qH qS : ℕ}
    (A : G.Adversary qH qS) (hC : ∀ xw ∈ G.gen.support, G.HidCoupledAt C₁ C₂ xw) :
    Advantage (chalGame C₁ (hybDistBy winsOrFlag D D' k A))
        (chalGame C₂ (hybDistBy winsOrFlag D D' k A)) ≤
      hybFlagProb D D' C₁ k A + hybFlagProb D D' C₂ k A := by
  have key : ∀ (E₁ E₂ : G.Sampler), (∀ xw ∈ G.gen.support, G.HidCoupledAt E₁ E₂ xw) →
      prTrue (chalGame E₁ (hybDistBy winsOrFlag D D' k A)) Heap.empty ≤
        prTrue (chalGame E₂ (hybDistBy winsOrFlag D D' k A)) Heap.empty +
          hybFlagProb D D' E₁ k A := by
    intro E₁ E₂ hE
    rw [chalGame_hybDistBy, chalGame_hybDistBy, prTrue_gameDistBy, prTrue_gameDistBy,
      hybFlagProb, ← tsum_add]
    refine tsum_le_tsum fun xw => ?_
    rw [← mul_add]
    by_cases hxw : xw ∈ G.gen.support
    · exact mul_le_mul_right (run_hyb_winsOrFlag_le _ _ xw
        (hidCoupledAt_hybSamplers D D' E₁ E₂ k xw (hE xw hxw)) _ _ _) _
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hxw]
  have h12 := key C₁ C₂ hC
  have h21 := key C₂ C₁ fun xw hxw => (hC xw hxw).symm
  unfold Advantage
  exact sup_le ((tsub_le_iff_left.mpr h12).trans le_self_add)
    ((tsub_le_iff_left.mpr h21).trans le_add_self)

end HybGame

end CatCrypt.Crypto.FiatShamirROM
