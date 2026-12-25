/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHTreeHops

/-!
# Signer hybrids with the computational hops first

The hybrid term of `SignerHybridHidden` between two samplers coupled up to hidden points is
bounded by the probabilities that the two hybrid runs set the flag, and a run sets the flag
when a hash query lands on a hidden point of any signing query of the run. When the hidden
points of a sampler are hidden only computationally (a seed whose expansion the trace
determines), these probabilities have no statistical bound.

This file states the hop in a form whose term is the output of a distinguisher. Two attempt
laws are coupled up to hidden points with the hidden points of the first in a set `S` of points
(`HidHitCoupled`). The runs of the hybrid distinguisher at the two laws then agree until a
point of `S` enters the tables of the second run or the second run sets the flag: the flags of
all other signing queries are the same in both runs. So the probability that the first run wins
or sets the flag is at most the probability that the second run wins, sets the flag or ends
with a point of `S` in its tables (`prTrue_slotRedW_le_hit`). The second run reads the hidden
points of the first law nowhere, so the term `hitBy S` is the output of a distinguisher on the
data of the second law, and a computational assumption on these data bounds it.

The order of the hops for a signer whose hidden points are computationally hidden is then:
the oracle-level computational hops on all signing queries (hybrids of
`Protocol.attAdvantageBy_le_hybrid` whose terms are advantages of reductions), the hop of this
file to a sampler with fresh hidden points, and the remaining oracle-level hops. No term is a
flag probability of a run.

## Main definitions

* `hitBy`, `winsOrFlagOrHit` — the tables hold a point of `S`; the forgery wins, the flag is
  set or the tables hold a point of `S`
* `HidHitCoupled` — two attempt laws coupled up to hidden points, with the hidden points of
  the first in `S`

## Main statements

* `Protocol.attAdvantageBy_le_hybrid` — the one-sided hybrid over the signing queries
* `prTrue_chalGame_slotSampler` — the challenge game of a slot sampler as a mixture over the
  slots and the data
* `prTrue_slotRedW_le_hit` — the hop at fixed data
* `prTrue_chalGame_slotSampler_le_hit` — the hop between two slot samplers with coupled laws

## References

* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023, proof of Theorem 5 (hybrids of the signing oracle).
* M. Bellare, P. Rogaway, *The security of triple encryption and a framework for code-based
  game-playing proofs*, EUROCRYPT 2006, Lemma 2 (identical-until-bad games).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto OracleForking
open scoped ENNReal

/-- The probability of the first game is at most that of the second plus their advantage. -/
theorem prTrue_le_add_advantage (G₀ G₁ : SPComp Bool) :
    prTrue G₀ Heap.empty ≤ prTrue G₁ Heap.empty + Advantage G₀ G₁ := by
  unfold Advantage
  exact le_tsub_add.trans (by rw [add_comm]; exact add_le_add le_rfl le_sup_left)

section Hit

variable {G : Protocol}

open Classical in
/-- The tables of the outcome hold a point of the set `S x`, among the entries of hash queries,
the public entries and the hidden entries. -/
noncomputable def hitBy (S : G.Stmt → Set G.Key) (x : G.Stmt)
    (y : G.Forgery × (G.Tables × Bool)) : Bool :=
  decide (∃ k ∈ y.2.1.keys, k ∈ S x)

/-- The forgery wins, the flag is set or the tables hold a point of `S x`. -/
noncomputable def winsOrFlagOrHit (S : G.Stmt → Set G.Key) (x : G.Stmt)
    (y : G.Forgery × (G.Tables × Bool)) : Bool :=
  winsOrFlag x y || hitBy S x y

/-- Two attempt laws are coupled up to hidden points at the values `e`, and for each coupled
pair either the hidden points of the two attempts are equal or every hidden point of the first
attempt is equal to that of the second or in `S`. -/
def HidHitCoupled (c₁ c₂ : PMF G.Attempt) (e : Fin G.μ → G.Ch) (S : Set G.Key) : Prop :=
  ∃ Q : PMF (G.Attempt × G.Attempt), Q.map Prod.fst = c₁ ∧ Q.map Prod.snd = c₂ ∧
    ∀ p ∈ Q.support, Protocol.Attempt.HidAgreeAt e p.1 p.2 ∧
      ∀ v j, p.1.pub v j = false → p.1.key v j = p.2.key v j ∨ p.1.key v j ∈ S

/-- **The one-sided hybrid over the signing queries.** When the `k`-th hybrid distinguisher
outputs `true` at `D` with probability at most that at `D'` plus `δ k`, the advantage at `D`
is at most the advantage at `D'` plus the sum of the `δ k` over the signing queries. -/
theorem Protocol.attAdvantageBy_le_hybrid
    (P : G.Stmt → G.Forgery × (G.Tables × Bool) → Bool) (D D' : G.Sampler) {qH qS : ℕ}
    (A : G.Adversary qH qS) (δ : ℕ → ℝ≥0∞)
    (h : ∀ k < qS, prTrue (chalGame D (hybDistBy P D D' k A)) Heap.empty ≤
      prTrue (chalGame D' (hybDistBy P D D' k A)) Heap.empty + δ k) :
    attAdvantageBy P D A ≤ attAdvantageBy P D' A + ∑ k ∈ Finset.range qS, δ k := by
  have h0 : hybGameBy P D D' 0 A = attGameBy P D A := by
    unfold hybGameBy hybGameByOf attGameBy
    simp only [Nat.not_lt_zero, ite_false, hybStepOf_const]
    rw [attStepOf_attSign]
  have hq : hybGameBy P D D' qS A = attGameBy P D' A := by
    rw [← attGameByOf_attSign]
    unfold hybGameBy hybGameByOf attGameByOf gameDistBy
    congr 2
    funext xw
    rw [run_hybStepOf_of_le attSign_recordsSigned D D' xw _ (qH + G.V) qS qS
      (isQueryBound₂_withVerify xw.1 _ qH qS (A.isQueryBound xw.1)) _
      (by simp [Protocol.Tables.empty])]
  have step : ∀ n ≤ qS, prTrue (hybGameBy P D D' 0 A) Heap.empty ≤
      prTrue (hybGameBy P D D' n A) Heap.empty + ∑ k ∈ Finset.range n, δ k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hk := h n (by omega)
      rw [chalGame_hybDistBy_left, chalGame_hybDistBy_right] at hk
      rw [Finset.sum_range_succ, ← add_assoc]
      calc _ ≤ _ := ih (by omega)
        _ ≤ (prTrue (hybGameBy P D D' (n + 1) A) Heap.empty + δ n) +
            ∑ k ∈ Finset.range n, δ k := by gcongr
        _ = _ := by rw [add_right_comm]
  have := step qS le_rfl
  rw [h0, hq] at this
  exact this


/-- The point of a table entry is defined in the tables. -/
theorem lookupAll_isSome_of_mem_keys {t : G.Tables} {k : G.Key} (hk : k ∈ t.keys) :
    (t.lookupAll k).isSome := by
  obtain ⟨p, hp, rfl⟩ := Protocol.Tables.mem_keys.mp hk
  have a1 : p ∈ t.prog → (lookupIn t.prog p.1).isSome := fun h =>
    lookupIn_isSome_of_mem (List.mem_map.mpr ⟨p, h, rfl⟩)
  have a2 : p ∈ t.hash → (lookupIn t.hash p.1).isSome := fun h =>
    lookupIn_isSome_of_mem (List.mem_map.mpr ⟨p, h, rfl⟩)
  have a3 : p ∈ t.rej → (lookupIn t.rej p.1).isSome := fun h =>
    lookupIn_isSome_of_mem (List.mem_map.mpr ⟨p, h, rfl⟩)
  unfold Protocol.Tables.lookupAll Protocol.Tables.lookup
  rcases hp with hp | hp | hp
  · have := a1 hp
    cases h : lookupIn t.prog p.1 <;> simp_all
  · have := a2 hp
    cases h : lookupIn t.hash p.1 <;> cases h' : lookupIn t.prog p.1 <;> simp_all
  · have := a3 hp
    cases h : lookupIn t.rej p.1 <;> cases h' : (lookupIn t.prog p.1).or (lookupIn t.hash p.1) <;>
      simp_all

/-- The values of an attempt against the oracle with the hidden entries are the values against
the visible oracle when the two agree at the evaluated points. -/
theorem vals_lookupAll_eq_of_agree (t : G.Tables) (e : Fin G.μ → G.Ch) (a : G.Attempt)
    (h : ∀ i, G.ev i = true →
      t.lookupAll (a.key (a.vals t.lookup e) i) = t.lookup (a.key (a.vals t.lookup e) i)) :
    a.vals t.lookupAll e = a.vals t.lookup e := by
  refine effVec_congr _ _ a.key_causal e _ fun i => ?_
  change (if G.ev i then t.lookupAll else fun _ => none) (a.key (a.vals t.lookup e) i) =
    (if G.ev i then t.lookup else fun _ => none) (a.key (a.vals t.lookup e) i)
  cases hev : G.ev i
  · rfl
  · simp only [ite_true]
    exact h i hev

end Hit

section SlotHit

variable {G : Protocol} {ι Dat : Type} [Fintype ι] [DecidableEq ι]

/-- **The challenge game of a slot sampler as a mixture.** For a slot that depends on the
values only and a distinguisher with at most one query, the probability of the challenge game
is the average over the slots `i` and the data `z` of the law of `i` of the probability of
`slotRedW` at `i` and `z`. -/
theorem prTrue_chalGame_slotSampler (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ : ι → PMF Dat) (B : G.ChalDist) (hB : ∀ xw, (B xw).IsQueryBound 1) :
    prTrue (chalGame (slotSampler (fun _ _ e => sl e) att Λ) B) Heap.empty =
      ∑ i, slotWt sl i * ∑' z, Λ i z * prTrue (slotRedW sl att B i z) Heap.empty := by
  have hG : chalGame (slotSampler (fun _ _ e => sl e) att Λ) B =
      liftPMF ((slotWt sl).bind fun i => (Λ i).bind fun z => G.gen.bind fun xw =>
        (OracleAdv.run (slotOracle sl att i z xw) (B xw) ()).map Prod.fst) := by
    unfold chalGame
    congr 1
    have hx : ∀ xw, (OracleAdv.run (chalOracle (slotSampler (fun _ _ e => sl e) att Λ) xw)
        (B xw) ()).map Prod.fst = ((slotWt sl).bind fun i => (Λ i).map (Prod.mk i)).bind
          fun p => (OracleAdv.run (slotOracle sl att p.1 p.2 xw) (B xw) ()).map Prod.fst := by
      intro xw
      rw [MPCitH.run_mix_of_isQueryBound_one _ _ _
        (fun u q => chalOracle_slotSampler sl att Λ xw u q) (hB xw), PMF.map_bind]
    simp only [hx]
    rw [PMF.bind_comm G.gen]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hG, prTrue_liftPMF, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold slotRedW
  grind [prTrue_liftPMF, PMF.bind_apply]

/-- The tables hold a point of `S'`. -/
noncomputable def hitSt (S' : Set G.Key) (t : G.Tables) : Bool :=
  open Classical in decide (∃ k ∈ t.keys, k ∈ S')

/-- Two states of the hybrid runs related up to a point of `S'`: both flags are cleared, the
tables agree up to the hidden entries, and every hidden entry of the first state is a point
defined in the second tables or a point of `S'`. -/
def HitAgr (S' : Set G.Key) (s₁ s₂ : G.Tables × Bool) : Prop :=
  s₁.2 = false ∧ s₂.2 = false ∧ s₁.1.RejEq s₂.1 ∧ ∀ p ∈ s₁.1.rej, p.1 ∈ s₂.1.keys ∨ p.1 ∈ S'

/-- **One signing step up to a point of `S`.** From tables that agree up to hidden entries,
the hidden entries of the first being points of the second tables or of `S`, the answers of two
attempts that agree up to hidden points at `e` either set the flag of the second, leave a point
of `S` in the second tables, or give the same answer from states related by `HitAgr`. -/
theorem attSignOut_hitRel {S : Set G.Key} {t₁ t₂ : G.Tables} (ht : t₁.RejEq t₂)
    (hrej : ∀ p ∈ t₁.rej, p.1 ∈ t₂.keys ∨ p.1 ∈ S) {a₁ a₂ : G.Attempt} {e : Fin G.μ → G.Ch}
    (ha : a₁.HidAgreeAt e a₂)
    (hH : ∀ v i, a₁.pub v i = false → a₁.key v i = a₂.key v i ∨ a₁.key v i ∈ S)
    (hr2 : (∀ v i, a₁.pub v i = false → a₁.key v i = a₂.key v i) ∨ ∀ p ∈ t₁.rej, p.1 ∈ t₂.keys)
    (m : G.Msg) :
    (attSignOut t₂ false m e a₂).2.2 = true ∨ hitSt S (attSignOut t₂ false m e a₂).2.1 = true ∨
      (HitAgr S (attSignOut t₁ false m e a₁).2 (attSignOut t₂ false m e a₂).2 ∧
        (attSignOut t₁ false m e a₁).1 = (attSignOut t₂ false m e a₂).1) := by
  by_cases hf₂ : (attSignOut t₂ false m e a₂).2.2 = true
  · exact Or.inl hf₂
  rw [Bool.not_eq_true] at hf₂
  obtain ⟨-, c1, c2⟩ := fresh_of_attSignOut t₂ false m e a₂ hf₂
  set w := a₂.vals t₂.lookup e with hwdef
  have hu₁ : a₁.vals t₁.lookup e = w := by rw [ht.lookup_eq]; exact ha.vals_eq _
  have hpub : a₁.pub w = a₂.pub w := by
    have := (ha.2 t₂.lookup).1
    rwa [ha.vals_eq] at this
  have hvals₂ : a₂.vals t₂.lookupAll e = w := by
    refine vals_lookupAll_eq_of_agree t₂ e a₂ (fun i hev => ?_)
    cases hp : a₂.pub w i
    · rw [c1 i hp, Protocol.lookup_eq_none_of_lookupAll (c1 i hp)]
    · exact Protocol.lookupAll_eq_lookup (c2 i hp hev)
  have hkey₂ : ∀ i, a₂.key w i ∈ (attSignOut t₂ false m e a₂).2.1.keys := fun i => by
    have := attSignOut_key t₂ false m e a₂ i
    rwa [hvals₂] at this
  have hhit : ∀ k, k ∈ S → k ∈ (attSignOut t₂ false m e a₂).2.1.keys →
      hitSt S (attSignOut t₂ false m e a₂).2.1 = true := fun k hk hmem => by
    simp only [hitSt, decide_eq_true_eq]
    exact ⟨k, hmem, hk⟩
  have hS' : ∀ k, (lookupIn t₁.rej k).isSome → t₂.lookupAll k = none → k ∈ S := fun k hk hl => by
    obtain ⟨p, hp, hpk⟩ := List.mem_map.mp (lookupIn_isSome_mem hk)
    rcases hrej p hp with h | h
    · rw [hpk] at h
      have := lookupAll_isSome_of_mem_keys h
      rw [hl] at this
      exact absurd this (by simp)
    · rwa [hpk] at h
  have hbad : ∀ i, G.ev i = true → t₁.lookup (a₂.key w i) = none →
      (lookupIn t₁.rej (a₂.key w i)).isSome → a₂.key w i ∈ S := fun i hev h1 h2 => by
    refine hS' _ h2 ?_
    have h1' : t₂.lookup (a₂.key w i) = none := by rw [← ht.lookup_eq]; exact h1
    cases hp : a₂.pub w i
    · exact c1 i hp
    · rw [Protocol.lookupAll_eq_lookup (c2 i hp hev), h1']
  by_cases hb : ∃ i, G.ev i = true ∧ t₁.lookup (a₂.key w i) = none ∧
      (lookupIn t₁.rej (a₂.key w i)).isSome
  · obtain ⟨i, hev, h1, h2⟩ := hb
    exact Or.inr (Or.inl (hhit _ (hbad i hev h1 h2) (hkey₂ i)))
  have hv₁ : a₁.vals t₁.lookupAll e = w := by
    refine (vals_lookupAll_eq_of_agree t₁ e a₁ (fun i hev => ?_)).trans hu₁
    rw [hu₁, ha.1 w i hev]
    refine Protocol.lookupAll_eq_lookup (fun hn => ?_)
    cases hr : lookupIn t₁.rej (a₂.key w i) with
    | none => rfl
    | some _ =>
      exact absurd ⟨i, hev, Option.isNone_iff_eq_none.mp hn, by rw [hr]; rfl⟩ hb
  by_cases hf₁ : (attSignOut t₁ false m e a₁).2.2 = true
  · refine Or.inr (Or.inl ?_)
    have hf := hf₁
    simp only [attSignOut, hv₁, Bool.false_or, List.any_eq_true, List.mem_finRange,
      true_and] at hf
    obtain ⟨i, hi⟩ := hf
    by_cases hp : a₁.pub w i = true
    · rw [ite_eq_left hp] at hi
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
      obtain ⟨⟨hev, h1⟩, h2⟩ := hi
      rw [ha.1 w i hev] at h1 h2
      exact absurd ⟨i, hev, h1, h2⟩ hb
    · rw [ite_eq_right hp] at hi
      have hp' : a₁.pub w i = false := by simpa using hp
      have hp₂ : a₂.pub w i = false := by rw [← congrFun hpub i]; exact hp'
      have l2 := c1 i hp₂
      have l2' := Protocol.lookup_eq_none_of_lookupAll l2
      have hA : a₁.key w i = a₂.key w i → hitSt S (attSignOut t₂ false m e a₂).2.1 = true := by
        intro h
        rw [h] at hi
        refine hhit _ (hS' _ ?_ l2) (hkey₂ i)
        have l3 : t₁.lookup (a₂.key w i) = none := by rw [ht.lookup_eq]; exact l2'
        simpa [Protocol.Tables.lookupAll, l3] using hi
      rcases hH w i hp' with h | hS
      · exact hA h
      · rcases hr2 with hall | hr2
        · exact hA (hall w i hp')
        have hmem₁ : ∀ k, k ∈ t₁.keys → k ∈ t₂.keys := fun k hk => by
          obtain ⟨p, hp, rfl⟩ := Protocol.Tables.mem_keys.mp hk
          rcases hp with hp | hp | hp
          · exact Protocol.Tables.mem_keys.mpr ⟨p, Or.inl (by rw [← ht.2.1]; exact hp), rfl⟩
          · exact Protocol.Tables.mem_keys.mpr ⟨p, Or.inr (Or.inl (by rw [← ht.1]; exact hp)), rfl⟩
          · exact hr2 p hp
        exact hhit _ hS ((attSignOut_support t₂ false m e a₂).1.keys_subset
          (hmem₁ _ (Protocol.lookupAll_isSome_mem hi)))
  rw [Bool.not_eq_true] at hf₁
  rcases attSignOut_flagRel ht ha m with h | h | ⟨h1, h2⟩
  · simp [h] at hf₁
  · simp [h] at hf₂
  · refine Or.inr (Or.inr ⟨⟨hf₁, hf₂, h2, ?_⟩, h1⟩)
    intro p hp
    have hp' : p ∈ t₁.rej ∨ p ∈ (a₁.hidEntries w).filter fun q => (t₁.lookupAll q.1).isNone := by
      simpa [attSignOut, hv₁] using hp
    rcases hp' with hp | hp
    · rcases hrej p hp with h | h
      · exact Or.inl ((attSignOut_support t₂ false m e a₂).1.keys_subset h)
      · exact Or.inr h
    · obtain ⟨i, hi, rfl⟩ : ∃ i, a₁.pub w i = false ∧ p = (a₁.key w i, w i) := by
        have := (List.mem_filter.mp hp).1
        simp only [Protocol.Attempt.hidEntries, Protocol.Attempt.entries, List.mem_map,
          List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, hi, rfl⟩
      rcases hH w i hi with h | hS
      · exact Or.inl (by simpa only [h] using hkey₂ i)
      · exact Or.inr hS

omit [Fintype ι] in
/-- **Persistence along a run against the slot oracle.** A run of the hybrid distinguisher
against the slot oracle extends the tables and keeps the flag once it is set. -/
theorem run_hybRunOf_slotOracle_persist (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (i : ι) (z : Dat) (D D' : G.Sampler) (k : ℕ) (xw : G.Stmt × G.Wit) {α : Type}
    (A : OracleAdv G.Query G.Answer α) (j : ℕ) (s : G.Tables × Bool)
    (y : (α × (G.Tables × Bool)) × Unit)
    (hy : y ∈ (OracleAdv.run (slotOracle sl att i z xw)
      (hybRunOf attSign D D' k xw id j A s) ()).support) :
    s.1.Le y.1.2.1 ∧ (s.2 = true → y.1.2.2 = true) := by
  induction A generalizing j s with
  | ret a =>
    simp only [hybRunOf, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Protocol.Tables.Le.refl _, id⟩
  | rand p c ih =>
    simp only [hybRunOf, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ih b j s hb
  | query d c ih =>
    cases d with
    | inl key =>
      simp only [hybRunOf, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
      obtain ⟨o, ho, hy⟩ := hy
      have h2 := ih o.1 j o.2 hy
      refine ⟨(realStep_support xw s (.inl key) o ho).1.trans h2.1, fun hs => h2.2 ?_⟩
      obtain ⟨t, b⟩ := s
      dsimp only at hs
      subst hs
      exact realStep_flag xw t (.inl key) o ho
    | inr m =>
      by_cases hjk : j = k
      · simp only [hybRunOf, hjk, ite_true, OracleAdv.run_query,
          PMF.mem_support_bind_iff] at hy
        obtain ⟨o, ho, hy⟩ := hy
        simp only [slotOracle, PMF.support_map, PMF.mem_support_bind_iff, Set.mem_image] at ho
        obtain ⟨o', ⟨e, _, a, _, rfl⟩, rfl⟩ := ho
        have h2 := ih _ (k + 1) _ hy
        exact ⟨(attSignOut_support _ _ _ _ _).1.trans h2.1,
          fun hs => h2.2 (by simp [attSignOut, hs])⟩
      · simp only [hybRunOf, hjk, ite_false, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
        obtain ⟨o, ho, hy⟩ := hy
        obtain ⟨e, a, rfl⟩ := mem_support_attSign _ _ ho
        have h2 := ih _ (j + 1) _ hy
        exact ⟨(attSignOut_support _ _ _ _ _).1.trans h2.1,
          fun hs => h2.2 (by simp [attSignOut, hs])⟩

/-- The run of `hybRunOf` with the output map `f` against any oracle is the map by `f` of the
run with the identity output map. -/
theorem run_hybRunOf_map (O : Unit → G.Msg × (G.Tables × Bool) →
      PMF ((G.Answer × (G.Tables × Bool)) × Unit))
    (D D' : G.Sampler) (k : ℕ) (xw : G.Stmt × G.Wit) {α β : Type}
    (f : α × (G.Tables × Bool) → β) (A : OracleAdv G.Query G.Answer α) (j : ℕ)
    (s : G.Tables × Bool) :
    OracleAdv.run O (hybRunOf attSign D D' k xw f j A s) () =
      (OracleAdv.run O (hybRunOf attSign D D' k xw id j A s) ()).map fun y => (f y.1, y.2) := by
  induction A generalizing j s with
  | ret a => simp [hybRunOf, PMF.pure_map]
  | rand p c ih => simp only [hybRunOf, OracleAdv.run_rand, PMF.map_bind, ih]
  | query d c ih =>
    cases d with
    | inl key => simp only [hybRunOf, OracleAdv.run_rand, PMF.map_bind, ih]
    | inr m =>
      by_cases hjk : j = k
      · simp only [hybRunOf, hjk, ite_true, OracleAdv.run_query, PMF.map_bind, ih]
      · simp only [hybRunOf, hjk, ite_false, OracleAdv.run_rand, PMF.map_bind, ih]

/-- The sum over the image of a PMF is the sum over the PMF. -/
theorem tsum_pmf_map_mul {α β : Type} (Q : PMF α) (g : α → β) (F : β → ℝ≥0∞) :
    ∑' b, Q.map g b * F b = ∑' a, Q a * F (g a) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a) (fun b hb => by simp [hb])]
  simp

omit [Fintype ι] in
/-- A run against the slot oracle from a state with the flag set or a point of `S` in the
tables ends in every set that contains the outcomes with the flag set or a point of `S` in
the tables. -/
theorem run_hybRunOf_slotOracle_eq_one (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (i : ι) (z : Dat) (D D' : G.Sampler) (k : ℕ) (xw : G.Stmt × G.Wit) {α : Type}
    (S : Set G.Key) (P : α × (G.Tables × Bool) → Prop)
    (hP : ∀ y : α × (G.Tables × Bool), y.2.2 = true ∨ hitSt S y.2.1 = true → P y)
    (A : OracleAdv G.Query G.Answer α) (j : ℕ) (s : G.Tables × Bool)
    (hs : s.2 = true ∨ hitSt S s.1 = true) :
    (OracleAdv.run (slotOracle sl att i z xw) (hybRunOf attSign D D' k xw id j A s)
      ()).toOuterMeasure {y | P y.1} = 1 := by
  refine toOuterMeasure_eq_one_of_support _ _ fun y hy => ?_
  obtain ⟨h1, h2⟩ := run_hybRunOf_slotOracle_persist sl att i z D D' k xw A j s y hy
  refine hP _ ?_
  rcases hs with hs | hs
  · exact Or.inl (h2 hs)
  · right
    simp only [hitSt, decide_eq_true_eq] at hs ⊢
    obtain ⟨k', hk', hS⟩ := hs
    exact ⟨k', h1.keys_subset hk', hS⟩

omit [Fintype ι] in
/-- **The coupled induction of the hop at fixed data.** The probability that the run against the
slot oracle with the data `z₁` ends in `P₁` is at most the probability that the run with the
data `z₂` ends in `P₂`, from states that agree before the signing query `k` and are related by
`HitAgr` after it. -/
theorem run_hybRunOf_slotOracle_le_hit (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (i : ι) (hi : ∃ e, sl e = i) (z₁ z₂ : Dat) (D D' : G.Sampler) (k : ℕ)
    (xw : G.Stmt × G.Wit) (S : Set G.Key)
    (hQ : ∀ m e, sl e = i → HidHitCoupled (att xw m e z₁) (att xw m e z₂) e S) {α : Type}
    (P₁ P₂ : α × (G.Tables × Bool) → Prop)
    (hP₁ : ∀ a s₁ s₂, (s₁ = s₂ ∨ HitAgr S s₁ s₂) → P₁ (a, s₁) → P₂ (a, s₂))
    (hP₂ : ∀ y : α × (G.Tables × Bool), y.2.2 = true ∨ hitSt S y.2.1 = true → P₂ y)
    (A : OracleAdv G.Query G.Answer α) (j : ℕ) (s₁ s₂ : G.Tables × Bool)
    (hinv : (j ≤ k ∧ s₁ = s₂) ∨ (k < j ∧ HitAgr S s₁ s₂)) :
    (OracleAdv.run (slotOracle sl att i z₁ xw) (hybRunOf attSign D D' k xw id j A s₁)
        ()).toOuterMeasure {y | P₁ y.1} ≤
      (OracleAdv.run (slotOracle sl att i z₂ xw) (hybRunOf attSign D D' k xw id j A s₂)
        ()).toOuterMeasure {y | P₂ y.1} := by
  induction A generalizing j s₁ s₂ with
  | ret a =>
    have hinv' : s₁ = s₂ ∨ HitAgr S s₁ s₂ := by
      rcases hinv with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    simp only [hybRunOf, OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    by_cases h1 : P₁ (a, s₁)
    · have h2 := hP₁ a s₁ s₂ hinv' h1
      simp [h1, h2]
    · simp [h1]
  | rand p c ih =>
    simp only [hybRunOf, OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    exact tsum_le_tsum fun b => mul_le_mul_right (ih b j s₁ s₂ hinv) _
  | query d c ih =>
    have hone : ∀ (o : G.Answer × (G.Tables × Bool)) (j' : ℕ),
        (o.2.2 = true ∨ hitSt S o.2.1 = true) →
        (OracleAdv.run (slotOracle sl att i z₂ xw)
          (hybRunOf attSign D D' k xw id j' (c o.1) o.2) ()).toOuterMeasure {y | P₂ y.1} = 1 :=
      fun o j' ho => run_hybRunOf_slotOracle_eq_one sl att i z₂ D D' k xw S P₂ hP₂ _ j' o.2 ho
    have hstep : ∀ (o₁ o₂ : G.Answer × (G.Tables × Bool)) (j' : ℕ), k < j' →
        (o₂.2.2 = true ∨ hitSt S o₂.2.1 = true ∨ (HitAgr S o₁.2 o₂.2 ∧ o₁.1 = o₂.1)) →
        (OracleAdv.run (slotOracle sl att i z₁ xw)
          (hybRunOf attSign D D' k xw id j' (c o₁.1) o₁.2) ()).toOuterMeasure {y | P₁ y.1} ≤
        (OracleAdv.run (slotOracle sl att i z₂ xw)
          (hybRunOf attSign D D' k xw id j' (c o₂.1) o₂.2) ()).toOuterMeasure {y | P₂ y.1} := by
      intro o₁ o₂ j' hj h
      rcases h with h | h | ⟨h1, h2⟩
      · exact (OracleForking.toOuterMeasure_le_one _ _).trans (hone o₂ j' (Or.inl h)).ge
      · exact (OracleForking.toOuterMeasure_le_one _ _).trans (hone o₂ j' (Or.inr h)).ge
      · rw [← h2]
        exact ih o₁.1 j' o₁.2 o₂.2 (Or.inr ⟨hj, h1⟩)
    by_cases hb : s₂.2 = true ∨ hitSt S s₂.1 = true
    · exact (OracleForking.toOuterMeasure_le_one _ _).trans
        (run_hybRunOf_slotOracle_eq_one sl att i z₂ D D' k xw S P₂ hP₂ _ j s₂ hb).ge
    obtain ⟨t₂, b₂⟩ := s₂
    obtain ⟨t₁, b₁⟩ := s₁
    simp only [not_or, Bool.not_eq_true] at hb
    cases d with
    | inl key =>
      simp only [hybRunOf, OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
      rcases hinv with ⟨hj, h⟩ | ⟨hj, hf₁, hf₂, ht, hrej⟩
      · cases h
        exact tsum_le_tsum fun o => mul_le_mul_right (ih o.1 j o.2 o.2 (Or.inl ⟨hj, rfl⟩)) _
      · dsimp only at hf₁ hf₂ ht hrej
        subst hf₁ hf₂
        simp only [OracleForking.toOracle, realStep, realHashStep]
        rw [ht.lookup_eq]
        have hL : ∀ p : PMF (G.Answer × (G.Tables × Bool)), ∑' o, p o *
            (OracleAdv.run (slotOracle sl att i z₁ xw)
              (hybRunOf attSign D D' k xw id j (c o.1) o.2) ()).toOuterMeasure {y | P₁ y.1} ≤ 1 :=
          fun p => (tsum_le_tsum fun o => mul_le_mul_right
            (OracleForking.toOuterMeasure_le_one _ _) _).trans (by simp)
        cases hl : t₂.lookup key with
        | some e =>
          simp only [Step.toPMF, Constructions.ECBCPRF.tsum_pure_mul]
          exact ih _ j (t₁, false) (t₂, false) (Or.inr ⟨hj, rfl, rfl, ht, hrej⟩)
        | none =>
          have hkey : (lookupIn t₁.rej key).isSome → (lookupIn t₂.rej key).isSome ∨ key ∈ S :=
            fun hk => by
              obtain ⟨p, hp, hpk⟩ := List.mem_map.mp (lookupIn_isSome_mem hk)
              rcases hrej p hp with h | h
              · rw [hpk] at h
                have := lookupAll_isSome_of_mem_keys h
                left
                simpa [Protocol.Tables.lookupAll, hl] using this
              · rw [hpk] at h
                exact Or.inr h
          cases hr₂ : lookupIn t₂.rej key with
          | some c2 =>
            refine (hL _).trans ?_
            simp only [Step.toPMF, Constructions.ECBCPRF.tsum_pure_mul]
            exact (hone (.inl c2, ({ t₂ with hash := t₂.hash ++ [(key, c2)] }, true)) j
              (Or.inl rfl)).ge
          | none =>
            cases hr₁ : lookupIn t₁.rej key with
            | some c1 =>
              have hkS : key ∈ S := by
                rcases hkey (by rw [hr₁]; rfl) with h | h
                · simp [hr₂] at h
                · exact h
              refine (hL _).trans ?_
              simp only [Step.toPMF]
              rw [tsum_pmf_map_mul]
              have h1 : ∀ e : G.Ch, hitSt S { t₂ with hash := t₂.hash ++ [(key, e)] } = true :=
                fun e => by
                  simp only [hitSt, decide_eq_true_eq]
                  exact ⟨key, Protocol.Tables.mem_keys.mpr
                    ⟨(key, e), Or.inr (Or.inl (by simp)), rfl⟩, hkS⟩
              refine le_of_eq (Eq.symm ?_)
              rw [← PMF.tsum_coe (PMF.uniformFintype G.Ch)]
              exact tsum_congr fun e => by
                rw [hone (Sum.inl e, ({ t₂ with hash := t₂.hash ++ [(key, e)] }, false)) j
                  (Or.inr (h1 e)), mul_one]
            | none =>
              simp only [Step.toPMF]
              refine tsum_map_le_of_forall _ _ _ _ _ fun c _ => ?_
              refine ih _ j _ _ (Or.inr ⟨hj, rfl, rfl,
                ⟨congrArg (· ++ [(key, c)]) ht.1, ht.2.1, ht.2.2⟩, fun p hp => ?_⟩)
              exact (hrej p hp).imp_left fun h => (show t₂.Le
                { t₂ with hash := t₂.hash ++ [(key, c)] } from ⟨List.prefix_refl _,
                  List.prefix_append _ _, List.prefix_refl _⟩).keys_subset h
    | inr m =>
      by_cases hjk : j = k
      · subst hjk
        rcases hinv with ⟨-, h⟩ | ⟨h, -⟩
        · cases h
          obtain ⟨rfl, -⟩ := hb
          have hi' : i ∈ (slotWt sl).support := by simpa [slotWt, PMF.support_map] using hi
          simp only [hybRunOf, ite_true, OracleAdv.run_query, PMF.toOuterMeasure_bind_apply,
            slotOracle, tsum_pmf_map_mul, PMF.tsum_bind_mul]
          refine tsum_le_tsum fun e => ?_
          by_cases he : e ∈ (slotCond sl i).support
          · refine mul_le_mul_right ?_ _
            obtain ⟨Q, h1, h2, h3⟩ := hQ m e (eq_of_mem_support_slotCond sl hi' he)
            rw [← h1, ← h2, tsum_pmf_map_mul, tsum_pmf_map_mul]
            refine tsum_le_tsum fun q => ?_
            by_cases hq : q ∈ Q.support
            swap
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hq]
            refine mul_le_mul_right ?_ _
            refine hstep _ _ (j + 1) (Nat.lt_succ_self _)
              (attSignOut_hitRel (S := S) ⟨rfl, rfl, rfl⟩ (fun p hp => Or.inl
                (Protocol.Tables.mem_keys.mpr ⟨p, Or.inr (Or.inr hp), rfl⟩))
              (h3 q hq).1 (h3 q hq).2 (Or.inr fun p hp =>
                Protocol.Tables.mem_keys.mpr ⟨p, Or.inr (Or.inr hp), rfl⟩) m)
          · simp [(PMF.apply_eq_zero_iff _ _).mpr he]
        · omega
      · simp only [hybRunOf, hjk, ite_false, OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
        rcases hinv with ⟨hj, h⟩ | ⟨hj, hf₁, hf₂, ht, hrej⟩
        · cases h
          have hlt : j < k := lt_of_le_of_ne hj hjk
          simp only [hlt, ite_true]
          exact tsum_le_tsum fun o => mul_le_mul_right (ih o.1 (j + 1) o.2 o.2
            (Or.inl ⟨hlt, rfl⟩)) _
        · dsimp only at hf₁ hf₂ ht hrej
          subst hf₁ hf₂
          have hnl : ¬ j < k := by omega
          simp only [hnl, ite_false, attSign, PMF.tsum_bind_mul]
          refine tsum_le_tsum fun e => mul_le_mul_right ?_ _
          refine tsum_map_le_of_forall _ _ _ _ _ fun a _ => ?_
          exact hstep _ _ (j + 1) (by omega) (attSignOut_hitRel ht hrej
            (Protocol.Attempt.HidAgreeAt.refl _ _) (fun v i _ => Or.inl rfl)
            (Or.inl fun v i _ => rfl) m)

omit [Fintype ι] in
/-- **The hop at fixed data.** For data `z₁` and `z₂` whose attempts at the slot `i` are
coupled up to hidden points with the hidden points of `z₁` in `S`, the `k`-th hybrid
distinguisher at `z₁` wins or sets the flag with probability at most that with which it wins,
sets the flag or ends with a point of `S` in its tables at `z₂`. -/
theorem prTrue_slotRedW_le_hit (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (i : ι) (hi : ∃ e, sl e = i) (z₁ z₂ : Dat) (S : G.Stmt → Set G.Key)
    (hQ : ∀ xw ∈ G.gen.support, ∀ m e, sl e = i →
      HidHitCoupled (att xw m e z₁) (att xw m e z₂) e (S xw.1))
    (D D' : G.Sampler) (k : ℕ) {qH qS : ℕ} (A : G.Adversary qH qS) :
    prTrue (slotRedW sl att (hybDistBy winsOrFlag D D' k A) i z₁) Heap.empty ≤
      prTrue (slotRedW sl att (hybDistBy (winsOrFlagOrHit S) D D' k A) i z₂) Heap.empty := by
  have key : ∀ (P' : G.Stmt → G.Forgery × (G.Tables × Bool) → Bool) (z : Dat)
      (xw : G.Stmt × G.Wit),
      (OracleAdv.run (slotOracle sl att i z xw) (hybDistBy P' D D' k A xw) ()).map Prod.fst =
        ((OracleAdv.run (slotOracle sl att i z xw) (hybRunOf attSign D D' k xw id 0
          (withVerify xw.1 (A.run xw.1)) (Protocol.Tables.empty, false)) ()).map Prod.fst).map
          (P' xw.1) := by
    intro P' z xw
    unfold hybDistBy hybDistByOf
    rw [run_hybRunOf_map, PMF.map_comp, PMF.map_comp]
    rfl
  simp only [slotRedW, prTrue_liftPMF, PMF.bind_apply]
  simp only [key]
  refine tsum_le_tsum fun xw => ?_
  by_cases hxw : xw ∈ G.gen.support
  swap
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hxw]
  refine mul_le_mul_right ?_ _
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  have hP₁ : ∀ (a : G.Forgery) (s₁ s₂ : G.Tables × Bool), (s₁ = s₂ ∨ HitAgr (S xw.1) s₁ s₂) →
      winsOrFlag xw.1 (a, s₁) = true → winsOrFlagOrHit S xw.1 (a, s₂) = true := by
    rintro a s₁ s₂ (rfl | ⟨hf₁, hf₂, ht, -⟩) h
    · simp only [winsOrFlagOrHit, Bool.or_eq_true]
      exact Or.inl h
    · have hw : wins xw.1 (a, s₁) = wins xw.1 (a, s₂) := by
        simp only [wins, ht.2.2, ht.lookup_eq]
      simp only [winsOrFlag, winsOrFlagOrHit, hf₁, hf₂, Bool.or_false, hw] at h ⊢
      grind
  have hP₂ : ∀ y : G.Forgery × (G.Tables × Bool),
      y.2.2 = true ∨ hitSt (S xw.1) y.2.1 = true → winsOrFlagOrHit S xw.1 y = true := by
    rintro y (h | h)
    · simp [winsOrFlagOrHit, winsOrFlag, h]
    · simp only [hitSt, decide_eq_true_eq] at h
      simp [winsOrFlagOrHit, hitBy, h]
  exact run_hybRunOf_slotOracle_le_hit sl att i hi z₁ z₂ D D' k xw (S xw.1) (hQ xw hxw)
    (fun y => winsOrFlag xw.1 y = true) (fun y => winsOrFlagOrHit S xw.1 y = true) hP₁ hP₂
    (withVerify xw.1 (A.run xw.1)) 0 (Protocol.Tables.empty, false) (Protocol.Tables.empty, false)
    (Or.inl ⟨Nat.zero_le _, rfl⟩)

omit [Fintype ι] in
/-- The outcomes that win, set the flag or hold a point of `S` are those that win or set the
flag and those that hold a point of `S`. -/
theorem prTrue_slotRedW_winsOrFlagOrHit_le (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (i : ι) (z : Dat) (S : G.Stmt → Set G.Key)
    (D D' : G.Sampler) (k : ℕ) {qH qS : ℕ} (A : G.Adversary qH qS) :
    prTrue (slotRedW sl att (hybDistBy (winsOrFlagOrHit S) D D' k A) i z) Heap.empty ≤
      prTrue (slotRedW sl att (hybDistBy winsOrFlag D D' k A) i z) Heap.empty +
        prTrue (slotRedW sl att (hybDistBy (hitBy S) D D' k A) i z) Heap.empty := by
  have key : ∀ (P' : G.Stmt → G.Forgery × (G.Tables × Bool) → Bool) (xw : G.Stmt × G.Wit),
      (OracleAdv.run (slotOracle sl att i z xw) (hybDistBy P' D D' k A xw) ()).map Prod.fst =
        ((OracleAdv.run (slotOracle sl att i z xw) (hybRunOf attSign D D' k xw id 0
          (withVerify xw.1 (A.run xw.1)) (Protocol.Tables.empty, false)) ()).map Prod.fst).map
          (P' xw.1) := by
    intro P' xw
    unfold hybDistBy hybDistByOf
    rw [run_hybRunOf_map, PMF.map_comp, PMF.map_comp]
    rfl
  simp only [slotRedW, prTrue_liftPMF, PMF.bind_apply]
  simp only [key]
  rw [← tsum_add]
  refine tsum_le_tsum fun xw => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  simp only [PMF.map_apply, ← tsum_add]
  refine tsum_le_tsum fun y => ?_
  cases h1 : winsOrFlag xw.1 y <;> cases h2 : hitBy S xw.1 y <;> simp [winsOrFlagOrHit, h1, h2]

omit [Fintype ι] in
/-- One slot of the hop between two slot samplers with coupled laws. -/
theorem slotWt_mul_tsum_le_hit (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ₁ Λ₂ : ι → PMF Dat) (S : ι → Dat → G.Stmt → Set G.Key)
    (Qd : ι → PMF (Dat × Dat)) (h₁ : ∀ i, (Qd i).map Prod.fst = Λ₁ i)
    (h₂ : ∀ i, (Qd i).map Prod.snd = Λ₂ i)
    (hQ : ∀ i, ∀ p ∈ (Qd i).support, ∀ xw ∈ G.gen.support, ∀ m e, sl e = i →
      HidHitCoupled (att xw m e p.1) (att xw m e p.2) e (S i p.2 xw.1))
    (D D' : G.Sampler) (k : ℕ) {qH qS : ℕ} (A : G.Adversary qH qS) (i : ι) :
    slotWt sl i * ∑' z, Λ₁ i z *
        prTrue (slotRedW sl att (hybDistBy winsOrFlag D D' k A) i z) Heap.empty ≤
      slotWt sl i * ∑' z, Λ₂ i z *
          prTrue (slotRedW sl att (hybDistBy winsOrFlag D D' k A) i z) Heap.empty +
        slotWt sl i * ∑' z, Λ₂ i z *
          prTrue (slotRedW sl att (hybDistBy (hitBy (S i z)) D D' k A) i z) Heap.empty := by
  have hm : ∀ {α β : Type} (Q : PMF α) (g : α → β) (F : β → ℝ≥0∞),
      ∑' b, Q.map g b * F b = ∑' a, Q a * F (g a) := by
    intro α β Q g F
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single (g a) (fun b hb => by simp [hb])]
    simp
  by_cases hw : slotWt sl i = 0
  · simp [hw]
  have hi : ∃ e, sl e = i := by
    by_contra hne
    exact hw (by
      rw [PMF.apply_eq_zero_iff, slotWt, PMF.support_map]
      simpa using hne)
  rw [← h₁ i, ← h₂ i, hm, hm, hm, ← mul_add, ← tsum_add]
  refine mul_le_mul_right (tsum_le_tsum fun p => ?_) _
  by_cases hp : p ∈ (Qd i).support
  · rw [← mul_add]
    refine mul_le_mul_right ?_ _
    exact (prTrue_slotRedW_le_hit sl att i hi p.1 p.2 (S i p.2) (hQ i p hp) D D' k A).trans
      (prTrue_slotRedW_winsOrFlagOrHit_le sl att i p.2 (S i p.2) D D' k A)
  · have h0 : Qd i p = 0 := by simpa [PMF.mem_support_iff] using hp
    simp [h0]

/-- **The hop between two slot samplers with coupled laws.** When the laws `Λ₁ i` and `Λ₂ i`
of the data have a coupling `Qd i` whose pairs give attempts coupled up to hidden points, with
the hidden points of the first in `S i z` for the data `z` of the second, the `k`-th hybrid
distinguisher wins or sets the flag at `Λ₁` with probability at most that at `Λ₂` plus the
average over the slots and the data of `Λ₂` of the probability that its run ends with a point
of `S i z` in the tables. -/
theorem prTrue_chalGame_slotSampler_le_hit (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ₁ Λ₂ : ι → PMF Dat) (S : ι → Dat → G.Stmt → Set G.Key)
    (Qd : ι → PMF (Dat × Dat)) (h₁ : ∀ i, (Qd i).map Prod.fst = Λ₁ i)
    (h₂ : ∀ i, (Qd i).map Prod.snd = Λ₂ i)
    (hQ : ∀ i, ∀ p ∈ (Qd i).support, ∀ xw ∈ G.gen.support, ∀ m e, sl e = i →
      HidHitCoupled (att xw m e p.1) (att xw m e p.2) e (S i p.2 xw.1))
    (D D' : G.Sampler) (k : ℕ) {qH qS : ℕ} (A : G.Adversary qH qS) :
    prTrue (chalGame (slotSampler (fun _ _ e => sl e) att Λ₁)
        (hybDistBy winsOrFlag D D' k A)) Heap.empty ≤
      prTrue (chalGame (slotSampler (fun _ _ e => sl e) att Λ₂)
        (hybDistBy winsOrFlag D D' k A)) Heap.empty +
      ∑ i, slotWt sl i * ∑' z, Λ₂ i z *
        prTrue (slotRedW sl att (hybDistBy (hitBy (S i z)) D D' k A) i z) Heap.empty := by
  have hB := isQueryBound_hybDistBy winsOrFlag D D' k A
  rw [prTrue_chalGame_slotSampler sl att Λ₁ _ hB, prTrue_chalGame_slotSampler sl att Λ₂ _ hB,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => slotWt_mul_tsum_le_hit sl att Λ₁ Λ₂ S Qd h₁ h₂ hQ D D' k A i

end SlotHit

end CatCrypt.Crypto.FiatShamirROM
