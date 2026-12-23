/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.OutputGame
public import CatCryptCore.Crypto.OracleLazyMulti
public import CatCryptCore.Crypto.SDist
public import CatCryptCore.XDijkstra.XRelatorPMF

/-!
# Generic key-schedule square: identical until bad over two state spaces

The run lemmas of the vertical edge of the key-schedule square that do not mention a protocol.
The statements and proofs are those of `TLSSquareKSCouple` (section `CoupleFlag`), where they are
stated in the namespace of the TLS proof; here they belong to the generic square `KSGen`.

* `couples_of_forall_snd`, `couples_toOuterMeasure_le`, `couples_toOuterMeasure_le'`,
  `couples_map_right`: couplings and the masses of events of their marginals.
* `flagWhen_keep`, `run_couples_flag`, `absDiff_run_le_flag`: **identical until bad over two state
  spaces.** Per-step couplings of two oracles for "flag set, or equal answers and related states"
  bound the distance of the output probabilities of every adversary by the probability that the run
  of the second oracle sets the flag.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.XDijkstra (Couples IsCoupling Couples_pure Couples_bind Couples_same Couples_indep)
open scoped ENNReal

section CoupleFlag

/-- **The independent coupling** of two distributions for a relation that holds of every point of
the support of the second, whatever the first point. -/
theorem couples_of_forall_snd {X Y : Type} (μ : PMF X) (ν : PMF Y) (Q : X → Y → Prop)
    (h : ∀ y ∈ ν.support, ∀ x, Q x y) : Couples μ ν Q := by
  obtain ⟨κ, hκ⟩ := Couples_indep μ ν
  refine ⟨κ, hκ.marg_fst, hκ.marg_snd, fun p hp => h p.2 ?_ p.1⟩
  rw [← hκ.marg_snd, PMF.mem_support_map_iff]
  exact ⟨p, hp, rfl⟩

/-- Under a coupling, the mass of an event `E` of the first distribution is at most the masses
of two events `B` and `C` of the second, when every related point of `E` has a partner in
`B` or in `C`. -/
theorem couples_toOuterMeasure_le {X Y : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (E : Set X) (B C : Set Y)
    (hQ : ∀ x y, Q x y → x ∈ E → y ∈ B ∨ y ∈ C) :
    μ.toOuterMeasure E ≤ ν.toOuterMeasure B + ν.toOuterMeasure C := by
  obtain ⟨κ, hκ⟩ := h
  rw [← hκ.marg_fst, ← hκ.marg_snd]
  simp only [PMF.toOuterMeasure_map_apply]
  calc κ.toOuterMeasure (Prod.fst ⁻¹' E)
      ≤ κ.toOuterMeasure (Prod.snd ⁻¹' B ∪ Prod.snd ⁻¹' C) :=
        PMF.toOuterMeasure_mono _ fun p hp => hQ p.1 p.2 (hκ.supp p hp.2) hp.1
    _ ≤ κ.toOuterMeasure (Prod.snd ⁻¹' B) + κ.toOuterMeasure (Prod.snd ⁻¹' C) :=
        MeasureTheory.measure_union_le _ _

/-- The same with the roles of the marginals exchanged. -/
theorem couples_toOuterMeasure_le' {X Y : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (E : Set X) (B C : Set Y)
    (hQ : ∀ x y, Q x y → y ∈ B → x ∈ E ∨ y ∈ C) :
    ν.toOuterMeasure B ≤ μ.toOuterMeasure E + ν.toOuterMeasure C := by
  obtain ⟨κ, hκ⟩ := h
  rw [← hκ.marg_fst, ← hκ.marg_snd]
  simp only [PMF.toOuterMeasure_map_apply]
  calc κ.toOuterMeasure (Prod.snd ⁻¹' B)
      ≤ κ.toOuterMeasure (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' C) :=
        PMF.toOuterMeasure_mono _ fun p hp => hQ p.1 p.2 (hκ.supp p hp.2) hp.1
    _ ≤ κ.toOuterMeasure (Prod.fst ⁻¹' E) + κ.toOuterMeasure (Prod.snd ⁻¹' C) :=
        MeasureTheory.measure_union_le _ _

/-- A coupling of `μ` and `ν` gives a coupling of `μ` and an image of `ν`, for a relation that the
map carries the first relation to. -/
theorem couples_map_right {X Y Y' : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (f : Y → Y') (Q' : X → Y' → Prop) (hf : ∀ x y, Q x y → Q' x (f y)) :
    Couples μ (ν.map f) Q' := by
  have h' := Couples_bind h (f := PMF.pure) (g := PMF.pure ∘ f) (S := Q')
    fun x y hxy => Couples_pure (hf x y hxy)
  rwa [PMF.bind_pure, PMF.bind_pure_comp] at h'

/-- A step of a flagged oracle from a state with the flag set keeps the flag set. -/
theorem flagWhen_keep {D R σ : Type} (bad : σ → D → R × σ → Prop)
    [∀ s d x, Decidable (bad s d x)] (O : σ → D → PMF (R × σ)) :
    ∀ s d, ∀ x ∈ (OracleAdv.flagWhen bad O (s, true) d).support, x.2.2 = true := by
  intro s d x hx
  simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp

variable {D R α S₁ S₂ : Type}

/-- **The run rule with couplings until a flag.** Per-step couplings of `O₁` and `O₂` from
related states with the flag of `O₂` unset, for a set flag or equal answers, an unset flag and
related states, give a coupling of the runs of every adversary for the same relation, when a
step of `O₂` from a state with the flag set keeps it set. -/
theorem run_couples_flag (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → D → PMF (R × S₁))
    (O₂ : S₂ × Bool → D → PMF (R × (S₂ × Bool)))
    (hkeep : ∀ s d, ∀ x ∈ (O₂ (s, true) d).support, x.2.2 = true)
    (h : ∀ s₁ s₂ d, Rel s₁ s₂ → Couples (O₁ s₁ d) (O₂ (s₂, false) d)
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1)))
    (B : OracleAdv D R α) (s₁ : S₁) (s₂ : S₂ × Bool)
    (hs : s₂.2 = true ∨ (s₂.2 = false ∧ Rel s₁ s₂.1)) :
    Couples (OracleAdv.run O₁ B s₁) (OracleAdv.run O₂ B s₂)
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1)) := by
  have hflag : ∀ (C : OracleAdv D R α) (t : S₂ × Bool), t.2 = true →
      ∀ y ∈ (OracleAdv.run O₂ C t).support, y.2.2 = true := by
    intro C t ht
    refine OracleAdv.run_support_inv O₂ (fun u => u.2 = true) ?_ C t ht
    rintro ⟨u, b⟩ d x hu hx
    simp only at hu
    subst hu
    exact hkeep u d x hx
  induction B generalizing s₁ s₂ with
  | ret a =>
    rcases hs with hs | ⟨hs, hR⟩
    · exact couples_of_forall_snd _ _ _ fun y hy _ => Or.inl (hflag _ s₂ hs y hy)
    · exact Couples_pure (Or.inr ⟨rfl, hs, hR⟩)
  | rand p k ih =>
    refine Couples_bind (Couples_same p) fun b b' hb => ?_
    obtain rfl : b = b' := hb
    exact ih b s₁ s₂ hs
  | query d k ih =>
    rcases hs with hs | ⟨hs, hR⟩
    · exact couples_of_forall_snd _ _ _ fun y hy _ => Or.inl (hflag _ s₂ hs y hy)
    · obtain ⟨t, b⟩ := s₂
      simp only at hs
      subst hs
      refine Couples_bind (h s₁ t d hR) fun x y hxy => ?_
      rcases hxy with hf | ⟨he, hf, hR'⟩
      · exact couples_of_forall_snd _ _ _ fun z hz _ => Or.inl (hflag _ y.2 hf z hz)
      · rw [← he]
        exact ih x.1 x.2 y.2 (Or.inr ⟨hf, hR'⟩)

/-- **Identical until bad over two state spaces.** Under the per-step couplings of
`run_couples_flag`, the output probabilities of an event in the runs of `O₁` and of `O₂` differ
by at most the probability that the run of `O₂` sets the flag. -/
theorem absDiff_run_le_flag (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → D → PMF (R × S₁))
    (O₂ : S₂ × Bool → D → PMF (R × (S₂ × Bool)))
    (hkeep : ∀ s d, ∀ x ∈ (O₂ (s, true) d).support, x.2.2 = true)
    (h : ∀ s₁ s₂ d, Rel s₁ s₂ → Couples (O₁ s₁ d) (O₂ (s₂, false) d)
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1)))
    (B : OracleAdv D R α) (s₁ : S₁) (s₂ : S₂) (hR : Rel s₁ s₂) (E : Set α) :
    absDiff ((OracleAdv.run O₁ B s₁).toOuterMeasure {x | x.1 ∈ E})
        ((OracleAdv.run O₂ B (s₂, false)).toOuterMeasure {x | x.1 ∈ E}) ≤
      (OracleAdv.run O₂ B (s₂, false)).toOuterMeasure {y | y.2.2 = true} := by
  have hc := run_couples_flag Rel O₁ O₂ hkeep h B s₁ (s₂, false) (Or.inr ⟨rfl, hR⟩)
  unfold absDiff
  refine sup_le ?_ ?_
  · rw [tsub_le_iff_left]
    refine couples_toOuterMeasure_le hc _ _ _ fun x y hxy hx => ?_
    rcases hxy with hf | ⟨he, -, -⟩
    · exact Or.inr hf
    · left
      change y.1 ∈ E
      rw [← he]
      exact hx
  · rw [tsub_le_iff_left]
    refine couples_toOuterMeasure_le' hc _ _ _ fun x y hxy hy => ?_
    rcases hxy with hf | ⟨he, -, -⟩
    · exact Or.inr hf
    · left
      change x.1 ∈ E
      rw [he]
      exact hy

end CoupleFlag

end CatCrypt.Crypto.AKE.KSGen
