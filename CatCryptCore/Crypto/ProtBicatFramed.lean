/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Category.ProtBicat
public import CatCryptCore.Crypto.ProtBicatMorphism
public import CatCryptCore.Prob.Conditional
public import CatCryptCore.Prob.Support
public import CatCryptCore.Crypto.UCMonad.SPCompInstance

/-!
# Framed Bicategory: Companions, Conjoints, and UCMonadFramed

This file upgrades `ProtBicat T` from a bicategory to a **framed bicategory** by
constructing companions and conjoints.

## Composition convention

`P.hcomp Q` where `P : ProtObj T a b` and `Q : ProtObj T b c` gives `ProtObj T a c`.
So `companion(f).hcomp conjoint(f)` goes `A → B → A` = ProtObj T A A (for the unit),
and `conjoint(f).hcomp companion(f)` goes `B → A → B` = ProtObj T B B (for the counit).

## Main definitions

* `companion` — canonical embedding of a pure function
* `fiberInv` — SDistr-level Bayesian inverse for pure functions
* `conjoint_SPComp` — SPComp-level conjoint via Bayesian inversion
* `UCMonadFramed` — typeclass for framed UCMonads
-/

@[expose] public section

set_option autoImplicit true -- bicategory pattern: many type-level variables

namespace UCMonad

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

variable {T : Type → Type}

/-! ## Phase 1: Companion (any UCMonadBase) -/

section Companion

variable [UCMonadBase T]

/-- The companion of a pure function `f : A → B`: embed into coPara with empty interface. -/
noncomputable def companion (f : A → B) : ProtObj T A B where
  iface := Empty
  prot := fun a => pure (Sum.inl (f a))

/-- Companion of identity is the identity 1-cell (protocol equality). -/
theorem companion_id_prot (A : Type) :
    (companion (T := T) (id : A → A)).prot = (ProtObj.hid (T := T) A).prot := by
  funext a; rfl

/-- Companion of `id` gives a ProtMor to `hid`. -/
noncomputable def companion_to_hid (A : Type) :
    ProtMor (companion (T := T) (id : A → A)) (ProtObj.hid (T := T) A) where
  sim := fun e => Empty.elim e
  comm := by
    intro a; show _ >>= _ = _
    simp only [companion, ProtObj.hid, id, pure_bind, UCMonadBase.ucMapSum_inl]

/-- `hid` gives a ProtMor to companion of `id`. -/
noncomputable def hid_to_companion (A : Type) :
    ProtMor (ProtObj.hid (T := T) A) (companion (T := T) (id : A → A)) where
  sim := fun e => Empty.elim e
  comm := by
    intro a; show _ >>= _ = _
    simp only [companion, ProtObj.hid, id, pure_bind, UCMonadBase.ucMapSum_inl]

/-- ProtMor from `companion (g ∘ f)` to `(companion f).hcomp (companion g)`. -/
noncomputable def companion_comp_mor {A B C : Type} (f : A → B) (g : B → C) :
    ProtMor (companion (T := T) (g ∘ f))
            ((companion f).hcomp (companion g) : ProtObj T A C) where
  sim := fun e => Empty.elim e
  comm := by
    intro a
    show (companion (T := T) (g ∘ f)).prot a >>= _ =
      ((companion f).hcomp (companion g)).prot a
    simp [companion, ProtObj.hcomp, Function.comp, pure_bind, UCMonadBase.ucMapSum_inl]

/-- Reverse ProtMor from hcomp to `companion (g ∘ f)`. -/
noncomputable def companion_comp_inv {A B C : Type} (f : A → B) (g : B → C) :
    ProtMor ((companion f).hcomp (companion g) : ProtObj T A C)
            (companion (T := T) (g ∘ f)) where
  sim := fun e => match e with
    | .inl e => Empty.elim e
    | .inr e => Empty.elim e
  comm := by
    intro a
    show ((companion f).hcomp (companion g)).prot a >>= _ =
      (companion (T := T) (g ∘ f)).prot a
    simp [companion, ProtObj.hcomp, Function.comp, pure_bind,
          UCMonadBase.ucMapSum_inl, UCMonadBase.ucMapSum_inr, bind_assoc, bind_pure]

end Companion

/-! ## Phase 2: SPComp Bayesian Conjoint -/

section BayesianConjoint

/-- Fiber mass: `∑ a, if f a = b then π a else 0`. -/
noncomputable def fiberMass (π : PMF A) (f : A → B) [DecidableEq B] (b : B) : ℝ≥0∞ :=
  ∑' a, if f a = b then π a else 0

/-- Bayesian inverse for pure functions at the SDistr level. -/
noncomputable def fiberInv (π : PMF A) (f : A → B) [DecidableEq B] (b : B) :
    SDistr A :=
  if h : fiberMass π f b = 0
  then SDistr.fail
  else
    let hmarg : π.marginalβ (fun a => PMF.pure (f a)) b ≠ 0 := by
      -- fiberMass and marginalβ agree up to if-condition orientation
      rw [show π.marginalβ (fun a => PMF.pure (f a)) b = fiberMass π f b from by
        simp only [PMF.marginalβ, fiberMass, PMF.pure_apply]
        congr 1; funext a
        split_ifs with h1 h2 h2
        · simp
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp]
      exact h
    let posterior := CatCrypt.Prob.bayesInv π (fun a => PMF.pure (f a)) b hmarg
    let fval : Option A → ℝ≥0∞ := fun oa => match oa with
      | some a => posterior a
      | none => 0
    have hsum : HasSum fval 1 := by
      rw [CompleteLattice.summable.hasSum_iff]
      change ∑' (oa : Option A), fval oa = 1
      have h1 : ∑' (oa : Option A), fval oa = fval none + ∑' a, fval (some a) :=
        SDistr.tsum_option_eq_add fval
      rw [h1]
      -- fval none = 0, fval (some a) = posterior a
      show (0 : ℝ≥0∞) + ∑' a, posterior a = 1
      rw [zero_add, posterior.tsum_coe]
    Subtype.mk fval hsum

/-- Recovery equation: `fiberInv(π,f,b)(a) * fiberMass(π,f,b) = π(a) * 𝟙[f a = b]` -/
theorem fiberInv_recovery (π : PMF A) (f : A → B) [DecidableEq B]
    (b : B) (hmass : fiberMass π f b ≠ 0) (a : A) :
    (fiberInv π f b) (some a) * fiberMass π f b = if f a = b then π a else 0 := by
  -- Connect fiberMass to marginalβ
  have hmarg_eq : π.marginalβ (fun a' => PMF.pure (f a')) b = fiberMass π f b := by
    simp only [PMF.marginalβ, fiberMass, PMF.pure_apply]
    congr 1; funext a'
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hmarg_ne : π.marginalβ (fun a' => PMF.pure (f a')) b ≠ 0 := hmarg_eq ▸ hmass
  -- Show (fiberInv π f b) (some a) = (bayesInv ...) a
  have hval : (fiberInv π f b) (some a) =
      (bayesInv π (fun a' => PMF.pure (f a')) b hmarg_ne) a := by
    simp only [fiberInv, hmass, ↓reduceDIte]; rfl
  -- Use calc to avoid dependent rewriting issues
  calc (fiberInv π f b) (some a) * fiberMass π f b
      = (bayesInv π (fun a' => PMF.pure (f a')) b hmarg_ne) a *
        π.marginalβ (fun a' => PMF.pure (f a')) b := by rw [hval, hmarg_eq]
    _ = π a * (PMF.pure (f a)) b := bayesInv_recovery π _ b hmarg_ne a
    _ = if f a = b then π a else 0 := by
        simp only [PMF.pure_apply]
        by_cases hfab : f a = b
        · rw [ite_eq_left hfab, ite_eq_left (hfab.symm), mul_one]
        · rw [ite_eq_right hfab, ite_eq_right (fun h => hfab h.symm), mul_zero]

/-- If `d` puts no mass on `none` and `g` returns `SDistr.pure b` on every atom of `d`,
    then `SDistr.bind d g = SDistr.pure b`. -/
theorem SDistr.bind_eq_pure_of_support (d : SDistr A) (g : A → SDistr C) (b : C)
    (hn : d none = 0) (hg : ∀ a, d (some a) ≠ 0 → g a = SDistr.pure b) :
    SDistr.bind d g = SDistr.pure b := by
  simp only [SDistr.bind, SDistr.pure, SDistr.fail]
  ext ob
  simp only [PMF.bind_apply, PMF.pure_apply]
  -- Define the summand function explicitly to control bound variable names
  let F : Option A → ℝ≥0∞ := fun oa =>
    d oa * (match oa with | some a => (g a : PMF _) | none => PMF.pure none) ob
  show ∑' oa, F oa = _
  have hsplit : ∑' oa, F oa = F none + ∑' a, F (some a) := SDistr.tsum_option_eq_add F
  rw [hsplit]
  -- F none = d none * (PMF.pure none) ob = 0
  have h_none : F none = 0 := by simp [F, hn]
  rw [h_none, zero_add]
  -- F (some a) = d(some a) * (g a) ob
  -- For nonzero d(some a), g a = pure b, so (g a) ob = (PMF.pure (some b)) ob
  have h_some : ∀ a, F (some a) = d (some a) * (PMF.pure (some b)) ob := by
    intro a; simp only [F]
    by_cases hda : d (some a) = 0
    · simp [hda]
    · congr 1; exact congrFun (congrArg DFunLike.coe (hg a hda)) ob
  simp_rw [h_some]
  -- Goal: ∑' a, d (some a) * (PMF.pure (some b)) ob = if ob = some b then 1 else 0
  -- Split on whether ob = some b
  by_cases hob : ob = some b
  · subst hob
    simp only [PMF.pure_apply, ite_true, mul_one]
    have h1 := d.tsum_coe
    rw [SDistr.tsum_option_eq_add] at h1
    simp only [hn, zero_add] at h1
    exact h1
  · simp only [PMF.pure_apply, hob, ite_false, mul_zero]
    exact tsum_zero

/-- fiberInv assigns zero mass to `none` when fiber mass is positive. -/
theorem fiberInv_none (π : PMF A) (f : A → B) [DecidableEq B]
    (b : B) (hmass : fiberMass π f b ≠ 0) :
    (fiberInv π f b) none = 0 := by
  simp only [fiberInv, hmass, ↓reduceDIte]; rfl

/-- fiberInv is supported on the fiber: nonzero mass implies f a = b. -/
theorem fiberInv_support (π : PMF A) (f : A → B) [DecidableEq B]
    (b : B) (a : A) (h : (fiberInv π f b) (some a) ≠ 0) : f a = b := by
  -- If fiberMass = 0, fiberInv = fail, which has zero mass on some a
  by_cases hmass : fiberMass π f b = 0
  · exfalso; apply h
    simp only [fiberInv, hmass, ↓reduceDIte]
    exact SDistr.fail_apply_some a
  · -- fiberInv(some a) = bayesInv(...)(a), and recovery gives π a * 𝟙[f a = b]
    by_contra hne
    apply h
    -- From fiberInv_recovery: fiberInv(some a) * fiberMass = if f a = b then π a else 0
    have hrec := fiberInv_recovery π f b hmass a
    rw [ite_eq_right hne] at hrec
    -- So fiberInv(some a) * fiberMass = 0, and fiberMass ≠ 0
    exact (mul_eq_zero.mp hrec).resolve_right hmass

open Classical in
/-- When f is injective, fiberMass at f(a) equals π a. -/
theorem fiberMass_injective (π : PMF A) (f : A → B) [DecidableEq B]
    (hinj : Function.Injective f) (a : A) :
    fiberMass π f (f a) = π a := by
  simp only [fiberMass]
  have heq : ∀ a', (if f a' = f a then π a' else (0 : ℝ≥0∞)) =
      if a' = a then π a else 0 := by
    intro a'
    by_cases h1 : f a' = f a
    · have h2 := hinj h1
      rw [ite_eq_left h1, ite_eq_left h2, h2]
    · have h2 : a' ≠ a := fun h => h1 (congr_arg f h)
      rw [ite_eq_right h1, ite_eq_right h2]
  simp_rw [heq]; rw [tsum_ite_eq]

/-- When f is injective, fiberInv at f(a) gives point mass at a (provided π a > 0).
    Since `SDistr A = PMF (Option A)`, the point mass at `a` is `PMF.pure (some a)`. -/
theorem fiberInv_injective_point (π : PMF A) (f : A → B) [DecidableEq B]
    (hinj : Function.Injective f) (a₀ : A) (hπ : π a₀ ≠ 0) :
    fiberInv π f (f a₀) = PMF.pure (some a₀) := by
  have hmass : fiberMass π f (f a₀) ≠ 0 := by
    rw [fiberMass_injective π f hinj a₀]; exact hπ
  ext oa
  cases oa with
  | none =>
    rw [fiberInv_none π f (f a₀) hmass, PMF.pure_apply]; simp
  | some a' =>
    by_cases ha : a' = a₀
    · subst ha
      have hrec := fiberInv_recovery π f (f a') hmass a'
      rw [ite_eq_left rfl, fiberMass_injective π f hinj a'] at hrec
      have := (ENNReal.mul_eq_right hπ (PMF.apply_ne_top π a')).mp hrec
      rw [this, PMF.pure_apply]; simp
    · have hfa : f a' ≠ f a₀ := fun h => ha (hinj h)
      have hrec := fiberInv_recovery π f (f a₀) hmass a'
      rw [ite_eq_right hfa] at hrec
      have := (mul_eq_zero.mp hrec).resolve_right hmass
      rw [this, PMF.pure_apply]; simp [ha]

/-- SPComp-level conjoint via Bayesian inversion. -/
noncomputable def conjoint_SPComp [DecidableEq B] (f : A → B) (π : PMF A) :
    ProtObj SPComp B A where
  iface := Unit
  prot := fun b h =>
    SDistr.bind (fiberInv π f b) (fun a => SDistr.pure (Sum.inl a, h))

/-- Unit: `id_A ⟹ companion(f) ; conjoint_SPComp(f, π)`.
    Requires f injective and π full-support so that fiberInv concentrates. -/
noncomputable def bayesConjoint_unit [DecidableEq B] (f : A → B) (π : PMF A)
    (hinj : Function.Injective f) (hπ : ∀ a, π a ≠ 0) :
    ProtMor (ProtObj.hid (T := SPComp) A)
            ((companion (T := SPComp) f).hcomp (conjoint_SPComp f π)) where
  sim := fun e => Empty.elim e
  comm := by
    intro a; funext h
    simp only [ProtObj.hid, ProtObj.hcomp, companion, conjoint_SPComp, pure_bind,
               UCMonadBase.ucMapSum_inl, bind_assoc]
    -- The RHS should now contain fiberInv π f (f a) in a bind
    -- Rewrite fiberInv to point mass via injectivity
    rw [fiberInv_injective_point π f hinj a (hπ a)]
    -- Now SDistr.bind (PMF.pure (some a)) g = g a, then SPComp.bind (pure x) f = f x
    change SPComp.pure _ h = SPComp.bind _ _ h
    simp [SDistr.bind, SDistr.pure, SPComp.bind, SPComp.pure, PMF.pure_bind]

/-- Counit: `conjoint_SPComp(f,π) ; companion(f) ⟹ id_B`.
    Requires every output b to have positive fiber mass under π. -/
noncomputable def bayesConjoint_counit [DecidableEq B] (f : A → B) (π : PMF A)
    (hmass : ∀ b, fiberMass π f b ≠ 0) :
    ProtMor ((conjoint_SPComp f π).hcomp (companion (T := SPComp) f))
            (ProtObj.hid (T := SPComp) B) where
  sim := fun iu => match iu with
    | .inl () => (fun _ => SDistr.fail : SPComp Empty)
    | .inr e => Empty.elim e
  comm := by
    intro b; funext h
    simp only [ProtObj.hid, ProtObj.hcomp, companion, conjoint_SPComp]
    simp only [SPComp.bind, SPComp.pure, Bind.bind, Pure.pure,
               SDistr.pure_bind, SDistr.bind_assoc, UCMonadBase.ucMapSum,
               mapSumSP_pure_left, SPComp.pure]
    exact SDistr.bind_eq_pure_of_support (fiberInv π f b)
      (fun a => SDistr.pure (Sum.inl (f a), h)) (Sum.inl b, h)
      (fiberInv_none π f b (hmass b))
      (fun a ha => by have := fiberInv_support π f b a ha; subst this; rfl)

end BayesianConjoint

/-! ## Phase 6: UCMonadFramed Typeclass -/

section UCMonadFramedDef

/-- A UCMonadMetric T is **framed** if every pure function has a conjoint
    satisfying the adjunction equations (relative to a prior). -/
class UCMonadFramed (T : Type → Type) [UCMonadMetric T] where
  /-- Type of priors for carrier A. -/
  Prior : Type → Type
  /-- Conjoint of a tight morphism under a prior -/
  conjoint : {A B : Type} → (f : A → B) → Prior A → ProtObj T B A
  /-- Unit: id_A ⟹ companion(f) ; conjoint(f, π) -/
  framingUnit : {A B : Type} → (f : A → B) → (π : Prior A) →
    ProtMor (ProtObj.hid A) ((companion f).hcomp (conjoint f π))
  /-- Counit: conjoint(f, π) ; companion(f) ⟹ id_B -/
  framingCounit : {A B : Type} → (f : A → B) → (π : Prior A) →
    ProtMor ((conjoint f π).hcomp (companion f)) (ProtObj.hid B)

variable [UCMonadMetric T]

/-- Framing gives exact factorization for the unit roundtrip. -/
theorem framed_factPre_unit [UCMonadFramed T]
    {A B : Type} (f : A → B) (π : UCMonadFramed.Prior (T := T) A) :
    factPre ((companion (T := T) f).hcomp (UCMonadFramed.conjoint f π))
            (ProtObj.hid A) :=
  ⟨UCMonadFramed.framingUnit f π⟩

/-- Framing gives exact factorization for the counit roundtrip. -/
theorem framed_factPre_counit [UCMonadFramed T]
    {A B : Type} (f : A → B) (π : UCMonadFramed.Prior (T := T) A) :
    factPre (ProtObj.hid B)
            ((UCMonadFramed.conjoint (T := T) f π).hcomp (companion f)) :=
  ⟨UCMonadFramed.framingCounit f π⟩

end UCMonadFramedDef

/-! ## Approximate Framing -/

section ApproxFraming

variable [UCMonadMetric T]

/-- ε-approximate framing: conjoints satisfy zig-zag up to distance ε. -/
structure ApproxFraming (f : A → B) (ε : ℝ≥0∞) where
  /-- The conjoint protocol object -/
  conj : ProtObj T B A
  /-- Unit: id_A ⟹ companion(f) ; conj -/
  unit : ProtMor (ProtObj.hid A) ((companion f).hcomp conj)
  /-- Counit: conj ; companion(f) ⟹ id_B -/
  counit : ProtMor (conj.hcomp (companion f)) (ProtObj.hid B)

end ApproxFraming

section ExactFramingBayes

/-- Exact framing (ε = 0) for maps with an injective function, full-support prior,
    and positive fiber mass at every output.
    For deterministic `f`, the `hmass` condition is equivalent to surjectivity. -/
noncomputable def exactFraming_bayes [DecidableEq B] (f : A → B) (π : PMF A)
    (hinj : Function.Injective f) (hπ : ∀ a, π a ≠ 0)
    (hmass : ∀ b, fiberMass π f b ≠ 0) :
    ApproxFraming (T := SPComp) f 0 :=
  ⟨conjoint_SPComp f π, bayesConjoint_unit f π hinj hπ, bayesConjoint_counit f π hmass⟩

end ExactFramingBayes

end UCMonad
