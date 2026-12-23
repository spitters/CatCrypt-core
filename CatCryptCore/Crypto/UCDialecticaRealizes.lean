/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDialectica
public import CatCryptCore.Crypto.UCSimulator

/-!
# Realization of reactive systems behind a simulator as a quantitative Diller–Nahm formula

Realization behind a simulator, `UCTransparent.RealizesSim R I S b`, bounds the advantage of
every environment `Z` with state type `ζ` between the real system `R` and the simulator `S`
running with the ideal system `I` by `b ζ Z`. This file reads it as a quantitative
Diller–Nahm formula over a container: the witnesses are the simulators, the challenges are the
pairs `(ζ, Z)`, and the error of a challenge at a witness is the advantage of `Z`. A
realisation statement is then a sound Diller–Nahm morphism from an object of primitive
challenges, with the simulator as forward component and the demand of primitive challenges as
backward component.

Composition of realizations is composition of Diller–Nahm morphisms. The first simulator carries
an environment reduction (`UCTransparent.SimR`); the composition morphism demands `(ζ, Z)` of the
first object and the reduced environment of the second, and it is sound at every pair of
simulators that meets the admissibility conditions of `RealizesSim.comp`.

The theorems are equivalences between formulations of emulation, not security statements.

## Main definitions

* `RChal`: the challenges, pairs of a state type and an environment.
* `rsPoly`, `rsErr`: the UC object of realization behind a simulator.
* `rsPolyR`, `rsErrR`: the same object over simulators with an environment reduction.
* `rsRealiser`, `rsRealiserR`: the realiser of a simulator and a demand.
* `rsCompose`: the composition morphism; `pairBound`: the bound of a pair of realisations.

## Main results

* `qdnSoundAt_comp`: quantitative soundness at a shape is closed under composition.
* `realizesSim_iff_iSup_rsErr_le`: a constant bound is a bound on the supremum of the error.
* `qdnSoundAt_rsErr_iff`, `realizesSim_iff_qdnSound_demand`, `realizesSim_iff_qdnSound`:
  realization behind a simulator is quantitative Diller–Nahm soundness of a realiser.
* `qdnSoundAt_rsCompose`: the composition morphism is sound at admissible simulators.
* `RealizesSim.comp_of_qdn`: composition of realizations as Diller–Nahm composition.
* `realizes_iff_qdnSound_id`: realization without simulator is soundness of the identity
  realiser.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCDialecticaRealizes

open CatCrypt.Container PFunctor
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete (Env)
open scoped ENNReal

universe w

/-! ## Pointwise composition of quantitative soundness -/

section QDNAt

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {S : PFunctor.{u₃, v₃}}

/-- Quantitative soundness at a shape is closed under composition: `f` sound at `u` and `g`
sound at the image of `u` make the composite sound at `u`. -/
theorem qdnSoundAt_comp {α : Err P} {β : Err Q} {γ : Err S} {f : DNLens P Q} {g : DNLens Q S}
    {u : P.A} (hf : QDNSoundAt α β f u) (hg : QDNSoundAt β γ g (f.toFunA u)) :
    QDNSoundAt α γ (DNLens.comp g f) u := by
  intro z
  calc γ (g.toFunA (f.toFunA u)) z
      ≤ ((g.toFunB (f.toFunA u) z).map (β (f.toFunA u))).sum := hg z
    _ ≤ ((g.toFunB (f.toFunA u) z).map (fun y => ((f.toFunB u y).map (α u)).sum)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun y _ => hf y
    _ = (((DNLens.comp g f).toFunB u z).map (α u)).sum := by
        simp [DNLens.comp, Multiset.map_bind, Multiset.sum_bind]

end QDNAt

/-! ## The UC object of realization behind a simulator -/

section Object

variable {τ υ E O EG OG : Type} {V : PubView E O} {W : PubView EG OG}

/-- A challenge of realization: a state type `ζ` with an environment on it. -/
abbrev RChal (E O : Type) : Type 1 := Σ ζ : Type, Env (Strat ζ E O) ζ

/-- The container of realization behind a simulator: a shape is a simulator from the real
interface `(E, O)` with view `V` to the ideal interface `(EG, OG)` with view `W`; a position
is a challenge. -/
abbrev rsPoly (E O EG OG : Type) (V : PubView E O) (W : PubView EG OG) : PFunctor.{1, 1} :=
  ⟨Simulator E O EG OG V W, fun _ => RChal E O⟩

/-- The error of the UC object: the advantage of the environment between `R` and the simulator
running with `I`. -/
noncomputable def rsErr (R : Sys τ E O) (I : Sys υ EG OG) : Err (rsPoly E O EG OG V W) :=
  fun S c => adv R (S.withSub I) c.2

/-- The realiser with simulator `S` and demand `Rd`: from the object of primitive challenges
`C`, it picks `S` and sends the challenge `c` to the multiset `Rd c`. -/
def rsRealiser {C : Type w} (S : Simulator E O EG OG V W) (Rd : RChal E O → Multiset C) :
    DNLens (monomial PUnit.{1} C) (rsPoly E O EG OG V W) :=
  ⟨fun _ => S, fun _ c => Rd c⟩

/-- (composition lemma)
`RealizesSim` at a constant bound `ε` is the bound `ε` on the supremum of the error over all
challenges. -/
theorem realizesSim_iff_iSup_rsErr_le (R : Sys τ E O) (I : Sys υ EG OG)
    (S : Simulator E O EG OG V W) (ε : ℝ≥0∞) :
    RealizesSim R I S (fun _ _ => ε) ↔ ⨆ c, rsErr R I S c ≤ ε := by
  rw [iSup_le_iff]
  exact ⟨fun h c => h c.1 c.2, fun h ζ Z => h ⟨ζ, Z⟩⟩

end Object

/-! ## Realization as Diller–Nahm soundness -/

section Sound

variable {τ υ E O EG OG : Type} {V : PubView E O} {W : PubView EG OG}

/-- (composition lemma)
**A Diller–Nahm morphism into the UC object is quantitatively sound at a shape exactly when
realization holds** behind the simulator of its forward component, with the bound given by the
sum of the errors of its backward demand. -/
theorem qdnSoundAt_rsErr_iff {P : PFunctor.{w, w}} (α : Err P) (R : Sys τ E O)
    (I : Sys υ EG OG) (g : DNLens P (rsPoly E O EG OG V W)) (x : P.A) :
    QDNSoundAt α (rsErr R I) g x ↔
      RealizesSim R I (g.toFunA x) (fun ζ Z => ((g.toFunB x ⟨ζ, Z⟩).map (α x)).sum) :=
  ⟨fun h ζ Z => h ⟨ζ, Z⟩, fun h c => h c.1 c.2⟩

/-- (composition lemma)
**Realization with a bound given by a demand is the soundness of a realiser**: the demand `Rd`
of primitive challenges, with errors `e`, is the backward component and the simulator the
forward component. -/
theorem realizesSim_iff_qdnSound_demand {C : Type w} (e : C → ℝ≥0∞) (R : Sys τ E O)
    (I : Sys υ EG OG) (S : Simulator E O EG OG V W) (Rd : RChal E O → Multiset C) :
    RealizesSim R I S (fun ζ Z => ((Rd ⟨ζ, Z⟩).map e).sum) ↔
      QDNSound (P := monomial PUnit.{1} C) (fun _ => e) (rsErr R I) (rsRealiser S Rd) :=
  ⟨fun h _ c => h c.1 c.2, fun h ζ Z => h PUnit.unit ⟨ζ, Z⟩⟩

/-- (composition lemma)
**Realization behind a simulator is quantitative Diller–Nahm soundness**: `RealizesSim R I S b`
holds exactly when the realiser with simulator `S` from the object of challenges with error
`b`, each challenge demanding itself once, is sound. -/
theorem realizesSim_iff_qdnSound (R : Sys τ E O) (I : Sys υ EG OG)
    (S : Simulator E O EG OG V W) (b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞) :
    RealizesSim R I S b ↔
      QDNSound (P := monomial PUnit.{1} (RChal E O)) (fun _ c => b c.1 c.2) (rsErr R I)
        (rsRealiser S fun c => {c}) := by
  refine Iff.trans ?_ (realizesSim_iff_qdnSound_demand (fun c : RChal E O => b c.1 c.2) R I S _)
  simp only [Multiset.map_singleton, Multiset.sum_singleton]

/-- (composition lemma)
**Realization without simulator is the soundness of the identity realiser**: `Realizes R I b`
holds exactly when the realiser with the identity simulator, each challenge demanding itself
once, is sound. -/
theorem realizes_iff_qdnSound_id (V : PubView E O) (R : Sys τ E O) (I : Sys υ E O)
    (b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞) :
    Realizes R I b ↔
      QDNSound (P := monomial PUnit.{1} (RChal E O)) (fun _ c => b c.1 c.2) (rsErr R I)
        (rsRealiser (Simulator.id E O V) fun c => {c}) :=
  realizesSim_iff_qdnSound R I (Simulator.id E O V) b

end Sound

/-! ## Composition -/

section Compose

variable {τ υ υ' E O EM OM EG OG : Type} {V : PubView E O} {U : PubView EM OM}
  {W : PubView EG OG}

/-- The container of realization behind a simulator with an environment reduction: a shape is a
simulator from `(E, O)` to `(EG, OG)` that is also an open system; a position is a challenge. -/
abbrev rsPolyR (E O EG OG : Type) (V : PubView E O) (W : PubView EG OG) : PFunctor.{1, 1} :=
  ⟨SimR E O EG OG V W, fun _ => RChal E O⟩

/-- The error of the UC object over simulators with an environment reduction: the error of
`rsErr` at the underlying simulator. -/
noncomputable def rsErrR (R : Sys τ E O) (I : Sys υ EG OG) : Err (rsPolyR E O EG OG V W) :=
  fun S c => rsErr R I S.toSimulator c

/-- The realiser with the simulator with an environment reduction `S` and demand `Rd`. -/
def rsRealiserR {C : Type w} (S : SimR E O EG OG V W) (Rd : RChal E O → Multiset C) :
    DNLens (monomial PUnit.{1} C) (rsPolyR E O EG OG V W) :=
  ⟨fun _ => S, fun _ c => Rd c⟩

/-- **The composition morphism of UC objects of realization.** Its forward component composes
the simulators; at a challenge `(ζ, Z)` it demands `(ζ, Z)` of the first object and the
environment `Z` reduced by the first simulator of the second. -/
noncomputable def rsCompose (E O EM OM EG OG : Type) (V : PubView E O) (U : PubView EM OM)
    (W : PubView EG OG) :
    DNLens ((rsPolyR E O EM OM V U).prod (rsPoly EM OM EG OG U W)) (rsPoly E O EG OG V W) where
  toFunA s := s.1.toSimulator.comp s.2
  toFunB s c := Sum.inl c ::ₘ {Sum.inr ⟨s.1.Ctx c.1, s.1.toOpen.reduceEnv c.2⟩}

/-- (composition lemma)
The composition morphism is quantitatively sound at every pair of simulators for which `J` and
the second simulator running with `I` are admissible for the first: `RealizesSim.comp`. -/
theorem qdnSoundAt_rsCompose (R : Sys τ E O) (J : Sys υ EM OM) (I : Sys υ' EG OG)
    (S₁ : SimR E O EM OM V U) (S₂ : Simulator EM OM EG OG U W) (hJ : S₁.Adm J)
    (hI : S₁.Adm (S₂.withSub I)) :
    QDNSoundAt (prodErr (rsErrR R J) (rsErr J I)) (rsErr R I)
      (rsCompose E O EM OM EG OG V U W) (S₁, S₂) := by
  rintro ⟨ζ, Z⟩
  have h : rsErr R I (S₁.toSimulator.comp S₂) ⟨ζ, Z⟩ ≤
      rsErrR R J S₁ ⟨ζ, Z⟩ + rsErr J I S₂ ⟨S₁.Ctx ζ, S₁.toOpen.reduceEnv Z⟩ :=
    RealizesSim.comp (R := R) S₁ S₂ hJ hI
      (b₁ := fun ζ Z => rsErrR R J S₁ ⟨ζ, Z⟩) (b₂ := fun ζ Z => rsErr J I S₂ ⟨ζ, Z⟩)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) ζ Z
  simpa [rsCompose, prodErr] using h

/-- The error of a primitive challenge of a pair of realisations: `b₁` on the challenges of
the first, `b₂` on those of the second. -/
noncomputable def pairBound (b₁ : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞)
    (b₂ : (ζ : Type) → Env (Strat ζ EM OM) ζ → ℝ≥0∞) : RChal E O ⊕ RChal EM OM → ℝ≥0∞ :=
  Sum.elim (fun c => b₁ c.1 c.2) fun c => b₂ c.1 c.2

/-- (composition lemma)
**Composition of realizations behind simulators as composition of Diller–Nahm morphisms**: the
statement of `RealizesSim.comp`. The realisers of the two statements are paired over the sum of
their challenges and composed with `rsCompose`, which is sound at the pair of simulators; the
composite is the realiser of the composite statement. -/
theorem RealizesSim.comp_of_qdn {R : Sys τ E O} {J : Sys υ EM OM} {I : Sys υ' EG OG}
    (S₁ : SimR E O EM OM V U) (S₂ : Simulator EM OM EG OG U W)
    (hJ : S₁.Adm J) (hI : S₁.Adm (S₂.withSub I))
    {b₁ : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ EM OM) ζ → ℝ≥0∞}
    (h₁ : RealizesSim R J S₁.toSimulator b₁) (h₂ : RealizesSim J I S₂ b₂) :
    RealizesSim R I (S₁.toSimulator.comp S₂)
      (fun ζ Z => b₁ ζ Z + b₂ (S₁.Ctx ζ) (S₁.toOpen.reduceEnv Z)) := by
  have hr₁ : QDNSound (P := monomial PUnit.{1} (RChal E O ⊕ RChal EM OM))
      (fun _ => pairBound b₁ b₂) (rsErrR R J) (rsRealiserR S₁ fun c => {Sum.inl c}) := by
    intro x c
    refine (h₁ c.1 c.2).trans (le_of_eq ?_)
    simp [rsRealiserR, pairBound]
  have hr₂ : QDNSound (P := monomial PUnit.{1} (RChal E O ⊕ RChal EM OM))
      (fun _ => pairBound b₁ b₂) (rsErr J I) (rsRealiser S₂ fun c => {Sum.inr c}) := by
    intro x c
    refine (h₂ c.1 c.2).trans (le_of_eq ?_)
    simp [rsRealiser, pairBound]
  have hc := qdnSoundAt_comp ((hr₁.pair hr₂) PUnit.unit) (qdnSoundAt_rsCompose R J I S₁ S₂ hJ hI)
  intro ζ Z
  refine (hc ⟨ζ, Z⟩).trans (le_of_eq ?_)
  simp [DNLens.comp, DNLens.pair, rsCompose, rsRealiser, rsRealiserR, pairBound]

end Compose

end CatCrypt.Crypto.UCDialecticaRealizes
