/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics

/-!
# Squirrel protocols with an idle event

The system `P.sys` of a protocol draws the valuation of the names at the first activation, so
no event of it leaves the state unchanged at every state. The system `P.sysI` draws the
valuation at the first activation of an enabled event; an action instance that depends on itself
is never enabled, so its events are idle events of `P.sysI` (`MultiHybrid.IdleAt`). The views of
`P.sysI` are those of `P.sys` (both are the average over the valuations of
`KeyedSys.view_lazy`), so every `Indist P.sys Q.sys ε` transfers to the systems `sysI` with the
same bound, and `MultiHybrid.realizes_compose` substitutes it under any multi-call hybrid.

## Main results

* `SqProto.keyedI`, `SqProto.sysI` — the keyed system that reads the valuation at enabled events
  only, and its lazily keyed system.
* `SqProto.view_sysI` — the views of `P.sysI` are those of `P.sys`.
* `SqProto.indist_sysI` — a realization between the systems `sys` is one between the systems
  `sysI`.
* `SqProto.idleAt_sysI` — an event of a self-dependent instance is idle.
* `ActSig.withIdle`, `SqProto.withIdle`, `SqProto.withIdle_dep_none` — one added action, never
  enabled.
* `SqProto.indist_compose` — a realization of `sys` under a multi-call hybrid, an instance of
  `MultiHybrid.realizes_compose`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

namespace SqProto

open Classical in
/-- The protocol as a keyed system that reads the valuation at the enabled events only: the
keyed system `P.keyed` whose `uses` is the enabledness of the event. -/
noncomputable def keyedI (P : SqProto N F A) :
    KeyedSys (NameVal N) (SqHist F A) (SqEv F A) (SqOut F) where
  init := []
  step ν h e := SPComp.pure (P.stepK ν h e)
  step₀ h _ := SPComp.pure (h, (false, .empty))
  uses h e := decide (P.Enabled h e.act e.ix)

/-- The system of a protocol that draws the valuation at the first activation of an enabled
event. -/
noncomputable def sysI (P : SqProto N F A) : Sys (SqState F A) (SqEv F A) (SqOut F) :=
  P.keyedI.lazy (nameDist N)

/-- A step at an event that is not enabled leaves the history and outputs `(false, empty)`. -/
theorem stepK_of_not_enabled (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (he : ¬ P.Enabled h e.act e.ix) : P.stepK ν h e = (h, (false, .empty)) := by
  simp [stepK, he]

/-- A self-dependent instance is never enabled. -/
theorem not_enabled_of_dep_self (P : SqProto N F A) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (hself : P.dep a i a i = true) : ¬ P.Enabled h a i :=
  fun he => he.1 (he.2 a i hself)

/-- **The views of `sysI` are those of `sys`.** -/
theorem view_sysI (P : SqProto N F A) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view P.sysI Z = view P.sys Z := by
  rw [sysI, P.view_sys, KeyedSys.view_lazy _ _ (fun ν h e hu => by
      simp only [keyedI, decide_eq_false_iff_not] at hu
      simp [keyedI, stepK_of_not_enabled P ν h e hu]),
    nameDist, ofPMF_uniformFintype, sampleFrom_uniform]
  rfl

/-- An event of a self-dependent instance is idle in `sysI`: it leaves the state and outputs
`(false, empty)`. -/
theorem idleAt_sysI (P : SqProto N F A) (a : A.Act) (i : A.Ix a)
    (hself : P.dep a i a i = true) (inp : SqMsg F) :
    MultiHybrid.IdleAt P.sysI ⟨a, i, inp⟩ (false, .empty) := by
  rintro ⟨_ | ν, h⟩
  · have hu : P.keyedI.uses h ⟨a, i, inp⟩ = false := by
      simpa [keyedI] using not_enabled_of_dep_self P h a i hself
    rw [sysI, KeyedSys.lazy_step_none_of_not_uses _ _ hu]
    simp [keyedI]
  · simp [sysI, KeyedSys.lazy, KeyedSys.lazyStep, keyedI,
      stepK_of_not_enabled P ν h ⟨a, i, inp⟩ (not_enabled_of_dep_self P h a i hself)]

end SqProto

/-- **A realization between the systems `sysI`**, with the same bound. -/
theorem SqProto.indist_sysI {P Q : SqProto N F A} {ε : SqBound F A}
    (h : Indist P.sys Q.sys ε) :
    Indist P.sysI Q.sysI ε := by
  intro ζ
  have hP : (view P.sysI : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view P.sys :=
    funext P.view_sysI
  have hQ : (view Q.sysI : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view Q.sys :=
    funext Q.view_sysI
  rw [hP, hQ]
  exact h ζ

/-- The action signature with one more action `none` of index type `Unit`. -/
def ActSig.withIdle (A : ActSig) : ActSig where
  Act := Option A.Act
  Ix o := o.elim Unit A.Ix
  ixFin o := by cases o <;> dsimp only [Option.elim] <;> infer_instance
  ixDec o := by cases o <;> dsimp only [Option.elim] <;> infer_instance

/-- The protocol with the idle action `none`: condition `false`, output `false`, dependent on
itself; the actions `some a` are those of `P`. -/
def SqProto.withIdle (P : SqProto N F A) : SqProto N F A.withIdle where
  cond o := match o with
    | none => fun _ => .bool false
    | some a => P.cond a
  out o := match o with
    | none => fun _ => .bool false
    | some a => P.out a
  dep o i o' j := match o, o' with
    | none, none => true
    | some a, some b => P.dep a i b j
    | _, _ => false

/-- Unfolding lemma of `SqProto.withIdle`: the idle action depends on itself. -/
theorem SqProto.withIdle_dep_none (P : SqProto N F A) :
    P.withIdle.dep none () none () = true := rfl

/-- **A realization of `sys` under a multi-call hybrid.** If `π` running with
`Q.sysI` realizes `I` with bound `b₁` and `P.sys` realizes `Q.sys` with bound `ε`, then `π`
running with `P.sysI` realizes `I` with bound `ε` at the reduced environment plus `b₁`. The
instance `(a₀, i₀)`, self-dependent in `P` and `Q`, gives the idle event. -/
theorem SqProto.indist_compose {σ E O υ' : Type} (π : MultiHybrid σ E O (SqEv F A) (SqOut F))
    {P Q : SqProto N F A} {ε : SqBound F A} (a₀ : A.Act) (i₀ : A.Ix a₀) (inp₀ : SqMsg F)
    (hP : P.dep a₀ i₀ a₀ i₀ = true) (hQ : Q.dep a₀ i₀ a₀ i₀ = true) (I : Sys υ' E O)
    (b₁ : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞)
    (h₁ : Indist (π.withSub Q.sysI) I b₁) (h₂ : Indist P.sys Q.sys ε) :
    Indist (π.withSub P.sysI) I fun ζ Z =>
      ε (MultiHybrid.RState σ ζ (SqEv F A) O) (π.reduceEnv ⟨a₀, i₀, inp₀⟩ Z) + b₁ ζ Z :=
  MultiHybrid.realizes_compose π ⟨a₀, i₀, inp₀⟩ (false, .empty) (false, .empty) P.sysI Q.sysI I
    (P.idleAt_sysI a₀ i₀ hP inp₀) (Q.idleAt_sysI a₀ i₀ hQ inp₀) b₁ ε h₁
    (SqProto.indist_sysI h₂)

end CatCrypt.Crypto.SquirrelLogic
