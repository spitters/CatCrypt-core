/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOpen
public import CatCryptCore.Crypto.UCOracleGame

/-!
# Padded interfaces and the environment reduction through a multi-call hybrid

The environment reduction of a multi-call hybrid `π` (`MultiHybrid.reduce`) needs a subroutine
event `idle` that every admissible subroutine answers without a change of state. A subroutine
system `X` over `(Q, A)` has no such event in general. The padded interface `(Option Q, Option A)`
adds one: `Sys.pad X` steps as `X` on `some q` and answers `none` on `none` without a step, and
`MultiHybrid.pad π a₀` is `π` over the padded interface, reading the answer `none` as `a₀`.

A realization between two padded subroutine systems then transfers to a realization between the
protocol over the two subroutines, with no hypothesis on the subroutines.

## Main definitions

* `Sys.pad`: the padded system.
* `OProt.pad`: the protocol that forwards `some q` as the query `q` and answers `none` to
  `none` without a query.
* `MultiHybrid.pad`: a multi-call hybrid over the padded interface.

## Main results

* `Sys.idleAt_pad`: the padded system is idle at `none`.
* `MultiHybrid.withSub_pad`: `(π.pad a₀).withSub X.pad = π.withSub X`.
* `MultiHybrid.view_pad_withSub`: the two systems have the same view.
* `MultiHybrid.realizes_withSub_pad`: a realization between `X.pad` and `Y.pad` gives a
  realization between `π.withSub X` and `π.withSub Y`, at the reduced environment of the
  padded protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {σ τ υ ζ E O Q A : Type}

/-- The padded system: it steps as `X` on `some q` and answers `none` on `none`, without a step
and without a change of state. -/
noncomputable def Sys.pad (X : Sys τ Q A) : Sys τ (Option Q) (Option A) where
  init := X.init
  step t
    | none => SPComp.pure (t, none)
    | some q => SPComp.map (fun p => (p.1, some p.2)) (X.step t q)

/-- The padded system is idle at `none`. -/
theorem Sys.idleAt_pad (X : Sys τ Q A) : MultiHybrid.IdleAt X.pad none none := fun _ => rfl

/-- The protocol over the padded interface that forwards `some q` as the query `q` and answers
`none` to `none` without a query. -/
def OProt.pad : OProt Unit (Option Q) (Option A) Q A where
  init := ()
  step _
    | none => .ret ((), none)
    | some q => .query q fun a => .ret ((), some a)

/-- A multi-call hybrid over the padded interface: `π`, with the padded events `some g` for its
subroutine events and the answer `none` read as `a₀`. -/
noncomputable def MultiHybrid.pad (π : MultiHybrid σ E O Q A) (a₀ : A) :
    MultiHybrid σ E O (Option Q) (Option A) where
  init := π.init
  fuel := π.fuel
  start s e := SPComp.map (fun p => (p.1, p.2.map some id)) (π.start s e)
  resume s a := SPComp.map (fun p => (p.1, p.2.map some id)) (π.resume s (a.getD a₀))
  finish s a := π.finish s (a.getD a₀)
  start_noFail s e := Assumptions.SPComp.bind_noFail (π.start_noFail s e) fun _ =>
    SPComp.pure_noFail _
  resume_noFail s _ := Assumptions.SPComp.bind_noFail (π.resume_noFail s _) fun _ =>
    SPComp.pure_noFail _
  finish_noFail s _ := π.finish_noFail s _

namespace MultiHybrid

/-- The rest of an activation of `π.pad a₀` over `X.pad` from a decision of `π` is the rest of
the activation of `π` over `X`. -/
theorem drive_pad (π : MultiHybrid σ E O Q A) (a₀ : A) (X : Sys τ Q A) :
    ∀ (n : ℕ) (s : σ) (d : Q ⊕ O) (t : τ),
      (π.pad a₀).drive X.pad n s (d.map some id) t = π.drive X n s d t := by
  intro n
  induction n with
  | zero =>
    rintro s (g | o) t
    · simp [drive, Sys.pad, pad, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · simp [drive]
  | succ n ih =>
    rintro s (g | o) t
    · simp [drive, Sys.pad, pad, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, ← ih]
    · simp [drive]

/-- The padded protocol over the padded subroutine is the protocol over the subroutine. -/
theorem withSub_pad (π : MultiHybrid σ E O Q A) (a₀ : A) (X : Sys τ Q A) :
    (π.pad a₀).withSub X.pad = π.withSub X := by
  simp only [withSub, Sys.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext t e
  simp [pad, Sys.pad, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, ← drive_pad π a₀ X]

/-- The view of `Z` against the padded protocol over the padded subroutine is its view against
the protocol over the subroutine. -/
theorem view_pad_withSub (π : MultiHybrid σ E O Q A) (a₀ : A) (X : Sys τ Q A)
    (Z : Strat ζ E O) : view ((π.pad a₀).withSub X.pad) Z = view (π.withSub X) Z := by
  rw [withSub_pad]

/-- **Environment reduction through a multi-call hybrid, without a hypothesis on the
subroutines.** If the padded system `X.pad` realizes `Y.pad` with bound `b`, then `π.withSub X`
realizes `π.withSub Y` with bound `b` at the reduced environment of the padded protocol. -/
theorem realizes_withSub_pad (π : MultiHybrid σ E O Q A) (a₀ : A)
    {X : Sys τ Q A} {Y : Sys υ Q A}
    {b : (ζ : Type) → Env (Strat ζ (Option Q) (Option A)) ζ → ℝ≥0∞}
    (h : Realizes X.pad Y.pad b) :
    Realizes (π.withSub X) (π.withSub Y)
      (fun ζ Z => b (MultiHybrid.RState σ ζ (Option Q) O) ((π.pad a₀).reduceEnv none Z)) := by
  have h' := (Open.ofMultiHybrid (π.pad a₀) none).realizes_withSub
    ⟨none, Sys.idleAt_pad X⟩ ⟨none, Sys.idleAt_pad Y⟩ h
  intro ζ
  have h2 := h' ζ
  have e1 : (view (π.withSub X) : Strat ζ E O → SPComp ζ) =
      view ((Open.ofMultiHybrid (π.pad a₀) none).withSub X.pad) :=
    funext fun Z => (view_pad_withSub π a₀ X Z).symm
  have e2 : (view (π.withSub Y) : Strat ζ E O → SPComp ζ) =
      view ((Open.ofMultiHybrid (π.pad a₀) none).withSub Y.pad) :=
    funext fun Z => (view_pad_withSub π a₀ Y Z).symm
  rw [e1, e2]
  simp only [Open.reduceEnv_ofMultiHybrid] at h2
  exact h2

end MultiHybrid

/-! ## Padding a delayed draw -/

namespace Sys

variable {K : Type}

/-- **A delayed draw of the padded system.** Padding a delayed draw of a key gives a delayed draw
with the same invariant and conditional distribution: the idle event `none` neither draws nor
changes the state. -/
theorem DelayedDraw.pad {L : Sys σ Q A} {W : K → Sys τ Q A} {μ : PMF K} {Inv : σ → Prop}
    {D : σ → SDistr (K × τ)} (h : DelayedDraw L W μ Inv D) :
    DelayedDraw L.pad (fun k => (W k).pad) μ Inv D where
  init_inv := h.init_inv
  init := h.init
  mass := h.mass
  pres s e hs q hq := by
    cases e with
    | none =>
      rw [← isOutcome_pure hq]
      exact hs
    | some e =>
      change IsOutcome (SPComp.bind (L.step s e) fun p => SPComp.pure (p.1, some p.2)) q at hq
      obtain ⟨p, hp, hq⟩ := isOutcome_bind hq
      rw [← isOutcome_pure hq]
      exact h.pres s e hs p hp
  step s e hs := by
    cases e with
    | none =>
      simp only [Sys.pad, SPComp.map, SPComp.pure_bind]
    | some e =>
      have h2 := congrArg (fun c => SPComp.bind c fun x => SPComp.pure (x.1, some x.2))
        (h.step s e hs)
      simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at h2
      simp only [Sys.pad, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      exact h2

end Sys

end CatCrypt.Crypto.UCTransparent
