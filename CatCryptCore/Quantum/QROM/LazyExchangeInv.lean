/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.LazyExchangeMem
public import CatCryptCore.Quantum.QROM.ProtocolAdaptiveMem
public import CatCryptCore.Quantum.QRealizesStep

/-!
# Exact squares along an intertwiner on an invariant

The joint run of an environment with memory against `R`, followed by an intertwiner `T`, is
`T` followed by the joint run against `N` when the steps of `R` and `N` form exact squares
along `T` at the states of an invariant `Inv` of `R`: `Inv` holds at the initial state, and
a step of `R` from a state of `Inv` has zero branch at every outcome whose state lies outside
`Inv`. Squares at states outside `Inv` are not required.

The classical drawing challenger `rndDrawSys` keeps an invariant when every value that a signer
program of a state of the invariant yields leads, through the draw, to a state of the invariant.
A nonzero branch of the classical run `runC` of a signer program is at a value the program
yields.

## Main results

* `qloopQ_intertwine_on` — the joint runs along an intertwiner, from a state of the invariant
* `qviewQ_eq_of_intertwine_on` — equal views against every environment with memory
* `qviewQ_drawT_eq_on` — the instance at the drawing intertwiner `drawT`
* `SignProg.yields_of_runC_branch_ne_zero` — a nonzero branch of `runC` is at a yielded value
* `rndDrawSys_keep` — the drawing challenger keeps an invariant that its rounds keep
* `branch_frame_eq_zero`, `branch_ne_zero_of_relabel` — zero branches under framing and
  relabelling
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Exact squares on an invariant -/

/-- A framed subinstrument has zero branch where the subinstrument has zero branch. -/
theorem branch_frame_eq_zero {A B α : Type} [Fintype A] [Fintype B] {X : SubInstrument A B α}
    (K : Type) [Fintype K] {p : α} (h : X.branch p = 0) : (X.frame K).branch p = 0 :=
  LinearMap.ext fun ρ => by simp [DSubInstrument.branch_frame_apply, h]

section Intertwine

variable {H C K : Type} [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C] [Fintype K]
  [DecidableEq K] {τ γ ζ E O : Type} {d : ℕ}

omit [DecidableEq K] in
/-- **Joint runs along an intertwiner on an invariant.** If the steps of `R` keep `Inv` and
form exact squares with the steps of `N` along `T` at the states of `Inv`, the joint run of
an environment with memory against `R` from a state of `Inv`, followed by `T`, is `T`
followed by the joint run against `N`. -/
theorem qloopQ_intertwine_on (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d} (Inv : τ → Prop)
    (hkeep : ∀ t e p, Inv t → ¬ Inv p.1 → (R.step t e).branch p = 0)
    (hstep : ∀ t e, Inv t → ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (Z : QStratQ K ζ E O d) : ∀ (n : ℕ) (c : ζ × τ), Inv c.2 →
      (qloopQ R Z n c).bind (fun c' => ((T.map c'.2).frame K).bind fun u =>
        SubInstrument.pure (c'.1, u)) =
      ((T.map c.2).frame K).bind fun u => qloopQ N Z n (c.1, u) := by
  intro n
  induction n with
  | zero =>
    intro c _
    simp only [qloopQ, SubInstrument.pure_bind]
  | succ n ih =>
    rintro ⟨z, t⟩ ht
    have hs : ∀ a : ζ × E, (((R.step t a.2).frame K).bind fun p =>
        (envPlace H (Z.obs a.1 p.2)).bind fun z' =>
          (qloopQ R Z n (z', p.1)).bind fun c' => ((T.map c'.2).frame K).bind fun u =>
            SubInstrument.pure (c'.1, u)) =
        ((T.map t).frame K).bind fun u => ((N.step u a.2).frame K).bind fun p =>
          (envPlace C (Z.obs a.1 p.2)).bind fun z' => qloopQ N Z n (z', p.1) := by
      intro a
      have hf := congrArg (fun X => (X.frame K).bind fun q =>
        (envPlace C (Z.obs a.1 q.2)).bind fun z' => qloopQ N Z n (z', q.1)) (hstep t a.2 ht)
      simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
        SubInstrument.pure_bind] at hf
      rw [← hf]
      refine bind_congr_of_branch fun p hp => ?_
      have hp' : Inv p.1 := by
        by_contra hn
        exact hp (branch_frame_eq_zero K (hkeep t a.2 p ht hn))
      have ih' : ∀ z', ((qloopQ R Z n (z', p.1)).bind fun c' => ((T.map c'.2).frame K).bind
          fun u => SubInstrument.pure (c'.1, u)) =
          ((T.map p.1).frame K).bind fun u => qloopQ N Z n (z', u) := fun z' => ih (z', p.1) hp'
      simp only [ih', T.comm_env_bind]
    simp only [qloopQ, SubInstrument.bind_assoc, hs]
    rw [T.comm_env_bind]

/-- **Views along an intertwiner on an invariant.** If the initial states correspond along
`T`, `Inv` holds at the initial state of `R`, the steps of `R` keep `Inv` and the steps
form exact squares at the states of `Inv`, the views of every environment with memory against
`R` and `N` are equal. -/
theorem qviewQ_eq_of_intertwine_on (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d} (Inv : τ → Prop)
    (hinit : (appendBasis R.initReg : SubInstrument (Fin d) (Fin d × H) Unit).bind
      (fun _ => T.map R.init) = (appendBasis N.initReg).bind fun _ => SubInstrument.pure N.init)
    (h0 : Inv R.init)
    (hkeep : ∀ t e p, Inv t → ¬ Inv p.1 → (R.step t e).branch p = 0)
    (hstep : ∀ t e, Inv t → ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (Z : QStratQ K ζ E O d) : qviewQ R Z = qviewQ N Z := by
  have hR : qviewQ R Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        ((qloopQ R Z Z.rounds (Z.init, R.init)).bind fun c =>
          ((T.map c.2).frame K).bind fun u => SubInstrument.pure (c.1, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    simp only [qviewQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      frame_bind_discardRight, T.total_bind]
  have hN : qviewQ N Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        (((T.map R.init).frame K).bind fun u => qloopQ N Z Z.rounds (Z.init, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Z.initReg).bind fun _ =>
        (qloopQ N Z Z.rounds (Z.init, u)).bind fun c =>
          (discardRight : SubInstrument ((Fin d × C) × K) (Fin d × C) K).bind fun _ =>
            (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind fun _ =>
              SubInstrument.pure c.1) hinit
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [qviewQ, SubInstrument.bind_assoc, appendBasis_bind_frame_comm]
    exact hi.symm
  rw [hR, hN, qloopQ_intertwine_on T Inv hkeep hstep Z _ _ h0]

end Intertwine

/-! ## The drawing intertwiner on an invariant -/

section Exchange

variable {H K W : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype W]
  {τ γ ζ E O : Type} {d : ℕ}

/-- **Lazy sampling on an invariant, views.** A system `R` that draws a coin late and a system
`N` that draws it early, with initial states corresponding along `f`, an invariant of `R`
that holds initially and that the steps of `R` keep, and exact squares along `drawT` at the
states of the invariant, have equal views for every environment with memory. -/
theorem qviewQ_drawT_eq_on {R : QSys H τ E O d} {N : QSys H γ E O d} (μ : W → ℝ≥0)
    (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (hinit : ∀ ω, f ω R.init = N.init)
    (hreg : R.initReg = N.initReg) (Inv : τ → Prop) (h0 : Inv R.init)
    (hkeep : ∀ t e p, Inv t → ¬ Inv p.1 → (R.step t e).branch p = 0)
    (hstep : ∀ t e, Inv t → ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (Z : QStratQ K ζ E O d) : qviewQ R Z = qviewQ N Z := by
  refine qviewQ_eq_of_intertwine_on (drawT μ hμ f) Inv ?_ h0 hkeep hstep Z
  simp only [drawT, hinit, sampleLaw_bind_const, hreg]

end Exchange

/-! ## The drawing challenger keeps an invariant -/

namespace SignProg

variable {m n d : ℕ} {Ω : Type} [Fintype Ω] {α : Type}

/-- A nonzero branch of the classical run of a program against `H` is at a value the program
yields. -/
theorem yields_of_runC_branch_ne_zero (H : Fin m → Fin n) (p : SignProg m n Ω α) (a : α)
    (h : (p.runC H : CPComp d α).branch a ≠ 0) : p.Yields a := by
  induction p generalizing H with
  | ret b => grind [runC, Yields, CPComp.qpure, eq_of_pure_branch_ne_zero]
  | read x k ih => grind [runC, Yields]
  | write x v k ih => grind [runC, Yields]
  | attempt μ hμ pt k ih =>
    obtain ⟨ω, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    grind [Yields]

end SignProg

/-- A relabelled subinstrument has a nonzero branch only where the subinstrument has one. -/
theorem branch_ne_zero_of_relabel {A B α : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (q : SubInstrument A A α) (b : α) (h : (relabel e q).branch b ≠ 0) : q.branch b ≠ 0 :=
  fun h0 => h (by rw [relabel_branch, h0]; rfl)

section Draw

variable {m n w c a : ℕ} [NeZero n] {σ Ω β Δ : Type} [Fintype Ω] [Fintype Δ]

/-- **The drawing challenger keeps an invariant.** If every value `b` that the signer program
of a state of `Inv` yields leads, at every draw `δ`, to a state `(out b δ).1` of `Inv`, then
a step of `rndDrawSys` from a state of `Inv` has zero branch at every outcome whose state lies
outside `Inv`. -/
theorem rndDrawSys_keep (H : Fin m → Fin n) (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a) (Inv : σ → Prop)
    (hsig : ∀ s y b δ, Inv s → (sig s y).Yields b → Inv (out b δ).1) :
    ∀ s e p, Inv s → ¬ Inv p.1 →
      ((rndDrawSys (w := w) H s₀ sig μ hμ out).step s e).branch p = 0 := by
  intro s e p hs hn
  by_contra hp
  simp only [rndDrawSys] at hp
  have hX := branch_ne_zero_of_relabel _ _ _ hp
  cases e with
  | query =>
    obtain ⟨_, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ hX
    grind [eq_of_pure_branch_ne_zero, CPComp.qpure]
  | round y =>
    obtain ⟨b, hb, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ hX
    obtain ⟨δ, -, hd⟩ := exists_of_bind_branch_ne_zero _ _ _ hc
    grind [eq_of_pure_branch_ne_zero, SignProg.yields_of_runC_branch_ne_zero]

end Draw

end CatCrypt.Quantum.QROM
