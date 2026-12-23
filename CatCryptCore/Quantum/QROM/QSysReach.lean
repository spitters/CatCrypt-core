/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStrat
public import CatCryptCore.Quantum.QSysIndep

/-!
# Systems that agree on the reachable states

Two quantum reactive systems with the same initial state and register give the same view to
every environment when their steps agree on the states of an invariant that holds initially
and that every step keeps: a step from a state of the invariant has zero branch at every
outcome whose state lies outside it.

The challenger with fresh coins and budget `k` keeps the invariant `s.2 ≤ k` on its number of
signing calls left, so a challenger whose fresh rounds answer with call-indexed coins of the
same law at the calls `1 ≤ r ≤ k` gives the same view.

## Main results

* `qloop_eq_of_inv` — the joint runs of two systems agree from every state of the invariant
* `qview_eq_of_inv`, `viewAcc_eq_of_inv` — the views of two systems that agree on an invariant
* `coinStep_branch_le` — a step of the challenger with fresh coins never raises the budget
* `qview_coinSys_eq_of_law`, `viewAcc_coinSys_eq_of_law` — the challenger with fresh coins and
  a challenger with call-indexed answers of the same law at the calls `1 ≤ r ≤ k`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open _root_.Quantum CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Agreement on an invariant -/

section Inv

variable {A B C α β : Type} [Fintype A] [Fintype B] [Fintype C]

/-- A sequence has zero branch at an outcome where every continuation reached with a nonzero
branch has zero branch. -/
theorem branch_bind_eq_zero_of {p : SubInstrument A B α} {k : α → SubInstrument B C β} {b : β}
    (h : ∀ a, p.branch a ≠ 0 → (k a).branch b = 0) : (p.bind k).branch b = 0 := by
  refine LinearMap.ext fun ρ => ?_
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply, LinearMap.zero_apply]
  refine (tsum_congr fun a => ?_).trans tsum_zero
  by_cases ha : p.branch a = 0
  · simp [ha]
  · simp [h a ha]

variable {H : Type} [Fintype H] [DecidableEq H] {τ ζ E O : Type} {d : ℕ}

omit [DecidableEq H] in
/-- **Runs agree on an invariant.** If every step of `S` from a state of `Inv` reaches only
states of `Inv` and agrees there with the step of `S'`, the joint runs of `S` and `S'` agree
from every state of `Inv`. -/
theorem qloop_eq_of_inv (S S' : QSys H τ E O d) (Inv : τ → Prop)
    (hkeep : ∀ s e p, Inv s → ¬ Inv p.1 → (S.step s e).branch p = 0)
    (hstep : ∀ s e, Inv s → S.step s e = S'.step s e) (Z : QStrat ζ E O d) :
    ∀ (n : ℕ) (z : ζ) (t : τ), Inv t → qloop S Z n (z, t) = qloop S' Z n (z, t) := by
  intro n
  induction n with
  | zero => intro z t _; rfl
  | succ n ih =>
    intro z t ht
    simp only [qloop]
    refine congrArg _ (funext fun a => ?_)
    rw [← hstep t a.2 ht]
    refine bind_congr_of_branch fun p hp => ?_
    have hp' : Inv p.1 := by
      by_contra hn
      exact hp (hkeep t a.2 p ht hn)
    exact congrArg _ (funext fun z' => ih z' p.1 hp')

/-- **Views agree on an invariant.** Two systems with the same initial state and register whose
steps agree on an invariant that holds initially and that the steps of `S` keep give the same
view to every environment. -/
theorem qview_eq_of_inv (S S' : QSys H τ E O d) (Inv : τ → Prop) (hi : S.init = S'.init)
    (hr : S.initReg = S'.initReg) (h0 : Inv S.init)
    (hkeep : ∀ s e p, Inv s → ¬ Inv p.1 → (S.step s e).branch p = 0)
    (hstep : ∀ s e, Inv s → S.step s e = S'.step s e) (Z : QStrat ζ E O d) :
    qview S Z = qview S' Z := by
  unfold qview
  rw [qloop_eq_of_inv S S' Inv hkeep hstep Z _ _ _ h0, hi, hr]

/-- The acceptance probabilities of two systems that agree on an invariant are equal. -/
theorem viewAcc_eq_of_inv (S S' : QSys H τ E O d) (Inv : τ → Prop) (hi : S.init = S'.init)
    (hr : S.initReg = S'.initReg) (h0 : Inv S.init)
    (hkeep : ∀ s e p, Inv s → ¬ Inv p.1 → (S.step s e).branch p = 0)
    (hstep : ∀ s e, Inv s → S.step s e = S'.step s e) (G : QStratAcc ζ E O d) :
    viewAcc S G = viewAcc S' G := by
  unfold viewAcc
  rw [qview_eq_of_inv S S' Inv hi hr h0 hkeep hstep]

end Inv

/-! ## The budget of the challenger with fresh coins -/

section Coin

variable {m n w c a T : ℕ} [NeZero n] {Msg β Co Co' : Type} [Fintype Co] [Nonempty Co]
  [Fintype Co'] [Nonempty Co']

/-- A step of the challenger with fresh coins reaches only states with at most as many signing
calls left. -/
theorem coinStep_branch_le (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : Msg → Co → Option β) (s : SignerState c a)
    (e : QROMEvent c) (p : SignerState c a × QROMOut a)
    (hp : (coinStep (w := w) H eQ eA out s e).branch p ≠ 0) : p.1.2 ≤ s.2 := by
  have hpure : ∀ x : SignerState c a × QROMOut a,
      (CPComp.qpure x : CPComp (m * n * w) (SignerState c a × QROMOut a)).branch p ≠ 0 → p = x := by
    intro x hx
    by_contra hne
    exact hx (SubInstrument.branch_pure_of_ne hne)
  by_contra hlt
  apply hp
  cases e with
  | query =>
    unfold coinStep
    refine branch_bind_eq_zero_of fun _ _ => ?_
    by_contra h
    rw [hpure _ h] at hlt
    exact hlt le_rfl
  | round y =>
    unfold coinStep signerRound
    rcases hs : s.1 y with _ | b
    · by_cases h0 : s.2 = 0
      · simp only [hs, h0, ite_true]
        by_contra h
        rw [hpure _ h] at hlt
        exact hlt le_rfl
      · simp only [hs, h0, ite_false]
        refine branch_bind_eq_zero_of fun _ _ => ?_
        by_contra h
        rw [hpure _ h] at hlt
        exact hlt (Nat.sub_le _ _)
    · simp only [hs]
      by_contra h
      rw [hpure _ h] at hlt
      exact hlt le_rfl

/-- With signing calls left, the steps of two challengers with fresh coins of the same law at
every message are equal. -/
theorem coinStep_eq_of_law' (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (o : Msg → Co' → Option β) (o' : Msg → Co → Option β)
    (s : SignerState c a) (e : QROMEvent c)
    (hlaw : 1 ≤ s.2 → ∀ μ (g : Option β → ℝ≥0∞), ∑ ω, (cardLaw Co' ω : ℝ≥0∞) * g (o μ ω) =
      ∑ ω, (cardLaw Co ω : ℝ≥0∞) * g (o' μ ω)) :
    coinStep (w := w) H eQ eA o s e = coinStep (w := w) H eQ eA o' s e := by
  cases e with
  | query => rfl
  | round y =>
    unfold coinStep signerRound
    rcases hs : s.1 y with _ | b
    · by_cases h0 : s.2 = 0
      · simp only [hs, h0, ite_true]
      · simp only [hs, h0, ite_false]
        exact sampleLaw_bind_comp_eq _ _ _ _ (o _) (o' _) (hlaw (by omega) _)
          fun x => CPComp.qpure
            ((((Function.update s.1 y (some (eA x)), s.2 - 1) : SignerState c a)),
              QROMOut.answer (eA x))
    · simp only [hs]

/-- **The challenger with fresh coins against call-indexed answers.** A challenger `S'` with the
initial state of `coinSys o k` whose step at a state `s` is the step of the challenger with
fresh coins answering `out s.2` gives the same view as `coinSys o k` when the answers `out r`
have the law of `o` at the calls `1 ≤ r ≤ k`. -/
theorem qview_coinSys_eq_of_law {ζ : Type} (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (o : Msg → Co' → Option β) (out : ℕ → Msg → Co → Option β) (k : ℕ)
    (hlaw : ∀ r, 1 ≤ r → r ≤ k → ∀ μ (g : Option β → ℝ≥0∞),
      ∑ ω, (cardLaw Co' ω : ℝ≥0∞) * g (o μ ω) = ∑ ω, (cardLaw Co ω : ℝ≥0∞) * g (out r μ ω))
    (S' : QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w))
    (hi : S'.init = ((fun _ => none), k))
    (hS : ∀ s e, S'.step s e =
      relabel (Equiv.prodPUnit _).symm (coinStep (w := w) H eQ eA (out s.2) s e))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qview (coinSys (w := w) H eQ eA o k) Z = qview S' Z := by
  refine qview_eq_of_inv (coinSys (w := w) H eQ eA o k) S' (fun s : SignerState c a => s.2 ≤ k)
    hi.symm rfl (le_refl k) ?_ ?_ Z
  · intro s e p hs hp
    by_contra h
    apply hp
    have h' : (coinStep (w := w) H eQ eA o s e).branch p ≠ 0 := by
      intro h0
      apply h
      change (relabel _ (coinStep (w := w) H eQ eA o s e)).branch p = 0
      rw [relabel_branch, h0]
      rfl
    exact (coinStep_branch_le H eQ eA o s e p h').trans hs
  · intro s e hs
    rw [hS]
    change relabel (Equiv.prodPUnit _).symm (coinStep (w := w) H eQ eA o s e) = _
    exact congrArg _ (coinStep_eq_of_law' H eQ eA o (out s.2) s e fun h1 => hlaw s.2 h1 hs)

/-- The acceptance probabilities of the challenger with fresh coins and of a challenger with
call-indexed answers of the same law at the calls `1 ≤ r ≤ k` are equal. -/
theorem viewAcc_coinSys_eq_of_law {ζ : Type} (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (o : Msg → Co' → Option β) (out : ℕ → Msg → Co → Option β) (k : ℕ)
    (hlaw : ∀ r, 1 ≤ r → r ≤ k → ∀ μ (g : Option β → ℝ≥0∞),
      ∑ ω, (cardLaw Co' ω : ℝ≥0∞) * g (o μ ω) = ∑ ω, (cardLaw Co ω : ℝ≥0∞) * g (out r μ ω))
    (S' : QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w))
    (hi : S'.init = ((fun _ => none), k))
    (hS : ∀ s e, S'.step s e =
      relabel (Equiv.prodPUnit _).symm (coinStep (w := w) H eQ eA (out s.2) s e))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (coinSys (w := w) H eQ eA o k) G = viewAcc S' G := by
  unfold viewAcc
  rw [qview_coinSys_eq_of_law H eQ eA o out k hlaw S' hi hS]

end Coin

end CatCrypt.Quantum.QROM
