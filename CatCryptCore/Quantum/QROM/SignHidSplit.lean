/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProg
public import CatCryptCore.Quantum.QROM.SignProgSplit
public import CatCryptCore.Quantum.QROM.AdaptiveReprogram

/-!
# Split systems that differ in the continuation, and reads with programmed entries

Two split systems of the same base system and marks that differ in the continuation differ in
acceptance by a potential times the cost of one continuation step. The reads of `rwKey` with
selected entries taking pads.

## Main definitions

* `rwKeyM` — the reads of `rwKey`, with the selected entries taking pads that are written at
  their points or not used on the database

## Main results

* `absDiff_viewAcc_splitSys_post_le` — the difference of acceptance of two split systems
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)
open CatCrypt.Quantum.QROM.SignProg

noncomputable section

namespace CatCrypt.Quantum.QROM.SignHidSplit

section Split

variable {H τ E O C Y W ζ : Type} [Fintype H] [DecidableEq H] [Fintype W] {d : ℕ}

/-- **Two split systems that differ in the continuation.** Let `D` and `D'` have the same base
system and marks, and let the steps of the second system map the level `N` of the
invariant `Inv` to `lvl N t e`. Let the potentials `Ψ` (the marked steps left) and `Φ` (the
weight still to be added) satisfy: a step lowers `Ψ` by one when it is marked and does not raise it
otherwise, and `lvl N t e + Φ` of the next state is at most `N + 1 + Φ t`. If a marked step of the
two systems is within `cost (N + Φ t)` relative to the level `N`, then the acceptance
probabilities of an environment with `T` activations differ by at most
`Ψ t₀ · cost (T + Φ t₀)`. -/
theorem absDiff_viewAcc_splitSys_post_le (D D' : SplitData H τ E O C Y d)
    (hb : D'.base = D.base) (hm : D'.mark = D.mark)
    (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y)
    (Inv : ℕ → Set H) (lvl : ℕ → τ → E → ℕ)
    (hI : ∀ N t e, MapsSupp ((splitSys D' ν hν f).step t e) (Prod.snd ⁻¹' Inv N)
      (fun _ => Prod.snd ⁻¹' Inv (lvl N t e)))
    (Ψ Φ : τ → ℕ) (cost : ℕ → ℝ≥0∞) (hcost : Monotone cost)
    (hΨ : ∀ t e (q : τ × O), ((splitSys D' ν hν f).step t e).branch q ≠ 0 →
      Ψ q.1 + (if D.mark t e then 1 else 0) ≤ Ψ t)
    (hΦ : ∀ N t e (q : τ × O), ((splitSys D' ν hν f).step t e).branch q ≠ 0 →
      lvl N t e + Φ q.1 ≤ N + 1 + Φ t)
    (hpos : ∀ t e, D.mark t e = true → 0 < Ψ t)
    (hstep : ∀ N t e, D.mark t e = true →
      sidistOn (Prod.snd ⁻¹' Inv N) ((splitSys D ν hν f).step t e)
        ((splitSys D' ν hν f).step t e) ≤ cost (N + Φ t))
    (hmem : D.base.initReg ∈ Inv 0) (G : QStratAcc ζ E O d) :
    absDiff (viewAcc (splitSys D ν hν f) G) (viewAcc (splitSys D' ν hν f) G) ≤
      Ψ D.base.init * cost (G.strat.rounds + Φ D.base.init) := by
  refine (absDiff_viewAcc_le_sidist _ _ G).trans ?_
  have h := sidist_qview_le_graded (splitSys D ν hν f) (splitSys D' ν hν f) G.strat Inv lvl hI
    (fun k N t => (Ψ t : ℝ≥0∞) * cost (N + k + Φ t)) ?_ ?_ ?_ 0 hmem
  · refine h.trans (le_of_eq ?_)
    simp only [zero_add]
    rfl
  · intro k N t e
    have hsup : ∀ j : ℕ, (∀ q : τ × O, ((splitSys D' ν hν f).step t e).branch q ≠ 0 →
        Ψ q.1 ≤ j) →
        ⨆ (q : τ × O) (_ : ((splitSys D' ν hν f).step t e).branch q ≠ 0),
          (Ψ q.1 : ℝ≥0∞) * cost (lvl N t e + k + Φ q.1) ≤ j * cost (N + (k + 1) + Φ t) := by
      intro j hj
      refine iSup₂_le fun q hq => ?_
      have h1 := hΦ N t e q hq
      gcongr
      · exact_mod_cast hj q hq
      · exact hcost (by omega)
    by_cases hmk : D.mark t e = true
    · obtain ⟨j, hj⟩ : ∃ j, Ψ t = j + 1 := ⟨Ψ t - 1, by have := hpos t e hmk; omega⟩
      refine (add_le_add ((hstep N t e hmk).trans
        (hcost (show N + Φ t ≤ N + (k + 1) + Φ t by omega)))
        (hsup j fun q hq => ?_)).trans (le_of_eq ?_)
      · have := hΨ t e q hq
        simp only [hmk, ite_true] at this
        omega
      · rw [hj]
        push_cast
        ring
    · have hfalse : D.mark t e = false := by simpa using hmk
      have heq : (splitSys D ν hν f).step t e = (splitSys D' ν hν f).step t e := by
        simp only [splitSys_step, hm, hb, hfalse, Bool.false_eq_true, ite_false]
      rw [heq, sidistOn_self, zero_add]
      exact hsup (Ψ t) fun q hq => by
        have := hΨ t e q hq
        simp only [hfalse, Bool.false_eq_true, ite_false, add_zero] at this
        exact this
  · change D.base.init = D'.base.init
    rw [hb]
  · change D.base.initReg = D'.base.initReg
    rw [hb]

end Split

section Reads

variable {m n : ℕ}

/-- The reads of `rwKey` with the entries selected by `sel` programmed: a selected entry `i`
takes the pad `pads i`, which is written at its point when `wr = true` and not used on the
database when `wr = false`; the other entries are read. -/
def rwKeyM (wr : Bool) {μ' : ℕ} {Ch' : Type} (key : (Fin μ' → Ch') → Fin μ' → Fin m)
    (sel : (Fin μ' → Ch') → Fin μ' → Bool) (eY : Ch' ≃ Fin n) {β : Type} (b : ℕ)
    (pads : Fin μ' → Fin n) (k : (Fin μ' → Ch') → RWProg m n β) :
    ℕ → (Fin μ' → Ch') → RWProg m n β
  | 0, v => k v
  | j + 1, v =>
    if h : μ' - (j + b + 1) < μ' then
      if sel v ⟨μ' - (j + b + 1), h⟩ then
        (if wr then RWProg.write (key v ⟨μ' - (j + b + 1), h⟩) (pads ⟨μ' - (j + b + 1), h⟩)
          else id)
          (rwKeyM wr key sel eY b pads k j
            (Function.update v ⟨μ' - (j + b + 1), h⟩ (eY.symm (pads ⟨μ' - (j + b + 1), h⟩))))
      else
        .read (key v ⟨μ' - (j + b + 1), h⟩) fun y =>
          rwKeyM wr key sel eY b pads k j (Function.update v ⟨μ' - (j + b + 1), h⟩ (eY.symm y))
    else k v

end Reads

end CatCrypt.Quantum.QROM.SignHidSplit
