/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.Core.SPTreeTimedOps
import all CatCryptCore.Core.SPTreeTimed

/-!
# Time bounds of costed syntax trees

Equations of `SPTree.Timed.TimeBound` at each constructor, monotonicity, and the time bound of
the costed bind `SPTree.Timed.bind`.

## Main results

* `SPTree.Timed.timeBound_ret`, `SPTree.Timed.timeBound_sample`,
  `SPTree.Timed.timeBound_sampleDist`, `SPTree.Timed.timeBound_get`,
  `SPTree.Timed.timeBound_set`, `SPTree.Timed.timeBound_fail`,
  `SPTree.Timed.timeBound_load` — the equation of `TimeBound` at each constructor
* `SPTree.Timed.timeBound_mono` — monotonicity in the number of units
* `SPTree.Timed.bind_fst_le` — a bound on the step cost of a costed bind
* `SPTree.Timed.timeBound_bind` — time bounds add along the costed bind
-/

@[expose] public meta section

set_option autoImplicit false

namespace CatCrypt.Core

namespace SPTree.Timed

variable {α β : Type}

/-- `TimeBound` at `ret`: the defining clause. -/
@[simp] theorem timeBound_ret (a : α) (t : ℕ) : (ret a : SPTree.Timed α).TimeBound t = True := by
  simp [TimeBound]

/-- `TimeBound` at `sample`: the defining clause. -/
@[simp] theorem timeBound_sample (γ : Type) (finγ : Fintype γ) (neγ : Nonempty γ) (c : γ → ℕ)
    (k : γ → SPTree.Timed α) (t : ℕ) :
    (sample γ finγ neγ c k).TimeBound t =
      (1 ≤ t ∧ ∀ b, 1 + c b ≤ t ∧ (k b).TimeBound (t - (1 + c b))) := by
  simp [TimeBound]

/-- `TimeBound` at `sampleDist`: the defining clause. -/
@[simp] theorem timeBound_sampleDist (γ : Type) (μ : Prob.SDistr γ) (c : γ → ℕ)
    (k : γ → SPTree.Timed α) (t : ℕ) :
    (sampleDist γ μ c k).TimeBound t =
      (1 ≤ t ∧ ∀ b ∈ μ.support, 1 + c b ≤ t ∧ (k b).TimeBound (t - (1 + c b))) := by
  simp [TimeBound]

/-- `TimeBound` at `get`: the defining clause. -/
@[simp] theorem timeBound_get (l : Location) (c : l.ty → ℕ) (k : l.ty → SPTree.Timed α) (t : ℕ) :
    (get l c k).TimeBound t =
      (1 ≤ t ∧ ∀ v, 1 + c v ≤ t ∧ (k v).TimeBound (t - (1 + c v))) := by
  simp [TimeBound]

/-- `TimeBound` at `set`: the defining clause. -/
@[simp] theorem timeBound_set (l : Location) (v : l.ty) (c : ℕ) (s : SPTree.Timed α) (t : ℕ) :
    (set l v c s).TimeBound t = (1 + c ≤ t ∧ s.TimeBound (t - (1 + c))) := by
  simp [TimeBound]

/-- `TimeBound` at `fail`: the defining clause. -/
@[simp] theorem timeBound_fail (t : ℕ) : (fail : SPTree.Timed α).TimeBound t = True := by
  simp [TimeBound]

/-- `TimeBound` at `load`: the defining clause. -/
@[simp] theorem timeBound_load (h₀ : Heap) (c : ℕ) (s : SPTree.Timed α) (t : ℕ) :
    (load h₀ c s).TimeBound t =
      (1 + h₀.data.keys.card + c ≤ t ∧ s.TimeBound (t - (1 + h₀.data.keys.card + c))) := by
  simp [TimeBound]

/-- A time bound holds at every larger number of units. -/
theorem timeBound_mono {s : SPTree.Timed α} {t u : ℕ} (h : s.TimeBound t) (htu : t ≤ u) :
    s.TimeBound u := by
  induction s generalizing t u with
  | ret a => simp
  | sample γ finγ neγ c k ih =>
    simp only [timeBound_sample] at h ⊢
    refine ⟨by omega, fun b => ?_⟩
    obtain ⟨h1, h2⟩ := h.2 b
    exact ⟨by omega, ih b h2 (by omega)⟩
  | sampleDist γ μ c k ih =>
    simp only [timeBound_sampleDist] at h ⊢
    refine ⟨by omega, fun b hb => ?_⟩
    obtain ⟨h1, h2⟩ := h.2 b hb
    exact ⟨by omega, ih b h2 (by omega)⟩
  | get l c k ih =>
    simp only [timeBound_get] at h ⊢
    refine ⟨by omega, fun v => ?_⟩
    obtain ⟨h1, h2⟩ := h.2 v
    exact ⟨by omega, ih v h2 (by omega)⟩
  | set l v c s ih =>
    simp only [timeBound_set] at h ⊢
    exact ⟨by omega, ih h.2 (by omega)⟩
  | fail => simp
  | load h₀ c s ih =>
    simp only [timeBound_load] at h ⊢
    exact ⟨by omega, ih h.2 (by omega)⟩

/-- The step cost of a costed bind is at most a bound on the step costs of the continuation. -/
theorem bind_fst_le {f : α → ℕ × SPTree.Timed β} {c : ℕ} (hc : ∀ a, (f a).1 ≤ c)
    (A : SPTree.Timed α) : (A.bind f).1 ≤ c := by
  cases A with
  | ret a => simpa only [bind] using hc a
  | sample γ finγ neγ c' k => simp [bind]
  | sampleDist γ μ c' k => simp [bind]
  | get l c' k => simp [bind]
  | set l v c' s => simp [bind]
  | fail => simp [bind]
  | load h₀ c' s => simp [bind]

/-- The tree of a costed bind is bounded by the sum of the bounds less the step cost of the
bind. -/
private theorem timeBound_bind_sub {A : SPTree.Timed α} {f : α → ℕ × SPTree.Timed β}
    {t c u : ℕ} (hs : A.TimeBound t) (hc : ∀ a, (f a).1 ≤ c) (hf : ∀ a, (f a).2.TimeBound u) :
    (A.bind f).2.TimeBound (t + c + u - (A.bind f).1) := by
  induction A generalizing t with
  | ret a => grind [bind, timeBound_mono]
  | sample γ finγ neγ c' k ih =>
    simp only [timeBound_sample] at hs
    simp only [bind, timeBound_sample, Nat.sub_zero]
    refine ⟨by omega, fun b => ?_⟩
    obtain ⟨h1, h2⟩ := hs.2 b
    have := bind_fst_le hc (k b)
    exact ⟨by omega, timeBound_mono (ih b h2) (by omega)⟩
  | sampleDist γ μ c' k ih =>
    simp only [timeBound_sampleDist] at hs
    simp only [bind, timeBound_sampleDist, Nat.sub_zero]
    refine ⟨by omega, fun b hb => ?_⟩
    obtain ⟨h1, h2⟩ := hs.2 b hb
    have := bind_fst_le hc (k b)
    exact ⟨by omega, timeBound_mono (ih b h2) (by omega)⟩
  | get l c' k ih =>
    simp only [timeBound_get] at hs
    simp only [bind, timeBound_get, Nat.sub_zero]
    refine ⟨by omega, fun v => ?_⟩
    obtain ⟨h1, h2⟩ := hs.2 v
    have := bind_fst_le hc (k v)
    exact ⟨by omega, timeBound_mono (ih v h2) (by omega)⟩
  | set l v c' s ih =>
    simp only [timeBound_set] at hs
    simp only [bind, timeBound_set, Nat.sub_zero]
    have := bind_fst_le hc s
    exact ⟨by omega, timeBound_mono (ih hs.2) (by omega)⟩
  | fail => grind [bind, timeBound_fail]
  | load h₀ c' s ih =>
    simp only [timeBound_load] at hs
    simp only [bind, timeBound_load, Nat.sub_zero]
    have := bind_fst_le hc s
    exact ⟨by omega, timeBound_mono (ih hs.2) (by omega)⟩

/-- Time bounds add along the costed bind: a bound of the tree, plus a bound on the step costs
of the continuation, plus a bound of the continuation trees. -/
theorem timeBound_bind {A : SPTree.Timed α} {f : α → ℕ × SPTree.Timed β} {t c u : ℕ}
    (hs : A.TimeBound t) (hc : ∀ a, (f a).1 ≤ c) (hf : ∀ a, (f a).2.TimeBound u) :
    (A.bind f).2.TimeBound (t + c + u) :=
  timeBound_mono (timeBound_bind_sub hs hc hf) (Nat.sub_le _ _)

end SPTree.Timed

end CatCrypt.Core
