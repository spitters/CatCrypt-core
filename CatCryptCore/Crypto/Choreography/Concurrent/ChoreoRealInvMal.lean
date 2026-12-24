/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoRealInv

/-!
# The invariant of the concurrent choreography

An invariant `RStmt.InvAt` of the residuals of the concurrent choreography whose malicious
parties are `mal`. A read of `y` by `z` is allowed (`ReadM`) when `z` is malicious, when `z` is
in the allowed set `A y`, or when `z` holds `y` and is a member of no pending binding and awaits
no message of `y` (`HoldsP`). The members of a pending binding of `y` are recorded in `Pd y`
together with the receivers of messages of `y` in flight, so the pending flags `F` serve only
the freshness of definitions. A holder of `y` is then a member of no entry of the overlay of the
erasure for `y` (`OvlPd`), whatever bindings of `y` by other parties are pending.

## Main definitions

* `ReadM`: an allowed read.
* `RStmt.InvAt`, `ConcInv`: the invariant on residuals and its top-level form.
* `OvlPd`: the members of the entries of an overlay await their variable.

## Main statements

* `RStmt.InvAt.trS_eq`, `RStmt.InvAt.trS_subst`: equations of erasures up to the expressions
  of malicious parties.
* `RStmt.InvAt.after_bind`, `after_inject`, `after_drop`, `after_send`, `step`, `deliverTo`,
  `ConcInv.pres`: preservation by every event of `concStep … mal`.
* `ConcInv.ofC`: the static condition gives the invariant of the initial state.
* `ConcInv.stepOK`: the invariant and `RStmt.PubOK` give `AsyncStepOK mal` for every honest
  party.
* `conc_realizes_real_mal`: the concurrent choreography with the malicious parties `mal`
  realizes the simulator `asyncSim` over the real choreography at distance `0`.
* `conc_realizes_real`: its instance without malicious parties.

The simulator `asyncSim` reads the honest inputs (its copy of the concurrent state takes each
one), so both statements are realizations and not UC simulations. The realization behind the
opaque variant `asyncSimP`, as a core `RealizesSim`, is `conc_realizesSim_realP`
(`SecureSynthesis/CoreSimulator.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type}

/-! ### The invariant -/

/-- The read of `y` by `z` is allowed: `z` is malicious, `z` is in the allowed set `A y`, or
`z` holds `y` and is in no pending set `Pd y`. -/
def ReadM (mal : Party H K → Bool) (E : Party H K → Env LL) (A : Var → Party H K → Prop)
    (Pd : Var → Party H K → Prop) (z : Party H K) (y : Var) : Prop :=
  mal z = true ∨ A y z ∨ HoldsP E Pd z y

/-- The pending sets `Pd` with the members `S` added to the pending set of `x`. -/
def addPd (Pd : Var → Party H K → Prop) (x : Var) (S : Party H K → Prop) :
    Var → Party H K → Prop :=
  Function.update Pd x fun z => Pd x z ∨ S z

/-- The invariant along a residual, the parties holding the environments `E`, with the allowed
sets `A`, the freshness flags `F`, the pending sets `Pd` (members of pending bindings and
receivers of messages in flight) and the parties `P` named by the statements passed. A binding
not yet performed resets the allowed set of its variable to its members and adds them to its
pending set; a message in flight does so for its receiver. The branches of a conditional
satisfy the static condition with the allowed reads as allowed sets. -/
def RStmt.InvAt (mal : Party H K → Bool) (lab : Var → Label H) :
    RStmt LL H K C → (Party H K → Env LL) → (Var → Party H K → Prop) → (Var → Bool) →
      (Var → Party H K → Prop) → (Party H K → Prop) → Prop
  | .skip, _, _, _, _, _ => True
  | .letAt p x _ e s, E, A, F, Pd, P =>
      (∀ y ∈ e.vars, ReadM mal E A Pd p y) ∧ F x = false ∧
        RStmt.InvAt mal lab s E (Function.update A x (· = p)) (Function.update F x true)
          (addPd Pd x (· = p)) (fun z => P z ∨ z = p)
  | .comm x _ p q _ s, E, A, F, Pd, P =>
      ReadM mal E A Pd p x ∧
        RStmt.InvAt mal lab s E (Function.update A x fun z => z = p ∨ z = q)
          (Function.update F x true) (addPd Pd x fun z => z = p ∨ z = q)
          (fun z => P z ∨ z = p ∨ z = q)
  | .sent x _ _ q _ _ _ s, E, A, F, Pd, P =>
      RStmt.InvAt mal lab s E (Function.update A x (· = q)) F (addPd Pd x (· = q))
        (fun z => P z ∨ z = q)
  | .input x _ h s, E, A, F, Pd, P =>
      F x = false ∧
        RStmt.InvAt mal lab s E (Function.update A x (· = .host h)) (Function.update F x true)
          (addPd Pd x (· = .host h)) (fun z => P z ∨ z = .host h)
  | .output x h s, E, A, F, Pd, P =>
      ReadM mal E A Pd (.host h) x ∧ RStmt.InvAt mal lab s E A F Pd (fun z => P z ∨ z = .host h)
  | .relabel p x l _ y s, E, A, F, Pd, P =>
      ReadM mal E A Pd p y ∧ l = lab x ∧ F x = false ∧
        RStmt.InvAt mal lab s E (Function.update A x (· = p)) (Function.update F x true)
          (addPd Pd x (· = p)) (fun z => P z ∨ z = p)
  | .ite p x _ s₁ s₂ s, E, A, F, Pd, P =>
      ReadM mal E A Pd p x ∧
        s₁.SrcAt lab (fun _ => True) (HoldsP E Pd) (fun y z => ReadM mal E A Pd z y) F ∧
        s₂.SrcAt lab (fun _ => True) (HoldsP E Pd) (fun y z => ReadM mal E A Pd z y) F ∧
        RStmt.InvAt mal lab s E A F Pd (fun z => P z ∨ z = p ∨ z ∈ s₁.parties ∨ z ∈ s₂.parties)
  | .blk _ _ _ _ _ un dv sv body s, E, A, F, Pd, P =>
      (∀ z, P z → sv z = none) ∧ (un ++ dv).Nodup ∧ (∀ z ∈ un, sv z = none) ∧
        (∀ z ∈ dv, sv z = none) ∧
        (∀ z ∈ body.parties, z ∉ un → z ∉ dv → mal z = false → (sv z).isSome) ∧
        RStmt.InvAt mal lab body E A F Pd P ∧
        RStmt.InvAt mal lab s (fun z => (sv z).getD (E z)) A F Pd
          (fun z => P z ∨ z ∈ un ∨ z ∈ dv ∨ z ∈ body.parties)

/-- The invariant of the concurrent choreography with the malicious parties `mal`: the residual
satisfies `RStmt.InvAt` from empty allowed and pending sets, no pending binding and no
statement passed. -/
def ConcInv (mal : Party H K → Bool) (lab : Var → Label H) (c : ConcSt LL H K C) : Prop :=
  c.conf.term.InvAt mal lab c.conf.envs (fun _ _ => False) (fun _ => false) (fun _ _ => False)
    (fun _ => False)

/-- The members of every entry of the overlay `θ` are in the pending set of its variable. -/
def OvlPd (Pd : Var → Party H K → Prop) (θ : Ovl LL H K) : Prop :=
  ∀ y o M z, θ y = some (o, M) → M z = true → Pd y z

/-! ### Statements of the design -/

section Design

variable {mal : Party H K → Bool} {lab : Var → Label H}

/-- If every read allowed by `A₁` and every value held under `Pd₁` remains readable for `z` in
the second data, then every read of `z` allowed in the first is allowed in the second. -/
theorem readM_of {E₁ E₂ : Party H K → Env LL} {A₁ A₂ : Var → Party H K → Prop}
    {Pd₁ Pd₂ : Var → Party H K → Prop} {z : Party H K}
    (hRA : ∀ y, A₁ y z → ReadM mal E₂ A₂ Pd₂ z y)
    (hRH : ∀ y, HoldsP E₁ Pd₁ z y → HoldsP E₂ Pd₂ z y) :
    ∀ y, ReadM mal E₁ A₁ Pd₁ z y → ReadM mal E₂ A₂ Pd₂ z y := by
  intro y h
  rcases h with h | h | h
  · exact Or.inl h
  · exact hRA y h
  · exact Or.inr (Or.inr (hRH y h))

/-- Resetting the allowed set of `x` to `S` and adding `S` to its pending set preserves the
implication from allowed sets to allowed reads for `z`. -/
theorem readMA_reset {E₂ : Party H K → Env LL} {A₁ A₂ : Var → Party H K → Prop}
    {Pd₂ : Var → Party H K → Prop} {z : Party H K} (x : Var) (S : Party H K → Prop)
    (h : ∀ y, A₁ y z → ReadM mal E₂ A₂ Pd₂ z y) :
    ∀ y, Function.update A₁ x S y z →
      ReadM mal E₂ (Function.update A₂ x S) (addPd Pd₂ x S) z y := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp only [Function.update_self] at hy; exact Or.inr (Or.inl (by simpa using hy))
  · simp only [Function.update_of_ne hyx] at hy
    simpa [ReadM, HoldsP, addPd, Function.update_of_ne hyx] using h y hy

/-- Adding `S` to the pending set of `x` on both sides preserves the implication between the
values held by `z`. -/
theorem holdsP_reset {E₁ E₂ : Party H K → Env LL} {Pd₁ Pd₂ : Var → Party H K → Prop}
    {z : Party H K} (x : Var) (S : Party H K → Prop)
    (h : ∀ y, HoldsP E₁ Pd₁ z y → HoldsP E₂ Pd₂ z y) :
    ∀ y, HoldsP E₁ (addPd Pd₁ x S) z y → HoldsP E₂ (addPd Pd₂ x S) z y := by
  intro y hh
  by_cases hyx : y = x
  · subst hyx
    simp only [HoldsP, addPd, Function.update_self, not_or] at hh ⊢
    obtain ⟨h1, h2⟩ := h y ⟨hh.1, hh.2.1⟩
    exact ⟨h1, h2, hh.2.2⟩
  · simp only [HoldsP, addPd, Function.update_of_ne hyx] at hh ⊢
    exact h y hh

/-- For a party outside `P₁` and `S`, equality of environments and the inclusions of allowed and
pending sets persist after resetting the allowed set of `x` to `S` and adding `S` to its pending
set. -/
theorem resetM_G {E₁ E₂ : Party H K → Env LL} {A₁ A₂ : Var → Party H K → Prop}
    {Pd₁ Pd₂ : Var → Party H K → Prop} {P₁ : Party H K → Prop} {z : Party H K} (x : Var)
    (S : Party H K → Prop)
    (h : ¬ P₁ z → E₁ z = E₂ z ∧ (∀ y, A₁ y z → A₂ y z) ∧ ∀ y, Pd₂ y z → Pd₁ y z) :
    ¬ (P₁ z ∨ S z) → E₁ z = E₂ z ∧
      (∀ y, Function.update A₁ x S y z → Function.update A₂ x S y z) ∧
      ∀ y, addPd Pd₂ x S y z → addPd Pd₁ x S y z := by
  intro hz
  obtain ⟨h1, h2, h3⟩ := h fun h' => hz (Or.inl h')
  refine ⟨h1, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp only [Function.update_self] at hy; exact absurd (Or.inr hy) hz
    · simpa [Function.update_of_ne hyx] using h2 y (by simpa [Function.update_of_ne hyx] using hy)
  · by_cases hyx : y = x
    · subst hyx
      simp only [addPd, Function.update_self] at hy ⊢
      exact hy.imp_left (h3 y)
    · simpa [addPd, Function.update_of_ne hyx] using
        h3 y (by simpa [addPd, Function.update_of_ne hyx] using hy)

/-- A party that saved no environment reads in the effective environments as in its own. -/
theorem readM_saved {E : Party H K → Env LL} {sv : Party H K → Option (Env LL)}
    {Pd : Var → Party H K → Prop} {A : Var → Party H K → Prop} {z : Party H K}
    (h : sv z = none) (y : Var) :
    ReadM mal (fun r => (sv r).getD (E r)) A Pd z y ↔ ReadM mal E A Pd z y := by
  simp [ReadM, HoldsP, h]

/-- The residual invariant transfers to new environments, allowed sets, flags, pending sets and
passed parties that keep the reads and holdings of the named parties and do not enlarge the
passed parties. -/
theorem RStmt.InvAt.mono (t : RStmt LL H K C) :
    ∀ (E₁ E₂ : Party H K → Env LL) (A₁ A₂ : Var → Party H K → Prop) (F₁ F₂ : Var → Bool)
      (Pd₁ Pd₂ : Var → Party H K → Prop) (P₁ P₂ : Party H K → Prop),
      t.InvAt mal lab E₁ A₁ F₁ Pd₁ P₁ →
      (∀ z ∈ t.parties, ∀ y, A₁ y z → ReadM mal E₂ A₂ Pd₂ z y) →
      (∀ z ∈ t.parties, ∀ y, HoldsP E₁ Pd₁ z y → HoldsP E₂ Pd₂ z y) →
      (∀ z ∈ t.parties, ¬ P₁ z → E₁ z = E₂ z ∧ (∀ y, A₁ y z → A₂ y z) ∧
        ∀ y, Pd₂ y z → Pd₁ y z) →
      (∀ y, F₁ y = false → F₂ y = false) → (∀ z, P₂ z → P₁ z) →
      t.InvAt mal lab E₂ A₂ F₂ Pd₂ P₂ := by
  induction t with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons] at h hRA hRH hG ⊢
    exact ⟨fun y hy => readM_of (hRA p (Or.inl rfl)) (hRH p (Or.inl rfl)) y (h.1 y hy),
      hF x h.2.1,
      ih _ _ _ _ _ _ _ _ _ _ h.2.2 (fun z hz => readMA_reset x _ (hRA z (Or.inr hz)))
        (fun z hz => holdsP_reset x _ (hRH z (Or.inr hz)))
        (fun z hz => resetM_G x (· = p) (hG z (Or.inr hz)))
        (update_true_false x hF) (fun z hz => hz.imp_left (hP z))⟩
  | comm x l p q c s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons] at h hRA hRH hG ⊢
    exact ⟨readM_of (hRA p (Or.inl rfl)) (hRH p (Or.inl rfl)) x h.1,
      ih _ _ _ _ _ _ _ _ _ _ h.2 (fun z hz => readMA_reset x _ (hRA z (Or.inr (Or.inr hz))))
        (fun z hz => holdsP_reset x _ (hRH z (Or.inr (Or.inr hz))))
        (fun z hz => resetM_G x (fun z => z = p ∨ z = q) (hG z (Or.inr (Or.inr hz))))
        (update_true_false x hF) (fun z hz => hz.imp_left (hP z))⟩
  | sent x l p q c v dl s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons] at h hRA hRH hG ⊢
    exact ih _ _ _ _ _ _ _ _ _ _ h (fun z hz => readMA_reset x _ (hRA z (Or.inr hz)))
      (fun z hz => holdsP_reset x _ (hRH z (Or.inr hz)))
      (fun z hz => resetM_G x (· = q) (hG z (Or.inr hz))) hF
      (fun z hz => hz.imp_left (hP z))
  | input x l h₀ s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons] at h hRA hRH hG ⊢
    exact ⟨hF x h.1,
      ih _ _ _ _ _ _ _ _ _ _ h.2 (fun z hz => readMA_reset x _ (hRA z (Or.inr hz)))
        (fun z hz => holdsP_reset x _ (hRH z (Or.inr hz)))
        (fun z hz => resetM_G x (· = .host h₀) (hG z (Or.inr hz)))
        (update_true_false x hF) (fun z hz => hz.imp_left (hP z))⟩
  | output x h₀ s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons] at h hRA hRH hG ⊢
    exact ⟨readM_of (hRA _ (Or.inl rfl)) (hRH _ (Or.inl rfl)) x h.1,
      ih _ _ _ _ _ _ _ _ _ _ h.2 (fun z hz => hRA z (Or.inr hz)) (fun z hz => hRH z (Or.inr hz))
        (fun z hz hn => hG z (Or.inr hz) (fun h => hn (Or.inl h))) hF
        (fun z hz => hz.imp_left (hP z))⟩
  | relabel p x l k y s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons] at h hRA hRH hG ⊢
    exact ⟨readM_of (hRA p (Or.inl rfl)) (hRH p (Or.inl rfl)) y h.1, h.2.1, hF x h.2.2.1,
      ih _ _ _ _ _ _ _ _ _ _ h.2.2.2 (fun z hz => readMA_reset x _ (hRA z (Or.inr hz)))
        (fun z hz => holdsP_reset x _ (hRH z (Or.inr hz)))
        (fun z hz => resetM_G x (· = p) (hG z (Or.inr hz)))
        (update_true_false x hF) (fun z hz => hz.imp_left (hP z))⟩
  | ite p x lam s₁ s₂ s ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_cons, List.mem_append]
      at h hRA hRH hG ⊢
    have hbr : ∀ z, z ∈ s₁.parties ∨ z ∈ s₂.parties → ∀ y,
        ReadOKH (HoldsP E₁ Pd₁) (fun y z => ReadM mal E₁ A₁ Pd₁ z y) F₁ z y →
        ReadOKH (HoldsP E₂ Pd₂) (fun y z => ReadM mal E₂ A₂ Pd₂ z y) F₂ z y := by
      intro z hz y h'
      have hz' : (z = p ∨ z ∈ s₁.parties) ∨ z ∈ s₂.parties := by
        rcases hz with hz | hz
        · exact Or.inl (Or.inr hz)
        · exact Or.inr hz
      exact h'.imp (readM_of (hRA z (Or.inl hz')) (hRH z (Or.inl hz')) y)
        (fun h'' => ⟨hF y h''.1, hRH z (Or.inl hz') y h''.2⟩)
    exact ⟨readM_of (hRA p (Or.inl (Or.inl (Or.inl rfl))))
        (hRH p (Or.inl (Or.inl (Or.inl rfl)))) x h.1,
      CStmt.SrcAt.mono s₁ _ _ _ _ h.2.1 (fun z hz => hbr z (Or.inl hz)) hF (fun _ _ h => h),
      CStmt.SrcAt.mono s₂ _ _ _ _ h.2.2.1 (fun z hz => hbr z (Or.inr hz)) hF (fun _ _ h => h),
      ih _ _ _ _ _ _ _ _ _ _ h.2.2.2 (fun z hz => hRA z (Or.inr hz))
        (fun z hz => hRH z (Or.inr hz))
        (fun z hz hn => hG z (Or.inr hz) (fun h => hn (Or.inl h))) hF
        (fun z hz => hz.imp_left (hP z))⟩
  | blk p x b lam alt un dv sv body s ihb ih =>
    intro E₁ E₂ A₁ A₂ F₁ F₂ Pd₁ Pd₂ P₁ P₂ h hRA hRH hG hF hP
    simp only [RStmt.InvAt, RStmt.parties, List.mem_append] at h hRA hRH hG ⊢
    obtain ⟨hP0, hnd, hun, hdv, hsome, hb, hs⟩ := h
    refine ⟨fun z hz => hP0 z (hP z hz), hnd, hun, hdv, hsome,
      ihb _ _ _ _ _ _ _ _ _ _ hb (fun z hz => hRA z (Or.inl (Or.inr hz)))
        (fun z hz => hRH z (Or.inl (Or.inr hz))) (fun z hz => hG z (Or.inl (Or.inr hz))) hF hP,
      ih _ _ _ _ _ _ _ _ _ _ hs (fun z hz y hy => ?_) (fun z hz y hh => ?_)
        (fun z hz hn => ?_) hF
        (fun z hz => by rcases hz with hz | hz <;> [exact Or.inl (hP z hz); exact Or.inr hz])⟩
    · cases hσ : sv z with
      | none => exact (readM_saved hσ y).2 (hRA z (Or.inr hz) y hy)
      | some σ =>
        have hnP : ¬ P₁ z := fun h' => by simp [hP0 z h'] at hσ
        exact Or.inr (Or.inl ((hG z (Or.inr hz) hnP).2.1 y hy))
    · cases hσ : sv z with
      | none =>
        simpa [HoldsP, hσ] using hRH z (Or.inr hz) y (by simpa [HoldsP, hσ] using hh)
      | some σ =>
        have hnP : ¬ P₁ z := fun h' => by simp [hP0 z h'] at hσ
        simp only [HoldsP, hσ, Option.getD_some] at hh ⊢
        exact ⟨hh.1, fun h' => hh.2 ((hG z (Or.inr hz) hnP).2.2 y h')⟩
    · have hnP : ¬ P₁ z := fun h' => hn (Or.inl h')
      obtain ⟨hE, hA, hPd⟩ := hG z (Or.inr hz) hnP
      exact ⟨by simp only [hE], hA, hPd⟩

/-- The reads `a` and `b` of `y` before and after substituting `v` for `x`: equal, and defined
when `y` is `x`; or `y` is `x`, free in the first and `v` in the second. -/
def SubstRd (x : Var) (v : LL.Val) (y : Var) (a b : Option LL.Val) : Prop :=
  (a = b ∧ (y = x → a ≠ none)) ∨ (y = x ∧ a = none ∧ b = some v)

/-- A party in no pending set of `y` is a member of no entry of the overlay for `y`. -/
theorem OvlPd.ovl_nonPd {Pd : Var → Party H K → Prop} {θ : Ovl LL H K} (h : OvlPd Pd θ)
    {y : Var} {z : Party H K} (hz : ¬ Pd y z) (ρ : Env LL) : ρ.ovl θ z y = ρ y := by
  unfold Env.ovl
  rcases hy : θ y with _ | ⟨o, M⟩
  · rfl
  · cases hM : M z
    · simp [hM]
    · exact absurd (h y o M z hy hM) hz

/-- An overlay covered by the pending sets stays covered after `x` is set for members of `S`,
with `S` added to the pending set of `x`. -/
theorem OvlPd.reset {Pd : Var → Party H K → Prop} {θ : Ovl LL H K} (h : OvlPd Pd θ) (x : Var)
    (o : Option LL.Val) (M : Party H K → Bool) (S : Party H K → Prop)
    (hM : ∀ z, M z = true → S z) : OvlPd (addPd Pd x S) (ovSet θ x o M) := by
  intro y o' M' z hy hz
  by_cases hyx : y = x
  · subst hyx
    rw [ovSet_self] at hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨-, rfl⟩ := hy
    simp only [addPd, Function.update_self]
    exact Or.inr (hM z hz)
  · rw [ovSet_of_ne hyx] at hy
    simp only [addPd, Function.update_of_ne hyx]
    exact h y o' M' z hy hz

/-- `malExpr` agrees on two expressions that are equal whenever the party is not malicious. -/
theorem malExpr_congr {u : LL.Val} {p : Party H K} {e₁ e₂ : Expr LL}
    (h : mal p = false → e₁ = e₂) : malExpr mal u p e₁ = malExpr mal u p e₂ := by
  unfold malExpr
  cases hp : mal p
  · simp [h hp]
  · simp

/-- Substituting two environments that agree at `y` into the variable `y` gives the same
expression. -/
theorem Expr.substEnv_var_congr {ρ ρ' : Env LL} {y : Var} (h : ρ y = ρ' y) :
    (Expr.var y : Expr LL).substEnv ρ = (Expr.var y).substEnv ρ' :=
  Expr.substEnv_congr _ fun y' hy' => by
    simp only [Expr.vars, List.mem_singleton] at hy'
    subst hy'
    exact h

mutual
/-- Closing an expression before or after substituting `v` for `x`, from the reads of its
variables (`SubstRd`). -/
theorem Expr.substEnv_subst_rd {x : Var} {v : LL.Val} {σ ρ : Env LL} :
    (e : Expr LL) → (∀ y ∈ e.vars, SubstRd x v y (σ y) (ρ y)) →
      (e.substEnv σ).subst x v = e.substEnv ρ
  | .var y, h => by
    rcases h y (by simp [Expr.vars]) with ⟨he, hx⟩ | ⟨rfl, h1, h2⟩
    · cases hσ : σ y with
      | some w => simp [Expr.substEnv, ← he, hσ, Expr.subst]
      | none =>
        have hy : y ≠ x := fun e => hx e hσ
        simp [Expr.substEnv, ← he, hσ, Expr.subst, hy]
    · simp [Expr.substEnv, h1, h2, Expr.subst]
  | .lit _, _ => rfl
  | .op o args, h => by
    simp only [Expr.substEnv, Expr.subst]
    rw [Expr.substEnvList_subst_rd args (by simpa [Expr.vars] using h)]

/-- `Expr.substEnv_subst_rd` for lists of expressions. -/
theorem Expr.substEnvList_subst_rd {x : Var} {v : LL.Val} {σ ρ : Env LL} :
    (es : List (Expr LL)) → (∀ y ∈ Expr.varsList es, SubstRd x v y (σ y) (ρ y)) →
      Expr.substList x v (Expr.substEnvList σ es) = Expr.substEnvList ρ es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.substEnvList, Expr.substList]
    rw [Expr.substEnv_subst_rd e (fun y hy => h y (by simp [Expr.varsList, hy])),
      Expr.substEnvList_subst_rd es (fun y hy => h y (by simp [Expr.varsList, hy]))]
end

/-- If the reads of `y` are related by `SubstRd x v`, substituting `σ` into the variable `y` and
then `v` for `x` equals substituting `ρ`. -/
theorem Expr.substEnv_subst_rd_var {x : Var} {v : LL.Val} {σ ρ : Env LL} {y : Var}
    (h : SubstRd x v y (σ y) (ρ y)) :
    ((Expr.var y : Expr LL).substEnv σ).subst x v = (Expr.var y).substEnv ρ :=
  Expr.substEnv_subst_rd _ fun y' hy' => by
    simp only [Expr.vars, List.mem_singleton] at hy'
    subst hy'
    exact h

/-- Reads at a binding of `x` with members `M`, the allowed set `S`, in a choreography that has
not started: the relation `Q₁` of the reads before gives `Q₂` after. -/
theorem agreeH_reset {Hold : Party H K → Var → Prop} {E₁ E₂ : Party H K → Env LL}
    {θ₁ θ₂ : Ovl LL H K} {A : Var → Party H K → Prop} {F : Var → Bool} {x : Var}
    {S : Party H K → Prop} {M : Party H K → Bool}
    {Q₁ Q₂ : Var → Option LL.Val → Option LL.Val → Prop}
    (hS : ∀ z, S z → M z = true) (o : Option LL.Val) (hQx : Q₂ x o o)
    (hQ : ∀ y a b, y ≠ x → Q₁ y a b → Q₂ y a b)
    (h : ∀ z y, mal z = false → ReadOKH Hold A F z y →
      Q₁ y ((E₁ z).ovl θ₁ z y) ((E₂ z).ovl θ₂ z y)) :
    ∀ z y, mal z = false → ReadOKH Hold (Function.update A x S) (Function.update F x true) z y →
      Q₂ y ((E₁ z).ovl (ovSet θ₁ x o M) z y) ((E₂ z).ovl (ovSet θ₂ x o M) z y) := by
  intro z y hm hy
  by_cases hyx : y = x
  · subst hyx
    rcases hy with hy | hy
    · simp only [Function.update_self] at hy
      rw [Env.ovl_ovSet_mem (hS z hy), Env.ovl_ovSet_mem (hS z hy)]
      exact hQx
    · simp at hy
  · rw [Env.ovl_ovSet_of_ne hyx, Env.ovl_ovSet_of_ne hyx]
    exact hQ y _ _ hyx (h z y hm (by simpa [ReadOKH, Function.update_of_ne hyx] using hy))

/-- `agreeH_reset` for equal reads. -/
theorem agreeH_bind {Hold : Party H K → Var → Prop} {E₁ E₂ : Party H K → Env LL}
    {θ₁ θ₂ : Ovl LL H K} {A : Var → Party H K → Prop} {F : Var → Bool} {x : Var}
    {S : Party H K → Prop} {M : Party H K → Bool} (hS : ∀ z, S z → M z = true)
    (o : Option LL.Val)
    (h : ∀ z y, mal z = false → ReadOKH Hold A F z y → (E₁ z).ovl θ₁ z y = (E₂ z).ovl θ₂ z y) :
    ∀ z y, mal z = false → ReadOKH Hold (Function.update A x S) (Function.update F x true) z y →
      (E₁ z).ovl (ovSet θ₁ x o M) z y = (E₂ z).ovl (ovSet θ₂ x o M) z y :=
  agreeH_reset (Q₁ := fun _ a b => a = b) (Q₂ := fun _ a b => a = b) hS o rfl
    (fun _ _ _ _ h => h) h

/-- Reads at a binding or a message of `x` with members `M`, the allowed set `S`, along the
invariant: the relation `Q₁` of the reads before gives `Q₂` after. -/
theorem agreeM_reset {E₁ E₂ : Party H K → Env LL} {θ₁ θ₂ : Ovl LL H K}
    {A : Var → Party H K → Prop} {Pd : Var → Party H K → Prop} {x : Var}
    {S : Party H K → Prop} {M : Party H K → Bool}
    {Q₁ Q₂ : Var → Option LL.Val → Option LL.Val → Prop}
    (hS : ∀ z, S z → M z = true) (hM : ∀ z, M z = true → S z) (h₁ : OvlPd Pd θ₁)
    (h₂ : OvlPd Pd θ₂) (o : Option LL.Val) (hQx : Q₂ x o o)
    (hQh : ∀ a b, a ≠ none → Q₁ x a b → Q₂ x a b) (hQ : ∀ y a b, y ≠ x → Q₁ y a b → Q₂ y a b)
    (h : ∀ z y, mal z = false → ReadM mal E₁ A Pd z y →
      Q₁ y ((E₁ z).ovl θ₁ z y) ((E₂ z).ovl θ₂ z y)) :
    ∀ z y, mal z = false → ReadM mal E₁ (Function.update A x S) (addPd Pd x S) z y →
      Q₂ y ((E₁ z).ovl (ovSet θ₁ x o M) z y) ((E₂ z).ovl (ovSet θ₂ x o M) z y) := by
  intro z y hm hy
  by_cases hyx : y = x
  · subst hyx
    rcases hy with hy | hy | hy
    · simp [hm] at hy
    · simp only [Function.update_self] at hy
      rw [Env.ovl_ovSet_mem (hS z hy), Env.ovl_ovSet_mem (hS z hy)]
      exact hQx
    · simp only [HoldsP, addPd, Function.update_self, not_or] at hy
      obtain ⟨hE, hPd, hSz⟩ := hy
      have hMz : M z = false := by
        cases hMz : M z
        · rfl
        · exact absurd (hM z hMz) hSz
      rw [Env.ovl_ovSet_not_mem hMz, Env.ovl_ovSet_not_mem hMz]
      have e := h z y hm (Or.inr (Or.inr ⟨hE, hPd⟩))
      rw [h₁.ovl_nonPd hPd, h₂.ovl_nonPd hPd] at e
      exact hQh _ _ hE e
  · rw [Env.ovl_ovSet_of_ne hyx, Env.ovl_ovSet_of_ne hyx]
    exact hQ y _ _ hyx
      (h z y hm (by simpa [ReadM, HoldsP, addPd, Function.update_of_ne hyx] using hy))

/-- `agreeM_reset` for equal reads. -/
theorem agreeM_bind {E₁ E₂ : Party H K → Env LL} {θ₁ θ₂ : Ovl LL H K}
    {A : Var → Party H K → Prop} {Pd : Var → Party H K → Prop} {x : Var}
    {S : Party H K → Prop} {M : Party H K → Bool}
    (hS : ∀ z, S z → M z = true) (hM : ∀ z, M z = true → S z) (h₁ : OvlPd Pd θ₁)
    (h₂ : OvlPd Pd θ₂) (o : Option LL.Val)
    (h : ∀ z y, mal z = false → ReadM mal E₁ A Pd z y → (E₁ z).ovl θ₁ z y = (E₂ z).ovl θ₂ z y) :
    ∀ z y, mal z = false → ReadM mal E₁ (Function.update A x S) (addPd Pd x S) z y →
      (E₁ z).ovl (ovSet θ₁ x o M) z y = (E₂ z).ovl (ovSet θ₂ x o M) z y :=
  agreeM_reset (Q₁ := fun _ a b => a = b) (Q₂ := fun _ a b => a = b) hS hM h₁ h₂ o rfl
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

variable [DecidableEq H] [DecidableEq K]

/-- The member set `memOne p` contains `z` exactly when `z` is `p`. -/
theorem memOne_iff {p z : Party H K} : memOne p z = true ↔ z = p := by
  simp [memOne]

/-- The member set `memPair p q` contains `z` exactly when `z` is `p` or `q`. -/
theorem memPair_iff {p q z : Party H K} : memPair p q z = true ↔ z = p ∨ z = q := by
  simp [memPair]

/-- Equal reads by honest parties give erasures of a choreography that has not started equal
up to the expressions of malicious parties. -/
theorem CStmt.SrcAt.trCS_eq_mal (u : LL.Val) {Fresh : Var → Prop}
    {Hold : Party H K → Var → Prop} (s : CStmt LL H K C) :
    ∀ (E₁ E₂ : Party H K → Env LL) (θ₁ θ₂ : Ovl LL H K) (A : Var → Party H K → Prop)
      (F : Var → Bool), s.SrcAt lab Fresh Hold A F →
      (∀ z y, mal z = false → ReadOKH Hold A F z y → (E₁ z).ovl θ₁ z y = (E₂ z).ovl θ₂ z y) →
      (trCS s E₁ θ₁).malErase mal u = (trCS s E₂ θ₂).malErase mal u := by
  induction s with
  | skip => intros; rfl
  | letAt p x l e s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_congr e fun y hy => hR p y hp (h.1 y hy)),
      ih _ _ _ _ _ _ h.2.2.2 (agreeH_bind (fun _ => memOne_of) none hR)]
  | comm x l p q c s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR p x hp h.1)),
      ih _ _ _ _ _ _ h.2 (agreeH_bind (fun _ => memPair_of) none hR)]
  | input x l h₀ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.malErase]
    rw [ih _ _ _ _ _ _ h.2.2 (agreeH_bind (fun _ => memOne_of) none hR)]
  | output x h₀ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR _ x hp h.1)), ih _ _ _ _ _ _ h.2 hR]
  | relabel p x l k y s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR p y hp h.1)),
      ih _ _ _ _ _ _ h.2.2.2.2 (agreeH_bind (fun _ => memOne_of) none hR)]
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR p x hp h.1)),
      ih₁ _ _ _ _ _ _ h.2.1 hR, ih₂ _ _ _ _ _ _ h.2.2.1 hR, ih _ _ _ _ _ _ h.2.2.2 hR]

/-- **Substitution into the erasure of a choreography that has not started**, up to the
expressions of malicious parties. -/
theorem CStmt.SrcAt.trCS_subst_mal (u : LL.Val) {Fresh : Var → Prop}
    {Hold : Party H K → Var → Prop} {x : Var} {v : LL.Val} (s : CStmt LL H K C) :
    ∀ (E₁ E₂ : Party H K → Env LL) (θ₁ θ₂ : Ovl LL H K) (A : Var → Party H K → Prop)
      (F : Var → Bool), s.SrcAt lab Fresh Hold A F →
      (∀ z y, mal z = false → ReadOKH Hold A F z y →
        SubstRd x v y ((E₁ z).ovl θ₁ z y) ((E₂ z).ovl θ₂ z y)) →
      ((trCS s E₁ θ₁).subst x v).malErase mal u = (trCS s E₂ θ₂).malErase mal u := by
  have hEq : ∀ y a b, y ≠ x → SubstRd x v y a b → a = b :=
    fun y a b hy h => h.elim And.left fun h' => absurd h'.1 hy
  induction s with
  | skip => intros; rfl
  | letAt p y l e s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd e fun y' hy' => hR p y' hp (h.1 y' hy'))]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      rw [CStmt.SrcAt.trCS_eq_mal u s _ _ _ _ _ _ h.2.2.2
        (agreeH_reset (Q₂ := fun _ a b => a = b) (fun _ => memOne_of) none rfl hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ h.2.2.2
        (agreeH_reset (fun _ => memOne_of) none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ _ h => h) hR)]
  | comm y l p q c s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR p y hp h.1))]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      rw [CStmt.SrcAt.trCS_eq_mal u s _ _ _ _ _ _ h.2
        (agreeH_reset (Q₂ := fun _ a b => a = b) (fun _ => memPair_of) none rfl hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ h.2
        (agreeH_reset (fun _ => memPair_of) none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ _ h => h) hR)]
  | input y l h₀ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.subst, IStmt.malErase]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      rw [CStmt.SrcAt.trCS_eq_mal u s _ _ _ _ _ _ h.2.2
        (agreeH_reset (Q₂ := fun _ a b => a = b) (fun _ => memOne_of) none rfl hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ h.2.2
        (agreeH_reset (fun _ => memOne_of) none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ _ h => h) hR)]
  | output y h₀ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR _ y hp h.1)),
      ih _ _ _ _ _ _ h.2 hR]
  | relabel p y l k z s ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR p z hp h.1))]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      rw [CStmt.SrcAt.trCS_eq_mal u s _ _ _ _ _ _ h.2.2.2.2
        (agreeH_reset (Q₂ := fun _ a b => a = b) (fun _ => memOne_of) none rfl hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ h.2.2.2.2
        (agreeH_reset (fun _ => memOne_of) none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ _ h => h) hR)]
  | ite p y s₁ s₂ s ih₁ ih₂ ih =>
    intro E₁ E₂ θ₁ θ₂ A F h hR
    simp only [trCS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR p y hp h.1)),
      ih₁ _ _ _ _ _ _ h.2.1 hR, ih₂ _ _ _ _ _ _ h.2.2.1 hR, ih _ _ _ _ _ _ h.2.2.2 hR]

/-- Equal reads by honest parties give erasures equal up to the expressions of malicious
parties. -/
theorem RStmt.InvAt.trS_eq (u : LL.Val) (t : RStmt LL H K C) :
    ∀ (E₁ E₂ : Party H K → Env LL) (θ₁ θ₂ : Ovl LL H K) (A : Var → Party H K → Prop)
      (F : Var → Bool) (Pd : Var → Party H K → Prop) (P : Party H K → Prop),
      t.InvAt mal lab E₁ A F Pd P → (∀ y z, A y z → P z) → OvlPd Pd θ₁ → OvlPd Pd θ₂ →
      (∀ z y, mal z = false → ReadM mal E₁ A Pd z y →
        (E₁ z).ovl θ₁ z y = (E₂ z).ovl θ₂ z y) →
      (trS t E₁ θ₁).malErase mal u = (trS t E₂ θ₂).malErase mal u := by
  induction t with
  | skip => intros; rfl
  | letAt p x l e s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    simp only [trS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_congr e fun y hy => hR p y hp (h.1 y hy)),
      ih _ _ _ _ _ _ _ _ h.2.2 (allowed_reset hA x _)
        (h₁.reset x _ _ _ fun _ hz => memOne_iff.1 hz) (h₂.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
        (agreeM_bind (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂ none hR)]
  | comm x l p q c s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    simp only [trS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR p x hp h.1)),
      ih _ _ _ _ _ _ _ _ h.2 (allowed_reset hA x _)
        (h₁.reset x _ _ _ fun _ hz => memPair_iff.1 hz)
        (h₂.reset x _ _ _ fun _ hz => memPair_iff.1 hz)
        (agreeM_bind (fun _ => memPair_of) (fun _ hz => memPair_iff.1 hz) h₁ h₂ none hR)]
  | sent x l p q c v dl s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    simp only [trS]
    exact ih _ _ _ _ _ _ _ _ h (allowed_reset hA x _)
      (h₁.reset x _ _ _ fun _ hz => memOne_iff.1 hz) (h₂.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
      (agreeM_bind (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂ _ hR)
  | input x l h₀ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    simp only [trS, IStmt.malErase]
    rw [ih _ _ _ _ _ _ _ _ h.2 (allowed_reset hA x _)
      (h₁.reset x _ _ _ fun _ hz => memOne_iff.1 hz) (h₂.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
      (agreeM_bind (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂ none hR)]
  | output x h₀ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    simp only [trS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR _ x hp h.1)),
      ih _ _ _ _ _ _ _ _ h.2 (fun y z hz => Or.inl (hA y z hz)) h₁ h₂ hR]
  | relabel p x l k y s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    simp only [trS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR p y hp h.1)),
      ih _ _ _ _ _ _ _ _ h.2.2.2 (allowed_reset hA x _)
        (h₁.reset x _ _ _ fun _ hz => memOne_iff.1 hz) (h₂.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
        (agreeM_bind (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂ none hR)]
  | ite p x lam s₁ s₂ s ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    have hR' : ∀ z y, mal z = false →
        ReadOKH (HoldsP E₁ Pd) (fun y z => ReadM mal E₁ A Pd z y) F z y →
        (E₁ z).ovl θ₁ z y = (E₂ z).ovl θ₂ z y :=
      fun z y hm hy => hR z y hm (hy.elim id fun h' => Or.inr (Or.inr h'.2))
    simp only [trS, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_var_congr (hR p x hp h.1)),
      CStmt.SrcAt.trCS_eq_mal u s₁ _ _ _ _ _ _ h.2.1 hR',
      CStmt.SrcAt.trCS_eq_mal u s₂ _ _ _ _ _ _ h.2.2.1 hR',
      ih _ _ _ _ _ _ _ _ h.2.2.2 (fun y z hz => Or.inl (hA y z hz)) h₁ h₂ hR]
  | blk p x b lam alt un dv sv body s ihb ih =>
    intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
    obtain ⟨hP0, -, -, -, -, hb, hs⟩ := h
    have hs' := ih _ (fun r => (sv r).getD (E₂ r)) _ _ _ _ _ _ hs
      (fun y z hz => Or.inl (hA y z hz)) h₁ h₂ (fun z y hm hy => by
        cases hσ : sv z with
        | none => simpa [hσ] using hR z y hm ((readM_saved hσ y).1 hy)
        | some σ =>
          simp only [Option.getD_some]
          rcases hy with hy | hy | hh
          · simp [hm] at hy
          · exact absurd (hP0 z (hA y z hy)) (by simp [hσ])
          · simp only [HoldsP, hσ, Option.getD_some] at hh
            rw [h₁.ovl_nonPd hh.2, h₂.ovl_nonPd hh.2])
    simp only [trS, IStmt.malErase]
    rw [ihb _ _ _ _ _ _ _ _ hb hA h₁ h₂ hR, hs']

/-- **Substitution into the erasure.** When every allowed read by an honest party sees equal
values, defined for `x`, or sees `x` free in the first erasure and `v` in the second,
substituting `v` for `x` gives the second erasure, up to the expressions of malicious parties.
The reads of `x` by holders and the messages of `x` in flight in the scope fall under the first
alternative. -/
theorem RStmt.InvAt.trS_subst (u : LL.Val) {x : Var} {v : LL.Val} (t : RStmt LL H K C) :
    ∀ (E₁ E₂ : Party H K → Env LL) (θ₁ θ₂ : Ovl LL H K) (A : Var → Party H K → Prop)
      (F : Var → Bool) (Pd : Var → Party H K → Prop) (P : Party H K → Prop),
      t.InvAt mal lab E₁ A F Pd P → (∀ y z, A y z → P z) → OvlPd Pd θ₁ → OvlPd Pd θ₂ →
      (∀ z y, mal z = false → ReadM mal E₁ A Pd z y →
        ((E₁ z).ovl θ₁ z y = (E₂ z).ovl θ₂ z y ∧ (y = x → (E₁ z).ovl θ₁ z y ≠ none)) ∨
          (y = x ∧ (E₁ z).ovl θ₁ z y = none ∧ (E₂ z).ovl θ₂ z y = some v)) →
      ((trS t E₁ θ₁).subst x v).malErase mal u = (trS t E₂ θ₂).malErase mal u := by
  have hRx : ∀ a b, a ≠ none → SubstRd x v x a b → a = b :=
    fun a b ha h => h.elim And.left fun h' => absurd h'.2.1 ha
  have hEq : ∀ y a b, y ≠ x → SubstRd x v y a b → a = b :=
    fun y a b hy h => h.elim And.left fun h' => absurd h'.1 hy
  intro E₁ E₂ θ₁ θ₂ A F Pd P h hA h₁ h₂ hR
  induction t generalizing E₁ E₂ θ₁ θ₂ A F Pd P with
  | skip => rfl
  | letAt p y l e s ih =>
    simp only [trS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd e fun y' hy' => hR p y' hp (h.1 y' hy'))]
    have h₁' := h₁.reset y none (memOne p) _ fun _ hz => memOne_iff.1 hz
    have h₂' := h₂.reset y none (memOne p) _ fun _ hz => memOne_iff.1 hz
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, RStmt.InvAt.trS_eq u s _ _ _ _ _ _ _ _ h.2.2 (allowed_reset hA y _)
        h₁' h₂' (agreeM_reset (Q₁ := SubstRd y v) (Q₂ := fun _ a b => a = b)
          (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂ none rfl hRx hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ _ _ h.2.2 (allowed_reset hA y _) h₁' h₂'
        (agreeM_reset (Q₁ := SubstRd x v) (Q₂ := SubstRd x v) (fun _ => memOne_of)
          (fun _ hz => memOne_iff.1 hz) h₁ h₂ none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ h => h) (fun _ _ _ _ h => h) hR)]
  | comm y l p q c s ih =>
    simp only [trS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR p y hp h.1))]
    have h₁' := h₁.reset y none (memPair p q) _ fun _ hz => memPair_iff.1 hz
    have h₂' := h₂.reset y none (memPair p q) _ fun _ hz => memPair_iff.1 hz
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, RStmt.InvAt.trS_eq u s _ _ _ _ _ _ _ _ h.2 (allowed_reset hA y _)
        h₁' h₂' (agreeM_reset (Q₁ := SubstRd y v) (Q₂ := fun _ a b => a = b)
          (fun _ => memPair_of) (fun _ hz => memPair_iff.1 hz) h₁ h₂ none rfl hRx hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ _ _ h.2 (allowed_reset hA y _) h₁' h₂'
        (agreeM_reset (Q₁ := SubstRd x v) (Q₂ := SubstRd x v) (fun _ => memPair_of)
          (fun _ hz => memPair_iff.1 hz) h₁ h₂ none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ h => h) (fun _ _ _ _ h => h) hR)]
  | sent y l p q c w dl s ih =>
    simp only [trS]
    exact ih _ _ _ _ _ _ _ _ h (allowed_reset hA y _)
      (h₁.reset y (some w) (memOne q) _ fun _ hz => memOne_iff.1 hz)
      (h₂.reset y (some w) (memOne q) _ fun _ hz => memOne_iff.1 hz)
      (agreeM_reset (Q₁ := SubstRd x v) (Q₂ := SubstRd x v) (fun _ => memOne_of)
        (fun _ hz => memOne_iff.1 hz) h₁ h₂ (some w) (Or.inl ⟨rfl, fun _ => by simp⟩)
        (fun _ _ _ h => h) (fun _ _ _ _ h => h) hR)
  | input y l h₀ s ih =>
    simp only [trS, IStmt.subst, IStmt.malErase]
    have h₁' := h₁.reset y none (memOne (.host h₀)) _ fun _ hz => memOne_iff.1 hz
    have h₂' := h₂.reset y none (memOne (.host h₀)) _ fun _ hz => memOne_iff.1 hz
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, RStmt.InvAt.trS_eq u s _ _ _ _ _ _ _ _ h.2 (allowed_reset hA y _)
        h₁' h₂' (agreeM_reset (Q₁ := SubstRd y v) (Q₂ := fun _ a b => a = b)
          (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂ none rfl hRx hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ _ _ h.2 (allowed_reset hA y _) h₁' h₂'
        (agreeM_reset (Q₁ := SubstRd x v) (Q₂ := SubstRd x v) (fun _ => memOne_of)
          (fun _ hz => memOne_iff.1 hz) h₁ h₂ none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ h => h) (fun _ _ _ _ h => h) hR)]
  | output y h₀ s ih =>
    simp only [trS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR _ y hp h.1)),
      ih _ _ _ _ _ _ _ _ h.2 (fun y z hz => Or.inl (hA y z hz)) h₁ h₂ hR]
  | relabel p y l k z s ih =>
    simp only [trS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR p z hp h.1))]
    have h₁' := h₁.reset y none (memOne p) _ fun _ hz => memOne_iff.1 hz
    have h₂' := h₂.reset y none (memOne p) _ fun _ hz => memOne_iff.1 hz
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, RStmt.InvAt.trS_eq u s _ _ _ _ _ _ _ _ h.2.2.2
        (allowed_reset hA y _) h₁' h₂' (agreeM_reset (Q₁ := SubstRd y v)
          (Q₂ := fun _ a b => a = b) (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz) h₁ h₂
          none rfl hRx hEq hR)]
    · rw [ite_eq_right hyx, ih _ _ _ _ _ _ _ _ h.2.2.2 (allowed_reset hA y _) h₁' h₂'
        (agreeM_reset (Q₁ := SubstRd x v) (Q₂ := SubstRd x v) (fun _ => memOne_of)
          (fun _ hz => memOne_iff.1 hz) h₁ h₂ none (Or.inl ⟨rfl, fun e => absurd e hyx⟩)
          (fun _ _ _ h => h) (fun _ _ _ _ h => h) hR)]
  | ite p y lam s₁ s₂ s ih =>
    have hR' : ∀ z y, mal z = false →
        ReadOKH (HoldsP E₁ Pd) (fun y z => ReadM mal E₁ A Pd z y) F z y →
        SubstRd x v y ((E₁ z).ovl θ₁ z y) ((E₂ z).ovl θ₂ z y) :=
      fun z y hm hy => hR z y hm (hy.elim id fun h' => Or.inr (Or.inr h'.2))
    simp only [trS, IStmt.subst, IStmt.malErase]
    rw [malExpr_congr (fun hp => Expr.substEnv_subst_rd_var (hR p y hp h.1)),
      CStmt.SrcAt.trCS_subst_mal u s₁ _ _ _ _ _ _ h.2.1 hR',
      CStmt.SrcAt.trCS_subst_mal u s₂ _ _ _ _ _ _ h.2.2.1 hR',
      ih _ _ _ _ _ _ _ _ h.2.2.2 (fun y z hz => Or.inl (hA y z hz)) h₁ h₂ hR]
  | blk p y b lam alt un dv sv body s ihb ih =>
    obtain ⟨hP0, -, -, -, -, hb, hs⟩ := h
    simp only [trS, IStmt.subst, IStmt.malErase]
    rw [ihb _ _ _ _ _ _ _ _ hb hA h₁ h₂ hR, ih _ (fun r => (sv r).getD (E₂ r)) _ _ _ _ _ _ hs
      (fun y z hz => Or.inl (hA y z hz)) h₁ h₂ (fun z y' hm hy => ?_)]
    cases hσ : sv z with
    | none => simpa [hσ] using hR z y' hm ((readM_saved hσ y').1 hy)
    | some σ =>
      simp only [Option.getD_some]
      rcases hy with hy | hy | hh
      · simp [hm] at hy
      · exact absurd (hP0 z (hA y' z hy)) (by simp [hσ])
      · simp only [HoldsP, hσ, Option.getD_some] at hh
        rw [h₁.ovl_nonPd hh.2, h₂.ovl_nonPd hh.2]
        exact Or.inl ⟨rfl, fun _ => hh.1⟩

/-- **The invariant after a binding.** A binding of `x` by `r` with the members `S`, the members
other than `r` malicious, `r` taking the environment `ρ` that holds `x` and agrees with its old
one elsewhere, leaves the invariant of its scope. It covers a definition (`letAt`, `input`,
`relabel`), the reception of a message in flight, the reception of a value injected by a
malicious sender (`S = {p, r}`) and the send to a malicious receiver (`ρ = E r`). -/
theorem RStmt.InvAt.after_bind {s : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F F₁ : Var → Bool} {Pd : Var → Party H K → Prop}
    {P : Party H K → Prop} {r : Party H K} {x : Var} {ρ : Env LL} {S : Party H K → Prop}
    (h : s.InvAt mal lab E (Function.update A x S) F₁ (addPd Pd x S) (fun z => P z ∨ S z))
    (hS : ∀ z, S z → z ≠ r → mal z = true) (hF : ∀ y, F₁ y = false → F y = false)
    (hPd : ¬ Pd x r) (hρx : ρ x ≠ none) (hρ : ∀ y, y ≠ x → ρ y = E r y) (hSr : S r) :
    s.InvAt mal lab (Function.update E r ρ) A F Pd P := by
  refine RStmt.InvAt.mono s _ _ _ _ _ _ _ _ _ _ h (fun z _ y h' => ?_) (fun z _ y hh => ?_)
    (fun z _ hz => ?_) hF (fun z hz => Or.inl hz)
  · by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self] at h'
      by_cases hzr : z = r
      · subst hzr; exact Or.inr (Or.inr ⟨by simpa using hρx, hPd⟩)
      · exact Or.inl (hS z h' hzr)
    · simp only [Function.update_of_ne hyx] at h'
      exact Or.inr (Or.inl h')
  · refine ⟨?_, ?_⟩
    · by_cases hzr : z = r
      · subst hzr
        by_cases hyx : y = x
        · subst hyx; simpa using hρx
        · simpa [hρ y hyx] using hh.1
      · simpa [Function.update_of_ne hzr] using hh.1
    · intro hc
      apply hh.2
      by_cases hyx : y = x
      · subst hyx; simp [addPd, hc]
      · simpa [addPd, Function.update_of_ne hyx] using hc
  · have hzr : z ≠ r := fun h' => hz (Or.inr (h' ▸ hSr))
    refine ⟨(Function.update_of_ne hzr ρ E).symm, fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [Function.update_self] at hy; exact absurd (Or.inr hy) hz
      · simpa [Function.update_of_ne hyx] using hy
    · by_cases hyx : y = x
      · subst hyx; simp [addPd, hy]
      · simpa [addPd, Function.update_of_ne hyx] using hy

/-- **Reception of an injected value.** The honest receiver `r` of a communication from the
malicious sender `p` binds the injected value. -/
theorem RStmt.InvAt.after_inject {s : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F : Var → Bool} {Pd : Var → Party H K → Prop}
    {P : Party H K → Prop} {p r : Party H K} {x : Var} {ρ : Env LL}
    (h : s.InvAt mal lab E (Function.update A x fun z => z = p ∨ z = r)
      (Function.update F x true) (addPd Pd x fun z => z = p ∨ z = r)
      (fun z => P z ∨ z = p ∨ z = r))
    (hp : mal p = true) (hPd : ¬ Pd x r) (hρx : ρ x ≠ none) (hρ : ∀ y, y ≠ x → ρ y = E r y) :
    s.InvAt mal lab (Function.update E r ρ) A F Pd P :=
  RStmt.InvAt.after_bind (S := fun z => z = p ∨ z = r) h
    (fun z hz hzr => by rcases hz with rfl | rfl; exacts [hp, absurd rfl hzr])
    (fun y hy => by
      by_cases hyx : y = x
      · subst hyx; simp at hy
      · simpa [Function.update_of_ne hyx] using hy) hPd hρx hρ (Or.inr rfl)

/-- **Send to a malicious receiver.** The honest sender `r` of `x` to the malicious `q` keeps
its environment. -/
theorem RStmt.InvAt.after_drop {s : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F : Var → Bool} {Pd : Var → Party H K → Prop}
    {P : Party H K → Prop} {r q : Party H K} {x : Var}
    (h : s.InvAt mal lab E (Function.update A x fun z => z = r ∨ z = q)
      (Function.update F x true) (addPd Pd x fun z => z = r ∨ z = q)
      (fun z => P z ∨ z = r ∨ z = q))
    (hq : mal q = true) (hPd : ¬ Pd x r) (hEx : E r x ≠ none) :
    s.InvAt mal lab E A F Pd P := by
  have h' := RStmt.InvAt.after_bind (S := fun z => z = r ∨ z = q) (ρ := E r) h
    (fun z hz hzr => by rcases hz with rfl | rfl; exacts [absurd rfl hzr, hq])
    (fun y hy => by
      by_cases hyx : y = x
      · subst hyx; simp at hy
      · simpa [Function.update_of_ne hyx] using hy) hPd hEx (fun _ _ => rfl) (Or.inl rfl)
  rwa [Function.update_eq_self] at h'

/-- **Send to an honest receiver.** The message in flight replaces the communication. -/
theorem RStmt.InvAt.after_send {s : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F : Var → Bool} {Pd : Var → Party H K → Prop}
    {P : Party H K → Prop} {r q : Party H K} {x : Var}
    (h : s.InvAt mal lab E (Function.update A x fun z => z = r ∨ z = q)
      (Function.update F x true) (addPd Pd x fun z => z = r ∨ z = q)
      (fun z => P z ∨ z = r ∨ z = q))
    (hPd : ¬ Pd x r) (hEx : E r x ≠ none) :
    s.InvAt mal lab E (Function.update A x (· = q)) F (addPd Pd x (· = q))
      (fun z => P z ∨ z = q) := by
  refine RStmt.InvAt.mono s _ _ _ _ _ _ _ _ _ _ h (fun z _ y h' => ?_) (fun z _ y hh => ?_)
    (fun z _ hz => ?_) (fun y hy => ?_) (fun z hz => hz.imp_right Or.inr)
  · by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self] at h'
      by_cases hzq : z = q
      · exact Or.inr (Or.inl (by simp [hzq]))
      · have hzr : z = r := h'.resolve_right hzq
        subst hzr
        exact Or.inr (Or.inr ⟨hEx, by simp [addPd, hPd, hzq]⟩)
    · simp only [Function.update_of_ne hyx] at h'
      exact Or.inr (Or.inl (by simpa [Function.update_of_ne hyx] using h'))
  · by_cases hyx : y = x
    · subst hyx
      simp only [HoldsP, addPd, Function.update_self, not_or] at hh ⊢
      exact ⟨hh.1, hh.2.1, hh.2.2.2⟩
    · simpa [HoldsP, addPd, Function.update_of_ne hyx] using hh
  · refine ⟨rfl, fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [Function.update_self] at hy
        exact absurd hy fun h' => hz (Or.inr h')
      · simpa [Function.update_of_ne hyx] using hy
    · by_cases hyx : y = x
      · subst hyx
        simp only [addPd, Function.update_self] at hy ⊢
        exact hy.imp_right Or.inr
      · simpa [addPd, Function.update_of_ne hyx] using hy
  · by_cases hyx : y = x
    · subst hyx; simp at hy
    · simpa [Function.update_of_ne hyx] using hy

omit [DecidableEq H] [DecidableEq K] in
/-- The residual invariant persists when the set of passed parties shrinks. -/
theorem RStmt.InvAt.shrinkP {t : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F : Var → Bool} {Pd : Var → Party H K → Prop}
    {P₁ P₂ : Party H K → Prop} (h : t.InvAt mal lab E A F Pd P₁) (hP : ∀ z, P₂ z → P₁ z) :
    t.InvAt mal lab E A F Pd P₂ :=
  RStmt.InvAt.mono t _ _ _ _ _ _ _ _ _ _ h (fun _ _ _ h => Or.inr (Or.inl h))
    (fun _ _ _ h => h) (fun _ _ _ => ⟨rfl, fun _ h => h, fun _ h => h⟩) (fun _ h => h) hP

/-- An allowed read of a party `z` other than `r` stays allowed after the environment of `r` is
replaced. -/
theorem readM_upd {E : Party H K → Env LL} {A : Var → Party H K → Prop}
    {Pd : Var → Party H K → Prop} {r z : Party H K} {y : Var} (ρ : Env LL) (hz : z ≠ r)
    (h : ReadM mal E A Pd z y) : ReadM mal (Function.update E r ρ) A Pd z y := by
  simpa [ReadM, HoldsP, Function.update_of_ne hz] using h

/-- Replacing the environment of a party not named by the residual preserves the invariant. -/
theorem RStmt.InvAt.update_not_mem {t : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F : Var → Bool} {Pd : Var → Party H K → Prop}
    {P : Party H K → Prop} {r : Party H K} (h : t.InvAt mal lab E A F Pd P)
    (hr : r ∉ t.parties) (ρ : Env LL) : t.InvAt mal lab (Function.update E r ρ) A F Pd P := by
  refine RStmt.InvAt.mono t _ _ _ _ _ _ _ _ _ _ h (fun _ _ _ h => Or.inr (Or.inl h))
    (fun z hz y h' => ?_) (fun z hz _ => ?_) (fun _ h => h) (fun _ h => h)
  · have : z ≠ r := fun h => hr (h ▸ hz)
    simpa [HoldsP, Function.update_of_ne this] using h'
  · have : z ≠ r := fun h => hr (h ▸ hz)
    exact ⟨(Function.update_of_ne this ρ E).symm, fun _ h => h, fun _ h => h⟩

omit [DecidableEq H] [DecidableEq K] in
/-- If every pending member lies in `P`, then after adding `S` to the pending set of `x` every
pending member lies in `P` or `S`. -/
theorem pending_add {Pd : Var → Party H K → Prop} {P : Party H K → Prop}
    (h : ∀ y z, Pd y z → P z) (x : Var) (S : Party H K → Prop) :
    ∀ y z, addPd Pd x S y z → P z ∨ S z := by
  intro y z hz
  by_cases hyx : y = x
  · subst hyx; simp only [addPd, Function.update_self] at hz; exact hz.imp_left (h y z)
  · simp only [addPd, Function.update_of_ne hyx] at hz; exact Or.inl (h y z hz)

omit [DecidableEq H] [DecidableEq K] in
/-- If a flag is false after `x` is set to true, then it was false before. -/
theorem upd_true_imp {F : Var → Bool} (x : Var) :
    ∀ y, Function.update F x true y = false → F y = false := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp at hy
  · simpa [Function.update_of_ne hyx] using hy

omit [DecidableEq H] [DecidableEq K] in
/-- Resetting the allowed set and flag of `x` preserves the implication from static allowed reads
to allowed reads with pending sets. -/
theorem readOKH_readM_reset {Hold : Party H K → Var → Prop} {E : Party H K → Env LL}
    {A A' : Var → Party H K → Prop} {F : Var → Bool} {Pd : Var → Party H K → Prop}
    (x : Var) (S : Party H K → Prop)
    (h : ∀ z y, ReadOKH Hold A' F z y → ReadM mal E A Pd z y) :
    ∀ z y, ReadOKH Hold (Function.update A' x S) (Function.update F x true) z y →
      ReadM mal E (Function.update A x S) (addPd Pd x S) z y := by
  intro z y hy
  by_cases hyx : y = x
  · subst hyx
    rcases hy with hy | hy
    · simp only [Function.update_self] at hy; exact Or.inr (Or.inl (by simpa using hy))
    · simp at hy
  · have := h z y (by simpa [ReadOKH, Function.update_of_ne hyx] using hy)
    simpa [ReadM, HoldsP, addPd, Function.update_of_ne hyx] using this

omit [DecidableEq H] [DecidableEq K] in
/-- The invariant of a choreography that has not started, from the static condition whose
allowed reads are allowed reads of the invariant. -/
theorem RStmt.InvAt.ofC {Fresh : Var → Prop} {Hold : Party H K → Var → Prop}
    (s : CStmt LL H K C) :
    ∀ (lam : Var → Label H) (E : Party H K → Env LL) (A A' : Var → Party H K → Prop)
      (F : Var → Bool) (Pd : Var → Party H K → Prop) (P : Party H K → Prop),
      s.SrcAt lab Fresh Hold A' F → (∀ z y, ReadOKH Hold A' F z y → ReadM mal E A Pd z y) →
      (RStmt.ofC s lam).InvAt mal lab E A F Pd P := by
  induction s with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro lam E A A' F Pd P h hR
    exact ⟨fun y hy => hR p y (h.1 y hy), h.2.1,
      ih _ _ _ _ _ _ _ h.2.2.2 (readOKH_readM_reset x _ hR)⟩
  | comm x l p q c s ih =>
    intro lam E A A' F Pd P h hR
    exact ⟨hR p x h.1, ih _ _ _ _ _ _ _ h.2 (readOKH_readM_reset x _ hR)⟩
  | input x l h₀ s ih =>
    intro lam E A A' F Pd P h hR
    exact ⟨h.1, ih _ _ _ _ _ _ _ h.2.2 (readOKH_readM_reset x _ hR)⟩
  | output x h₀ s ih =>
    intro lam E A A' F Pd P h hR
    exact ⟨hR _ x h.1, ih _ _ _ _ _ _ _ h.2 hR⟩
  | relabel p x l k y s ih =>
    intro lam E A A' F Pd P h hR
    exact ⟨hR p y h.1, h.2.1, h.2.2.1, ih _ _ _ _ _ _ _ h.2.2.2.2 (readOKH_readM_reset x _ hR)⟩
  | ite p x s₁ s₂ s _ _ ih =>
    intro lam E A A' F Pd P h hR
    exact ⟨hR p x h.1,
      CStmt.SrcAt.mono s₁ _ _ _ _ h.2.1 (fun z _ y h' => Or.inl (hR z y h')) (fun _ h => h)
        (fun _ _ _ => trivial),
      CStmt.SrcAt.mono s₂ _ _ _ _ h.2.2.1 (fun z _ y h' => Or.inl (hR z y h')) (fun _ h => h)
        (fun _ _ _ => trivial), ih _ _ _ _ _ _ _ h.2.2.2 hR⟩

/-- **Preservation by a step** of an honest party `r` not named by the statements passed. -/
theorem RStmt.InvAt.step (w : PartyCorruption H K) (corrupt : H → Bool)
    (pc : Party H K → Bool) (untr : Label H → Bool) (ov : Var → Bool)
    (hset : ∀ k p x l, mal p = false → w.setsAt untr ov k p x l = false) {r : Party H K}
    (hr : mal r = false)
    (t : RStmt LL H K C) :
    ∀ (E : Party H K → Env LL) (A : Var → Party H K → Prop) (F : Var → Bool)
      (Pd : Var → Party H K → Prop) (P : Party H K → Prop) (iq : List LL.Val)
      (raq : Party H K → List (DMsg LL H K)) (y : RRes LL H K C),
      t.InvAt mal lab E A F Pd P → ¬ P r → (∀ y z, A y z → P z) → (∀ y z, Pd y z → P z) →
      RStmt.stepWith w corrupt pc untr ov mal true r none t (E r) iq raq = some y →
      y.1.InvAt mal lab (Function.update E r y.2.1) A F Pd P := by
  have hb : ∀ k x l (v : LL.Val), bindAns (w.setsAt untr ov k r x l) none v = some v := by
    simp [bindAns, hset _ _ _ _ hr]
  induction t with
  | skip => intro E A F Pd P iq raq y _ _ _ _ h; simp [RStmt.stepWith] at h
  | letAt p x l e s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrp : r = p
    · subst hrp
      rw [RStmt.stepWith, ite_eq_left rfl] at hs
      cases hv : e.eval (E r) with
      | none => simp [hv] at hs
      | some v =>
        simp only [hv, hb, Option.map_some, Option.some.injEq] at hs
        subst hs
        exact RStmt.InvAt.after_bind (S := (· = r)) h.2.2 (fun z hz hzr => absurd hz hzr)
          (upd_true_imp x) (fun h' => hr' (hPd x r h')) (by simp [Env.set])
          (fun y hy => by simp [Env.set, hy]) rfl
    · rw [RStmt.stepWith, ite_eq_right hrp] at hs
      simp only [delayR, ite_true] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨fun y hy => readM_upd _ (Ne.symm hrp) (h.1 y hy), h.2.1,
        ih E _ _ _ _ iq raq z h.2.2 (fun h' => h'.elim hr' hrp) (allowed_reset hA x _)
          (pending_add hPd x _) hz⟩
  | comm x l p q c s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrp : r = p
    · subst hrp
      rw [RStmt.stepWith, ite_eq_left rfl] at hs
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hs
      have hPdx : ¬ Pd x r := fun h' => hr' (hPd x r h')
      cases hv : E r x with
      | none => simp [hv] at hs
      | some v =>
        have hEx : E r x ≠ none := by simp [hv]
        cases hq : mal q
        · simp only [hv, hq, Bool.false_eq_true, ↓reduceIte, noAns, Option.some.injEq] at hs
          subst hs
          rw [Function.update_eq_self]
          exact RStmt.InvAt.after_send h.2 hPdx hEx
        · simp only [hv, hq, ↓reduceIte, noAns, Option.some.injEq] at hs
          subst hs
          rw [Function.update_eq_self]
          exact RStmt.InvAt.after_drop h.2 hq hPdx hEx
    by_cases hrq : r = q
    · subst hrq
      rw [RStmt.stepWith, ite_eq_right hrp, ite_eq_left rfl] at hs
      cases hp : mal p
      · simp [hp] at hs
      · simp only [hp, hr, Bool.not_false, Bool.and_self, ↓reduceIte] at hs
        cases hq' : raq p with
        | nil => simp [hq'] at hs
        | cons m vs =>
          obtain ⟨l', v | b⟩ := m
          swap
          · simp [hq'] at hs
          simp only [hq', noAns, Option.some.injEq] at hs
          subst hs
          exact RStmt.InvAt.after_inject h.2 hp (fun h' => hr' (hPd x r h'))
            (by simp [Env.set]) (fun y hy => by simp [Env.set, hy])
    rw [RStmt.stepWith, ite_eq_right hrp, ite_eq_right hrq] at hs
    simp only [delayR, ite_true] at hs
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨readM_upd _ (Ne.symm hrp) h.1,
      ih E _ _ _ _ iq raq z h.2 (fun h' => by rcases h' with h' | h' | h' <;> contradiction)
        (allowed_reset hA x _) (pending_add hPd x _) hz⟩
  | sent x l p q c v dl s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrq : r = q
    · subst hrq
      rw [RStmt.stepWith, ite_eq_left rfl] at hs
      cases dl with
      | false => simp at hs
      | true =>
        cases hX : w.setsAt untr ov .recv p x l with
        | true => simp [hX, bindAns] at hs
        | false => ?_
        simp only [ite_true, hX, bindAns, Option.map_some, Option.some.injEq] at hs
        subst hs
        exact RStmt.InvAt.after_bind (S := (· = r)) h (fun z hz hzr => absurd hz hzr)
          (fun _ h => h) (fun h' => hr' (hPd x r h')) (by simp [Env.set])
          (fun y hy => by simp [Env.set, hy]) rfl
    · rw [RStmt.stepWith, ite_eq_right hrq] at hs
      simp only [delayR, ite_true] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ih E _ _ _ _ iq raq z h (fun h' => h'.elim hr' hrq) (allowed_reset hA x _)
        (pending_add hPd x _) hz
  | input x l h₀ s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrh : r = .host h₀
    · subst hrh
      cases iq with
      | nil => simp [RStmt.stepWith] at hs
      | cons v vs =>
        rw [RStmt.stepWith, ite_eq_left rfl] at hs
        simp only [hb, Option.map_some, Option.some.injEq] at hs
        subst hs
        exact RStmt.InvAt.after_bind (S := (· = .host h₀)) h.2
          (fun z hz hzr => absurd hz hzr) (upd_true_imp x) (fun h' => hr' (hPd x _ h'))
          (by simp [Env.set]) (fun y hy => by simp [Env.set, hy]) rfl
    · unfold RStmt.stepWith at hs
      simp only [ite_eq_right hrh, delayR, ite_true] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨h.1, ih E _ _ _ _ iq raq z h.2 (fun h' => h'.elim hr' hrh) (allowed_reset hA x _)
        (pending_add hPd x _) hz⟩
  | output x h₀ s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrh : r = .host h₀
    · subst hrh
      rw [RStmt.stepWith, ite_eq_left rfl] at hs
      cases hv : E (.host h₀) x with
      | none => simp [hv] at hs
      | some v =>
        simp only [hv, noAns, Option.some.injEq] at hs
        subst hs
        rw [Function.update_eq_self]
        exact h.2.shrinkP (fun z hz => Or.inl hz)
    · rw [RStmt.stepWith, ite_eq_right hrh] at hs
      simp only [delayR, ite_true] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨readM_upd _ (Ne.symm hrh) h.1,
        ih E _ _ _ _ iq raq z h.2 (fun h' => h'.elim hr' hrh)
          (fun y z hz => Or.inl (hA y z hz)) (fun y z hz => Or.inl (hPd y z hz)) hz⟩
  | relabel p x l k y₀ s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrp : r = p
    · subst hrp
      rw [RStmt.stepWith, ite_eq_left rfl] at hs
      cases hv : E r y₀ with
      | none => simp [hv] at hs
      | some v =>
        simp only [hv, hb, Option.map_some, Option.some.injEq] at hs
        subst hs
        exact RStmt.InvAt.after_bind (S := (· = r)) h.2.2.2 (fun z hz hzr => absurd hz hzr)
          (upd_true_imp x) (fun h' => hr' (hPd x r h')) (by simp [Env.set])
          (fun y hy => by simp [Env.set, hy]) rfl
    · rw [RStmt.stepWith, ite_eq_right hrp] at hs
      simp only [delayR, ite_true] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨readM_upd _ (Ne.symm hrp) h.1, h.2.1, h.2.2.1,
        ih E _ _ _ _ iq raq z h.2.2.2 (fun h' => h'.elim hr' hrp) (allowed_reset hA x _)
          (pending_add hPd x _) hz⟩
  | ite p x lam s₁ s₂ s ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    by_cases hrp : r = p
    · subst hrp
      rw [RStmt.stepWith, ite_eq_left rfl] at hs
      cases hbb : (E r x).bind LL.toBool with
      | none => simp [hbb] at hs
      | some b =>
        simp only [hbb, noAns, Option.some.injEq] at hs
        subst hs
        have hbr : (if b then s₁ else s₂).SrcAt lab (fun _ => True) (HoldsP E Pd)
            (fun y z => ReadM mal E A Pd z y) F := by
          cases b
          · simpa using h.2.2.1
          · simpa using h.2.1
        have hbp : ∀ z ∈ (if b then s₁ else s₂).parties, z ∈ s₁.parties ∨ z ∈ s₂.parties := by
          cases b <;> simp_all
        have hEc : (fun q => (Function.update (fun _ => (none : Option (Env LL))) r
            (some (E r)) q).getD (E q)) = E := by
          funext q
          by_cases hq : q = r
          · subst hq; simp
          · simp [Function.update_of_ne hq]
        rw [Function.update_eq_self]
        refine ⟨fun z hz => ?_, by simpa [selHon] using (nodup_selTargets r s₁ s₂).filter _,
          fun z hz => ?_, fun z hz => by simp at hz, fun z hz hzu _ hzm => ?_,
          RStmt.InvAt.ofC _ _ _ _ _ _ _ _ hbr
            (fun z y h' => h'.elim id fun h'' => Or.inr (Or.inr h''.2)), ?_⟩
        · have : z ≠ r := fun e => hr' (e ▸ hz)
          simp [Function.update_of_ne this]
        · have : z ≠ r := ((mem_selTargets r z s₁ s₂).1 (mem_selHon.1 hz).1).2
          simp [Function.update_of_ne this]
        · by_cases hzr : z = r
          · subst hzr; simp
          · rw [RStmt.parties_ofC] at hz
            exact absurd (mem_selHon.2 ⟨(mem_selTargets r z s₁ s₂).2 ⟨hbp z hz, hzr⟩, hzm⟩) hzu
        · rw [hEc]
          refine h.2.2.2.shrinkP (fun z hz => ?_)
          rcases hz with hz | hz | hz | hz
          · exact Or.inl hz
          · rcases ((mem_selTargets r z s₁ s₂).1 (mem_selHon.1 hz).1).1 with h1 | h1 <;>
              simp [h1]
          · simp at hz
          · rw [RStmt.parties_ofC] at hz
            rcases hbp z hz with h1 | h1 <;> simp [h1]
    by_cases hm : r ∈ selTargets p s₁ s₂
    · rw [RStmt.stepWith, ite_eq_right hrp, ite_eq_left hm] at hs
      simp at hs
    rw [RStmt.stepWith, ite_eq_right hrp, ite_eq_right hm] at hs
    simp only [delayR, ite_true] at hs
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hr₁ : r ∉ s₁.parties := fun hc => hm ((mem_selTargets p r s₁ s₂).2 ⟨Or.inl hc, hrp⟩)
    have hr₂ : r ∉ s₂.parties := fun hc => hm ((mem_selTargets p r s₁ s₂).2 ⟨Or.inr hc, hrp⟩)
    have hup : ∀ z', z' ≠ r → ∀ y,
        ReadOKH (HoldsP E Pd) (fun y z => ReadM mal E A Pd z y) F z' y →
        ReadOKH (HoldsP (Function.update E r z.2.1) Pd)
          (fun y z'' => ReadM mal (Function.update E r z.2.1) A Pd z'' y) F z' y := by
      intro z' hz' y h'
      exact h'.imp (readM_upd _ hz')
        (fun h'' => ⟨h''.1, by simpa [HoldsP, Function.update_of_ne hz'] using h''.2⟩)
    exact ⟨readM_upd _ (Ne.symm hrp) h.1,
      CStmt.SrcAt.mono s₁ _ _ _ _ h.2.1 (fun z' hz' => hup z' fun e => hr₁ (e ▸ hz'))
        (fun _ h => h) (fun _ _ h => h),
      CStmt.SrcAt.mono s₂ _ _ _ _ h.2.2.1 (fun z' hz' => hup z' fun e => hr₂ (e ▸ hz'))
        (fun _ h => h) (fun _ _ h => h),
      ih E _ _ _ _ iq raq z h.2.2.2
        (fun h' => by rcases h' with h' | h' | h' | h' <;> contradiction)
        (fun y z hz => Or.inl (hA y z hz)) (fun y z hz => Or.inl (hPd y z hz)) hz⟩
  | blk p x b lam alt un dv sv body s ihb ih =>
    intro E A F Pd P iq raq y h hr' hA hPd hs
    obtain ⟨hP0, hnd2, hun, hdv, hsome, hbI, hsI⟩ := h
    by_cases hd : r ∈ dv
    · rw [RStmt.stepWith, ite_eq_left hd] at hs
      simp only [noAns, Option.some.injEq] at hs
      subst hs
      have hru : r ∉ un := fun hc => nodup_append_disj hnd2 hc hd
      have hdvn : dv.Nodup := hnd2.sublist (List.sublist_append_right un dv)
      rw [Function.update_eq_self]
      refine ⟨fun z hz => ?_, hnd2.sublist (List.Sublist.append_left List.erase_sublist un),
        fun z hz => ?_, fun z hz => ?_, fun z hz hzu hzd => ?_, hbI, ?_⟩
      · have : z ≠ r := fun e => hr' (e ▸ hz)
        simp [Function.update_of_ne this, hP0 z hz]
      · have : z ≠ r := fun e => hru (e ▸ hz)
        simp [Function.update_of_ne this, hun z hz]
      · obtain ⟨hzr, hz'⟩ := (List.Nodup.mem_erase_iff hdvn).1 hz
        simp [Function.update_of_ne hzr, hdv z hz']
      · by_cases hzr : z = r
        · subst hzr; simp
        · have : z ∉ dv := fun hc => hzd ((List.mem_erase_of_ne hzr).2 hc)
          simpa [Function.update_of_ne hzr] using hsome z hz hzu this
      · have hfun : (fun q => (Function.update sv r (some (E r)) q).getD (E q)) =
            fun q => (sv q).getD (E q) := by
          funext q
          by_cases hq : q = r
          · subst hq; simp [hdv q hd]
          · simp [Function.update_of_ne hq]
        rw [hfun]
        refine hsI.shrinkP (fun z hz => ?_)
        rcases hz with hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr (Or.inl (List.mem_of_mem_erase hz)))
        · exact Or.inr (Or.inr (Or.inr hz))
    by_cases hu : r ∈ un
    · rw [RStmt.stepWith, ite_eq_right hd, ite_eq_left hu] at hs
      simp at hs
    by_cases hbd : r ∈ body.parties
    · rw [RStmt.stepWith, ite_eq_right hd, ite_eq_right hu, ite_eq_left hbd] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      have h5 := ihb E A F Pd P iq raq z hbI hr' hA hPd hz
      obtain ⟨σr, hσr⟩ := Option.isSome_iff_exists.mp (hsome r hbd hu hd hr)
      have hfun : (fun q => (sv q).getD (Function.update E r z.2.1 q)) =
          fun q => (sv q).getD (E q) := by
        funext q
        by_cases hq : q = r
        · subst hq; simp [hσr]
        · simp [Function.update_of_ne hq]
      refine ⟨hP0, hnd2, hun, hdv,
        fun u hu' => hsome u (RStmt.stepWith_parties w corrupt pc untr ov _ hz u hu'), h5, ?_⟩
      rw [hfun]
      refine hsI.shrinkP (fun u hu' => ?_)
      rcases hu' with hu' | hu' | hu' | hu'
      · exact Or.inl hu'
      · exact Or.inr (Or.inl hu')
      · exact Or.inr (Or.inr (Or.inl hu'))
      · exact Or.inr (Or.inr (Or.inr (RStmt.stepWith_parties w corrupt pc untr ov _ hz u hu')))
    · rw [RStmt.stepWith, ite_eq_right hd, ite_eq_right hu, ite_eq_right hbd] at hs
      simp only [Bool.true_or, ite_true] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      have h5 := ih (fun q => (sv q).getD (E q)) A F Pd _ iq raq z hsI
        (fun h' => by rcases h' with h' | h' | h' | h' <;> contradiction)
        (fun y z hz => Or.inl (hA y z hz)) (fun y z hz => Or.inl (hPd y z hz)) hz
      have hfun : (fun q => (Function.update sv r none q).getD (Function.update E r z.2.1 q)) =
          Function.update (fun q => (sv q).getD (E q)) r z.2.1 := by
        funext q
        by_cases hq : q = r
        · subst hq; simp
        · simp [Function.update_of_ne hq]
      refine ⟨fun u hu' => ?_, hnd2, fun u hu' => ?_, fun u hu' => ?_, fun u hu' hu1 hu2 => ?_,
        hbI.update_not_mem hbd z.2.1, ?_⟩
      · by_cases hur : u = r
        · subst hur; simp
        · simp [Function.update_of_ne hur, hP0 u hu']
      · by_cases hur : u = r
        · subst hur; simp
        · simp [Function.update_of_ne hur, hun u hu']
      · by_cases hur : u = r
        · subst hur; simp
        · simp [Function.update_of_ne hur, hdv u hu']
      · have : u ≠ r := fun e => hbd (e ▸ hu')
        simpa [Function.update_of_ne this] using hsome u hu' hu1 hu2
      · rw [hfun]; exact h5

/-- A delivery preserves the invariant and does not add parties. -/
theorem RStmt.InvAt.deliverTo_parties {a b : Party H K} (t : RStmt LL H K C) :
    ∀ (t' : RStmt LL H K C) (m : CMsg LL H) (E : Party H K → Env LL)
      (A : Var → Party H K → Prop) (F : Var → Bool) (Pd : Var → Party H K → Prop)
      (P : Party H K → Prop),
      t.deliverTo a b = some (t', m) → t.InvAt mal lab E A F Pd P →
      t'.InvAt mal lab E A F Pd P ∧ ∀ z ∈ t'.parties, z ∈ t.parties := by
  induction t with
  | skip => intro t' m E A F Pd P hd; simp [RStmt.deliverTo] at hd
  | sent x l p q c v dl s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    split_ifs at hd
    · simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      exact ⟨h, fun z hz => hz⟩
    · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h
      refine ⟨h1, fun u hu => ?_⟩
      simp only [RStmt.parties, List.mem_cons] at hu ⊢
      exact hu.imp_right (h3 u)
  | letAt p x l e s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h.2.2
    refine ⟨⟨h.1, h.2.1, h1⟩, fun u hu => ?_⟩
    simp only [RStmt.parties, List.mem_cons] at hu ⊢
    exact hu.imp_right (h3 u)
  | comm x l p q c s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h.2
    refine ⟨⟨h.1, h1⟩, fun u hu => ?_⟩
    simp only [RStmt.parties, List.mem_cons] at hu ⊢
    exact hu.imp_right (Or.imp_right (h3 u))
  | input x l h₀ s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h.2
    refine ⟨⟨h.1, h1⟩, fun u hu => ?_⟩
    simp only [RStmt.parties, List.mem_cons] at hu ⊢
    exact hu.imp_right (h3 u)
  | output x h₀ s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h.2
    refine ⟨⟨h.1, h1⟩, fun u hu => ?_⟩
    simp only [RStmt.parties, List.mem_cons] at hu ⊢
    exact hu.imp_right (h3 u)
  | relabel p x l k y s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h.2.2.2
    refine ⟨⟨h.1, h.2.1, h.2.2.1, h1⟩, fun u hu => ?_⟩
    simp only [RStmt.parties, List.mem_cons] at hu ⊢
    exact hu.imp_right (h3 u)
  | ite p x lam s₁ s₂ s ih =>
    intro t' m E A F Pd P hd h
    simp only [RStmt.deliverTo] at hd
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz h.2.2.2
    refine ⟨⟨h.1, h.2.1, h.2.2.1, h1⟩, fun u hu => ?_⟩
    simp only [RStmt.parties, List.mem_cons, List.mem_append] at hu ⊢
    exact hu.imp_right (h3 u)
  | blk p x bb lam alt un dv sv body s ihb ih =>
    intro t' m E A F Pd P hd h
    obtain ⟨hP0, hnd2, hun, hdv, hsome, hbI, hsI⟩ := h
    simp only [RStmt.deliverTo] at hd
    split_ifs at hd with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      obtain ⟨-, hbu⟩ := hc
      have hp : (un.erase b ++ b :: dv).Perm (un ++ dv) :=
        List.perm_middle.trans (((List.perm_cons_erase hbu).symm).append_right dv)
      refine ⟨⟨hP0, hp.nodup_iff.2 hnd2, fun z hz => hun z (List.mem_of_mem_erase hz),
        fun z hz => ?_, fun z hz hz1 hz2 => ?_, hbI, ?_⟩, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hun _ hbu
        · exact hdv z hz
      · have hzb : z ≠ b := fun e => hz2 (e ▸ List.mem_cons_self)
        have : z ∉ un := fun hc => hz1 ((List.mem_erase_of_ne hzb).2 hc)
        exact hsome z hz this (fun hc => hz2 (List.mem_cons_of_mem _ hc))
      · refine hsI.shrinkP (fun z hz => ?_)
        rcases hz with hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl (List.mem_of_mem_erase hz))
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inr (Or.inl hbu)
          · exact Or.inr (Or.inr (Or.inl hz))
        · exact Or.inr (Or.inr (Or.inr hz))
      · simp only [RStmt.parties, List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with ((hu | hu | hu) | hu) | hu
        · exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_erase hu)))
        · subst hu; exact Or.inl (Or.inl (Or.inl hbu))
        · exact Or.inl (Or.inl (Or.inr hu))
        · exact Or.inl (Or.inr hu)
        · exact Or.inr hu
    · split at hd
      · rename_i y hy
        obtain ⟨y1, y2⟩ := y
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, -⟩ := hd
        obtain ⟨h1, h3⟩ := ihb _ _ _ _ _ _ _ hy hbI
        refine ⟨⟨hP0, hnd2, hun, hdv, fun z hz => hsome z (h3 z hz), h1,
          hsI.shrinkP (fun z hz => ?_)⟩, fun u hu => ?_⟩
        · rcases hz with hz | hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr (Or.inl hz))
          · exact Or.inr (Or.inr (Or.inr (h3 z hz)))
        · simp only [RStmt.parties, List.mem_append] at hu ⊢
          rcases hu with ((hu | hu) | hu) | hu
          · exact Or.inl (Or.inl (Or.inl hu))
          · exact Or.inl (Or.inl (Or.inr hu))
          · exact Or.inl (Or.inr (h3 u hu))
          · exact Or.inr hu
      · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp hd
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        obtain ⟨h1, h3⟩ := ih _ _ _ _ _ _ _ hz hsI
        refine ⟨⟨hP0, hnd2, hun, hdv, hsome, hbI, h1⟩, fun u hu => ?_⟩
        simp only [RStmt.parties, List.mem_append] at hu ⊢
        exact hu.imp_right (h3 u)

/-- **Preservation by a delivery.** -/
theorem RStmt.InvAt.deliverTo {a b : Party H K} {t t' : RStmt LL H K C} {m : CMsg LL H}
    (hd : t.deliverTo a b = some (t', m)) :
    ∀ (E : Party H K → Env LL) (A : Var → Party H K → Prop) (F : Var → Bool)
      (Pd : Var → Party H K → Prop) (P : Party H K → Prop),
      t.InvAt mal lab E A F Pd P → t'.InvAt mal lab E A F Pd P :=
  fun E A F Pd P h => (RStmt.InvAt.deliverTo_parties t t' m E A F Pd P hd h).1

/-- **Preservation by every event** of the concurrent choreography with the malicious parties
`mal`, when the adversary sets no binding event of an honest party (`PartyCorruption.setsAt`)
and a step of the state `c` with an adversarial value fails. -/
theorem ConcInv.pres (w : PartyCorruption H K) (corrupt malicious : H → Bool)
    (pc : Party H K → Bool) (untr : Label H → Bool)
    (hset : ∀ ov k p x l, mal p = false → w.setsAt untr ov k p x l = false)
    {c : ConcSt LL H K C}
    (hadv : ∀ r v, CConf.step w corrupt pc untr c.ov mal r (some v) c.conf = none)
    (h : ConcInv mal lab c) (e : ConcEv LL H K) :
    ConcInv mal lab (concStep w corrupt malicious pc untr mal c e).1 := by
  have hc : ∀ c' : ConcSt LL H K C, c'.conf.term = c.conf.term → c'.conf.envs = c.conf.envs →
      ConcInv mal lab c' := fun c' ht hE => by
    unfold ConcInv; rw [ht, hE]; exact h
  cases e with
  | ev a =>
    rcases a with ⟨h₀, v⟩ | a
    · exact hc _ (by simp [concStep]) (by simp [concStep])
    · cases a with
      | advValue v =>
        simp only [concStep]
        split
        · exact h
        · rw [hadv]
          exact h
      | advInput h₀ v => exact hc _ (by simp [concStep]) (by simp [concStep])
      | activate ov => exact hc _ (by simp [concStep]) (by simp [concStep])
  | step p =>
    simp only [concStep]
    split
    · exact h
    · split
      · exact h
      · split
        · rename_i c' o hcs
          simp only [CConf.step, CConf.stepWith] at hcs
          split_ifs at hcs with hp
          obtain ⟨y, hy, hcs⟩ := Option.map_eq_some_iff.mp hcs
          simp only [Prod.mk.injEq] at hcs
          obtain ⟨rfl, -⟩ := hcs
          exact RStmt.InvAt.step w corrupt pc untr c.ov (hset c.ov) (by simpa using hp)
            c.conf.term c.conf.envs _ _ _ _ _ _ y h id (fun _ _ h => h) (fun _ _ h => h) hy
        · exact h
  | deliver a b =>
    cases hdt : c.conf.term.deliverTo a b with
    | none => simpa [concStep, hdt] using h
    | some z =>
      obtain ⟨t, m⟩ := z
      simp only [concStep, hdt]
      exact RStmt.InvAt.deliverTo hdt _ _ _ _ _ h
  | read a b =>
    cases hdt : c.conf.term.deliverTo a b with
    | none => simpa [concStep, hdt] using h
    | some z =>
      obtain ⟨t, m⟩ := z
      simp only [concStep, hdt]
      split_ifs
      · exact RStmt.InvAt.deliverTo hdt _ _ _ _ _ h
      · exact h
  | inject a b v =>
    simp only [concStep]
    split_ifs
    · exact h
    · exact h

omit [DecidableEq H] [DecidableEq K] in
/-- **The initial invariant** of a choreography satisfying the source condition. -/
theorem ConcInv.ofC {s : CStmt LL H K C} {ρ : Env LL} (hs : s.Src lab fun y => ρ y ≠ none) :
    ConcInv mal lab (concInit s ρ) :=
  RStmt.InvAt.ofC s _ _ _ _ _ _ _ hs.1
    (fun _ _ h => h.elim False.elim fun h' => Or.inr (Or.inr ⟨h'.2, id⟩))

/-! ### The conditions of the step lemma -/

omit [DecidableEq H] [DecidableEq K] in
/-- An overlay covered by pending sets is covered by any larger pending sets. -/
theorem OvlPd.mono {Pd₁ Pd₂ : Var → Party H K → Prop} {θ : Ovl LL H K} (h : OvlPd Pd₁ θ)
    (hPd : ∀ y z, Pd₁ y z → Pd₂ y z) : OvlPd Pd₂ θ :=
  fun y o M z hy hz => hPd y z (h y o M z hy hz)

omit [DecidableEq H] [DecidableEq K] in
/-- Adding members to the pending set of `x` keeps every earlier pending member. -/
theorem addPd_le {Pd : Var → Party H K → Prop} {x : Var} {S : Party H K → Prop} :
    ∀ y z, Pd y z → addPd Pd x S y z := by
  intro y z h
  by_cases hyx : y = x
  · subst hyx; simp [addPd, h]
  · simpa [addPd, Function.update_of_ne hyx] using h

/-- The erasure after a binding of `x` to `v` by the honest `r`, the other members `S` of the
binding being malicious. -/
theorem mbind_eq (u : LL.Val) {s : RStmt LL H K C} {E : Party H K → Env LL}
    {A : Var → Party H K → Prop} {F₁ : Var → Bool} {Pd : Var → Party H K → Prop}
    {P : Party H K → Prop} {θ : Ovl LL H K} {x : Var} {r : Party H K} {S : Party H K → Prop}
    {M : Party H K → Bool}
    (h : s.InvAt mal lab E (Function.update A x S) F₁ (addPd Pd x S) (fun z => P z ∨ S z))
    (hSM : ∀ z, S z → M z = true) (hMS : ∀ z, M z = true → S z)
    (hS : ∀ z, S z → z ≠ r → mal z = true) (hSr : S r) (hr : ¬ P r)
    (hA : ∀ y z, A y z → P z) (hθ : OvlPd Pd θ) (hθP : OvlP P θ) (v : LL.Val) :
    ((trS s E (ovSet θ x none M)).subst x v).malErase mal u =
      (trS s (envsSet E r x v) θ).malErase mal u := by
  refine RStmt.InvAt.trS_subst u s _ _ _ _ _ _ _ _ h (allowed_reset hA x _)
    (hθ.reset x none M S hMS) (hθ.mono addPd_le) (fun z y hm hy => ?_)
  by_cases hyx : y = x
  · subst hyx
    rcases hy with hy | hy | hh
    · simp [hm] at hy
    · simp only [Function.update_self] at hy
      have hzr : z = r := by
        by_contra hzr
        simp [hS z hy hzr] at hm
      subst hzr
      right
      refine ⟨rfl, Env.ovl_ovSet_mem (hSM z hy) none, ?_⟩
      rw [hθP.ovl_self hr]
      simp [envsSet, Env.set]
    · simp only [HoldsP, addPd, Function.update_self, not_or] at hh
      obtain ⟨hE, hPd, hSz⟩ := hh
      have hMz : M z = false := by
        cases hMz : M z
        · rfl
        · exact absurd (hMS z hMz) hSz
      have hzr : z ≠ r := fun e => hSz (e ▸ hSr)
      left
      rw [Env.ovl_ovSet_not_mem hMz, hθ.ovl_nonPd hPd]
      simp [envsSet, Function.update_of_ne hzr, hE]
  · left
    rw [Env.ovl_ovSet_of_ne hyx]
    exact ⟨Env.ovl_congr_at (envsSet_of_ne E r z hyx v).symm z, fun e => absurd e hyx⟩

/-- **The conditions of the step lemma.** Along the path of an honest party `r` not named by
the statements passed, the invariant, and `RStmt.PubOK` when some party is malicious, give
`AsyncStepOK mal`. -/
theorem RStmt.InvAt.stepOK (u : LL.Val) {r : Party H K} (hrm : mal r = false)
    (t : RStmt LL H K C) :
    ∀ (E : Party H K → Env LL) (A : Var → Party H K → Prop) (F : Var → Bool)
      (Pd : Var → Party H K → Prop) (P : Party H K → Prop) (θ : Ovl LL H K),
      t.InvAt mal lab E A F Pd P → t.PubOK lab → ¬ P r →
      (∀ y z, A y z → P z) →
      OvlPd Pd θ → OvlP P θ → AsyncStepOK mal u lab r t E θ := by
  induction t with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrp : r = p
    · rw [ite_eq_left hrp]
      subst hrp
      exact ⟨fun y _ => by rw [hθP.ovl_self hr], fun v => mbind_eq u h.2.2 (fun _ => memOne_of)
        (fun _ hz => memOne_iff.1 hz) (fun z hz hzr => absurd hz hzr) rfl hr hA hθ hθP v⟩
    · rw [ite_eq_right hrp]
      exact ih E _ _ _ _ _ h.2.2 hp (fun h' => h'.elim hr hrp) (allowed_reset hA x _)
        (hθ.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
        (hθP.set x _ _ _ fun z hz => memOne_iff.1 hz)
  | comm x l p q c s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrp : r = p
    · rw [ite_eq_left hrp]
      subst hrp
      have hθ' := hθ.reset x none (memPair r q) (fun z => z = r ∨ z = q)
        fun _ hz => memPair_iff.1 hz
      refine ⟨by rw [hθP.ovl_self hr], hp.1, fun v hv => ?_⟩
      cases hq : mal q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine RStmt.InvAt.trS_subst u s _ _ _ _ _ _ _ _ h.2 (allowed_reset hA x _) hθ'
          (hθ.reset x (some v) (memOne q) (fun z => z = r ∨ z = q)
            fun _ hz => Or.inr (memOne_iff.1 hz)) (fun z y hm hy => ?_)
        by_cases hyx : y = x
        · subst hyx
          rcases hy with hy | hy | hh
          · simp [hm] at hy
          · simp only [Function.update_self] at hy
            right
            refine ⟨rfl, Env.ovl_ovSet_mem (memPair_iff.2 hy) none, ?_⟩
            by_cases hzq : z = q
            · subst hzq; exact Env.ovl_ovSet_mem (memOne_iff.2 rfl) _
            · have hzr : z = r := hy.resolve_right hzq
              subst hzr
              rw [Env.ovl_ovSet_not_mem (by simpa [memOne] using hzq), hv]
          · simp only [HoldsP, addPd, Function.update_self, not_or] at hh
            obtain ⟨hE, hPd, hzr, hzq⟩ := hh
            left
            rw [Env.ovl_ovSet_not_mem (by simp [memPair, hzr, hzq]),
              Env.ovl_ovSet_not_mem (by simp [memOne, hzq])]
            exact ⟨rfl, fun _ => hE⟩
        · left
          rw [Env.ovl_ovSet_of_ne hyx, Env.ovl_ovSet_of_ne hyx]
          exact ⟨rfl, fun e => absurd e hyx⟩
      · simp only [↓reduceIte]
        refine RStmt.InvAt.trS_subst u s _ _ _ _ _ _ _ _ h.2 (allowed_reset hA x _) hθ'
          (hθ.mono addPd_le) (fun z y hm hy => ?_)
        by_cases hyx : y = x
        · subst hyx
          rcases hy with hy | hy | hh
          · simp [hm] at hy
          · simp only [Function.update_self] at hy
            have hzr : z = r := hy.resolve_right fun e => by subst e; simp [hq] at hm
            subst hzr
            right
            refine ⟨rfl, Env.ovl_ovSet_mem (memPair_iff.2 hy) none, ?_⟩
            rw [hθP.ovl_self hr, hv]
          · simp only [HoldsP, addPd, Function.update_self, not_or] at hh
            obtain ⟨hE, hPd, hzr, hzq⟩ := hh
            left
            rw [Env.ovl_ovSet_not_mem (by simp [memPair, hzr, hzq]), hθ.ovl_nonPd hPd]
            exact ⟨rfl, fun _ => hE⟩
        · left
          rw [Env.ovl_ovSet_of_ne hyx]
          exact ⟨rfl, fun e => absurd e hyx⟩
    · rw [ite_eq_right hrp]
      by_cases hrq : r = q
      · rw [ite_eq_left hrq]
        subst hrq
        intro hpm v
        exact mbind_eq u h.2 (fun _ => memPair_of) (fun _ hz => memPair_iff.1 hz)
          (fun z hz hzr => by
            rcases hz with rfl | rfl
            · exact hpm
            · exact absurd rfl hzr) (Or.inr rfl) hr hA hθ hθP v
      · rw [ite_eq_right hrq]
        exact ih E _ _ _ _ _ h.2 hp.2
          (fun h' => by rcases h' with h' | h' | h' <;> contradiction) (allowed_reset hA x _)
          (hθ.reset x _ _ _ fun _ hz => memPair_iff.1 hz)
          (hθP.set x _ _ _ fun z hz => memPair_iff.1 hz)
  | sent x l p q c v dl s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrq : r = q
    · rw [ite_eq_left hrq]
      subst hrq
      refine RStmt.InvAt.trS_eq u s _ _ _ _ _ _ _ _ h (allowed_reset hA x _)
        (hθ.reset x _ (memOne r) _ fun _ hz => memOne_iff.1 hz) (hθ.mono addPd_le)
        (fun z y hm hy => ?_)
      by_cases hyx : y = x
      · subst hyx
        rcases hy with hy | hy | hh
        · simp [hm] at hy
        · simp only [Function.update_self] at hy
          subst hy
          rw [Env.ovl_ovSet_mem (memOne_iff.2 rfl), hθP.ovl_self hr]
          simp [envsSet, Env.set]
        · simp only [HoldsP, addPd, Function.update_self, not_or] at hh
          obtain ⟨hE, hPd, hzr⟩ := hh
          rw [Env.ovl_ovSet_not_mem (by simp [memOne, hzr]), hθ.ovl_nonPd hPd]
          simp [envsSet, Function.update_of_ne hzr]
      · rw [Env.ovl_ovSet_of_ne hyx]
        exact Env.ovl_congr_at (envsSet_of_ne E r z hyx v).symm z
    · rw [ite_eq_right hrq]
      exact ih E _ _ _ _ _ h hp.2 (fun h' => h'.elim hr hrq) (allowed_reset hA x _)
        (hθ.reset x _ (memOne q) _ fun _ hz => memOne_iff.1 hz)
        (hθP.set x _ _ _ fun z hz => memOne_iff.1 hz)
  | input x l h₀ s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrh : r = .host h₀
    · rw [ite_eq_left hrh]
      subst hrh
      exact fun v => mbind_eq u h.2 (fun _ => memOne_of) (fun _ hz => memOne_iff.1 hz)
        (fun z hz hzr => absurd hz hzr) rfl hr hA hθ hθP v
    · rw [ite_eq_right hrh]
      exact ih E _ _ _ _ _ h.2 hp (fun h' => h'.elim hr hrh) (allowed_reset hA x _)
        (hθ.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
        (hθP.set x _ _ _ fun z hz => memOne_iff.1 hz)
  | output x h₀ s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrh : r = .host h₀
    · rw [ite_eq_left hrh, hθP.ovl_self hr]
    · rw [ite_eq_right hrh]
      exact ih E _ _ _ _ _ h.2 hp (fun h' => h'.elim hr hrh) (fun y z hz => Or.inl (hA y z hz))
        hθ (hθP.mono fun _ h => Or.inl h)
  | relabel p x l k y s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrp : r = p
    · rw [ite_eq_left hrp]
      subst hrp
      exact ⟨by rw [hθP.ovl_self hr], h.2.1, fun v => mbind_eq u h.2.2.2 (fun _ => memOne_of)
        (fun _ hz => memOne_iff.1 hz) (fun z hz hzr => absurd hz hzr) rfl hr hA hθ hθP v⟩
    · rw [ite_eq_right hrp]
      exact ih E _ _ _ _ _ h.2.2.2 hp (fun h' => h'.elim hr hrp) (allowed_reset hA x _)
        (hθ.reset x _ _ _ fun _ hz => memOne_iff.1 hz)
        (hθP.set x _ _ _ fun z hz => memOne_iff.1 hz)
  | ite p x lam s₁ s₂ s ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    rw [AsyncStepOK]
    by_cases hrp : r = p
    · rw [ite_eq_left hrp, hθP.ovl_self hr]
    rw [ite_eq_right hrp]
    by_cases hrt : r ∈ selTargets p s₁ s₂
    · rw [ite_eq_left hrt]; trivial
    rw [ite_eq_right hrt]
    refine ih E _ _ _ _ _ h.2.2.2 hp.2.2.2 (fun h' => ?_)
      (fun y z hz => Or.inl (hA y z hz)) hθ
      (hθP.mono fun _ h => Or.inl h)
    rcases h' with h' | h' | h' | h'
    · exact hr h'
    · exact hrp h'
    · exact hrt ((mem_selTargets p r s₁ s₂).2 ⟨Or.inl h', hrp⟩)
    · exact hrt ((mem_selTargets p r s₁ s₂).2 ⟨Or.inr h', hrp⟩)
  | blk p x b lam alt un dv sv body s ihb ih =>
    intro E A F Pd P θ h hp hr hA hθ hθP
    obtain ⟨hP0, -, -, hdv, hsome, hb, hs⟩ := h
    rw [AsyncStepOK]
    by_cases hd : r ∈ dv
    · rw [ite_eq_left hd]; exact hdv r hd
    rw [ite_eq_right hd]
    by_cases hu : r ∈ un
    · rw [ite_eq_left hu]; trivial
    rw [ite_eq_right hu]
    by_cases hbd : r ∈ body.parties
    · rw [ite_eq_left hbd]
      exact ⟨hsome r hbd hu hd hrm, ihb E A F Pd P θ hb hp.1 hr hA hθ hθP⟩
    rw [ite_eq_right hbd]
    refine ih _ A F Pd _ θ hs hp.2 (fun h' => ?_) (fun y z hz => Or.inl (hA y z hz)) hθ
      (hθP.mono fun _ h => Or.inl h)
    rcases h' with h' | h' | h' | h'
    · exact hr h'
    · exact hu h'
    · exact hd h'
    · exact hbd h'

/-- **The invariant gives the conditions of the step lemma** for every honest party. -/
theorem ConcInv.stepOK {c : ConcSt LL H K C} (h : ConcInv mal lab c)
    (hp : c.conf.term.PubOK lab) (u : LL.Val) (r : Party H K)
    (hr : mal r = false) :
    AsyncStepOK mal u lab r c.conf.term c.conf.envs (fun _ => none) :=
  RStmt.InvAt.stepOK u hr _ _ _ _ _ _ _ h hp id (fun _ _ h => h) (fun _ _ _ _ h => by simp at h)
    (OvlP.empty _)

end Design

/-! ### The realization -/

/-- **Async to original with malicious parties** (Acay et al., Lemma "async-to-original",
§VII). When the adversary supplies no value, every malicious host is a malicious party and
every malicious party is corrupt, the concurrent choreography of a choreography `s` satisfying
the source condition `CStmt.Src lab` and `CStmt.PubOK lab`, its free variables being those of
`ρ`, realizes the simulator `asyncSim` over the real choreography of `s` with the malicious
parties `mal` at distance `0`. The simulator `asyncSim` reads the honest inputs;
`conc_realizesSim_realP` (`SecureSynthesis/CoreSimulator.lean`) states the link, under
further hypotheses, behind the opaque `asyncSimP`. -/
theorem conc_realizes_real_mal [DecidableEq H] [DecidableEq K] (w : PartyCorruption H K)
    (corrupt malicious : H → Bool) (pc : Party H K → Bool) (untr : Label H → Bool)
    (mal : Party H K → Bool) (u : LL.Val) (lab : Var → Label H) (sl : Party H K → Label H)
    (s : CStmt LL H K C) (ρ : Env LL) (hset : ∀ ov k p x l, w.setsAt untr ov k p x l = false)
    (hmalH : ∀ h, malicious h = true → mal (.host h) = true)
    (hmc : ∀ z, mal z = true → pc z = true) (hs : s.Src lab fun y => ρ y ≠ none)
    (hp : s.PubOK lab) :
    CatCrypt.Crypto.UCTransparent.Realizes
      (choreoConcSysWith w corrupt malicious pc untr mal s ρ)
      ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)) (fun _ _ => 0) :=
  conc_realizes_real_of_inv w corrupt malicious pc untr mal u lab sl s ρ hset hmalH hmc
    (fun c => ConcInv mal lab c ∧ c.conf.term.PubOK lab) hs.noFreeOut
    ⟨ConcInv.ofC hs, RStmt.PubOK_ofC lab s _ hp⟩
    (fun _ e hc => ⟨ConcInv.pres w corrupt malicious pc untr
      (fun ov k p x l _ => hset ov k p x l) (fun _ _ => by
        simp [CConf.step, CConf.stepWith, stepWith_some_none w corrupt pc untr _ (hset _)])
      hc.1 e,
      PubOK_concStep lab w corrupt malicious pc untr mal hc.2 e⟩)
    (fun _ r hc hr => ConcInv.stepOK hc.1 hc.2 u r hr)

/-- **Async to original** (Acay et al., Lemma "async-to-original", §VII). When the adversary
supplies no value and no host is malicious, the concurrent choreography of a choreography `s`
satisfying the source condition `CStmt.Src lab` and `CStmt.PubOK lab` (the labels of the reads
of messages to corrupt parties), its free variables being those of `ρ`,
realizes the simulator `asyncSim` over the real choreography of `s` without malicious parties
at distance `0`; the labels `lab` include those of `choreoRealSys`,
`lab x = (s.varLab x).getD Label.bot`. The simulator `asyncSim` reads the honest inputs;
`conc_realizesSim_realP` (`SecureSynthesis/CoreSimulator.lean`) states the link, under
further hypotheses, behind the opaque `asyncSimP`. -/
theorem conc_realizes_real [DecidableEq H] [DecidableEq K] (w : PartyCorruption H K)
    (corrupt malicious : H → Bool) (pc : Party H K → Bool) (untr : Label H → Bool)
    (u : LL.Val) (lab : Var → Label H) (sl : Party H K → Label H) (s : CStmt LL H K C)
    (ρ : Env LL) (hset : ∀ ov k p x l, w.setsAt untr ov k p x l = false)
    (hmalH : ∀ h, malicious h = false) (hs : s.Src lab fun y => ρ y ≠ none)
    (hp : s.PubOK lab) :
    CatCrypt.Crypto.UCTransparent.Realizes
      (choreoConcSysWith w corrupt malicious pc untr (fun _ => false) s ρ)
      ((asyncSim w corrupt malicious pc untr (fun _ => false) s ρ).withSub
        (choreoRealSysWith (fun _ => false) u w corrupt pc lab sl s ρ)) (fun _ _ => 0) :=
  conc_realizes_real_mal w corrupt malicious pc untr (fun _ => false) u lab sl s ρ hset
    (fun h hm => by simp [hmalH h] at hm) (fun _ h => by simp at h) hs hp

end CatCrypt.SecureSynthesis
