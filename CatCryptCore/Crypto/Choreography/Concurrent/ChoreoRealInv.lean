/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoReal2

/-!
# The static condition of the asynchronous link

A static condition `CStmt.Src` on a choreography, from which the invariant of the concurrent
choreography (`ChoreoRealInvMal`) starts, and the condition `RStmt.PubOK` on the labels of
messages and the targets of selections, preserved by every event of the concurrent
choreography.

The condition tracks, along the program, the parties allowed to read each variable. A
variable is defined once, by a binding (`letAt`, `input`, `relabel`) that allows its binder
only; a communication of `x` from `p` to `q` needs `p` allowed and allows `p` and `q`; a read
by `r` needs `r` allowed; before any binding of a variable, the parties that hold it are
allowed. Allowed sets are local to branches.

## Main definitions

* `CStmt.defs`: the variables a choreography defines.
* `ReadOKH`: a read allowed by the allowed sets or by holding.
* `CStmt.SrcAt`, `CStmt.Src`: the static condition.
* `pubOKB`, `srcAtB`: Boolean checks of `CStmt.PubOK` and `CStmt.SrcAt` (the latter with
  every variable fresh and no initial holders).
* `HoldsP`: holding a variable without awaiting a message of it.
* `OvlP`: the members of the entries of an overlay are named by the statements passed.
* `CStmt.PubOK`, `RStmt.PubOK`: every communication of `x` has the label `lab x`, every
  conditional has a party to select.

## Main results

* `CStmt.Src.trC_eq`: the static condition gives the erasure of the initial state.
* `PubOK_concStep`: every event of the concurrent choreography preserves `RStmt.PubOK`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type}

/-! ### Defined variables -/

/-- The variables a choreography defines (`letAt`, `input`, `relabel`), in both branches of a
conditional. -/
def CStmt.defs : CStmt LL H K C → List Var
  | .skip => []
  | .letAt _ x _ _ s => x :: s.defs
  | .comm _ _ _ _ _ s => s.defs
  | .input x _ _ s => x :: s.defs
  | .output _ _ s => s.defs
  | .relabel _ x _ _ _ s => x :: s.defs
  | .ite _ _ s₁ s₂ s => s₁.defs ++ s₂.defs ++ s.defs

/-! ### Allowed reads -/

/-- The read of `y` by `z` is allowed: `z` is in the allowed set `A y`, or no pending binding
of `y` precedes (`F y = false`) and `z` holds `y` (`Hold`). -/
def ReadOKH (Hold : Party H K → Var → Prop) (A : Var → Party H K → Prop) (F : Var → Bool)
    (z : Party H K) (y : Var) : Prop :=
  A y z ∨ (F y = false ∧ Hold z y)

/-- Resetting the allowed set of `x` to `S` and marking `x` pending on both sides preserves the
implication between the allowed reads of `z`. -/
theorem readOK_reset {Hold₁ Hold₂ : Party H K → Var → Prop} {A₁ A₂ : Var → Party H K → Prop}
    {F₁ F₂ : Var → Bool} {z : Party H K} (x : Var) (S : Party H K → Prop)
    (h : ∀ y, ReadOKH Hold₁ A₁ F₁ z y → ReadOKH Hold₂ A₂ F₂ z y) :
    ∀ y, ReadOKH Hold₁ (Function.update A₁ x S) (Function.update F₁ x true) z y →
      ReadOKH Hold₂ (Function.update A₂ x S) (Function.update F₂ x true) z y := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simpa [ReadOKH] using hy
  · simpa [ReadOKH, Function.update_of_ne hyx] using h y (by
      simpa [ReadOKH, Function.update_of_ne hyx] using hy)

/-- Marking `x` pending on both flag functions preserves the implication between their false
values. -/
theorem update_true_false {F₁ F₂ : Var → Bool} (x : Var)
    (h : ∀ y, F₁ y = false → F₂ y = false) :
    ∀ y, Function.update F₁ x true y = false → Function.update F₂ x true y = false := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp at hy
  · simpa [Function.update_of_ne hyx] using h y (by simpa [Function.update_of_ne hyx] using hy)

/-! ### The static condition -/

/-- The static condition along a choreography, with the allowed sets `A`, the pending flags
`F`, the variables that may be defined `Fresh` and the holders `Hold`: every read is allowed,
a definition binds a fresh variable without a pending binding, a relabelling of `x` has the
label `lab x`, and a binding resets the allowed set of its variable to its binders. -/
def CStmt.SrcAt (lab : Var → Label H) (Fresh : Var → Prop) (Hold : Party H K → Var → Prop) :
    CStmt LL H K C → (Var → Party H K → Prop) → (Var → Bool) → Prop
  | .skip, _, _ => True
  | .letAt p x _ e s, A, F =>
      (∀ y ∈ e.vars, ReadOKH Hold A F p y) ∧ F x = false ∧ Fresh x ∧
        CStmt.SrcAt lab Fresh Hold s (Function.update A x (· = p)) (Function.update F x true)
  | .comm x _ p q _ s, A, F =>
      ReadOKH Hold A F p x ∧
        CStmt.SrcAt lab Fresh Hold s (Function.update A x fun z => z = p ∨ z = q)
          (Function.update F x true)
  | .input x _ h s, A, F =>
      F x = false ∧ Fresh x ∧
        CStmt.SrcAt lab Fresh Hold s (Function.update A x (· = .host h))
          (Function.update F x true)
  | .output x h s, A, F => ReadOKH Hold A F (.host h) x ∧ CStmt.SrcAt lab Fresh Hold s A F
  | .relabel p x l _ y s, A, F =>
      ReadOKH Hold A F p y ∧ l = lab x ∧ F x = false ∧ Fresh x ∧
        CStmt.SrcAt lab Fresh Hold s (Function.update A x (· = p)) (Function.update F x true)
  | .ite p x s₁ s₂ s, A, F =>
      ReadOKH Hold A F p x ∧ CStmt.SrcAt lab Fresh Hold s₁ A F ∧
        CStmt.SrcAt lab Fresh Hold s₂ A F ∧ CStmt.SrcAt lab Fresh Hold s A F

/-- **Source condition.** In the choreography `s`, whose free variables `Γ` every party holds
initially: each variable is defined once, and not in `Γ`; a communication of `x` from `p`
needs `p` allowed to read `x`; a read of `x` by `r` needs `r` allowed; a definition at `d`
allows `d`, a communication from `p` to `q` allows `p` and `q`, and before any binding the
parties holding `x` are allowed; the allowed sets of a branch are local to it; a relabelling
of `x` has the label `lab x`. -/
def CStmt.Src (lab : Var → Label H) (Γ : Var → Prop) (s : CStmt LL H K C) : Prop :=
  s.SrcAt lab (fun x => ¬ Γ x) (fun _ y => Γ y) (fun _ _ => False) (fun _ => false) ∧
    s.defs.Nodup

/-- The static condition of a choreography is preserved by new allowed sets, flags, freshness and
holders that keep the allowed reads of its parties, the false flags and the fresh variables it
defines. -/
theorem CStmt.SrcAt.mono {lab : Var → Label H} {Fresh₁ Fresh₂ : Var → Prop}
    {Hold₁ Hold₂ : Party H K → Var → Prop} (s : CStmt LL H K C) :
    ∀ (A₁ A₂ : Var → Party H K → Prop) (F₁ F₂ : Var → Bool),
      s.SrcAt lab Fresh₁ Hold₁ A₁ F₁ →
      (∀ z ∈ s.parties, ∀ y, ReadOKH Hold₁ A₁ F₁ z y → ReadOKH Hold₂ A₂ F₂ z y) →
      (∀ y, F₁ y = false → F₂ y = false) → (∀ y ∈ s.defs, Fresh₁ y → Fresh₂ y) →
      s.SrcAt lab Fresh₂ Hold₂ A₂ F₂ := by
  induction s with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro A₁ A₂ F₁ F₂ h hR hF hD
    simp only [CStmt.SrcAt, CStmt.parties, CStmt.defs, List.mem_cons] at h hR hD ⊢
    exact ⟨fun y hy => hR p (Or.inl rfl) y (h.1 y hy), hF x h.2.1, hD x (Or.inl rfl) h.2.2.1,
      ih _ _ _ _ h.2.2.2 (fun z hz => readOK_reset x _ (hR z (Or.inr hz)))
        (update_true_false x hF) (fun y hy => hD y (Or.inr hy))⟩
  | comm x l p q c s ih =>
    intro A₁ A₂ F₁ F₂ h hR hF hD
    simp only [CStmt.SrcAt, CStmt.parties, CStmt.defs, List.mem_cons] at h hR hD ⊢
    exact ⟨hR p (Or.inl rfl) x h.1,
      ih _ _ _ _ h.2 (fun z hz => readOK_reset x _ (hR z (Or.inr (Or.inr hz))))
        (update_true_false x hF) hD⟩
  | input x l h₀ s ih =>
    intro A₁ A₂ F₁ F₂ h hR hF hD
    simp only [CStmt.SrcAt, CStmt.parties, CStmt.defs, List.mem_cons] at h hR hD ⊢
    exact ⟨hF x h.1, hD x (Or.inl rfl) h.2.1,
      ih _ _ _ _ h.2.2 (fun z hz => readOK_reset x _ (hR z (Or.inr hz)))
        (update_true_false x hF) (fun y hy => hD y (Or.inr hy))⟩
  | output x h₀ s ih =>
    intro A₁ A₂ F₁ F₂ h hR hF hD
    simp only [CStmt.SrcAt, CStmt.parties, CStmt.defs, List.mem_cons] at h hR hD ⊢
    exact ⟨hR _ (Or.inl rfl) x h.1, ih _ _ _ _ h.2 (fun z hz => hR z (Or.inr hz)) hF hD⟩
  | relabel p x l k y s ih =>
    intro A₁ A₂ F₁ F₂ h hR hF hD
    simp only [CStmt.SrcAt, CStmt.parties, CStmt.defs, List.mem_cons] at h hR hD ⊢
    exact ⟨hR p (Or.inl rfl) y h.1, h.2.1, hF x h.2.2.1, hD x (Or.inl rfl) h.2.2.2.1,
      ih _ _ _ _ h.2.2.2.2 (fun z hz => readOK_reset x _ (hR z (Or.inr hz)))
        (update_true_false x hF) (fun y hy => hD y (Or.inr hy))⟩
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro A₁ A₂ F₁ F₂ h hR hF hD
    simp only [CStmt.SrcAt, CStmt.parties, CStmt.defs, List.mem_cons, List.mem_append]
      at h hR hD ⊢
    exact ⟨hR p (Or.inl (Or.inl (Or.inl rfl))) x h.1,
      ih₁ _ _ _ _ h.2.1 (fun z hz => hR z (Or.inl (Or.inl (Or.inr hz)))) hF
        (fun y hy => hD y (Or.inl (Or.inl hy))),
      ih₂ _ _ _ _ h.2.2.1 (fun z hz => hR z (Or.inl (Or.inr hz))) hF
        (fun y hy => hD y (Or.inl (Or.inr hy))),
      ih _ _ _ _ h.2.2.2 (fun z hz => hR z (Or.inr hz)) hF
        (fun y hy => hD y (Or.inr hy))⟩

/-- The reads allowed by the static condition are those allowed by `Rd`, when `Rd` contains
the allowed sets and every variable without a pending binding. -/
theorem CStmt.SrcAt.noFreeOut {lab : Var → Label H} {Fresh : Var → Prop}
    {Hold : Party H K → Var → Prop} (s : CStmt LL H K C) :
    ∀ (A : Var → Party H K → Prop) (F : Var → Bool) (Rd : Var → Party H K → Prop),
      s.SrcAt lab Fresh Hold A F → (∀ y z, A y z ∨ F y = false → Rd y z) → s.NoFreeOut Rd := by
  have hr : ∀ (A : Var → Party H K → Prop) (F : Var → Bool) (Rd : Var → Party H K → Prop)
      (z : Party H K) (y : Var), (∀ y z, A y z ∨ F y = false → Rd y z) →
      ReadOKH Hold A F z y → Rd y z :=
    fun A F Rd z y hRd h => hRd y z (h.imp_right And.left)
  have hu : ∀ (A : Var → Party H K → Prop) (F : Var → Bool) (Rd : Var → Party H K → Prop)
      (x : Var) (S : Party H K → Prop), (∀ y z, A y z ∨ F y = false → Rd y z) →
      ∀ y z, Function.update A x S y z ∨ Function.update F x true y = false →
        Function.update Rd x S y z := by
    intro A F Rd x S hRd y z h
    by_cases hyx : y = x
    · subst hyx; simpa using h
    · simp only [Function.update_of_ne hyx] at h ⊢; exact hRd y z h
  induction s with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro A F Rd h hRd
    exact ⟨fun y hy => hr A F Rd p y hRd (h.1 y hy), ih _ _ _ h.2.2.2 (hu A F Rd x _ hRd)⟩
  | comm x l p q c s ih =>
    intro A F Rd h hRd
    exact ⟨hr A F Rd p x hRd h.1, ih _ _ _ h.2 (hu A F Rd x _ hRd)⟩
  | input x l h₀ s ih =>
    intro A F Rd h hRd
    exact ih _ _ _ h.2.2 (hu A F Rd x _ hRd)
  | output x h₀ s ih =>
    intro A F Rd h hRd
    exact ⟨hr A F Rd _ x hRd h.1, ih _ _ _ h.2 hRd⟩
  | relabel p x l k y s ih =>
    intro A F Rd h hRd
    exact ⟨hr A F Rd p y hRd h.1, ih _ _ _ h.2.2.2.2 (hu A F Rd x _ hRd)⟩
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro A F Rd h hRd
    exact ⟨hr A F Rd p x hRd h.1, ih₁ _ _ _ h.2.1 hRd, ih₂ _ _ _ h.2.2.1 hRd,
      ih _ _ _ h.2.2.2 hRd⟩

/-- The source condition allows every read of a choreography by the members of the innermost
binding of the variable read. -/
theorem CStmt.Src.noFreeOut {lab : Var → Label H} {Γ : Var → Prop} {s : CStmt LL H K C}
    (hs : s.Src lab Γ) : s.NoFreeOut fun _ _ => True :=
  CStmt.SrcAt.noFreeOut s _ _ _ hs.1 fun _ _ _ => trivial

/-- **The initial erasure.** For a choreography satisfying the source condition, the erasure of
the real choreography is that of `trCS` from the empty overlay. -/
theorem CStmt.Src.trC_eq [DecidableEq H] [DecidableEq K] {lab : Var → Label H}
    {Γ : Var → Prop} {s : CStmt LL H K C} (hs : s.Src lab Γ) (ρ : Env LL) :
    trC s (fun _ => ρ) = trCS s (fun _ => ρ) (fun _ => none) :=
  trC_eq_trCS s _ _ _ (fun _ _ => True) (fun p y _ => by simp [Env.ovl]) hs.noFreeOut

/-! ### Holders and overlays -/

/-- The party `z` holds `y` in the environments `E` and awaits no message of `y` (`Pd`). -/
def HoldsP (E : Party H K → Env LL) (Pd : Var → Party H K → Prop) (z : Party H K) (y : Var) :
    Prop :=
  E z y ≠ none ∧ ¬ Pd y z

/-- An element of both halves of a duplicate-free concatenation gives a contradiction. -/
theorem nodup_append_disj {α : Type} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) {a : α}
    (h₁ : a ∈ l₁) (h₂ : a ∈ l₂) : False := by
  grind only [= List.nodup_append]

/-- The member set `memOne p` contains `p`. -/
theorem memOne_of [DecidableEq H] [DecidableEq K] {p z : Party H K} (h : z = p) :
    memOne p z = true := by
  simp [memOne, h]

/-- The member set `memPair p q` contains `p` and `q`. -/
theorem memPair_of [DecidableEq H] [DecidableEq K] {p q z : Party H K} (h : z = p ∨ z = q) :
    memPair p q z = true := by
  simpa [memPair] using h

/-- The members of an entry of the overlay `θ` are named by the statements passed (`P`). -/
def OvlP (P : Party H K → Prop) (θ : Ovl LL H K) : Prop :=
  ∀ y o M z, θ y = some (o, M) → M z = true → P z

/-- The members of every entry of the empty overlay lie in any given set of parties. -/
theorem OvlP.empty (P : Party H K → Prop) : OvlP (LL := LL) P (fun _ => none) := by
  intro y o M z h; simp at h

/-- Setting `x` in an overlay for members of `Q` extends the covering parties by `Q`. -/
theorem OvlP.set {P : Party H K → Prop} {θ : Ovl LL H K} (h : OvlP P θ) (x : Var)
    (o : Option LL.Val) (M : Party H K → Bool) (Q : Party H K → Prop)
    (hM : ∀ z, M z = true → Q z) : OvlP (fun z => P z ∨ Q z) (ovSet θ x o M) := by
  intro y o' M' z hy hz
  by_cases hyx : y = x
  · subst hyx
    rw [ovSet_self] at hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨-, rfl⟩ := hy
    exact Or.inr (hM z hz)
  · rw [ovSet_of_ne hyx] at hy
    exact Or.inl (h y o' M' z hy hz)

/-- An overlay covered by a set of parties is covered by any larger set. -/
theorem OvlP.mono {P₁ P₂ : Party H K → Prop} {θ : Ovl LL H K} (h : OvlP P₁ θ)
    (hP : ∀ z, P₁ z → P₂ z) : OvlP P₂ θ :=
  fun y o M z hy hz => hP z (h y o M z hy hz)

/-- A party not named by the statements passed sees its own environment. -/
theorem OvlP.ovl_self {P : Party H K → Prop} {θ : Ovl LL H K} (h : OvlP P θ) {r : Party H K}
    (hr : ¬ P r) (ρ : Env LL) : ρ.ovl θ r = ρ :=
  Env.ovl_eq_self fun y o M hy => by
    cases hM : M r
    · rfl
    · exact absurd (h y o M r hy hM) hr

/-- Environments that agree at `y` give the same value of `y` under an overlay. -/
theorem Env.ovl_congr_at {ρ ρ' : Env LL} {θ : Ovl LL H K} {y : Var} (h : ρ y = ρ' y)
    (r : Party H K) : ρ.ovl θ r y = ρ'.ovl θ r y := by
  unfold Env.ovl; rw [h]

/-- Binding `x` at a party `r` does not change the value of a variable other than `x` at any
party. -/
theorem envsSet_of_ne [DecidableEq H] [DecidableEq K] (E : Party H K → Env LL)
    (r z : Party H K) {x y : Var} (hy : y ≠ x) (v : LL.Val) : envsSet E r x v z y = E z y := by
  by_cases hz : z = r
  · subst hz; simp [envsSet, Env.set, hy]
  · simp [envsSet, Function.update_of_ne hz]

/-- If every allowed member lies in `P`, then after the allowed set of `x` is reset to `S` every
allowed member lies in `P` or `S`. -/
theorem allowed_reset {A : Var → Party H K → Prop} {P : Party H K → Prop}
    (h : ∀ y z, A y z → P z) (x : Var) (S : Party H K → Prop) :
    ∀ y z, Function.update A x S y z → P z ∨ S z := by
  intro y z hz
  by_cases hyx : y = x
  · subst hyx; simp only [Function.update_self] at hz; exact Or.inr hz
  · simp only [Function.update_of_ne hyx] at hz; exact Or.inl (h y z hz)

/-! ### Labels of messages and targets of selections -/

/-! ### Boolean checks -/

section Checks

variable [DecidableEq H] [DecidableEq K]

/-- Boolean check of `CStmt.PubOK`. -/
def pubOKB (lab : Var → Label H) : CStmt LL H K C → Bool
  | .skip => true
  | .letAt _ _ _ _ s => pubOKB lab s
  | .comm x l _ _ _ s => l == lab x && pubOKB lab s
  | .input _ _ _ s => pubOKB lab s
  | .output _ _ s => pubOKB lab s
  | .relabel _ _ _ _ _ s => pubOKB lab s
  | .ite p _ s₁ s₂ s => decide (selTargets p s₁ s₂ ≠ []) && pubOKB lab s₁ && pubOKB lab s₂ &&
      pubOKB lab s

/-- Boolean check of `CStmt.SrcAt`, with the allowed parties of each variable listed by `Al`,
every variable fresh and no initial holders; the allowed parties and the defined variables of a
branch are local to it. -/
def srcAtB (lab : Var → Label H) :
    CStmt LL H K C → (Var → List (Party H K)) → (Var → Bool) → Bool
  | .skip, _, _ => true
  | .letAt p x _ e s, Al, F =>
      e.vars.all (fun y => decide (p ∈ Al y)) && !F x &&
        srcAtB lab s (Function.update Al x [p]) (Function.update F x true)
  | .comm x _ p q _ s, Al, F =>
      decide (p ∈ Al x) && srcAtB lab s (Function.update Al x [p, q]) (Function.update F x true)
  | .input x _ h s, Al, F =>
      !F x && srcAtB lab s (Function.update Al x [.host h]) (Function.update F x true)
  | .output x h s, Al, F => decide (.host h ∈ Al x) && srcAtB lab s Al F
  | .relabel p x l _ y s, Al, F =>
      decide (p ∈ Al y) && l == lab x && !F x &&
        srcAtB lab s (Function.update Al x [p]) (Function.update F x true)
  | .ite p x s₁ s₂ s, Al, F =>
      decide (p ∈ Al x) && srcAtB lab s₁ Al F && srcAtB lab s₂ Al F && srcAtB lab s Al F

omit [DecidableEq H] [DecidableEq K] in
/-- Updating a list of allowed parties and an allowed predicate at the same variable, with a
list whose members satisfy the predicate, keeps every listed party allowed. -/
theorem update_allowed {Al : Var → List (Party H K)} {A : Var → Party H K → Prop}
    (hA : ∀ y z, z ∈ Al y → A y z) (x : Var) (ps : List (Party H K))
    (S : Party H K → Prop) (hS : ∀ z ∈ ps, S z) :
    ∀ y z, z ∈ Function.update Al x ps y → Function.update A x S y z := by
  intro y z hz
  by_cases hy : y = x
  · subst hy
    simp only [Function.update_self] at hz ⊢
    exact hS z hz
  · simp only [Function.update_of_ne hy] at hz ⊢
    exact hA y z hz

/-- `srcAtB` is sound for `CStmt.SrcAt` when every variable is fresh, at every allowed
predicate that holds of the listed parties. -/
theorem srcAt_of_srcAtB (lab : Var → Label H) {Fresh : Var → Prop}
    {Hold : Party H K → Var → Prop} (hF : ∀ x, Fresh x) (s : CStmt LL H K C) :
    ∀ (Al : Var → List (Party H K)) (F : Var → Bool) (A : Var → Party H K → Prop),
      (∀ y z, z ∈ Al y → A y z) → srcAtB lab s Al F = true →
      s.SrcAt lab Fresh Hold A F := by
  induction s with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro Al F A hA h
    simp only [srcAtB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨hv, hFx⟩, hs⟩ := h
    exact ⟨fun y hy => Or.inl (hA y p (hv y hy)), hFx, hF x,
      ih _ _ _ (update_allowed hA x [p] (· = p) (by simp)) hs⟩
  | comm x l p q c s ih =>
    intro Al F A hA h
    simp only [srcAtB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Or.inl (hA x p h.1),
      ih _ _ _ (update_allowed hA x [p, q] (fun z => z = p ∨ z = q) (by simp)) h.2⟩
  | input x l h s ih =>
    intro Al F A hA hc
    simp only [srcAtB, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hc.1, hF x, ih _ _ _ (update_allowed hA x [.host h] (· = .host h) (by simp)) hc.2⟩
  | output x h s ih =>
    intro Al F A hA hc
    simp only [srcAtB, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨Or.inl (hA x _ hc.1), ih _ _ _ hA hc.2⟩
  | relabel p x l k y s ih =>
    intro Al F A hA h
    simp only [srcAtB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hy, hl⟩, hFx⟩, hs⟩ := h
    exact ⟨Or.inl (hA y p hy), hl, hFx, hF x,
      ih _ _ _ (update_allowed hA x [p] (· = p) (by simp)) hs⟩
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro Al F A hA h
    simp only [srcAtB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Or.inl (hA x p h.1.1.1), ih₁ _ _ _ hA h.1.1.2, ih₂ _ _ _ hA h.1.2, ih _ _ _ hA h.2⟩

end Checks

section PubOK

variable [DecidableEq H] [DecidableEq K] (lab : Var → Label H)

/-- Every communication of `x` has the label `lab x`, and every conditional has a party to
select. -/
def CStmt.PubOK : CStmt LL H K C → Prop
  | .skip => True
  | .letAt _ _ _ _ s => s.PubOK
  | .comm x l _ _ _ s => l = lab x ∧ s.PubOK
  | .input _ _ _ s => s.PubOK
  | .output _ _ s => s.PubOK
  | .relabel _ _ _ _ _ s => s.PubOK
  | .ite p _ s₁ s₂ s => selTargets p s₁ s₂ ≠ [] ∧ s₁.PubOK ∧ s₂.PubOK ∧ s.PubOK

/-- `CStmt.PubOK` on residuals: also every message in flight has the label of its variable. -/
def RStmt.PubOK : RStmt LL H K C → Prop
  | .skip => True
  | .letAt _ _ _ _ s => s.PubOK
  | .comm x l _ _ _ s => l = lab x ∧ s.PubOK
  | .sent x l _ _ _ _ _ s => l = lab x ∧ s.PubOK
  | .input _ _ _ s => s.PubOK
  | .output _ _ s => s.PubOK
  | .relabel _ _ _ _ _ s => s.PubOK
  | .ite p _ _ s₁ s₂ s => selTargets p s₁ s₂ ≠ [] ∧ s₁.PubOK lab ∧ s₂.PubOK lab ∧ s.PubOK
  | .blk _ _ _ _ _ _ _ _ body s => body.PubOK ∧ s.PubOK

/-- The run-time statement built from a choreography satisfying `PubOK` satisfies `PubOK`. -/
theorem RStmt.PubOK_ofC (s : CStmt LL H K C) (lam : Var → Label H) (h : s.PubOK lab) :
    (RStmt.ofC s lam).PubOK lab := by
  induction s generalizing lam <;> simp_all [RStmt.ofC, RStmt.PubOK, CStmt.PubOK]

omit lab in
/-- `pubOKB` is sound for `CStmt.PubOK`. -/
theorem pubOK_of_pubOKB (lab : Var → Label H) (s : CStmt LL H K C) (h : pubOKB lab s = true) :
    s.PubOK lab := by
  induction s <;> simp_all [pubOKB, CStmt.PubOK]

/-- A step of a party preserves `RStmt.PubOK`, the malicious parties being `mal`. -/
theorem RStmt.PubOK.stepWith (w : PartyCorruption H K) (corrupt : H → Bool)
    (pc : Party H K → Bool) (untr : Label H → Bool) (ov : Var → Bool) {mal : Party H K → Bool}
    {cc : Bool} {r : Party H K} {a : Option LL.Val} {t : RStmt LL H K C} {ρ : Env LL}
    {q : List LL.Val} {aq : Party H K → List (DMsg LL H K)} {y : RRes LL H K C}
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y)
    (ht : t.PubOK lab) : y.1.PubOK lab := by
  induction t generalizing ρ q aq y with
  | skip => simp [RStmt.stepWith] at h
  | blk p x b lam alt un dv sv body s ihb ihs =>
    simp only [RStmt.stepWith, noAns] at h
    split_ifs at h <;> (repeat' split at h) <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq] at h
    all_goals first
      | (subst h; exact ht)
      | (obtain ⟨z, hz, rfl⟩ := h; exact ⟨ihb hz ht.1, ht.2⟩)
      | (obtain ⟨z, hz, rfl⟩ := h; exact ⟨ht.1, ihs hz ht.2⟩)
  | letAt _ _ _ _ s ih => ?_
  | comm _ _ _ _ _ s ih => ?_
  | sent _ _ _ _ _ _ _ s ih => ?_
  | input _ _ _ s ih => ?_
  | output _ _ s ih => ?_
  | relabel _ _ _ _ _ s ih => ?_
  | ite _ _ _ _ _ s ih => ?_
  all_goals
    simp only [RStmt.stepWith, delayR, noAns, bindAns] at h
    split_ifs at h <;> (repeat' split at h) <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq, false_and,
        exists_false] at h
  all_goals simp only [RStmt.PubOK] at ht
  all_goals first
    | (obtain ⟨z, hz, rfl⟩ := h; simp only [RStmt.PubOK]; exact ih hz ht)
    | (obtain ⟨z, hz, rfl⟩ := h; simp only [RStmt.PubOK]; exact ⟨ht.1, ih hz ht.2⟩)
    | (obtain ⟨z, hz, rfl⟩ := h; simp only [RStmt.PubOK]
       exact ⟨ht.1, ht.2.1, ht.2.2.1, ih hz ht.2.2.2⟩)
    | (obtain ⟨z, -, rfl⟩ := h; exact ht)
    | (obtain ⟨z, -, rfl⟩ := h; exact ht.2)
    | (subst h
       refine ⟨RStmt.PubOK_ofC lab _ _ ?_, ht.2.2.2⟩
       first | exact ht.2.1 | exact ht.2.2.1)

/-- A delivery preserves `RStmt.PubOK`. -/
theorem RStmt.PubOK.deliverTo {a b : Party H K} {t t' : RStmt LL H K C} {m : CMsg LL H}
    (h : t.deliverTo a b = some (t', m)) (ht : t.PubOK lab) : t'.PubOK lab := by
  induction t generalizing t' m with
  | skip => simp [RStmt.deliverTo] at h
  | sent x l p q c v dl s ih =>
    simp only [RStmt.deliverTo] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ht
    · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      exact ⟨ht.1, ih hz ht.2⟩
  | blk p x bb lam alt un dv sv body s ihb ih =>
    simp only [RStmt.deliverTo] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ht
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨ihb ‹_› ht.1, ht.2⟩
      · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        exact ⟨ht.1, ih hz ht.2⟩
  | letAt _ _ _ _ s ih | comm _ _ _ _ _ s ih | input _ _ _ s ih | output _ _ s ih
  | relabel _ _ _ _ _ s ih | ite _ _ _ _ _ s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    simp only [RStmt.PubOK] at ht ⊢
    first
      | exact ih hz ht
      | exact ⟨ht.1, ih hz ht.2⟩
      | exact ⟨ht.1, ht.2.1, ht.2.2.1, ih hz ht.2.2.2⟩

/-- Every event of the concurrent choreography with the malicious parties `mal` preserves
`RStmt.PubOK`. -/
theorem PubOK_concStep (w : PartyCorruption H K) (corrupt malicious : H → Bool)
    (pc : Party H K → Bool) (untr : Label H → Bool) (mal : Party H K → Bool)
    {c : ConcSt LL H K C} (h : c.conf.term.PubOK lab) (e : ConcEv LL H K) :
    (concStep w corrupt malicious pc untr mal c e).1.conf.term.PubOK lab := by
  have hst : ∀ (r : Party H K) (a : Option LL.Val) (c' : CConf LL H K C)
      (o : List (ConcOut LL H K C)),
      CConf.step w corrupt pc untr c.ov mal r a c.conf = some (c', o) → c'.term.PubOK lab := by
    intro r a c' o hc
    simp only [CConf.step, CConf.stepWith] at hc
    split_ifs at hc
    obtain ⟨y, hy, hc⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    exact RStmt.PubOK.stepWith lab w corrupt pc untr c.ov hy h
  cases e with
  | step p =>
    simp only [concStep]
    split
    · exact h
    · split
      · exact h
      · split
        · exact hst _ _ _ _ ‹_›
        · exact h
  | inject _ _ _ =>
    simp only [concStep]
    split_ifs
    · exact h
    · exact h
  | ev a =>
    rcases a with a | a
    · exact h
    · cases a with
      | advValue v =>
        simp only [concStep]
        split
        · exact h
        · split
          · exact hst _ _ _ _ ‹_›
          · exact h
      | _ => exact h
  | deliver a b =>
    simp only [concStep]
    split
    · exact RStmt.PubOK.deliverTo lab ‹_› h
    · exact h
  | read a b =>
    simp only [concStep]
    split
    · split_ifs
      · exact RStmt.PubOK.deliverTo lab ‹_› h
      · exact h
    · exact h

end PubOK

end CatCrypt.SecureSynthesis
