/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoIdeal

/-!
# Synchronization of ideal choreographies and sequentialization

The synchronization judgment of Fig. 10 (`SyncJ`) of Acay, Gancher, Recto and Myers (CSF 2024),
transported to ideal statements under a static attack, and its use in the proof that the
concurrent ideal choreography realizes the sequential one (§VI-B).

Under an attack, a synchronization context is read as a relation `gd` on parties: `gd x y`
holds when the context's integrity formula for `(x, y)` is not compromised by the malicious
hosts, that is, when an honest communication path leads from the last external action of `x`
to `y`. The judgment `GS` on ideal statements is continuation-passing: `GS hon gd t κ` checks
`t` from the relation `gd` and passes the relations reached at the end of `t` to `κ`.

The row of a single honest party `a` gives the judgment `Safe a`: after an external action of
`a`, the parties with a path from `a`, which every later output at an honest party must reach.
When the head statement of a configuration is an external action of `a` that cannot step
internally, every concurrent step of another party keeps `Safe a`, and an output at an honest
party other than `a` contradicts it. This is the causality argument behind Sequential Execution.

## Main definitions

* `gsync`, `greset`, `GSynched`, `GS`, `GSL`: Fig. 10 on ideal statements under an attack.
* `honOf`, `interp`: the honest parties and the reading of a context under an attack.
* `IScoped`: scoping of ideal statements; a closed statement has `IScoped (fun _ => False)`.
* `Safe`: the row of an honest party in the judgment.
* `Front`, `XAt`, `XBlk`: the head statement of a statement is an external action of a party,
  possibly blocked on an empty queue.
* `IdealSyncInv`: the invariant of the sequential ideal choreography.

## Main results

* `GSL_ofC`, `IScoped_ofC`: `SyncJ` of a stack of choreographies gives `GSL` of their ideal
  statements; a well-scoped choreography gives a closed ideal statement.
* `GS_seqStep`, `IScoped_seqStep`: sequential steps keep the judgment and closedness (Synchrony
  Preservation).
* `Safe_of_GS`, `Safe_output`, `Safe_step`: the row of an honest party; an output is at a party
  of the row (Output Synchronization); steps of parties outside a row of honest parties keep it.
* `Safe_hon`, `Front_hon`: rows reached from a row of honest parties, and rows reached behind an
  external action, are honest.
* `Front_output`, `Front_safe_step`, `Front_blocked`: behind an external action of `a`, no other
  party outputs and the row is kept; a blocked action blocks `a`.
* `seq_progress`, `seq_output_front`: a closed statement steps sequentially unless its head is a
  blocked external action; a sequential output is at the head.
* `noOvertake_of_inv`: the invariant gives `NoOvertake`.
* `conc_ideal_realizes_seq`: for a well-typed and synchronized choreography, the concurrent
  ideal choreography realizes `seqSim` over the sequential ideal choreography at distance `0`.
  The simulator `seqSim` reads the honest inputs; the realization behind the opaque simulator
  `seqSimW`, as a core `RealizesSim`, is `conc_ideal_realizesSim_seqV`
  (`SecureSynthesis/CoreSimulator.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type} [DecidableEq H] [DecidableEq K]

/-! ### Synchronization contexts under an attack -/

section Ctx

variable (hon : Party H K → Prop)

/-- `sync(Δ, p ↝ q)` read under an attack. -/
def gsync (gd : Party H K → Party H K → Prop) (p q : Party H K) : Party H K → Party H K → Prop :=
  fun x y => if y = q then gd x q ∨ (gd x p ∧ hon q) else gd x y

/-- `reset(Δ, h)` read under an attack. -/
def greset (gd : Party H K → Party H K → Prop) (h : Party H K) : Party H K → Party H K → Prop :=
  fun x y => if x = h then y = h ∧ hon h else gd x y

/-- The selections of a conditional, one `gsync` per target. -/
def gsyncAll (gd : Party H K → Party H K → Prop) (p : Party H K) :
    List (Party H K) → Party H K → Party H K → Prop
  | [] => gd
  | t :: ts => gsyncAll (gsync hon gd p t) p ts

/-- `synched(Δ, h)` read under an attack: every honest party has a path to the honest `h`. -/
def GSynched (gd : Party H K → Party H K → Prop) (h : Party H K) : Prop :=
  ∀ h', hon h' → hon h → gd h' h

end Ctx

/-- The selection targets of a conditional of ideal statements decided at `p`. -/
def itargets (p : Party H K) (s₁ s₂ : IStmt LL H K) : List (Party H K) :=
  ((s₁.parties ++ s₂.parties).filter (· ≠ p)).dedup

/-- The synchronization judgment on ideal statements, in continuation-passing style: `GS hon gd
t κ` checks `t` from `gd` and passes the contexts reached at its end to `κ`. -/
def GS (hon : Party H K → Prop) :
    (Party H K → Party H K → Prop) → IStmt LL H K →
      ((Party H K → Party H K → Prop) → Prop) → Prop
  | gd, .skip, κ => κ gd
  | gd, .letAt _ _ _ s, κ => GS hon gd s κ
  | gd, .comm p q _ _ s, κ => GS hon (gsync hon gd p q) s κ
  | gd, .input h _ s, κ => GS hon (greset hon gd (.host h)) s κ
  | gd, .output h _ s, κ =>
      GSynched hon gd (.host h) ∧ GS hon (greset hon gd (.host h)) s κ
  | gd, .relabel p _ k _ _ s, κ =>
      (k.outputting = true → GSynched hon gd p) ∧ GS hon (greset hon gd p) s κ
  | gd, .ite p _ s₁ s₂ s, κ =>
      GS hon (gsyncAll hon gd p (itargets p s₁ s₂)) s₁ (fun g => GS hon g s κ) ∧
      GS hon (gsyncAll hon gd p (itargets p s₁ s₂)) s₂ (fun g => GS hon g s κ)
  | gd, .blk b s, κ => GS hon gd b (fun g => GS hon g s κ)

/-- The judgment of a stack of ideal statements. -/
def GSL (hon : Party H K → Prop) : (Party H K → Party H K → Prop) → List (IStmt LL H K) → Prop
  | _, [] => True
  | gd, t :: ts => GS hon gd t (fun g => GSL hon g ts)

/-- The synchronization judgment `GS` is monotone in its continuation. -/
theorem GS_mono {hon : Party H K → Prop} {t : IStmt LL H K} :
    ∀ {gd : Party H K → Party H K → Prop} {κ κ' : (Party H K → Party H K → Prop) → Prop},
      GS hon gd t κ → (∀ g, κ g → κ' g) → GS hon gd t κ' := by
  induction t with
  | skip => exact fun h hk => hk _ h
  | letAt _ _ _ s ih => exact fun h hk => ih h hk
  | comm _ _ _ _ s ih => exact fun h hk => ih h hk
  | input _ _ s ih => exact fun h hk => ih h hk
  | output _ _ s ih => exact fun h hk => ⟨h.1, ih h.2 hk⟩
  | relabel _ _ _ _ _ s ih => exact fun h hk => ⟨h.1, ih h.2 hk⟩
  | ite _ _ s₁ s₂ s ih₁ ih₂ ih =>
    exact fun h hk => ⟨ih₁ h.1 fun _ hg => ih hg hk, ih₂ h.2 fun _ hg => ih hg hk⟩
  | blk b s ihb ih => exact fun h hk => ihb h fun _ hg => ih hg hk

/-- The synchronization judgment is preserved by substituting a value for a variable. -/
theorem GS_subst {hon : Party H K → Prop} (x : Var) (v : LL.Val) {t : IStmt LL H K} :
    ∀ {gd : Party H K → Party H K → Prop} {κ : (Party H K → Party H K → Prop) → Prop},
      GS hon gd t κ → GS hon gd (t.subst x v) κ := by
  induction t with
  | skip => exact id
  | letAt _ y _ s ih => intro _ _ h; simp only [IStmt.subst, GS] at h ⊢; split_ifs <;> simp_all
  | comm _ _ y _ s ih => intro _ _ h; simp only [IStmt.subst, GS] at h ⊢; split_ifs <;> simp_all
  | input _ y s ih => intro _ _ h; simp only [IStmt.subst, GS] at h ⊢; split_ifs <;> simp_all
  | output _ _ s ih => intro _ _ h; exact ⟨h.1, ih h.2⟩
  | relabel _ y _ _ _ s ih =>
    intro _ _ h; simp only [IStmt.subst, GS] at h ⊢; split_ifs <;> simp_all
  | ite p _ s₁ s₂ s ih₁ ih₂ ih =>
    intro _ _ h
    simp only [IStmt.subst, GS, itargets, IStmt.parties_subst] at h ⊢
    exact ⟨ih₁ (GS_mono h.1 fun _ hg => ih hg), ih₂ (GS_mono h.2 fun _ hg => ih hg)⟩
  | blk b s ihb ih =>
    intro _ _ h
    exact ihb (GS_mono h fun _ hg => ih hg)

/-- A statement naming no party passes the context unchanged. -/
theorem GS_nil {hon : Party H K → Prop} {t : IStmt LL H K} (ht : t.parties = []) :
    ∀ {gd : Party H K → Party H K → Prop} {κ : (Party H K → Party H K → Prop) → Prop},
      GS hon gd t κ ↔ κ gd := by
  induction t with
  | skip => exact Iff.rfl
  | blk b s ihb ih =>
    simp only [IStmt.parties, List.append_eq_nil_iff] at ht
    intro gd κ
    simp only [GS]
    rw [ihb ht.1, ih ht.2]
  | _ => simp [IStmt.parties] at ht

/-! ### Scoping -/

/-- Scoping of ideal statements: every expression reads variables of the scope `Γ` or bound
before it; the bindings of a block's branch are local to it. -/
def IScoped : (Var → Prop) → IStmt LL H K → Prop
  | _, .skip => True
  | Γ, .letAt _ x e s => (∀ y ∈ e.vars, Γ y) ∧ IScoped (fun y => y = x ∨ Γ y) s
  | Γ, .comm _ _ x e s => (∀ y ∈ e.vars, Γ y) ∧ IScoped (fun y => y = x ∨ Γ y) s
  | Γ, .input _ x s => IScoped (fun y => y = x ∨ Γ y) s
  | Γ, .output _ e s => (∀ y ∈ e.vars, Γ y) ∧ IScoped Γ s
  | Γ, .relabel _ x _ _ e s => (∀ y ∈ e.vars, Γ y) ∧ IScoped (fun y => y = x ∨ Γ y) s
  | Γ, .ite _ e s₁ s₂ s => (∀ y ∈ e.vars, Γ y) ∧ IScoped Γ s₁ ∧ IScoped Γ s₂ ∧ IScoped Γ s
  | Γ, .blk b s => IScoped Γ b ∧ IScoped Γ s

omit [DecidableEq H] [DecidableEq K] in
/-- Scoping of an ideal statement is preserved by enlarging the scope. -/
theorem IScoped_mono {t : IStmt LL H K} :
    ∀ {Γ Γ' : Var → Prop}, (∀ y, Γ y → Γ' y) → IScoped Γ t → IScoped Γ' t := by
  induction t with
  | skip => exact fun _ _ => trivial
  | letAt _ x e s ih =>
    exact fun hΓ h => ⟨fun y hy => hΓ y (h.1 y hy), ih (fun y => Or.imp_right (hΓ y)) h.2⟩
  | comm _ _ x e s ih =>
    exact fun hΓ h => ⟨fun y hy => hΓ y (h.1 y hy), ih (fun y => Or.imp_right (hΓ y)) h.2⟩
  | input _ x s ih => exact fun hΓ h => ih (fun y => Or.imp_right (hΓ y)) h
  | output _ e s ih => exact fun hΓ h => ⟨fun y hy => hΓ y (h.1 y hy), ih hΓ h.2⟩
  | relabel _ x _ _ e s ih =>
    exact fun hΓ h => ⟨fun y hy => hΓ y (h.1 y hy), ih (fun y => Or.imp_right (hΓ y)) h.2⟩
  | ite _ e s₁ s₂ s ih₁ ih₂ ih =>
    exact fun hΓ h => ⟨fun y hy => hΓ y (h.1 y hy), ih₁ hΓ h.2.1, ih₂ hΓ h.2.2.1, ih hΓ h.2.2.2⟩
  | blk b s ihb ih => exact fun hΓ h => ⟨ihb hΓ h.1, ih hΓ h.2⟩

/-- If the variables of `e` lie in `Γ`, and `Γ` without `x` lies in `Γ'`, then the variables of
`e` with `v` substituted for `x` lie in `Γ'`. -/
theorem expr_vars_subst_scope {Γ Γ' : Var → Prop} {x : Var} {v : LL.Val} {e : Expr LL}
    (hΓ : ∀ y, Γ y → y = x ∨ Γ' y) (he : ∀ y ∈ e.vars, Γ y) : ∀ y ∈ (e.subst x v).vars, Γ' y := by
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Expr.vars_subst x v e y hy
  exact (hΓ y (he y hy₁)).resolve_left hy₂

omit [DecidableEq H] [DecidableEq K] in
/-- Substituting for `x` removes `x` from the scope. -/
theorem IScoped_subst (x : Var) (v : LL.Val) {t : IStmt LL H K} :
    ∀ {Γ Γ' : Var → Prop}, (∀ y, Γ y → y = x ∨ Γ' y) → IScoped Γ t → IScoped Γ' (t.subst x v) := by
  have bind : ∀ {Γ Γ' : Var → Prop} (z : Var), (∀ y, Γ y → y = x ∨ Γ' y) →
      ∀ y, (y = z ∨ Γ y) → y = x ∨ (y = z ∨ Γ' y) := by
    intro Γ Γ' z hΓ y hy
    rcases hy with hy | hy
    · exact Or.inr (Or.inl hy)
    · exact (hΓ y hy).imp_right Or.inr
  have bindx : ∀ {Γ Γ' : Var → Prop}, (∀ y, Γ y → y = x ∨ Γ' y) →
      ∀ y, (y = x ∨ Γ y) → (y = x ∨ Γ' y) := by
    intro Γ Γ' hΓ y hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact hΓ y hy
  induction t with
  | skip => exact fun _ _ => trivial
  | letAt _ z e s ih =>
    intro Γ Γ' hΓ h
    refine ⟨expr_vars_subst_scope hΓ h.1, ?_⟩
    split_ifs with hz
    · subst hz
      exact IScoped_mono (bindx hΓ) h.2
    · exact ih (bind z hΓ) h.2
  | comm _ _ z e s ih =>
    intro Γ Γ' hΓ h
    refine ⟨expr_vars_subst_scope hΓ h.1, ?_⟩
    split_ifs with hz
    · subst hz
      exact IScoped_mono (bindx hΓ) h.2
    · exact ih (bind z hΓ) h.2
  | input _ z s ih =>
    intro Γ Γ' hΓ h
    show IScoped _ (if z = x then s else s.subst x v)
    split_ifs with hz
    · subst hz
      exact IScoped_mono (bindx hΓ) h
    · exact ih (bind z hΓ) h
  | output _ e s ih =>
    intro Γ Γ' hΓ h
    exact ⟨expr_vars_subst_scope hΓ h.1, ih hΓ h.2⟩
  | relabel _ z _ _ e s ih =>
    intro Γ Γ' hΓ h
    refine ⟨expr_vars_subst_scope hΓ h.1, ?_⟩
    split_ifs with hz
    · subst hz
      exact IScoped_mono (bindx hΓ) h.2
    · exact ih (bind z hΓ) h.2
  | ite _ e s₁ s₂ s ih₁ ih₂ ih =>
    intro Γ Γ' hΓ h
    exact ⟨expr_vars_subst_scope hΓ h.1, ih₁ hΓ h.2.1, ih₂ hΓ h.2.2.1, ih hΓ h.2.2.2⟩
  | blk b s ihb ih =>
    intro Γ Γ' hΓ h
    exact ⟨ihb hΓ h.1, ih hΓ h.2⟩

/-! ### From Fig. 10 to the judgment on ideal statements -/

section Interp

variable (P : PartyLabeling H K) (A : Attack H)

/-- The honest parties under the attack `A`: those whose label's integrity is not
compromised. -/
def honOf (p : Party H K) : Prop := ¬ (P.label p).integ.compromised (· ∈ A.malicious)

/-- A synchronization context read under the attack `A`. -/
def interp (Δ : SyncCtx H K) : Party H K → Party H K → Prop :=
  fun x y => ¬ (Δ x y).compromised (· ∈ A.malicious)

omit [DecidableEq K] in
/-- A party is not malicious under the attack exactly when it is honest under it. -/
theorem malOf_eq_false_iff (p : Party H K) : malOf P A p = false ↔ honOf P A p := by
  simp only [malOf, honOf, Bool.eq_false_iff, ne_eq, Label.isUntrustedB_iff, Label.isUntrusted]

/-- Interpreting a context after `reset` at `h` gives `greset` of its interpretation. -/
theorem interp_reset (Δ : SyncCtx H K) (h : Party H K) :
    interp A (SyncCtx.reset P Δ h) = greset (honOf P A) (interp A Δ) h := by
  funext x y
  simp only [interp, SyncCtx.reset, greset, honOf]
  split_ifs <;> simp_all [PForm.compromised]

/-- Interpreting a context after `sync p q` gives `gsync` of its interpretation. -/
theorem interp_sync (Δ : SyncCtx H K) (p q : Party H K) :
    interp A (SyncCtx.sync P Δ p q) = gsync (honOf P A) (interp A Δ) p q := by
  funext x y
  simp only [interp, SyncCtx.sync, gsync, honOf]
  split_ifs
  · apply propext
    simp only [PForm.compromised]
    tauto
  · rfl

/-- Interpreting a context after the selections `syncAll p ts` gives `gsyncAll` of its
interpretation. -/
theorem interp_syncAll (Δ : SyncCtx H K) (p : Party H K) (ts : List (Party H K)) :
    interp A (SyncCtx.syncAll P Δ p ts) = gsyncAll (honOf P A) (interp A Δ) p ts := by
  induction ts generalizing Δ with
  | nil => rfl
  | cons t ts ih => simp only [SyncCtx.syncAll, gsyncAll, ih, interp_sync]

omit [DecidableEq H] [DecidableEq K] in
/-- A party synchronized in a context is synchronized in its interpretation under the attack. -/
theorem gsynched_interp {Δ : SyncCtx H K} {h : Party H K} (hs : SyncCtx.Synched P Δ h) :
    GSynched (honOf P A) (interp A Δ) h := by
  intro h' hh' hh hc
  have := hs h' _ hc
  simp only [PForm.compromised] at this
  exact this.elim hh' hh

omit [DecidableEq K] in
/-- The parties of the ideal statement of a choreography are the parties of the choreography. -/
theorem IStmt.parties_ofC (s : CStmt LL H K C) (lam : Var → Label H) :
    (IStmt.ofC A s lam).parties = s.parties := by
  induction s generalizing lam with
  | relabel p x l k y s ih => simp [IStmt.ofC, IStmt.parties, CStmt.parties, ih]
  | _ => simp_all [IStmt.ofC, IStmt.parties, CStmt.parties]

/-- The selection targets of the ideal statements of two branches are those of the branches. -/
theorem itargets_ofC (p : Party H K) (s₁ s₂ : CStmt LL H K C) (lam : Var → Label H) :
    itargets p (IStmt.ofC A s₁ lam) (IStmt.ofC A s₂ lam) = selTargets p s₁ s₂ := by
  simp [itargets, selTargets, IStmt.parties_ofC]

/-- **Translation.** A stack of choreographies synchronized under Fig. 10 gives the judgment of
its ideal statements under the attack. -/
theorem GSL_ofC {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} (hJ : SyncJ P Δ ks) :
    ∀ ts : List (IStmt LL H K),
      List.Forall₂ (fun c t => ∃ lam, t = IStmt.ofC A c lam) ks ts →
      GSL (honOf P A) (interp A Δ) ts := by
  induction hJ with
  | nil => intro ts h; cases h; trivial
  | skip _ ih =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    exact ih ts' h'
  | @internal Δ ks p x l e s _ ih =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    exact ih (IStmt.ofC A s (Function.update lam x l) :: ts') (.cons ⟨_, rfl⟩ h')
  | @communicate Δ ks x l p q c s _ ih =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    have := ih (IStmt.ofC A s (Function.update lam x l) :: ts') (.cons ⟨_, rfl⟩ h')
    rw [interp_sync] at this
    exact this
  | @input Δ ks x l h₀ s _ ih =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    have := ih (IStmt.ofC A s (Function.update lam x l) :: ts') (.cons ⟨_, rfl⟩ h')
    rw [interp_reset] at this
    exact this
  | @output Δ ks x h₀ s hs _ ih =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    have := ih (IStmt.ofC A s lam :: ts') (.cons ⟨_, rfl⟩ h')
    rw [interp_reset] at this
    exact ⟨gsynched_interp P A hs, this⟩
  | @relabel Δ ks p x l k y s hs _ ih =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    have := ih (IStmt.ofC A s (Function.update lam x l) :: ts') (.cons ⟨_, rfl⟩ h')
    rw [interp_reset] at this
    exact ⟨fun ho => gsynched_interp P A (hs ho), this⟩
  | ite _ _ ih₁ ih₂ =>
    intro ts h
    obtain ⟨_, ts', ⟨lam, rfl⟩, h', rfl⟩ := List.forall₂_cons_left_iff.mp h
    have e₁ := ih₁ (_ :: _ :: ts') (.cons ⟨lam, rfl⟩ (.cons ⟨lam, rfl⟩ h'))
    have e₂ := ih₂ (_ :: _ :: ts') (.cons ⟨lam, rfl⟩ (.cons ⟨lam, rfl⟩ h'))
    rw [interp_syncAll] at e₁ e₂
    simp only [GSL, IStmt.ofC, GS, itargets_ofC] at e₁ e₂ ⊢
    exact ⟨e₁, e₂⟩

omit [DecidableEq K] in
/-- Scoping of the ideal statement of a well-scoped choreography. -/
theorem IScoped_ofC (s : CStmt LL H K C) :
    ∀ (Γ : List Var) (lam : Var → Label H), s.erase.WellScoped Γ →
      IScoped (· ∈ Γ) (IStmt.ofC A s lam) := by
  induction s with
  | skip => intros; trivial
  | letAt p x l e s ih =>
    intro Γ lam h
    cases h with
    | letE _ _ _ _ _ he hs =>
      exact ⟨he, IScoped_mono (fun y hy => by simpa using hy) (ih _ _ hs)⟩
  | comm x l p q c s ih =>
    intro Γ lam h
    cases h with
    | letE _ _ _ _ _ he hs =>
      exact ⟨he, IScoped_mono (fun y hy => by simpa using hy) (ih _ _ hs)⟩
  | input x l h s ih =>
    intro Γ lam hw
    cases hw with
    | input _ _ _ _ _ hs =>
      simp only [IStmt.ofC, IScoped]
      exact IScoped_mono (fun y hy => by simpa using hy) (ih _ (Function.update lam x l) hs)
  | output x h s ih =>
    intro Γ lam hw
    cases hw with
    | output _ _ _ _ he hs => exact ⟨he, ih _ _ hs⟩
  | relabel p x l k y s ih =>
    intro Γ lam hw
    cases k with
    | declassify =>
      cases hw with
      | declassify _ _ _ _ _ hy hs =>
        exact ⟨by simpa [Expr.vars] using hy,
          IScoped_mono (fun y hy => by simpa using hy) (ih _ _ hs)⟩
    | endorse =>
      cases hw with
      | endorse _ _ _ _ _ hy hs =>
        exact ⟨by simpa [Expr.vars] using hy,
          IScoped_mono (fun y hy => by simpa using hy) (ih _ _ hs)⟩
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro Γ lam hw
    cases hw with
    | ite _ _ _ _ _ hx h₁ h₂ hs =>
      exact ⟨by simpa [Expr.vars] using hx, ih₁ _ _ h₁, ih₂ _ _ h₂, ih _ _ hs⟩

end Interp

/-! ### Synchrony preservation under sequential steps -/

section SeqPres

variable (mal : Party H K → Bool) (u : LL.Val) (hon : Party H K → Prop)

omit [DecidableEq H] [DecidableEq K] in
/-- The party of the head statement is among the parties of the statement. -/
theorem head_mem_parties {t : IStmt LL H K} {r : Party H K} (h : t.head mal = some r) :
    r ∈ t.parties := by
  induction t with
  | skip => simp [IStmt.head] at h
  | comm p q _ _ s _ =>
    simp only [IStmt.head, Option.some.injEq] at h
    subst h
    rcases commActor_mem mal p q with h | h <;> simp [IStmt.parties, h]
  | blk b s ihb ih =>
    simp only [IStmt.head] at h
    split_ifs at h with hb
    · simp [IStmt.parties, ih h]
    · simp [IStmt.parties, ihb h]
  | _ => simp_all [IStmt.head, IStmt.parties]

omit [DecidableEq H] [DecidableEq K] in
/-- A statement without a head party names no party. -/
theorem parties_nil_of_head_none {t : IStmt LL H K} (h : t.head mal = none) :
    t.parties = [] := by
  induction t with
  | skip => rfl
  | blk b s ihb ih =>
    simp only [IStmt.head] at h
    split_ifs at h with hb
    · simp [IStmt.parties, hb, ih h]
    · exact absurd (ihb h) hb
  | _ => simp [IStmt.head] at h

omit [DecidableEq H] [DecidableEq K] in
/-- The head step of a relabelling binds its variable in the continuation. -/
theorem relabel_head_subst {p : Party H K} {x : Var} {k : RelabelKind} {b : Bool}
    {s : IStmt LL H K} {iq aq : List LL.Val} {w : LL.Val} {y : IRes LL H K}
    (h : (if (mal p || !b) = true then some (s.subst x w, iq, aq, none)
      else match k with
        | .declassify => some (s.subst x w, iq, aq, some (IOut.leak p x w))
        | .endorse => match aq with
          | [] => none
          | w' :: ws => some (s.subst x w', iq, ws, none)) = some y) :
    ∃ v, y.1 = s.subst x v := by
  by_cases hb : (mal p || !b) = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    exact ⟨w, by rw [← h]⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    cases k with
    | declassify =>
      simp only [Option.some.injEq] at h
      exact ⟨w, by rw [← h]⟩
    | endorse =>
      cases aq with
      | nil => simp at h
      | cons w' ws =>
        simp only [Option.some.injEq] at h
        exact ⟨w', by rw [← h]⟩

/-- **Synchrony Preservation** for sequential steps. -/
theorem GS_seqStep {r : Party H K} {iq aq : List LL.Val} {t : IStmt LL H K} {y : IRes LL H K}
    (h : IStmt.stepWith mal u false r iq aq t = some y) :
    ∀ {gd : Party H K → Party H K → Prop} {κ : (Party H K → Party H K → Prop) → Prop},
      GS hon gd t κ → ∃ gd', GS hon gd' y.1 κ := by
  induction t generalizing iq aq y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p x e s ih =>
    intro gd κ hg
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨gd, GS_subst x w hg⟩
    · simp [IStmt.stepWith, hr, idelay] at h
  | comm p q x e s ih =>
    intro gd κ hg
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWith, ite_eq_left hr] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, GS_subst x w hg⟩
    · simp [IStmt.stepWith, hr, idelay] at h
  | input h₀ x s ih =>
    intro gd κ hg
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      split_ifs at h
      · cases h
        exact ⟨_, GS_subst x u hg⟩
      · split at h
        · cases h
        · cases h
          exact ⟨_, GS_subst x _ hg⟩
    · simp [IStmt.stepWith, hr, idelay] at h
  | output h₀ e s ih =>
    intro gd κ hg
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, hg.2⟩
    · simp [IStmt.stepWith, hr, idelay] at h
  | relabel p x k b e s ih =>
    intro gd κ hg
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv⟩ := relabel_head_subst mal h'
      exact ⟨_, hv ▸ GS_subst x v hg.2⟩
    · simp [IStmt.stepWith, hr, idelay] at h
  | ite p e s₁ s₂ s _ _ ih =>
    intro gd κ hg
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      split_ifs
      · exact ⟨_, hg.1⟩
      · exact ⟨_, hg.2⟩
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hm] at h
      · simp [IStmt.stepWith, hr, hm, idelay] at h
  | blk b s ihb ih =>
    intro gd κ hg
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ihb hz hg
    · by_cases hc : b.parties = []
      · simp only [IStmt.stepWith, hc, Bool.false_or, decide_true, ↓reduceIte] at h
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        have hs : GS hon gd s κ := (GS_nil hc).mp hg
        obtain ⟨gd', h'⟩ := ih hz hs
        exact ⟨gd', (GS_nil hc).mpr h'⟩
      · simp [IStmt.stepWith, hb, hc] at h

/-- Sequential steps keep the scope. -/
theorem IScoped_seqStep {r : Party H K} {iq aq : List LL.Val} {t : IStmt LL H K}
    {y : IRes LL H K} (h : IStmt.stepWith mal u false r iq aq t = some y) :
    ∀ {Γ : Var → Prop}, IScoped Γ t → IScoped Γ y.1 := by
  have sub : ∀ {Γ : Var → Prop} (x : Var) (v : LL.Val) {s : IStmt LL H K},
      IScoped (fun y => y = x ∨ Γ y) s → IScoped Γ (s.subst x v) := by
    intro Γ x v s hs
    exact IScoped_subst x v (fun _ hy => hy) hs
  induction t generalizing iq aq y with
  | skip => simp [IStmt.stepWith] at h
  | letAt p x e s ih =>
    intro Γ hg
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact sub x w hg.2
    · simp [IStmt.stepWith, hr, idelay] at h
  | comm p q x e s ih =>
    intro Γ hg
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWith, ite_eq_left hr] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact sub x w hg.2
    · simp [IStmt.stepWith, hr, idelay] at h
  | input h₀ x s ih =>
    intro Γ hg
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      split_ifs at h
      · cases h
        exact sub x u hg
      · split at h
        · cases h
        · cases h
          exact sub x _ hg
    · simp [IStmt.stepWith, hr, idelay] at h
  | output h₀ e s ih =>
    intro Γ hg
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hg.2
    · simp [IStmt.stepWith, hr, idelay] at h
  | relabel p x k b e s ih =>
    intro Γ hg
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv⟩ := relabel_head_subst mal h'
      exact hv ▸ sub x v hg.2
    · simp [IStmt.stepWith, hr, idelay] at h
  | ite p e s₁ s₂ s _ _ ih =>
    intro Γ hg
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      split_ifs
      · exact ⟨hg.2.1, hg.2.2.2⟩
      · exact ⟨hg.2.2.1, hg.2.2.2⟩
    · by_cases hm : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hm] at h
      · simp [IStmt.stepWith, hr, hm, idelay] at h
  | blk b s ihb ih =>
    intro Γ hg
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨ihb hz hg.1, hg.2⟩
    · by_cases hc : b.parties = []
      · simp only [IStmt.stepWith, hc, Bool.false_or, decide_true, ↓reduceIte] at h
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨hg.1, ih hz hg.2⟩
      · simp [IStmt.stepWith, hb, hc] at h

end SeqPres

/-! ### The row of an honest party -/

section Row

variable (hon : Party H K → Prop) (a : Party H K)

/-- The row of `a` after an external action at `x`: reset when `x = a`. -/
def rrow (x : Party H K) (S : Party H K → Prop) : Party H K → Prop :=
  if x = a then fun y => y = a ∧ hon a else S

/-- The row of `a` after a communication from `p` to `q`. -/
def rsync (S : Party H K → Prop) (p q : Party H K) : Party H K → Prop :=
  fun y => if y = q then S q ∨ (S p ∧ hon q) else S y

/-- The row of `a` after the selections of a conditional decided at `p`. -/
def rsyncAll (S : Party H K → Prop) (p : Party H K) : List (Party H K) → Party H K → Prop
  | [] => S
  | t :: ts => rsyncAll (rsync hon S p t) p ts

/-- The row of `a` in the judgment: `Safe hon a S t κ` checks that every output at an honest
party in `t` is at `a` or at a party with a path from `a`, the parties with a path from `a`
being `S` at the start of `t`, and passes the rows reached at its end to `κ`. -/
def Safe : (Party H K → Prop) → IStmt LL H K → ((Party H K → Prop) → Prop) → Prop
  | S, .skip, κ => κ S
  | S, .letAt _ _ _ s, κ => Safe S s κ
  | S, .comm p q _ _ s, κ => Safe (rsync hon S p q) s κ
  | S, .input h _ s, κ => Safe (rrow hon a (.host h) S) s κ
  | S, .output h _ s, κ =>
      (hon (.host h) → S (.host h) ∨ .host h = a) ∧ Safe (rrow hon a (.host h) S) s κ
  | S, .relabel p _ k _ _ s, κ =>
      (k.outputting = true → hon p → S p ∨ p = a) ∧ Safe (rrow hon a p S) s κ
  | S, .ite p _ s₁ s₂ s, κ =>
      Safe (rsyncAll hon S p (itargets p s₁ s₂)) s₁ (fun S₁ => Safe S₁ s κ) ∧
      Safe (rsyncAll hon S p (itargets p s₁ s₂)) s₂ (fun S₁ => Safe S₁ s κ)
  | S, .blk b s, κ => Safe S b (fun S₁ => Safe S₁ s κ)

variable {hon a}

/-- The row judgment `Safe` is monotone in its continuation. -/
theorem Safe_mono {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ κ' : (Party H K → Prop) → Prop},
      Safe hon a S t κ → (∀ S', κ S' → κ' S') → Safe hon a S t κ' := by
  induction t with
  | skip => exact fun h hk => hk _ h
  | letAt _ _ _ s ih => exact fun h hk => ih h hk
  | comm _ _ _ _ s ih => exact fun h hk => ih h hk
  | input _ _ s ih => exact fun h hk => ih h hk
  | output _ _ s ih => exact fun h hk => ⟨h.1, ih h.2 hk⟩
  | relabel _ _ _ _ _ s ih => exact fun h hk => ⟨h.1, ih h.2 hk⟩
  | ite _ _ s₁ s₂ s ih₁ ih₂ ih =>
    exact fun h hk => ⟨ih₁ h.1 fun _ hg => ih hg hk, ih₂ h.2 fun _ hg => ih hg hk⟩
  | blk b s ihb ih => exact fun h hk => ihb h fun _ hg => ih hg hk

/-- A statement satisfying `Safe` passes some row to its continuation. -/
theorem Safe_exists {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop},
      Safe hon a S t κ → ∃ S', κ S' := by
  induction t with
  | skip => exact fun h => ⟨_, h⟩
  | letAt _ _ _ s ih => exact fun h => ih h
  | comm _ _ _ _ s ih => exact fun h => ih h
  | input _ _ s ih => exact fun h => ih h
  | output _ _ s ih => exact fun h => ih h.2
  | relabel _ _ _ _ _ s ih => exact fun h => ih h.2
  | ite _ _ s₁ s₂ s ih₁ _ ih =>
    intro S κ h
    obtain ⟨S₁, h₁⟩ := ih₁ h.1
    exact ih h₁
  | blk b s ihb ih =>
    intro S κ h
    obtain ⟨S₁, h₁⟩ := ihb h
    exact ih h₁

/-- The row judgment is preserved by substituting a value for a variable. -/
theorem Safe_subst (x : Var) (v : LL.Val) {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop},
      Safe hon a S t κ → Safe hon a S (t.subst x v) κ := by
  induction t with
  | skip => exact id
  | letAt _ y _ s ih => intro _ _ h; simp only [IStmt.subst, Safe] at h ⊢; split_ifs <;> simp_all
  | comm _ _ y _ s ih => intro _ _ h; simp only [IStmt.subst, Safe] at h ⊢; split_ifs <;> simp_all
  | input _ y s ih => intro _ _ h; simp only [IStmt.subst, Safe] at h ⊢; split_ifs <;> simp_all
  | output _ _ s ih => intro _ _ h; exact ⟨h.1, ih h.2⟩
  | relabel _ y _ _ _ s ih =>
    intro _ _ h; simp only [IStmt.subst, Safe] at h ⊢; split_ifs <;> simp_all
  | ite p _ s₁ s₂ s ih₁ ih₂ ih =>
    intro _ _ h
    simp only [IStmt.subst, Safe, itargets, IStmt.parties_subst] at h ⊢
    exact ⟨ih₁ (Safe_mono h.1 fun _ hg => ih hg), ih₂ (Safe_mono h.2 fun _ hg => ih hg)⟩
  | blk b s ihb ih =>
    intro _ _ h
    exact ihb (Safe_mono h fun _ hg => ih hg)

/-- For a statement that names no party, `Safe` holds exactly when the continuation holds of the
initial row. -/
theorem Safe_nil {t : IStmt LL H K} (ht : t.parties = []) :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop}, Safe hon a S t κ ↔ κ S := by
  induction t with
  | skip => exact Iff.rfl
  | blk b s ihb ih =>
    simp only [IStmt.parties, List.append_eq_nil_iff] at ht
    intro S κ
    simp only [Safe]
    rw [ihb ht.1, ih ht.2]
  | _ => simp [IStmt.parties] at ht

/-- A party in the row after the selections `rsyncAll` was in the row before or is a selection
target. -/
theorem rsyncAll_le {S : Party H K → Prop} {p : Party H K} {ts : List (Party H K)} {y : Party H K}
    (h : rsyncAll hon S p ts y) : S y ∨ y ∈ ts := by
  induction ts generalizing S with
  | nil => exact Or.inl h
  | cons t ts ih =>
    rcases ih h with h | h
    · simp only [rsync] at h
      split_ifs at h with hy
      · exact Or.inr (by simp [hy])
      · exact Or.inl h
    · exact Or.inr (by simp [h])

/-- If `p` is not in the row, the selections from `p` leave the row unchanged. -/
theorem rsyncAll_of_not {S : Party H K → Prop} {p : Party H K} (hp : ¬ S p) :
    ∀ ts : List (Party H K), rsyncAll hon S p ts = S := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have : rsync hon S p t = S := by
      funext y
      simp only [rsync]
      split_ifs with hy
      · subst hy
        simp [hp]
      · rfl
    simp only [rsyncAll, this, ih]

/-- A communication keeps a row of honest parties honest. -/
theorem rsync_hon {S : Party H K → Prop} (hS : ∀ x, S x → hon x) (p q : Party H K) :
    ∀ x, rsync hon S p q x → hon x := by
  intro x hx
  simp only [rsync] at hx
  split_ifs at hx with h
  · subst h
    rcases hx with h | h
    · exact hS _ h
    · exact h.2
  · exact hS _ hx

/-- The selections of a conditional keep a row of honest parties honest. -/
theorem rsyncAll_hon {S : Party H K → Prop} (hS : ∀ x, S x → hon x) (p : Party H K)
    (ts : List (Party H K)) : ∀ x, rsyncAll hon S p ts x → hon x := by
  induction ts generalizing S with
  | nil => exact hS
  | cons t ts ih => exact ih (rsync_hon hS p t)

/-- The row reset at `a` is honest. -/
theorem rrow_self_hon (S : Party H K → Prop) : ∀ x, rrow hon a a S x → hon x := by
  intro x hx
  simp only [rrow, ↓reduceIte] at hx
  rw [hx.1]
  exact hx.2

/-- An external action keeps a row of honest parties honest. -/
theorem rrow_hon {S : Party H K → Prop} (hS : ∀ x, S x → hon x) (z : Party H K) :
    ∀ x, rrow hon a z S x → hon x := by
  intro x hx
  simp only [rrow] at hx
  split_ifs at hx
  · rw [hx.1]
    exact hx.2
  · exact hS _ hx

/-- A selection target of a conditional is a party of one of its branches. -/
theorem mem_itargets {p r : Party H K} {s₁ s₂ : IStmt LL H K} (h : r ∈ itargets p s₁ s₂) :
    r ∈ s₁.parties ∨ r ∈ s₂.parties := by
  simp only [itargets, List.mem_dedup, List.mem_filter, List.mem_append] at h
  exact h.1

/-- The rows reached at the end of a statement are bounded by the start row, `a` and the
parties of the statement. -/
theorem Safe_bound {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop}, Safe hon a S t κ →
      Safe hon a S t (fun S₁ => κ S₁ ∧ ∀ x, S₁ x → S x ∨ x = a ∨ x ∈ t.parties) := by
  have hrow : ∀ {S : Party H K → Prop} (z x : Party H K), rrow hon a z S x → S x ∨ x = a := by
    intro S z x h
    simp only [rrow] at h
    split_ifs at h
    · exact Or.inr h.1
    · exact Or.inl h
  induction t with
  | skip => exact fun h => ⟨h, fun _ hx => Or.inl hx⟩
  | letAt p _ _ s ih =>
    intro S κ h
    refine Safe_mono (ih h) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩
    rcases hb x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
  | comm p q _ _ s ih =>
    intro S κ h
    refine Safe_mono (ih h) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩
    rcases hb x hx with h | h | h
    · simp only [rsync] at h
      split_ifs at h with hxq
      · exact Or.inr (Or.inr (by simp [IStmt.parties, hxq]))
      · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
  | input h₀ _ s ih =>
    intro S κ h
    refine Safe_mono (ih h) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩
    rcases hb x hx with h | h | h
    · exact (hrow _ x h).imp_right Or.inl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
  | output h₀ _ s ih =>
    intro S κ h
    refine ⟨h.1, Safe_mono (ih h.2) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩⟩
    rcases hb x hx with h | h | h
    · exact (hrow _ x h).imp_right Or.inl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
  | relabel p _ _ _ _ s ih =>
    intro S κ h
    refine ⟨h.1, Safe_mono (ih h.2) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩⟩
    rcases hb x hx with h | h | h
    · exact (hrow _ x h).imp_right Or.inl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
  | ite p e s₁ s₂ s ih₁ ih₂ ih =>
    intro S κ h
    have key : ∀ {s' : IStmt LL H K},
        (∀ {S' : Party H K → Prop} {κ' : (Party H K → Prop) → Prop}, Safe hon a S' s' κ' →
          Safe hon a S' s' (fun S₁ => κ' S₁ ∧ ∀ x, S₁ x → S' x ∨ x = a ∨ x ∈ s'.parties)) →
        (∀ x, x ∈ s'.parties → x ∈ (IStmt.ite p e s₁ s₂ s).parties) →
        Safe hon a (rsyncAll hon S p (itargets p s₁ s₂)) s' (fun S₁ => Safe hon a S₁ s κ) →
        Safe hon a (rsyncAll hon S p (itargets p s₁ s₂)) s'
          (fun S₁ => Safe hon a S₁ s (fun S₂ => κ S₂ ∧
            ∀ x, S₂ x → S x ∨ x = a ∨ x ∈ (IStmt.ite p e s₁ s₂ s).parties)) := by
      intro s' ihs hs' h'
      refine Safe_mono (ihs h') fun S₁ ⟨hk, hb⟩ =>
        Safe_mono (ih hk) fun S₂ ⟨hk₂, hb₂⟩ => ⟨hk₂, fun x hx => ?_⟩
      rcases hb₂ x hx with h | h | h
      · rcases hb x h with h | h | h
        · rcases rsyncAll_le h with h | h
          · exact Or.inl h
          · rcases mem_itargets h with h | h <;>
              exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hs' x h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
    exact ⟨key ih₁ (fun x hx => by simp [IStmt.parties, hx]) h.1,
      key ih₂ (fun x hx => by simp [IStmt.parties, hx]) h.2⟩
  | blk b s ihb ih =>
    intro S κ h
    simp only [Safe] at h ⊢
    refine Safe_mono (ihb h) fun S₁ ⟨hk, hb⟩ =>
      Safe_mono (ih hk) fun S₂ ⟨hk₂, hb₂⟩ => ⟨hk₂, fun x hx => ?_⟩
    rcases hb₂ x hx with h | h | h
    · rcases hb x h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [IStmt.parties, h]))

/-- The rows reached at the end of a statement checked from a row of honest parties are
honest. -/
theorem Safe_hon {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop}, (∀ x, S x → hon x) →
      Safe hon a S t κ → Safe hon a S t (fun S₁ => κ S₁ ∧ ∀ x, S₁ x → hon x) := by
  induction t with
  | skip => exact fun hS h => ⟨h, hS⟩
  | letAt _ _ _ s ih => exact fun hS h => ih hS h
  | comm p q _ _ s ih => exact fun hS h => ih (rsync_hon hS p q) h
  | input h₀ _ s ih => exact fun hS h => ih (rrow_hon hS _) h
  | output _ _ s ih => exact fun hS h => ⟨h.1, ih (rrow_hon hS _) h.2⟩
  | relabel _ _ _ _ _ s ih => exact fun hS h => ⟨h.1, ih (rrow_hon hS _) h.2⟩
  | ite p _ s₁ s₂ s ih₁ ih₂ ih =>
    intro S κ hS h
    have hR := rsyncAll_hon hS p (itargets p s₁ s₂)
    exact ⟨Safe_mono (ih₁ hR h.1) fun _ ⟨hk, hh⟩ => ih hh hk,
      Safe_mono (ih₂ hR h.2) fun _ ⟨hk, hh⟩ => ih hh hk⟩
  | blk b s ihb ih =>
    intro S κ hS h
    exact Safe_mono (t := b) (ihb hS h) fun _ ⟨hk, hh⟩ => ih hh hk

end Row

/-! ### Outputs and steps against the row -/

section RowSteps

variable (mal : Party H K → Bool) (u : LL.Val) {hon : Party H K → Prop} {a : Party H K}

/-- The row of a party other than `a` that lacks `r` still lacks `r` after an external action at
`x`. -/
theorem rrow_ne {x r : Party H K} {S : Party H K → Prop} (hr : r ≠ a) (hS : ¬ S r) :
    ¬ rrow hon a x S r := by
  simp only [rrow]
  split_ifs
  · simp [hr]
  · exact hS

/-- **Output Synchronization.** An output step of a statement checked from the row `S` is at
`a` or at a party of `S`. -/
theorem Safe_output (hmal : ∀ p, mal p = false → hon p) {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop} {p : Party H K}
      {iq aq : List LL.Val} {y : IRes LL H K} {m : IOut LL H K},
      Safe hon a S t κ → IStmt.stepWith mal u true p iq aq t = some y → y.2.2.2 = some m →
      S p ∨ p = a := by
  have hrow : ∀ {S : Party H K → Prop} (z x : Party H K), rrow hon a z S x → S x ∨ x = a := by
    intro S z x h
    simp only [rrow] at h
    split_ifs at h
    · exact Or.inr h.1
    · exact Or.inl h
  induction t with
  | skip => intros; simp_all [IStmt.stepWith]
  | letAt q x e s ih =>
    intro S κ p iq aq y m hs h hm
    by_cases hr : p = q
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp at hm
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      exact ih hs hz hm
  | comm q q' x e s ih =>
    intro S κ p iq aq y m hs h hm
    by_cases hr : p = commActor mal q q'
    · simp only [IStmt.stepWith, ite_eq_left hr] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp at hm
    · by_cases hq : p = q ∨ p = q'
      · simp [IStmt.stepWith, hr, hq] at h
      · simp only [IStmt.stepWith, hr, hq, ↓reduceIte] at h
        obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
        have := ih hs hz hm
        have hq' : p ≠ q' := fun h' => hq (Or.inr h')
        simpa [rsync, hq'] using this
  | input h₀ x s ih =>
    intro S κ p iq aq y m hs h hm
    by_cases hr : p = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      split_ifs at h
      · cases h
        simp at hm
      · split at h
        · cases h
        · cases h
          simp at hm
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      exact (ih hs hz hm).elim (hrow _ p) Or.inr
  | output h₀ e s ih =>
    intro S κ p iq aq y m hs h hm
    by_cases hr : p = .host h₀
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      by_cases hm' : mal (Party.host h₀) = true
      · simp [hm'] at hm
      · exact hs.1 (hmal _ (by simpa using hm'))
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      exact (ih hs.2 hz hm).elim (hrow _ p) Or.inr
  | relabel q x k b e s ih =>
    intro S κ p iq aq y m hs h hm
    by_cases hr : p = q
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      by_cases hb : (mal p || !b) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h'
        subst h'
        simp at hm
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h'
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hb
        cases k with
        | declassify => exact hs.1 rfl (hmal _ (by simpa using hb.1))
        | endorse =>
          cases aq with
          | nil => simp at h'
          | cons w' ws =>
            simp only [Option.some.injEq] at h'
            subst h'
            simp at hm
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      exact (ih hs.2 hz hm).elim (hrow _ p) Or.inr
  | ite q e s₁ s₂ s _ _ ih =>
    intro S κ p iq aq y m hs h hm
    by_cases hr : p = q
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp at hm
    · by_cases hp : p ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hp] at h
      · simp only [IStmt.stepWith, hr, hp, ↓reduceIte] at h
        obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
        obtain ⟨S₁, hS₁, hb⟩ := Safe_exists (Safe_bound hs.1)
        rcases ih hS₁ hz hm with h₁ | h₁
        · rcases hb p h₁ with h₂ | h₂ | h₂
          · rcases rsyncAll_le h₂ with h₃ | h₃
            · exact Or.inl h₃
            · exact absurd (List.mem_append.mpr (mem_itargets h₃)) hp
          · exact Or.inr h₂
          · exact absurd (List.mem_append.mpr (Or.inl h₂)) hp
        · exact Or.inr h₁
  | blk b s ihb ih =>
    intro S κ p iq aq y m hs h hm
    simp only [Safe] at hs
    by_cases hb : p ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ihb hs hz hm
    · simp only [IStmt.stepWith, hb, Bool.true_or, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨S₁, hS₁, hbd⟩ := Safe_exists (Safe_bound hs)
      rcases ih hS₁ hz hm with h₁ | h₁
      · rcases hbd p h₁ with h₂ | h₂ | h₂
        · exact Or.inl h₂
        · exact Or.inr h₂
        · exact absurd h₂ hb
      · exact Or.inr h₁

/-- **Preservation of the row.** A concurrent step of a party outside a row of honest parties
and other than `a` keeps the row judgment, when no honest party is malicious. -/
theorem Safe_step (hhon : ∀ p, hon p → mal p = false) {t : IStmt LL H K} :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop} {r : Party H K}
      {iq aq : List LL.Val} {y : IRes LL H K},
      Safe hon a S t κ → (∀ x, S x → hon x) → ¬ S r → r ≠ a →
      IStmt.stepWith mal u true r iq aq t = some y → Safe hon a S y.1 κ := by
  induction t with
  | skip => intros; simp_all [IStmt.stepWith]
  | letAt q x e s ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hr : r = q
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Safe_subst x w hs
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      simp only [Safe]
      exact ih hs hS' hS hra hz
  | comm q q' x e s ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hr : r = commActor mal q q'
    · have hq : ¬ S q := by
        unfold commActor at hr
        split_ifs at hr with hm
        · intro hSq
          have := hhon q (hS' q hSq)
          simp [this] at hm
        · rw [← hr]
          exact hS
      have : rsync hon S q q' = S := by
        funext z
        simp only [rsync]
        split_ifs with hz
        · subst hz
          simp [hq]
        · rfl
      rw [this] at hs
      simp only [IStmt.stepWith, ite_eq_left hr] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Safe_subst x w hs
    · by_cases hq : r = q ∨ r = q'
      · simp [IStmt.stepWith, hr, hq] at h
      · simp only [IStmt.stepWith, hr, hq, ↓reduceIte] at h
        obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
        have hq' : r ≠ q' := fun h' => hq (Or.inr h')
        simp only [Safe]
        exact ih hs (rsync_hon hS' q q') (by simpa [rsync, hq'] using hS) hra hz
  | input h₀ x s ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hr : r = .host h₀
    · subst hr
      have : rrow hon a (Party.host h₀) S = S := by simp [rrow, hra]
      rw [this] at hs
      simp only [IStmt.stepWith, ↓reduceIte] at h
      split_ifs at h
      · cases h
        exact Safe_subst x u hs
      · split at h
        · cases h
        · cases h
          exact Safe_subst x _ hs
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      simp only [Safe]
      exact ih hs (rrow_hon hS' _) (rrow_ne hra hS) hra hz
  | output h₀ e s ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hr : r = .host h₀
    · subst hr
      have : rrow hon a (Party.host h₀) S = S := by simp [rrow, hra]
      simp only [IStmt.stepWith, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [this] at hs
      exact hs.2
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      simp only [Safe]
      exact ⟨hs.1, ih hs.2 (rrow_hon hS' _) (rrow_ne hra hS) hra hz⟩
  | relabel q x k b e s ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hr : r = q
    · subst hr
      have : rrow hon a r S = S := by simp [rrow, hra]
      have hs' : Safe hon a S s κ := by rw [← this]; exact hs.2
      simp only [IStmt.stepWith, ↓reduceIte] at h
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv⟩ := relabel_head_subst mal h'
      exact hv ▸ Safe_subst x v hs'
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at h
      obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
      simp only [Safe]
      exact ⟨hs.1, ih hs.2 (rrow_hon hS' _) (rrow_ne hra hS) hra hz⟩
  | ite q e s₁ s₂ s _ _ ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hr : r = q
    · subst hr
      rw [rsyncAll_of_not hS] at hs
      simp only [IStmt.stepWith, ↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
      split_ifs
      · exact hs.1
      · exact hs.2
    · by_cases hp : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hp] at h
      · simp only [IStmt.stepWith, hr, hp, ↓reduceIte] at h
        obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some h
        have hnot : ∀ {s' : IStmt LL H K}, r ∉ s'.parties →
            Safe hon a (rsyncAll hon S q (itargets q s₁ s₂)) s' (fun S₁ => Safe hon a S₁ s κ) →
            Safe hon a (rsyncAll hon S q (itargets q s₁ s₂)) s'
              (fun S₁ => Safe hon a S₁ z.1 κ) := by
          intro s' hs' h'
          refine Safe_mono (Safe_hon (rsyncAll_hon hS' q (itargets q s₁ s₂)) (Safe_bound h'))
            fun S₁ ⟨⟨hk, hb⟩, hh⟩ => ih hk hh ?_ hra hz
          intro h₁
          rcases hb r h₁ with h₂ | h₂ | h₂
          · rcases rsyncAll_le h₂ with h₃ | h₃
            · exact hS h₃
            · exact hp (List.mem_append.mpr (mem_itargets h₃))
          · exact hra h₂
          · exact hs' h₂
        simp only [List.mem_append, not_or] at hp
        simp only [Safe]
        exact ⟨hnot hp.1 hs.1, hnot hp.2 hs.2⟩
  | blk b s ihb ih =>
    intro S κ r iq aq y hs hS' hS hra h
    simp only [Safe] at hs
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Safe]
      exact ihb hs hS' hS hra hz
    · simp only [IStmt.stepWith, hb, Bool.true_or, ↓reduceIte] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Safe]
      refine Safe_mono (Safe_hon hS' (Safe_bound hs)) fun S₁ ⟨⟨hk, hbd⟩, hh⟩ =>
        ih hk hh ?_ hra hz
      intro h₁
      rcases hbd r h₁ with h₂ | h₂ | h₂
      · exact hS h₂
      · exact hra h₂
      · exact hb h₂

end RowSteps

/-! ### From the judgment to the row -/

section RowOfGS

variable {hon : Party H K → Prop} {a : Party H K}

/-- The row of `a` after `greset` at `x` equals `rrow` applied to the row of `a` before. -/
theorem row_greset (gd : Party H K → Party H K → Prop) (x : Party H K) :
    (fun y => greset hon gd x a y) = rrow hon a x (fun y => gd a y) := by
  funext y
  simp only [greset, rrow]
  by_cases hx : x = a
  · subst hx
    simp
  · simp [hx, Ne.symm hx]

/-- The row of `a` after the selections `gsyncAll` equals the selections `rsyncAll` applied to
the row of `a` before. -/
theorem row_gsyncAll (gd : Party H K → Party H K → Prop) (p : Party H K) (ts : List (Party H K)) :
    (fun y => gsyncAll hon gd p ts a y) = rsyncAll hon (fun y => gd a y) p ts := by
  induction ts generalizing gd with
  | nil => rfl
  | cons t ts ih => exact ih (gsync hon gd p t)

/-- The row of an honest party `a` in a synchronized statement satisfies `Safe`. -/
theorem Safe_of_GS (ha : hon a) {t : IStmt LL H K} :
    ∀ {gd : Party H K → Party H K → Prop} {κ : (Party H K → Party H K → Prop) → Prop},
      GS hon gd t κ →
      Safe hon a (fun y => gd a y) t (fun S => ∃ g, S = (fun y => g a y) ∧ κ g) := by
  induction t with
  | skip => exact fun h => ⟨_, rfl, h⟩
  | letAt _ _ _ s ih => exact fun h => ih h
  | comm p q _ _ s ih => exact fun h => ih h
  | input h₀ _ s ih =>
    intro gd κ h
    show Safe hon a (rrow hon a _ _) s _
    rw [← row_greset]
    exact ih h
  | output h₀ _ s ih =>
    intro gd κ h
    refine ⟨fun hh => Or.inl (h.1 a ha hh), ?_⟩
    rw [← row_greset]
    exact ih h.2
  | relabel p _ k _ _ s ih =>
    intro gd κ h
    refine ⟨fun hk hh => Or.inl (h.1 hk a ha hh), ?_⟩
    rw [← row_greset]
    exact ih h.2
  | ite p _ s₁ s₂ s ih₁ ih₂ ih =>
    intro gd κ h
    simp only [Safe]
    rw [← row_gsyncAll]
    exact ⟨Safe_mono (ih₁ h.1) fun _ ⟨g, hg, hk⟩ => hg ▸ ih hk,
      Safe_mono (ih₂ h.2) fun _ ⟨g, hg, hk⟩ => hg ▸ ih hk⟩
  | blk b s ihb ih =>
    intro gd κ h
    simp only [GS] at h
    simp only [Safe]
    exact Safe_mono (ihb h) fun _ ⟨g, hg, hk⟩ => hg ▸ ih hk

end RowOfGS

/-! ### The front statement -/

/-- The head statement of a statement, inside blocks, satisfies `X`. -/
inductive Front (X : IStmt LL H K → Prop) : IStmt LL H K → Prop
  | here {t : IStmt LL H K} : X t → Front X t
  | blk {b s : IStmt LL H K} : Front X b → Front X (.blk b s)
  | pass {b s : IStmt LL H K} : b.parties = [] → Front X s → Front X (.blk b s)

/-- An external action at `a`: an input, an output or a relabelling. -/
def XAt (a : Party H K) : IStmt LL H K → Prop
  | .input h _ _ => Party.host h = a
  | .output h _ _ => Party.host h = a
  | .relabel p _ _ _ _ _ => p = a
  | _ => False

/-- An external action at `a` blocked on an empty queue: an input, or an external
endorsement. -/
def XBlk (a : Party H K) (iq aq : List LL.Val) : IStmt LL H K → Prop
  | .input h _ _ => Party.host h = a ∧ iq = []
  | .relabel p _ k b _ _ => p = a ∧ k = .endorse ∧ b = true ∧ aq = []
  | _ => False

section FrontSteps

variable (mal : Party H K → Bool) (u : LL.Val) {hon : Party H K → Prop} {a : Party H K}

omit [DecidableEq H] [DecidableEq K] in
/-- `Front` is monotone in the property of the head statement. -/
theorem Front.mono {X X' : IStmt LL H K → Prop} (hX : ∀ t, X t → X' t) {t : IStmt LL H K}
    (h : Front X t) : Front X' t := by
  induction h with
  | here h => exact .here (hX _ h)
  | blk _ ih => exact .blk ih
  | pass hb _ ih => exact .pass hb ih

omit [DecidableEq H] [DecidableEq K] in
/-- A statement blocked on an external action at `a` has an external action at `a`. -/
theorem XBlk_XAt {iq aq : List LL.Val} (t : IStmt LL H K) (h : XBlk a iq aq t) : XAt a t := by
  cases t <;> simp_all [XBlk, XAt]

omit [DecidableEq H] [DecidableEq K] in
/-- A statement whose head is an external action at `a` names the party `a`. -/
theorem Front_mem {t : IStmt LL H K} (h : Front (XAt a) t) : a ∈ t.parties := by
  induction h with
  | here h =>
    rename_i t
    cases t <;> simp_all [XAt, IStmt.parties]
  | blk _ ih => simp [IStmt.parties, ih]
  | pass _ _ ih => simp [IStmt.parties, ih]

/-- A step of another party keeps the front statement, when `X` is stable under the steps of
that party at an `X` statement. -/
theorem Front_step {X : IStmt LL H K → Prop} {r : Party H K} {iq aq : List LL.Val}
    (hX : ∀ t y, X t → IStmt.stepWith mal u true r iq aq t = some y → X y.1)
    {t : IStmt LL H K} (hf : Front X t) :
    ∀ {y : IRes LL H K}, IStmt.stepWith mal u true r iq aq t = some y → Front X y.1 := by
  induction hf with
  | here h => exact fun hy => .here (hX _ _ h hy)
  | @blk b s hb ih =>
    intro y hy
    by_cases hr : r ∈ b.parties
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact .blk (ih hz)
    · simp only [IStmt.stepWith, hr, Bool.true_or, ↓reduceIte] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact .blk hb
  | @pass b s hb _ ih =>
    intro y hy
    have hr : r ∉ b.parties := by simp [hb]
    simp only [IStmt.stepWith, hr, Bool.true_or, ↓reduceIte] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact .pass hb (ih hz)

/-- A concurrent step of a party other than `a` preserves that the head statement is an external
action at `a`. -/
theorem XAt_step {r : Party H K} (hr : r ≠ a) {iq aq : List LL.Val} (t : IStmt LL H K)
    (y : IRes LL H K) (h : XAt a t) (hy : IStmt.stepWith mal u true r iq aq t = some y) :
    XAt a y.1 := by
  cases t with
  | input h₀ x c =>
    simp only [XAt] at h
    subst h
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, -, rfl⟩ := idelay_eq_some hy
    rfl
  | output h₀ e c =>
    simp only [XAt] at h
    subst h
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, -, rfl⟩ := idelay_eq_some hy
    rfl
  | relabel p x k b e c =>
    simp only [XAt] at h
    subst h
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, -, rfl⟩ := idelay_eq_some hy
    rfl
  | _ => simp [XAt] at h

/-- A concurrent step of a party other than `a` preserves that the statement is blocked on an
empty queue at `a`. -/
theorem XBlk_step {r : Party H K} (hr : r ≠ a) {iq aq qa ra : List LL.Val} (t : IStmt LL H K)
    (y : IRes LL H K) (h : XBlk a qa ra t) (hy : IStmt.stepWith mal u true r iq aq t = some y) :
    XBlk a qa ra y.1 := by
  cases t with
  | input h₀ x c =>
    obtain ⟨rfl, hq⟩ := h
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, -, rfl⟩ := idelay_eq_some hy
    exact ⟨rfl, hq⟩
  | relabel p x k b e c =>
    obtain ⟨rfl, hk⟩ := h
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, -, rfl⟩ := idelay_eq_some hy
    exact ⟨rfl, hk⟩
  | _ => simp [XBlk] at h

/-- For a statement whose head is an external action at `a`, safety of `a` reduces to a statement
`c` without that action whose steps simulate those of other parties and keep safety. -/
theorem Safe_XAt {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop} {t : IStmt LL H K}
    (hx : XAt a t) (hs : Safe hon a S t κ) :
    ∃ c, t.parties = a :: c.parties ∧ Safe hon a (fun y => y = a ∧ hon a) c κ ∧
      ∀ (r : Party H K) iq aq y, r ≠ a → IStmt.stepWith mal u true r iq aq t = some y →
        ∃ z, IStmt.stepWith mal u true r iq aq c = some z ∧ y.2 = z.2 ∧
          ∀ {S' : Party H K → Prop}, Safe hon a S' t κ →
            Safe hon a (fun y => y = a ∧ hon a) z.1 κ → Safe hon a S' y.1 κ := by
  cases t with
  | input h₀ x c =>
    simp only [XAt] at hx
    subst hx
    refine ⟨c, rfl, by simpa [Safe, rrow] using hs, ?_⟩
    intro r iq aq y hr hy
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some hy
    exact ⟨z, hz, rfl, fun _ hz' => by simpa [Safe, rrow] using hz'⟩
  | output h₀ e c =>
    simp only [XAt] at hx
    subst hx
    refine ⟨c, rfl, by simpa [Safe, rrow] using hs.2, ?_⟩
    intro r iq aq y hr hy
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some hy
    exact ⟨z, hz, rfl, fun hS hz' => ⟨hS.1, by simpa [Safe, rrow] using hz'⟩⟩
  | relabel p x k b e c =>
    simp only [XAt] at hx
    subst hx
    refine ⟨c, rfl, by simpa [Safe, rrow] using hs.2, ?_⟩
    intro r iq aq y hr hy
    simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
    obtain ⟨-, z, hz, rfl⟩ := idelay_eq_some hy
    exact ⟨z, hz, rfl, fun hS hz' => ⟨hS.1, by simpa [Safe, rrow] using hz'⟩⟩
  | _ => simp [XAt] at hx

/-- Behind an external action of `a`, the rows reached are within `a` and the parties of the
statement. -/
theorem Front_bound' {t : IStmt LL H K} (hf : Front (XAt a) t) :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop}, Safe hon a S t κ →
      Safe hon a S t (fun S₁ => κ S₁ ∧ ∀ x, S₁ x → x = a ∨ x ∈ t.parties) := by
  induction hf with
  | here hx =>
    intro S κ hs
    rename_i t
    cases t with
    | input h₀ x c =>
      simp only [XAt] at hx
      subst hx
      show Safe hon _ (rrow hon _ (Party.host h₀) S) c _
      refine Safe_mono (Safe_bound (show Safe hon _ _ c κ from hs)) fun S₁ ⟨hk, hb⟩ =>
        ⟨hk, fun x hx => ?_⟩
      rcases hb x hx with h | h | h
      · simp only [rrow, ↓reduceIte] at h
        exact Or.inl h.1
      · exact Or.inl h
      · exact Or.inr (by simp [IStmt.parties, h])
    | output h₀ e c =>
      simp only [XAt] at hx
      subst hx
      refine ⟨hs.1, Safe_mono (Safe_bound hs.2) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩⟩
      rcases hb x hx with h | h | h
      · simp only [rrow, ↓reduceIte] at h
        exact Or.inl h.1
      · exact Or.inl h
      · exact Or.inr (by simp [IStmt.parties, h])
    | relabel p x k b e c =>
      simp only [XAt] at hx
      subst hx
      refine ⟨hs.1, Safe_mono (Safe_bound hs.2) fun S₁ ⟨hk, hb⟩ => ⟨hk, fun x hx => ?_⟩⟩
      rcases hb x hx with h | h | h
      · simp only [rrow, ↓reduceIte] at h
        exact Or.inl h.1
      · exact Or.inl h
      · exact Or.inr (by simp [IStmt.parties, h])
    | _ => simp [XAt] at hx
  | @blk b s _ ih =>
    intro S κ hs
    simp only [Safe] at hs ⊢
    refine Safe_mono (ih hs) fun S₁ ⟨hk, hb⟩ =>
      Safe_mono (Safe_bound hk) fun S₂ ⟨hk₂, hb₂⟩ => ⟨hk₂, fun x hx => ?_⟩
    rcases hb₂ x hx with h | h | h
    · rcases hb x h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [IStmt.parties, h])
    · exact Or.inl h
    · exact Or.inr (by simp [IStmt.parties, h])
  | @pass b s hb _ ih =>
    intro S κ hs
    simp only [Safe] at hs ⊢
    rw [Safe_nil hb] at hs ⊢
    refine Safe_mono (ih hs) fun S₁ ⟨hk, hbd⟩ => ⟨hk, fun x hx => ?_⟩
    rcases hbd x hx with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [IStmt.parties, h])

/-- Behind an external action of `a`, no other party outputs. -/
theorem Front_output (hmal : ∀ p, mal p = false → hon p) {t : IStmt LL H K}
    (hf : Front (XAt a) t) :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop} {p : Party H K}
      {iq aq : List LL.Val} {y : IRes LL H K} {m : IOut LL H K},
      Safe hon a S t κ → p ≠ a → IStmt.stepWith mal u true p iq aq t = some y →
      y.2.2.2 ≠ some m := by
  induction hf with
  | here hx =>
    intro S κ p iq aq y m hs hp hy hm
    obtain ⟨c, -, hc, hstep⟩ := Safe_XAt mal u hx hs
    obtain ⟨z, hz, hyz, -⟩ := hstep p iq aq y hp hy
    have hzm : z.2.2.2 = some m := by rw [← hyz]; exact hm
    rcases Safe_output mal u hmal hc hz hzm with h | h
    · exact hp h.1
    · exact hp h
  | @blk b s hb ih =>
    intro S κ p iq aq y m hs hp hy hm
    simp only [Safe] at hs
    by_cases hr : p ∈ b.parties
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact ih hs hp hz hm
    · simp only [IStmt.stepWith, hr, Bool.true_or, ↓reduceIte] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨S₁, hS₁, hbd⟩ := Safe_exists (Front_bound' hb hs)
      rcases Safe_output mal u hmal hS₁ hz hm with h | h
      · rcases hbd p h with h | h
        · exact hp h
        · exact hr h
      · exact hp h
  | @pass b s hb _ ih =>
    intro S κ p iq aq y m hs hp hy hm
    have hr : p ∉ b.parties := by simp [hb]
    simp only [IStmt.stepWith, hr, Bool.true_or, ↓reduceIte] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
    simp only [Safe] at hs
    have hs' : Safe hon a S s κ := (Safe_nil hb).mp hs
    exact ih hs' hp hz hm

/-- Behind an external action of `a`, the rows reached are honest. -/
theorem Front_hon {t : IStmt LL H K} (hf : Front (XAt a) t) :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop}, Safe hon a S t κ →
      Safe hon a S t (fun S₁ => κ S₁ ∧ ∀ x, S₁ x → hon x) := by
  induction hf with
  | here hx =>
    intro S κ hs
    rename_i t
    cases t with
    | input h₀ x c =>
      simp only [XAt] at hx
      subst hx
      show Safe hon _ (rrow hon _ (Party.host h₀) S) c _
      exact Safe_hon (rrow_self_hon S) (show Safe hon _ _ c κ from hs)
    | output h₀ e c =>
      simp only [XAt] at hx
      subst hx
      exact ⟨hs.1, Safe_hon (rrow_self_hon S) hs.2⟩
    | relabel p x k b e c =>
      simp only [XAt] at hx
      subst hx
      exact ⟨hs.1, Safe_hon (rrow_self_hon S) hs.2⟩
    | _ => simp [XAt] at hx
  | @blk b s _ ih =>
    intro S κ hs
    simp only [Safe] at hs ⊢
    exact Safe_mono (ih hs) fun S₁ ⟨hk, hh⟩ => Safe_hon hh hk
  | @pass b s hb _ ih =>
    intro S κ hs
    simp only [Safe] at hs ⊢
    rw [Safe_nil hb] at hs ⊢
    exact ih hs

/-- Behind an external action of `a`, steps of other parties keep the row judgment, when no
honest party is malicious. -/
theorem Front_safe_step (hhon : ∀ p, hon p → mal p = false) {t : IStmt LL H K}
    (hf : Front (XAt a) t) :
    ∀ {S : Party H K → Prop} {κ : (Party H K → Prop) → Prop} {r : Party H K}
      {iq aq : List LL.Val} {y : IRes LL H K},
      Safe hon a S t κ → r ≠ a → IStmt.stepWith mal u true r iq aq t = some y →
      Safe hon a S y.1 κ := by
  induction hf with
  | here hx =>
    intro S κ r iq aq y hs hr hy
    obtain ⟨c, -, hc, hstep⟩ := Safe_XAt mal u hx hs
    obtain ⟨z, hz, -, hback⟩ := hstep r iq aq y hr hy
    exact hback hs (Safe_step mal u hhon hc (fun x hx => by rw [hx.1]; exact hx.2)
      (fun h => hr h.1) hr hz)
  | @blk b s hb ih =>
    intro S κ r iq aq y hs hr hy
    simp only [Safe] at hs
    by_cases hrb : r ∈ b.parties
    · simp only [IStmt.stepWith, hrb, ↓reduceIte] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      simp only [Safe]
      exact ih hs hr hz
    · simp only [IStmt.stepWith, hrb, Bool.true_or, ↓reduceIte] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      simp only [Safe]
      refine Safe_mono (Front_hon hb (Front_bound' hb hs)) fun S₁ ⟨⟨hk, hbd⟩, hh⟩ =>
        Safe_step mal u hhon hk hh ?_ hr hz
      intro h
      rcases hbd r h with h | h
      · exact hr h
      · exact hrb h
  | @pass b s hb _ ih =>
    intro S κ r iq aq y hs hr hy
    have hrb : r ∉ b.parties := by simp [hb]
    simp only [IStmt.stepWith, hrb, Bool.true_or, ↓reduceIte] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
    simp only [Safe] at hs ⊢
    exact (Safe_nil hb).mpr (ih ((Safe_nil hb).mp hs) hr hz)

/-- A blocked external action of an honest `a` at the front blocks `a`. -/
theorem Front_blocked {iq aq : List LL.Val} (ha : mal a = false) {t : IStmt LL H K}
    (hf : Front (XBlk a iq aq) t) : IStmt.stepWith mal u true a iq aq t = none := by
  induction hf with
  | here hx =>
    rename_i t
    cases t with
    | input h₀ x c =>
      obtain ⟨rfl, rfl⟩ := hx
      simp [IStmt.stepWith, ha]
    | relabel p x k b e c =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      simp only [IStmt.stepWith, ↓reduceIte]
      cases valAt mal u p e <;> simp [ha]
    | _ => simp [XBlk] at hx
  | @blk b s hb ih =>
    have hm : a ∈ b.parties := Front_mem (hb.mono (XBlk_XAt))
    simp [IStmt.stepWith, hm, ih]
  | @pass b s hb _ ih =>
    have hr : a ∉ b.parties := by simp [hb]
    simp [IStmt.stepWith, hr, ih]

/-- **Progress.** A closed statement whose head is at `r` steps sequentially, unless its front
is an external action of an honest `r` blocked on an empty queue. -/
theorem seq_progress {t : IStmt LL H K} (hcl : IScoped (fun _ => False) t) {r : Party H K}
    (hh : t.head mal = some r) {iq aq : List LL.Val}
    (hs : IStmt.stepWith mal u false r iq aq t = none) :
    mal r = false ∧ Front (XBlk r iq aq) t := by
  have closed : ∀ {e : Expr LL}, (∀ y ∈ e.vars, False) → ∀ p, ∃ w, valAt mal u p e = some w := by
    intro e he p
    have he' : e.vars = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy => he y hy
    by_cases hm : mal p <;> simp [valAt, he', hm]
  induction t generalizing r with
  | skip => simp [IStmt.head] at hh
  | letAt p x e s _ =>
    simp only [IStmt.head, Option.some.injEq] at hh
    subst hh
    obtain ⟨w, hw⟩ := closed hcl.1 p
    simp [IStmt.stepWith, hw] at hs
  | comm p q x e s _ =>
    simp only [IStmt.head, Option.some.injEq] at hh
    subst hh
    obtain ⟨w, hw⟩ := closed hcl.1 p
    simp [IStmt.stepWith, hw] at hs
  | input h₀ x s _ =>
    simp only [IStmt.head, Option.some.injEq] at hh
    subst hh
    simp only [IStmt.stepWith, ↓reduceIte] at hs
    split_ifs at hs with hm
    · cases iq with
      | nil => exact ⟨by simpa using hm, .here ⟨rfl, rfl⟩⟩
      | cons => simp at hs
  | output h₀ e s _ =>
    simp only [IStmt.head, Option.some.injEq] at hh
    subst hh
    obtain ⟨w, hw⟩ := closed hcl.1 (.host h₀)
    simp [IStmt.stepWith, hw] at hs
  | relabel p x k b e s _ =>
    simp only [IStmt.head, Option.some.injEq] at hh
    subst hh
    obtain ⟨w, hw⟩ := closed hcl.1 p
    simp only [IStmt.stepWith, ↓reduceIte, hw, Option.bind_some] at hs
    by_cases hb : (mal p || !b) = true
    · simp [hb] at hs
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hb
      cases k with
      | declassify => simp at hs
      | endorse =>
        cases aq with
        | nil => exact ⟨by simpa using hb.1, .here ⟨rfl, rfl, by simpa using hb.2, rfl⟩⟩
        | cons => simp at hs
  | ite p e s₁ s₂ s _ _ _ =>
    simp only [IStmt.head, Option.some.injEq] at hh
    subst hh
    obtain ⟨w, hw⟩ := closed hcl.1 p
    simp [IStmt.stepWith, hw] at hs
  | blk b s ihb ih =>
    simp only [IStmt.head] at hh
    split_ifs at hh with hb
    · simp only [IStmt.stepWith, hb, List.not_mem_nil, decide_true, Bool.or_true, ↓reduceIte,
        Option.map_eq_none_iff] at hs
      obtain ⟨h₁, h₂⟩ := ih hcl.2 hh hs
      exact ⟨h₁, .pass hb h₂⟩
    · have hr : r ∈ b.parties := head_mem_parties mal hh
      simp only [IStmt.stepWith, hr, ↓reduceIte, Option.map_eq_none_iff] at hs
      obtain ⟨h₁, h₂⟩ := ihb hcl.1 hh hs
      exact ⟨h₁, .blk h₂⟩

/-- A sequential output step is at the front, by an honest party. -/
theorem seq_output_front {t : IStmt LL H K} {r : Party H K} {iq aq : List LL.Val}
    {y : IRes LL H K} {m : IOut LL H K} (hs : IStmt.stepWith mal u false r iq aq t = some y)
    (hm : y.2.2.2 = some m) : mal r = false ∧ Front (XAt r) t := by
  induction t generalizing y with
  | skip => simp [IStmt.stepWith] at hs
  | letAt p x e s _ =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at hs
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp at hm
    · simp [IStmt.stepWith, hr, idelay] at hs
  | comm p q x e s _ =>
    by_cases hr : r = commActor mal p q
    · simp only [IStmt.stepWith, ite_eq_left hr] at hs
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp at hm
    · simp [IStmt.stepWith, hr, idelay] at hs
  | input h₀ x s _ =>
    by_cases hr : r = .host h₀
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at hs
      split_ifs at hs
      · cases hs; simp at hm
      · split at hs
        · cases hs
        · cases hs; simp at hm
    · simp [IStmt.stepWith, hr, idelay] at hs
  | output h₀ e s _ =>
    by_cases hr : r = .host h₀
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte] at hs
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      by_cases hm' : mal (Party.host h₀) = true
      · simp [hm'] at hm
      · exact ⟨by simpa using hm', .here rfl⟩
    · simp [IStmt.stepWith, hr, idelay] at hs
  | relabel p x k b e s _ =>
    by_cases hr : r = p
    · subst hr
      simp only [IStmt.stepWith, ↓reduceIte] at hs
      obtain ⟨w, -, h'⟩ := Option.bind_eq_some_iff.mp hs
      by_cases hb : (mal r || !b) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h'
        subst h'
        simp at hm
      · simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hb
        exact ⟨by simpa using hb.1, .here rfl⟩
    · simp [IStmt.stepWith, hr, idelay] at hs
  | ite p e s₁ s₂ s _ _ _ =>
    by_cases hr : r = p
    · simp only [IStmt.stepWith, hr, ↓reduceIte] at hs
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp at hm
    · by_cases hp : r ∈ s₁.parties ++ s₂.parties
      · simp [IStmt.stepWith, hr, hp] at hs
      · simp [IStmt.stepWith, hr, hp, idelay] at hs
  | blk b s ihb ih =>
    by_cases hb : r ∈ b.parties
    · simp only [IStmt.stepWith, hb, ↓reduceIte] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨h₁, h₂⟩ := ihb hz hm
      exact ⟨h₁, .blk h₂⟩
    · by_cases hc : b.parties = []
      · simp only [IStmt.stepWith, hc, Bool.false_or, decide_true, ↓reduceIte] at hs
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
        obtain ⟨h₁, h₂⟩ := ih hz hm
        exact ⟨h₁, .pass hc h₂⟩
      · simp [IStmt.stepWith, hb, hc] at hs

end FrontSteps

/-- A path of internal steps from `c` avoids the party `a` when `a` can perform an output at
`c`. -/
theorem Confluence.strip_avoid {σ P O : Type} {st : P → σ → Option (σ × Option O)}
    (hD : Confluence.Diamond st) {a : P} {c c₁ d : σ} {o : O}
    (h : st a c = some (c₁, some o))
    (hp : Relation.ReflTransGen (Confluence.IStep st) c d) :
    Relation.ReflTransGen (fun x y => ∃ q, q ≠ a ∧ st q x = some (y, none)) c d := by
  induction hp using Relation.ReflTransGen.head_induction_on generalizing c₁ with
  | refl => exact .refl
  | head hcd _ ih =>
    obtain ⟨q, hq⟩ := hcd
    by_cases hqa : q = a
    · subst hqa
      rw [hq] at h
      simp at h
    · obtain ⟨e, -, he⟩ := hD (Ne.symm hqa) h hq
      exact .head ⟨q, hqa, hq⟩ (ih he)

/-! ### The invariant and the realization -/

section Final

variable (P : PartyLabeling H K) (A : Attack H) (u : LL.Val)

/-- The invariant of the sequential ideal choreography: the residual is synchronized under the
attack and closed. -/
def IdealSyncInv (c : IConf LL H K) : Prop :=
  (∃ gd, GS (honOf P A) gd c.term (fun _ => True)) ∧ IScoped (fun _ => False) c.term

omit [DecidableEq K] in
/-- A party that is not malicious under the attack is honest under it. -/
theorem malOf_hon {p : Party H K} (h : malOf P A p = false) : honOf P A p :=
  (malOf_eq_false_iff P A p).mp h

/-- A sequential step of a configuration comes from a sequential statement step of the party of
the head statement, with the same resulting term. -/
theorem sstep_term {mal : Party H K → Bool} {c c' : IConf LL H K} {r : Party H K}
    {o : Option (IOut LL H K)} (h : IConf.sstep mal u c = some (r, c', o)) :
    ∃ y, IStmt.stepWith mal u false r (hostQ c.inq r) (c.advq r) c.term = some y ∧
      c'.term = y.1 := by
  simp only [IConf.sstep, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨r₀, -, y, hy, rfl, rfl⟩ := h
  simp only [IConf.stepWith, Option.map_eq_some_iff, Prod.mk.injEq] at hy
  obtain ⟨z, hz, rfl, -⟩ := hy
  exact ⟨z, hz, rfl⟩

/-- A concurrent step of a party comes from a statement step of that party, with the queues and
output of the configuration given by its result. -/
theorem cstep_term {mal : Party H K → Bool} {c c' : IConf LL H K} {r : Party H K}
    {o : Option (IOut LL H K)} (h : IConf.cstep mal u r c = some (c', o)) :
    ∃ y, IStmt.stepWith mal u true r (hostQ c.inq r) (c.advq r) c.term = some y ∧
      c'.term = y.1 ∧ c'.inq = setHostQ c.inq r y.2.1 ∧
      c'.advq = Function.update c.advq r y.2.2.1 ∧ o = y.2.2.2 := by
  simp only [IConf.cstep, IConf.stepWith, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨z, hz, rfl, rfl, rfl, rfl⟩

/-- **Synchrony Preservation.** Sequential steps keep the invariant. -/
theorem IdealSyncInv_sstep {c c' : IConf LL H K} {r : Party H K} {o : Option (IOut LL H K)}
    (hc : IdealSyncInv P A c) (h : IConf.sstep (malOf P A) u c = some (r, c', o)) :
    IdealSyncInv P A c' := by
  obtain ⟨y, hy, he⟩ := sstep_term u h
  obtain ⟨⟨gd, hg⟩, hcl⟩ := hc
  obtain ⟨gd', hg'⟩ := GS_seqStep (malOf P A) u (honOf P A) hy hg
  exact ⟨⟨gd', he ▸ hg'⟩, he ▸ IScoped_seqStep (malOf P A) u hy hcl⟩

/-- The invariant gives `NoOvertake`: Sequential Execution, from Output Synchronization and the
causality argument. -/
theorem noOvertake_of_inv (c : IConf LL H K) (hc : IdealSyncInv P A c) :
    NoOvertake (malOf P A) u c := by
  intro d d' p m hpath hd
  obtain ⟨⟨gd, hgs⟩, hcl⟩ := hc
  have hmal : ∀ q, malOf P A q = false → honOf P A q := fun q h => malOf_hon P A h
  have hhon : ∀ q, honOf P A q → malOf P A q = false := fun q h =>
    (malOf_eq_false_iff P A q).mpr h
  cases hh : c.term.head (malOf P A) with
  | none =>
    exfalso
    have hp : c.term.parties = [] := parties_nil_of_head_none (malOf P A) hh
    rcases hpath.cases_head with rfl | ⟨x, ⟨q, hq⟩, -⟩
    · obtain ⟨y, hy, -⟩ := cstep_term u hd
      have := IStmt.mem_parties_of_stepWith _ _ hy
      simp [hp] at this
    · obtain ⟨y, hy, -⟩ := cstep_term u hq
      have := IStmt.mem_parties_of_stepWith _ _ hy
      simp [hp] at this
  | some r =>
    cases hs : IStmt.stepWith (malOf P A) u false r (hostQ c.inq r) (c.advq r) c.term with
    | some y =>
      have hss : IConf.sstep (malOf P A) u c = some (r, ⟨y.1, setHostQ c.inq r y.2.1,
          Function.update c.advq r y.2.2.1⟩, y.2.2.2) := by
        simp [IConf.sstep, hh, IConf.stepWith, hs]
      by_cases ho : y.2.2.2 = none
      · exact ⟨_, _, _, hss, Or.inl ho⟩
      by_cases hrp : r = p
      · exact ⟨_, _, _, hss, Or.inr hrp⟩
      exfalso
      obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.mp ho
      obtain ⟨hmr, hfr⟩ := seq_output_front (malOf P A) u hs hm'
      have hcs := IConf.sstep_cstep _ u hss
      rw [hm'] at hcs
      have havoid := Confluence.strip_avoid (IConf.cstep_diamond _ u) hcs hpath
      have hsafe := Safe_of_GS (a := r) (hmal r hmr) hgs
      have key : ∀ x, Relation.ReflTransGen
          (fun x y => ∃ q, q ≠ r ∧ IConf.cstep (malOf P A) u q x = some (y, none)) c x →
          Front (XAt r) x.term ∧ Safe (honOf P A) r (fun y => gd r y) x.term
            (fun S => ∃ g : Party H K → Party H K → Prop, S = (fun y => g r y) ∧ True) := by
        intro x hx
        induction hx with
        | refl => exact ⟨hfr, hsafe⟩
        | tail _ hst ih =>
          obtain ⟨q, hqr, hq⟩ := hst
          obtain ⟨z, hz, hzt, -⟩ := cstep_term u hq
          rw [hzt]
          exact ⟨Front_step (malOf P A) u (XAt_step (malOf P A) u hqr) ih.1 hz,
            Front_safe_step (malOf P A) u hhon ih.1 ih.2 hqr hz⟩
      obtain ⟨hf, hsd⟩ := key d havoid
      obtain ⟨z, hz, -, -, -, hzm⟩ := cstep_term u hd
      exact Front_output (malOf P A) u hmal hf hsd (Ne.symm hrp) hz hzm.symm
    | none =>
      exfalso
      obtain ⟨hmr, hfb⟩ := seq_progress (malOf P A) u hcl hh hs
      have hsafe := Safe_of_GS (a := r) (hmal r hmr) hgs
      have key : ∀ x, Relation.ReflTransGen (Confluence.IStep (IConf.cstep (malOf P A) u)) c x →
          Front (XBlk r (hostQ c.inq r) (c.advq r)) x.term ∧ hostQ x.inq r = hostQ c.inq r ∧
            x.advq r = c.advq r ∧ Safe (honOf P A) r (fun y => gd r y) x.term
              (fun S => ∃ g : Party H K → Party H K → Prop, S = (fun y => g r y) ∧ True) := by
        intro x hx
        induction hx with
        | refl => exact ⟨hfb, rfl, rfl, hsafe⟩
        | tail _ hst ih =>
          obtain ⟨q, hq⟩ := hst
          obtain ⟨hf, hiq, haq, hsf⟩ := ih
          obtain ⟨z, hz, hzt, hzi, hza, -⟩ := cstep_term u hq
          by_cases hqr : q = r
          · subst hqr
            rw [hiq, haq] at hz
            rw [Front_blocked (malOf P A) u hmr hf] at hz
            cases hz
          · refine ⟨hzt ▸ Front_step (malOf P A) u (XBlk_step (malOf P A) u hqr) hf hz, ?_, ?_,
              hzt ▸ Front_safe_step (malOf P A) u hhon (hf.mono XBlk_XAt) hsf hqr hz⟩
            · rw [hzi, hostQ_setHostQ_ne _ hqr, hiq]
            · rw [hza, Function.update_of_ne (Ne.symm hqr), haq]
      obtain ⟨hf, hiq, haq, hsd⟩ := key d hpath
      obtain ⟨z, hz, -, -, -, hzm⟩ := cstep_term u hd
      by_cases hpr : p = r
      · subst hpr
        rw [hiq, haq, Front_blocked (malOf P A) u hmr hf] at hz
        cases hz
      · exact Front_output (malOf P A) u hmal (hf.mono XBlk_XAt) hsd hpr hz hzm.symm

open CatCrypt.Crypto.UCTransparent in
/-- **Correctness of Sequentialization** (Acay et al., Theorem VI.5, ideal stepping). For a
choreography `s` whose erasure is well typed (Fig. 9) and which is synchronized (Fig. 10), under
every static attack `A`, the concurrent ideal choreography realizes the simulator `seqSim` over
the sequential ideal choreography at distance `0`. The simulator `seqSim` reads the honest
inputs (its copy of the configuration absorbs each one), so the statement is a realization and
not a UC simulation; `conc_ideal_realizesSim_seqV` (`SecureSynthesis/CoreSimulator.lean`)
states it, with the guard of the policy public under `A`, behind the opaque simulator
`seqSimW`. -/
theorem conc_ideal_realizes_seq (Pol : Policy H) (pc : Label H) (s : CStmt LL H K C)
    (hwt : WellTyped Pol pc [] s.erase) (hsync : Synced P s) :
    Realizes (concIdealSys P A u s)
      ((seqSim (malOf P A) u (idealInit A s) (idealInit A s).term.size).withSub
        (seqIdealSys P A u s)) (fun _ _ => 0) := by
  refine conc_ideal_realizes_seq_of_noOvertake P A u s (IdealSyncInv P A) ?_
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ hc h => IdealSyncInv_sstep P A u hc h)
    (fun c hc => noOvertake_of_inv P A u c hc)
  obtain ⟨Δ, hJ⟩ := hsync
  refine ⟨⟨interp A Δ, ?_⟩, ?_⟩
  · exact GSL_ofC P A hJ [IStmt.ofC A s fun _ => Label.bot] (.cons ⟨_, rfl⟩ .nil)
  · exact IScoped_mono (fun _ h => by simp at h)
      (IScoped_ofC A s [] (fun _ => Label.bot) (by simpa using hwt.wellScoped))

end Final

end CatCrypt.SecureSynthesis
