/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesPow

/-!
# One simulator for finitely many quantum instances

If the quantum reactive system `R` realizes `F` behind a simulator `S` with a private register,
then `n + 1` parallel instances of `R` realize `n + 1` instances of `F` behind one simulator,
the parallel composition `S.pow n` of `n + 1` copies of `S`. This is the simulator form of
Theorem 13 of D. Unruh, *Universally Composable Quantum Multi-Party Computation* (EUROCRYPT
2010), at a fixed number of instances.

## Main definitions

* `QSimQ.par`: the parallel composition of two simulators with separate private registers.
* `QSimObj`, `QSimObj.attach`, `QSimObj.pow`: a simulator bundled with its register, the ideal
  system behind it, and `n + 1` parallel copies of it.

## Main results

* `qviewQ_eq_of_regEquiv`: views are invariant under an equivalence of private registers.
* `QSimQ.par_attachQ_step`, `QSimQ.par_attachQ_realizes`: parallel composition commutes with
  attaching simulators, up to the regrouping of the private registers.
* `QSimObj.pow_attach_realizes`: the instances behind one simulator each are the instances
  behind the one simulator `S.pow n`.
* `QRealizesSimQB.pow`: one simulator for `n + 1` quantum instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open CatCrypt.Crypto.UCTransport (QSysObj)
open scoped ENNReal

/-! ## Equivalent private registers -/

section RegEquiv

variable {H H' K : Type} [Fintype H] [Fintype H'] [Fintype K]
variable {τ υ ζ E O : Type} {d : ℕ}

/-- An equivalence `e` of private registers and a map `f` of states that intertwine the steps of
two systems intertwine their joint runs against an environment with memory. -/
theorem qloopQ_regEquiv (S₁ : QSys H τ E O d) (S₂ : QSys H' υ E O d) (e : H ≃ H') (f : τ → υ)
    (hs : ∀ t ev, (relabel ((Equiv.refl (Fin d)).prodCongr e) (S₁.step t ev)).bind
      (fun p => SubInstrument.pure (f p.1, p.2)) = S₂.step (f t) ev)
    (Z : QStratQ K ζ E O d) (n : ℕ) (z : ζ) (t : τ) :
    (relabel (((Equiv.refl (Fin d)).prodCongr e).prodCongr (Equiv.refl K))
      (qloopQ S₁ Z n (z, t))).bind (fun c => SubInstrument.pure (c.1, f c.2)) =
      qloopQ S₂ Z n (z, f t) := by
  have hE : ∀ {α : Type} (w : SubInstrument (Fin d × K) (Fin d × K) α),
      relabel (((Equiv.refl (Fin d)).prodCongr e).prodCongr (Equiv.refl K)) (envPlace H w) =
        envPlace H' w := by
    intro α w
    simp only [envPlace, relabel_relabel]
    exact relabel_frame_eq w _ _ e fun _ _ => rfl
  induction n generalizing z t with
  | zero => simp only [qloopQ, relabel_pure, SubInstrument.pure_bind]
  | succ n ih =>
    simp only [qloopQ, ← hs, ← ih, relabel_bind, hE, frame_relabel, SubInstrument.frame_bind,
      SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- **Views are invariant under an equivalence of private registers.** Two systems whose steps
and initial states correspond under an equivalence of their private registers and a map of
their classical states have the same view against every environment with memory. The
counterpart for the memory register of the environment is `qviewQ_iso`. -/
theorem qviewQ_eq_of_regEquiv [DecidableEq H] [DecidableEq H'] [DecidableEq K]
    (S₁ : QSys H τ E O d) (S₂ : QSys H' υ E O d) (e : H ≃ H') (f : τ → υ)
    (hi : f S₁.init = S₂.init) (hr : e S₁.initReg = S₂.initReg)
    (hs : ∀ t ev, (relabel ((Equiv.refl (Fin d)).prodCongr e) (S₁.step t ev)).bind
      (fun p => SubInstrument.pure (f p.1, p.2)) = S₂.step (f t) ev)
    (Z : QStratQ K ζ E O d) : qviewQ S₁ Z = qviewQ S₂ Z := by
  have h₁ := appendBasis_transferReg_discard (K := K) (Equiv.prodPUnit H) S₁.initReg ()
    Z.initReg (qloopQ S₁ Z Z.rounds (Z.init, S₁.init)) fun c => SubInstrument.pure c.1
  have h₂ := appendBasis_transferReg_discard (K := K) ((Equiv.prodPUnit H).trans e) S₁.initReg ()
    Z.initReg (relabel (((Equiv.refl (Fin d)).prodCongr e).prodCongr (Equiv.refl K))
      (qloopQ S₁ Z Z.rounds (Z.init, S₁.init))) fun c => SubInstrument.pure c.1
  have he : (((Equiv.refl (Fin d)).prodCongr e).prodCongr (Equiv.refl K)).trans
      (transferReg (Fin d) K ((Equiv.prodPUnit H).trans e)) =
      transferReg (Fin d) K (Equiv.prodPUnit H) :=
    Equiv.ext fun x => by simp [transferReg]
  rw [relabel_relabel, he] at h₂
  simp only [qviewQ, ← hi, ← hr, ← qloopQ_regEquiv S₁ S₂ e f hs Z, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  exact h₁.trans h₂.symm

end RegEquiv

/-! ## The parallel composition of simulators -/

section SimPar

variable {M₁ M₂ : Type} [Fintype M₁] [Fintype M₂]
variable {σ₁ σ₂ E O EG OG E' O' EG' OG' : Type} {d : ℕ}

/-- The parallel composition of two simulators with separate private registers: a left event
and a left ideal output go through `S₁` on the left factor of the register, a right event and a
right ideal output through `S₂` on the right factor. -/
noncomputable def QSimQ.par (S₁ : QSimQ M₁ σ₁ E O EG OG d) (S₂ : QSimQ M₂ σ₂ E' O' EG' OG' d) :
    QSimQ (M₁ × M₂) (σ₁ × σ₂) (E ⊕ E') (O ⊕ O') (EG ⊕ EG') (OG ⊕ OG') d where
  init := (S₁.init, S₂.init)
  initReg := (S₁.initReg, S₂.initReg)
  pre s := Sum.elim
    (fun e => (placeLeft M₁ M₂ (S₁.pre s.1 e)).bind fun a =>
      SubInstrument.pure ((a.1, s.2), .inl a.2))
    (fun e' => (placeRight M₁ M₂ (S₂.pre s.2 e')).bind fun a =>
      SubInstrument.pure ((s.1, a.1), .inr a.2))
  post s := Sum.elim
    (fun o => (placeLeft M₁ M₂ (S₁.post s.1 o)).bind fun a =>
      SubInstrument.pure ((a.1, s.2), .inl a.2))
    (fun o' => (placeRight M₁ M₂ (S₂.post s.2 o')).bind fun a =>
      SubInstrument.pure ((s.1, a.1), .inr a.2))

end SimPar

section ParAttach

variable {H₁ H₂ M₁ M₂ : Type} [Fintype H₁] [Fintype H₂] [Fintype M₁] [Fintype M₂]
variable {σ₁ σ₂ υ₁ υ₂ E O EG OG E' O' EG' OG' : Type} {d : ℕ}

/-- **Parallel composition commutes with attaching simulators, step form.** A step of the
parallel composition of two ideal systems, each behind its simulator, is the step of the
parallel composition of the ideal systems behind the parallel composition of the simulators,
under the regrouping `(H₁ × M₁) × (H₂ × M₂) ≃ (H₁ × H₂) × (M₁ × M₂)` of the private registers
and the same regrouping of the states. -/
theorem QSimQ.par_attachQ_step (S₁ : QSimQ M₁ σ₁ E O EG OG d)
    (S₂ : QSimQ M₂ σ₂ E' O' EG' OG' d) (Y₁ : QSys H₁ υ₁ EG OG d) (Y₂ : QSys H₂ υ₂ EG' OG' d)
    (t : (υ₁ × σ₁) × (υ₂ × σ₂)) (ev : E ⊕ E') :
    (relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodProdProdComm H₁ M₁ H₂ M₂))
      (((S₁.attachQ Y₁).par (S₂.attachQ Y₂)).step t ev)).bind
      (fun p => SubInstrument.pure (Equiv.prodProdProdComm υ₁ σ₁ υ₂ σ₂ p.1, p.2)) =
    ((S₁.par S₂).attachQ (Y₁.par Y₂)).step (Equiv.prodProdProdComm υ₁ σ₁ υ₂ σ₂ t) ev := by
  have hLb : ∀ {B C : Type} [Fintype B] [Fintype C] {α β : Type}
      (p : SubInstrument (Fin d × B) (Fin d × B) α)
      (k : α → SubInstrument (Fin d × B) (Fin d × B) β),
      placeLeft B C (p.bind k) = (placeLeft B C p).bind fun a => placeLeft B C (k a) := by
    intros
    simp only [placeLeft, SubInstrument.frame_bind, relabel_bind]
  have hLp : ∀ {B C : Type} [Fintype B] [Fintype C] {α : Type} (a : α),
      placeLeft B C (SubInstrument.pure a : SubInstrument (Fin d × B) (Fin d × B) α) =
        SubInstrument.pure a := by
    intros
    simp only [placeLeft, SubInstrument.frame_pure, relabel_pure]
  have hRb : ∀ {B C : Type} [Fintype B] [Fintype C] {α β : Type}
      (p : SubInstrument (Fin d × C) (Fin d × C) α)
      (k : α → SubInstrument (Fin d × C) (Fin d × C) β),
      placeRight B C (p.bind k) = (placeRight B C p).bind fun a => placeRight B C (k a) := by
    intros
    simp only [placeRight, SubInstrument.frame_bind, relabel_bind]
  have hRp : ∀ {B C : Type} [Fintype B] [Fintype C] {α : Type} (a : α),
      placeRight B C (SubInstrument.pure a : SubInstrument (Fin d × C) (Fin d × C) α) =
        SubInstrument.pure a := by
    intros
    simp only [placeRight, SubInstrument.frame_pure, relabel_pure]
  have h1 : ∀ {α : Type} (w : SubInstrument (Fin d × M₁) (Fin d × M₁) α),
      relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodProdProdComm H₁ M₁ H₂ M₂))
        (placeLeft (H₁ × M₁) (H₂ × M₂) (placeRight H₁ M₁ w)) =
        placeRight (H₁ × H₂) (M₁ × M₂) (placeLeft M₁ M₂ w) := by
    intro α w
    simp only [placeLeft, placeRight, frame_relabel, frame_frame, relabel_relabel]
    exact relabel_frame_eq _ _ _ ⟨fun x => (x.2.2, (x.1, x.2.1)), fun y => (y.2.1, (y.2.2, y.1)),
      fun _ => rfl, fun _ => rfl⟩ fun _ _ => rfl
  have h2 : ∀ {α : Type} (w : SubInstrument (Fin d × H₁) (Fin d × H₁) α),
      relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodProdProdComm H₁ M₁ H₂ M₂))
        (placeLeft (H₁ × M₁) (H₂ × M₂) (placeLeft H₁ M₁ w)) =
        placeLeft (H₁ × H₂) (M₁ × M₂) (placeLeft H₁ H₂ w) := by
    intro α w
    simp only [placeLeft, frame_relabel, frame_frame, relabel_relabel]
    exact relabel_frame_eq _ _ _ ⟨fun x => (x.2.1, (x.1, x.2.2)), fun y => (y.2.1, (y.1, y.2.2)),
      fun _ => rfl, fun _ => rfl⟩ fun _ _ => rfl
  have h3 : ∀ {α : Type} (w : SubInstrument (Fin d × M₂) (Fin d × M₂) α),
      relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodProdProdComm H₁ M₁ H₂ M₂))
        (placeRight (H₁ × M₁) (H₂ × M₂) (placeRight H₂ M₂ w)) =
        placeRight (H₁ × H₂) (M₁ × M₂) (placeRight M₁ M₂ w) := by
    intro α w
    simp only [placeRight, frame_relabel, frame_frame, relabel_relabel]
    exact relabel_frame_eq _ _ _ ⟨fun x => (x.2.2, (x.2.1, x.1)), fun y => (y.2.2, (y.2.1, y.1)),
      fun _ => rfl, fun _ => rfl⟩ fun _ _ => rfl
  have h4 : ∀ {α : Type} (w : SubInstrument (Fin d × H₂) (Fin d × H₂) α),
      relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodProdProdComm H₁ M₁ H₂ M₂))
        (placeRight (H₁ × M₁) (H₂ × M₂) (placeLeft H₂ M₂ w)) =
        placeLeft (H₁ × H₂) (M₁ × M₂) (placeRight H₁ H₂ w) := by
    intro α w
    simp only [placeLeft, placeRight, frame_relabel, frame_frame, relabel_relabel]
    exact relabel_frame_eq _ _ _ ⟨fun x => (x.2.1, (x.2.2, x.1)), fun y => (y.2.2, (y.1, y.2.1)),
      fun _ => rfl, fun _ => rfl⟩ fun _ _ => rfl
  cases ev <;>
    simp only [QSys.par, QRSys.par_step_inl, QRSys.par_step_inr, QSimQ.attachQ_step, QSimQ.par,
      Sum.elim_inl, Sum.elim_inr, hLb, hLp, hRb, hRp, relabel_bind, relabel_pure,
      SubInstrument.bind_assoc, SubInstrument.pure_bind, h1, h2, h3, h4,
      Equiv.prodProdProdComm_apply]

/-- **Parallel composition commutes with attaching simulators.** The parallel composition of
two ideal systems, each behind its simulator, is realized at distance `0` by the parallel
composition of the ideal systems behind the parallel composition of the simulators. -/
theorem QSimQ.par_attachQ_realizes [DecidableEq H₁] [DecidableEq H₂] [DecidableEq M₁]
    [DecidableEq M₂] (S₁ : QSimQ M₁ σ₁ E O EG OG d) (S₂ : QSimQ M₂ σ₂ E' O' EG' OG' d)
    (Y₁ : QSys H₁ υ₁ EG OG d) (Y₂ : QSys H₂ υ₂ EG' OG' d) :
    QRealizesQB ((S₁.attachQ Y₁).par (S₂.attachQ Y₂)) ((S₁.par S₂).attachQ (Y₁.par Y₂))
      fun _ _ _ _ _ => 0 := fun K _ _ ζ Z => by
  rw [qviewQ_eq_of_regEquiv _ _ (Equiv.prodProdProdComm H₁ M₁ H₂ M₂)
    (Equiv.prodProdProdComm υ₁ σ₁ υ₂ σ₂) rfl rfl (QSimQ.par_attachQ_step S₁ S₂ Y₁ Y₂) Z,
    cpDist_self]

/-- If `S₁.attachQ Y₁` is idle at `g`, the parallel simulator attached to the parallel
composition is idle at the left event `g`. -/
theorem QSimQ.par_attachQ_idleAt_inl (S₁ : QSimQ M₁ σ₁ E O EG OG d)
    (S₂ : QSimQ M₂ σ₂ E' O' EG' OG' d) (Y₁ : QSys H₁ υ₁ EG OG d) (Y₂ : QSys H₂ υ₂ EG' OG' d)
    {g : E} {o : O} (h : (S₁.attachQ Y₁).IdleAt g o) :
    ((S₁.par S₂).attachQ (Y₁.par Y₂)).IdleAt (.inl g) (.inl o) := by
  intro t
  have hp := QSys.par_idleAt_inl (S₁.attachQ Y₁) (S₂.attachQ Y₂) h
    (Equiv.prodProdProdComm υ₁ υ₂ σ₁ σ₂ t)
  have hs := QSimQ.par_attachQ_step S₁ S₂ Y₁ Y₂ (Equiv.prodProdProdComm υ₁ υ₂ σ₁ σ₂ t) (.inl g)
  rw [hp, relabel_pure, SubInstrument.pure_bind] at hs
  exact hs.symm

end ParAttach

/-! ## One simulator for the instances -/

/-- A simulator with its private register and its classical state as components. -/
structure QSimObj (E O EG OG : Type) (d : ℕ) : Type 1 where
  /-- The private register. -/
  M : Type
  /-- The private register is finite. -/
  [fin : Fintype M]
  /-- The private register has decidable equality. -/
  [dec : DecidableEq M]
  /-- The classical state. -/
  σ : Type
  /-- The simulator. -/
  sim : QSimQ M σ E O EG OG d

attribute [instance] QSimObj.fin QSimObj.dec

variable {E O EG OG : Type} {d : ℕ}

/-- The ideal system `Y` behind the simulator `S`. -/
noncomputable def QSimObj.attach (S : QSimObj E O EG OG d) (Y : QSysObj EG OG d) : QSysObj E O d :=
  S.sim.toQEnvPullbackQ.map Y

/-- `n + 1` parallel copies of a simulator, each with its own private register: one simulator
between the interfaces of `n + 1` instances. -/
noncomputable def QSimObj.pow (S : QSimObj E O EG OG d) :
    (n : ℕ) → QSimObj (SumPow E n) (SumPow O n) (SumPow EG n) (SumPow OG n) d
  | 0 => S
  | n + 1 =>
    { M := (QSimObj.pow S n).M × S.M, σ := (QSimObj.pow S n).σ × S.σ,
      sim := (QSimObj.pow S n).sim.par S.sim }

/-- The simulator of the instances attached to the instances of `F` is idle at the idle event
of the first instance. -/
theorem QSimObj.pow_attach_idleAt (S : QSimObj E O EG OG d) (F : QSysObj EG OG d) (idle : E)
    {o : O} (h : (S.attach F).sys.IdleAt idle o) (n : ℕ) :
    ∃ o', ((S.pow n).attach (QSysObj.pow F n)).sys.IdleAt (SumPow.idle idle n) o' := by
  induction n with
  | zero => exact ⟨o, h⟩
  | succ n ih =>
    obtain ⟨o', h'⟩ := ih
    exact ⟨.inl o', QSimQ.par_attachQ_idleAt_inl _ _ _ _ h'⟩

/-- The instances of `F` behind `S`, one simulator per instance, are realized at distance `0`
by the instances of `F` behind the one simulator `S.pow n`. -/
theorem QSimObj.pow_attach_realizes (S : QSimObj E O EG OG d) (F : QSysObj EG OG d) (idle : E)
    {o : O} (h : (S.attach F).sys.IdleAt idle o) (n : ℕ) :
    QRealizesQB (QSysObj.pow (S.attach F) n).sys ((S.pow n).attach (QSysObj.pow F n)).sys
      fun _ _ _ _ _ => 0 := by
  induction n with
  | zero => exact QRealizesQB.refl _
  | succ n ih =>
    obtain ⟨o₁, h₁⟩ := QSysObj.pow_idleAt (S.attach F) idle h n
    obtain ⟨o₂, h₂⟩ := QSimObj.pow_attach_idleAt S F idle h n
    have hl := QRealizesQB.par_left (S.attach F).sys (SumPow.idle idle n) h₁ h₂ ih
    have hr := QSimQ.par_attachQ_realizes (S.pow n).sim S.sim (QSysObj.pow F n).sys F.sys
    exact fun K _ _ ζ Z => ((hl.trans hr) K ζ Z).trans (le_of_eq (add_zero _))

/-- **One simulator for `n + 1` quantum instances** (Unruh, Theorem 13, simulator form, fixed
number of instances). If `R` realizes `F` behind the simulator `S` with bound `b`, the real
system and the simulated ideal system idle at `idle`, then `n + 1` instances of `R` realize
`n + 1` instances of `F` behind the one simulator `S.pow n`, with `powBound`. -/
theorem QRealizesSimQB.pow {R : QSysObj E O d} {F : QSysObj EG OG d} (S : QSimObj E O EG OG d)
    (idle : E) {o o' : O} (hR : R.sys.IdleAt idle o) (hSF : (S.attach F).sys.IdleAt idle o')
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesSimQB R.sys F.sys S.sim b) (n : ℕ) :
    QRealizesSimQB (QSysObj.pow R n).sys (QSysObj.pow F n).sys (S.pow n).sim
      (powBound R (S.attach F) idle b n) := by
  rw [QRealizesSimQB_iff_attachQ] at h ⊢
  have h₁ := QRealizesQB.pow (X := R) (X' := S.attach F) idle hR hSF h n
  have h₂ := QSimObj.pow_attach_realizes S F idle hSF n
  exact fun K _ _ ζ Z => ((h₁.trans h₂) K ζ Z).trans (le_of_eq (add_zero _))

/-- The identity simulator with its register. -/
noncomputable def QSimObj.id : QSimObj E O E O d := ⟨Unit, Unit, QSimQ.id⟩

/-- Non-vacuity: the hypotheses hold at the identity simulator, one for all instances. -/
example (R : QSysObj E O d) (idle : E) {o : O} (hR : R.sys.IdleAt idle o)
    (hI : (QSimObj.id.attach R).sys.IdleAt idle o) (n : ℕ) :
    QRealizesSimQB (QSysObj.pow R n).sys (QSysObj.pow R n).sys (QSimObj.id.pow n).sim
      (powBound R (QSimObj.id.attach R) idle (fun _ _ _ _ _ => 0) n) :=
  QRealizesSimQB.pow _ idle hR hI ((QRealizesQB_iff_simQB_id _ _ _).1 (QRealizesQB.refl _)) n

end CatCrypt.Quantum.ReactiveUC
