/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConc
public import CatCryptCore.Crypto.Choreography.InstrChoreoQuantum
public import CatCryptCore.Crypto.Choreography.InstrChoreoClassical

/-!
# Concurrent, adversarial projection over an instrument monad: the two instances

The classical and the quantum instance of the projection theorem of
`CatCrypt.Crypto.Choreography.InstrChoreoConc`. A step relation `StepRelH` between two systems
over `SPComp` gives realization at distance `0` with the forwarding simulator; between two
systems over subinstruments it gives step equivalence of quantum reactive systems.

## Main definitions

* `SysH.toSys`, `SysH.toQRSys`: a system over `SPComp` as a system of `UCTransparent`, a
  system over subinstruments as a quantum reactive system.
* `pairSys`: the quantum reactive system on the pairs of related states of a step relation.

## Main results

* `realizes_of_stepRelH`: at `SPComp` a step relation gives `UCTransparent.Realizes` at
  distance `0`.
* `stepEq_of_stepRelH`: at subinstruments a step relation gives `QRSys.StepEq`.
* `cDistSys_realizes_conc`, `qDistSys_stepEq_conc`: the projection theorem (Acay, Gancher,
  Recto, Myers, CSF 2024, Thm VII.1, without conditionals) at the two instances.

## References

* C. Acay, J. Gancher, R. Recto, A. Myers, *Secure synthesis of distributed cryptographic
  applications*, CSF 2024, Thm VII.1.
* D. Unruh, *Universally composable quantum multi-party computation*, EUROCRYPT 2010: the
  quantum network adversary and perfect emulation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Elgot

variable {τ υ ζ E O : Type}

/-! ## The classical instance of a step relation -/

/-- The system of `UCTransparent` with the steps of a system over `SPComp`. -/
noncomputable def SysH.toSys (X : SysH SPComp τ E O) : UCTransparent.Sys τ E O :=
  ⟨X.init, fun t e => Prod.swap <$> (X.step e).run t⟩

/-- Runs of two systems over `SPComp` from states related by a step relation have equal
views. -/
theorem map_fst_loop_of_stepRelH {X : SysH SPComp τ E O} {Y : SysH SPComp υ E O}
    {rel : τ → υ → Prop} (h : StepRelH X Y rel) (bad : τ → Bool) (bad' : υ → Bool)
    (Z : UCTransparent.Strat ζ E O) :
    ∀ n z t u b b', rel t u →
      SPComp.map Prod.fst (UCTransparent.loop X.toSys bad Z n (z, t, b)) =
        SPComp.map Prod.fst (UCTransparent.loop Y.toSys bad' Z n (z, u, b')) := by
  intro n
  induction n with
  | zero => intro z t u b b' _; simp [UCTransparent.loop, SPComp.map]
  | succ n ih =>
    intro z t u b b' hr
    simp only [UCTransparent.loop, SPComp.map, SPComp.bind_assoc] at ih ⊢
    congr 1; funext a
    obtain ⟨ι, m, o, t', u', h1, h2, h3⟩ := h t u a.2 hr
    have e1 : X.toSys.step t a.2 = SPComp.bind m fun i => SPComp.pure (t' i, o i) := by
      simp only [SysH.toSys, h1, map_bind, map_pure, Prod.swap_prod_mk]; rfl
    have e2 : Y.toSys.step u a.2 = SPComp.bind m fun i => SPComp.pure (u' i, o i) := by
      simp only [SysH.toSys, h2, map_bind, map_pure, Prod.swap_prod_mk]; rfl
    rw [e1, e2]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext i
    congr 1; funext z'
    exact ih _ _ _ _ _ (h3 i)

/-- **The classical instance of a step relation**: realization at distance `0`. -/
theorem realizes_of_stepRelH {X : SysH SPComp τ E O} {Y : SysH SPComp υ E O}
    {rel : τ → υ → Prop} (h0 : rel X.init Y.init) (h : StepRelH X Y rel) :
    UCTransparent.Realizes X.toSys Y.toSys (fun _ _ => 0) := by
  intro ζ
  have hv : (UCTransparent.view X.toSys : UCTransparent.Strat ζ E O → SPComp ζ) =
      UCTransparent.view Y.toSys := by
    funext Z
    unfold UCTransparent.view UCTransparent.run
    exact map_fst_loop_of_stepRelH h _ _ Z _ _ _ _ _ _ h0
  rw [hv]
  exact UCConcrete.DistC.refl _

/-! ## The quantum instance of a step relation -/

section Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

variable {R : Type} [Fintype R]

/-- The quantum reactive system with the steps of a system over subinstruments. -/
noncomputable def SysH.toQRSys (X : SysH (SubInstrument R R) τ E O) : QRSys R τ E O :=
  ⟨X.init, fun t e => Prod.swap <$> (X.step e).run t⟩

/-- The quantum reactive system on the pairs of related states of a step relation: a step runs
the common computation of the two systems. -/
noncomputable def pairSys {X : SysH (SubInstrument R R) τ E O}
    {Y : SysH (SubInstrument R R) υ E O} {rel : τ → υ → Prop} (h0 : rel X.init Y.init)
    (h : StepRelH X Y rel) : QRSys R {p : τ × υ // rel p.1 p.2} E O :=
  ⟨⟨(X.init, Y.init), h0⟩, fun w e =>
    (h w.1.1 w.1.2 e w.2).choose_spec.choose.bind fun i =>
      SubInstrument.pure
        (⟨((h w.1.1 w.1.2 e w.2).choose_spec.choose_spec.choose_spec.choose i,
          (h w.1.1 w.1.2 e w.2).choose_spec.choose_spec.choose_spec.choose_spec.choose i),
          (h w.1.1 w.1.2 e w.2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
            i⟩,
        (h w.1.1 w.1.2 e w.2).choose_spec.choose_spec.choose i)⟩

/-- A step of the system on the related pairs and the steps of the two systems from the
components of the pair run one common computation. -/
theorem pairSys_step {X : SysH (SubInstrument R R) τ E O}
    {Y : SysH (SubInstrument R R) υ E O} {rel : τ → υ → Prop} (h0 : rel X.init Y.init)
    (h : StepRelH X Y rel) (w : {p : τ × υ // rel p.1 p.2}) (e : E) :
    ∃ (ι : Type) (m : SubInstrument R R ι) (o : ι → O) (t' : ι → τ) (u' : ι → υ)
      (h3 : ∀ i, rel (t' i) (u' i)),
      (pairSys h0 h).step w e =
        m.bind (fun i => SubInstrument.pure (⟨(t' i, u' i), h3 i⟩, o i)) ∧
      (X.step e).run w.1.1 = m >>= (fun i => pure (o i, t' i)) ∧
      (Y.step e).run w.1.2 = m >>= (fun i => pure (o i, u' i)) := by
  have hs := (h w.1.1 w.1.2 e w.2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, _, _, _, hs.2.2, rfl, hs.1, hs.2.1⟩

/-- The first projection is a step map from the system on the related pairs. -/
theorem pairSys_stepMap_fst {X : SysH (SubInstrument R R) τ E O}
    {Y : SysH (SubInstrument R R) υ E O} {rel : τ → υ → Prop} (h0 : rel X.init Y.init)
    (h : StepRelH X Y rel) : QRSys.StepMap (pairSys h0 h) X.toQRSys (fun w => w.1.1) where
  init_map := rfl
  step w e := by
    obtain ⟨ι, m, o, t', u', h3, hw, h1, -⟩ := pairSys_step h0 h w e
    rw [hw]
    simp [SysH.toQRSys, h1, SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]

/-- The second projection is a step map from the system on the related pairs. -/
theorem pairSys_stepMap_snd {X : SysH (SubInstrument R R) τ E O}
    {Y : SysH (SubInstrument R R) υ E O} {rel : τ → υ → Prop} (h0 : rel X.init Y.init)
    (h : StepRelH X Y rel) : QRSys.StepMap (pairSys h0 h) Y.toQRSys (fun w => w.1.2) where
  init_map := rfl
  step w e := by
    obtain ⟨ι, m, o, t', u', h3, hw, -, h2⟩ := pairSys_step h0 h w e
    rw [hw]
    simp [SysH.toQRSys, h2, SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]

/-- **The quantum instance of a step relation**: step equivalence, through the system on the
pairs of related states, which has step maps to both systems. -/
theorem stepEq_of_stepRelH {X : SysH (SubInstrument R R) τ E O}
    {Y : SysH (SubInstrument R R) υ E O} {rel : τ → υ → Prop} (h0 : rel X.init Y.init)
    (h : StepRelH X Y rel) :
    QRSys.StepEq (⟨τ, X.toQRSys⟩ : QRSys.Obj R E O) ⟨υ, Y.toQRSys⟩ :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (pairSys_stepMap_fst h0 h).stepEq) (pairSys_stepMap_snd h0 h).stepEq

end Quantum

/-! ## The projection theorem at the two instances -/

variable {P V : Type} [DecidableEq P] [DecidableEq V]

/-- The projection theorem at the classical instance: realization at distance `0`. -/
theorem cDistSys_realizes_conc (cap : Caps P) (c : List (CAct cSig P V)) (hc : NoSelf c)
    (σ : P → V → ℕ) :
    UCTransparent.Realizes (distSys cap c σ).toSys (concSys cap c σ).toSys (fun _ _ => 0) :=
  realizes_of_stepRelH (concRel_init cap c hc σ) (stepRelH_dist_conc cap c σ)

/-- The projection theorem for choreographies with conditionals at the classical instance:
realization at distance `0`. -/
theorem cDistSys_realizes_concC (cap : Caps P) (c : List (CStm cSig P V)) (hc : CStm.WFs c)
    (σ : P → V → ℕ) :
    UCTransparent.Realizes (distSysC cap c σ).toSys (concSysC cap c σ).toSys (fun _ _ => 0) :=
  realizes_of_stepRelH (concRel_initC cap c hc σ) (stepRelH_dist_concC cap c σ)

section QuantumInstance

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The projection theorem at the quantum instance: step equivalence. -/
theorem qDistSys_stepEq_conc (cap : Caps P) (c : List (CAct (qSig Q) P V)) (hc : NoSelf c)
    (σ : P → V → ℕ) :
    QRSys.StepEq (⟨_, (distSys cap c σ).toQRSys⟩ : QRSys.Obj _ (CEv (qSig Q) P) _)
      ⟨_, (concSys cap c σ).toQRSys⟩ :=
  stepEq_of_stepRelH (concRel_init cap c hc σ) (stepRelH_dist_conc cap c σ)

/-- The projection theorem for choreographies with conditionals at the quantum instance: step
equivalence. -/
theorem qDistSys_stepEq_concC (cap : Caps P) (c : List (CStm (qSig Q) P V))
    (hc : CStm.WFs c) (σ : P → V → ℕ) :
    QRSys.StepEq (⟨_, (distSysC cap c σ).toQRSys⟩ : QRSys.Obj _ (CEv (qSig Q) P) _)
      ⟨_, (concSysC cap c σ).toQRSys⟩ :=
  stepEq_of_stepRelH (concRel_initC cap c hc σ) (stepRelH_dist_concC cap c σ)

end QuantumInstance

end CatCrypt.Crypto.Choreography.Instr.Conc
