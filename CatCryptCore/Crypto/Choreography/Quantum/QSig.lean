/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCryptCore.Crypto.Choreography.InstrChoreo
public import CatCryptCore.Crypto.Choreography.Quantum.PlaceOnComm

/-!
# The instrument signature of the qubit register

The subinstruments on a qubit register, with the operations placed by framing, are an
instrument signature (`qSig`): footprints are sets of qubits and operations placed on disjoint
sets commute (`placeOn_comm`). A quantum choreography (`Quantum.QChoreo`) from given stores is
a parametric choreography over this signature (`ofQ`), with the stores threaded through the
continuations. Its centralised run is the parametric run, and its parametric projection at a
party reads the store of that party only, so it satisfies knowledge of choice.

## Main definitions

* `qSig`, `qOwn`: the instrument signature of the qubit register and linear qubit ownership
  as an ownership discipline.
* `ofQ`: a quantum choreography as a parametric choreography.

## Main results

* `run_ofQ`: the parametric run of a quantum choreography is its centralised run.
* `owned_ofQ`: a well-owned quantum choreography is well owned in `qOwn`.
* `proj_ofQ_congr`, `proj_ofQ_const`: the projection at a party depends on its own store only.
* `known_ofQ`: every quantum choreography satisfies knowledge of choice.
* `ioFree_ofQ`: a quantum choreography has no external output.

## References

* F. Montesi, *Introduction to Choreographies*, Cambridge University Press 2023, ch. 4 and 6:
  knowledge of choice.
* J. Paykin, Baldasty, J. Near, C. Skalka, Qoreo: locality of quantum operations
  (`qSig`) and linear ownership of qubits (`qOwn`, `owned_ofQ`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr

open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Crypto.Choreography.Quantum (QReg FReg placeOn QAct QChoreo WellOwned placeOn_comm)

variable {P Q V : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P] [DecidableEq V]

variable (Q) in
/-- The instrument signature of the qubit register: footprints are sets of qubits, an action
on `s` is a subinstrument on the register of `s`, placed by framing. -/
noncomputable def qSig : InstrSig (SubInstrument (QReg Q) (QReg Q)) where
  Foot := Finset Q
  Disj := Disjoint
  Act s := SubInstrument (FReg s) (FReg s) ℕ
  place := placeOn
  place_comm := placeOn_comm

/-- Unfolding lemma of `qSig`: an action is placed by `placeOn`. -/
@[simp] theorem qSig_place (s : Finset Q) (a : SubInstrument (FReg s) (FReg s) ℕ) :
    (qSig Q).place s a = placeOn s a := rfl

variable (P Q) in
/-- Linear qubit ownership as an ownership discipline: a state is an ownership map. -/
noncomputable def qOwn : OwnDisc (qSig Q) P where
  St := Q → P
  owns := fun own p (s : Finset Q) => ∀ q ∈ s, own q = p
  move := fun own r (s : Finset Q) q => if q ∈ s then r else own q
  disj := by
    intro st p q (s : Finset Q) (t : Finset Q) hpq hs ht
    exact Finset.disjoint_left.2 fun x hx hx' => hpq ((hs x hx).symm.trans (ht x hx'))

/-- A quantum choreography from the stores `σs` with controller `ctl` as a parametric
choreography: the stores are threaded through the continuations. -/
noncomputable def ofQ : QChoreo P Q V → (P → V → ℕ) → P → IChor (qSig Q) P (V → ℕ)
  | [], σs, ctl => .ret (σs ctl)
  | .op p s f x :: l, σs, _ => .op p s (f (σs p)) fun n =>
      ofQ l (Function.update σs p (Function.update (σs p) x n)) p
  | .comm p r x y :: l, σs, _ => .tell p r (σs p x) fun v =>
      ofQ l (Function.update σs r (Function.update (σs r) y v)) r
  | .qcomm p r qs :: l, σs, _ => .xfer p r qs (ofQ l σs r)

/-- The parametric run of a quantum choreography is its centralised run. -/
theorem run_ofQ (c : QChoreo P Q V) (σs : P → V → ℕ) (ctl : P) :
    (ofQ c σs ctl).run =
      (Quantum.run c σs ctl).bind fun r => SubInstrument.pure (r.1 r.2) := by
  induction c generalizing σs ctl with
  | nil => simp [ofQ, IChor.run, Quantum.run]
  | cons a l ih =>
    cases a with
    | op p s f x =>
      simp only [ofQ, IChor.run, Quantum.run, ih, SubInstrument.bind_assoc]
      rfl
    | comm p r x y => simp only [ofQ, IChor.run, Quantum.run, ih]
    | qcomm p r qs => simp only [ofQ, IChor.run, Quantum.run, ih]

/-- A well-owned quantum choreography is well owned in the ownership discipline `qOwn`. -/
theorem owned_ofQ (own : Q → P) (c : QChoreo P Q V) (h : WellOwned own c) (σs : P → V → ℕ)
    (ctl : P) : Owned (qOwn P Q) own (ofQ c σs ctl) := by
  induction h generalizing σs ctl with
  | nil own => exact .ret _ _
  | cons own a l ha _ ih =>
    cases a with
    | op p s f x => exact .op _ _ _ _ _ ha fun n => ih _ _
    | comm p r x y => exact .tell _ _ _ _ _ fun n => ih _ _
    | qcomm p r qs => exact .xfer _ _ _ _ _ ha (ih _ _)

/-- The parametric projection of a quantum choreography at a party depends on the store of
that party only. With the controller at the actor of the next action, this is the invariance
that knowledge of choice asks of the parties that do not learn an outcome. -/
theorem proj_ofQ_congr (p : P) (l : QChoreo P Q V) (σs σs' : P → V → ℕ) (c : P)
    (h : σs p = σs' p) : proj p (ofQ l σs c) c = proj p (ofQ l σs' c) c := by
  induction l generalizing σs σs' c with
  | nil =>
    rcases eq_or_ne p c with rfl | hc
    · simp [ofQ, proj, h]
    · simp [ofQ, proj, hc]
  | cons a l ih =>
    cases a with
    | op q s f x =>
      have h1 : ∀ n, proj p (ofQ l (Function.update σs q (Function.update (σs q) x n)) q) q =
          proj p (ofQ l (Function.update σs' q (Function.update (σs' q) x n)) q) q := by
        intro n
        refine ih _ _ q ?_
        grind
      rcases eq_or_ne p q with rfl | hq
      · simp [ofQ, proj, h]
        grind
      · simp [ofQ, proj, h1, hq]
    | comm q r x y =>
      have h1 : ∀ n, proj p (ofQ l (Function.update σs r (Function.update (σs r) y n)) r) r =
          proj p (ofQ l (Function.update σs' r (Function.update (σs' r) y n)) r) r := by
        intro n
        refine ih _ _ r ?_
        grind
      rcases eq_or_ne p q with rfl | hq
      · simp [ofQ, proj, h1, h]
      · simp [ofQ, proj, h1, hq]
    | qcomm q r qs =>
      simp [ofQ, proj, ih σs σs' r h]

/-- The parametric projection of a quantum choreography at party `p` is its projection from
the stores that all equal the store of `p`. -/
theorem proj_ofQ_const (p : P) (l : QChoreo P Q V) (σs : P → V → ℕ) (c : P) :
    proj p (ofQ l σs c) c = proj p (ofQ l (fun _ => σs p) c) c :=
  proj_ofQ_congr p l _ _ c rfl

/-- **Knowledge of choice holds for every quantum choreography**: the continuation after an
outcome or a told value differs in the store of the party that learns it only, and the
projection at another party does not read that store. -/
theorem known_ofQ (c : QChoreo P Q V) (σs : P → V → ℕ) (ctl : P) : (ofQ c σs ctl).Known := by
  induction c generalizing σs ctl with
  | nil => exact .ret _
  | cons a l ih =>
    cases a with
    | op p s f x =>
      refine .op _ _ _ _ (fun n => ih _ _) fun q hq n => ?_
      exact proj_ofQ_congr q l _ _ p (by simp [Function.update_of_ne hq])
    | comm p r x y =>
      refine .tell _ _ _ _ (ih _ _) fun q _ hq => ?_
      exact proj_ofQ_congr q l _ _ r (by simp [Function.update_of_ne hq])
    | qcomm p r qs => exact .xfer _ _ _ _ (ih _ _)

/-- A quantum choreography has no external output. -/
theorem ioFree_ofQ (c : QChoreo P Q V) (σs : P → V → ℕ) (ctl : P) : (ofQ c σs ctl).IOFree := by
  induction c generalizing σs ctl with
  | nil => exact .ret _
  | cons a l ih =>
    cases a with
    | op p s f x => exact .op _ _ _ _ fun n => ih _ _
    | comm p r x y => exact .tell _ _ _ _ (ih _ _)
    | qcomm p r qs => exact .xfer _ _ _ _ (ih _ _)

end CatCrypt.Crypto.Choreography.Instr
