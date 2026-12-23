/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumRegState
public import Iris.Instances.IProp.Instance

@[expose] public section

set_option autoImplicit false

/-!
# The partial-state camera and its separating conjunction

A resource is a partial quantum state of unit trace on a register set
`S : Finset (Fin n)`, or the invalid element. Two resources compose when their
register sets are disjoint, by the Kronecker product over the disjoint union
(`QReg.kronU`); otherwise they compose to the invalid element. Each partial state
is compared with others through its cylinder extension `QReg.cyl`, the matrix on
all `n` qubits that reads only the qubits of `S`; on cylinders the Kronecker
product over a disjoint union is the entrywise (Hadamard) product, which gives
associativity and commutativity of the composition.

The camera is a discrete unital camera (`Iris.UCMRA`), so iris-lean's resource
BI `UPred (PCam n)` applies, and `QStGpreS` registers it in a functor list
`GF : BundledGFunctors` as `constOF (PCam n)`, the shape `ErrorCredit` uses for its
credit camera.

## Main definitions

* `QReg.PSt n` — unit-trace partial states with their register set.
* `QReg.PCam n` — the partial-state camera: `ok p` or `bot`.
* `QReg.ownSt S P` — ownership of a positive semidefinite unit-trace state on `S`
  satisfying `P`, in `UPred (PCam n)`.
* `QReg.QStGpreS`, `QReg.QStGS`, `QReg.qown` — the camera in `IProp GF`.

## Main results

* `QReg.PCam.op_assoc`, `QReg.PCam.op_comm`, `QReg.PCam.unit_op` — the camera laws.
* `QReg.ownM_kronU` — in `UPred (PCam n)`, ownership of `kronU ρ σ` on disjoint
  registers is the separating conjunction of the two ownerships.
* `QReg.qown_kronU` — the same in `IProp GF`.
* `QReg.qSep_embed` — at a resource whose register set is `S ∪ T`, the BI `∗` of
  `ownSt S P` and `ownSt T Q` is `qSep` of the unit-trace restrictions of `P` and
  `Q` on the state reindexed along `splitDims`.
-/

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-! ## Cylinder extensions -/

/-- The cylinder extension of a partial state: the matrix on all `n` qubits that
reads the qubits of `S` only. -/
def cyl (S : Finset (Fin n)) (ρ : QSt S) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ρ (fun i => x i.1) (fun i => y i.1)

/-- The cylinder extension of a register set is injective. -/
theorem cyl_injective (S : Finset (Fin n)) : Function.Injective (cyl S) := by
  intro ρ ρ' h
  let e : Basis S → (Fin n → Bool) := fun a j => if hj : j ∈ S then a ⟨j, hj⟩ else false
  have he : ∀ a : Basis S, (fun i : S => e a i.1) = a := fun a => by
    funext i
    simp [e, i.2]
  ext a b
  have := congrFun (congrFun h (e a)) (e b)
  simpa only [cyl, Matrix.of_apply, he] using this

/-- The cylinder of a Kronecker product over a disjoint union is the Hadamard product of the
cylinders. -/
theorem cyl_kronU (S T : Finset (Fin n)) (ρ : QSt S) (σ : QSt T) :
    cyl (S ∪ T) (kronU ρ σ) = Matrix.hadamard (cyl S ρ) (cyl T σ) := by
  ext x y
  rfl

/-! ## Unit-trace partial states -/

/-- A unit-trace partial state together with its register set. -/
structure PSt (n : ℕ) where
  /-- The register set. -/
  dom : Finset (Fin n)
  /-- The state on `dom`. -/
  st : QSt dom
  /-- The state has unit trace. -/
  trace_st : st.trace = 1

namespace PSt

/-- The cylinder extension of a partial state. -/
def c (p : PSt n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := cyl p.dom p.st

/-- Two partial states with equal register sets and equal cylinders are equal. -/
theorem ext_c {p q : PSt n} (hd : p.dom = q.dom) (hc : p.c = q.c) : p = q := by
  obtain ⟨S, ρ, hρ⟩ := p
  obtain ⟨T, σ, hσ⟩ := q
  simp only at hd
  subst hd
  have := cyl_injective S hc
  subst this
  rfl

/-- The state on the empty register set. -/
def unitSt : PSt n where
  dom := ∅
  st := Matrix.of fun _ _ => 1
  trace_st := by simp [Matrix.trace]

/-- The cylinder of the unit state is the all-ones matrix. -/
theorem c_unitSt : (unitSt : PSt n).c = Matrix.of fun _ _ => 1 := rfl

/-- A unit-trace state on the empty register set is the unit state. -/
theorem eq_unitSt_of_dom {p : PSt n} (hp : p.dom = ∅) : p = unitSt := by
  refine ext_c hp ?_
  obtain ⟨S, ρ, hρ⟩ := p
  simp only at hp
  subst hp
  have hu : ∀ a b : Basis (∅ : Finset (Fin n)), ρ a b = 1 := by
    intro a b
    have hab : ∀ c : Basis (∅ : Finset (Fin n)), c = a := fun c =>
      funext fun i => (Finset.notMem_empty _ i.2).elim
    rw [hab b]
    have ht : ρ.trace = ρ a a := by
      rw [Matrix.trace]
      exact Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
        (fun c _ hc => absurd (hab c) hc)
    rw [← ht, hρ]
  ext x y
  simp [c, cyl, hu, unitSt]

/-- The Kronecker product of partial states on disjoint register sets. -/
def mul (p q : PSt n) (h : Disjoint p.dom q.dom) : PSt n where
  dom := p.dom ∪ q.dom
  st := kronU p.st q.st
  trace_st := by rw [trace_kronU h, p.trace_st, q.trace_st, one_mul]

/-- The cylinder of a product of partial states is the Hadamard product of the cylinders. -/
theorem c_mul (p q : PSt n) (h : Disjoint p.dom q.dom) :
    (p.mul q h).c = Matrix.hadamard p.c q.c :=
  cyl_kronU _ _ _ _

/-- Composition of partial states on disjoint register sets is commutative. -/
theorem mul_comm (p q : PSt n) (h : Disjoint p.dom q.dom) :
    p.mul q h = q.mul p h.symm :=
  ext_c (Finset.union_comm _ _) (by rw [c_mul, c_mul, Matrix.hadamard_comm])

/-- Composition of partial states on pairwise disjoint register sets is associative. -/
theorem mul_assoc (p q r : PSt n) (h₁ : Disjoint p.dom q.dom)
    (h₂ : Disjoint (p.mul q h₁).dom r.dom) (h₃ : Disjoint q.dom r.dom)
    (h₄ : Disjoint p.dom (q.mul r h₃).dom) :
    (p.mul q h₁).mul r h₂ = p.mul (q.mul r h₃) h₄ :=
  ext_c (Finset.union_assoc _ _ _) (by rw [c_mul, c_mul, c_mul, c_mul, Matrix.hadamard_assoc])

/-- The unit state is a left identity for composition. -/
theorem unitSt_mul (p : PSt n) (h : Disjoint (unitSt : PSt n).dom p.dom) :
    unitSt.mul p h = p :=
  ext_c (Finset.empty_union _) (by
    ext x y
    simp [c_mul, c_unitSt, Matrix.hadamard])

end PSt

/-! ## The camera -/

/-- The partial-state camera: a unit-trace partial state, or the invalid element. -/
inductive PCam (n : ℕ) where
  | ok (p : PSt n)
  | bot

namespace PCam

/-- Composition: the Kronecker product when the register sets are disjoint. -/
def op : PCam n → PCam n → PCam n
  | ok p, ok q => if h : Disjoint p.dom q.dom then ok (p.mul q h) else bot
  | _, _ => bot

/-- The unit: the state on the empty register set. -/
def unit : PCam n := ok PSt.unitSt

/-- Validity: every partial state is valid; `bot` is not. -/
def Valid : PCam n → Prop
  | ok _ => True
  | bot => False

/-- Valid elements on disjoint register sets compose to the product state. -/
theorem op_ok_ok {p q : PSt n} (h : Disjoint p.dom q.dom) : op (ok p) (ok q) = ok (p.mul q h) := by
  simp [op, h]

/-- Valid elements on overlapping register sets compose to the invalid element. -/
theorem op_ok_ok_of_not {p q : PSt n} (h : ¬ Disjoint p.dom q.dom) : op (ok p) (ok q) = bot := by
  simp [op, h]

/-- The invalid element absorbs on the left. -/
@[simp] theorem op_bot_left (x : PCam n) : op bot x = bot := rfl

/-- The invalid element absorbs on the right. -/
@[simp] theorem op_bot_right (x : PCam n) : op x bot = bot := by
  cases x <;> rfl

/-- Composition of camera elements is commutative. -/
theorem op_comm (x y : PCam n) : op x y = op y x := by
  cases x with
  | bot => simp
  | ok p =>
    cases y with
    | bot => simp
    | ok q =>
      by_cases h : Disjoint p.dom q.dom
      · rw [op_ok_ok h, op_ok_ok h.symm, PSt.mul_comm]
      · rw [op_ok_ok_of_not h, op_ok_ok_of_not (fun h' => h h'.symm)]

/-- Composition of camera elements is associative. -/
theorem op_assoc (x y z : PCam n) : op x (op y z) = op (op x y) z := by
  cases x with
  | bot => simp
  | ok p =>
  cases y with
  | bot => simp
  | ok q =>
  cases z with
  | bot => simp
  | ok r =>
  by_cases hqr : Disjoint q.dom r.dom
  · rw [op_ok_ok hqr]
    by_cases hpq : Disjoint p.dom q.dom
    · rw [op_ok_ok hpq]
      by_cases hpqr : Disjoint (p.mul q hpq).dom r.dom
      · have h4 : Disjoint p.dom (q.mul r hqr).dom := by
          simp only [PSt.mul, Finset.disjoint_union_left, Finset.disjoint_union_right] at hpqr ⊢
          exact ⟨hpq, hpqr.1⟩
        rw [op_ok_ok hpqr, op_ok_ok h4, PSt.mul_assoc]
      · have h4 : ¬ Disjoint p.dom (q.mul r hqr).dom := by
          simp only [PSt.mul, Finset.disjoint_union_left, Finset.disjoint_union_right] at hpqr ⊢
          tauto
        rw [op_ok_ok_of_not hpqr, op_ok_ok_of_not h4]
    · have h4 : ¬ Disjoint p.dom (q.mul r hqr).dom := by
        simp only [PSt.mul, Finset.disjoint_union_right]
        tauto
      rw [op_ok_ok_of_not hpq, op_ok_ok_of_not h4]
      rfl
  · rw [op_ok_ok_of_not hqr, op_bot_right]
    by_cases hpq : Disjoint p.dom q.dom
    · have h4 : ¬ Disjoint (p.mul q hpq).dom r.dom := by
        simp only [PSt.mul, Finset.disjoint_union_left]
        tauto
      rw [op_ok_ok hpq, op_ok_ok_of_not h4]
    · rw [op_ok_ok_of_not hpq]
      rfl

/-- The unit is a left identity for composition. -/
theorem unit_op (x : PCam n) : op unit x = x := by
  cases x with
  | bot => rfl
  | ok p =>
    have h : Disjoint (PSt.unitSt : PSt n).dom p.dom := Finset.disjoint_empty_left _
    rw [unit, op_ok_ok h, PSt.unitSt_mul]

/-- The unit is a right identity for composition. -/
theorem op_unit (x : PCam n) : op x unit = x := by
  rw [op_comm, unit_op]

/-- If a composite is valid, its left factor is valid. -/
theorem valid_op_left (x y : PCam n) : Valid (op x y) → Valid x := by
  cases x with
  | bot => intro h; exact h
  | ok _ => intro _; trivial

/-- Composition to a partial state splits into two partial states on disjoint
register sets. -/
theorem op_eq_ok {x y : PCam n} {r : PSt n} (h : op x y = ok r) :
    ∃ p q, ∃ hd : Disjoint p.dom q.dom, x = ok p ∧ y = ok q ∧ r = p.mul q hd := by
  cases x with
  | bot => simp at h
  | ok p =>
  cases y with
  | bot => simp at h
  | ok q =>
  by_cases hd : Disjoint p.dom q.dom
  · rw [op_ok_ok hd] at h
    exact ⟨p, q, hd, rfl, rfl, (PCam.ok.inj h).symm⟩
  · rw [op_ok_ok_of_not hd] at h
    cases h

/-- The partial-state camera as a discrete ordered family of equivalences. -/
instance : COFE (PCam n) := COFE.ofDiscrete _
/-- The partial-state camera is discrete. -/
instance : OFE.Discrete (PCam n) := ⟨fun h => h⟩

/-- The partial-state camera is a camera with the composition `op`. -/
instance : CMRA (PCam n) :=
  CMRA.ofDiscreteTotal (fun _ => unit) op Valid op_assoc op_comm unit_op
    (fun _ => rfl) (fun _ _ _ => ⟨unit, (unit_op unit).symm⟩) valid_op_left

/-- The partial-state camera is unital, with the unit state on the empty register set. -/
instance : UCMRA (PCam n) where
  unit := unit
  unit_valid := trivial
  unit_left_id := unit_op _
  pcore_unit := rfl

/-- The camera composition `•` is `op`. -/
theorem cmra_op_eq (x y : PCam n) : x • y = op x y := rfl

end PCam

/-! ## Ownership in `UPred (PCam n)` -/

open PCam in
/-- Ownership of the Kronecker product on disjoint registers is the separating
conjunction of the two ownerships. -/
theorem ownM_kronU {p q : PSt n} (h : Disjoint p.dom q.dom) :
    UPred.ownM (ok (p.mul q h)) ⊣⊢ UPred.ownM (ok p) ∗ UPred.ownM (ok q) := by
  rw [← op_ok_ok h]
  exact UPred.ownM_op _ _

/-- Ownership of a positive semidefinite unit-trace state on `S` satisfying `P`. -/
def ownSt (S : Finset (Fin n)) (P : QSt S → Prop) : UPred (PCam n) :=
  iprop(∃ ρ : QSt S, ∃ hρ : ρ.trace = 1,
    ⌜ρ.PosSemidef ∧ P ρ⌝ ∧ UPred.ownM (PCam.ok ⟨S, ρ, hρ⟩))

/-- Register-set bookkeeping for `qSep_embed`: if `S ∪ T` is the disjoint union of
`S ∪ C` and `T ∪ D` with `C` disjoint from `S`, then `C` and `D` are empty. -/
theorem dom_eq_empty_of_union {S T C D : Finset (Fin n)} (hSC : Disjoint S C)
    (hTD : Disjoint T D) (h : Disjoint (S ∪ C) (T ∪ D)) (he : S ∪ T = (S ∪ C) ∪ (T ∪ D)) :
    C = ∅ ∧ D = ∅ := by
  simp only [Finset.disjoint_left, Finset.ext_iff, Finset.mem_union] at hSC hTD h he
  constructor <;> refine Finset.eq_empty_of_forall_notMem fun i hi => ?_ <;> have := he i <;>
    have := h (a := i) <;> have := hSC (a := i) <;> have := hTD (a := i) <;> tauto

/-- `ownSt S P` holds at a resource that includes a positive semidefinite unit-trace
state on `S` satisfying `P`. -/
theorem ownSt_holds (S : Finset (Fin n)) (P : QSt S → Prop) (k : ℕ)
    (x : ValidAt (PCam n) k) :
    (ownSt S P).holds k x ↔
      ∃ ρ hρ, (ρ.PosSemidef ∧ P ρ) ∧ (PCam.ok ⟨S, ρ, hρ⟩ : PCam n) ≼{k} x.1 := by
  constructor
  · rintro ⟨_, ⟨ρ, rfl⟩, _, ⟨hρ, rfl⟩, hP, hown⟩
    exact ⟨ρ, hρ, hP, hown⟩
  · rintro ⟨ρ, hρ, hP, hown⟩
    exact ⟨_, ⟨ρ, rfl⟩, _, ⟨hρ, rfl⟩, hP, hown⟩

/-- The all-ones matrix is the unit of the Hadamard product. -/
theorem hadamard_ones {α : Type} (A : Matrix α α ℂ) :
    Matrix.hadamard A (Matrix.of fun _ _ => (1 : ℂ)) = A := by
  ext i j
  simp [Matrix.hadamard]

/-- **`qSep_embed`**: at a resource whose register set is `S ∪ T`, the BI `∗` of
`ownSt S P` and `ownSt T Q` holds exactly when the state is a Kronecker product of
positive semidefinite unit-trace factors satisfying `P` and `Q`; after reindexing
along `toFin` and `splitDims`, this is the existing `qSep`. -/
theorem qSep_embed {S T : Finset (Fin n)} (h : Disjoint S T) (P : QSt S → Prop)
    (Q : QSt T → Prop) (k : ℕ) (τ : QSt (S ∪ T)) (hτ : τ.trace = 1)
    (hv : ✓{k} (PCam.ok ⟨S ∪ T, τ, hτ⟩ : PCam n)) :
    (iprop(ownSt S P ∗ ownSt T Q)).holds k ⟨PCam.ok ⟨S ∪ T, τ, hτ⟩, hv⟩ ↔
      qSep (fun A => ((toFin S).symm A).trace = 1 ∧ P ((toFin S).symm A))
        (fun B => ((toFin T).symm B).trace = 1 ∧ Q ((toFin T).symm B))
        (qReindex (splitDims h) (toFin (S ∪ T) τ)) := by
  rw [← sepU_iff_qSep h (fun ρ => ρ.trace = 1 ∧ P ρ) (fun σ => σ.trace = 1 ∧ Q σ)]
  constructor
  · rintro ⟨x1, x2, H, h1, h2⟩
    rw [ownSt_holds] at h1 h2
    obtain ⟨ρ, hρ, ⟨hρp, hP⟩, c, hc⟩ := h1
    obtain ⟨σ, hσ, ⟨hσp, hQ⟩, d, hd⟩ := h2
    have H' : PCam.op x1 x2 = PCam.ok ⟨S ∪ T, τ, hτ⟩ := H.symm
    obtain ⟨p, q, hpq, rfl, rfl, hr⟩ := PCam.op_eq_ok H'
    have hc' : PCam.op (PCam.ok ⟨S, ρ, hρ⟩) c = PCam.ok p := hc.symm
    have hd' : PCam.op (PCam.ok ⟨T, σ, hσ⟩) d = PCam.ok q := hd.symm
    obtain ⟨p1, c1, hpc, e1, rfl, rfl⟩ := PCam.op_eq_ok hc'
    obtain ⟨q1, d1, hqd, e2, rfl, rfl⟩ := PCam.op_eq_ok hd'
    cases PCam.ok.inj e1
    cases PCam.ok.inj e2
    have hdom : S ∪ T = (S ∪ c1.dom) ∪ (T ∪ d1.dom) := congrArg PSt.dom hr
    obtain ⟨hc0, hd0⟩ := dom_eq_empty_of_union hpc hqd hpq hdom
    have hcy := congrArg PSt.c hr
    rw [PSt.c_mul, PSt.c_mul, PSt.c_mul, PSt.eq_unitSt_of_dom hc0, PSt.eq_unitSt_of_dom hd0,
      PSt.c_unitSt, hadamard_ones, hadamard_ones] at hcy
    exact ⟨ρ, σ, hρp, hσp, cyl_injective _ (hcy.trans (cyl_kronU S T ρ σ).symm),
      ⟨hρ, hP⟩, ⟨hσ, hQ⟩⟩
  · rintro ⟨ρ, σ, hρp, hσp, rfl, ⟨hρ, hP⟩, ⟨hσ, hQ⟩⟩
    refine ⟨PCam.ok ⟨S, ρ, hρ⟩, PCam.ok ⟨T, σ, hσ⟩, ?_, ?_, ?_⟩
    · show PCam.ok _ = PCam.op _ _
      rw [PCam.op_ok_ok h]
      rfl
    · rw [ownSt_holds]
      exact ⟨ρ, hρ, ⟨hρp, hP⟩, PCam.unit, (PCam.op_unit _).symm⟩
    · rw [ownSt_holds]
      exact ⟨σ, hσ, ⟨hσp, hQ⟩, PCam.unit, (PCam.op_unit _).symm⟩

/-! ## The camera in `IProp GF` -/

/-- `GF` contains the partial-state camera on `n` qubits. -/
class QStGpreS (n : ℕ) (GF : BundledGFunctors) where
  /-- The camera's entry in `GF`. -/
  qst_elem : ElemG GF (constOF (PCam n))

attribute [reducible, instance] QStGpreS.qst_elem

/-- Partial-state ghost state: the camera with a fixed ghost name. -/
class QStGS (n : ℕ) (GF : BundledGFunctors) extends QStGpreS n GF where
  /-- The ghost name of the quantum state. -/
  qst_name : GName

/-- Ownership of the unit-trace partial state `p` in `IProp GF`. -/
def qown {GF : BundledGFunctors} [Q : QStGS n GF] (p : PSt n) : IProp GF :=
  iOwn (E := Q.qst_elem) Q.qst_name (PCam.ok p)

/-- Ownership of the Kronecker product on disjoint registers splits into the two
ownerships. -/
theorem qown_kronU {GF : BundledGFunctors} [QStGS n GF] {p q : PSt n}
    (h : Disjoint p.dom q.dom) :
    qown (GF := GF) (p.mul q h) ⊣⊢ qown p ∗ qown q := by
  unfold qown
  rw [← PCam.op_ok_ok h]
  exact iOwn_op

end CatCrypt.Crypto.IrisBridge.QReg
