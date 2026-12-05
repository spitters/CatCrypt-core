/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CellMono

/-!
# Tests of the monotonicity check of cells

A signature with Booleans, replication indices and finite sets of indices, and three designated
cells shaped like the cells of the SCKA game: `Challenged` (cell 0, grown by insertion of an
epoch), `Exposed` (cell 1, grown by union) and a bad flag (cell 2, set to true). The check
`Body.monoB` accepts the writes of these shapes and of undesignated cells, and refuses a plain
overwrite, an insertion whose old value is at the wrong position, and a flag written by a
non-constant term. Three growth facts follow from `Body.run_recall` and `MonoSpec.stable_cell`:
the bad flag stays true, `Challenged` only grows, and an epoch of `Exposed` stays in it.

## Main results

* `monoSig`, `monoSpec` — the signature and the monotone cells.
* `chalB`, `expB`, `badB`, `allB` — checked bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CellMonoTest

/-- Type codes of the fixture. -/
inductive MonoTy
  /-- Booleans. -/
  | bool
  /-- Replication indices and epochs. -/
  | idx
  /-- Finite sets of epochs. -/
  | eset
  deriving DecidableEq

/-- Carriers of the fixture. -/
def monoCar : MonoTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .eset => Finset ℕ

instance (t : MonoTy) : DecidableEq (monoCar t) := by
  cases t <;> unfold monoCar <;> infer_instance

instance (t : MonoTy) : Inhabited (monoCar t) := by
  cases t <;> unfold monoCar <;> infer_instance

/-- Function symbols of the fixture: insertion of an epoch, union, the constant `true`, and
membership. -/
inductive MonoFn
  /-- `ins(t, X)`: the set `X` with the epoch `t`. -/
  | ins
  /-- `union(X, Y)`. -/
  | union
  /-- The constant `true`. -/
  | tt
  /-- `mem(t, X)`. -/
  | mem
  deriving DecidableEq

/-- The default value: the Boolean `false`. -/
def dflt : (t : MonoTy) × monoCar t := ⟨.bool, false⟩

/-- A value read as a set of epochs; the empty set off the set type. -/
def asSet : (t : MonoTy) × monoCar t → Finset ℕ
  | ⟨.eset, x⟩ => x
  | _ => ∅

/-- A value read as an epoch; `0` off the index type. -/
def asIdx : (t : MonoTy) × monoCar t → ℕ
  | ⟨.idx, n⟩ => n
  | _ => 0

/-- A value read as a Boolean; `false` off the Boolean type. -/
def asBool : (t : MonoTy) × monoCar t → Bool
  | ⟨.bool, b⟩ => b
  | _ => false

/-- Interpretation of the function symbols. -/
def monoInterp : MonoFn → List ((t : MonoTy) × monoCar t) → (t : MonoTy) × monoCar t
  | .ins, vs => ⟨.eset, (insert (asIdx (vs.getD 0 dflt)) (asSet (vs.getD 1 dflt)) : Finset ℕ)⟩
  | .union, vs => ⟨.eset, (asSet (vs.getD 0 dflt) ∪ asSet (vs.getD 1 dflt) : Finset ℕ)⟩
  | .tt, _ => ⟨.bool, true⟩
  | .mem, vs => ⟨.bool, decide (asIdx (vs.getD 0 dflt) ∈ asSet (vs.getD 1 dflt))⟩

/-- The signature of the fixture. -/
noncomputable def monoSig : CvSig where
  Ty := MonoTy
  Car := monoCar
  dist := fun _ => PMF.pure default
  Fn := MonoFn
  dom := fun
    | .ins | .mem => [.idx, .eset]
    | .union => [.eset, .eset]
    | .tt => []
  cod := fun
    | .ins | .union => .eset
    | .tt | .mem => .bool
  interp := monoInterp
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The cell of the set `Challenged`. -/
def cChal : CellId := 0

/-- The cell of the set `Exposed`. -/
def cExp : CellId := 1

/-- The cell of the bad flag. -/
def cBad : CellId := 2

/-- The preorders of the cells: implication of the flag for the bad flag, inclusion of sets
otherwise. -/
def monoLe (c : CellId) (u v : Val monoSig) : Prop :=
  if c = cBad then asBool u = true → asBool v = true else asSet u ⊆ asSet v

/-- The monotone cells of the fixture: `Challenged` grown by `ins` (old value at position 1),
`Exposed` grown by `union` (old value at position 0), and the bad flag set by `tt`. -/
noncomputable def monoSpec : MonoSpec monoSig where
  cells := [cChal, cExp, cBad]
  le := monoLe
  refl c v := by
    unfold monoLe
    split_ifs <;> simp
  trans c u v w := by
    unfold monoLe
    split_ifs
    · exact fun h₁ h₂ h => h₂ (h₁ h)
    · exact fun h₁ h₂ => h₁.trans h₂
  ins c := if c = cChal then [(.ins, 1)] else if c = cExp then [(.union, 0)] else []
  ins_le c f p h vs := by
    split_ifs at h with h₁ h₂ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · obtain ⟨rfl, rfl⟩ := h
      subst h₁; unfold monoLe; simp only [show cChal ≠ cBad by decide, ↓reduceIte]
      exact Finset.subset_insert _ _
    · obtain ⟨rfl, rfl⟩ := h
      subst h₂; unfold monoLe; simp only [show cExp ≠ cBad by decide, ↓reduceIte]
      exact Finset.subset_union_left
  top c := if c = cBad then [.tt] else []
  top_le c f h u vs := by
    split_ifs at h with h₁
    · cases List.mem_singleton.1 h
      subst h₁
      unfold monoLe
      simp only [↓reduceIte]
      exact fun _ => rfl
    · simp at h

/-- `Challenged` grown by the epoch `t[]` when it is not yet in it. -/
noncomputable def chalB : Body monoSig (ImpSig.empty monoSig) :=
  .ite (.app MonoFn.mem [.var 3 [], .cell cChal]) .yield
    (.setCell cChal (.app MonoFn.ins [.var 3 [], .cell cChal]) (.ret [] 0))

/-- `Exposed` joined with the set `V[]`. -/
noncomputable def expB : Body monoSig (ImpSig.empty monoSig) :=
  .setCell cExp (.app MonoFn.union [.cell cExp, .var 4 []]) (.ret [] 0)

/-- The bad flag set to true. -/
noncomputable def badB : Body monoSig (ImpSig.empty monoSig) :=
  .setCell cBad (.app MonoFn.tt []) .yield

/-- The three writes in sequence, with an undesignated cell overwritten. -/
noncomputable def allB : Body monoSig (ImpSig.empty monoSig) :=
  .setCell 5 (.var 3 []) <|
  .setCell cExp (.app MonoFn.union [.cell cExp, .var 4 []]) <|
  .setCell cBad (.app MonoFn.tt []) <|
  .ite (.app MonoFn.mem [.var 3 [], .cell cChal]) .yield
    (.setCell cChal (.app MonoFn.ins [.var 3 [], .cell cChal]) (.ret [] 0))

example : chalB.monoB monoSpec = true := by decide
example : expB.monoB monoSpec = true := by decide
example : badB.monoB monoSpec = true := by decide
example : allB.monoB monoSpec = true := by decide

/-- A plain overwrite of `Challenged` is refused. -/
example : (Body.setCell cChal (.var 3 []) .yield :
    Body monoSig (ImpSig.empty monoSig)).monoB monoSpec = false := by decide

/-- An insertion with the old value at the wrong position is refused. -/
example : (Body.setCell cChal (.app MonoFn.ins [.cell cChal, .var 3 []]) .yield :
    Body monoSig (ImpSig.empty monoSig)).monoB monoSpec = false := by decide

/-- The bad flag written by a non-constant term is refused. -/
example : (Body.setCell cBad (.app MonoFn.mem [.var 3 [], .cell cChal]) .yield :
    Body monoSig (ImpSig.empty monoSig)).monoB monoSpec = false := by decide

variable (ρ : ParamVal) (ι : IdxEnv) (s : HSt monoSig) {o : Out monoSig} {s' : HSt monoSig}

/-- The bad flag stays true. -/
example (hr : (Prog.run (memH ρ) (allB.lower ρ ι) s).Returns (o, s'))
    (h : asBool (s.1.cell cBad) = true) : asBool (s'.1.cell cBad) = true :=
  Body.run_recall ρ (M := monoSpec) (P := fun m => asBool (m.cell cBad) = true) (by decide)
    (monoSpec.stable_cell (c := cBad) (by decide)
      fun _ _ hu hle => by simpa [monoSpec, monoLe] using hle hu) ι s h hr

/-- `Challenged` only grows. -/
example (hr : (Prog.run (memH ρ) (allB.lower ρ ι) s).Returns (o, s')) :
    asSet (s.1.cell cChal) ⊆ asSet (s'.1.cell cChal) :=
  Body.run_recall ρ (M := monoSpec) (P := fun m => asSet (s.1.cell cChal) ⊆ asSet (m.cell cChal))
    (by decide) (monoSpec.stable_cell (c := cChal) (Q := fun v => asSet (s.1.cell cChal) ⊆ asSet v)
      (by decide)
      fun _ _ hu hle => hu.trans (by simpa [monoSpec, monoLe, cChal, cBad] using hle))
    ι s subset_rfl hr

/-- An epoch of `Exposed` stays in it. -/
example (hr : (Prog.run (memH ρ) (allB.lower ρ ι) s).Returns (o, s')) (t : ℕ)
    (h : t ∈ asSet (s.1.cell cExp)) : t ∈ asSet (s'.1.cell cExp) :=
  Body.run_recall ρ (M := monoSpec) (P := fun m => t ∈ asSet (m.cell cExp)) (by decide)
    (monoSpec.stable_cell (c := cExp) (Q := fun v => t ∈ asSet v) (by decide)
      fun u v hu hle =>
        (show asSet u ⊆ asSet v by simpa [monoSpec, monoLe, cExp, cBad] using hle) hu)
    ι s h hr

end CatCrypt.GameLang.CellMonoTest
