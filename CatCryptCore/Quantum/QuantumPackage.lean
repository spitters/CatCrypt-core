/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QGameHops
public import CatCryptCore.Quantum.QCompCommute
public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumSep

/-!
# Quantum state-separating packages

A quantum package owns a set of quantum registers of a `D`-dimensional system and a classical
state. Each exported oracle is a program that applies completely positive instruments
(`CPComp`) to the owned registers, calls the oracles of an imported interface and updates the
classical state. Linking substitutes the exported oracles of one package for the imported calls
of another; it is defined when the owned register sets are disjoint, that is, when every
instrument on a register of the one package commutes with every instrument on a register of the
other (the program equation of `QCompCommute`). On a bipartite system `e * f` the two tensor
factors are disjoint registers, and the joint state of two packages owning them is the quantum
separating conjunction `qSep` of their states (the Kronecker product).

The laws of state-separating proofs hold for these packages: linking is composition of the
semantics, it is associative, parallel composition interchanges with linking, and the
advantage of an adversary against a linked game is the advantage of the reduction obtained by
linking the adversary with the front package. The distance hop of `QGameHops` is restated for a
key package followed by a fixed continuation.

## Main definitions

* `QIface`: an oracle interface; `QIface.sum`, `QIface.empty`, `QIface.oneShot`, `QIface.main`.
* `QReg`, `QReg.Disjoint`: a register of the system and disjointness of registers.
* `QProg`: programs over owned registers and an imported interface; `QProg.interp`.
* `QMonadHom`: monad morphisms, along which `interp` fuses (`QProg.interp_hom`).
* `QPkg`: a quantum package; `QPkg.sem`, `QPkg.link`, `QPkg.par`, `QPkg.play`.
* `tensorReg₁`, `tensorReg₂`: the two tensor factors of an `e * f`-dimensional system.

## Main results

* `QPkg.sem_link`: the semantics of a linked package is the composite of the semantics.
* `disjoint_tensorReg`: the tensor factors are disjoint registers.
* `qSep_tensorReg₁_lift`, `qSep_tensorReg₂_lift`: an instrument of one package keeps the
  `qSep` component of the other.
* `QPkg.qGameAdvBound_thenRun_of_cpSdist_le`: the distance hop for a key package.

## References

* Brzuska, Delignat-Lavaud, Fournet, Kohbrok, Kohlweiss, *State Separation for Code-Based
  Game-Playing Proofs*, ASIACRYPT 2018.

Search words: quantum package, SSP, state separation, linking, interchange law, reduction
lemma, quantum register, Kronecker, separating conjunction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QuantumPackage

open CatCrypt.Crypto.UCMonad.CPCompUC

universe u v

/-! ## Interfaces and registers -/

/-- An oracle interface: query names `Q`, each with an answer type `A q`. -/
structure QIface where
  /-- The queries. -/
  Q : Type
  /-- The answer type of each query. -/
  A : Q → Type

/-- The disjoint union of two interfaces. -/
abbrev QIface.sum (I J : QIface) : QIface where
  Q := I.Q ⊕ J.Q
  A := Sum.elim I.A J.A

/-- The interface with no query. -/
abbrev QIface.empty : QIface where
  Q := Empty
  A := fun _ => Unit

/-- The interface with one query for each `x : hon`, answered in `β`. -/
abbrev QIface.oneShot (hon β : Type) : QIface where
  Q := hon
  A := fun _ => β

/-- The interface of a game: one query for each honest input, answered by the outcome. -/
abbrev QIface.main (hon : Type) : QIface := QIface.oneShot hon Bool

/-- A quantum register of a `D`-dimensional system: its dimension and the lifting of an
instrument on the register to the whole system. -/
structure QReg (D : ℕ) where
  /-- The dimension of the register. -/
  dim : ℕ
  /-- The instrument on the whole system that applies an instrument to the register. -/
  lift : (β : Type) → CPComp dim β → CPComp D β

variable {D : ℕ}

/-- Two registers are disjoint when every instrument on the one commutes with every instrument
on the other. -/
def QReg.Disjoint (r₁ r₂ : QReg D) : Prop :=
  ∀ (β γ : Type) (C : CPComp r₁.dim β) (C' : CPComp r₂.dim γ),
    (r₁.lift β C >>= fun b => r₂.lift γ C' >>= fun c => pure (b, c))
      = (r₂.lift γ C' >>= fun c => r₁.lift β C >>= fun b => pure (b, c))

/-- Disjointness of registers is symmetric. -/
theorem QReg.Disjoint.symm {r₁ r₂ : QReg D} (h : r₁.Disjoint r₂) : r₂.Disjoint r₁ := by
  intro β γ C C'
  have h' := congrArg (fun x => Prod.swap <$> x) (h γ β C' C)
  simpa only [map_bind, map_pure, Prod.swap_prod_mk] using h'.symm

/-- Two register sets are disjoint when each register of the one is disjoint from each register
of the other. -/
def RegsDisjoint (R₁ R₂ : Set (QReg D)) : Prop :=
  ∀ r₁ ∈ R₁, ∀ r₂ ∈ R₂, r₁.Disjoint r₂

/-- The union of pairwise disjoint register sets that are disjoint from each other is pairwise
disjoint. -/
theorem pairwise_union_of_regsDisjoint {R₁ R₂ : Set (QReg D)}
    (h₁ : R₁.Pairwise QReg.Disjoint) (h₂ : R₂.Pairwise QReg.Disjoint)
    (h : RegsDisjoint R₁ R₂) : (R₁ ∪ R₂).Pairwise QReg.Disjoint :=
  Set.pairwise_union.mpr ⟨h₁, h₂, fun a ha b hb _ => ⟨h a ha b hb, (h a ha b hb).symm⟩⟩

/-! ## Programs -/

/-- Programs over the registers `R` of a `D`-dimensional system that call the interface `I`:
return a value, apply an instrument to a register of `R`, or call an imported oracle. -/
inductive QProg (D : ℕ) (R : Set (QReg D)) (I : QIface) (α : Type) : Type 1 where
  /-- Return a value. -/
  | ret (a : α) : QProg D R I α
  /-- Apply the instrument `C` to the register `r` and continue with its outcome. -/
  | op {β : Type} (r : R) (C : CPComp r.1.dim β) (k : β → QProg D R I α) : QProg D R I α
  /-- Call the imported oracle `q` and continue with its answer. -/
  | call (q : I.Q) (k : I.A q → QProg D R I α) : QProg D R I α

namespace QProg

variable {R R' : Set (QReg D)} {I J : QIface} {α β γ : Type}

/-- Sequencing of programs. -/
def bind : QProg D R I α → (α → QProg D R I β) → QProg D R I β
  | ret a, f => f a
  | op r C k, f => op r C fun b => bind (k b) f
  | call q k, f => call q fun x => bind (k x) f

instance : Monad (QProg D R I) where
  pure := ret
  bind := bind

/-- Unfolding lemma of `bind` at `ret`. -/
@[simp] theorem ret_bind_eq (a : α) (f : α → QProg D R I β) : (ret a >>= f) = f a := rfl

/-- Unfolding lemma of `bind` at `op`. -/
@[simp] theorem op_bind_eq {δ : Type} (r : R) (C : CPComp r.1.dim δ) (k : δ → QProg D R I α)
    (f : α → QProg D R I β) : (op r C k >>= f) = op r C fun b => k b >>= f := rfl

/-- Unfolding lemma of `bind` at `call`. -/
@[simp] theorem call_bind_eq (q : I.Q) (k : I.A q → QProg D R I α) (f : α → QProg D R I β) :
    (call q k >>= f) = call q fun x => k x >>= f := rfl

theorem bind_ret_right (p : QProg D R I α) : p.bind ret = p := by
  induction p with
  | ret a => rfl
  | op r C k ih => simp only [bind, ih]
  | call q k ih => simp only [bind, ih]

theorem bind_assoc_eq (p : QProg D R I α) (f : α → QProg D R I β) (g : β → QProg D R I γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | op r C k ih => simp only [bind, ih]
  | call q k ih => simp only [bind, ih]

instance : LawfulMonad (QProg D R I) := LawfulMonad.mk'
  (id_map := fun p => bind_ret_right p)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc_eq)

/-- The interpretation of a program in a monad `M`, given the meaning of each instrument on a
register and of each imported call. -/
def interp {M : Type → Type u} [Monad M]
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β) (hcall : (q : I.Q) → M (I.A q)) :
    QProg D R I α → M α
  | ret a => pure a
  | op r C k => hop r _ C >>= fun b => interp hop hcall (k b)
  | call q k => hcall q >>= fun x => interp hop hcall (k x)

section Interp

variable {M : Type → Type u} [Monad M]
  (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β) (hcall : (q : I.Q) → M (I.A q))

/-- Unfolding lemma of `interp` at `pure`. -/
@[simp] theorem interp_pure (a : α) : (pure a : QProg D R I α).interp hop hcall = pure a := rfl

/-- Unfolding lemma of `interp` at `ret`. -/
@[simp] theorem interp_ret (a : α) : (ret a : QProg D R I α).interp hop hcall = pure a := rfl

/-- Unfolding lemma of `interp` at `op`. -/
@[simp] theorem interp_op {δ : Type} (r : R) (C : CPComp r.1.dim δ) (k : δ → QProg D R I α) :
    (op r C k).interp hop hcall = hop r δ C >>= fun b => (k b).interp hop hcall := rfl

/-- Unfolding lemma of `interp` at `call`. -/
@[simp] theorem interp_call (q : I.Q) (k : I.A q → QProg D R I α) :
    (call q k).interp hop hcall = hcall q >>= fun x => (k x).interp hop hcall := rfl

/-- Interpretation commutes with sequencing. -/
theorem interp_bind [LawfulMonad M] (p : QProg D R I α) (f : α → QProg D R I β) :
    (p >>= f).interp hop hcall = p.interp hop hcall >>= fun a => (f a).interp hop hcall := by
  induction p with
  | ret a => simp only [interp, ret_bind_eq, pure_bind]
  | op r C k ih => simp [ih]
  | call q k ih => simp [ih]

/-- Interpretation commutes with mapping. -/
theorem interp_map [LawfulMonad M] (p : QProg D R I α) (f : α → β) :
    (f <$> p).interp hop hcall = f <$> p.interp hop hcall := by
  rw [map_eq_bind_pure_comp, interp_bind, map_eq_bind_pure_comp]
  rfl

end Interp

end QProg

/-- A morphism of monads: a family of maps preserving `pure` and `bind`. -/
structure QMonadHom (M : Type → Type u) (N : Type → Type v) [Monad M] [Monad N] where
  /-- The map at each type. -/
  app : {α : Type} → M α → N α
  map_pure : ∀ {α : Type} (a : α), app (pure a) = pure a
  map_bind : ∀ {α β : Type} (x : M α) (f : α → M β),
    app (x >>= f) = app x >>= fun a => app (f a)

namespace QProg

variable {R R' : Set (QReg D)} {I J : QIface} {α β γ : Type}

/-- **Fusion.** A monad morphism after an interpretation is the interpretation by the composite
handlers. -/
theorem interp_hom {M : Type → Type u} {N : Type → Type v} [Monad M] [Monad N]
    (φ : QMonadHom M N) (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β)
    (hcall : (q : I.Q) → M (I.A q)) (p : QProg D R I α) :
    φ.app (p.interp hop hcall)
      = p.interp (fun r β C => φ.app (hop r β C)) (fun q => φ.app (hcall q)) := by
  induction p with
  | ret a => exact φ.map_pure a
  | op r C k ih => simp only [interp, φ.map_bind, ih]
  | call q k ih => simp only [interp, φ.map_bind, ih]

/-- Interpretation in a lawful monad as a monad morphism. -/
def interpHom {M : Type → Type u} [Monad M] [LawfulMonad M]
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β) (hcall : (q : I.Q) → M (I.A q)) :
    QMonadHom (QProg D R I) M where
  app p := p.interp hop hcall
  map_pure _ := rfl
  map_bind x f := interp_bind hop hcall x f

/-- Renaming: the registers are included in a larger set, and each call is replaced by a
program. -/
def rename (h : R ⊆ R') (g : (q : I.Q) → QProg D R' J (I.A q)) (p : QProg D R I α) :
    QProg D R' J α :=
  p.interp (fun r _ C => op ⟨r.1, h r.2⟩ C ret) g

end QProg

open QProg

/-! ## Stateful implementations and the semantics of programs -/

/-- A stateful implementation of the interface `I` by instruments on the `D`-dimensional system
with classical state `T`. -/
abbrev QImpl (D : ℕ) (T : Type) (I : QIface) := (q : I.Q) → StateT T (CPComp D) (I.A q)

/-- The implementation of the empty interface. -/
def emptyImpl : QImpl D Unit QIface.empty := fun q => Empty.elim q

section Sem

variable {R R' : Set (QReg D)} {I J : QIface} {α β : Type}

/-- The semantics of a program against a stateful implementation of its imports: each
instrument is lifted from its register to the system. -/
def run {T : Type} (p : QProg D R I α) (impl : QImpl D T I) : StateT T (CPComp D) α :=
  p.interp (fun r β C => StateT.lift (r.1.lift β C)) impl

/-- Running a stateful program `x : StateT S (QProg …)` against an implementation with state
`T`, in a monad `M` that gives the meaning `hop` of the instruments. -/
def stApp {M : Type → Type u} [Monad M] {S T : Type}
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β)
    (impl : (q : I.Q) → StateT T M (I.A q)) (x : StateT S (QProg D R I) α) :
    StateT (S × T) M α :=
  fun st => (fun p => (p.1.1, (p.1.2, p.2))) <$>
    ((x.run st.1).interp (fun r β C => StateT.lift (hop r β C)) impl).run st.2

/-- Unfolding lemma of `stApp`. -/
theorem stApp_run {M : Type → Type u} [Monad M] {S T : Type}
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β)
    (impl : (q : I.Q) → StateT T M (I.A q)) (x : StateT S (QProg D R I) α) (st : S × T) :
    (stApp hop impl x).run st = (fun p => (p.1.1, (p.1.2, p.2))) <$>
      ((x.run st.1).interp (fun r β C => StateT.lift (hop r β C)) impl).run st.2 := rfl

/-- The semantics of a program with the classical state `S` passed along: running a stateful
program `x : StateT S (QProg …)` against an implementation with state `T` gives a stateful
computation with state `S × T`. This is a morphism of monads, built from an arbitrary meaning
`hop` of the instruments in a lawful monad `M`. -/
def stHom {M : Type → Type u} [Monad M] [LawfulMonad M] {S T : Type}
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β)
    (impl : (q : I.Q) → StateT T M (I.A q)) :
    QMonadHom (StateT S (QProg D R I)) (StateT (S × T) M) where
  app x := stApp hop impl x
  map_pure a := by
    refine StateT.ext fun st => ?_
    simp only [stApp_run, StateT.run_pure, interp_pure, map_pure]
  map_bind x f := by
    refine StateT.ext fun st => ?_
    simp only [stApp_run, StateT.run_bind, interp_bind, map_bind, bind_map_left]

/-- Unfolding lemma of `stHom`. -/
@[simp] theorem stHom_app {M : Type → Type u} [Monad M] [LawfulMonad M] {S T : Type}
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β)
    (impl : (q : I.Q) → StateT T M (I.A q)) (x : StateT S (QProg D R I) α) :
    (stHom hop impl).app x = stApp hop impl x := rfl

variable {T T' : Type}

/-- Unfolding lemma of `run` at `ret`. -/
@[simp] theorem run_ret (a : α) (impl : QImpl D T I) :
    run (ret a : QProg D R I α) impl = pure a := rfl

/-- Unfolding lemma of `run` at `op`. -/
@[simp] theorem run_op {δ : Type} (r : R) (C : CPComp r.1.dim δ) (k : δ → QProg D R I α)
    (impl : QImpl D T I) :
    run (op r C k) impl = StateT.lift (r.1.lift δ C) >>= fun b => run (k b) impl := rfl

/-- Unfolding lemma of `run` at `call`. -/
@[simp] theorem run_call (q : I.Q) (k : I.A q → QProg D R I α) (impl : QImpl D T I) :
    run (call q k) impl = impl q >>= fun x => run (k x) impl := rfl

/-- Running commutes with sequencing. -/
theorem run_bind (p : QProg D R I α) (f : α → QProg D R I β) (impl : QImpl D T I) :
    run (p >>= f) impl = run p impl >>= fun a => run (f a) impl :=
  interp_bind _ _ p f

/-- Running commutes with mapping. -/
theorem run_map (p : QProg D R I α) (f : α → β) (impl : QImpl D T I) :
    run (f <$> p) impl = f <$> run p impl :=
  interp_map _ _ p f

/-- Running a single call. -/
theorem run_call_ret (q : I.Q) (impl : QImpl D T I) :
    run (call q ret : QProg D R I (I.A q)) impl = impl q := by
  simp only [run_call, run_ret, bind_pure]

/-- Running a renamed program runs the original program against the renamed calls. -/
theorem run_rename (h : R ⊆ R') (g : (q : I.Q) → QProg D R' J (I.A q)) (p : QProg D R I α)
    (impl : QImpl D T J) :
    run (p.rename h g) impl = run p (fun q => run (g q) impl) := by
  have e := interp_hom (interpHom (fun r β C => StateT.lift (r.1.lift β C)) impl)
    (fun r _ C => op ⟨r.1, h r.2⟩ C ret) g p
  simp only [interpHom] at e
  exact e.trans (by simp [run])

/-- `impl'` simulates `impl` along the state map `f`: on the image of each state it returns
the same answers, and its new state is the image of the new state of `impl`. -/
def QImpl.Simulates (f : T → T') (impl : QImpl D T I) (impl' : QImpl D T' I) : Prop :=
  ∀ q t, (impl' q).run (f t) = Prod.map id f <$> (impl q).run t

/-- **Simulation is preserved by programs.** -/
theorem run_simulates {f : T → T'} {impl : QImpl D T I} {impl' : QImpl D T' I}
    (h : QImpl.Simulates f impl impl') (p : QProg D R I α) (t : T) :
    (run p impl').run (f t) = Prod.map id f <$> (run p impl).run t := by
  induction p generalizing t with
  | ret a => simp only [run_ret, StateT.run_pure, map_pure, Prod.map_apply, id_eq]
  | op r C k ih =>
    simp only [run_op, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ih, map_bind]
  | call q k ih =>
    simp only [run_call, StateT.run_bind, h q t, bind_map_left, Prod.map_fst, Prod.map_snd,
      id_eq, ih, map_bind]

end Sem

/-! ## Packages -/

/-- A **quantum package**: a classical state with an initial value, a pairwise disjoint set of
owned registers, and for each exported query a stateful program over the owned registers that
calls the imported interface `I`. -/
structure QPkg (D : ℕ) (I E : QIface) where
  /-- The classical state. -/
  S : Type
  /-- The initial classical state. -/
  init : S
  /-- The owned registers. -/
  regs : Set (QReg D)
  /-- The owned registers are pairwise disjoint. -/
  regs_disjoint : regs.Pairwise QReg.Disjoint
  /-- The exported oracles. -/
  oracle : (q : E.Q) → StateT S (QProg D regs I) (E.A q)

namespace QPkg

variable {I J K E E₁ E₂ I₁ I₂ J₁ J₂ : QIface} {T : Type}

/-- The semantics of a package against an implementation of its imports: an implementation of
its exports whose state pairs the package state with the state of the imports. -/
def sem (P : QPkg D I E) (impl : QImpl D T I) : QImpl D (P.S × T) E :=
  fun q => (stHom (fun r β C => r.1.lift β C) impl).app (P.oracle q)

/-- Unfolding lemma of `sem`. -/
theorem sem_run (P : QPkg D I E) (impl : QImpl D T I) (q : E.Q) (st : P.S × T) :
    (P.sem impl q).run st = (fun p => (p.1.1, (p.1.2, p.2))) <$>
      (run ((P.oracle q).run st.1) impl).run st.2 := rfl

/-- The semantics of a package preserves simulation of its imports. -/
theorem sem_simulates (P : QPkg D I E) {T' : Type} {f : T → T'} {impl : QImpl D T I}
    {impl' : QImpl D T' I} (h : QImpl.Simulates f impl impl') :
    QImpl.Simulates (Prod.map id f) (P.sem impl) (P.sem impl') := by
  intro q st
  simp only [sem_run, Prod.map_fst, Prod.map_snd, id_eq, run_simulates h, Functor.map_map]
  rfl

/-- The registers of a stateful program included in a larger set. -/
def widenSt {S α : Type} {R R' : Set (QReg D)} (h : R ⊆ R') (x : StateT S (QProg D R I) α) :
    StateT S (QProg D R' I) α :=
  fun s => (x.run s).rename h (fun q => call q ret)

/-- **Linking** `P ∘ Q`, defined when the owned register sets are disjoint: the imported calls
of `P` are answered by the oracles of `Q`. -/
@[reducible] def link (P : QPkg D I E) (Q : QPkg D J I) (h : RegsDisjoint P.regs Q.regs) :
    QPkg D J E where
  S := P.S × Q.S
  init := (P.init, Q.init)
  regs := P.regs ∪ Q.regs
  regs_disjoint := pairwise_union_of_regsDisjoint P.regs_disjoint Q.regs_disjoint h
  oracle q := (stHom (M := QProg D (P.regs ∪ Q.regs) J)
      (fun r _ C => op ⟨r.1, Set.mem_union_left _ r.2⟩ C ret)
      (fun q' => widenSt Set.subset_union_right (Q.oracle q'))).app (P.oracle q)

/-- **Parallel composition** `P₁ ∥ P₂`, defined when the owned register sets are disjoint. -/
@[reducible] def par (P₁ : QPkg D I₁ E₁) (P₂ : QPkg D I₂ E₂) (h : RegsDisjoint P₁.regs P₂.regs) :
    QPkg D (I₁.sum I₂) (E₁.sum E₂) where
  S := P₁.S × P₂.S
  init := (P₁.init, P₂.init)
  regs := P₁.regs ∪ P₂.regs
  regs_disjoint := pairwise_union_of_regsDisjoint P₁.regs_disjoint P₂.regs_disjoint h
  oracle
    | .inl q => fun st => (fun p => (p.1, (p.2, st.2))) <$>
        ((P₁.oracle q).run st.1).rename Set.subset_union_left
          (fun q' => (call (.inl q') ret : QProg D _ (I₁.sum I₂) (I₁.A q')))
    | .inr q => fun st => (fun p => (p.1, (st.1, p.2))) <$>
        ((P₂.oracle q).run st.2).rename Set.subset_union_right
          (fun q' => (call (.inr q') ret : QProg D _ (I₁.sum I₂) (I₂.A q')))

/-! ### Linking is composition of the semantics -/

section LinkSem

variable {R R' : Set (QReg D)} {U α β : Type}

/-- Running a single lifted instrument with the state passed along. -/
theorem stApp_lift_op (impl : QImpl D T I) (r : R) (C : CPComp r.1.dim β) :
    stApp (S := U) (fun r β C => r.1.lift β C) impl
      (StateT.lift (op r C ret : QProg D R I β)) = StateT.lift (r.1.lift β C) := by
  refine StateT.ext fun st => ?_
  simp only [stApp_run, StateT.run_lift, op_bind_eq, ret_bind_eq, interp_op, interp_pure,
    StateT.run_bind, bind_assoc, pure_bind, StateT.run_pure, map_bind, map_pure]

/-- Running a stateful program with its registers included in a larger set. -/
theorem stApp_widenSt (impl : QImpl D T I) (h : R ⊆ R') (x : StateT U (QProg D R I) α) :
    stApp (fun r β C => r.1.lift β C) impl (widenSt h x)
      = stApp (fun r β C => r.1.lift β C) impl x := by
  refine StateT.ext fun st => ?_
  simp only [stApp_run]
  change _ <$> (run ((x.run st.1).rename h fun q => call q ret) impl).run st.2
    = _ <$> (run (x.run st.1) impl).run st.2
  simp only [run_rename, run_call_ret]

end LinkSem

/-- **Linking is composition.** The semantics of `P ∘ Q` against `impl` simulates the semantics
of `P` against the semantics of `Q` against `impl`, along the reassociation of the states. -/
theorem sem_link (P : QPkg D I E) (Q : QPkg D J I) (h : RegsDisjoint P.regs Q.regs)
    (impl : QImpl D T J) :
    QImpl.Simulates (fun st : P.S × (Q.S × T) => ((st.1, st.2.1), st.2.2))
      (P.sem (Q.sem impl)) ((P.link Q h).sem impl) := by
  intro q st
  obtain ⟨s, u, t⟩ := st
  set Φ := stHom (S := Q.S) (fun (r : ↥(P.regs ∪ Q.regs)) β C => r.1.lift β C) impl
  set Y := ((P.oracle q).run s).interp
    (fun r β C => StateT.lift (op ⟨r.1, Set.mem_union_left _ r.2⟩ C ret :
      QProg D (P.regs ∪ Q.regs) J β))
    (fun q' => widenSt Set.subset_union_right (Q.oracle q')) with hY
  have hΦ : Φ.app Y = run ((P.oracle q).run s) (Q.sem impl) := by
    rw [hY, interp_hom]
    simp only [Φ, stHom_app, stApp_lift_op, stApp_widenSt]
    rfl
  have hW := congrArg (fun z => z.run (u, t)) hΦ
  simp only [Φ, stHom_app, stApp_run] at hW
  simp only [sem_run, ← hW, Functor.map_map]
  have hL : ((P.link Q h).sem impl q).run ((s, u), t)
      = (fun p : (E.A q × (P.S × Q.S)) × T => (p.1.1, (p.1.2, p.2))) <$>
        (run ((fun p : (E.A q × P.S) × Q.S => (p.1.1, (p.1.2, p.2))) <$> Y.run u) impl).run t :=
    rfl
  refine hL.trans ?_
  rw [run_map, StateT.run_map, Functor.map_map]
  rfl

/-- The left oracles of `P₁ ∥ P₂` are those of `P₁` against the left imports, with the state
of `P₂` passed through. -/
theorem sem_par_inl (P₁ : QPkg D I₁ E₁) (P₂ : QPkg D I₂ E₂) (h : RegsDisjoint P₁.regs P₂.regs)
    (impl : QImpl D T (I₁.sum I₂)) (s₂ : P₂.S) :
    QImpl.Simulates (fun st : P₁.S × T => ((st.1, s₂), st.2))
      (P₁.sem fun q => impl (.inl q)) (fun q => (P₁.par P₂ h).sem impl (.inl q)) := by
  intro q st
  obtain ⟨s, t⟩ := st
  change _ <$> (run (_ <$> ((P₁.oracle q).run s).rename _ _) impl).run t = _
  rw [run_map, run_rename, StateT.run_map]
  simp only [Functor.map_map]
  rw [show (P₁.sem (fun q => impl (.inl q)) q).run (s, t) = _ from sem_run _ _ _ _,
    Functor.map_map]
  congr 3
  funext q'
  exact run_call_ret _ _

/-- The right oracles of `P₁ ∥ P₂` are those of `P₂` against the right imports, with the state
of `P₁` passed through. -/
theorem sem_par_inr (P₁ : QPkg D I₁ E₁) (P₂ : QPkg D I₂ E₂) (h : RegsDisjoint P₁.regs P₂.regs)
    (impl : QImpl D T (I₁.sum I₂)) (s₁ : P₁.S) :
    QImpl.Simulates (fun st : P₂.S × T => ((s₁, st.1), st.2))
      (P₂.sem fun q => impl (.inr q)) (fun q => (P₁.par P₂ h).sem impl (.inr q)) := by
  intro q st
  obtain ⟨s, t⟩ := st
  change _ <$> (run (_ <$> ((P₂.oracle q).run s).rename _ _) impl).run t = _
  rw [run_map, run_rename, StateT.run_map]
  simp only [Functor.map_map]
  rw [show (P₂.sem (fun q => impl (.inr q)) q).run (s, t) = _ from sem_run _ _ _ _,
    Functor.map_map]
  congr 3
  funext q'
  exact run_call_ret _ _

/-- Two maps after two maps agree on an instrument when their composites agree pointwise. -/
theorem map_map_congr {A B B' C : Type} (f : B → C) (g : A → B) (f' : B' → C) (g' : A → B')
    (X : CPComp D A) (h : ∀ a, f (g a) = f' (g' a)) : f <$> g <$> X = f' <$> g' <$> X := by
  simp only [Functor.map_map]
  exact congrArg (· <$> X) (funext h)

/-! ### Games -/

/-- The game of a package with no imports and the game interface: on the honest input `x`,
query the package from its initial state and return the outcome. -/
def play {hon : Type} (G : QPkg D QIface.empty (QIface.main hon)) (x : hon) : CPComp D Bool :=
  Prod.fst <$> (G.sem emptyImpl x).run (G.init, ())

/-! ### The distance hop for a key package -/

/-- The outcome of a program with no imports, run from no state. -/
def runClosed {R : Set (QReg D)} {α : Type} (p : QProg D R QIface.empty α) : CPComp D α :=
  Prod.fst <$> (run p emptyImpl).run ()

/-- A program with no imports leaves every state unchanged. -/
theorem run_closed {R : Set (QReg D)} {α : Type} (p : QProg D R QIface.empty α)
    (impl : QImpl D T QIface.empty) (t : T) :
    (run p impl).run t = Prod.map id (fun _ => t) <$> (run p emptyImpl).run () :=
  run_simulates (f := fun _ : Unit => t) (fun q => Empty.elim q) p ()

/-- The key game: query a package with no imports once, on the honest input, from its initial
state. -/
def keyGame {hon β : Type} (F : QPkg D QIface.empty (QIface.oneShot hon β)) (x : hon) :
    CPComp D β :=
  Prod.fst <$> (F.sem emptyImpl x).run (F.init, ())

/-- The front package that queries the key once on the honest input and continues with the
closed program `K`. -/
def thenRun {hon β : Type} (RK : Set (QReg D)) (hRK : RK.Pairwise QReg.Disjoint)
    (K : β → QProg D RK QIface.empty Bool) :
    QPkg D (QIface.oneShot hon β) (QIface.main hon) where
  S := Unit
  init := ()
  regs := RK
  regs_disjoint := hRK
  oracle x := fun s => call x fun b =>
    (fun c => (c, s)) <$> (K b).rename subset_rfl (fun q => Empty.elim q)

/-- Unfolding lemma of the oracle of `thenRun`. -/
theorem thenRun_oracle_run {hon β : Type} (RK : Set (QReg D)) (hRK : RK.Pairwise QReg.Disjoint)
    (K : β → QProg D RK QIface.empty Bool) (x : hon) (s : Unit) :
    ((thenRun (hon := hon) RK hRK K).oracle x).run s
      = call x fun b => (fun c => (c, s)) <$> (K b).rename subset_rfl (fun q => Empty.elim q) :=
  rfl

/-- The game of `thenRun K ∘ F` is the key game of `F` followed by `K`. -/
theorem play_link_thenRun {hon β : Type} (RK : Set (QReg D)) (hRK : RK.Pairwise QReg.Disjoint)
    (K : β → QProg D RK QIface.empty Bool) (F : QPkg D QIface.empty (QIface.oneShot hon β))
    (h : RegsDisjoint RK F.regs) (x : hon) :
    ((thenRun (hon := hon) RK hRK K).link F h).play x
      = keyGame F x >>= fun b => runClosed (K b) := by
  have e := sem_link (thenRun (hon := hon) RK hRK K) F h emptyImpl x ((), (F.init, ()))
  dsimp only at e
  refine (congrArg (Prod.fst <$> ·) e).trans ?_
  erw [sem_run, thenRun_oracle_run, run_call, StateT.run_bind]
  simp only [keyGame, runClosed, map_bind, bind_map_left]
  congr 1
  funext p
  erw [run_map, run_rename, StateT.run_map, run_closed]
  simp only [Functor.map_map]
  rfl

/-- **The distance hop of `QGameHops` for packages.** A front package that queries the key
once and continues with a closed program distinguishes two keys with advantage at most the
distance `cpSdist` of their key games. -/
theorem qGameAdvBound_thenRun_of_cpSdist_le {hon β : Type} (RK : Set (QReg D))
    (hRK : RK.Pairwise QReg.Disjoint) (K : β → QProg D RK QIface.empty Bool)
    (F₀ F₁ : QPkg D QIface.empty (QIface.oneShot hon β))
    (h₀ : RegsDisjoint RK F₀.regs) (h₁ : RegsDisjoint RK F₁.regs) :
    QGameAdvBound (fun x => ((thenRun (hon := hon) RK hRK K).link F₀ h₀).play x)
      (fun x => ((thenRun (hon := hon) RK hRK K).link F₁ h₁).play x)
      (cpSdist (keyGame F₀) (keyGame F₁)) := by
  simp only [play_link_thenRun]
  exact QGameHops.qGameAdvBound_of_cpSdist_le (fun b => runClosed (K b)) le_rfl

end QPkg

/-! ## Tensor registers and the separating conjunction -/

section Tensor

open CatCrypt.Quantum.TensorProduct CatCrypt.Crypto.IrisBridge
open scoped ComplexOrder

variable {e f : ℕ} {β : Type}

/-- The first tensor factor of an `e * f`-dimensional system as a register. -/
def tensorReg₁ (e f : ℕ) : QReg (e * f) where
  dim := e
  lift _ C := CPComp.mk' (localOp₁ (d₂ := f) C.toQComp C.branch_cp)
    (localOp₁_branch_isCPMap _ _)

/-- The second tensor factor of an `e * f`-dimensional system as a register. -/
def tensorReg₂ (e f : ℕ) : QReg (e * f) where
  dim := f
  lift _ C := CPComp.mk' (localOp₂ (d₁ := e) C.toQComp C.branch_cp)
    (localOp₂_branch_isCPMap _ _)

/-- **The tensor factors are disjoint registers**: instruments on them commute. -/
theorem disjoint_tensorReg (e f : ℕ) : (tensorReg₁ e f).Disjoint (tensorReg₂ e f) := by
  intro β γ C C'
  apply CPComp.ext
  simp only [CPComp.toQComp_bind, CPComp.toQComp_pure, tensorReg₁, tensorReg₂,
    CPComp.toQComp_mk']
  exact QCompCommute.qbind_localOp_comm _ _ _ _

/-- An instrument of the package owning the first factor updates the first `qSep` component
and keeps the second. -/
theorem qSep_tensorReg₁_lift {P : QAssn e} {Q : QAssn f} (C : CPComp e β) (b : β)
    {ρ : Matrix (Fin (e * f)) (Fin (e * f)) ℂ} (h : qSep P Q ρ) :
    qSep (fun ρ₁' => ∃ ρ₁, ρ₁.PosSemidef ∧ P ρ₁ ∧ ρ₁' = C.toQComp.branch b ρ₁) Q
      (((tensorReg₁ e f).lift β C).toQComp.branch b ρ) := by
  simpa only [tensorReg₁, CPComp.toQComp_mk'] using qSep_localOp₁ C.toQComp C.branch_cp b h

/-- An instrument of the package owning the second factor updates the second `qSep` component
and keeps the first. -/
theorem qSep_tensorReg₂_lift {P : QAssn e} {Q : QAssn f} (C : CPComp f β) (b : β)
    {ρ : Matrix (Fin (e * f)) (Fin (e * f)) ℂ} (h : qSep P Q ρ) :
    qSep P (fun ρ₂' => ∃ ρ₂, ρ₂.PosSemidef ∧ Q ρ₂ ∧ ρ₂' = C.toQComp.branch b ρ₂)
      (((tensorReg₂ e f).lift β C).toQComp.branch b ρ) := by
  simpa only [tensorReg₂, CPComp.toQComp_mk'] using qSep_localOp₂ C.toQComp C.branch_cp b h

/-- The register set of a package owning the first factor of an `e * f` system. -/
theorem pairwise_singleton_tensorReg₁ :
    ({tensorReg₁ e f} : Set (QReg (e * f))).Pairwise QReg.Disjoint :=
  Set.pairwise_singleton _ _

/-- The register sets `{tensorReg₁}` and `{tensorReg₂}` are disjoint, so packages owning the
two factors can be linked or composed in parallel. -/
theorem regsDisjoint_tensorReg :
    RegsDisjoint ({tensorReg₁ e f} : Set (QReg (e * f))) {tensorReg₂ e f} := by
  rintro r₁ rfl r₂ rfl
  exact disjoint_tensorReg e f

end Tensor

end CatCrypt.Quantum.QuantumPackage
