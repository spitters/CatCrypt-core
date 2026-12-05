/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleSimulation

/-!
# The extraction contract for handle forms

An extracted operation meets the contract at a key interface with queries `Q` and answers `A`
when it is the run of a sampling-free query program (`KProg`) against the deterministic
provider step of the extraction (`Threaded`). If two providers are related by per-query squares
(`StepSimOn`: equal answers and related states at every query of the program), then every such
operation gives equal outputs and related states at the two providers (`Threaded.link`), and
every oracle adversary of the operations has the same output distribution at the extracted
provider as its handle form has at the other provider (`Threaded.game_link`). The handle form
of the model is thus the same program run against the key packages.

The statement is an instance of relational parametricity (Reynolds, "Types, abstraction and
parametric polymorphism", 1983) and of the free theorem of Wadler ("Theorems for free!", 1989):
a program polymorphic in its provider is related to itself along every relation of providers
that the provider steps respect. Lean has no parametricity theorem for its own terms, so the
free theorem is proved once, as the run rule `KProg.run_sim`, by induction on the program.

## Main definitions

* `KProg Q A β` — sampling-free program over a key interface, with `KProg.run`, `KProg.toAdv`
  and `KProg.All`
* `StepSimOn G R st₁ st₂` — per-query squares of two provider steps along `R`
* `Threaded st G op` — the contract: `op` is the run of a program with queries in `G`
* `Threaded.handleAdv` — the handle form of an adversary of the operations
* `ThreadedVia` — the contract for operations that keep key values in a local state
* `KeyProv`, `Parametric` — operations polymorphic in the provider, related along `R`

## Main results

* `KProg.run_sim` — the run rule: per-query squares give the square of every program
* `StepSimOn.comp` — per-query squares compose
* `run_fst_eq_of_detSim` — deterministic oracles related by squares give equal output
  distributions of every adversary
* `Threaded.link`, `ThreadedVia.link`, `Threaded.game_link` — the free theorem per operation,
  with local state, and at the game
* `parametric_of_uniform` — a polymorphic operation that is one program at every provider is
  parametric
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HandleContract

variable {Q A S S₁ S₂ In Out L₁ L₂ β : Type}

/-- A sampling-free program over a key interface with queries `Q` and answers `A`. -/
inductive KProg (Q A β : Type) : Type where
  /-- Return a value. -/
  | ret : β → KProg Q A β
  /-- Ask the provider and continue with the answer. -/
  | query : Q → (A → KProg Q A β) → KProg Q A β

namespace KProg

/-- The run of a program against a deterministic provider step. -/
def run (st : S → Q → A × S) : KProg Q A β → S → β × S
  | ret b, s => (b, s)
  | query q k, s => run st (k (st s q).1) (st s q).2

/-- A program as an oracle adversary without sampling nodes. -/
def toAdv : KProg Q A β → OracleAdv Q A β
  | ret b => .ret b
  | query q k => .query q fun a => toAdv (k a)

/-- Every query of the program satisfies `G`. -/
def All (G : Q → Prop) : KProg Q A β → Prop
  | ret _ => True
  | query q k => G q ∧ ∀ a, All G (k a)

/-- The run of `toAdv` against the oracle of a deterministic step is the deterministic run. -/
theorem run_toAdv (st : S → Q → A × S) (p : KProg Q A β) (s : S) :
    OracleAdv.run (fun s q => PMF.pure (st s q)) p.toAdv s = PMF.pure (p.run st s) := by
  induction p generalizing s with
  | ret b => rfl
  | query q k ih => simp [toAdv, run, ih]

end KProg

/-- The per-query squares of two providers along a relation `R` of their states, at the
queries satisfying `G`: equal answers and related states. -/
def StepSimOn (G : Q → Prop) (R : S₁ → S₂ → Prop) (st₁ : S₁ → Q → A × S₁)
    (st₂ : S₂ → Q → A × S₂) : Prop :=
  ∀ s₁ s₂ q, G q → R s₁ s₂ → (st₁ s₁ q).1 = (st₂ s₂ q).1 ∧ R (st₁ s₁ q).2 (st₂ s₂ q).2

/-- Per-query squares compose along the composite of the relations. -/
theorem StepSimOn.comp {S₃ : Type} {G : Q → Prop} {R : S₁ → S₂ → Prop} {R' : S₂ → S₃ → Prop}
    {st₁ : S₁ → Q → A × S₁} {st₂ : S₂ → Q → A × S₂} {st₃ : S₃ → Q → A × S₃}
    (h : StepSimOn G R st₁ st₂) (h' : StepSimOn G R' st₂ st₃) :
    StepSimOn G (fun s₁ s₃ => ∃ s₂, R s₁ s₂ ∧ R' s₂ s₃) st₁ st₃ := by
  rintro s₁ s₃ q hq ⟨s₂, h12, h23⟩
  exact ⟨(h s₁ s₂ q hq h12).1.trans (h' s₂ s₃ q hq h23).1, _, (h s₁ s₂ q hq h12).2,
    (h' s₂ s₃ q hq h23).2⟩

/-- **The run rule.** Per-query squares give the square of every program. -/
theorem KProg.run_sim {G : Q → Prop} {R : S₁ → S₂ → Prop} {st₁ : S₁ → Q → A × S₁}
    {st₂ : S₂ → Q → A × S₂} (h : StepSimOn G R st₁ st₂) (p : KProg Q A β) (hp : p.All G)
    (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (p.run st₁ s₁).1 = (p.run st₂ s₂).1 ∧ R (p.run st₁ s₁).2 (p.run st₂ s₂).2 := by
  induction p generalizing s₁ s₂ with
  | ret b => exact ⟨rfl, hR⟩
  | query q k ih =>
    obtain ⟨ha, hR'⟩ := h s₁ s₂ q hp.1 hR
    simp only [run]
    rw [ha]
    exact ih _ (hp.2 _) _ _ hR'

/-- **The extraction contract.** The operations `op` of an extraction (inputs `In`, outputs
`Out`, provider state `S`) are runs of programs over the key interface against the provider
step `st`, with queries in `G`. -/
structure Threaded (st : S → Q → A × S) (G : Q → Prop) (op : In → S → Out × S) where
  /-- The program of each input. -/
  prog : In → KProg Q A Out
  /-- The operation is the run of its program. -/
  eq : ∀ i s, op i s = (prog i).run st s
  /-- The programs ask queries of `G` only. -/
  guard : ∀ i, (prog i).All G

/-- **The free theorem, per operation.** An operation under the contract, run at the provider
of the extraction, and its program run at any provider related by per-query squares, give equal
outputs and related states. -/
theorem Threaded.link {G : Q → Prop} {R : S₁ → S₂ → Prop} {st₁ : S₁ → Q → A × S₁}
    {st₂ : S₂ → Q → A × S₂} {op : In → S₁ → Out × S₁} (C : Threaded st₁ G op)
    (h : StepSimOn G R st₁ st₂) (i : In) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (op i s₁).1 = ((C.prog i).run st₂ s₂).1 ∧ R (op i s₁).2 ((C.prog i).run st₂ s₂).2 := by
  rw [C.eq]
  exact KProg.run_sim h _ (C.guard i) _ _ hR

/-- Deterministic oracles related by per-query squares give equal output distributions of
every adversary. -/
theorem run_fst_eq_of_detSim {D Rr : Type} {R : S₁ → S₂ → Prop} (o₁ : S₁ → D → Rr × S₁)
    (o₂ : S₂ → D → Rr × S₂)
    (h : ∀ s₁ s₂ d, R s₁ s₂ → (o₁ s₁ d).1 = (o₂ s₂ d).1 ∧ R (o₁ s₁ d).2 (o₂ s₂ d).2)
    (Adv : OracleAdv D Rr β) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (OracleAdv.run (fun s d => PMF.pure (o₁ s d)) Adv s₁).map Prod.fst =
      (OracleAdv.run (fun s d => PMF.pure (o₂ s d)) Adv s₂).map Prod.fst := by
  induction Adv generalizing s₁ s₂ with
  | ret a => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b s₁ s₂ hR)
  | query d k ih =>
    obtain ⟨ha, hR'⟩ := h s₁ s₂ d hR
    simp only [OracleAdv.run_query, PMF.pure_bind]
    rw [ha]
    exact ih _ _ _ hR'

/-- The handle form of an adversary of the operations: each call is answered by the program of
the contract, so the result is an adversary of the key interface. -/
def Threaded.handleAdv {G : Q → Prop} {st : S → Q → A × S} {op : In → S → Out × S}
    (C : Threaded st G op) (Adv : OracleAdv In Out β) : OracleAdv Q A β :=
  (Adv.simulate (fun (_ : Unit) i => (C.prog i).toAdv.bind fun o => .ret (o, ())) ()).bind
    fun x => .ret x.1

/-- **The free theorem, at the game.** An adversary of the extracted operations at the provider
of the extraction has the output distribution of its handle form at any provider related by
per-query squares. -/
theorem Threaded.game_link {G : Q → Prop} {R : S₁ → S₂ → Prop} {st₁ : S₁ → Q → A × S₁}
    {st₂ : S₂ → Q → A × S₂} {op : In → S₁ → Out × S₁} (C : Threaded st₁ G op)
    (h : StepSimOn G R st₁ st₂) (Adv : OracleAdv In Out β) (s₁ : S₁) (s₂ : S₂)
    (hR : R s₁ s₂) :
    (OracleAdv.run (fun s i => PMF.pure (op i s)) Adv s₁).map Prod.fst =
      (OracleAdv.run (fun s q => PMF.pure (st₂ s q)) (C.handleAdv Adv) s₂).map Prod.fst := by
  rw [Threaded.handleAdv, OracleAdv.run_simulate_fst]
  have hO : OracleAdv.simOracle
      (fun (_ : Unit) i => (C.prog i).toAdv.bind fun o => OracleAdv.ret (o, ()))
      (fun s q => PMF.pure (st₂ s q)) =
      fun s i => PMF.pure (((C.prog i).run st₂ s.2).1, ((), ((C.prog i).run st₂ s.2).2)) := by
    funext s i
    simp only [OracleAdv.simOracle, OracleAdv.run_bind, KProg.run_toAdv, PMF.pure_bind,
      OracleAdv.run_ret, PMF.pure_map]
  rw [hO]
  have hstep : ∀ (t₁ : S₁) (t₂ : Unit × S₂) (i : In), R t₁ t₂.2 →
      (op i t₁).1 = ((C.prog i).run st₂ t₂.2).1 ∧
        R (op i t₁).2 ((C.prog i).run st₂ t₂.2).2 :=
    fun t₁ t₂ i ht => C.link h i t₁ t₂.2 ht
  exact run_fst_eq_of_detSim (S₁ := S₁) (S₂ := Unit × S₂) (D := In) (Rr := Out)
    (R := fun (s₁ : S₁) (s : Unit × S₂) => R s₁ s.2) (fun (s : S₁) (i : In) => op i s)
    (fun (s : Unit × S₂) (i : In) =>
      (((C.prog i).run st₂ s.2).1, ((), ((C.prog i).run st₂ s.2).2)))
    hstep Adv s₁ ((), s₂) hR

/-- **The contract with key values in a local state.** The operation keeps a local state `L₁`
that may hold key values; its program keeps a local state `L₂` of handles. The relation `T`
reads the local state of the operation off the provider state and the handles. -/
structure ThreadedVia (st : S → Q → A × S) (G : Q → Prop) (T : S → L₁ → L₂ → Prop)
    (op : In → L₁ → S → (Out × L₁) × S) where
  /-- The program of each input at a local state of handles. -/
  prog : In → L₂ → KProg Q A (Out × L₂)
  /-- The programs ask queries of `G` only. -/
  guard : ∀ i l, (prog i l).All G
  /-- The operation and the run of its program agree on the output and the provider state, and
  their local states stay related. -/
  sim : ∀ i l₁ l₂ s, T s l₁ l₂ →
    (op i l₁ s).1.1 = ((prog i l₂).run st s).1.1 ∧ (op i l₁ s).2 = ((prog i l₂).run st s).2 ∧
      T (op i l₁ s).2 (op i l₁ s).1.2 ((prog i l₂).run st s).1.2

/-- The free theorem for an operation with key values in its local state. -/
theorem ThreadedVia.link {G : Q → Prop} {R : S₁ → S₂ → Prop} {st₁ : S₁ → Q → A × S₁}
    {st₂ : S₂ → Q → A × S₂} {T : S₁ → L₁ → L₂ → Prop} {op : In → L₁ → S₁ → (Out × L₁) × S₁}
    (C : ThreadedVia st₁ G T op) (h : StepSimOn G R st₁ st₂) (i : In) (l₁ : L₁) (l₂ : L₂)
    (s₁ : S₁) (s₂ : S₂) (hT : T s₁ l₁ l₂) (hR : R s₁ s₂) :
    (op i l₁ s₁).1.1 = ((C.prog i l₂).run st₂ s₂).1.1 ∧
      R (op i l₁ s₁).2 ((C.prog i l₂).run st₂ s₂).2 ∧
      T (op i l₁ s₁).2 (op i l₁ s₁).1.2 ((C.prog i l₂).run st₂ s₂).1.2 := by
  obtain ⟨h1, h2, h3⟩ := C.sim i l₁ l₂ s₁ hT
  obtain ⟨h4, h5⟩ := KProg.run_sim h (C.prog i l₂) (C.guard i l₂) s₁ s₂ hR
  grind

/-- A provider of the key interface `(Q, A)` on the state type `P`. -/
class KeyProv (P : Type) (Q A : outParam Type) where
  /-- One provider operation. -/
  step : P → Q → A × P

/-- The relational statement of an operation polymorphic in the provider: at two providers
whose steps are related along `R`, the operation gives equal outputs and related states. -/
def Parametric (f : ∀ (P : Type) [KeyProv P Q A], In → P → Out × P) : Prop :=
  ∀ (P₁ P₂ : Type) [KeyProv P₁ Q A] [KeyProv P₂ Q A] (R : P₁ → P₂ → Prop),
    StepSimOn (fun _ => True) R (KeyProv.step (P := P₁)) (KeyProv.step (P := P₂)) →
    ∀ i s₁ s₂, R s₁ s₂ → (f P₁ i s₁).1 = (f P₂ i s₂).1 ∧ R (f P₁ i s₁).2 (f P₂ i s₂).2

/-- A polymorphic operation that is the run of one program at every provider is parametric. -/
theorem parametric_of_uniform (f : ∀ (P : Type) [KeyProv P Q A], In → P → Out × P)
    (prog : In → KProg Q A Out)
    (hf : ∀ (P : Type) [KeyProv P Q A] (i : In) (s : P), f P i s = (prog i).run KeyProv.step s) :
    Parametric f := by
  intro P₁ P₂ _ _ R h i s₁ s₂ hR
  rw [hf, hf]
  refine KProg.run_sim h (prog i) ?_ s₁ s₂ hR
  generalize prog i = p
  induction p with
  | ret b => trivial
  | query q k ih => exact ⟨trivial, ih⟩

end CatCrypt.Crypto.HandleContract
