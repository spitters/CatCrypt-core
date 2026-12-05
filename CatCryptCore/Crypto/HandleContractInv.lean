/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HandleContractCoupled

/-!
# The extraction contract for sampling providers, with an invariant

The contract `ThreadedViaP` of `HandleContractCoupled` requires the operation to be the run of
its program at every provider state and every local state of handles. An operation whose local
state holds indices into a table of the provider meets this equation only at the states where
the indices are valid. `ThreadedViaI` is the contract with an invariant `Inv` of the provider
state and the local state of handles: the simulation equation is required at the states of the
invariant, and the runs of the programs keep the invariant on their support.
`ThreadedViaI.game_link` gives every adversary of the operations, from a state of the invariant,
the output distribution of its handle form at any provider related by per-query couplings.

## Main definitions

* `ThreadedViaI st G Inv rd op` — the contract with sampling, a local state and an invariant
* `ThreadedViaI.ofP` — a contract without invariant, at the invariant that always holds
* `ThreadedViaI.sum` — two contracts at one provider, guard, invariant and read, as one contract
  on the sum of their input types
* `ThreadedViaI.mapOut` — the contract of an operation with its outputs mapped by a function
* `ThreadedViaI.strengthen` — a contract at a stronger invariant that the runs keep

## Main results

* `run_bind_ret_map` — the run of a program followed by a function of its result
* `couples_and_of_support` — a coupling restricted by a property of the support of its first
  distribution
* `couples_and_of_support_right` — a coupling restricted by a property of the support of its
  second distribution
* `ThreadedViaI.game_link` — the free theorem at the game, from a state of the invariant
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HandleContract

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.XDijkstra PFunctor

variable {Q A Q' A' S₁ S₂ L₁ L₂ In In' Out σ α β : Type}

/-- A coupling of two distributions is supported on the points whose first component satisfies
a property that holds on the support of the first distribution. -/
theorem couples_and_of_support {γ γ' : Type} {μ : PMF γ} {ν : PMF γ'} {T : γ → γ' → Prop}
    {P : γ → Prop} (h : Couples μ ν T) (hP : ∀ x ∈ μ.support, P x) :
    Couples μ ν (fun x y => T x y ∧ P x) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, hκ.marg_fst, hκ.marg_snd, fun p hp => ⟨hκ.supp p hp, hP p.1 ?_⟩⟩
  rw [← hκ.marg_fst, PMF.mem_support_map_iff]
  exact ⟨p, hp, rfl⟩

/-- A coupling of two distributions is supported on the points whose second component satisfies
a property that holds on the support of the second distribution. -/
theorem couples_and_of_support_right {γ γ' : Type} {μ : PMF γ} {ν : PMF γ'}
    {T : γ → γ' → Prop} {P : γ' → Prop} (h : Couples μ ν T) (hP : ∀ y ∈ ν.support, P y) :
    Couples μ ν (fun x y => T x y ∧ P y) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, hκ.marg_fst, hκ.marg_snd, fun p hp => ⟨hκ.supp p hp, hP p.2 ?_⟩⟩
  rw [← hκ.marg_snd, PMF.mem_support_map_iff]
  exact ⟨p, hp, rfl⟩

/-- **The contract with sampling, a local state and an invariant.** `ThreadedViaP` with an
invariant `Inv` of the provider state and the local state of handles: the operation is the run
of its program at the states of the invariant, and the runs of the programs keep the
invariant. -/
structure ThreadedViaI (st : S₁ → Q → PMF (A × S₁)) (G : Q → Prop) (Inv : S₁ → L₂ → Prop)
    (rd : S₁ → L₂ → L₁) (op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)) where
  /-- The program of each input at a local state of handles. -/
  prog : In → L₂ → OracleAdv Q A (Out × L₂)
  /-- The programs ask queries of `G` only. -/
  guard : ∀ i l, AllQ G (prog i l)
  /-- At the invariant, the operation is the run of its program, with the local state read off
  the provider. -/
  sim : ∀ i l s, Inv s l → op i (rd s l) s =
    (OracleAdv.run st (prog i l) s).map fun x => ((x.1.1, rd x.2 x.1.2), x.2)
  /-- The runs of the programs keep the invariant: it holds of the provider state and the
  returned local state at every point of the support. -/
  pres : ∀ i l s, Inv s l → ∀ x ∈ (OracleAdv.run st (prog i l) s).support, Inv x.2 x.1.2

/-- A contract without invariant is a contract at the invariant that always holds. -/
def ThreadedViaI.ofP {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop} {rd : S₁ → L₂ → L₁}
    {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)} (T : ThreadedViaP st G rd op) :
    ThreadedViaI st G (fun _ _ => True) rd op where
  prog := T.prog
  guard := T.guard
  sim i l s _ := T.sim i l s
  pres _ _ _ _ _ _ := trivial

/-- **The sum of two contracts.** Two contracts at one provider, guard, invariant and read give
one contract for the operations of both, on the sum of their input types; the operations share
the local state. -/
def ThreadedViaI.sum {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop} {Inv : S₁ → L₂ → Prop}
    {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    {op' : In' → L₁ → S₁ → PMF ((Out × L₁) × S₁)} (T : ThreadedViaI st G Inv rd op)
    (T' : ThreadedViaI st G Inv rd op') : ThreadedViaI st G Inv rd (Sum.elim op op') where
  prog := Sum.elim T.prog T'.prog
  guard i l := by
    cases i with
    | inl i => exact T.guard i l
    | inr i => exact T'.guard i l
  sim i l s hI := by
    cases i with
    | inl i => exact T.sim i l s hI
    | inr i => exact T'.sim i l s hI
  pres i l s hI := by
    cases i with
    | inl i => exact T.pres i l s hI
    | inr i => exact T'.pres i l s hI

/-- The run of a program followed by a function of its result is the image of the run. -/
theorem run_bind_ret_map {γ : Type} (st : S₁ → Q → PMF (A × S₁)) (p : OracleAdv Q A β)
    (h : β → γ) (s : S₁) :
    OracleAdv.run st (p.bind fun x => .ret (h x)) s =
      (OracleAdv.run st p s).map fun x => (h x.1, x.2) := by
  simp only [OracleAdv.run_bind, OracleAdv.run_ret, ← PMF.bind_pure_comp, Function.comp_def]

/-- **The map of outputs.** A contract for an operation gives a contract for the operation with
its outputs mapped by `g`, at the same provider, guard, invariant and read; the programs return
the mapped outputs. -/
def ThreadedViaI.mapOut {Out' : Type} {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop}
    {Inv : S₁ → L₂ → Prop} {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (g : Out → Out') (T : ThreadedViaI st G Inv rd op) :
    ThreadedViaI st G Inv rd (fun i l s => (op i l s).map fun x => ((g x.1.1, x.1.2), x.2)) where
  prog i l := (T.prog i l).bind fun x => .ret (g x.1, x.2)
  guard i l := AllQ.bind (T.guard i l) fun _ => trivial
  sim i l s hI := by
    simp only [T.sim i l s hI, run_bind_ret_map, PMF.map_comp, Function.comp_def]
  pres i l s hI x hx := by
    rw [run_bind_ret_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact T.pres i l s hI y hy

/-- **The change of invariant.** A contract at the invariant `Inv` is a contract at an invariant
`Inv'` that implies `Inv` and that the runs of the programs keep. -/
def ThreadedViaI.strengthen {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop}
    {Inv Inv' : S₁ → L₂ → Prop} {rd : S₁ → L₂ → L₁}
    {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)} (T : ThreadedViaI st G Inv rd op)
    (hle : ∀ s l, Inv' s l → Inv s l)
    (hpres : ∀ i l s, Inv' s l →
      ∀ x ∈ (OracleAdv.run st (T.prog i l) s).support, Inv' x.2 x.1.2) :
    ThreadedViaI st G Inv' rd op where
  prog := T.prog
  guard := T.guard
  sim i l s hI := T.sim i l s (hle s l hI)
  pres := hpres

/-- **The free theorem at the game, from a state of the invariant.** An adversary of the
operations at the provider of the extraction, started at a provider state and a local state of
handles that satisfy the invariant, has the output distribution of its handle form at any
provider related by per-query couplings. -/
theorem ThreadedViaI.game_link {G : Q → Prop} {Inv : S₁ → L₂ → Prop} {R : S₁ → S₂ → Prop}
    {st₁ : S₁ → Q → PMF (A × S₁)} {st₂ : S₂ → Q → PMF (A × S₂)} {rd : S₁ → L₂ → L₁}
    {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)} (T : ThreadedViaI st₁ G Inv rd op)
    (h : ∀ s₁ s₂ q, G q → R s₁ s₂ →
      Couples (st₁ s₁ q) (st₂ s₂ q) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv In Out β) (l : L₂) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) (hI : Inv s₁ l) :
    (OracleAdv.run (fun (t : L₁ × S₁) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s₁ l, s₁)).map Prod.fst =
      (OracleAdv.run st₂ ((Adv.simulate (fun l i => T.prog i l) l).bind fun x => .ret x.1)
        s₂).map Prod.fst := by
  rw [OracleAdv.run_simulate_fst]
  refine run_fst_eq_of_coupled
    (fun (t₁ : L₁ × S₁) (t₂ : L₂ × S₂) => t₁.1 = rd t₁.2 t₂.1 ∧ Inv t₁.2 t₂.1 ∧ R t₁.2 t₂.2)
    _ _ ?_ Adv (rd s₁ l, s₁) (l, s₂) ⟨rfl, hI, hR⟩
  rintro ⟨l₁, t₁⟩ ⟨l₂, t₂⟩ i ⟨hl, hJ, hT⟩
  obtain rfl : l₁ = rd t₁ l₂ := hl
  simp only [OracleAdv.simOracle, T.sim i l₂ t₁ hJ, PMF.map_comp]
  refine couples_map (couples_and_of_support
    (run_coupledOn R st₁ st₂ h (T.prog i l₂) (T.guard i l₂) t₁ t₂ hT) (T.pres i l₂ t₁ hJ))
    _ _ _ ?_
  rintro x y ⟨⟨hxy, hS⟩, hP⟩
  exact ⟨congrArg Prod.fst hxy, congrArg (fun z : Out × L₂ => rd x.2 z.2) hxy,
    (congrArg (fun z : Out × L₂ => Inv x.2 z.2) hxy).mp hP, hS⟩

end CatCrypt.Crypto.HandleContract
