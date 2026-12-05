/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HandleContract
public import CatCryptCore.Crypto.HandleContractFree
public import CatCryptCore.Crypto.OracleAllQ
public import CatCryptCore.XDijkstra.XRelatorPMF

/-!
# The extraction contract for providers that sample

The run rule of `HandleContract` relates deterministic provider steps by squares. A provider
that draws coins (key generation, encapsulation) is a step into `PMF`, and two such providers are
related by a coupling per query: a joint distribution of the two steps supported on equal answers
and related states (`CatCrypt.XDijkstra.Couples`). The rules of couplings for `pure` and bind
give a relational lifting of the state-passing probability monads along a relation of states
(`coupleRelLift`), and by induction on the adversary the per-query couplings at the queries of a
guard give a coupling of the runs of every adversary whose queries satisfy the guard
(`run_coupledOn`), hence equal output distributions (`run_fst_eq_of_coupledOn`). The rule is the
sequence rule of probabilistic relational Hoare logic (Barthe, Grégoire and Zanella Béguelin,
"Formal certification of code-based cryptographic proofs", 2009) at the oracle calls of the
adversary.

The contract `ThreadedViaP` states that an operation with a local state is the run of an oracle
program against the sampling provider, with the local state read off the provider state and the
local state of the program. `ThreadedViaP.game_link` gives every adversary of the operations the
output distribution of its handle form at any provider related by per-query couplings; its
deterministic case is `Threaded.game_link`.

The predicate "every query satisfies a guard" is `OracleAdv.AllQ` of
`CatCryptCore.Crypto.OracleAllQ`.

## Main definitions

* `coupleRelLift R` — the relational lifting of `StateT S PMF` along a relation of states
* `ThreadedViaP st G rd op` — the contract with sampling and a local state

## Main results

* `couples_map`, `couples_map_same` — couplings of images
* `run_coupledOn`, `run_coupled` — the run rule with couplings, at a guard and without
* `run_fst_eq_of_coupledOn`, `run_fst_eq_of_coupled` — equal output distributions
* `ThreadedViaP.game_link` — the free theorem at the game, with sampling and a local state
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HandleContract

open CatCrypt.XDijkstra PFunctor
open CatCrypt.Crypto.OracleAdv (AllQ)

variable {Q A D Rr S₁ S₂ L₁ L₂ In Out β : Type}

/-- The coupling lifting of `PMF`: two distributions are related when a coupling of them is
supported on the given relation. -/
noncomputable def couplesRelLift : RelLift PMF PMF where
  rel R μ ν := Couples μ ν R
  rel_pure := Couples_pure
  rel_bind := Couples_bind

/-- The relational lifting of the state-passing probability monads along a relation `R` of
states: from related states, a coupling supported on related results and related states. It is
the state transformer of the coupling lifting of `PMF`. -/
noncomputable def coupleRelLift (R : S₁ → S₂ → Prop) :
    RelLift (StateT S₁ PMF) (StateT S₂ PMF) :=
  couplesRelLift.stateT R

/-- The images of coupled distributions under maps that send related points to related points
are coupled. -/
theorem couples_map {α α' γ γ' : Type} {μ : PMF α} {ν : PMF α'} {T : α → α' → Prop}
    (h : Couples μ ν T) (f : α → γ) (g : α' → γ') (T' : γ → γ' → Prop)
    (hfg : ∀ x y, T x y → T' (f x) (g y)) : Couples (μ.map f) (ν.map g) T' := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact Couples_bind h fun x y hxy => Couples_pure (hfg x y hxy)

/-- Two images of one distribution under pointwise related maps are coupled. -/
theorem couples_map_same {C α α' : Type} (μ : PMF C) (f : C → α) (g : C → α')
    (R : α → α' → Prop) (h : ∀ c, R (f c) (g c)) : Couples (μ.map f) (μ.map g) R :=
  couples_map (Couples_same μ) f g R fun a _ hab => hab ▸ h a

/-- A coupling at equal first components gives equal first marginals. -/
theorem map_fst_eq_of_couples {X Y Z : Type} {μ : PMF (Z × X)} {ν : PMF (Z × Y)}
    {T : X → Y → Prop} (h : Couples μ ν (fun x y => x.1 = y.1 ∧ T x.2 y.2)) :
    μ.map Prod.fst = ν.map Prod.fst := by
  obtain ⟨κ, hκ⟩ := h
  rw [← hκ.marg_fst, ← hκ.marg_snd, PMF.map_comp, PMF.map_comp]
  ext z
  simp only [PMF.map_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ κ.support
  · have h1 : p.1.1 = p.2.1 := (hκ.supp p hp).1
    simp only [Function.comp_apply, h1]
    grind
  · simp [(PMF.apply_eq_zero_iff κ p).2 hp]

/-- **The run rule with couplings at a guard.** Per-query couplings at the queries of `G`, with
equal answers and related states, give a coupling of the runs of every adversary whose queries
satisfy `G`, at equal results and related states. The three cases are the rule of
`coupleRelLift` for `pure` and its rule for bind at a sampling node and at a query. -/
theorem run_coupledOn {G : Q → Prop} (R : S₁ → S₂ → Prop)
    (O₁ : S₁ → Q → PMF (A × S₁)) (O₂ : S₂ → Q → PMF (A × S₂))
    (h : ∀ s₁ s₂ q, G q → R s₁ s₂ →
      Couples (O₁ s₁ q) (O₂ s₂ q) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv Q A β) (hA : AllQ G Adv) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    Couples (OracleAdv.run O₁ Adv s₁) (OracleAdv.run O₂ Adv s₂)
      (fun x y => x.1 = y.1 ∧ R x.2 y.2) := by
  induction Adv generalizing s₁ s₂ with
  | ret b => exact Couples_pure ⟨rfl, hR⟩
  | rand p k ih =>
    refine Couples_bind (Couples_same p) fun b b' hb => ?_
    obtain rfl : b = b' := hb
    exact ih b (hA b) s₁ s₂ hR
  | query q k ih =>
    refine Couples_bind (h s₁ s₂ q hA.1 hR) fun x y hxy => ?_
    rw [← hxy.1]
    exact ih x.1 (hA.2 x.1) x.2 y.2 hxy.2

/-- **The run rule with couplings.** Per-query couplings at equal answers and related states
give a coupling of the runs of every adversary at equal results and related states. -/
theorem run_coupled (R : S₁ → S₂ → Prop) (O₁ : S₁ → D → PMF (Rr × S₁))
    (O₂ : S₂ → D → PMF (Rr × S₂))
    (h : ∀ s₁ s₂ d, R s₁ s₂ →
      Couples (O₁ s₁ d) (O₂ s₂ d) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv D Rr β) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    Couples (OracleAdv.run O₁ Adv s₁) (OracleAdv.run O₂ Adv s₂)
      (fun x y => x.1 = y.1 ∧ R x.2 y.2) :=
  run_coupledOn R O₁ O₂ (fun s₁ s₂ d _ hR => h s₁ s₂ d hR) Adv (AllQ.true_pred Adv) s₁ s₂ hR

/-- **Equal output distributions at a guard.** Per-query couplings at the queries of `G`, with
equal answers and related states, give equal output distributions of every adversary whose
queries satisfy `G`. -/
theorem run_fst_eq_of_coupledOn {G : Q → Prop} (R : S₁ → S₂ → Prop)
    (O₁ : S₁ → Q → PMF (A × S₁)) (O₂ : S₂ → Q → PMF (A × S₂))
    (h : ∀ s₁ s₂ q, G q → R s₁ s₂ →
      Couples (O₁ s₁ q) (O₂ s₂ q) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv Q A β) (hA : AllQ G Adv) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (OracleAdv.run O₁ Adv s₁).map Prod.fst = (OracleAdv.run O₂ Adv s₂).map Prod.fst :=
  map_fst_eq_of_couples (run_coupledOn R O₁ O₂ h Adv hA s₁ s₂ hR)

/-- Sampling oracles related by per-query couplings give equal output distributions of every
adversary. -/
theorem run_fst_eq_of_coupled (R : S₁ → S₂ → Prop) (O₁ : S₁ → D → PMF (Rr × S₁))
    (O₂ : S₂ → D → PMF (Rr × S₂))
    (h : ∀ s₁ s₂ d, R s₁ s₂ →
      Couples (O₁ s₁ d) (O₂ s₂ d) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv D Rr β) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (OracleAdv.run O₁ Adv s₁).map Prod.fst = (OracleAdv.run O₂ Adv s₂).map Prod.fst :=
  map_fst_eq_of_couples (run_coupled R O₁ O₂ h Adv s₁ s₂ hR)

/-- **The contract with sampling and a local state.** The operation keeps a local state `L₁`
that may hold key values; its program keeps a local state `L₂` of handles, and `rd` reads the
local state of the operation off the provider state and the handles. The operation at the read
local state is the run of its program against the provider `st`. -/
structure ThreadedViaP (st : S₁ → Q → PMF (A × S₁)) (G : Q → Prop) (rd : S₁ → L₂ → L₁)
    (op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)) where
  /-- The program of each input at a local state of handles. -/
  prog : In → L₂ → OracleAdv Q A (Out × L₂)
  /-- The programs ask queries of `G` only. -/
  guard : ∀ i l, AllQ G (prog i l)
  /-- The operation is the run of its program, with the local state read off the provider. -/
  sim : ∀ i l s, op i (rd s l) s =
    (OracleAdv.run st (prog i l) s).map fun x => ((x.1.1, rd x.2 x.1.2), x.2)

/-- **The free theorem at the game, with sampling and a local state.** An adversary of the
operations at the provider of the extraction has the output distribution of its handle form at
any provider related by per-query couplings. -/
theorem ThreadedViaP.game_link {G : Q → Prop} {R : S₁ → S₂ → Prop}
    {st₁ : S₁ → Q → PMF (A × S₁)} {st₂ : S₂ → Q → PMF (A × S₂)} {rd : S₁ → L₂ → L₁}
    {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)} (C : ThreadedViaP st₁ G rd op)
    (h : ∀ s₁ s₂ q, G q → R s₁ s₂ →
      Couples (st₁ s₁ q) (st₂ s₂ q) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv In Out β) (l : L₂) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    (OracleAdv.run (fun (t : L₁ × S₁) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s₁ l, s₁)).map Prod.fst =
      (OracleAdv.run st₂ ((Adv.simulate (fun l i => C.prog i l) l).bind fun x => .ret x.1)
        s₂).map Prod.fst := by
  rw [OracleAdv.run_simulate_fst]
  refine run_fst_eq_of_coupled
    (fun (t₁ : L₁ × S₁) (t₂ : L₂ × S₂) => t₁.1 = rd t₁.2 t₂.1 ∧ R t₁.2 t₂.2) _ _ ?_ Adv
    (rd s₁ l, s₁) (l, s₂) ⟨rfl, hR⟩
  rintro ⟨l₁, t₁⟩ ⟨l₂, t₂⟩ i ⟨hl, hT⟩
  obtain rfl : l₁ = rd t₁ l₂ := hl
  simp only [OracleAdv.simOracle, C.sim, PMF.map_comp]
  refine couples_map (run_coupledOn R st₁ st₂ h (C.prog i l₂) (C.guard i l₂) t₁ t₂ hT) _ _ _ ?_
  rintro x y ⟨hxy, hS⟩
  exact ⟨congrArg Prod.fst hxy, congrArg (fun z : Out × L₂ => rd x.2 z.2) hxy, hS⟩

end CatCrypt.Crypto.HandleContract
