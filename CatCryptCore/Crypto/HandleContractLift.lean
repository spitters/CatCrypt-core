/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HandleContractInv

/-!
# Lifting and focusing contracts with an invariant

Combinators that move a contract with an invariant (`ThreadedViaI`) to a larger provider or
a larger local state, so that the contracts of several operations of one extracted crate can
be summed over one provider.

## Main definitions

* `ThreadedViaI.handleOp`, `ThreadedViaI.handleP` — the runs of the programs of a contract as a
  contract without invariant
* `liftInl` — a program over the queries `Q` as a program over `Q ⊕ Q'`
* `ThreadedViaI.liftFst` — a contract lifted along `.inl` to a provider with state `S₁ × Λ`
* `ThreadedViaI.focusFst` — a contract on the first slot of a product local state

## Main results

* `ThreadedViaI.game_link_self` — from an invariant state, the game of the operation equals
  the handle form at the same provider
* `run_liftInl`, `allQ_liftInl` — runs and guards of lifted programs
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HandleContract

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.XDijkstra (Couples)

variable {Q A Q' A' S₁ Λ L₁ L₂ M₁ M₂ In Out β : Type}

/-- The runs of the programs of a contract, with the local state of handles as local state. -/
noncomputable def ThreadedViaI.handleOp {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop}
    {Inv : S₁ → L₂ → Prop} {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (T : ThreadedViaI st G Inv rd op) (i : In) (l : L₂) (s : S₁) : PMF ((Out × L₂) × S₁) :=
  OracleAdv.run st (T.prog i l) s

/-- **The contract of the runs of the programs.** The programs of a contract with an invariant
are a contract without invariant for their own runs, at the identity read. -/
noncomputable def ThreadedViaI.handleP {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop}
    {Inv : S₁ → L₂ → Prop} {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (T : ThreadedViaI st G Inv rd op) : ThreadedViaP st G (fun _ l => l) T.handleOp where
  prog := T.prog
  guard := T.guard
  sim _ _ _ := (PMF.map_id _).symm

/-- **The game of the operations is the game of their handle form at the same provider**, from a
provider state and a local state of handles of the invariant. -/
theorem ThreadedViaI.game_link_self {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop}
    {Inv : S₁ → L₂ → Prop} {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (T : ThreadedViaI st G Inv rd op) (Adv : OracleAdv In Out β) (l : L₂) (s : S₁)
    (hI : Inv s l) :
    (OracleAdv.run (fun (t : L₁ × S₁) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s l, s)).map Prod.fst =
      (OracleAdv.run st ((Adv.simulate (fun l i => T.prog i l) l).bind fun x => .ret x.1)
        s).map Prod.fst :=
  T.game_link (R := Eq) (fun s₁ s₂ q _ hR => by
    subst hR
    simpa [PMF.map_id] using couples_map_same (st s₁ q) id id (fun x y => x.1 = y.1 ∧ x.2 = y.2)
      fun _ => ⟨rfl, rfl⟩) Adv l s s rfl hI

/-- A program of the interface `(Q, A)` as a program of `(Q ⊕ Q', A ⊕ A')`: each query goes to
the left summand, and an answer of the right summand is read as `d`. -/
def liftInl (d : A) : OracleAdv Q A β → OracleAdv (Q ⊕ Q') (A ⊕ A') β
  | .ret b => .ret b
  | .rand p k => .rand p fun x => liftInl d (k x)
  | .query q k => .query (.inl q) fun a => liftInl d (k (a.elim id fun _ => d))

/-- The run of a lifted program, at a provider whose left queries act by `b₀` on the first
component of the state, is the run at `b₀` with the second component kept. -/
theorem run_liftInl (b₀ : S₁ → Q → PMF (A × S₁))
    (st : S₁ × Λ → Q ⊕ Q' → PMF ((A ⊕ A') × (S₁ × Λ)))
    (hst : ∀ s t q, st (s, t) (.inl q) = (b₀ s q).map fun x => (.inl x.1, (x.2, t)))
    (d : A) (p : OracleAdv Q A β) (s : S₁) (t : Λ) :
    OracleAdv.run st (liftInl (Q' := Q') (A' := A') d p) (s, t) =
      (OracleAdv.run b₀ p s).map fun x => (x.1, (x.2, t)) := by
  induction p generalizing s with
  | ret b => simp [liftInl, OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih => simp only [liftInl, OracleAdv.run_rand, ih, PMF.map_bind]
  | query q k ih =>
    simp only [liftInl, OracleAdv.run_query, hst, PMF.bind_map, Function.comp_def, Sum.elim_inl,
      id, ih, PMF.map_bind]

/-- A lifted program asks the lifted queries of the program. -/
theorem allQ_liftInl {G₀ : Q → Prop} {G : Q ⊕ Q' → Prop} (hG : ∀ q, G₀ q → G (.inl q)) (d : A)
    (p : OracleAdv Q A β) (hp : AllQ G₀ p) : AllQ G (liftInl (A' := A') d p) := by
  induction p with
  | ret b => trivial
  | rand p k ih => exact fun x => ih x (hp x)
  | query q k ih => exact ⟨hG _ hp.1, fun a => ih _ (hp.2 _)⟩

/-- **A contract lifted along the left summand.** A contract at `b₀` is a contract at a provider
whose left queries act by `b₀` on the first component of the state and keep the second; the
invariant and the read see the first component. -/
def ThreadedViaI.liftFst {b₀ : S₁ → Q → PMF (A × S₁)} {G₀ : Q → Prop} {Inv : S₁ → L₂ → Prop}
    {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (T : ThreadedViaI b₀ G₀ Inv rd op) (st : S₁ × Λ → Q ⊕ Q' → PMF ((A ⊕ A') × (S₁ × Λ)))
    (hst : ∀ s t q, st (s, t) (.inl q) = (b₀ s q).map fun x => (.inl x.1, (x.2, t)))
    (G : Q ⊕ Q' → Prop) (hG : ∀ q, G₀ q → G (.inl q)) (d : A) :
    ThreadedViaI st G (fun s l => Inv s.1 l) (fun s l => rd s.1 l)
      (fun i l s => (op i l s.1).map fun x => (x.1, (x.2, s.2))) where
  prog i l := liftInl d (T.prog i l)
  guard i l := allQ_liftInl hG d _ (T.guard i l)
  sim i l s hI := by
    obtain ⟨s, t⟩ := s
    rw [run_liftInl b₀ st hst, T.sim i l s hI]
    simp [PMF.map_comp, Function.comp_def]
  pres i l s hI x hx := by
    obtain ⟨s, t⟩ := s
    rw [run_liftInl b₀ st hst, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact T.pres i l s hI y hy

/-- **A contract on the first slot of a product local state.** The second slot has its own read
`rdM` and invariant `InvM`; the operation replaces it by `uV` of its value and the program by
`uH` of its handles (`id` to keep it, a constant to reset it). The runs of the programs must keep
`InvM` at the updated slot and read it to the updated value. -/
def ThreadedViaI.focusFst {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop} {Inv : S₁ → L₂ → Prop}
    {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (T : ThreadedViaI st G Inv rd op) (InvM : S₁ → M₂ → Prop) (rdM : S₁ → M₂ → M₁)
    (uH : M₂ → M₂) (uV : M₁ → M₁)
    (hkeep : ∀ i l m s, Inv s l → InvM s m → ∀ x ∈ (OracleAdv.run st (T.prog i l) s).support,
      InvM x.2 (uH m) ∧ rdM x.2 (uH m) = uV (rdM s m)) :
    ThreadedViaI st G (fun s (l : L₂ × M₂) => Inv s l.1 ∧ InvM s l.2)
      (fun s (l : L₂ × M₂) => (rd s l.1, rdM s l.2))
      (fun i (l : L₁ × M₁) s => (op i l.1 s).map fun x => ((x.1.1, (x.1.2, uV l.2)), x.2)) where
  prog i l := (T.prog i l.1).bind fun x => .ret (x.1, (x.2, uH l.2))
  guard i l := AllQ.bind (T.guard i l.1) fun _ => trivial
  sim i l s hI := by
    rw [T.sim i l.1 s hI.1, run_bind_ret_map, PMF.map_comp, PMF.map_comp]
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_congr_support _ _ _ fun x hx => by
      simp [(hkeep i l.1 l.2 s hI.1 hI.2 x hx).2, Function.comp_def]
  pres i l s hI x hx := by
    rw [run_bind_ret_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨T.pres i l.1 s hI.1 y hy, (hkeep i l.1 l.2 s hI.1 hI.2 y hy).1⟩

end CatCrypt.Crypto.HandleContract
