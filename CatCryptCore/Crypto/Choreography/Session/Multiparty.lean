/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Basic.Logic.Basic

/-!
# Multiparty session consistency (Multris-style)

The binary Actris dependent-separation-protocol core consists of a `Proto`
(send/recv/done), its involutive `dual`, and `ProtoConsistent` — the *binary*
Actris channel-consistency relation. This file supplies the **multiparty**
generalisation in the style of Multris (Hinrichsen–Jacobs–Krebbers): a local
protocol that records its counterparty, and a single consistency predicate on
the whole family of local protocols that replaces binary duality.

* `MProto P V` is a depth-bounded local session protocol whose `send`/`recv`
  carry the counterparty `P`. As with the binary `Proto`, it is inductive,
  hence finite-depth — matching the framework's branch-free finite
  choreographies (`Choreography/Atomic/Op.lean`), for which no coinductive
  protocol OFE is needed.
* `Assign P V := P → MProto P V` is a protocol assignment: one local protocol
  per party.
* `GStep` is one synchronous communication: a party `s` at `send r …` meets a
  party `r` at `recv s …` on a common payload; both advance.
* `Consistent Γ` — the Multris condition — says every reachable assignment is
  finished (`AllDone`) or can step: no reachable deadlock. `Deadlocked` and
  `Consistent.deadlock_free` make that reading explicit.

The point of a *single* multiparty relation (rather than a product of binary
channels) is that deadlock-freedom is a global property: a send from `s` to `r`
and a send from `r` to `s` can interleave, and a cyclic wait is a reachable
`Deadlocked` state that no per-pair check rules out.

## References

* Hinrichsen, Bengtson, Krebbers, *Actris: session-type based reasoning in
  separation logic*, POPL 2020 — the binary substrate this generalises.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

universe u v

/-- A multiparty local session protocol, from one party's point of view. Each
communication records its counterparty (`to`/`frm`), so a family of these
describes an `n`-party session. Inductive, hence depth-bounded. -/
inductive MProto (P : Type u) (V : Type v) : Type (max u v) where
  | done : MProto P V
  | send (to : P) (Φ : V → Prop) (k : V → MProto P V) : MProto P V
  | recv (frm : P) (Φ : V → Prop) (k : V → MProto P V) : MProto P V

/-- A protocol assignment: each party's local session protocol. -/
def Assign (P : Type u) (V : Type v) : Type (max u v) := P → MProto P V

variable {P : Type u} {V : Type v} [DecidableEq P]

/-- Point-update of a protocol assignment. -/
def update (Γ : Assign P V) (p : P) (q : MProto P V) : Assign P V :=
  fun p' => if p' = p then q else Γ p'

/-- One synchronous communication step: a party `s` ready to send to `r` meets
`r` ready to receive from `s`, on a payload `v` satisfying both endpoints'
predicates; both parties advance to their continuations. -/
inductive GStep : Assign P V → Assign P V → Prop where
  | comm {Γ : Assign P V} {s r : P} {v : V} {Φ Ψ : V → Prop} {ks kr : V → MProto P V}
      (hs : Γ s = .send r Φ ks) (hr : Γ r = .recv s Ψ kr)
      (hne : s ≠ r) (hΦ : Φ v) (hΨ : Ψ v) :
      GStep Γ (update (update Γ s (ks v)) r (kr v))

/-- Reflexive-transitive closure of `GStep`. -/
inductive GStepStar : Assign P V → Assign P V → Prop where
  | refl (Γ : Assign P V) : GStepStar Γ Γ
  | step {Γ Γ' Γ'' : Assign P V} : GStep Γ Γ' → GStepStar Γ' Γ'' → GStepStar Γ Γ''

/-- Reachability by synchronous communication steps is transitive. -/
theorem GStepStar.trans {Γ Γ' Γ'' : Assign P V}
    (h1 : GStepStar Γ Γ') (h2 : GStepStar Γ' Γ'') : GStepStar Γ Γ'' := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- Every party has finished. -/
def AllDone (Γ : Assign P V) : Prop := ∀ p, Γ p = MProto.done

/-- A state makes progress if it is finished or can take a step. -/
def Progress (Γ : Assign P V) : Prop := AllDone Γ ∨ ∃ Γ', GStep Γ Γ'

/-- **Multiparty consistency** (the Multris condition): every reachable
assignment is finished or can step — no reachable deadlock. -/
def Consistent (Γ : Assign P V) : Prop := ∀ Γ', GStepStar Γ Γ' → Progress Γ'

/-- A state is deadlocked if it is neither finished nor able to step (a cyclic
wait). -/
def Deadlocked (Γ : Assign P V) : Prop := ¬ AllDone Γ ∧ ∀ Γ', ¬ GStep Γ Γ'

/-- Any `GStep`-preserved invariant is preserved along every reachable path. -/
theorem invariant_reachable {I : Assign P V → Prop}
    (hpres : ∀ {Δ Δ' : Assign P V}, I Δ → GStep Δ Δ' → I Δ')
    {Γ Γ' : Assign P V} (hstar : GStepStar Γ Γ') : I Γ → I Γ' := by
  induction hstar with
  | refl => exact id
  | step hs _ ih => exact fun hI => ih (hpres hI hs)

/-- **Safety via invariant**: to prove multiparty consistency it suffices to
exhibit a `GStep`-preserved invariant that entails progress. This is the
practical entry point — every concrete or family consistency proof goes through
a structural invariant rather than a direct reachability analysis. -/
theorem consistent_of_invariant {I : Assign P V → Prop}
    (hpres : ∀ {Δ Δ' : Assign P V}, I Δ → GStep Δ Δ' → I Δ')
    (hprog : ∀ {Δ : Assign P V}, I Δ → Progress Δ)
    {Γ : Assign P V} (hI : I Γ) : Consistent Γ :=
  fun _ hstar => hprog (invariant_reachable hpres hstar hI)

/-- Consistency is preserved by one communication step. -/
theorem Consistent.step {Γ Γ' : Assign P V} (h : Consistent Γ) (hs : GStep Γ Γ') :
    Consistent Γ' := fun Γ'' hstar => h Γ'' (.step hs hstar)

/-- Consistency is preserved along every sequence of communication steps. -/
theorem Consistent.stepStar {Γ Γ' : Assign P V} (h : Consistent Γ)
    (hs : GStepStar Γ Γ') : Consistent Γ' := fun Γ'' hstar => h Γ'' (hs.trans hstar)

/-- **Deadlock-freedom**: a consistent assignment never reaches a deadlock. -/
theorem Consistent.deadlock_free {Γ Γ' : Assign P V} (h : Consistent Γ)
    (hs : GStepStar Γ Γ') : ¬ Deadlocked Γ' := by
  rintro ⟨hnd, hstuck⟩
  rcases h Γ' hs with hd | ⟨Γ'', hstep⟩
  · exact hnd hd
  · exact hstuck Γ'' hstep

/-- An assignment in which every party has finished admits no communication step. -/
theorem AllDone.no_step {Γ Γ' : Assign P V} (h : AllDone Γ) : ¬ GStep Γ Γ' := by
  intro hstep
  cases hstep with
  | comm hs hr hne hΦ hΨ => rw [h _] at hs; simp at hs

/-- A finished assignment is vacuously consistent. -/
theorem AllDone.consistent {Γ : Assign P V} (h : AllDone Γ) : Consistent Γ := by
  intro Γ' hstar
  cases hstar with
  | refl => exact Or.inl h
  | step hs _ => exact absurd hs h.no_step

end CatCrypt.Crypto.Choreography.Session
