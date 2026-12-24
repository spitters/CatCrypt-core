/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleSimulation
public import Std.WP

/-!
# Weakest preconditions for the runs of an oracle adversary

The runs of an oracle adversary against a fixed stateful oracle carry a weakest-precondition
instance of `Std.WP` whose triples are the postconditions on the support of the run: a
postcondition holds at every outcome of positive probability. The instance is keyed by the
wrapper `OAt O`, and the `@[spec]` lemmas for return, query, sampling and bind let `vcgen` prove
support postconditions of whole runs.

## Main definitions

* `OracleAdv.RunSP` — a postcondition on the support of a run, with its rules for return,
  query, bind, weakening and sampling.
* `OAt O α`, `OAt.of` — an oracle adversary read against the oracle `O`.
* `OAt.instWP` — the `Std.WP` instance: `wp (of O P) post e s` is `RunSP O P s post`.

## Main results

* `OAt.runSP_iff_triple` — a support postcondition is a triple.
* `OAt.Spec.ret`, `OAt.Spec.query`, `OAt.Spec.rand`, `OAt.Spec.bind` — the specifications of
  the constructors and of `OracleAdv.bind`, in continuation-passing form.
* `OAt.triple_of_runSP` — a family of support postconditions as a specification.
-/

@[expose] public section

set_option autoImplicit false
set_option experimental.vcgen true

namespace CatCrypt.Crypto

open Std.WP Lean.Order

namespace OracleAdv

section RunSP

variable {D R α β S : Type}

/-- Every outcome in the support of the run of `P` against `O` from `s` satisfies `Q`. -/
def RunSP (O : S → D → PMF (R × S)) (P : OracleAdv D R α) (s : S) (Q : α → S → Prop) : Prop :=
  ∀ x ∈ (OracleAdv.run O P s).support, Q x.1 x.2

/-- A returned value satisfies a postcondition that holds of it. -/
theorem RunSP.ret (O : S → D → PMF (R × S)) (a : α) (s : S) (Q : α → S → Prop) (h : Q a s) :
    RunSP O (.ret a) s Q := by
  intro x hx
  rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
  subst hx
  exact h

/-- A query satisfies a postcondition that its continuation satisfies at every answer in the
support of the oracle. -/
theorem RunSP.query (O : S → D → PMF (R × S)) (d : D) (k : R → OracleAdv D R α) (s : S)
    (Q : α → S → Prop) (h : ∀ y ∈ (O s d).support, RunSP O (k y.1) y.2 Q) :
    RunSP O (.query d k) s Q := by
  intro x hx
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  exact h y hy x hx

/-- Sequential composition of postconditions. -/
theorem RunSP.bind (O : S → D → PMF (R × S)) (P : OracleAdv D R α) (f : α → OracleAdv D R β)
    (s : S) (Q : β → S → Prop) (h : RunSP O P s fun a t => RunSP O (f a) t Q) :
    RunSP O (P.bind f) s Q := by
  intro x hx
  rw [OracleAdv.run_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  exact h y hy x hx

/-- Weakening of a postcondition. -/
theorem RunSP.mono (O : S → D → PMF (R × S)) (P : OracleAdv D R α) (s : S)
    (Q Q' : α → S → Prop) (h : RunSP O P s Q) (hQ : ∀ a t, Q a t → Q' a t) :
    RunSP O P s Q' :=
  fun x hx => hQ _ _ (h x hx)

/-- A sampling step satisfies a postcondition that its continuation satisfies at every sample
of the support. -/
theorem RunSP.rand {γ : Type} (O : S → D → PMF (R × S)) (p : PMF γ) (k : γ → OracleAdv D R α)
    (s : S) (Q : α → S → Prop) (h : ∀ b ∈ p.support, RunSP O (k b) s Q) :
    RunSP O (.rand p k) s Q := by
  intro x hx
  rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
  obtain ⟨b, hb, hx⟩ := hx
  exact h b hb x hx

end RunSP

end OracleAdv

open OracleAdv (RunSP)

/-- An oracle adversary read against the oracle `O`. -/
def OAt {D R S : Type} (_O : S → D → PMF (R × S)) (α : Type) : Type 1 := OracleAdv D R α

namespace OAt

variable {D R S α β : Type} (O : S → D → PMF (R × S))

/-- The adversary `P` read against the oracle `O`. -/
def of (P : OracleAdv D R α) : OAt O α := P

/-- The weakest precondition of `of O P` at `post` is the support postcondition `post` of the
run of `P` against `O`. -/
instance instWP : WP (OAt O α) α (S → Prop) EStack⟨⟩ where
  trans P := PredTrans.mk (fun post _ s => RunSP O P s post)
    fun hpost _ _ h => RunSP.mono _ _ _ _ _ h fun a t => hpost a t

/-- The weakest precondition is the support postcondition of the run (unfolding lemma of
`instWP`). -/
@[simp, grind =] theorem wp_apply (P : OracleAdv D R α) (post : α → S → Prop) (e : EStack⟨⟩)
    (s : S) : wp (of O P) post e s = RunSP O P s post := by
  show (PredTrans.mk _ _).apply post e s = _
  rw [PredTrans.apply_mk]
  rfl

/-- A support postcondition is a triple whose precondition fixes the start state. -/
theorem runSP_iff_triple (P : OracleAdv D R α) (s : S) (Q : α → S → Prop) :
    RunSP O P s Q ↔ ⦃ fun s' => s' = s ⦄ of O P ⦃ Q ⦄ :=
  ⟨fun h => ⟨fun s' hs => by subst hs; rwa [wp_apply]⟩, fun h => by simpa only [wp_apply] using h.le_wp s rfl⟩

/-- A sampling step satisfies a postcondition that its continuation satisfies at every sample
of the support. -/
theorem runSP_rand {γ : Type} (p : PMF γ) (k : γ → OracleAdv D R α) (s : S)
    (Q : α → S → Prop) (h : ∀ b ∈ p.support, RunSP O (k b) s Q) :
    RunSP O (.rand p k) s Q :=
  RunSP.rand O p k s Q h

/-- The specification of a return. -/
@[spec] theorem Spec.ret (a : α) (post : α → S → Prop) (e : EStack⟨⟩) :
    Triple (of O (OracleAdv.ret a)) (fun s => post a s) post e :=
  ⟨fun s h => by simp only [wp_apply] at h ⊢; exact RunSP.ret O a s post h⟩

/-- The specification of a query: the continuation's weakest precondition at every answer and
next state in the support of the oracle. -/
@[spec] theorem Spec.query (d : D) (k : R → OracleAdv D R α) (post : α → S → Prop)
    (e : EStack⟨⟩) :
    Triple (of O (OracleAdv.query d k))
      (fun s => ∀ y ∈ (O s d).support, wp (of O (k y.1)) post e y.2) post e :=
  ⟨fun s h => by simp only [wp_apply] at h ⊢; exact RunSP.query O d k s post h⟩

/-- The specification of a sampling step: the continuation's weakest precondition at every
sample in the support. -/
@[spec] theorem Spec.rand {γ : Type} (p : PMF γ) (k : γ → OracleAdv D R α)
    (post : α → S → Prop) (e : EStack⟨⟩) :
    Triple (of O (OracleAdv.rand p k))
      (fun s => ∀ b ∈ p.support, wp (of O (k b)) post e s) post e :=
  ⟨fun s h => by simp only [wp_apply] at h ⊢; exact RunSP.rand O p k s post h⟩

/-- The specification of `OracleAdv.bind`: the weakest precondition of the first program at the
weakest precondition of the continuation. -/
@[spec] theorem Spec.bind (P : OracleAdv D R α) (f : α → OracleAdv D R β)
    (post : β → S → Prop) (e : EStack⟨⟩) :
    Triple (of O (P.bind f))
      (wp (of O P) (fun a => wp (of O (f a)) post e) e) post e :=
  ⟨fun s h => by
    rw [wp_apply] at h ⊢
    exact RunSP.bind O P f s post
      (RunSP.mono _ _ _ _ _ h fun a t ht => by rwa [wp_apply] at ht)⟩

/-- **A family of support postconditions as a specification.** When `P` satisfies `Q s` from
every start state `s` with `pre s`, the triple of `P` holds for every postcondition that
`Q s` implies. -/
theorem triple_of_runSP (P : OracleAdv D R α) (pre : S → Prop) (Q : S → α → S → Prop)
    (h : ∀ s, pre s → RunSP O P s (Q s)) (post : α → S → Prop) (e : EStack⟨⟩) :
    Triple (of O P) (fun s => pre s ∧ ∀ a t, Q s a t → post a t) post e :=
  ⟨fun s hs => by rw [wp_apply]; exact RunSP.mono O P s (Q s) post (h s hs.1) hs.2⟩

/-- `vcgen` proves the postcondition of one query followed by a return. -/
example (d : D) (s0 : S) (f : R → α) (Q : α → S → Prop)
    (h : ∀ y ∈ (O s0 d).support, Q (f y.1) y.2) :
    ⦃ fun s => s = s0 ⦄ (of O (OracleAdv.query d (fun r => .ret (f r)))) ⦃ Q ⦄ := by
  vcgen
  grind

end OAt

end CatCrypt.Crypto
