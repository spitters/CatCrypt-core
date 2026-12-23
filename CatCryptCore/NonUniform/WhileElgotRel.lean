/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.NonUniform.WhileElgot
public import CatCryptCore.NonUniform.WhileRelationalLimit
public import CatCryptCore.Relational.Rules

/-!
# The lockstep pRHL rule for Elgot iterations

`rHoare_iterω` relates two Elgot iterations of `SPComp` whose bodies, from invariant-related
states, exit together or continue together. `rHoare_whileLoopS` is its instance at two
state-threading heap loops with synchronised guards.

The judgment at a body only gives a coupling of one step, and couplings of successive
approximants need not be comparable, so the pair predicate is not shown admissible. As for
`rHoare_whileLoop`, one chosen coupling of the bodies is threaded through the recursion on the
fuel: the family `iterJoint` is non-decreasing and its limit couples the two iterations.

## Main definitions

* `lockstepPost I Ψ`: both bodies exit with `Ψ`-related results or both continue in
  `I`-related states.
* `jointCont`, `iterJoint bj n`: the joint distribution of the lockstep run with fuel `n`,
  with `bj` coupling one execution of the two bodies.
* `StepCoupling f₁ f₂ I Ψ bj`: `bj` couples the two bodies from invariant-related states.

## Main results

* `iterJoint_mono`: the family is non-decreasing in the fuel.
* `iterJoint_bind_fst`, `iterJoint_bind_snd`: its marginals with fuel `n` are the two
  approximants with fuel `n`.
* `iterJoint_support`: every coupled pair of results satisfies the exit postcondition.
* `rHoare_iterω`: the lockstep rule for two iterations.
* `rHoare_whileLoopS`: the lockstep rule for two state-threading heap loops.

## References

* G. Barthe, B. Grégoire, S. Zanella Béguelin, *Formal certification of code-based
  cryptographic proofs*, POPL 2009 (the pRHL while rule).
* G. Barthe, F. Dupressoir, B. Grégoire, C. Kunz, B. Schmidt, P.-Y. Strub, *EasyCrypt: a
  tutorial*, FOSAD 2013 (the `while` tactic of pRHL).
* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017.

## Search words

relational Hoare logic, pRHL, while rule, lockstep, synchronised guards, coupling, loop
invariant, Elgot iteration, EasyCrypt
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.NonUniform

open CatCrypt.Core CatCrypt.Prob CatCrypt.Relational CatCrypt.Crypto.Elgot

variable {α₁ α₂ β₁ β₂ : Type}

/-! ## The lockstep postcondition of two bodies -/

/-- The postcondition of two Elgot bodies that run in lockstep: both exit with results related
by `Ψ`, or both continue in states related by the invariant `I`. -/
def lockstepPost (I : α₁ → α₂ → RPre) (Ψ : RPost β₁ β₂) : RPost (β₁ ⊕ α₁) (β₂ ⊕ α₂) :=
  fun r₁ h₁ r₂ h₂ =>
    match r₁, r₂ with
    | .inl b₁, .inl b₂ => Ψ b₁ h₁ b₂ h₂
    | .inr a₁, .inr a₂ => I a₁ a₂ h₁ h₂
    | _, _ => False

/-! ## The joint distribution of a fuel-bounded lockstep run -/

/-- The continuation of a coupled step of two bodies: the pair of results when both exit, the
joint distribution `k` of the remaining run when both continue, and failure otherwise. -/
noncomputable def jointCont
    (k : α₁ → α₂ → Heap → Heap → SDistr ((β₁ × Heap) × (β₂ × Heap))) :
    ((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap) → SDistr ((β₁ × Heap) × (β₂ × Heap))
  | ((.inl b₁, h₁), (.inl b₂, h₂)) => SDistr.pure ((b₁, h₁), (b₂, h₂))
  | ((.inr a₁, h₁), (.inr a₂, h₂)) => k a₁ a₂ h₁ h₂
  | _ => SDistr.fail

/-- The joint distribution of the lockstep run of two iterations with fuel `n`: `bj` couples
one execution of the two bodies and the remaining fuel is spent from the two resulting states
and heaps. -/
noncomputable def iterJoint
    (bj : α₁ → α₂ → Heap → Heap → SDistr (((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap))) :
    ℕ → α₁ → α₂ → Heap → Heap → SDistr ((β₁ × Heap) × (β₂ × Heap))
  | 0 => fun _ _ _ _ => SDistr.fail
  | n + 1 => fun a₁ a₂ h₁ h₂ => (bj a₁ a₂ h₁ h₂).bind (jointCont (iterJoint bj n))

variable {bj : α₁ → α₂ → Heap → Heap → SDistr (((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap))}

/-- Raising the fuel by one does not decrease the weight of a coupled pair. -/
theorem iterJoint_apply_le_succ
    (bj : α₁ → α₂ → Heap → Heap → SDistr (((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap))) :
    ∀ (n : ℕ) (a₁ : α₁) (a₂ : α₂) (h₁ h₂ : Heap) (x : (β₁ × Heap) × (β₂ × Heap)),
      iterJoint bj n a₁ a₂ h₁ h₂ (some x) ≤ iterJoint bj (n + 1) a₁ a₂ h₁ h₂ (some x) := by
  intro n
  induction n with
  | zero =>
    intro a₁ a₂ h₁ h₂ x
    change SDistr.fail (some x) ≤ _
    rw [SDistr.fail_apply_some]
    exact zero_le
  | succ n ih =>
    intro a₁ a₂ h₁ h₂ x
    refine SDistr.bind_apply_mono _ _ fun pq => ?_
    rcases pq with ⟨⟨b₁ | a₁', h₁'⟩, ⟨b₂ | a₂', h₂'⟩⟩
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact ih a₁' a₂' h₁' h₂' x

/-- The weight of a coupled pair is non-decreasing in the fuel. -/
theorem iterJoint_mono
    (bj : α₁ → α₂ → Heap → Heap → SDistr (((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap)))
    (a₁ : α₁) (a₂ : α₂) (h₁ h₂ : Heap) : MonoSeq fun n => iterJoint bj n a₁ a₂ h₁ h₂ := by
  intro n m hnm x
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (iterJoint_apply_le_succ bj m a₁ a₂ h₁ h₂ x)

/-! ## A chosen coupling of the two bodies -/

/-- `bj` couples the two bodies from invariant-related states: its marginals are the bodies
and its support lies in the lockstep postcondition. -/
def StepCoupling (f₁ : α₁ → SPComp (β₁ ⊕ α₁)) (f₂ : α₂ → SPComp (β₂ ⊕ α₂))
    (I : α₁ → α₂ → RPre) (Ψ : RPost β₁ β₂)
    (bj : α₁ → α₂ → Heap → Heap → SDistr (((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap))) : Prop :=
  ∀ a₁ a₂ h₁ h₂, I a₁ a₂ h₁ h₂ →
    ((bj a₁ a₂ h₁ h₂).bind fun q => SDistr.pure q.1) = f₁ a₁ h₁ ∧
    ((bj a₁ a₂ h₁ h₂).bind fun q => SDistr.pure q.2) = f₂ a₂ h₂ ∧
    ∀ p q, bj a₁ a₂ h₁ h₂ (some (p, q)) ≠ 0 → lockstepPost I Ψ p.1 p.2 q.1 q.2

variable {f₁ : α₁ → SPComp (β₁ ⊕ α₁)} {f₂ : α₂ → SPComp (β₂ ⊕ α₂)} {I : α₁ → α₂ → RPre}
  {Ψ : RPost β₁ β₂}

/-- The body judgment supplies a coupling of the two bodies at every pair of states and
heaps. -/
theorem exists_stepCoupling
    (hbody : ∀ a₁ a₂, rHoare (I a₁ a₂) (f₁ a₁) (f₂ a₂) (lockstepPost I Ψ)) :
    ∃ bj, StepCoupling f₁ f₂ I Ψ bj := by
  classical
  have hex : ∀ a₁ a₂ h₁ h₂, ∃ d : SDistr (((β₁ ⊕ α₁) × Heap) × ((β₂ ⊕ α₂) × Heap)),
      I a₁ a₂ h₁ h₂ →
        (d.bind fun q => SDistr.pure q.1) = f₁ a₁ h₁ ∧
        (d.bind fun q => SDistr.pure q.2) = f₂ a₂ h₂ ∧
        ∀ p q, d (some (p, q)) ≠ 0 → lockstepPost I Ψ p.1 p.2 q.1 q.2 := by
    intro a₁ a₂ h₁ h₂
    by_cases hI : I a₁ a₂ h₁ h₂
    · obtain ⟨c, hc⟩ := hbody a₁ a₂ h₁ h₂ hI
      exact ⟨c.joint, fun _ => ⟨SDistr.eq_of_some_eq c.left_marginal,
        SDistr.eq_of_some_eq c.right_marginal, fun p q => hc p q⟩⟩
    · exact ⟨SDistr.fail, fun h => absurd h hI⟩
  choose bj hbj using hex
  exact ⟨bj, hbj⟩

/-! ## The marginals and the support of the family -/

/-- The left marginal of the coupling with fuel `n` is the left approximant with fuel `n`. -/
theorem iterJoint_bind_fst (hbj : StepCoupling f₁ f₂ I Ψ bj) :
    ∀ (n : ℕ) (a₁ : α₁) (a₂ : α₂) (h₁ h₂ : Heap), I a₁ a₂ h₁ h₂ →
      ((iterJoint bj n a₁ a₂ h₁ h₂).bind fun q => SDistr.pure q.1) = iterApprox f₁ n a₁ h₁ := by
  intro n
  induction n with
  | zero =>
    intro a₁ a₂ h₁ h₂ _
    change (SDistr.fail.bind _) = _
    rw [SDistr.bind_fail]
    rfl
  | succ n ih =>
    intro a₁ a₂ h₁ h₂ hI
    obtain ⟨hm₁, _, hsup⟩ := hbj a₁ a₂ h₁ h₂ hI
    change ((bj a₁ a₂ h₁ h₂).bind (jointCont (iterJoint bj n))).bind (fun q => SDistr.pure q.1)
      = (f₁ a₁ h₁).bind fun q => Sum.elim pure (iterApprox f₁ n) q.1 q.2
    rw [SDistr.bind_assoc, ← hm₁, SDistr.bind_assoc]
    refine SDistr.bind_congr_support fun pq hne => ?_
    rw [SDistr.pure_bind]
    have hp := hsup pq.1 pq.2 hne
    rcases pq with ⟨⟨b₁ | a₁', h₁'⟩, ⟨b₂ | a₂', h₂'⟩⟩
    · exact SDistr.pure_bind _ _
    · exact hp.elim
    · exact hp.elim
    · exact ih a₁' a₂' h₁' h₂' hp

/-- The right marginal of the coupling with fuel `n` is the right approximant with fuel
`n`. -/
theorem iterJoint_bind_snd (hbj : StepCoupling f₁ f₂ I Ψ bj) :
    ∀ (n : ℕ) (a₁ : α₁) (a₂ : α₂) (h₁ h₂ : Heap), I a₁ a₂ h₁ h₂ →
      ((iterJoint bj n a₁ a₂ h₁ h₂).bind fun q => SDistr.pure q.2) = iterApprox f₂ n a₂ h₂ := by
  intro n
  induction n with
  | zero =>
    intro a₁ a₂ h₁ h₂ _
    change (SDistr.fail.bind _) = _
    rw [SDistr.bind_fail]
    rfl
  | succ n ih =>
    intro a₁ a₂ h₁ h₂ hI
    obtain ⟨_, hm₂, hsup⟩ := hbj a₁ a₂ h₁ h₂ hI
    change ((bj a₁ a₂ h₁ h₂).bind (jointCont (iterJoint bj n))).bind (fun q => SDistr.pure q.2)
      = (f₂ a₂ h₂).bind fun q => Sum.elim pure (iterApprox f₂ n) q.1 q.2
    rw [SDistr.bind_assoc, ← hm₂, SDistr.bind_assoc]
    refine SDistr.bind_congr_support fun pq hne => ?_
    rw [SDistr.pure_bind]
    have hp := hsup pq.1 pq.2 hne
    rcases pq with ⟨⟨b₁ | a₁', h₁'⟩, ⟨b₂ | a₂', h₂'⟩⟩
    · exact SDistr.pure_bind _ _
    · exact hp.elim
    · exact hp.elim
    · exact ih a₁' a₂' h₁' h₂' hp

/-- Every pair of results coupled at any fuel satisfies the exit postcondition. -/
theorem iterJoint_support (hbj : StepCoupling f₁ f₂ I Ψ bj) :
    ∀ (n : ℕ) (a₁ : α₁) (a₂ : α₂) (h₁ h₂ : Heap), I a₁ a₂ h₁ h₂ →
      ∀ (p : β₁ × Heap) (q : β₂ × Heap),
        iterJoint bj n a₁ a₂ h₁ h₂ (some (p, q)) ≠ 0 → Ψ p.1 p.2 q.1 q.2 := by
  intro n
  induction n with
  | zero =>
    intro a₁ a₂ h₁ h₂ _ p q hne
    exact absurd (SDistr.fail_apply_some (p, q)) hne
  | succ n ih =>
    intro a₁ a₂ h₁ h₂ hI p q hne
    obtain ⟨_, _, hsup⟩ := hbj a₁ a₂ h₁ h₂ hI
    obtain ⟨pq, hpq, hrest⟩ := exists_ne_zero_of_bind_apply_ne_zero hne
    have hp := hsup pq.1 pq.2 hpq
    rcases pq with ⟨⟨b₁ | a₁', h₁'⟩, ⟨b₂ | a₂', h₂'⟩⟩
    · have heq : ((b₁, h₁'), (b₂, h₂')) = (p, q) :=
        (SDistr.mem_support_pure_iff _ (p, q)).mp hrest
      cases heq
      exact hp
    · exact hp.elim
    · exact hp.elim
    · exact ih a₁' a₂' h₁' h₂' hp p q hrest

/-! ## The rules -/

/-- **Lockstep pRHL rule** for two Elgot iterations (the synchronised while rule of pRHL:
Barthe, Grégoire, Zanella Béguelin, POPL 2009, rule `[while]`; EasyCrypt `while` with one
invariant on both sides): two bodies that, from invariant-related states, exit together with
`Ψ`-related results or continue together in invariant-related states give `Ψ`-related
iterations. The coupling is the limit of the non-decreasing family `iterJoint`. -/
theorem rHoare_iterω (f₁ : α₁ → SPComp (β₁ ⊕ α₁)) (f₂ : α₂ → SPComp (β₂ ⊕ α₂))
    (I : α₁ → α₂ → RPre) (Ψ : RPost β₁ β₂)
    (hbody : ∀ a₁ a₂, rHoare (I a₁ a₂) (f₁ a₁) (f₂ a₂) (lockstepPost I Ψ))
    (a₁ : α₁) (a₂ : α₂) :
    rHoare (I a₁ a₂) (iterω f₁ a₁) (iterω f₂ a₂) Ψ := by
  obtain ⟨bj, hbj⟩ := exists_stepCoupling hbody
  intro h₁ h₂ hI
  refine ⟨⟨mlim (fun n => iterJoint bj n a₁ a₂ h₁ h₂) (iterJoint_mono bj a₁ a₂ h₁ h₂),
    fun p => ?_, fun p => ?_⟩, fun p q hne => ?_⟩
  · rw [mlim_bind, mlim_apply_some, iterω_apply_some]
    exact iSup_congr fun n => by rw [iterJoint_bind_fst hbj n a₁ a₂ h₁ h₂ hI]
  · rw [mlim_bind, mlim_apply_some, iterω_apply_some]
    exact iSup_congr fun n => by rw [iterJoint_bind_snd hbj n a₁ a₂ h₁ h₂ hI]
  · obtain ⟨n, hn⟩ : ∃ n, iterJoint bj n a₁ a₂ h₁ h₂ (some (p, q)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (by simpa [mlim_apply_some] using hcon)
    exact iterJoint_support hbj n a₁ a₂ h₁ h₂ hI p q hn

/-- **Lockstep pRHL rule** for two state-threading heap loops (the EasyCrypt `while` rule
with synchronised guards; Barthe, Grégoire, Zanella Béguelin, POPL 2009): an invariant on the
two states and heaps that makes the guards agree, and bodies that preserve it under the
guard, give loops that end in the invariant with both guards false. -/
theorem rHoare_whileLoopS {σ₁ σ₂ : Type} (guard₁ : σ₁ → Heap → Bool)
    (guard₂ : σ₂ → Heap → Bool) (body₁ : σ₁ → SPComp σ₁) (body₂ : σ₂ → SPComp σ₂)
    (I : σ₁ → σ₂ → RPre)
    (hguard : ∀ s₁ s₂ h₁ h₂, I s₁ s₂ h₁ h₂ → guard₁ s₁ h₁ = guard₂ s₂ h₂)
    (hbody : ∀ s₁ s₂, rHoare (fun h₁ h₂ => I s₁ s₂ h₁ h₂ ∧ guard₁ s₁ h₁ = true)
      (body₁ s₁) (body₂ s₂) (fun s₁' h₁ s₂' h₂ => I s₁' s₂' h₁ h₂)) (s₁ : σ₁) (s₂ : σ₂) :
    rHoare (I s₁ s₂) (whileLoopS guard₁ body₁ s₁) (whileLoopS guard₂ body₂ s₂)
      (fun s₁' h₁ s₂' h₂ => I s₁' s₂' h₁ h₂ ∧ guard₁ s₁' h₁ = false ∧
        guard₂ s₂' h₂ = false) := by
  rw [whileLoopS_eq_iterω, whileLoopS_eq_iterω]
  refine rHoare_iterω _ _ I _ (fun s₁ s₂ h₁ h₂ hI => ?_) s₁ s₂
  have hg := hguard s₁ s₂ h₁ h₂ hI
  rw [heapWhileBody_apply, heapWhileBody_apply, ← hg]
  cases hg₁ : guard₁ s₁ h₁ with
  | false =>
    exact rHoare_ret (Φ := fun k₁ k₂ => I s₁ s₂ k₁ k₂ ∧ guard₁ s₁ k₁ = false ∧
        guard₂ s₂ k₂ = false) (a := Sum.inl s₁) (b := Sum.inl s₂)
      (fun _ _ hΦ => hΦ) h₁ h₂ ⟨hI, hg₁, hg ▸ hg₁⟩
  | true =>
    exact rHoare_bind (hbody s₁ s₂) (fun s₁' s₂' => rHoare_ret fun _ _ hΦ => hΦ)
      h₁ h₂ ⟨hI, hg₁⟩

end CatCrypt.NonUniform
