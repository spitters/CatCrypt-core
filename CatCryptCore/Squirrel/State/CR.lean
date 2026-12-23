/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Fresh
public import CatCryptCore.Squirrel.CR

/-!
# The `collision` rule for protocols with cells

Known-key collision resistance for the protocols with mutable cells of
`CatCrypt.Crypto.SquirrelLogic.State.Semantics`: the formula `crFml` of
`CatCrypt.Crypto.SquirrelLogic.CR` holds at every executed instance except with the collision
advantage of the reduction `crRedS`, which receives the key, draws the other names, runs the
environment against the protocol with its store and outputs the pair `crWitness` of the final
history.

## Main results

* `SqProtoS.prBad_sysS_eq_sample` — the flag of the run of the system of a protocol with cells
  is the flag of the run of the steps `stepKS` at a valuation drawn at the start.
* `crRedS` — the reduction, a collision-finding adversary of `CR_Search_Game`.
* `collision_ruleS` — `SqHoldsHS P (crFml …)` with the bound
  `CR_Search_Advantage hs (crRedS P … Z)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Game CR_Search_Advantage)
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- The flag of a bad event of Squirrel states, false at the empty history and store, along the
run of the system of a protocol with cells, read at the Squirrel states of the configurations, is
the flag of the run of the steps `stepKS` at a valuation drawn at the start. -/
theorem SqProtoS.prBad_sysS_eq_sample (P : SqProtoS N F A C) (bad : SqStateS F A C → Bool)
    (hbad : ∀ o, bad (o, ([], fun _ => none)) = false) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sysS (fun c => bad (P.absS c)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (loop (P.stepSys ν) (fun t => bad (some ν, t)) Z.input Z.input.rounds
          (Z.input.init, ([], fun _ => none), false)) fun c => SPComp.pure c.2.2) Z.heap := by
  rw [prTrue_bind_sample, P.prBad_sysS_eq bad hbad Z]
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold prBad run
  change _ * prTrue (SPComp.bind (loop _ _ _ _
    (Z.input.init, ([], fun _ => none), bad (some ν, ([], fun _ => none)))) _) _ = _
  rw [hbad]

section Rule

variable (hs : HashScheme) (k : N.Sym) (i₀ : N.Idx k) (e : hs.Key ≃ N.Val k)
  (enc : SqMsg F → hs.Input) (u v : (a : A.Act) → A.Ix a → STm N F Empty)

/-- **The reduction of `collision` for protocols with cells.** Given the key `κ`, it draws the
other names, sets `k[i₀]` to the value of `κ`, runs the environment `Z` from its heap against the
steps `stepKS` of the protocol at that valuation, and outputs the pair of `crWitness` at the final
history. -/
noncomputable def crRedS (P : SqProtoS N F A C) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : Assumptions.CR_Search_Adversary hs :=
  fun κ _ => (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
    SPComp.bind (loop (P.stepSys (ν.set k i₀ (e κ)))
      (fun t => locBad (crFml hs k i₀ e enc u v) (some (ν.set k i₀ (e κ)), t.1))
      Z.input Z.input.rounds (Z.input.init, ([], fun _ => none), false))
      fun c => SPComp.pure (crWitness hs k i₀ e enc u v (some (ν.set k i₀ (e κ)), c.2.1.1)))
    Z.heap

/-- Along the run of the steps `stepKS` at the valuation `ν`, the flag is at most the collision
test of the witness at the final history. -/
theorem prTrue_loop_flag_le_witnessS (P : SqProtoS N F A C) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) (κ : hs.Key) (ν : NameVal N) (hν : ν k i₀ = e κ) :
    ∀ (n : ℕ) (z : ζ) (t : SqHist F A × SqStore F C) (b : Bool) (h₀ : Heap),
      (b = true → locBad (crFml hs k i₀ e enc u v) (some ν, t.1) = true) →
      prTrue (SPComp.bind (loop (P.stepSys ν)
          (fun t => locBad (crFml hs k i₀ e enc u v) (some ν, t.1))
          Z n (z, t, b)) fun c => SPComp.pure c.2.2) h₀ ≤
        prTrue (SPComp.bind (loop (P.stepSys ν)
          (fun t => locBad (crFml hs k i₀ e enc u v) (some ν, t.1)) Z n
          (z, t, b)) fun c => SPComp.pure
            (decide (hs.hash κ (crWitness hs k i₀ e enc u v (some ν, c.2.1.1)).1 =
                hs.hash κ (crWitness hs k i₀ e enc u v (some ν, c.2.1.1)).2 ∧
              (crWitness hs k i₀ e enc u v (some ν, c.2.1.1)).1 ≠
                (crWitness hs k i₀ e enc u v (some ν, c.2.1.1)).2))) h₀ := by
  intro n
  induction n with
  | zero =>
    intro z t b h₀ hb
    simp only [loop, SPComp.pure_bind]
    cases b
    · simp [prTrue_pure]
    · have := crWitness_collides hs k i₀ e enc u v κ ν hν t.1 (hb rfl)
      simp [prTrue_pure, this]
  | succ n ih =>
    intro z t b h₀ hb
    simp only [loop, SPComp.bind_assoc, P.stepSys_step, SPComp.pure_bind]
    refine prTrue_bind_le_of_le _ _ _ _ fun a _ => ?_
    refine prTrue_bind_le_of_le _ _ _ _ fun z' h' => ?_
    refine ih z' _ _ h' fun hb' => ?_
    have := SqProtoS.locBad_stepKS_or P (crFml hs k i₀ e enc u v) ν ν t a.2
    cases b <;> simp_all

/-- **The `collision` rule for protocols with cells.** If the key of the hash `hs` is the name
`k[i₀]` (through the bijection `e`), then at every executed action instance the encodings of `u`
and `v` have different hashes or are equal, except with probability the collision advantage of
the reduction `crRedS`. No condition is put on the occurrences of `k[i₀]`, in the initial and
update terms included: the reduction knows the key. -/
theorem collision_ruleS (P : SqProtoS N F A C) :
    SqHoldsHS P (fun ν _ x => crFml hs k i₀ e enc u v ν x) fun _ Z =>
      CR_Search_Advantage hs (crRedS hs k i₀ e enc u v P Z) := by
  intro ζ Z
  have hloc : (fun c => locBadH (fun ν _ x => crFml hs k i₀ e enc u v ν x)
      ((P.absS c).1, (P.absS c).2.1)) =
      fun c => locBad (crFml hs k i₀ e enc u v) ((P.absS c).1, (P.absS c).2.1) := by
    funext c
    generalize P.absS c = st
    rcases st with ⟨_ | ν, h, w⟩ <;> rfl
  change prBad P.sysS (fun c => locBadH (fun ν _ x => crFml hs k i₀ e enc u v ν x)
    ((P.absS c).1, (P.absS c).2.1)) Z ≤ _
  rw [hloc, P.prBad_sysS_eq_sample (fun st => locBad (crFml hs k i₀ e enc u v) (st.1, st.2.1))
      (fun o => by cases o <;> rfl) Z, sample_bind_set k i₀,
    SPComp.isPure_bind_comm_left (SPComp.sample (NameVal N)) (SPComp.sample (N.Val k)) _
      (SPComp.sample_isPure _), prTrue_bind_sample]
  unfold CR_Search_Advantage CR_Search_Game
  change _ ≤ prTrue (SPComp.bind (SPComp.sample hs.Key) fun κ =>
    SPComp.bind (crRedS hs k i₀ e enc u v P Z κ) fun p =>
      SPComp.pure (decide (hs.hash κ p.1 = hs.hash κ p.2 ∧ p.1 ≠ p.2))) Heap.empty
  rw [prTrue_bind_sample, ← Equiv.sum_comp e, Fintype.card_congr e]
  refine Finset.sum_le_sum fun κ _ => mul_le_mul_right ?_ _
  change _ ≤ prTrue (SPComp.bind (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
    SPComp.bind (loop (P.stepSys (ν.set k i₀ (e κ)))
      (fun t => locBad (crFml hs k i₀ e enc u v) (some (ν.set k i₀ (e κ)), t.1))
      Z.input Z.input.rounds (Z.input.init, ([], fun _ => none), false)) fun c =>
        SPComp.pure (crWitness hs k i₀ e enc u v (some (ν.set k i₀ (e κ)), c.2.1.1))) fun p =>
      SPComp.pure (decide (hs.hash κ p.1 = hs.hash κ p.2 ∧ p.1 ≠ p.2))) Z.heap
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  refine prTrue_bind_le_of_le _ _ _ _ fun ν h' => ?_
  exact prTrue_loop_flag_le_witnessS hs k i₀ e enc u v P Z.input κ _ (by simp [NameVal.set]) _
    _ _ false h' (by simp)

end Rule

end CatCrypt.Crypto.SquirrelLogic
