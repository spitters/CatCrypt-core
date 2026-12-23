/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural

/-!
# Instances of transitivity, induction over the rounds and the union bound

Positive instances of the structural rules `Realizes.trans`,
`SqProto.indist_induction_rounds` and `SqHolds.forall` of
`CatCrypt.Crypto.SquirrelLogic.Structural`, over the Boolean names and the protocols of its
examples.

## Main results

* `guess_trans` — `guess_rewrite` followed by `fresh_global`: the guessing protocol is
  equivalent to the protocol with condition `false` outputting `n[1]`, with bound `q / 2 + 0`.
* `hyb_equiv` — a hybrid over two actions, whose condition is replaced by `false` one action at a
  time, each step by `fresh_local` with error `q / 2`; the bound is the sum over the rounds of
  the environment plus the distance at the end.
* `echo_forall` — the input differs from every name `n[j]`, `j` of the index set, with the sum of
  the errors, which is `q`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Transitivity -/

/-- The guessing protocol with condition `false` outputting the name `n[1]`. -/
noncomputable def guessQ1 : SqProto boolNames noFun oneAct :=
  guessQ.withOut () fun _ => .name () (Equiv.swap (0 : Fin 2) 1 0)

/-- `fresh` (global) on the protocol with condition `false`: the output `n[0]` is replaced by
`n[1]`, at bound `0`. -/
theorem guessQ_fresh_global :
    Indist guessQ.sys guessQ1.sys fun _ _ => 0 := by
  have e : guessQ.withOut () (fun _ => .name () 0) = guessQ := by
    unfold SqProto.withOut guessQ
    congr 1
  have h := fresh_global guessQ () () (fun _ => 0) (Equiv.swap 0 1)
    (fun y _ => ⟨fun b j => by simp [guessQ, STm.occurs],
      fun b j hb => (hb (Subsingleton.elim _ _)).elim⟩)
  rw [e] at h
  exact h

/-- **Transitivity**: `rewrite` and `fresh` compose, the bounds add. -/
theorem guess_trans :
    Indist guessP.sys guessQ1.sys fun _ Z => (Z.input.rounds : ℝ≥0∞) / 2 + 0 :=
  Realizes.trans guess_rewrite guessQ_fresh_global

/-! ## Induction over the rounds -/

/-- Two actions without index. -/
abbrev twoAct : ActSig where
  Act := Bool
  Ix _ := Unit

/-- The hybrid with the conditions of the actions below `k` replaced by `false`: the condition
of action `a` compares the input with the name `n[a]`. -/
def hyb (k : ℕ) : SqProto boolNames noFun twoAct where
  cond a _ := if a.toNat < k then .bool false else .eq .input (.name () (if a then 1 else 0))
  out _ _ := .input
  dep _ _ _ _ := false

/-- From the second hybrid on, all conditions are `false`. -/
theorem hyb_stable (k : ℕ) (hk : 2 ≤ k) : hyb k = hyb 2 := by
  unfold hyb
  congr 1
  funext a i
  cases a <;> simp [Bool.toNat] <;> omega

/-- One step of the hybrid: the condition of action `a` is replaced by `false`, with the error of
`fresh_local`. -/
theorem hyb_step (a : Bool) :
    Indist (hyb a.toNat).sys (hyb (a.toNat + 1)).sys fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / 2 := by
  have hf : SqHolds (hyb (a.toNat + 1))
      (freshFml (N := boolNames) () (if a then 1 else 0) fun _ _ => .input)
      fun _ Z => (Z.input.rounds : ℝ≥0∞) / 2 := by
    have := fresh_local (hyb (a.toNat + 1)) () (if a then 1 else 0) (fun _ _ => .input)
      (fun a' _ => by cases a' <;> cases a <;> simp [hyb, STm.occurs, Bool.toNat])
      (fun _ _ => by simp [STm.occurs])
    simpa [boolNames] using this
  refine UCCoupling.realizes_symm (SqProto.indist_rewrite_cond (P := hyb (a.toNat + 1))
    (Q := hyb a.toNat) (fun _ _ _ _ => rfl) rfl (SqHolds.mono ?_ hf))
  rintro ν ⟨a', i, inp, ex, out⟩ hx
  simp only [freshFml, STm.eval] at hx
  cases a' <;> cases a <;>
    simp_all [condAgree, SqProto.condVal, hyb, STm.eval, Msg.isTrue, Bool.toNat] <;> grind

/-- The bound of the step `i` of the hybrid. -/
noncomputable def hybBound (i : ℕ) : SqBound noFun twoAct :=
  fun _ Z => if i < 2 then (Z.input.rounds : ℝ≥0∞) / 2 else 0

/-- Each step of the hybrid has its bound. -/
theorem hyb_succ (i : ℕ) : Indist (hyb i).sys (hyb (i + 1)).sys (hybBound i) := by
  rcases i with _ | _ | i
  · exact hyb_step false
  · exact hyb_step true
  · have hb : hybBound (i + 2) = fun _ _ => 0 := by
      funext ζ Z
      simp [hybBound]
    rw [hb, hyb_stable (i + 2) (by omega), hyb_stable (i + 2 + 1) (by omega)]
    exact fun _ => DistC.refl _

/-- **Induction over the rounds**: the real hybrid is equivalent to the protocol with all
conditions `false`, with the bounds of the steps summed over the rounds, plus the distance at the
end. -/
theorem hyb_equiv :
    Indist (hyb 0).sys (hyb 2).sys fun ζ Z =>
      ∑ i ∈ Finset.range Z.input.rounds, hybBound i ζ Z + hybBound 1 ζ Z :=
  SqProto.indist_induction_rounds hyb (hyb 2) hybBound (hybBound 1) hyb_succ (by
    intro ζ Z
    rcases hr : Z.input.rounds with _ | _ | r
    · refine le_trans (Realizes.trans (hyb_succ 0) (hyb_succ 1) ζ Z) ?_
      simp [hybBound, hr]
    · exact hyb_succ 1 ζ Z
    · rw [hyb_stable (r + 1 + 1) (by omega)]
      exact le_trans ((fun _ => DistC.refl _ :
        Indist (hyb 2).sys (hyb 2).sys fun _ _ => 0) ζ Z) zero_le)

/-! ## The union bound -/

/-- The protocol that outputs its input under the condition `false`. -/
def echoQ : SqProto boolNames noFun oneAct where
  cond _ _ := .bool false
  out _ _ := .input
  dep _ _ _ _ := false

/-- The input differs from the name `n[j]` at every executed action, with error `q / 2`. -/
theorem echoQ_fresh (j : Fin 2) :
    SqHolds echoQ (freshFml (N := boolNames) () j fun _ _ => .input) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / 2 := by
  have := fresh_local echoQ () j (fun _ _ => .input)
    (fun _ _ => by simp [echoQ, STm.occurs]) (fun _ _ => by simp [STm.occurs])
  simpa [boolNames] using this

/-- **Union bound**: the input differs from `n[0]` and from `n[1]` at every executed action, with
the sum of the errors. -/
theorem echo_forall :
    SqHolds echoQ (fun ν x => decide (∀ j ∈ (Finset.univ : Finset (Fin 2)),
        freshFml (N := boolNames) () j (fun _ _ => .input) ν x = true))
      fun _ Z => ∑ _j ∈ (Finset.univ : Finset (Fin 2)), (Z.input.rounds : ℝ≥0∞) / 2 :=
  by
  convert SqHolds.forall (P := echoQ) (Finset.univ : Finset (Fin 2))
    (φ := fun j => freshFml (N := boolNames) () j fun _ _ => .input)
    (δ := fun _ _ Z => (Z.input.rounds : ℝ≥0∞) / 2) (fun j _ => echoQ_fresh j)

end CatCrypt.Crypto.SquirrelLogic.Examples
