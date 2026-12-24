/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Multiparty
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

/-!
# A concrete consistent multiparty session

The smallest non-trivial witness that the multiparty consistency of
`Session/Multiparty.lean` is inhabited beyond finished sessions: two parties,
one message `0 → 1`. Party `0`'s protocol is `send 1`, party `1`'s is
`recv 0`; the single synchronous step reaches the finished assignment, and
`Γ0_consistent` proves the whole session is `Consistent` (progresses at every
reachable state — no deadlock) via `consistent_of_invariant` with the two-state
invariant `Γ = Γ0 ∨ AllDone Γ`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

/-- Two parties, one message `0 → 1`: party `0` sends to `1`, party `1`
receives from `0`, both then finished. -/
def Γ0 : Assign (Fin 2) Unit :=
  fun p => if p = 0 then .send 1 (fun _ => True) (fun _ => .done)
                    else .recv 0 (fun _ => True) (fun _ => .done)

/-- The finished assignment. -/
def Γdone : Assign (Fin 2) Unit := fun _ => .done

/-- The single communication step of the session. -/
theorem step_from_Γ0 : GStep Γ0 Γdone := by
  have h : Γdone = update (update Γ0 (0 : Fin 2) ((fun _ => MProto.done) ()))
            (1 : Fin 2) ((fun _ => MProto.done) ()) := by
    funext p; fin_cases p <;> rfl
  rw [h]
  exact GStep.comm (Γ := Γ0) (s := 0) (r := 1) (v := ())
    (Φ := fun _ => True) (Ψ := fun _ => True)
    (ks := fun _ => MProto.done) (kr := fun _ => MProto.done)
    rfl rfl (by decide) trivial trivial

/-- The two-party single-message session is multiparty-consistent. -/
theorem Γ0_consistent : Consistent Γ0 := by
  refine consistent_of_invariant (I := fun Γ => Γ = Γ0 ∨ AllDone Γ) ?_ ?_ (Or.inl rfl)
  · rintro Δ Δ' (rfl | hd) hstep
    · right
      cases hstep with
      | comm hs hr hne hΦ hΨ =>
        rename_i s r v Φ Ψ ks kr
        have hs0 : s = 0 := by
          rcases eq_or_ne s 0 with h | h
          · exact h
          · exfalso; rw [Γ0] at hs; simp [h] at hs
        subst hs0
        have hks : ks = fun _ => MProto.done := by
          have h2 := hs; simp only [Γ0, ite_eq_left] at h2
          exact (MProto.send.inj h2).2.2.symm
        have hr1 : r = 1 := by
          rcases eq_or_ne r 0 with h | h
          · exfalso; subst h; rw [Γ0] at hr; simp at hr
          · omega
        subst hr1
        have hkr : kr = fun _ => MProto.done := by
          have h2 := hr; simp only [Γ0] at h2
          exact (MProto.recv.inj h2).2.2.symm
        subst hks; subst hkr
        intro p; fin_cases p <;> simp [update]
    · exact absurd hstep hd.no_step
  · rintro Δ (rfl | hd)
    · exact Or.inr ⟨Γdone, step_from_Γ0⟩
    · exact Or.inl hd

end CatCrypt.Crypto.Choreography.Session
