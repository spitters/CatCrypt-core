/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Guess

/-!
# Tests of the guess of a branch

The hypotheses of `prBad_le_sum_guess` are met by the trivial guess (one guess, the system
itself, never wrong), and by two guesses that are both the system with complementary wrong
predicates covering every state: the loss factor is then `2`.

## Main results

* `t_guess_one` — one guess, loss factor `1`.
* `t_guess_two` — two guesses whose wrong predicates never hold together, loss factor `2`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.GuessTest

open CatCrypt.Crypto CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {τ E O ζ : Type}

/-- **One guess.** The system is its own guess, never wrong. -/
theorem t_guess_one (S : Sys τ E O) (bad : τ → Bool)
    (hbad : ∀ t e p, IsOutcome (S.step t e) p → bad t = true → bad p.1 = true)
    (Z : Env (Strat ζ E O) ζ) :
    prBad S bad Z ≤ ({()} : Finset Unit).card * prBad S bad Z :=
  prBad_le_card_mul_guess S (fun _ => S) {()} bad (fun _ _ => false) (fun _ => True)
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) trivial (fun _ _ _ _ _ => trivial)
    (fun t e p _ hp hb => hbad t e p hp hb) (fun _ _ _ _ _ _ _ h => h) (fun _ _ => rfl)
    (fun _ _ _ => ⟨(), by simp, rfl⟩) Z _ fun _ _ => le_rfl

/-- **Two guesses.** With a state predicate `q` kept by the steps, the guess `true` is wrong
where `q` fails and the guess `false` where it holds, so one guess is right at every state; the
loss factor is `2`. -/
theorem t_guess_two (S : Sys τ E O) (bad q : τ → Bool)
    (hbad : ∀ t e p, IsOutcome (S.step t e) p → bad t = true → bad p.1 = true)
    (hq : ∀ t e p, IsOutcome (S.step t e) p → q p.1 = q t) (hq0 : q S.init = false)
    (Z : Env (Strat ζ E O) ζ) :
    prBad S bad Z ≤ (Finset.univ : Finset Bool).card * prBad S bad Z := by
  refine prBad_le_card_mul_guess S (fun _ => S) Finset.univ bad
    (fun b t => if b then false else q t) (fun _ => True) (fun _ _ => rfl)
    (fun _ _ _ _ _ => rfl) trivial (fun _ _ _ _ _ => trivial)
    (fun t e p _ hp hb => hbad t e p hp hb) (fun b _ t e p _ hp hw => ?_)
    (fun b _ => by cases b <;> simp [hq0]) (fun _ _ _ => ⟨true, by simp, rfl⟩) Z _
    fun _ _ => le_rfl
  cases b
  · simpa [hq t e p hp] using hw
  · simp at hw

end CatCrypt.GameLang.GuessTest
