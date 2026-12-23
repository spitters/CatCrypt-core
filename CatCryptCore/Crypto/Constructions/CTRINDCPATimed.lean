/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.CTRINDCPA
public import CatCryptCore.Crypto.OracleAdversaryTimed

/-!
# Substitution of step-prefixed programs for queries

`OracleAdv.Timed.subst impl A` replaces each query `d` of the costed adversary `A` by the
step-prefixed program `impl d`; it is the costed form of `OracleAdv.subst` with a step cost
per program and no cost for the call. Erasing the step costs gives the substitution of the
erased programs, and an adversary of time `T` with at most `q` queries, each replaced by a
program of time at most `t`, gives time at most `T + q * t`.

The costed forms of the CTR$ reductions `CTRINDCPA.ctrRorAdv` and `CTRINDCPA.ctxRorAdv`, in
the binder convention of `derive_timed`, are derived in `CatCrypt.Crypto.AESModes.CTRTimed`.

## Cost model

The registered costs of `CatCryptCore.Crypto.OracleAdversaryTimed`: one unit per `rand`
and per `query` node.

## Main definitions

* `OracleAdv.Timed.subst impl A` — the costed form of `OracleAdv.subst`

## Main results

* `OracleAdv.Timed.erase_subst`, `OracleAdv.Timed.timeBound_subst`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace OracleAdv

variable {D D₀ R R₀ α β : Type}

namespace Timed

/-- The adversary `A` with every query `d` replaced by the step-prefixed program
`impl d` (the costed form of `OracleAdv.subst`). -/
def subst (impl : D → ℕ × Timed D₀ R₀ R) : Timed D R α → ℕ × Timed D₀ R₀ α
  | ret a => (0, ret a)
  | rand p c k => (0, rand p (fun b => c b + (subst impl (k b)).1) fun b => (subst impl (k b)).2)
  | query d c k => delay (impl d).1 ((impl d).2.bind fun r => delay (c r) (subst impl (k r)))

/-- Erasure commutes with substitution. -/
theorem erase_subst (impl : D → ℕ × Timed D₀ R₀ R) (A : Timed D R α) :
    (subst impl A).2.erase =
      CatCrypt.Crypto.OracleAdv.subst (fun d => (impl d).2.erase) A.erase := by
  induction A with
  | ret a => rfl
  | rand p c k ih =>
    simp only [subst, erase, CatCrypt.Crypto.OracleAdv.subst_rand, ih]
  | query d c k ih =>
    simp only [subst, delay, erase, CatCrypt.Crypto.OracleAdv.subst_query, erase_bind, ih]

/-- An adversary of time `T` with at most `q` queries, each replaced by a program of time
at most `t`, gives time at most `T + q * t`. -/
theorem timeBound_subst (impl : D → ℕ × Timed D₀ R₀ R) {t : ℕ}
    (himpl : ∀ d, StepTimeBound (impl d) t) {A : Timed D R α} {T q : ℕ}
    (hA : A.TimeBound T) (hq : A.erase.IsQueryBound q) :
    StepTimeBound (subst impl A) (T + q * t) := by
  induction A generalizing T q with
  | ret a => exact ⟨Nat.zero_le _, trivial⟩
  | rand p c k ih =>
    have h1 := hA.1
    simp only [subst, stepTimeBound_zero, timeBound_rand_iff]
    refine ⟨by omega, fun b => ?_⟩
    have h2 := (hA.2 b).1
    exact (stepTimeBound_delay (c := c b) (ih b (hA.2 b).2 (hq b))).mono (by omega)
  | query d c k ih =>
    cases q with
    | zero => exact (hq : False).elim
    | succ q =>
      have hk : ∀ r : R, StepTimeBound (delay (c r) (subst impl (k r))) (T - 1 + q * t) :=
        fun r => (stepTimeBound_delay (ih r (hA.2 r).2 (hq r))).mono
          (by have := (hA.2 r).1; omega)
      have hi := himpl d
      have h := stepTimeBound_delay (c := (impl d).1) (timeBound_bind hi.2 hk)
      exact h.mono (by have := hi.1; have := hA.1; rw [Nat.add_mul, Nat.one_mul]; omega)

end Timed

end OracleAdv

end CatCrypt.Crypto
