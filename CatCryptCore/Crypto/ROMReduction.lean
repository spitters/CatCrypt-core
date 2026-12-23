/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDSL

/-!
# ROM Bijection Reduction Combinators

Reusable infrastructure for the **Random Oracle Model (ROM) bijection** proof
pattern, which appears throughout the codebase:

  *If the real game applies a bijection to a uniformly-sampled value,
   the result is uniform, so real = ideal and UC emulation holds at ε = 0.*

## The Pattern

Many cryptographic proofs share this 3-step structure:

1. **Bijection**: Identify an equivalence `e : α ≃ β` (e.g., `x ↦ x^sk`,
   `rsa_inv sk`, `xor_bij m`, `rerandomize A`)
2. **Game equality**: `sample α >>= (k ∘ e) = sample β >>= k`
   (via `SPComp.sample_bind_equiv`)
3. **UC lift**: Game equality → `UCEmulates 0`
   (via `UCEmulates_of_game_eq`)

## Where This Pattern Appears

| Scheme | Bijection | File |
|--------|-----------|------|
| CoinToss | `addEquiv p a` | `Examples/CoinToss.lean` |
| Sigma | `xorTransformBij x e` | `Examples/Sigma_UC.lean` |
| Signal TR | `wxorEquiv pqKey` | `Crypto/Signal/TripleRatchet.lean` |

## Main Definitions

* `UCEmulates_zero_of_sample_bijection` — one-shot: bijection → UCEmulates 0
* `AdvantageA_zero_of_sample_bijection` — bijection → AdvantageA = 0
* `game_eq_of_sample_bijection` — bijection → game equality

## References

* CatCrypt `SPComp.sample_bind_equiv` (Core/Code.lean)
* CatCrypt `SDistr.uniform_bind_equiv_comp` (Prob/SDistr.lean)
-/

@[expose] public section

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

namespace CatCrypt.Crypto.ROMReduction

variable {α β γ : Type*}

/-! ## Game-Level Combinators -/

/-- Game equality from bijection: sampling `α` and applying `e` gives
    the same game as sampling `β` directly (with `pure` continuation). -/
theorem game_eq_of_sample_bijection [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
    {hon : Type*}
    (e : α ≃ β) (f : β → γ) :
    (fun (_ : hon) =>
      SPComp.bind (SPComp.sample α) (fun a => SPComp.pure (f (e a)))) =
    (fun (_ : hon) =>
      SPComp.bind (SPComp.sample β) (fun b => SPComp.pure (f b))) := by
  simp_all [SPComp.sample_bind_pure_equiv]

/-- AdvantageA = 0 from bijection. -/
theorem AdvantageA_zero_of_sample_bijection [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
    (e : α ≃ β) (f : β → γ) (D : γ → SPComp Bool) :
    AdvantageA
      (SPComp.bind (SPComp.sample α) (fun a => SPComp.pure (f (e a))))
      (SPComp.bind (SPComp.sample β) (fun b => SPComp.pure (f b)))
      D = 0 := by
  unfold AdvantageA Advantage
  rw [SPComp.sample_bind_pure_equiv e f]
  simp_all

/-! ## UC-Level Combinators -/

/-- **One-shot ROM bijection → UCEmulates 0**.

    If the real game samples from `α` and applies bijection `e : α ≃ β`,
    and the ideal game samples from `β` directly, then UC emulation holds
    at ε = 0. This collapses the entire pipeline:
    game definition + IsPure + equality + advantage + UC lift. -/
theorem UCEmulates_zero_of_sample_bijection
    {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
    {out : Type}
    (e : α ≃ β) (f : β → out) (hon V : Type) :
    UCEmulates 0 (UCSpec.ofGame hon out V)
      (UCProtocol.ofGame (fun (_ : hon) =>
        SPComp.bind (SPComp.sample α) (fun a => SPComp.pure (f (e a)))))
      (UCProtocol.ofGame (fun (_ : hon) =>
        SPComp.bind (SPComp.sample β) (fun b => SPComp.pure (f b)))) :=
  UCEmulates_of_game_eq (game_eq_of_sample_bijection e f)

/-- Variant where the bijection depends on the honest input (e.g., secret key).

    Handles schemes where a deterministic prefix (key generation, etc.)
    determines which bijection to apply. Each `x : hon` may produce
    a different bijection `e x : α ≃ β`. -/
theorem UCEmulates_zero_of_param_bijection
    {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
    {hon out : Type}
    (e : hon → α ≃ β) (f : hon → β → out) (V : Type) :
    UCEmulates 0 (UCSpec.ofGame hon out V)
      (UCProtocol.ofGame (fun x =>
        SPComp.bind (SPComp.sample α) (fun a => SPComp.pure (f x (e x a)))))
      (UCProtocol.ofGame (fun x =>
        SPComp.bind (SPComp.sample β) (fun b => SPComp.pure (f x b)))) := by
  apply UCEmulates_of_game_eq
  funext x; exact SPComp.sample_bind_pure_equiv (e x) (f x)

end CatCrypt.Crypto.ROMReduction
