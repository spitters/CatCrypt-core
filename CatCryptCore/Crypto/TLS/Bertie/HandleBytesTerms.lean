/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleBytes
public import CatCryptCore.Crypto.KeySchedule.TLS

/-!
# The transcript-hash term of the key-schedule bound at an injective hash

The search advantage against a hash scheme whose hash is injective at every key is `0`. The
transcript-hash scheme `thScheme F` of the key schedule is unkeyed with hash `F.th`, so its
advantage is `0` whenever `F.th` is injective, as at the Bertie instance where the hub takes
digests directly and `th` is the identity.

## Main results

* `cr_search_advantage_eq_zero_of_injective` — an injective hash has search advantage `0`
* `thScheme_term_eq_zero` — the transcript-hash term at an injective `th` is `0`
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Crypto.Assumptions CatCrypt.Core CatCrypt.Prob
open CatCrypt.Crypto.TLS.KeySchedule (KSF thScheme)

namespace CatCrypt.Crypto.TLS.Bertie.HandleBytesTerms

/-- A hash scheme injective at every key has search advantage `0` against every adversary. -/
theorem cr_search_advantage_eq_zero_of_injective (H : HashScheme)
    (hinj : ∀ k, Function.Injective (H.hash k)) (A : CR_Search_Adversary H) :
    CR_Search_Advantage H A = 0 := by
  unfold CR_Search_Advantage CR_Search_Game
  simp only [SPComp.monad_bind_eq]
  refine CatCrypt.Crypto.Signatures.prTrue_bind_eq_zero _ _ _ fun k _ =>
    CatCrypt.Crypto.Signatures.prTrue_bind_eq_zero _ _ _ fun p _ => ?_
  have hn : ¬ (H.hash k p.1 = H.hash k p.2 ∧ p.1 ≠ p.2) := fun h => h.2 (hinj k h.1)
  simp [hn, ForkingLemma.prTrue_pure_bool]

/-- The transcript-hash term of the key-schedule bound is `0` when `F.th` is injective. -/
theorem thScheme_term_eq_zero {W A Hs Sec : Type} [DecidableEq A] [DecidableEq Hs]
    [Fintype Hs] [Nonempty Hs] (F : KSF W A Hs Sec) (hth : Function.Injective F.th)
    (X : CR_Search_Adversary (thScheme F)) :
    CR_Search_Advantage (thScheme F) X = 0 :=
  cr_search_advantage_eq_zero_of_injective _ (fun _ => hth) X

end CatCrypt.Crypto.TLS.Bertie.HandleBytesTerms
