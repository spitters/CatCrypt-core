/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Examples.Sigma
public import CatCryptCore.Crypto.UCFromGame

/-!
# UC Security of the Sigma Protocol

For the simplified Sigma protocol (`simpleSigma`) over `Bool`, the real
transcript game and the simulated transcript game are equal game families.
The pair is registered as a `GameEq` instance, and `UCFromGame.uc` gives
`UCEmulates 0` of `UCProtocol.ofGame` of the pair through `ucFromGame_of_eq`.

## Main results

* `sigma_real_eq_sim` — real and simulated transcript computations are equal
* `sigmaGameEq` — the real and simulated transcript games are equal

## Proof strategy

The equality is a 2D bijection argument at the `SDistr` level:
1. Swap the Real protocol's sampling order via `SDistr.bind_comm`
2. For each fixed challenge `e`, apply the `xorTransformBij x e` bijection
   on the inner uniform sample, showing the commitment/response distributions match
-/

@[expose] public section

namespace CatCrypt.Examples.Sigma_UC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCGame
open CatCrypt.Examples.Sigma

/-! ## SDistr-level simplification helpers -/

/-- Simplify Real protocol to clean SDistr form. -/
theorem real_distr (x : Bool) (h : Heap) :
    (realTranscript simpleSigma x x) h =
    (SDistr.uniform Bool).bind (fun a =>
      (SDistr.uniform Bool).bind (fun e =>
        SDistr.pure (⟨a, e, xor (xor a x) e⟩, h))) := by
  unfold realTranscript
  simp only [simpleSigma, SPComp.monad_bind_eq]
  ssprove_distr_simp
  rfl

/-- Simplify Sim protocol to clean SDistr form. -/
theorem sim_distr (x : Bool) (h : Heap) :
    (simulatedTranscript simpleSigma x) h =
    (SDistr.uniform Bool).bind (fun e =>
      (SDistr.uniform Bool).bind (fun z =>
        SDistr.pure (⟨xor z (xor x e), e, z⟩, h))) := by
  unfold simulatedTranscript
  simp only [simpleSigma, SPComp.monad_bind_eq]
  ssprove_distr_simp
  congr 1; funext e; congr 1; funext z
  show (SDistr.pure ((xor z (xor x e), z), h)).bind _ = _
  rw [SDistr.pure_bind]
  rfl

/-! ## Key bijection lemma -/

/-- The real continuation equals the sim continuation composed with the bijection.
    This captures the core distributional equivalence of SHVZK:
    `⟨a, e, a ⊕ x ⊕ e⟩ = ⟨(a ⊕ x ⊕ e) ⊕ x ⊕ e, e, a ⊕ x ⊕ e⟩`
    since `(a ⊕ x ⊕ e) ⊕ x ⊕ e = a` by double XOR cancellation. -/
theorem real_eq_sim_comp_bij (x e : Bool) (h : Heap) :
    (fun a => SDistr.pure
      (({ message := a, challenge := e, response := xor (xor a x) e } :
        Transcript simpleSigma), h)) =
    (fun a => (fun z => SDistr.pure
      (({ message := xor z (xor x e), challenge := e, response := z } :
        Transcript simpleSigma), h)) ((xorTransformBij x e) a)) := by
  funext a
  simp_all

/-! ## Main Theorems -/

/-- The real and simulated transcript computations are extensionally equal.

    **Proof sketch:**
    - Real: sample `a`, sample `e`, return `⟨a, e, xor (xor a x) e⟩`
    - Sim:  sample `e`, sample `z`, return `⟨xor z (xor x e), e, z⟩`
    1. Simplify both to SDistr form
    2. Swap Real's sampling order via `bind_comm`
    3. For each `e`, bijection `xorTransformBij x e` maps Real → Sim -/
theorem sigma_real_eq_sim (x : Bool) :
    realTranscript simpleSigma x x = simulatedTranscript simpleSigma x := by
  funext h
  rw [real_distr, sim_distr]
  -- Step 1: Swap Real's sampling order
  rw [SDistr.bind_comm (SDistr.uniform Bool) (SDistr.uniform Bool)]
  -- Step 2: For each fixed e, apply bijection on inner sample
  congr 1; funext e
  -- Use calc to chain: real_continuation = sim ∘ bijection = sim
  calc (SDistr.uniform Bool).bind
        (fun a => SDistr.pure ((⟨a, e, xor (xor a x) e⟩ : Transcript simpleSigma), h))
      = (SDistr.uniform Bool).bind
        (fun a => (fun z => SDistr.pure ((⟨xor z (xor x e), e, z⟩ : Transcript simpleSigma), h))
          ((xorTransformBij x e) a)) := by congr 1; exact real_eq_sim_comp_bij x e h
    _ = (SDistr.uniform Bool).bind
        (fun z => SDistr.pure ((⟨xor z (xor x e), e, z⟩ : Transcript simpleSigma), h)) :=
          SDistr.uniform_bind_equiv_comp (xorTransformBij x e)
            (fun z => SDistr.pure ((⟨xor z (xor x e), e, z⟩ : Transcript simpleSigma), h))

/-- The real transcript game (prover with witness `w = x`, since
    `simpleSigma.relation x w ↔ x = w`) and the simulated transcript game are
    equal game families, from `sigma_real_eq_sim`. -/
instance sigmaGameEq :
    GameEq (fun x : Bool => realTranscript simpleSigma x x)
      (fun x : Bool => simulatedTranscript simpleSigma x) :=
  ⟨funext sigma_real_eq_sim⟩

end CatCrypt.Examples.Sigma_UC
