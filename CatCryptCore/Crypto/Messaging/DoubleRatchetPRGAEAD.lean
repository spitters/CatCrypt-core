/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.DoubleRatchet

/-!
# The double ratchet: the root and FS-AEAD phases as one bound

The confidentiality proof of the double ratchet (`sm_advantage_le`) has three hybrid phases.
This module states the last two as one theorem: from the CKA hybrid `smHybK` at the last
epoch, where every CKA key is uniform, to the ideal game `sm_ideal`, the advantage is at most
the sum over the epochs of the PRG advantages of the root KDF at `smRootRed` and the FS-AEAD
advantages of `smAEADRed`. A bound that replaces the CKA phase by another argument (a KEM
hop per epoch, say) composes with this theorem by the triangle inequality.

## Main results

* `smHybK_length_advantage_le` — the advantage between the CKA hybrid `smHybK` at
  `msgs.length` and `sm_ideal` is at most the sum of the PRG advantages of `smRootRed` and the
  FS-AEAD advantages of `smAEADRed` over the epochs

## References

* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019, §5 (Theorem 6, confidentiality)
-/

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions

open scoped ENNReal

variable {Sc Msg Key RK Sa W Ct AD : Type} [Fintype Key] [Nonempty Key] [Fintype RK]
  [Nonempty RK] [Fintype Sa] [Nonempty Sa] [SampleableType W] [SampleableType Ct]

/-- **The root and FS-AEAD phases of the double ratchet.** For every adversary `A`, the
advantage between the CKA hybrid `smHybK` at `msgs.length` (all CKA keys uniform) and the
ideal game `sm_ideal` is at most the sum over the epochs `t` of the PRG advantage of the root
KDF `R` at `smRootRed` and the FS-AEAD advantage of the messages of epoch `t` at
`smAEADRed`. -/
theorem smHybK_length_advantage_le (C : CKADef Sc Msg Key) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct AD) (msgs : List (List (W × AD)))
    (A : SMView Msg Ct → SPComp Bool) :
    AdvantageA (smHybK C R G D msgs msgs.length) (sm_ideal C msgs) A ≤
      ∑ t ∈ Finset.range msgs.length,
          PRG_Advantage R (smRootRed C R G D msgs t (msgs.length - (t + 1)) A) +
        ∑ t ∈ Finset.range msgs.length,
          FSAEAD_Advantage G D (msgs.getD t [])
            (smAEADRed C G D msgs t (msgs.length - (t + 1)) A) := by
  have hP : AdvantageA (smHybP C R G D msgs 0 msgs.length)
      (smHybP C R G D msgs msgs.length (msgs.length - msgs.length)) A ≤
      ∑ t ∈ Finset.range msgs.length,
        PRG_Advantage R (smRootRed C R G D msgs t (msgs.length - (t + 1)) A) := by
    refine (HybridArgument.advantage_hybrid_dep
      (fun i => smHybP C R G D msgs i (msgs.length - i)) A msgs.length).trans
      (Finset.sum_le_sum fun t ht => le_of_eq ?_)
    have hr : msgs.length - t = msgs.length - (t + 1) + 1 := by
      have := Finset.mem_range.mp ht; omega
    unfold PRG_Advantage AdvantageA
    rw [hr, smHybP_bind_eq_real, smHybP_succ_bind_eq_ideal]
  have hF : AdvantageA (smHybF C G D msgs 0 msgs.length)
      (smHybF C G D msgs msgs.length (msgs.length - msgs.length)) A ≤
      ∑ t ∈ Finset.range msgs.length,
        FSAEAD_Advantage G D (msgs.getD t [])
          (smAEADRed C G D msgs t (msgs.length - (t + 1)) A) := by
    refine (HybridArgument.advantage_hybrid_dep
      (fun i => smHybF C G D msgs i (msgs.length - i)) A msgs.length).trans
      (Finset.sum_le_sum fun t ht => le_of_eq ?_)
    have ht' := Finset.mem_range.mp ht
    have hr : msgs.length - t = msgs.length - (t + 1) + 1 := by omega
    unfold FSAEAD_Advantage AdvantageA
    rw [hr, smHybF_bind_eq_real C G D msgs ht', smHybF_succ_bind_eq_ideal]
  have e2 : (smHybP C R G D msgs msgs.length (msgs.length - msgs.length)).bind A =
      (smHybF C G D msgs 0 msgs.length).bind A := by
    rw [Nat.sub_self]; exact smHybP_self_bind C R G D msgs A
  have e3 : smHybF C G D msgs msgs.length (msgs.length - msgs.length) = sm_ideal C msgs := by
    rw [Nat.sub_self]; exact smHybF_self C G D msgs
  unfold AdvantageA at hP hF ⊢
  rw [e3] at hF
  rw [smHybK_self_bind]
  exact (advantage_triangle _ _ _).trans (add_le_add hP (e2 ▸ hF))

end CatCrypt.Crypto.Messaging
