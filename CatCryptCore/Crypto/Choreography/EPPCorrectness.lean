/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPP
public import CatCryptCore.Crypto.UCMonad.ITreeNCompose

/-!
# EPP Preserves UC Security

This file proves that endpoint projection preserves UC security:
if the centralized choreographic semantics UC-emulates an ideal functionality,
then the per-party ITreeN projection also UC-emulates it.

## Main results

* `epp_sdist_zero` — the ITreeN projection has sdist 0 from the embedded denote
* `epp_parties_sdist_zero` — all parties have sdist 0 from each other
* `epp_uc_zero_from_eq` — UC at 0 from SPComp equality
* `epp_uc_from_sdist` — lift SPComp sdist bound to ITreeN UC security
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

variable {cfg : ChoreoConfig} {Out : Type}

/-! ## Section 1: sdist is Zero -/

/-- The ITreeN projection has statistical distance 0 from the embedded
    centralized semantics, for any party. -/
theorem epp_sdist_zero (p : Party cfg) (n : Nat)
    (C : BroadcastChor cfg Out) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => C.projectITreeN p n)
      (fun () => embedSPComp n C.denote) = 0 := by
  simp_all [sdistITreeN, C.flattenAll_projectITreeN_eq_denote p n, flattenAll_embedSPComp,
    sdist_self]

/-- The ITreeN projections of two parties have sdist 0 from each other. -/
theorem epp_parties_sdist_zero (p q : Party cfg) (n : Nat)
    (C : BroadcastChor cfg Out) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => C.projectITreeN p n)
      (fun () => C.projectITreeN q n) = 0 := by
  simp_all [sdistITreeN, C.flattenAll_projectITreeN_eq_denote, sdist_self]

/-! ## Section 2: UC Security Preservation -/

/-- When the centralized semantics equals the ideal at SPComp level,
    the ITreeN projection UC-emulates at distance 0.
    At `choreoHandler`, which answers the one event round by `pure ()`, this is projection
    correctness: the projection at one party has the joint distribution of the choreography; it
    has no network adversary. The network statement is the SUC route (`Choreography/SUCtoUC.lean`).
    (composition plumbing) -/
theorem epp_uc_zero_from_eq {out leak : Type}
    (C : BroadcastChor cfg (out ⊕ leak))
    (F : Unit → SPComp (out ⊕ leak))
    (n : Nat) (p : Party cfg)
    (h_eq : C.denote = F ()) :
    UCEmulatesConcurrent choreoHandler n 0
      (fun () => C.projectITreeN p n)
      (fun () => embedSPComp n (F ())) := by
  apply UCEmulatesConcurrent_of_sdist choreoHandler n
  simp_all [sdistITreeN, C.flattenAll_projectITreeN_eq_denote p n, flattenAll_embedSPComp,
    sdist_self]

/-- Most useful form: lift a pure SPComp sdist bound to ITreeN UC security.

    If `C.denote` and `F ()` differ by at most `ε` in `sdist`,
    then the ITreeN projection UC-emulates `F` at `ε`.
    At `choreoHandler`, which answers the one event round by `pure ()`, this is projection
    correctness: the projection at one party has the joint distribution of the choreography; it
    has no network adversary. The network statement is the SUC route (`Choreography/SUCtoUC.lean`).
    (composition plumbing) -/
theorem epp_uc_from_sdist {out leak : Type}
    (C : BroadcastChor cfg (out ⊕ leak))
    (F : Unit → SPComp (out ⊕ leak))
    (ε : ℝ≥0∞) (n : Nat) (p : Party cfg)
    (h_sdist : sdist (fun () => C.denote) F ≤ ε) :
    UCEmulatesConcurrent choreoHandler n ε
      (fun () => C.projectITreeN p n)
      (fun () => embedSPComp n (F ())) := by
  apply UCEmulatesConcurrent_of_sdist choreoHandler n
  simp_all [sdistITreeN, C.flattenAll_projectITreeN_eq_denote p n, flattenAll_embedSPComp]

end CatCrypt.Crypto.Choreography
