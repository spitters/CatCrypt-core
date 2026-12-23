/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KVAC.MacNHelpAGMAssembly
public import CatCryptCore.Crypto.KVAC.MacNHelpAGMAdaptive

/-!
# The suf-cmva-Help bound for adaptive generic adversaries

The bound of `MacNHelpAGM.macN_sufCmvaHelpAGM_le` for the algebraic adversary of a generic
adversary, stated for the generic adversary itself.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KVAC.MacNHelpAGM

namespace Adaptive

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions.KDL
open CatCryptCore.Examples.CyclicGroupDDH CatCrypt.Examples.OT AlgMac AlgMac.MacN
open CatCrypt.Complexity.D CatCrypt.Complexity.D.GenericGroup CatCrypt.Complexity.D.AGMFree
open CatCrypt.Complexity.D.QueryFree
open scoped ENNReal

variable {G : Type} [CGR : CyclicGroupRing G] {N q n : ℕ} [DecidableEq G] [DecidableEq CGR.Exp]

attribute [local instance] expCommRing DetVE.commGroupOf

/-- **suf-cmva-Help of `MAC_n` for adaptive generic adversaries.** For a generator `g ≠ 1`, an
exponent ring isomorphic to `ZMod (q + 1)`, a generic adversary `t` whose tree on the group has
at most `q_m` MAC commands, and a root finder `RF`:

`Adv(genericAdv t) ≤ Adv^dl(B_z (A.toAdv)) + Adv^{(q_m+2)-dl}(B_alg A) + (q_m + 5) / p`
`  + q_m (q_m - 1) / (2 p)`, with `A = algOfGeneric t`.

Library twin: `MacNHelpAGM.macN_sufCmvaHelpAGM_le` (module `MacNHelpAGMAssembly`), applied after
`sufCmvaHelp_generic_eq` with the query bound `algOfGeneric_isQueryBoundBy`. Literature: Orrù
2024, Theorem 5.1, in the generic group model by Fuchsbauer, Kiltz, Loss 2018, Section 2. -/
theorem macN_sufCmvaHelp_generic_le (hgen : CGR.gen ≠ CGR.one) (ι : CGR.Exp ≃+* ZMod (q + 1))
    (c : OpCost) (cs : ℕ) {τ : Ty} (t : GenTm N q τ)
    (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) (qm : ℕ)
    (hq : MacBound N q
      (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps (encG (G := G) N ι) (decG N ι) q) c cs))
      qm)
    (RF : RootFinder G) :
    (macN G n).SUFCMVAHelp_Advantage (genericAdv ι c cs t) ≤
      DL_Advantage (reductionZ (AlgAdv.toAdv (algOfGeneric (n := n) ι c cs t))) +
        KDL_Advantage G (qm + 2) (reductionAlg expOne RF.roots (algOfGeneric (n := n) ι c cs t)) +
          ((qm + 2 + 3 : ℕ) : ℝ≥0∞) / (Fintype.card CGR.Exp : ℝ≥0∞) +
            ((qm * (qm - 1) : ℕ) : ℝ≥0∞) / (2 * (Fintype.card CGR.Exp : ℝ≥0∞)) := by
  rw [sufCmvaHelp_generic_eq ι c cs t ht]
  exact macN_sufCmvaHelpAGM_le hgen qm (algOfGeneric (n := n) ι c cs t)
    (algOfGeneric_isQueryBoundBy ι c cs t ht qm hq) RF

end Adaptive

end CatCrypt.Crypto.KVAC.MacNHelpAGM
