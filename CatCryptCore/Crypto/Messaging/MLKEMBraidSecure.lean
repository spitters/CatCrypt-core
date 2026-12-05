/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidAccept

/-!
# Security of the ML-KEM Braid

The SCKA advantage of an environment `Z` against the ML-KEM Braid is at most the sum, over the
epochs `j` below the epoch bound of the game, of the split CPA advantage of the reduction
`braidRed j` and the KDF advantage of the reduction `braidKdfRed j`, both at the adversary
`OProt.oracle.reduction Z`.

The typed Braid game is the relabelled hybrid `0` (`sckaTKeyedHybR_zero_accept`), the real and
the ideal relabelled hybrids at the epoch bound accept every adversary with the same
probability (`sckaTKeyedHybR_bound_accept`), and the ideal hybrids do not depend on the hybrid
index; the hybrid argument for keyed games (`KeyedGame.advantage_hybrid`) and the single-epoch
hop (`braid_hop_le`) bound the rest.

## Main results

* `mlkemBraid_advantage_le` — the security of the ML-KEM Braid.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Secure

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES]
  [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key] [Fintype Key]
  [Nonempty Key] [Fintype SS] [Nonempty SS]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (q : ℕ)

/-- **Security of the ML-KEM Braid.** Under the split law and the correctness of the incremental
KEM, the SCKA advantage of `Z` against the ML-KEM Braid is at most the sum over the epochs
`j` below the epoch bound of the split CPA advantage of `braidRed j` and the advantage of
`braidKdfRed j` between `kdf u j` for a uniform `u` and a uniform key, both at the adversary
`OProt.oracle.reduction Z`. -/
theorem mlkemBraid_advantage_le (hs : K.SplitLaw) (hc : K.Correct) {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)
      q)) (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))) ζ) :
    SCKA_Advantage (mlkemBraid K E kdf) q Z ≤
      ∑ j ∈ Finset.range (braidEpochBound q),
        (IncrKEM_CPA_Advantage K (braidRed K E kdf q j false (OProt.oracle.reduction Z)) +
          AdvantageA (liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j))
            (liftPMF (PMF.uniformFintype Key))
            (braidKdfRed K E kdf q j false (OProt.oracle.reduction Z))) := by
  rw [SCKA_Advantage_eq_sckaTSys, sckaTSys, sckaTSys, OProt.adv_sys]
  have hb : KeyedGame.advantage (sckaTKeyed (mlkemBraid K E kdf) q false)
        (sckaTKeyed (mlkemBraid K E kdf) q true) (OProt.oracle.reduction Z) =
      KeyedGame.advantage (sckaTKeyedHybR (mlkemBraid K E kdf) q 0 false)
        (sckaTKeyedHybR (mlkemBraid K E kdf) q (braidEpochBound q) false)
        (OProt.oracle.reduction Z) := by
    unfold KeyedGame.advantage
    rw [sckaTKeyedHybR_zero_accept K E kdf q hs hc false,
      sckaTKeyedHybR_zero_accept K E kdf q hs hc true,
      sckaTKeyedHybR_ideal_accept (mlkemBraid K E kdf) q (braidEpochBound q),
      ← sckaTKeyedHybR_bound_accept K E kdf q hs hc]
  rw [hb]
  exact (KeyedGame.advantage_hybrid (fun i => sckaTKeyedHybR (mlkemBraid K E kdf) q i false)
    _ _).trans (Finset.sum_le_sum fun j _ => braid_hop_le K E kdf q hs hc j false _)

end Secure

end CatCrypt.Crypto.Messaging
