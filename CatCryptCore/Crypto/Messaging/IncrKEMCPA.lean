/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AdvantageMap
public import CatCryptCore.Crypto.Messaging.MLKEMBraid
public import CatCryptCore.Examples.KEMDEM

/-!
# KEM-CPA security of an incremental KEM

An incremental KEM `K : IncrKEM KC EC DK ES SS W` read as a `KEMScheme`, and its CPA game in the
split form in which the ML-KEM Braid exposes it.

* `IncrKEM.toKEM K` — the KEM with public key `(header, vector)`, secret key the decapsulation
  key, and ciphertext `(ct1, ct2)`: encapsulation draws coins, runs `encaps1` on the header and
  then `encaps2` on the resulting state and the vector; decapsulation is `decaps`.
* `IncrKEM.splitCPAReal`, `IncrKEM.splitCPAIdeal` — the split CPA games. The view has two
  parts, in the order the Braid sends them: the header, the first ciphertext and the challenge
  key (the Braid outputs the epoch key at the `encaps1` step), then the encapsulation-key vector
  and the second ciphertext. In the ideal game the challenge key is a fresh uniform key.
* `IncrKEM_CPA_Advantage K A` — the advantage of `A` between the two split games.
* `IncrKEM.incrKEM_cpa_eq` — the split CPA advantage of `A` equals the KEM-CPA advantage of
  `toKEM K` at `IncrKEM.cpaAdv A`, the adversary that rearranges the KEM-CPA view
  `((hdr, ekv), (ct1, ct2), k)` into the split view and runs `A`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Examples.KEMDEM

open scoped ENNReal

namespace IncrKEM

variable {KC EC DK ES SS W : Type} (K : IncrKEM KC EC DK ES SS W)

/-- An incremental KEM as a KEM: public key `(header, vector)`, secret key the decapsulation
key, ciphertext `(ct1, ct2)`; encapsulation is `encaps1` on the header followed by `encaps2` on
the encapsulation state and the vector. -/
noncomputable def toKEM : KEMScheme (W × W) DK SS (W × W) where
  kgen := do
    let rk ← liftPMF K.kgCoins
    return (((K.keyGen rk).2.1, (K.keyGen rk).2.2), (K.keyGen rk).1)
  encap pk := do
    let r ← liftPMF K.encCoins
    return ((K.encaps1 pk.1 r).2.2, ((K.encaps1 pk.1 r).1, K.encaps2 (K.encaps1 pk.1 r).2.1 pk.2))
  decap dk c := K.decaps dk c.1 c.2

/-- The split view of a KEM-CPA view `((hdr, ekv), (ct1, ct2), k)`: first the header, the first
ciphertext and the challenge key, then the encapsulation-key vector and the second
ciphertext. -/
def splitView : (W × W) × (W × W) × SS → (W × W × SS) × (W × W) :=
  fun v => ((v.1.1, v.2.1.1, v.2.2), (v.1.2, v.2.1.2))

/-- The real split CPA game: the view of `splitView` with the encapsulated key. -/
noncomputable def splitCPAReal : SPComp ((W × W × SS) × (W × W)) := do
  let rk ← liftPMF K.kgCoins
  let r ← liftPMF K.encCoins
  return (((K.keyGen rk).2.1, (K.encaps1 (K.keyGen rk).2.1 r).1,
      (K.encaps1 (K.keyGen rk).2.1 r).2.2),
    ((K.keyGen rk).2.2, K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2))

/-- The ideal split CPA game: the view of `splitView` with a fresh uniform key. -/
noncomputable def splitCPAIdeal [Fintype SS] [Nonempty SS] :
    SPComp ((W × W × SS) × (W × W)) := do
  let rk ← liftPMF K.kgCoins
  let r ← liftPMF K.encCoins
  let k' ← SPComp.sample SS
  return (((K.keyGen rk).2.1, (K.encaps1 (K.keyGen rk).2.1 r).1, k'),
    ((K.keyGen rk).2.2, K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2))

/-- The KEM-CPA adversary against `toKEM K` built from a split CPA adversary `A`: it rearranges
the view by `splitView` and runs `A`. -/
noncomputable def cpaAdv (A : (W × W × SS) × (W × W) → SPComp Bool) :
    (W × W) × (W × W) × SS → SPComp Bool :=
  A ∘ splitView

/-- The real split CPA game is the real KEM-CPA game of `toKEM K` viewed by `splitView`. -/
theorem splitCPAReal_eq_map :
    K.splitCPAReal = (KEM_CPA_real K.toKEM).map splitView := by
  simp [splitCPAReal, KEM_CPA_real, toKEM, splitView, SPComp.map, SPComp.monad_bind_eq,
    SPComp.monad_pure_eq, SPComp.bind_assoc, SPComp.pure_bind]

/-- The ideal split CPA game is the ideal KEM-CPA game of `toKEM K` viewed by `splitView`. -/
theorem splitCPAIdeal_eq_map [Fintype SS] [Nonempty SS] :
    K.splitCPAIdeal = (KEM_CPA_ideal K.toKEM).map splitView := by
  simp [splitCPAIdeal, KEM_CPA_ideal, toKEM, splitView, SPComp.map, SPComp.monad_bind_eq,
    SPComp.monad_pure_eq, SPComp.bind_assoc, SPComp.pure_bind]

end IncrKEM

/-- The split CPA advantage of an incremental KEM: `A` sees the header, the first ciphertext and
the challenge key, then the encapsulation-key vector and the second ciphertext. -/
noncomputable def IncrKEM_CPA_Advantage {KC EC DK ES SS W : Type} [Fintype SS] [Nonempty SS]
    (K : IncrKEM KC EC DK ES SS W) (A : (W × W × SS) × (W × W) → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA K.splitCPAReal K.splitCPAIdeal A

namespace IncrKEM

variable {KC EC DK ES SS W : Type} (K : IncrKEM KC EC DK ES SS W)

/-- The split CPA advantage of `A` equals the KEM-CPA advantage of `toKEM K` at `cpaAdv A`. -/
theorem incrKEM_cpa_eq [Fintype SS] [Nonempty SS] (A : (W × W × SS) × (W × W) → SPComp Bool) :
    IncrKEM_CPA_Advantage K A = KEM_CPA_Advantage K.toKEM (cpaAdv A) := by
  rw [IncrKEM_CPA_Advantage, KEM_CPA_Advantage, splitCPAReal_eq_map, splitCPAIdeal_eq_map,
    advantageA_map, cpaAdv]

end IncrKEM

end CatCrypt.Crypto.Messaging
