/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.AdaptiveModel
public import CatCryptCore.Crypto.UCMonad.DiamondDominates

/-!
# The run of a general multi-round adversary as a completely positive program

The run `runMRGen A H f` of a general multi-round adversary `A` against the oracle `O_H`
and the round answers `f`, written as a program in `CPComp` from the instruction list of
`A` (`progRun`, `mrInstrs`, `mrLast`) and its final measurement.

## Main definitions

* `cpRunMRGen`: the run of a general multi-round adversary as a completely positive program.

## Main results

* `toQComp_cpRunMRGen`: the instrument of `cpRunMRGen` is `runMRGen`.
* `runMRGen_branch_isCPMap`: each outcome branch of `runMRGen` is completely positive.
* `chainG_branch_isCPMap`: the chain of a segment is completely positive when its local
  operations and the oracle are.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open CatCrypt.Quantum

noncomputable section

open CatCrypt.Quantum CatCrypt.Quantum.QROM

namespace CatCrypt.Quantum.QROM

variable {m n w q k c a : ℕ} [NeZero n]

/-- The run `runMRGen A H f` as a program in `CPComp`: the instructions of the segments and
rounds of `A` against `O_H` and `f`, the last local operation, and the final measurement. -/
def cpRunMRGen (A : QAdvMRGen m n w q k c a) (H : Fin m → Fin n) (f : Fin c → Fin a) :
    CPComp (m * n * w) Bool :=
  CPComp.qbind (progRun (CPComp.unitary (oracleU m n w H)) f
    (mrInstrs k (A.seg 0) (Fin.tail A.seg) A.rounds)) fun _ =>
      CPComp.qbind (mrLast k (A.seg 0) (Fin.tail A.seg)) fun _ => A.measureCP

/-- The instrument of `cpRunMRGen A H f` is `runMRGen A H f`. -/
theorem toQComp_cpRunMRGen (A : QAdvMRGen m n w q k c a) (H : Fin m → Fin n)
    (f : Fin c → Fin a) : (cpRunMRGen A H f).toQComp = runMRGen A H f := by
  have hO : oracleQ m n w H = (CPComp.unitary (oracleU m n w H)).toQComp :=
    (CPComp.toQComp_unitary _).symm
  have hM : A.measure = A.measureCP.toQComp := (CPComp.toQComp_mk' _ _).symm
  unfold runMRGen
  rw [hO, hM, mrChainG_eq_progRun, ← CPComp.toQComp_qbind]
  simp only [cpRunMRGen, CPComp.qbind_assoc]

/-- The run of a general multi-round adversary is completely positive at each outcome. -/
theorem runMRGen_branch_isCPMap (A : QAdvMRGen m n w q k c a) (H : Fin m → Fin n)
    (f : Fin c → Fin a) (b : Bool) : IsCPMap ((runMRGen A H f).branch b) := by
  rw [← toQComp_cpRunMRGen]
  exact CPComp.branch_cp _ b

/-- The chain of local operations and oracle calls of a segment is completely positive when its
local operations and the oracle are. -/
theorem chainG_branch_isCPMap {d : ℕ} (O : QComp d Unit) (hO : ∀ u, IsCPMap (O.branch u)) :
    ∀ (q : ℕ) (U : Fin (q + 1) → QComp d Unit), (∀ i u, IsCPMap ((U i).branch u)) →
      ∀ u, IsCPMap ((chainG O q U).branch u)
  | 0, U, hU => hU 0
  | q + 1, U, hU => by
    unfold chainG
    refine CatCrypt.Crypto.UCMonad.DiamondDominates.qbind_branch_isCPMap _ _ (hU 0) fun _ => ?_
    exact CatCrypt.Crypto.UCMonad.DiamondDominates.qbind_branch_isCPMap _ _ hO fun _ =>
      chainG_branch_isCPMap O hO q (Fin.tail U) fun i => hU i.succ

end CatCrypt.Quantum.QROM

end
