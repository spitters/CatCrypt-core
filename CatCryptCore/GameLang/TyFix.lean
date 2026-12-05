/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapClosed

/-!
# Type inference of a package stopped at its fixpoint

The types of a package (`Pkg.tyEnv`, core `GameLang/WF.lean`) are its variables after as many
rounds of inference as binders (`Pkg.tyIter`), each round typing every binder. The kernel
evaluation of `Pkg.wfB` on a game of the Noise NK trace spends most of its time there: game 4
(about 1000 lines) takes 10.8 s of which 6.2 s are `Pkg.tyEnv`, and game 17 (about 2000 lines)
exceeds 13 GB. A round that changes nothing changes nothing in any later round, so the rounds
can stop at the first one that changes nothing (`Pkg.tyFix`) with the same result
(`Pkg.tyEnv_eq_tyFix`); with the stop, game 17 passes `Pkg.wfB` in 13 s at 3.2 GB. Defining
`Pkg.tyEnv` by `Pkg.tyFix` would change a definition of the check, so the check keeps
`Pkg.tyIter` and the stop enters by rewriting.

At a closed signature with compiled code (the distributions of `GameLang/CompDist.lean`),
the check with the stopped rounds is decided by compiled evaluation: the tactic `wfB_native`
decides it at a closed instance by `native_decide` and carries it to every instance along a
signature map (`Pkg.wfB_of_mapSig_eq`, core `GameLang/SigMapClosed.lean`).

## Main results

* `Pkg.tyFix` — rounds of inference stopped at the first round that changes nothing.
* `Pkg.tyIter_add_of_fix`, `Pkg.tyFix_tyIter` — the stop keeps the result.
* `Pkg.tyEnv_eq_tyFix` — the types of a package by the stopped rounds.
* `Pkg.wfB_eq_wfBWith_tyFix` — the check with the types of the stopped rounds.
* `wfB_native` — the tactic closing `G.wfB = true` by compiled evaluation at a closed instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- At most `n` further rounds of inference from the types `L`, stopped at the first round that
changes nothing. -/
def Pkg.tyFix (P : Pkg S Imp I) : ℕ → List (Var × S.Ty) → List (Var × S.Ty)
  | 0, L => L
  | n + 1, L =>
    let L' := (P.binderTys ⟨L, P.cellTys⟩).filterMap fun b => b.2.map (b.1, ·)
    if L' = L then L else P.tyFix n L'

/-- A round of inference that changes nothing changes nothing in any later round. -/
theorem Pkg.tyIter_add_of_fix (P : Pkg S Imp I) {k : ℕ} (h : P.tyIter (k + 1) = P.tyIter k) :
    ∀ m, P.tyIter (k + m) = P.tyIter k
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, Pkg.tyIter, Pkg.tyIter_add_of_fix P h m]
    exact h

/-- The stopped rounds from the types after `k` rounds are the types after `k + n` rounds. -/
theorem Pkg.tyFix_tyIter (P : Pkg S Imp I) : ∀ n k, P.tyFix n (P.tyIter k) = P.tyIter (k + n)
  | 0, _ => rfl
  | n + 1, k => by
    have hr : ((P.binderTys ⟨P.tyIter k, P.cellTys⟩).filterMap fun b => b.2.map (b.1, ·)) =
        P.tyIter (k + 1) := rfl
    simp only [Pkg.tyFix, hr]
    split_ifs with hf
    · exact (Pkg.tyIter_add_of_fix P hf (n + 1)).symm
    · rw [Pkg.tyFix_tyIter P n (k + 1), Nat.add_right_comm, Nat.add_assoc]

/-- **The types of a package by the stopped rounds of inference.** -/
theorem Pkg.tyEnv_eq_tyFix (P : Pkg S Imp I) :
    P.tyEnv = ⟨P.tyFix ((P.binderTys ⟨[], []⟩).length + 1) [], P.cellTys⟩ := by
  rw [Pkg.tyEnv, show ([] : List (Var × S.Ty)) = P.tyIter 0 from rfl, Pkg.tyFix_tyIter,
    Nat.zero_add]

/-- The check of well-formedness with the types of the stopped rounds of inference. -/
theorem Pkg.wfB_eq_wfBWith_tyFix (P : Pkg S Imp I) :
    P.wfB = P.wfBWith ⟨P.tyFix ((P.binderTys ⟨[], []⟩).length + 1) [], P.cellTys⟩ := by
  change P.wfBWith P.tyEnv = _
  rw [Pkg.tyEnv_eq_tyFix]

/-- `wfB_native P₀ via m, mo` closes `G.wfB = true` for a game `G` that is definitionally the
image of the game `P₀` over a closed signature under the signature map `m`, the empty import map
and the map of oracle names `mo`. The check of `P₀`, with the types of the stopped rounds of
inference (`Pkg.wfB_eq_wfBWith_tyFix`), is decided by compiled evaluation (`native_decide`), so
the signature of `P₀` needs compiled code. -/
macro "wfB_native " P₀:term " via " m:term ", " mo:term : tactic =>
  `(tactic| exact Pkg.wfB_of_mapSig_eq $m (ImpSig.Map.empty $m) $mo (P₀ := $P₀) rfl
    ((Pkg.wfB_eq_wfBWith_tyFix _).trans (by native_decide)))

end CatCrypt.GameLang
