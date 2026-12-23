/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Syntax
public import CatCryptCore.Squirrel.State.Hist
public import CatCryptCore.Squirrel.GameLang.Proto
public import CatCryptCore.Squirrel.Semantics
public import CatCryptCore.Squirrel.BadTransfer
public import CatCryptCore.Crypto.UCTransparentMulti
public import CatCryptCore.Crypto.UCParallel
public import CatCryptCore.Crypto.UCClockNetworkDet

/-!
# Computational semantics of protocols with mutable cells

A protocol with cells (`CatCrypt.Crypto.SquirrelLogic.State.Syntax`) denotes the system of its
package (`CatCrypt.Crypto.SquirrelLogic.GameLang.Proto`). A configuration of the package is
read as a Squirrel state (`SqProtoS.absS`): the valuation of the names once drawn, the history
and the store of the cells. A cell that no action has assigned reads its initial term at the
valuation. An enabled event whose `exec` value is true after it assigns, simultaneously, the
update terms of its action instance, evaluated at the store before the action.

## Main results

* Stores, states, the values of cells, the updated store, the step `SqProtoS.stepKS` at a
  valuation of the names and the store as a function of the history (`SqStore`, `SqStateS`,
  `SqProtoS.cellVal`, `SqProtoS.updStore`, `SqProtoS.storeOf`) are those of
  `CatCrypt.Crypto.SquirrelLogic.State.Hist`.
* `SqProtoS.keyedS`, `SqProtoS.sysS`, `SqProtoS.view_sysS`, `SqProtoS.prBad_sysS_eq` — the keyed
  system and the system of the package, and the view and a bad event of the system as averages
  over the valuations, are those of `CatCrypt.Crypto.SquirrelLogic.GameLang.Proto`.
* `SqHoldsHS` — a local formula over the history holding with an error, read at the Squirrel
  states of the configurations. Indistinguishability of two protocols with cells, possibly over
  different cell signatures, is `Indist P.sysS Q.sysS ε`.
* `SqProtoS.keyedS_withKey_step` — a step of the keyed system with the key of a valuation from a
  configuration of the invariant at a history.
* `SqProto.indist_toS_of_indist` — an equivalence of protocols without cells is one of their
  embeddings.
* `SqHoldsHS.of_inv` — a formula holds with error `0` when an invariant of the reachable states
  at each valuation excludes its bad event.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- The local formula `φ` over the history holds with error `δ` in a protocol with cells: in the
run of every environment, the probability that some executed instance falsifies `φ`, with the
history before it, read at the Squirrel state of a configuration (`SqProtoS.absS`), is at most
`δ` at that environment. -/
def SqHoldsHS (P : SqProtoS N F A C) (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool)
    (δ : SqBound F A) : Prop :=
  ∀ (ζ : Type) (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ),
    prBad P.sysS (fun c => locBadH φ ((P.absS c).1, (P.absS c).2.1)) Z ≤ δ ζ Z

namespace SqProtoS

/-- A step of the keyed system of the package with the key of the valuation `ν`, from a
configuration of the invariant at the history `h`, is the point mass at a configuration of the
invariant at the history after the step `stepKS`, with the output of that step. -/
theorem keyedS_withKey_step (P : SqProtoS N F A C) (ν : NameVal N) (h : SqHist F A)
    (c : CryptoVerifLogic.CvConf P.game) (hc : P.Inv ν h c) (e : SqEv F A) :
    ∃ c' : CryptoVerifLogic.CvConf P.game,
      (P.keyedS.withKey ν).step ((), c) e =
        SPComp.pure (((), c'), (P.stepKS ν (h, P.storeOf ν h) e).2) ∧
      P.Inv ν (P.stepKS ν (h, P.storeOf ν h) e).1.1 c' := by
  rw [KeyedSys.withKey_step]
  exact P.keyedS_step_hist ν h c hc e

end SqProtoS

/-- An equivalence of protocols without cells is an equivalence of their embeddings, with the
same bound. -/
theorem SqProto.indist_toS_of_indist {P Q : SqProto N F A} {ε : SqBound F A}
    (h : Indist P.sys Q.sys ε) : Indist P.toS.sysS Q.toS.sysS ε := h

/-- **A formula from an invariant.** If at every valuation `ν` an invariant of the history and
the store holds initially, is kept by every step and excludes the bad event of the formula `φ`,
then `φ` holds with error `0`. -/
theorem SqHoldsHS.of_inv (P : SqProtoS N F A C)
    (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool)
    (Inv : NameVal N → SqHist F A × SqStore F C → Prop)
    (hinit : ∀ ν, Inv ν ([], fun _ => none))
    (hpres : ∀ ν t e, Inv ν t → Inv ν (P.stepKS ν t e).1)
    (hgood : ∀ ν t, Inv ν t → locBadH φ (some ν, t.1) = false) :
    SqHoldsHS P φ fun _ _ => 0 := by
  intro ζ Z
  refine le_of_eq ((P.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z).trans (Finset.sum_eq_zero fun ν _ => ?_))
  rw [DetFunc.prBad_eq_zero_of_inv _ _ (P.stepKS ν) (fun _ _ => rfl) (Inv ν) (hinit ν)
    (hpres ν) (fun t ht => hgood ν t ht) Z, mul_zero]

end CatCrypt.Crypto.SquirrelLogic
