/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CR
public import CatCryptCore.Crypto.UCConcreteTimed
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reduction of `collision`

The computation tree of `crRed`, the collision-finding adversary that runs an environment
against a protocol, its costed form by `derive_timed`, and its time. No module imports this
file.

## Main results

* `crRed.tree`, `crRed.compile_tree` — the computation tree of `crRed` and its compilation to
  `crRed`.
* `crRed.tree.timeBound_timed` — the time of the tree: the heap, the valuation, the rounds of the
  environment and the protocol, and the witness.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete

variable {N : NameSig} {F : FunSig N} {A : ActSig} {I : Type}

/-- The computation tree of `crRed`: the reset to the heap of `Z`, the draw of the valuation, the
run of the strategy against the protocol with the bad flag `bad` from the valuation `init ν`,
and the pair `wit` of the final state. -/
noncomputable def crRed.tree {ζ : Type} (P : SqProto N F A)
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (bad : SqState F A → Bool)
    (init : NameVal N → NameVal N) (wit : SqState F A → I × I)
    (next : ζ → SPTree (ζ × SqEv F A))
    (step : SqState F A → SqEv F A → SPTree (SqState F A × SqOut F))
    (obs : ζ → SqOut F → SPTree ζ) : SPTree (I × I) :=
  .load Z.heap (.sample (NameVal N) inferInstance inferInstance fun ν =>
    (loop.tree (P.keyed.lazy (nameDist N)) bad Z.input Z.input.rounds
      (Z.input.init, (some (init ν), []), false)
      next step obs).bind fun c => .ret (wit c.2.1))

/-- The tree of `crRed` compiles to `crRed` at the key `κ`, when `next`, `step` and `obs` compile
to the steps of the strategy and of the protocol. -/
theorem crRed.compile_tree (hs : Assumptions.HashScheme) (k : N.Sym) (i₀ : N.Idx k)
    (e : hs.Key ≃ N.Val k) (enc : SqMsg F → hs.Input) (u v : (a : A.Act) → A.Ix a → STm N F Empty)
    (P : SqProto N F A) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    {next : ζ → SPTree (ζ × SqEv F A)}
    {step : SqState F A → SqEv F A → SPTree (SqState F A × SqOut F)}
    {obs : ζ → SqOut F → SPTree ζ} (hn : ∀ z, (next z).compile = Z.input.next z)
    (ht : ∀ t a, (step t a).compile = (P.keyed.lazy (nameDist N)).step t a)
    (ho : ∀ z o, (obs z o).compile = Z.input.obs z o) (κ : hs.Key) :
    (crRed.tree P Z (locBad (crFml hs k i₀ e enc u v)) (fun ν => ν.set k i₀ (e κ))
      (crWitness hs k i₀ e enc u v) next step obs).compile = crRed hs k i₀ e enc u v P Z κ := by
  funext h
  simp only [crRed.tree, crRed, SPTree.compile_load, SPTree.compile_bind, SPTree.compile,
    loop.compile_tree (P.keyed.lazy (nameDist N)) _ Z.input _ _ next step obs hn ht ho]

derive_timed crRed.tree

/-- **Time of the reduction of `collision`.** From a valuation `init ν` of cost at most `cI`,
for a costed strategy and a costed protocol step over the same interface, with the bad flag of
cost at most `B` on the states after the first step, and the witness of cost at most `cW`, the
costed tree takes at most the reset to the heap of `Z`, the cost `cI` of the valuation, the time
of the strategy over its `Z.input.rounds` activations, `tS` per protocol step, `8 + B` per
activation, `cW` and `10`. -/
theorem crRed.tree.timeBound_timed {ζ : Type} (P : SqProto N F A)
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (bad : SqState F A → Bool)
    (badCost : SqState F A → ℕ) (init : NameVal N → NameVal N) (initCost : NameVal N → ℕ)
    (wit : SqState F A → I × I) (witCost : SqState F A → ℕ)
    {next : ζ → SPTree.Timed (ζ × SqEv F A)} {nextCost : ζ → ℕ}
    {step : SqState F A → SqEv F A → SPTree.Timed (SqState F A × SqOut F)}
    {stepCost : SqState F A → SqEv F A → ℕ}
    {obs : ζ → SqOut F → SPTree.Timed ζ} {obsCost : ζ → SqOut F → ℕ}
    {InvZ MidZ : ℕ → ζ → Prop} {InvS : ℕ → SqState F A → Prop}
    {Ev : ℕ → SqEv F A → Prop} {Out : ℕ → SqOut F → Prop} {tN tS tO : ℕ → ℕ} {B cI cW : ℕ}
    (hZ : StratRunBound next nextCost obs obsCost InvZ MidZ Ev Out tN tO)
    (hS : SysRunBound step stepCost InvS Ev Out tS)
    (hB : ∀ i t, InvS (i + 1) t → badCost t ≤ B)
    (hz : InvZ 0 Z.input.init) (ht : ∀ ν, InvS 0 (some (init ν), []))
    (hI : ∀ ν, initCost ν ≤ cI) (hW : ∀ t, witCost t ≤ cW) :
    SPTree.Timed.stepTime
        (crRed.tree.timed P Z bad badCost init initCost wit witCost next nextCost step stepCost
          obs obsCost) ≤
      Z.heap.data.keys.card + cI + cW + 10 +
        (1 + ∑ j ∈ Finset.range Z.input.rounds, (tN j + tS j + tO j + 8 + B)) := by
  simp only [crRed.tree.timed, SPTree.Timed.stepTime, SPTree.Timed.time_load,
    SPTree.Timed.time_sample]
  have hsup : (Finset.univ.sup fun b : NameVal N =>
      5 + initCost b +
          (loop.tree.timed (P.keyed.lazy (nameDist N)) bad badCost Z.input Z.input.rounds
            (Z.input.init, (some (init b), []), false) next nextCost step stepCost obs obsCost).1 +
        ((loop.tree.timed (P.keyed.lazy (nameDist N)) bad badCost Z.input Z.input.rounds
              (Z.input.init, (some (init b), []), false) next nextCost step stepCost obs
              obsCost).2.bind fun c => (1 + witCost c.2.1, SPTree.Timed.ret (wit c.2.1))).1 +
      ((loop.tree.timed (P.keyed.lazy (nameDist N)) bad badCost Z.input Z.input.rounds
              (Z.input.init, (some (init b), []), false) next nextCost step stepCost obs
              obsCost).2.bind fun c => (1 + witCost c.2.1, SPTree.Timed.ret (wit c.2.1))).2.time) ≤
      cI + cW + 7 + (1 + ∑ j ∈ Finset.range Z.input.rounds, (tN j + tS j + tO j + 8 + B)) := by
    refine Finset.sup_le fun b _ => ?_
    obtain ⟨h1, h2⟩ := loop.tree.time_and_allRet (P.keyed.lazy (nameDist N)) Z.input
      (bad := bad) hZ hS hB Z.input.rounds 0 (Z.input.init, (some (init b), []), false) hz (ht b)
    have h3 := SPTree.Timed.stepTime_bind_le_of_allRet _
      (fun c : ζ × SqState F A × Bool => (1 + witCost c.2.1, SPTree.Timed.ret (wit c.2.1)))
      (1 + cW) h2 fun c _ => by
        have := hW c.2.1
        simp only [SPTree.Timed.stepTime, SPTree.Timed.time_ret]
        omega
    have h4 := hI b
    simp only [SPTree.Timed.stepTime, Nat.zero_add] at h1 h3
    grind
  omega
end CatCrypt.Crypto.SquirrelLogic
