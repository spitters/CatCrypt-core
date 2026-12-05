/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.Timed

/-!
# Time certificates of the reductions of a game sequence

The bound of a `crypto` step of a game sequence (`cryptoBound`) is the bound of its equivalence at
a reduction: an environment `Z` run against the protocol of the denotation of the step's context.
The running time of that reduction is certified from the syntax of the context
(`Pkg.reduction_timeBound`, core `GameLang/Timed.lean`). This file collects the reductions of a
sequence and their certificates: the reductions of a step list are the equivalences and contexts of
its `crypto` steps (`Seq.reductions`), the time bound of the list is the largest node count of
those contexts (`Seq.timeBound`), and the costed reduction of every one of them runs in the time
of the environment plus, per activation, that bound and a constant (`Seq.reduction_timeBound`).
`Seq.TimeCert` states this certificate of a step list, and every step list has it
(`Seq.timeCert`); the end theorems of the FDH and HPKE examples state it of their step lists.

## Main results

* `SeqRed`, `Step.reduction?`, `Seq.reductions` — the reductions of a step list.
* `Seq.timeBound`, `Seq.maxNodes_le_timeBound` — the time bound of a step list.
* `Seq.reduction_timeBound`, `Seq.TimeCert`, `Seq.timeCert` — the time certificate of the
  reductions of a step list.
* `Seq.bound_crypto` — the bound of a `crypto` step is the bound of its equivalence at its
  reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.OracleAdv.Timed

variable {S : CvSig} {I : CvIface}

/-- **A reduction of a game sequence**: the equivalence of a `crypto` step and its context; its
reduction at an environment `Z` is `Z` run against the protocol of the context's denotation. -/
structure SeqRed (S : CvSig) (I : CvIface) where
  /-- The equivalence of the step. -/
  E : CvEquiv S
  /-- The context of the step. -/
  C : CryptoCtx S E I

/-- The reduction of a step: its equivalence and context for a `crypto` step, none otherwise. -/
def Step.reduction? : Step S I → Option (SeqRed S I)
  | @Step.crypto _ _ _ E C _ => some ⟨E, C⟩
  | _ => none

/-- **The reductions of a step list**: those of its `crypto` steps, in order. -/
def Seq.reductions (ss : List (Step S I)) : List (SeqRed S I) :=
  ss.filterMap Step.reduction?

/-- **The time bound of a step list** at the valuation `ρ`: the largest node count of the contexts
of its `crypto` steps. -/
def Seq.timeBound (ρ : ParamVal) (ss : List (Step S I)) : ℕ :=
  ((Seq.reductions ss).map fun r => r.C.maxNodes ρ).foldr max 0

/-- The node count of the context of a reduction of a step list is at most its time bound. -/
theorem Seq.maxNodes_le_timeBound (ρ : ParamVal) {ss : List (Step S I)} {r : SeqRed S I}
    (hr : r ∈ Seq.reductions ss) : r.C.maxNodes ρ ≤ Seq.timeBound ρ ss :=
  le_foldr_max (List.mem_map_of_mem hr)

/-- **Running time of the reductions of a step list.** If the distinguisher of `Z` costs at most
`cd`, the steps `next` and `obs` of `Z` at most `cn` and `co`, and the cost companion `stepCost`
of the steps of the protocol of a reduction's context at most `cs`, then the costed environment
reduction of `Z` against that protocol takes
`1 + Z.input.rounds * (cn + cs + Seq.timeBound ρ ss + co + 12) + (cd + 7)` steps. -/
theorem Seq.reduction_timeBound (ρ : ParamVal) (enc : ExportEnc S I) {ss : List (Step S I)}
    {r : SeqRed S I} (hr : r ∈ Seq.reductions ss) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (CvCall I) (CvOut I)) ζ) (distCost nextCost : ζ → ℕ)
    (stepCost : CvConf (r.C.den ρ enc).skel → CvCall I → ℕ) (obsCost : ζ → CvOut I → ℕ)
    {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd) (hn : ∀ z, nextCost z ≤ cn)
    (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co) :
    StepTimeBound (OProt.reduction.timed (r.C.den ρ enc).prot Z distCost nextCost stepCost obsCost)
      (1 + (Z.input.rounds * (cn + cs + Seq.timeBound ρ ss + co + 12) + (cd + 7))) := by
  refine (Pkg.reduction_timeBound ρ enc r.C Z distCost nextCost stepCost obsCost hd hn hs ho).mono ?_
  have h := Nat.mul_le_mul_left Z.input.rounds
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Seq.maxNodes_le_timeBound ρ hr) (cn + cs)) co) 12)
  omega

/-- **The time certificate of a step list**: the costed reduction of each of its `crypto` steps
runs, at every environment with bounded costs, in the time of the environment plus, per
activation, the time bound of the list and a constant. -/
def Seq.TimeCert (ρ : ParamVal) (enc : ExportEnc S I) (ss : List (Step S I)) : Prop :=
  ∀ r ∈ Seq.reductions ss, ∀ {ζ : Type} (Z : UCConcrete.Env (Strat ζ (CvCall I) (CvOut I)) ζ)
    (distCost nextCost : ζ → ℕ) (stepCost : CvConf (r.C.den ρ enc).skel → CvCall I → ℕ)
    (obsCost : ζ → CvOut I → ℕ) (cd cn cs co : ℕ), (∀ z, distCost z ≤ cd) →
    (∀ z, nextCost z ≤ cn) → (∀ t e, stepCost t e ≤ cs) → (∀ z o, obsCost z o ≤ co) →
    StepTimeBound (OProt.reduction.timed (r.C.den ρ enc).prot Z distCost nextCost stepCost obsCost)
      (1 + (Z.input.rounds * (cn + cs + Seq.timeBound ρ ss + co + 12) + (cd + 7)))

/-- **Every step list has its time certificate.** -/
theorem Seq.timeCert (ρ : ParamVal) (enc : ExportEnc S I) (ss : List (Step S I)) :
    Seq.TimeCert ρ enc ss :=
  fun _ hr _ Z distCost nextCost stepCost obsCost _ _ _ _ hd hn hs ho =>
    Seq.reduction_timeBound ρ enc hr Z distCost nextCost stepCost obsCost hd hn hs ho

/-- **The bound of a `crypto` step** is the bound of its equivalence at the reduction of its
context. -/
theorem Seq.bound_crypto (ρ : ParamVal) (enc : ExportEnc S I) (E : CvEquiv S)
    (C : CryptoCtx S E I) [Finite I.Orc] (G : Game S I) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    (Step.crypto (Sd := Rule.Valid) E C).bound ρ enc G ζ Z =
      E.bound (letI : Fintype I.Orc := Fintype.ofFinite I.Orc; C.callBound ρ enc)
        ((C.den ρ enc).prot.reduction Z) := rfl

end CatCrypt.GameLang
