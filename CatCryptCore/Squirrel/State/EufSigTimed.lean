/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.EufSig
public import CatCryptCore.Squirrel.EUFSigTimed
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.UCConcreteTimed
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reduction of the signature rule over protocols with cells

The costed forms of the check adversary `SqProtoS.eufSigAdvSFrom` and of the EUF-CMA reduction
`SqProtoS.eufSigRedSFrom`, derived by `derive_timed` with their erasure theorems, the costed form
of `SqProtoS.eufSigRedS` as the instance at the initial states, and their time. No module
imports this file.

## Main results

* `SqProtoS.eufSigAdvSFrom.timed`, `SqProtoS.eufSigRedSFrom.timed`,
  `SqProtoS.eufSigRedS.timed` — the costed forms, with the erasure theorems `*.erase_timed`.
* `eufSigAdvSFrom_timeBound` — the check adversary takes the draw of the names, the cost of the
  initial state and, per activation of the environment, the time of its steps, of a step of the
  protocol over the signature oracle and a constant.
* `SqProtoS.eufSigRedS.timeBound_timed` — the reduction takes `2 + T + (21 + cf + 4 * T) * T + 1`
  for a check adversary of time `T` and function costs at most `cf`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto OracleAdv OracleAdv.Timed

derive_timed SqProtoS.eufSigAdvSFrom

derive_timed SqProtoS.eufSigRedSFrom

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the check adversary over protocols with cells.** If the initial states cost
at most `cI`, the distinguisher of `Z` is charged one step, its steps `next` and `obs` cost at
most `cn` and `co`, the cost companion `stepCost` of the steps of the protocol over the signature
oracle at most `cs`, and the oracle program of each step runs in time `s`, then the costed check
adversary takes `4 + cI + Z.input.rounds * (cn + cs + s + co + 12) + 7` steps. -/
theorem eufSigAdvSFrom_timeBound {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}
    (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × SqProtoS.StoreBox F C))
    (initCost : NameVal N → ℕ) (p : SqMsg F) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × (SqHist F A × SqProtoS.StoreBox F C) → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cI cn cs co s : ℕ} (hI : ∀ ν, initCost ν ≤ cI)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.oprotSS d i₀ p (Classical.arbitrary _)).step t e)).TimeBound s) :
    StepTimeBound
      (SqProtoS.eufSigAdvSFrom.timed P d i₀ Z init initCost p nextCost stepCost obsCost)
      (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) := by
  have H := fun ν => OProt.reduce.timeBound_timed (P.oprotSS d i₀ p (Classical.arbitrary _))
    Z.input (fun _ => Core.SPComp.pure true) (fun _ => 1) nextCost stepCost obsCost (cd := 1)
    (fun _ => le_rfl) hn hs ho hP Z.input.rounds Z.input.init (init ν) Z.heap
  unfold SqProtoS.eufSigAdvSFrom.timed
  refine stepTimeBound_delay_rand (D₀ := 0) _ _ _ _ (by omega) (fun ν => ?_) (fun ν => ?_)
  · have := (H ν).1
    have := hI ν
    omega
  · exact (H ν).mono (by have := hI ν; omega)

open CatCrypt.Crypto.UCTransparent Classical in
/-- **Running time of the EUF-CMA reduction from given initial states.** For a check adversary of
time `T` and function and hash costs at most `cf`, the reduction takes `2 + T` for the check
adversary's step cost and its delay and `(21 + cf + 4 * T) * T + 1` for the forger. -/
theorem eufSigRedSFrom_timeBound {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}
    (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × SqProtoS.StoreBox F C))
    (initCost : NameVal N → ℕ) (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ)
    (hashCost : F.Hs → SqMsg F → SqMsg F → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × (SqHist F A × SqProtoS.StoreBox F C) → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cf T : ℕ} (hf : ∀ f x, fnCost f x ≤ cf)
    (hh : ∀ h x y, hashCost h x y ≤ cf)
    (hA : StepTimeBound
      (SqProtoS.eufSigAdvSFrom.timed P d i₀ Z init initCost p nextCost stepCost obsCost) T) :
    StepTimeBound
      (SqProtoS.eufSigRedSFrom.timed P d i₀ Z init initCost p fnCost hashCost nextCost stepCost
        obsCost)
      (2 + T + ((16 + (5 + cf) + 4 * T) * T + 1)) := by
  have hcv : ∀ m s, 2 + (match d.site with
      | VerSite.fn f => 1 + (1 + fnCost f (Msg.pair s (Msg.pair m p)) + 1)
      | VerSite.hash h => 1 + (1 + hashCost h (Msg.pair m s) p + 1)) ≤ 5 + cf := by
    intro m s
    have := hf
    have := hh
    cases d.site <;> grind
  have h1 := fsim_timeBound (d.ver p) _ hcv (Msg.empty, Msg.empty) T _ [] (by simp) hA.2
  have h2 := stepTimeBound_delay (c := 2 + (SqProtoS.eufSigAdvSFrom.timed P d i₀ Z init initCost p
    nextCost stepCost obsCost).1) h1
  unfold SqProtoS.eufSigRedSFrom.timed
  refine h2.mono ?_
  have h3 := hA.1
  have h4 := Nat.mul_le_mul_left (16 + (5 + cf) + 4 * T) (Nat.sub_le T
    (SqProtoS.eufSigAdvSFrom.timed P d i₀ Z init initCost p nextCost stepCost obsCost).1)
  omega

open CatCrypt.Crypto.UCTransparent in
/-- The costed form of `SqProtoS.eufSigRedS`: the costed form of `eufSigRedSFrom` at the initial
states with `k[i₀]` hidden. -/
noncomputable def SqProtoS.eufSigRedS.timed {N : NameSig} {F : FunSig N} {A : ActSig}
    {C : CellSig} (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (initCost : NameVal N → ℕ)
    (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ) (hashCost : F.Hs → SqMsg F → SqMsg F → ℕ)
    (nextCost : ζ → ℕ)
    (stepCost : NameVal N × (SqHist F A × SqProtoS.StoreBox F C) → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) :
    ℕ × OracleAdv.Timed (SqMsg F) (SqMsg F) (SqMsg F × SqMsg F) :=
  SqProtoS.eufSigRedSFrom.timed P d i₀ Z (fun ν => (d.hide i₀ ν, ([], ⟨fun _ => none⟩)))
    initCost p fnCost hashCost nextCost stepCost obsCost

open CatCrypt.Crypto.UCTransparent in
/-- Erasure of the costed EUF-CMA reduction of the signature rule over protocols with cells. -/
theorem SqProtoS.eufSigRedS.erase_timed {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}
    (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (initCost : NameVal N → ℕ)
    (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ) (hashCost : F.Hs → SqMsg F → SqMsg F → ℕ)
    (nextCost : ζ → ℕ)
    (stepCost : NameVal N × (SqHist F A × SqProtoS.StoreBox F C) → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) :
    (SqProtoS.eufSigRedS.timed P d i₀ Z initCost p fnCost hashCost nextCost stepCost
      obsCost).2.erase = P.eufSigRedS d i₀ Z p :=
  SqProtoS.eufSigRedSFrom.erase_timed P d i₀ Z _ initCost p fnCost hashCost nextCost stepCost
    obsCost

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the EUF-CMA reduction of the signature rule over protocols with cells.**
Under the cost bounds of `eufSigAdvSFrom_timeBound` and function and hash costs at most `cf`, the
costed reduction takes `2 + T + (21 + cf + 4 * T) * T + 1`, `T` the time of the check adversary:
polynomial in the number of activations of the environment. -/
theorem SqProtoS.eufSigRedS.timeBound_timed {N : NameSig} {F : FunSig N} {A : ActSig}
    {C : CellSig} (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (initCost : NameVal N → ℕ)
    (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ) (hashCost : F.Hs → SqMsg F → SqMsg F → ℕ)
    (nextCost : ζ → ℕ)
    (stepCost : NameVal N × (SqHist F A × SqProtoS.StoreBox F C) → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cI cf cn cs co s : ℕ} (hI : ∀ ν, initCost ν ≤ cI)
    (hf : ∀ f x, fnCost f x ≤ cf) (hh : ∀ h x y, hashCost h x y ≤ cf)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.oprotSS d i₀ p (Classical.arbitrary _)).step t e)).TimeBound s) :
    StepTimeBound
      (SqProtoS.eufSigRedS.timed P d i₀ Z initCost p fnCost hashCost nextCost stepCost obsCost)
      (2 + (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) +
        ((16 + (5 + cf) + 4 * (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6)))) *
          (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) + 1)) :=
  eufSigRedSFrom_timeBound P d i₀ Z _ initCost p fnCost hashCost nextCost stepCost obsCost hf hh
    (eufSigAdvSFrom_timeBound P d i₀ Z _ initCost p nextCost stepCost obsCost hI hn hs ho hP)

end CatCrypt.Crypto.SquirrelLogic
