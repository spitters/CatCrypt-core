/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCConstruction
public import CatCryptCore.Squirrel.CryptoRule.RuleTimed

/-!
# The `crypto` rule as a construction with one named token

The `crypto` rule bounds the distance of two protocols by the advantage of an explicit reduction
between the two sides of a game equivalence. This file states the rule as a construction
(`UCConstruction.Construction`): the equivalence is a named assumption, and the demand at an
environment `Z` is the single adversary `D.oprot.reduction Z` against it. A token with a
certificate adds the costed form of the reduction, its erasure, a time bound and a query bound.

## Main definitions

* `GameEquiv.assumption`: a game equivalence as an assumption.
* `crypto_rule_construction`: the rule as a construction behind the identity simulator.
* `SqTokenT`: a reduction to a game equivalence with its time and query certificate.
* `SimProto.tokenT`: the token of the reduction of a simulator.
* `cca1_construction`: the rule at the IND-CCA1 equivalence.

## Main results

* `crypto_rule_qdn`: the rule is a sound quantitative Diller–Nahm realiser.
* `crypto_rule_construction_bound`: the bound of the rule is the advantage of its reduction.
* `SimProto.tokenT_timeBound`: the explicit time of the token of a simulator.
* `crypto_rule_construction_demand`: the adversary that the demand of the rule names is the
  erasure of the costed form of the token of its simulator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConstruction
open CatCrypt.Crypto.UCDialecticaRealizes CatCrypt.Container PFunctor
open CatCrypt.Crypto.OracleAdv.Timed
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## The rule as a construction -/

/-- The game equivalence `E` as an assumption: its adversaries are the oracle adversaries on the
interface of `E`, and the error of an adversary is its advantage between the two sides. -/
noncomputable def GameEquiv.assumption (E : GameEquiv N F) : Assumption where
  Adv := OracleAdv E.I.Q E.I.A Bool
  err := E.adv

/-- **The `crypto` rule as a construction.** If the simulator `D` deduces `P` against the left
side of `E` and `Q` against its right side, then `Q.sys` is constructed from `P.sys` behind the
identity simulator, with demand at `Z` the reduction `D.oprot.reduction Z` to `E`. -/
construction crypto_rule_construction (E : GameEquiv N F) (P Q : SqProto N F A)
    (D : SimProto E.I A) {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) :
    P.sys realizes Q.sys under fun _ : Unit => E.assumption
    demands fun c => {Challenge.prim () (D.oprot.reduction c.2)} :=
  fun ζ Z => by
    rw [Demand.bound_singleton]
    exact crypto_rule E P Q D hL hR ζ Z

/-- The bound of the `crypto` rule is the advantage of its reduction. -/
@[simp]
theorem crypto_rule_construction_bound (E : GameEquiv N F) (P Q : SqProto N F A)
    (D : SimProto E.I A) {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) (ζ : Type)
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (crypto_rule_construction E P Q D hL hR).demand.bound ζ Z = E.adv (D.oprot.reduction Z) :=
  Demand.bound_singleton _ ζ Z

/-- (composition lemma)
**The `crypto` rule is a sound quantitative Diller–Nahm realiser**: from the object of primitive
challenges against `E` with their advantages, with the identity simulator as forward and the
reduction `D.oprot.reduction Z` as backward component. -/
theorem crypto_rule_qdn (E : GameEquiv N F) (P Q : SqProto N F A)
    (D : SimProto E.I A) {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) :
    QDNSound (P := monomial PUnit.{1} (Challenge fun _ : Unit => E.assumption))
      (fun _ => Challenge.err) (rsErr P.sys Q.sys)
      (rsRealiser (Simulator.id _ _ (PubView.ofProj id id))
        fun c => {Challenge.prim () (D.oprot.reduction c.2)}) :=
  (crypto_rule_construction E P Q D hL hR).qdnSound

/-! ## Tokens with a certificate -/

/-- A token with a certificate: a reduction to a game equivalence, its costed form, the erasure
of the costed form to the reduction, a time bound of the costed form and a query bound of the
reduction. The time is relative to the step costs that the costed form declares. -/
structure SqTokenT (N : NameSig) (F : FunSig N) where
  /-- The game equivalence, the assumption of the token. -/
  equiv : GameEquiv N F
  /-- The reduction, an adversary against the assumption. -/
  red : equiv.assumption.Adv
  /-- The costed form of the reduction, behind the cost of its first node. -/
  timed : ℕ × OracleAdv.Timed equiv.I.Q equiv.I.A Bool
  /-- The costed form erases to the reduction. -/
  erase_timed : timed.2.erase = red
  /-- The time bound. -/
  time : ℕ
  /-- The costed form runs in time `time`. -/
  timeBound : StepTimeBound timed time
  /-- The query bound. -/
  queries : ℕ
  /-- The reduction asks at most `queries` queries. -/
  queryBound : OracleAdv.IsQueryBound red queries

/-- **The token of the reduction of a simulator.** If every instance of `D` makes at most `q`
calls and the step costs of the environment `Z` and of the oracle protocol of `D` are bounded by
`cd`, `cn`, `cs` and `co`, the reduction `D.oprot.reduction Z` has a token with the time of
`SimProto.reduction_timeBound` and `Z.input.rounds * q` queries. -/
noncomputable def SimProto.tokenT (E : GameEquiv N F) (D : SimProto E.I A) (q : ℕ)
    (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (distCost nextCost : ζ → ℕ)
    (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs)
    (ho : ∀ z o, obsCost z o ≤ co) : SqTokenT N F where
  equiv := E
  red := D.oprot.reduction Z
  timed := OProt.reduction.timed D.oprot Z distCost nextCost stepCost obsCost
  erase_timed := OProt.reduction.erase_timed ..
  time := 1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6))
  timeBound := D.reduction_timeBound q hq Z distCost nextCost stepCost obsCost hd hn hs ho
  queries := Z.input.rounds * q
  queryBound := D.isQueryBound_reduction q hq Z

section Token

variable (E : GameEquiv N F) (D : SimProto E.I A) (q : ℕ)
  (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q) {ζ : Type}
  (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (distCost nextCost : ζ → ℕ)
  (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ) (obsCost : ζ → SqOut F → ℕ)
  {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd) (hn : ∀ z, nextCost z ≤ cn)
  (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)

/-- **Time of the token of a simulator**: the costed reduction runs in
`1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6))` steps. -/
theorem SimProto.tokenT_timeBound :
    StepTimeBound (D.tokenT E q hq Z distCost nextCost stepCost obsCost hd hn hs ho).timed
      (1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6))) :=
  (D.tokenT E q hq Z distCost nextCost stepCost obsCost hd hn hs ho).timeBound

/-- **The certificate is about the demanded reduction**: the demand of the `crypto` rule at `Z`
is the one challenge whose adversary is the erasure of the costed form of the token. -/
theorem crypto_rule_construction_demand (P Q : SqProto N F A)
    {InvL InvR : NameVal N → SqHist F A → Prop} (hL : D.Deduces E.L P InvL)
    (hR : D.Deduces E.R Q InvR) :
    (crypto_rule_construction E P Q D hL hR).demand ⟨ζ, Z⟩ =
      {Challenge.prim ()
        (D.tokenT E q hq Z distCost nextCost stepCost obsCost hd hn hs ho).timed.2.erase} := by
  rw [SqTokenT.erase_timed]
  rfl

end Token

/-! ## The rule at the IND-CCA1 equivalence -/

/-- **The `cca1` rule as a construction**: under the side conditions `CCAPos`, the protocol with
the challenge encryption of `m'` is constructed from the protocol with that of `m`, with the
reduction of the simulator `P.ccaSim` to `cca1Equiv` as its demand. -/
noncomputable def cca1_construction {PK : Type} [DecidableEq F.Fn] [DecidableEq F.Hs]
    (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀) (m m' : STm N F Empty)
    (hc : P.CCAPos d a₀ i₀ m m') (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) :
    Construction
      (fun _ : Unit =>
        (cca1Equiv d hc.skr (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).budget).assumption)
      (P.ccaAt d a₀ i₀ m).sys (P.ccaAt d a₀ i₀ m').sys (PubView.ofProj id id)
      (PubView.ofProj id id) :=
  crypto_rule_construction (cca1Equiv d hc.skr (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).budget)
    (P.ccaAt d a₀ i₀ m) (P.ccaAt d a₀ i₀ m') _
    (P.ccaSim_deduces d a₀ i₀ m m' pkMsg decMsg true _ hc le_rfl)
    (P.ccaSim_deduces d a₀ i₀ m m' pkMsg decMsg false _ hc le_rfl)

/--
info: demand of crypto_rule_construction at the environment Z:
assumptions:
  E.assumption
    reduction: D.oprot.reduction Z
-/
#guard_msgs in
#demands crypto_rule_construction

/--
info: demand of cca1_construction at the environment Z:
assumptions:
  (cca1Equiv d ⋯ (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).budget).assumption
    reduction: (SimProto.toRaw SqExt.none (P.ccaSim d a₀ i₀ m m' pkMsg decMsg)).oprot.reduction Z
-/
#guard_msgs in
#demands cca1_construction

end CatCrypt.Crypto.SquirrelLogic
