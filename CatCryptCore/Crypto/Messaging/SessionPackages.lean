/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ChainHybrid
public import CatCryptCore.Crypto.Messaging.RootDualPRF
public import CatCryptCore.Crypto.Messaging.CKAPrekey
public import CatCryptCore.Crypto.KeyedGames.PRF
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# The key packages of a ratcheting session as keyed games

The CKA package is a keyed form of the CKA game of Definition 13 of Alwen, Coretti and Dodis
(EUROCRYPT 2019); the linking of the packages into a session is a proof step with no numbered
counterpart in ACD19.

The packages over which a ratcheting session is linked, each a `KeyedGame` in a real and an
ideal form, with the equation between its advantage and the advantage of the game of its
assumption.

* The CKA package `ckaPkgAt G decE x₀ h` is the oracle of the CKA game with state corruption of
  the Diffie–Hellman CKA `dhCKAOf G decE` at the signed-prekey pair of `x₀`, the delays `2` and
  `2` and the challenge epoch `h`. Its advantage is the corruption advantage of the core game at
  the adversary `ckaAdvAt G h B` (`ckaPkgAt_advantage`), and for `2 ≤ h` at most a DDH
  advantage plus `4 c.δ` (`ckaPkgAt_advantage_le`).
* The other packages are keyed at an `install` query, the left summand of their queries. The
  real and the ideal form draw their key at the first `install` (`instGame`), answer `none`
  before it and ignore every later one; the plain form (`plainGame`) takes the key from the
  argument of its first `install`. A keyed game `G` keyed at `install` (`instOf G`) has the
  acceptance probabilities of `G` at the reduction `installRed B` (`accept_instOf`), which
  forwards the queries after the first `install` and answers the others itself; a game with a
  key-dependent initial state has the same equation (`accept_instGame`).
* The right root step `rootRPkg H μ` is keyed by the right argument of `H`, drawn from `μ`, and
  answers left arguments; its advantage is `DualPRF_Right_AdvantageAt H μ (installRed B)`.
* The left root step `rootLPkg H` is keyed by a uniform left argument and answers right
  arguments; its advantage is `DualPRF_Left_Advantage H (installRed B)`.
* The chain package `chainPkg G mix D₀` is keyed by the uniform seed of the chain game; its
  advantage is `ChainLR_Advantage G mix D₀ (installRed B)` (`chainPkg_advantage`), bounded by
  the hop bounds of `chainLR_advantage_le` (`chainPkg_advantage_le`).

## Main definitions

* `instOracle`, `instGame`, `instOf` — a package keyed at its first `install` query
* `plainOracle`, `plainGame` — a package computing at the key passed in `install`
* `instImpl`, `installRed`, `instCost` — the reduction of a package keyed at `install`
* `ckaPkgAt`, `ckaAdvAt` — the CKA package at a fixed prekey and a challenge epoch
* `rootRGame`, `rootRPkg`, `rootRPlain`, `rootLPkg`, `rootLPlain` — the root steps
* `chainPkg`, `chainPlain` — the symmetric chain

## Main results

* `run_instOracle`, `accept_instGame`, `accept_instOf`, `advantage_instOf` — a package keyed at
  `install` against the eagerly keyed game
* `installRed_isQueryBoundBy` — the reduction asks at most the queries of the adversary after
  an `install`
* `ckaPkgAt_advantage`, `ckaPkgAt_advantage_le`
* `rootRPkg_advantage`, `rootLPkg_advantage`
* `chainPkg_advantage`, `chainPkg_advantage_le`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCryptCore.Examples.CyclicGroupDDH
open scoped ENNReal

/-! ## Packages keyed at an `install` query -/

section Install

variable {I K S X A : Type}

/-- The oracle of the plain form: the first `install` starts the oracle `orc k` from `init k` at
its argument `k`; a query `x` before it is answered `none`, after it by `orc`; a later `install`
is answered `none` and changes nothing. -/
noncomputable def plainOracle (orc : K → S → X → PMF (A × S)) (init : K → S) :
    Option (K × S) → K ⊕ X → PMF (Option A × Option (K × S))
  | none, .inl k => PMF.pure (none, some (k, init k))
  | some s, .inl _ => PMF.pure (none, some s)
  | none, .inr _ => PMF.pure (none, none)
  | some (k, t), .inr x => (orc k t x).map fun r => (some r.1, some (k, r.2))

/-- The oracle of a package keyed at `install`: the plain oracle, with the key of the first
`install` drawn from `μ` in place of its argument. -/
noncomputable def instOracle (μ : PMF K) (orc : K → S → X → PMF (A × S)) (init : K → S) :
    Option (K × S) → I ⊕ X → PMF (Option A × Option (K × S))
  | none, .inl _ => μ.bind fun k => plainOracle orc init none (.inl k)
  | some s, .inl _ => plainOracle orc init (some s) (.inl s.1)
  | s, .inr x => plainOracle orc init s (.inr x)

/-- **A package keyed at `install`**: the oracle `instOracle μ orc init` from the state with no
key. -/
noncomputable def instGame (μ : PMF K) (orc : K → S → X → PMF (A × S)) (init : K → S) :
    KeyedGame (I ⊕ X) (Option A) where
  Key := PUnit
  State := Option (K × S)
  keyDist := PMF.pure PUnit.unit
  oracle _ := instOracle μ orc init
  init := none

/-- **The plain form of a package**: the oracle `orc k` at the key `k` passed in the first
`install`. -/
noncomputable def plainGame (orc : K → S → X → PMF (A × S)) (init : K → S) :
    KeyedGame (K ⊕ X) (Option A) where
  Key := PUnit
  State := Option (K × S)
  keyDist := PMF.pure PUnit.unit
  oracle _ := plainOracle orc init
  init := none

/-- The simulation of the reduction of a package keyed at `install`: the flag records whether
an `install` was asked; an `install` and a query before it are answered `none`, a query after
it is forwarded. -/
def instImpl : Bool → I ⊕ X → OracleAdv X A (Option A × Bool)
  | _, .inl _ => .ret (none, true)
  | false, .inr _ => .ret (none, false)
  | true, .inr x => .query x fun a => .ret (some a, true)

/-- **The reduction of a package keyed at `install`**: the adversary `B` of the package with
its queries answered by `instImpl` from the flag `false`. -/
def installRed (B : OracleAdv (I ⊕ X) (Option A) Bool) : OracleAdv X A Bool :=
  (OracleAdv.simulate instImpl B false).bind fun x => .ret x.1

/-- The cost of a query of a package keyed at `install`: `0` for an `install`, `cost x` for a
query `x`. -/
def instCost (cost : X → ℕ) : I ⊕ X → ℕ
  | .inl _ => 0
  | .inr x => cost x

/-- The run of the keyed form after its `install` at the key `k` is the run against the
simulation with the flag set. -/
theorem run_instOracle_some (μ : PMF K) (orc : K → S → X → PMF (A × S)) (init : K → S)
    (k : K) {α : Type} (B : OracleAdv (I ⊕ X) (Option A) α) (t : S) :
    (OracleAdv.run (instOracle μ orc init) B (some (k, t))).map Prod.fst =
      (OracleAdv.run (OracleAdv.simOracle instImpl (orc k)) B (true, t)).map Prod.fst := by
  induction B generalizing t with
  | ret a => simp [PMF.pure_map]
  | rand p c ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query d c ih =>
    rcases d with i | x
    · simp [OracleAdv.run_query, instOracle, plainOracle, OracleAdv.simOracle, instImpl,
        PMF.pure_map, ih]
    · simp [OracleAdv.run_query, instOracle, plainOracle, OracleAdv.simOracle, instImpl,
        PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map, ih]

/-- **The keyed form against the eager draw.** The output of a run of the keyed form from the
state with no key is the output of the run against the simulation `instImpl` over `orc k`, from
the initial state `init k` at a key `k` drawn from `μ` before the run. -/
theorem run_instOracle (μ : PMF K) (orc : K → S → X → PMF (A × S)) (init : K → S) {α : Type}
    (B : OracleAdv (I ⊕ X) (Option A) α) :
    (OracleAdv.run (instOracle μ orc init) B none).map Prod.fst =
      μ.bind fun k =>
        (OracleAdv.run (OracleAdv.simOracle instImpl (orc k)) B (false, init k)).map
          Prod.fst := by
  induction B with
  | ret a => simp [PMF.pure_map]
  | rand p c ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
    exact PMF.bind_comm _ _ _
  | query d c ih =>
    rcases d with i | x
    · simp [OracleAdv.run_query, instOracle, plainOracle, OracleAdv.simOracle, instImpl,
        PMF.pure_map, PMF.map_bind, run_instOracle_some]
    · simp [OracleAdv.run_query, instOracle, plainOracle, OracleAdv.simOracle, instImpl,
        PMF.pure_map, ih]

/-- **The package keyed at `install` and the eager game.** The acceptance probability of `B`
against `instGame μ orc init` is the probability that `installRed B` outputs `true` against
`orc k` from `init k`, with `k` drawn from `μ`. -/
theorem accept_instGame (μ : PMF K) (orc : K → S → X → PMF (A × S)) (init : K → S)
    (B : OracleAdv (I ⊕ X) (Option A) Bool) :
    (instGame μ orc init).accept B =
      (μ.bind fun k => (OracleAdv.run (orc k) (installRed B) (init k)).map Prod.fst) true := by
  simp only [KeyedGame.accept, instGame, PMF.pure_bind, run_instOracle, installRed,
    OracleAdv.run_simulate_fst]

/-- The keyed game `G` keyed at `install` queries with arguments in `I`. -/
noncomputable abbrev instOf (I : Type) (G : KeyedGame X A) : KeyedGame (I ⊕ X) (Option A) :=
  instGame G.keyDist G.oracle fun _ => G.init

/-- **The lazily keyed form of a keyed game.** The acceptance probability of `B` against `G`
keyed at `install` is that of `installRed B` against `G`. -/
theorem accept_instOf (G : KeyedGame X A) (B : OracleAdv (I ⊕ X) (Option A) Bool) :
    (instOf I G).accept B = G.accept (installRed B) := by
  rw [accept_instGame]
  rfl

/-- The advantage of `B` between `G₀` and `G₁` keyed at `install` is the advantage of
`installRed B` between `G₀` and `G₁`. -/
theorem advantage_instOf (G₀ G₁ : KeyedGame X A) (B : OracleAdv (I ⊕ X) (Option A) Bool) :
    KeyedGame.advantage (instOf I G₀) (instOf I G₁) B =
      KeyedGame.advantage G₀ G₁ (installRed B) := by
  simp only [KeyedGame.advantage, accept_instOf]

/-- The reduction asks at most the cost of the queries of `B` that are no `install`. -/
theorem installRed_isQueryBoundBy (cost : X → ℕ) {B : OracleAdv (I ⊕ X) (Option A) Bool}
    {n : ℕ} (hB : B.IsQueryBoundBy (instCost cost) n) :
    (installRed B).IsQueryBoundBy cost n := by
  have h := OracleAdv.isQueryBoundBy_bind (b := 0)
    (f := fun x : Bool × Bool => (OracleAdv.ret x.1 : OracleAdv X A Bool))
    (OracleAdv.isQueryBoundBy_simulate instImpl (instCost cost) cost
      (fun s d => by
        rcases d with i | x <;> rcases s with _ | _ <;>
          simp [instImpl, instCost, OracleAdv.IsQueryBoundBy]) hB false)
    (fun _ => trivial)
  simpa [installRed] using h

end Install

/-! ## The CKA package -/

section CKA

variable (G : Type) [CG : CyclicGroup G] {Sk : Type} [Fintype Sk] [Nonempty Sk] [Inhabited Sk]
  (decE : Sk → CG.Exp)

/-- **The CKA package at the signed prekey `x₀` and the challenge epoch `h`**: the oracle of the
CKA game with corruption of `dhCKAOf G decE` in normal form at the delays `2`, `2`, from the
states of the signed-prekey pair `dhPairInit decE x₀`. -/
noncomputable def ckaPkgAt (x0 : Sk) (h : ℕ) (ideal : Bool) :
    KeyedGame CKAQuery (CKAAns (G × Sk) G G Sk) where
  Key := PUnit
  State := CKAGameSt (G × Sk) G
  keyDist := PMF.pure PUnit.unit
  oracle _ := OracleAdv.nfOracle (dhDrawOf Sk G)
    (dhCKAStepOf (fun x => CG.pow (decE x)) (fun g x => CyclicGroup.elemPow g (decE x)) 2 2 h
      ideal)
  init := CKAGameSt.init (dhPairInit (G := G) decE x0).1 (dhPairInit (G := G) decE x0).2.1
    (dhPairInit (G := G) decE x0).2.2

/-- **The CKA adversary of an adversary of the package**: the challenge epoch `h`, and the
adversary `B` at every public value. -/
noncomputable def ckaAdvAt {Sk : Type} (h : ℕ)
    (B : OracleAdv CKAQuery (CKAAns (G × Sk) G G Sk) Bool) :
    CKACorruptAdv (G × Sk) G G Sk Bool :=
  ⟨PMF.pure h, fun _ _ => B⟩

/-- **The advantage of the CKA package is the corruption advantage of the core game** of
`(dhCKAOf G decE).atInit (dhPairInit decE x₀)` at the delays `2`, `2` of `ckaAdvAt G h B`. -/
theorem ckaPkgAt_advantage (x0 : Sk) (h : ℕ)
    (B : OracleAdv CKAQuery (CKAAns (G × Sk) G G Sk) Bool) :
    KeyedGame.advantage (ckaPkgAt G decE x0 h false) (ckaPkgAt G decE x0 h true) B =
      CKA_Corrupt_Advantage ((dhCKAOf G decE).atInit (dhPairInit decE x0)) 2 2
        (ckaAdvAt G h B) := by
  unfold CKA_Corrupt_Advantage cka_corrupt_real cka_corrupt_ideal
  rw [dhCKAOf_atInit_game_eq, dhCKAOf_atInit_game_eq]
  simp [KeyedGame.advantage, KeyedGame.accept, Advantage, prTrue_liftPMF, ckaPkgAt, ckaAdvAt,
    absDiff]

/-- **The CKA hop bound at the signed prekey.** For a sampler certificate `c` of the law of
`decE` at a uniform key against the uniform exponent and a challenge epoch `2 ≤ h`, the
advantage of the package is at most the DDH advantage of `ckaCorruptDDHRedAt decE x₀ 2 2` at
`ckaAdvAt G h B` plus `4 c.δ`. -/
theorem ckaPkgAt_advantage_le (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (x0 : Sk) {h : ℕ} (hh : 2 ≤ h)
    (B : OracleAdv CKAQuery (CKAAns (G × Sk) G G Sk) Bool) :
    KeyedGame.advantage (ckaPkgAt G decE x0 h false) (ckaPkgAt G decE x0 h true) B ≤
      DDH_Advantage G (ckaCorruptDDHRedAt decE x0 2 2 (ckaAdvAt G h B)) + 4 * c.δ := by
  rw [ckaPkgAt_advantage]
  exact dhCKAOf_atInit_corrupt_advantage_le decE c hμ hν le_rfl le_rfl x0 _
    (fun t ht => by simp_all [ckaAdvAt])

end CKA

/-! ## The root steps -/

section Root

variable {RK K Out : Type} [Fintype Out] [Nonempty Out]

/-- The real game of `H` keyed by its right argument, drawn from `μ`: the oracle answers a left
argument `x` by `H x k`. -/
noncomputable abbrev rootRGame (H : RK → K → Out) (μ : PMF K) : KeyedGame RK Out where
  Key := K
  State := Unit
  keyDist := μ
  oracle k := keyedOracle (Function.swap H) k
  init := ()

/-- **The right root step**, keyed at `install` by a right argument of `H` drawn from `μ`: the
real form answers a left argument `x` by `H x k`, the ideal form by a lazily sampled random
function. -/
noncomputable def rootRPkg [DecidableEq RK] (H : RK → K → Out) (μ : PMF K) :
    Bool → KeyedGame (K ⊕ RK) (Option Out)
  | false => instOf K (rootRGame H μ)
  | true => instOf K (rfKeyedGame RK Out)

/-- The plain right root step: `H x k` at the right argument `k` passed in `install`. -/
noncomputable def rootRPlain (H : RK → K → Out) : KeyedGame (K ⊕ RK) (Option Out) :=
  plainGame (keyedOracle (Function.swap H)) fun _ => ()

/-- **The advantage of the right root step** is the advantage against `H` keyed by a right
argument of law `μ` of the reduction `installRed B`. -/
theorem rootRPkg_advantage [DecidableEq RK] (H : RK → K → Out) (μ : PMF K)
    (B : OracleAdv (K ⊕ RK) (Option Out) Bool) :
    KeyedGame.advantage (rootRPkg H μ false) (rootRPkg H μ true) B =
      DualPRF_Right_AdvantageAt H μ (installRed B) := by
  simp only [rootRPkg, advantage_instOf]
  simp [KeyedGame.advantage, KeyedGame.accept, DualPRF_Right_AdvantageAt, Advantage, rfGame,
    prTrue_liftPMF, absDiff]

variable [Fintype RK] [Nonempty RK] [DecidableEq K]

/-- **The left root step**, keyed at `install` by a uniform left argument `k` of `H`: the real
form answers a right argument `x` by `H k x`, the ideal form by a lazily sampled random
function. -/
noncomputable def rootLPkg (H : RK → K → Out) : Bool → KeyedGame (RK ⊕ K) (Option Out)
  | false => instOf RK (prfKeyedGame H)
  | true => instOf RK (rfKeyedGame K Out)

/-- The plain left root step: `H k x` at the left argument `k` passed in `install`. -/
noncomputable def rootLPlain (H : RK → K → Out) : KeyedGame (RK ⊕ K) (Option Out) :=
  plainGame (keyedOracle H) fun _ => ()

/-- **The advantage of the left root step** is the left dual-PRF advantage of `H` of the
reduction `installRed B`. -/
theorem rootLPkg_advantage (H : RK → K → Out) (B : OracleAdv (RK ⊕ K) (Option Out) Bool) :
    KeyedGame.advantage (rootLPkg H false) (rootLPkg H true) B =
      DualPRF_Left_Advantage H (installRed B) := by
  simp only [rootLPkg, advantage_instOf, DualPRF_Left_Advantage]
  exact advantage_prfKeyedGame H _

end Root

/-! ## The chain -/

section Chain

variable {Sd Mk Sl W Ct AD Kt : Type} [SampleableType W] [DecidableEq Sl] [Fintype Sd]
  [Nonempty Sd]

/-- **The chain package**, keyed at `install` by a uniform seed: the oracle of the chain game
with the constant selector `ideal` from the initial state at the seed. -/
noncomputable def chainPkg (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (ideal : Bool) :
    KeyedGame (Sd ⊕ ChainQuery W AD Sl Ct) (Option (ChainAns Sd Mk W Ct)) :=
  instGame (PMF.uniformFintype Sd) (fun _ => chainOracle G mix D₀ fun _ => ideal) chainInit

/-- The plain chain: the oracle of the chain game with the selector `false` from the initial
state at the seed passed in `install`. -/
noncomputable def chainPlain (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) :
    KeyedGame (Sd ⊕ ChainQuery W AD Sl Ct) (Option (ChainAns Sd Mk W Ct)) :=
  plainGame (fun _ => chainOracle G mix D₀ fun _ => false) chainInit

/-- The acceptance probability of the chain package is the probability that the chain game
with the selector `ideal` accepts `installRed B`. -/
theorem accept_chainPkg (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (ideal : Bool)
    (B : OracleAdv (Sd ⊕ ChainQuery W AD Sl Ct) (Option (ChainAns Sd Mk W Ct)) Bool) :
    (chainPkg G mix D₀ ideal).accept B =
      prTrue (chainGame G mix D₀ (fun _ => ideal) (installRed B)) Heap.empty := by
  rw [chainPkg, accept_instGame, chainGame, prTrue_liftPMF]

/-- **The advantage of the chain package** is the left-or-right advantage against the chain of
the reduction `installRed B`. -/
theorem chainPkg_advantage (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt)
    (B : OracleAdv (Sd ⊕ ChainQuery W AD Sl Ct) (Option (ChainAns Sd Mk W Ct)) Bool) :
    KeyedGame.advantage (chainPkg G mix D₀ false) (chainPkg G mix D₀ true) B =
      ChainLR_Advantage G mix D₀ (installRed B) := by
  rw [KeyedGame.advantage, accept_chainPkg, accept_chainPkg, ChainLR_Advantage, Advantage]
  rfl

/-- **The chain hop bound.** For an adversary with at most `q` sends and challenges after an
`install`, the advantage of the chain package is at most the sum over `j < q` of the hop bounds
of the hybrids `j` and `j + 1` at the reduction `installRed B`. -/
theorem chainPkg_advantage_le [SampleableType Ct] [SampleableType Kt] [SampleableType Mk]
    (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (q : ℕ)
    (B : OracleAdv (Sd ⊕ ChainQuery W AD Sl Ct) (Option (ChainAns Sd Mk W Ct)) Bool)
    (hB : B.IsQueryBoundBy (instCost chainCost) q) :
    KeyedGame.advantage (chainPkg G mix D₀ false) (chainPkg G mix D₀ true) B ≤
      ∑ j ∈ Finset.range q, (chainHopBound G mix D₀ j (chainSel j) (installRed B) +
        chainHopBound G mix D₀ j (chainSel (j + 1)) (installRed B)) := by
  rw [chainPkg_advantage]
  exact chainLR_advantage_le G mix D₀ q _ (installRed_isQueryBoundBy chainCost hB)

end Chain

end CatCrypt.Crypto.Messaging
