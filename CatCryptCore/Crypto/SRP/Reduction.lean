/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.CyclicGroup
public import CatCryptCore.Crypto.Assumptions.CDH
public import CatCryptCore.Crypto.OracleUpTo
public import CatCryptCore.Crypto.OracleBadDraw
public import CatCryptCore.Crypto.Signatures.EUFCMAPMF
public import CatCryptCore.Crypto.FiatShamirROM.Timed
public import CatCryptCore.Crypto.ROProgramming
public import CatCryptCore.Tactics.DerivePMF
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Tactics.AutoTime.Basic
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.ForMathlib.ListLength

/-!
# SRP-6a: eavesdropping security from CDH in the random-oracle model

An eavesdropper observes the transcript `(salt, A, B)` of an honest SRP-6a session
(RFC 5054 §2.6) and receives a session key that is either the real key `K = H(S)` or a
uniform key. The verifier `v = g^x` and the ephemeral exponents `a`, `b` are sampled
inside the game, `A = g^a`, `B = k·v + g^b` (addition and multiplication in the ambient
ring `ℤ_N`), `u = H_u(A, B)` and `S = (A · v^u)^b = g^{b(a + u·x)}`. The key hash `H` is a
lazily sampled random oracle that the eavesdropper may query.

For every eavesdropper `D` asking at most `q` queries, the distinguishing advantage is at
most `q · CDH_Advantage (srpCdhDef G) (srpCdhReduction G D)` (`srp_eav_advantage_le`).
The reduction `srpCdhReduction G D` receives a CDH challenge `(g^a, g^b)`, picks the
password exponent `x` itself, sets `A = g^a` and `B = k·g^x + g^b`, runs `D` on a uniform
key against a lazily sampled oracle, and from a uniformly chosen query `S'` returns
`S' / (g^b)^{u·x}`, which is `g^{ab}` when `S' = S`.

The proof: the real and ideal games are identical until `D` queries `S`
(`OracleAdv.run_toOuterMeasure_le_add_flagOn`, with the real oracle the ideal one
programmed at `S`); in the ideal game the query log contains `S` with probability at most
`q` times the success probability of the reduction, since the log has at most `q` entries.

## Main definitions

* `SRPGroup` — the SRP-6a group: a prime-order cyclic group inside the ring `ℤ_N`, the
  multiplier `k`, the scrambling hash `u = H_u(A, B)`, the salt and key types
* `srpPremaster` — the premaster secret `S = (A · v^u)^b`
* `SRPEavAdversary` — an eavesdropper asking at most `q` random-oracle queries
* `srpEavReal`, `srpEavIdeal`, `srpEavAdvantage` — the eavesdropping game
* `srpCdhDef` — the CDH group of `G` as a core `DDHDef`
* `srpCdhReduction` — the CDH adversary built from an eavesdropper
* `srpCdhDist.timed`, `srpCdhReduction.timed` — the costed forms of the reduction's
  distribution and of the reduction over a costed eavesdropper, derived by `derive_timed`
  (`CatCryptCore.Tactics.DerivePMF`)

## Main results

* `srp_eav_advantage_le` — `srpEavAdvantage G D ≤ q · CDH_Advantage (srpCdhDef G) (srpCdhReduction G D)`
* `srpCdhDist.erase_timed`, `srpCdhReduction.erase_timed` — the costed forms erase to
  `srpCdhDist` and `srpCdhReduction` (derived)
* `srpCdhDist.timeBound_timed`, `srpCdhReduction.timeBound_timed` — with the eavesdropper of
  time `T` and at most `q'` queries it has time at most
  `tD + 2 tE + 4 tEm + T + q' (3 q' + 5) + tM + 2 max(q, 1) + tI + tGE + tSm + tSc + 28`
  (derived by `derive_time_bound`)

## Cost model

The costed forms are derived by `derive_timed`. The eavesdropper `D.run` is a costed tree binder
`D_run` of time `T` with its cost companion `D_runCost`, bounded by `tD`; the operations of the
group structure are priced by their cost companions (`scrambleCost`, `expCost`, `embedCost`,
`gmulCost`, `ginvCost`, `groupExpCost`, `smulCost`), each bounded by its own bound, and the ring
operations of `blind` at one unit each. The oracle `withLog roOracle` is the derived step
`srpCdhDist.pmfStep.timed` (`srpCdhReduction.pmfStep.timed`), which reads the costed table at the
query, priced by its cost companion, and on a fresh query samples the key at one `rand` node and
writes it, which raises the companion by at most `3` at every point. A query after `j` queries
costs at most `4 + (1 + 3 j)`, so the run of an eavesdropper with at most `q'` queries takes at
most `T + q' (3 q' + 5)` (the simulation rule of `derive_time_bound`, through
`OracleAdv.Timed.timeBound_simulateHat_potLe` of `CatCryptCore.Crypto.OracleAdversaryPotential`):
quadratic in the number of queries, where no uniform bound on the cost of one query holds. The
uniform index into the log, the read at it (`List.getD.timedCost_le_index`) and the output map
cost at most `2 max(q, 1) + 18` plus the group operations.

## References

* M. Dayanikli, A. Lehmann, *Provable Security Analysis of the Secure Remote Password
  Protocol*, IACR ePrint 2023/1457 (passive security of SRP under CDH in the ROM)
* RFC 2945, RFC 5054 (SRP-6a)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SRP.Reduction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal
open CatCrypt.Crypto.ROProgramming
open PMF (indicator_le_mul_guess bind_apply_le_add_tsum tsum_le_mul_bind_apply)

/-! ## The SRP-6a group -/

/-- The group of SRP-6a: a prime-order cyclic group `cg` (the subgroup of `ℤ_N^*`
    generated by `g`) embedded in the commutative ring `R = ℤ_N`, the multiplier `k`
    (`k = H(N, g)` in SRP-6a), the scrambling hash `u = H_u(A, B)`, and the salt and key
    types. -/
structure SRPGroup where
  /-- The prime-order cyclic group generated by `g`, with exponents `cg.S`. -/
  cg : CyclicGroupDef
  /-- The ambient ring `ℤ_N` in which `B = k·v + g^b` is computed. -/
  R : Type
  [instRing : CommRing R]
  /-- The inclusion of the group into the ring. -/
  embed : cg.G → R
  /-- A left inverse of `embed` on its image. -/
  proj : R → cg.G
  proj_embed : ∀ y, proj (embed y) = y
  /-- The SRP-6a multiplier `k`. -/
  k : R
  /-- The scrambling parameter `u = H_u(A, B)`. -/
  scramble : cg.G → R → cg.S
  /-- Salts. -/
  Salt : Type
  [instFintypeSalt : Fintype Salt]
  [instNonemptySalt : Nonempty Salt]
  /-- Session keys, the range of the key hash `H`. -/
  Key : Type
  [instFintypeKey : Fintype Key]
  [instNonemptyKey : Nonempty Key]

attribute [instance] SRPGroup.instRing SRPGroup.instFintypeSalt SRPGroup.instNonemptySalt
  SRPGroup.instFintypeKey SRPGroup.instNonemptyKey

variable (G : SRPGroup)

/-- The server's public value `B = k·v + g^b` for the verifier `v` and `y = g^b`. -/
def blind (v y : G.cg.G) : G.R := G.k * G.embed v + G.embed y

/-- The premaster secret of a session with password exponent `x` and ephemeral
    exponents `a`, `b`: `S = (A · v^u)^b` with `A = g^a`, `v = g^x`, `B = k·v + g^b` and
    `u = H_u(A, B)`. -/
def srpPremaster (x a b : G.cg.S) : G.cg.G :=
  G.cg.groupExp (G.cg.exp a * G.cg.groupExp (G.cg.exp x)
    (G.scramble (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)))) b

/-- The premaster secret is `g^{ab} · (g^b)^{u·x}`. -/
theorem srpPremaster_eq (x a b : G.cg.S) :
    srpPremaster G x a b = G.cg.exp (b * a) *
      G.cg.groupExp (G.cg.exp b) (G.scramble (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)) * x) := by
  unfold srpPremaster
  simp only [CyclicGroupDef.groupExp_mul', ← CyclicGroupDef.exp_add']
  congr 1
  ring

/-! ## The eavesdropping game -/

/-- An eavesdropper: on the salt, the public values `A` and `B` and a session key, it
    queries the key hash `H : G → Key` adaptively, at most `q` times on every path, and
    outputs a bit. -/
structure SRPEavAdversary (q : ℕ) where
  /-- The eavesdropper's interaction with the random oracle. -/
  run : G.Salt → G.cg.G → G.R → G.Key → OracleAdv G.cg.G G.Key Bool
  /-- At most `q` queries on every path. -/
  isQueryBound : ∀ salt A B K, (run salt A B K).IsQueryBound q

variable {G} {q : ℕ}

/-- The real eavesdropping game: sample `a`, `b`, the salt and `x`, compute the session
    key `K = H(S)` by a query of the lazily sampled oracle at the premaster secret `S`,
    and run the eavesdropper on `(salt, g^a, k·g^x + g^b, K)` against the same oracle. -/
noncomputable def srpEavReal (D : SRPEavAdversary G q) : PMF Bool :=
  (PMF.uniformFintype G.cg.S).bind fun a => (PMF.uniformFintype G.cg.S).bind fun b =>
  (PMF.uniformFintype G.Salt).bind fun salt => (PMF.uniformFintype G.cg.S).bind fun x =>
    (roOracle emptyTable (srpPremaster G x a b)).bind fun kt =>
      (OracleAdv.run roOracle
        (D.run salt (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)) kt.1) kt.2).map Prod.fst

/-- The ideal eavesdropping game: the same transcript with a uniform session key and a
    fresh lazily sampled oracle. -/
noncomputable def srpEavIdeal (D : SRPEavAdversary G q) : PMF Bool :=
  (PMF.uniformFintype G.cg.S).bind fun a => (PMF.uniformFintype G.cg.S).bind fun b =>
  (PMF.uniformFintype G.Salt).bind fun salt => (PMF.uniformFintype G.cg.S).bind fun x =>
    (PMF.uniformFintype G.Key).bind fun K =>
      (OracleAdv.run roOracle
        (D.run salt (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)) K) emptyTable).map Prod.fst

/-- The eavesdropping advantage of `D`: the core `Advantage` of the two games. -/
noncomputable def srpEavAdvantage (D : SRPEavAdversary G q) : ℝ≥0∞ :=
  Advantage (liftPMF (srpEavReal D)) (liftPMF (srpEavIdeal D))

/-! ## The CDH reduction -/

variable (G) in
/-- The CDH group of `G` as a core `DDHDef`: key generation samples `s` and publishes
    `g^s` as both components, and `ecdh (g^s) h = h^s`. -/
noncomputable def srpCdhDef : DDHDef G.cg.G where
  ecdh priv pub := G.cg.groupExp pub (G.cg.expEquiv.symm priv)
  keygen := liftPMF ((PMF.uniformFintype G.cg.S).map fun s => (G.cg.exp s, G.cg.exp s))
  keygen_isPure := liftPMF_isPure _

/-- The output distribution of the reduction on the challenge `(gA, gB)`: pick the salt,
    the password exponent `x` and a uniform key, run `D` on `(salt, gA, k·g^x + gB, K)`
    against a lazily sampled oracle with a query log, and return `S' · ((gB)^{u·x})⁻¹`
    for the query `S'` at a uniform position of the log. -/
noncomputable def srpCdhDist (D : SRPEavAdversary G q) (gA gB : G.cg.G) : PMF G.cg.G :=
  (PMF.uniformFintype G.Salt).bind fun salt => (PMF.uniformFintype G.cg.S).bind fun x =>
  (PMF.uniformFintype G.Key).bind fun K =>
    (OracleAdv.run (OracleAdv.withLog roOracle)
      (D.run salt gA (blind G (G.cg.exp x) gB) K) (emptyTable, [])).bind fun y =>
    (PMF.uniformFintype (Fin (max q 1))).map fun i : Fin (max q 1) =>
      y.2.2.getD (i : ℕ) 1 * (G.cg.groupExp gB (G.scramble gA (blind G (G.cg.exp x) gB) * x))⁻¹

/-- **The CDH reduction.** On the challenge `(gA, gB)` it samples from `srpCdhDist`. -/
noncomputable def srpCdhReduction (D : SRPEavAdversary G q) : CDH_Adversary G.cg.G :=
  fun gA gB => liftPMF (srpCdhDist D gA gB)

/-- The CDH advantage of `srpCdhReduction D` as a probability over the exponents. -/
theorem cdhAdvantage_srpCdhReduction (D : SRPEavAdversary G q) :
    CDH_Advantage (srpCdhDef G) (srpCdhReduction D) =
      ((PMF.uniformFintype G.cg.S).bind fun a => (PMF.uniformFintype G.cg.S).bind fun b =>
        (srpCdhDist D (G.cg.exp a) (G.cg.exp b)).map fun c => decide (c = G.cg.exp (b * a)))
        true := by
  unfold CDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold CDH_Game
  simp only [SPComp.monad_bind_eq, srpCdhDef, srpCdhReduction]
  rw [liftPMF_bind_apply, PMF.bind_map]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.map_comp]
  simp only [SPComp.pure, SDistr.pure, CyclicGroupDef.expEquiv,
    Equiv.ofBijective_symm_apply_apply, CyclicGroupDef.groupExp_mul']
  rw [← PMF.bind_pure_comp]
  rfl

/-! ## The bound -/

/-- The probability that the eavesdropper queries the premaster secret in the ideal
    game. -/
noncomputable def srpEavQueryProb (D : SRPEavAdversary G q) : ℝ≥0∞ :=
  ∑' a, PMF.uniformFintype G.cg.S a * ∑' b, PMF.uniformFintype G.cg.S b *
  ∑' salt, PMF.uniformFintype G.Salt salt * ∑' x, PMF.uniformFintype G.cg.S x *
  ∑' K, PMF.uniformFintype G.Key K *
    queryProb (srpPremaster G x a b) (D.run salt (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)) K)

/-- The real game queries the oracle at the premaster secret first: its table holds
    `S ↦ K` for a uniform `K`. -/
theorem roOracle_emptyTable {X Y : Type} [DecidableEq X] [Fintype Y] [Nonempty Y] (s : X) :
    roOracle (emptyTable : X → Option Y) s =
      (PMF.uniformFintype Y).map fun y => (y, Function.update emptyTable s (some y)) := rfl

/-- Both directions of the hop from the real to the ideal game cost at most the query
    probability. -/
theorem srpEav_real_ideal_le (D : SRPEavAdversary G q) :
    srpEavReal D true ≤ srpEavIdeal D true + srpEavQueryProb D ∧
      srpEavIdeal D true ≤ srpEavReal D true + srpEavQueryProb D := by
  constructor
  · refine bind_apply_le_add_tsum _ _ _ _ _ fun a => ?_
    refine bind_apply_le_add_tsum _ _ _ _ _ fun b => ?_
    refine bind_apply_le_add_tsum _ _ _ _ _ fun salt => ?_
    refine bind_apply_le_add_tsum _ _ _ _ _ fun x => ?_
    rw [roOracle_emptyTable, PMF.bind_map]
    exact bind_apply_le_add_tsum _ _ _ _ _ fun K => (run_update_fst_le _ K _).1
  · refine bind_apply_le_add_tsum _ _ _ _ _ fun a => ?_
    refine bind_apply_le_add_tsum _ _ _ _ _ fun b => ?_
    refine bind_apply_le_add_tsum _ _ _ _ _ fun salt => ?_
    refine bind_apply_le_add_tsum _ _ _ _ _ fun x => ?_
    rw [roOracle_emptyTable, PMF.bind_map]
    exact bind_apply_le_add_tsum _ _ _ _ _ fun K => (run_update_fst_le _ K _).2

/-- The candidate of the reduction at the premaster secret is `g^{ab}`. -/
theorem srpPremaster_candidate (x a b : G.cg.S) :
    srpPremaster G x a b * (G.cg.groupExp (G.cg.exp b)
      (G.scramble (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)) * x))⁻¹ =
      G.cg.exp (b * a) := by
  rw [srpPremaster_eq, mul_inv_cancel_right]

/-- The query probability is at most `q` times the CDH advantage of the reduction. -/
theorem srpEavQueryProb_le (D : SRPEavAdversary G q) :
    srpEavQueryProb D ≤ q * CDH_Advantage (srpCdhDef G) (srpCdhReduction D) := by
  rw [cdhAdvantage_srpCdhReduction]
  refine tsum_le_mul_bind_apply _ _ _ _ _ fun a _ => ?_
  refine tsum_le_mul_bind_apply _ _ _ _ _ fun b _ => ?_
  simp only [srpCdhDist, PMF.map_bind]
  refine tsum_le_mul_bind_apply _ _ _ _ _ fun salt _ => ?_
  refine tsum_le_mul_bind_apply _ _ _ _ _ fun x _ => ?_
  refine tsum_le_mul_bind_apply _ _ _ _ _ fun K _ => ?_
  rw [queryProb_eq_log]
  refine tsum_le_mul_bind_apply _ _ _ _ _ fun z hz => ?_
  have hlen : z.2.2.length ≤ q := by
    simpa using OracleAdv.sum_cost_log_le_of_mem_support roOracle (fun _ => 1) _ q
      ((D.isQueryBound _ _ _ _).isQueryBoundBy_one) emptyTable [] z
      ((PMF.mem_support_iff _ _).mpr hz)
  rw [PMF.map_comp]
  exact indicator_le_mul_guess z.2.2 (srpPremaster G x a b) 1 hlen
    (fun d => decide (d * (G.cg.groupExp (G.cg.exp b)
      (G.scramble (G.cg.exp a) (blind G (G.cg.exp x) (G.cg.exp b)) * x))⁻¹ = G.cg.exp (b * a)))
    (by simp only [srpPremaster_candidate, decide_true])

/-- **Eavesdropping security of SRP-6a from CDH in the random-oracle model.** For every
    eavesdropper `D` asking at most `q` queries of the key hash, the advantage in
    distinguishing the real session key from a uniform key, given the transcript
    `(salt, A, B)`, is at most `q` times the CDH advantage of `srpCdhReduction D`. -/
theorem srp_eav_advantage_le (D : SRPEavAdversary G q) :
    srpEavAdvantage D ≤ q * CDH_Advantage (srpCdhDef G) (srpCdhReduction D) := by
  obtain ⟨h₁, h₂⟩ := srpEav_real_ideal_le D
  unfold srpEavAdvantage Advantage
  dsimp only
  rw [prTrue_liftPMF, prTrue_liftPMF]
  refine le_trans (max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_))
    (srpEavQueryProb_le D)
  · exact h₁
  · exact h₂

/-! ## The costed reduction -/

derive_timed srpCdhDist

derive_timed srpCdhReduction

derive_time_bound srpCdhDist

derive_time_bound srpCdhReduction

end CatCrypt.Crypto.SRP.Reduction
