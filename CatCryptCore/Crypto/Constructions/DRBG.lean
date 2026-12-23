/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HybridArgument
public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.ForMathlib.PMFUniform
public import CatCryptCore.Crypto.KEM.FOTransform
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Deterministic random bit generators as state-transition families

A deterministic random bit generator in the structure of NIST SP 800-90A Rev. 1 keeps a
working state `(Key, V)`. Each generate request computes an output from the state and
updates both components. `DRBG` records this with a generate step `gen : Key → State → Out × Key`
keyed by `Key` and a public update `upd : State → Out → State` of the value, which together
give the transition `step : Key → State → Out × Key × State`; reseeding, additional input and
state compromise are not modelled.

The pseudorandomness game samples a uniform key, answers `q` generate requests from
`(k, v₀)` and gives the adversary all `q` outputs (`realDist`); the ideal game gives it `q`
independent uniform outputs (`unifList`).

## Main definitions

* `DRBG` — the record: key, value and output types, the generate step and the update
* `DRBG.step`, `DRBG.outputs`, `DRBG.realDist`, `DRBG.unifList` — the transition, the output
  sequence, the real and the ideal output distributions
* `DRBG.PR_Advantage` — the pseudorandomness advantage over `q` generate requests
* `DRBG.hyb` — hybrid `i`: `i` uniform outputs, then the generator from a uniform key
* `DRBG.hybRed` — the reduction at call `i`: a one-query adversary against `gen` as a PRF
  keyed by `Key`, which embeds its challenge at call `i`
* `hmacDrbgGen`, `hmacDrbg` — HMAC-DRBG over a keyed function `H` (HMAC in the standard)
* `hmacGenRed`, `hmacHybRed` — the reductions from the generate step of HMAC-DRBG to `H`

## Main results

* `DRBG.pr_advantage_le` — the pseudorandomness advantage is at most the sum over the `q`
  calls of the PRF advantages of `gen` against `hybRed`
* `hmacDrbgGen_prf_le` — the PRF advantage of the generate step of HMAC-DRBG against a
  one-query adversary is at most the PRF advantage of `hmacGenRed` against `H` plus `1 / |K|`
* `hmacDrbg_pr_advantage_le`, `hmacDrbg_pr_advantage_le_prf` — the bounds for HMAC-DRBG,
  the second in PRF advantages against `H` plus `q / |K|`
* `hmacDrbg_pr_advantage_le_bool` — the bound at one-bit blocks and two requests

## Proof

Hybrid `i` draws `i` uniform outputs and then runs `q - i` generate requests from a uniform
key and the value that `upd` computes from `v₀` and those outputs. Hybrid `0` is the real
game and hybrid `q` the ideal one. Between hybrids `i` and `i + 1`, call `i` is the only use
of its uniform key; `hybRed i` asks the PRF challenge at the value of call `i` and receives
either `gen k v` or a uniform pair, which gives hybrid `i` or `i + 1`
(`advantage_hybrid_dep_bool`).

For HMAC-DRBG the stored value is the output `V₁` of the last request, and the working value
`V = H K V₁` of the standard is recomputed at the start of the next request, so the update is
public. Against a random function in place of `H K`, the three queries `enc w`, `enc V`,
`sep V₁` of one request are distinct unless `V = w`, which has probability `1 / |K|`.

## References

* [NIST SP 800-90A Rev. 1, Recommendation for Random Number Generation Using Deterministic
  Random Bit Generators, 2015], §10.1.2 (HMAC_DRBG)
* [Hirose, Security analysis of DRBG using HMAC in NIST SP 800-90, WISA 2008]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.HybridArgument
open CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-- A deterministic random bit generator without reseeding. The generate step `gen`, keyed by
`Key`, maps the working value to an output block and the next key; the next value is the
public function `upd` of the value and the output. -/
structure DRBG where
  /-- The key component of the working state. -/
  Key : Type
  /-- The value component `V` of the working state. -/
  State : Type
  /-- The output of one generate request. -/
  Out : Type
  [finKey : Fintype Key]
  [neKey : Nonempty Key]
  [decState : DecidableEq State]
  [finOut : Fintype Out]
  [neOut : Nonempty Out]
  /-- The keyed part of the generate step: output and next key. -/
  gen : Key → State → Out × Key
  /-- The update of the value from the value and the output. -/
  upd : State → Out → State
  /-- The initial value of `V`. -/
  v₀ : State

attribute [instance] DRBG.finKey DRBG.neKey DRBG.decState DRBG.finOut DRBG.neOut

namespace DRBG

variable (G : DRBG)

/-- The generate step on the working state: output, next key, next value. -/
def step (k : G.Key) (v : G.State) : G.Out × G.Key × G.State :=
  ((G.gen k v).1, (G.gen k v).2, G.upd v (G.gen k v).1)

/-- The outputs of `n` generate requests from the working state `(k, v)`. -/
def outputs : ℕ → G.Key → G.State → List G.Out
  | 0, _, _ => []
  | n + 1, k, v => (G.step k v).1 :: outputs n (G.step k v).2.1 (G.step k v).2.2

/-- `n` independent uniform outputs, the last one drawn last. -/
noncomputable def unifList : ℕ → PMF (List G.Out)
  | 0 => PMF.pure []
  | n + 1 => (unifList n).bind fun l => (PMF.uniformFintype G.Out).map fun o => l ++ [o]

/-- The real output distribution: `q` generate requests from a uniform key and `v₀`. -/
noncomputable def realDist (q : ℕ) : PMF (List G.Out) :=
  (PMF.uniformFintype G.Key).map fun k => G.outputs q k G.v₀

/-- The pseudorandomness advantage of a distinguisher `A` of `q` outputs: the real output
distribution against `q` uniform outputs. -/
noncomputable def PR_Advantage (q : ℕ) (A : List G.Out → PMF Bool) : ℝ≥0∞ :=
  Advantage (liftPMF ((G.realDist q).bind A)) (liftPMF ((G.unifList q).bind A))

/-- The value after the outputs `pre`, from `v₀` by `upd`. -/
def stateOf (pre : List G.Out) : G.State :=
  pre.foldl G.upd G.v₀

/-- Hybrid `i` of `q` requests: `i` uniform outputs, then `q - i` requests from a uniform
key and the value after those outputs. -/
noncomputable def hyb (q i : ℕ) : PMF (List G.Out) :=
  (G.unifList i).bind fun pre => (PMF.uniformFintype G.Key).map fun k =>
    pre ++ G.outputs (q - i) k (G.stateOf pre)

/-- The reduction at call `i`: a one-query adversary against `gen` as a PRF keyed by `Key`.
It draws `i` uniform outputs, asks the challenge at the value after them, continues the
generator from the returned key, and runs `A` on all outputs. -/
noncomputable def hybRed (q i : ℕ) (A : List G.Out → PMF Bool) :
    OracleAdv G.State (G.Out × G.Key) Bool :=
  .rand (G.unifList i) fun pre => .query (G.stateOf pre) fun x =>
    .rand (A (pre ++ x.1 :: G.outputs (q - i - 1) x.2 (G.upd (G.stateOf pre) x.1))) .ret

/-- Hybrid `0` is the real output distribution. -/
theorem hyb_zero (q : ℕ) : G.hyb q 0 = G.realDist q := by
  simp only [hyb, unifList, PMF.pure_bind, stateOf, List.foldl_nil, List.nil_append,
    Nat.sub_zero]
  rfl

/-- Hybrid `q` of `q` requests is the ideal output distribution. -/
theorem hyb_self (q : ℕ) : G.hyb q q = G.unifList q := by
  simp only [hyb, Nat.sub_self, outputs, List.append_nil, PMF.map, Function.comp_def,
    PMF.bind_const, PMF.bind_pure]

/-- The real PRF game of `hybRed q i A` is hybrid `i` followed by `A`, for `i < q`. -/
theorem realGame_hybRed (q i : ℕ) (hi : i < q) (A : List G.Out → PMF Bool) :
    realGame G.gen (G.hybRed q i A) = liftPMF ((G.hyb q i).bind A) := by
  unfold realGame
  congr 1
  simp only [hybRed, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, keyedOracle,
    PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_pure, hyb, PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun pre => congrArg _ (funext fun k => ?_))
  obtain ⟨n, hn⟩ : ∃ n, q - i = n + 1 := ⟨q - i - 1, by omega⟩
  have hn' : q - i - 1 = n := by omega
  rw [hn', hn]
  rfl

/-- The random-function game of `hybRed q i A` is hybrid `i + 1` followed by `A`. -/
theorem rfGame_hybRed (q i : ℕ) (A : List G.Out → PMF Bool) :
    rfGame (G.hybRed q i A) = liftPMF ((G.hyb q (i + 1)).bind A) := by
  unfold rfGame
  congr 1
  simp only [hybRed, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, rfOracle,
    List.lookup_nil, PMF.map_bind, hyb, unifList, PMF.bind_bind, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_bind, PMF.pure_map, PMF.bind_pure]
  rw [PMF.uniform_prod_eq_bind]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, ← Nat.sub_sub,
    List.append_assoc, List.singleton_append, stateOf, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- **Pseudorandomness of a DRBG over `q` generate requests.** For every distinguisher `A` of
the `q` outputs, the advantage is at most the sum over the calls `i < q` of the PRF advantage
of the reduction `hybRed q i A` against the generate step `gen` keyed by `Key`. -/
theorem pr_advantage_le (q : ℕ) (A : List G.Out → PMF Bool) :
    G.PR_Advantage q A ≤ ∑ i ∈ Finset.range q, PRF_q_Advantage G.gen (G.hybRed q i A) := by
  have h := advantage_hybrid_dep_bool (fun j => liftPMF ((G.hyb q j).bind A)) q
  simp only [hyb_zero, hyb_self] at h
  refine h.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i < q := Finset.mem_range.mp hi
  rw [PRF_q_Advantage, realGame_hybRed G q i hi' A, rfGame_hybRed G q i A]

time_cert_try derive_reduction hybRed

end DRBG

/-! ## HMAC-DRBG -/

section HMACDRBG

variable {K M : Type} [Fintype K] [Nonempty K] [DecidableEq K]

/-- The keyed part of the generate step of HMAC-DRBG (SP 800-90A Rev. 1, §10.1.2.5) for one
output block and no additional input, over a keyed function `H` (HMAC in the standard), on
the stored value `w`. `enc w` is `w` as a message and `sep v` is `v ‖ 0x00`. The working
value of the standard is `V = H K w`; the step computes `V₁ = H K V`, outputs `V₁`, and
returns the next key `K' = H K (V₁ ‖ 0x00)`. -/
def hmacDrbgGen (H : K → M → K) (enc sep : K → M) (k w : K) : K × K :=
  (H k (enc (H k (enc w))), H k (sep (H k (enc (H k (enc w))))))

/-- HMAC-DRBG as a `DRBG`: key, stored value and output blocks in `K`, initial stored value
`w₀`. The stored value after a request is its output `V₁`, so the working value `V' = H K' V₁`
of the standard is recomputed at the start of the next request; the outputs are those of the
standard from the working value `H K w₀`. -/
abbrev hmacDrbg (H : K → M → K) (enc sep : K → M) (w₀ : K) : DRBG where
  Key := K
  State := K
  Out := K
  gen := hmacDrbgGen H enc sep
  upd := fun _ o => o
  v₀ := w₀

/-- **HMAC-DRBG over `q` generate requests.** The pseudorandomness advantage of every
distinguisher is at most the sum over the calls of the PRF advantages of the keyed generate
step against the reductions `hybRed`. For `H` the HMAC construction, the PRF advantage of
HMAC is bounded by `CatCrypt.Crypto.Constructions.NMACPRF.hmac_prf_bound`. -/
theorem hmacDrbg_pr_advantage_le (H : K → M → K) (enc sep : K → M) (w₀ : K) (q : ℕ)
    (A : List K → PMF Bool) :
    (hmacDrbg H enc sep w₀).PR_Advantage q A ≤
      ∑ i ∈ Finset.range q,
        PRF_q_Advantage (hmacDrbgGen H enc sep) ((hmacDrbg H enc sep w₀).hybRed q i A) :=
  (hmacDrbg H enc sep w₀).pr_advantage_le q A

/-! ## The keyed generate step of HMAC-DRBG from the PRF `H` -/

variable [DecidableEq M]

/-- The reduction from the keyed generate step `hmacDrbgGen` to `H` for a one-query adversary
that draws `a ← p`, asks at `d a` and continues with `c a`: it asks `H` at `enc (d a)`, at
`enc V` and at `sep V₁` and continues with `c a (V₁, K')`. -/
noncomputable def hmacGenRed (enc sep : K → M) {α : Type} (p : PMF α) (d : α → K)
    (c : α → K × K → PMF Bool) : OracleAdv M K Bool :=
  .rand p fun a => .query (enc (d a)) fun v => .query (enc v) fun v₁ =>
    .query (sep v₁) fun k' => .rand (c a (v₁, k')) .ret

omit [DecidableEq K] [DecidableEq M] in
/-- The real PRF game of `hmacGenRed` against `H` is the real PRF game of the one-query
adversary against `hmacDrbgGen H`. -/
theorem realGame_hmacGenRed (H : K → M → K) (enc sep : K → M) {α : Type} (p : PMF α)
    (d : α → K) (c : α → K × K → PMF Bool) :
    realGame H (hmacGenRed enc sep p d c) =
      realGame (hmacDrbgGen H enc sep)
        (.rand p fun a => .query (d a) fun x => .rand (c a x) .ret) := by
  unfold realGame
  congr 1
  simp only [hmacGenRed, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret,
    keyedOracle, PMF.pure_bind, hmacDrbgGen]

/-- The random-function games of `hmacGenRed` and of the one-query adversary differ by at
most `1 / |K|`, for an injective `enc` with range disjoint from `sep`. -/
theorem rfGame_hmacGenRed_le (enc sep : K → M) (henc : Function.Injective enc)
    (hsep : ∀ x y, sep x ≠ enc y) {α : Type} (p : PMF α) (d : α → K)
    (c : α → K × K → PMF Bool) :
    Advantage (rfGame (hmacGenRed enc sep p d c))
      (rfGame (.rand p fun a => .query (d a) fun x => .rand (c a x) .ret)) ≤
        (Fintype.card K : ℝ≥0∞)⁻¹ := by
  unfold rfGame
  simp only [hmacGenRed, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, rfOracle,
    List.lookup_nil, PMF.map_bind, PMF.bind_map]
  set U := PMF.uniformFintype K
  let rB : α → PMF Bool := fun a => U.bind fun v₁ => U.bind fun k' => c a (v₁, k')
  let gC : α → K → PMF Bool := fun a v =>
    if v = d a then U.bind (fun k' => c a (v, k')) else rB a
  have hle : ∀ (x y : PMF Bool), Advantage (liftPMF x) (liftPMF y) ≤ 1 := by
    intro x y
    simp only [Advantage, prTrue_liftPMF]
    exact sup_le (tsub_le_self.trans (PMF.coe_le_one x true))
      (tsub_le_self.trans (PMF.coe_le_one y true))
  have hpt : ∀ a, Advantage (liftPMF (U.bind (gC a))) (liftPMF (U.bind fun _ => rB a)) ≤
      (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro a
    refine (CatCrypt.Crypto.KEM.FOTransform.advantage_bind_le U _ _).trans ?_
    rw [tsum_eq_single (d a) (fun v hv => by simp [gC, hv, Advantage_self])]
    calc U (d a) * Advantage (liftPMF (gC a (d a))) (liftPMF (rB a)) ≤ U (d a) * 1 := by
          gcongr; exact hle _ _
      _ = (Fintype.card K : ℝ≥0∞)⁻¹ := by simp [U, PMF.uniformFintype_apply]
  have hb : ∀ x y, (sep x == enc y) = false := fun x y => beq_false_of_ne (hsep x y)
  calc _ = Advantage (liftPMF (p.bind fun a => U.bind (gC a)))
        (liftPMF (p.bind fun a => U.bind fun _ => rB a)) := by
        congr 2 <;> refine congrArg _ (funext fun a => ?_)
        · refine congrArg _ (funext fun v => ?_)
          by_cases hv : v = d a
          · subst hv
            simp [gC, hb, List.lookup_cons, PMF.bind_map, PMF.map_bind, PMF.pure_map,
              Function.comp_def]
          · have he : (enc v == enc (d a)) = false := beq_false_of_ne (henc.ne hv)
            simp [gC, rB, hv, he, hb, List.lookup_cons, PMF.bind_map, PMF.map_bind, PMF.pure_map,
              Function.comp_def]
        · rw [PMF.bind_const, PMF.uniform_prod_eq_bind]
          simp [rB, Function.comp_def, PMF.map_bind, PMF.bind_map, PMF.pure_map, U]
    _ ≤ ∑' a, p a * Advantage (liftPMF (U.bind (gC a))) (liftPMF (U.bind fun _ => rB a)) :=
        CatCrypt.Crypto.KEM.FOTransform.advantage_bind_le _ _ _
    _ ≤ ∑' a, p a * (Fintype.card K : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun a => by gcongr; exact hpt a
    _ = (Fintype.card K : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **The keyed generate step of HMAC-DRBG is a PRF if `H` is.** For an injective `enc` with
range disjoint from `sep`, the PRF advantage of a one-query adversary against `hmacDrbgGen` is
at most the PRF advantage of `hmacGenRed` against `H` plus `1 / |K|`, the probability that
the second query `enc V` repeats the first. -/
theorem hmacDrbgGen_prf_le (H : K → M → K) (enc sep : K → M) (henc : Function.Injective enc)
    (hsep : ∀ x y, sep x ≠ enc y) {α : Type} (p : PMF α) (d : α → K)
    (c : α → K × K → PMF Bool) :
    PRF_q_Advantage (hmacDrbgGen H enc sep)
        (.rand p fun a => .query (d a) fun x => .rand (c a x) .ret) ≤
      PRF_q_Advantage H (hmacGenRed enc sep p d c) + (Fintype.card K : ℝ≥0∞)⁻¹ := by
  unfold PRF_q_Advantage
  rw [← realGame_hmacGenRed H enc sep p d c]
  exact (advantage_triangle _ (rfGame (hmacGenRed enc sep p d c)) _).trans
    (add_le_add le_rfl (rfGame_hmacGenRed_le enc sep henc hsep p d c))

/-- The reduction to `H` at call `i` of HMAC-DRBG: `hmacGenRed` applied to `hybRed q i A`. -/
noncomputable def hmacHybRed (H : K → M → K) (enc sep : K → M) (w₀ : K) (q i : ℕ)
    (A : List K → PMF Bool) : OracleAdv M K Bool :=
  hmacGenRed enc sep ((hmacDrbg H enc sep w₀).unifList i) (hmacDrbg H enc sep w₀).stateOf
    fun pre x => A (pre ++ x.1 :: (hmacDrbg H enc sep w₀).outputs (q - i - 1) x.2
      ((hmacDrbg H enc sep w₀).upd ((hmacDrbg H enc sep w₀).stateOf pre) x.1))

/-- **HMAC-DRBG over `q` generate requests from the PRF `H`.** For an injective `enc` with
range disjoint from `sep`, the pseudorandomness advantage of every distinguisher `A` is at most
the sum over the calls of the PRF advantages of `hmacHybRed` against `H`, plus `q / |K|`. -/
theorem hmacDrbg_pr_advantage_le_prf (H : K → M → K) (enc sep : K → M)
    (henc : Function.Injective enc) (hsep : ∀ x y, sep x ≠ enc y) (w₀ : K) (q : ℕ)
    (A : List K → PMF Bool) :
    (hmacDrbg H enc sep w₀).PR_Advantage q A ≤
      ∑ i ∈ Finset.range q, PRF_q_Advantage H (hmacHybRed H enc sep w₀ q i A) +
        q * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  refine (hmacDrbg_pr_advantage_le H enc sep w₀ q A).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range q, (PRF_q_Advantage H (hmacHybRed H enc sep w₀ q i A) +
        (Fintype.card K : ℝ≥0∞)⁻¹) :=
        Finset.sum_le_sum fun i _ => hmacDrbgGen_prf_le H enc sep henc hsep _ _ _
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end HMACDRBG

time_cert_try derive_reduction hmacGenRed

time_cert_try derive_reduction hmacHybRed

/-- The bound at small parameters: one-bit blocks, messages `Bool × Bool` with `enc v = (v, 0)`
and `sep v = (v, 1)`, `H k m = k xor m.1`, and `q = 2` requests. -/
theorem hmacDrbg_pr_advantage_le_bool (A : List Bool → PMF Bool) :
    (hmacDrbg (fun (k : Bool) (m : Bool × Bool) => xor k m.1) (fun v => (v, false))
        (fun v => (v, true)) false).PR_Advantage 2 A ≤
      ∑ i ∈ Finset.range 2, PRF_q_Advantage (fun (k : Bool) (m : Bool × Bool) => xor k m.1)
          (hmacHybRed (fun (k : Bool) (m : Bool × Bool) => xor k m.1) (fun v => (v, false))
            (fun v => (v, true)) false 2 i A) + 2 * (Fintype.card Bool : ℝ≥0∞)⁻¹ :=
  hmacDrbg_pr_advantage_le_prf _ _ _ (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h => Bool.noConfusion (Prod.mk.inj h).2) false 2 A

end CatCrypt.Crypto.Constructions
