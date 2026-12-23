/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.XEX
import CatCryptCore.Crypto.OracleFlagCount

/-!
# XEX with one key

The tweakable strong PRP bound of XEX with one key (Rogaway 2004, Theorem 8) over the
reduction `xexRed` of `CatCryptCore.Crypto.Constructions.XEX`.

## Main definitions

* `XexSt` — the common state of the one-key hop: permutation table, transcript, tweak values
  and resampling flag
* `xexRealOracle` — one random permutation for the tweak values and the masked blocks
* `xexIdealImpl1` — the ideal side: tweak values from a lazy random function, answers from
  `trIdealOracle`
* `xexBad` — the bad transitions, with the relations `xexCollF` and the invariant `xexInv`

## Main results

* `xexRealOracle_map`, `xexIdeal_map` — the two sides are the games of `xexRed` and of the
  ideal tweakable cipher
* `xexMainStep_agree` — outside the bad outcomes, the masked step of the permutation is the
  ideal transcript oracle
* `xexRealOracle_agree` — outside the bad transitions, the two sides of the hop agree
* `xexIdeal_step_inv` — a step of the ideal side keeps `xexInv` or reaches the resampling
  flag or a bad relation
* `run_flagWhen_xexBad_le` — on the ideal side the bad flag is set only when the final state
  has the resampling flag or a bad relation
* `xex_ideal_le` — the statistical hop, `19 q² / 2 / |W|`
* `xex_tsprp_bound` — XEX with one key is a tweakable strong PRP
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.XEX

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.HashThenRF CatCrypt.Crypto.LubyRackoff
open scoped ENNReal

variable {K Kh Tw W : Type} [Fintype K] [Nonempty K] [Fintype Kh] [Nonempty Kh]
  [DecidableEq Tw] [SampleableType W] [Field W] {n : ℕ}

/-! ### The common state of the one-key hop -/

/-- The state of the one-key transcript oracles: the table `log` of the random permutation,
the transcript `tr` of the tweakable queries, the table `masks` of the tweak blocks and their
values under the permutation, and the resampling flag. -/
structure XexSt (W : Type) (n : ℕ) where
  /-- The table of the random permutation. -/
  log : List (W × W)
  /-- The transcript of the tweakable queries. -/
  tr : List (TEntry (W × Fin n) W)
  /-- The tweak blocks with their values. -/
  masks : List (W × W)
  /-- The resampling flag. -/
  flag : Bool

/-- The table `t` with the pair `(T, L)` added when `T` has no entry. -/
def xexTabUpd (t : List (W × W)) (T L : W) : List (W × W) :=
  if (t.lookup T).isSome then t else (T, L) :: t

/-- The table of the permutation after a query with the tweak value `L` and the answer `r`:
the tweak pair, then the masked pair of the query, each added when its lookup fails. -/
def xexLogUpd (α : W) (log : List (W × W)) (q : TQuery (W × Fin n) W) (L r : W) :
    List (W × W) :=
  match q with
  | (t, .inl x) =>
    if ((xexTabUpd log t.1 L).lookup (x + xexMask α 1 (fun _ => L) t)).isSome then
      xexTabUpd log t.1 L
    else (x + xexMask α 1 (fun _ => L) t, r + xexMask α 1 (fun _ => L) t) :: xexTabUpd log t.1 L
  | (t, .inr y) =>
    if ((xexTabUpd log t.1 L).find?
        fun p => decide (p.2 = y + xexMask α 1 (fun _ => L) t)).isSome then
      xexTabUpd log t.1 L
    else (r + xexMask α 1 (fun _ => L) t, y + xexMask α 1 (fun _ => L) t) :: xexTabUpd log t.1 L

/-- The transcript after the answer `r` to `q`: the entry is added when the query is fresh. -/
def xexTrUpd (tr : List (TEntry (W × Fin n) W)) : TQuery (W × Fin n) W → W →
    List (TEntry (W × Fin n) W)
  | (t, .inl x), r => if ((trTab tr t).lookup x).isSome then tr else (t, x, r) :: tr
  | (t, .inr y), r =>
    if ((trTab tr t).find? fun p => decide (p.2 = y)).isSome then tr else (t, r, y) :: tr

/-- The state after the answer `r` to `q` with the tweak value `L` and the flag `b`. -/
def xexNext (α : W) (s : XexSt W n) (q : TQuery (W × Fin n) W) (L r : W) (b : Bool) :
    XexSt W n :=
  ⟨xexLogUpd α s.log q L r, xexTrUpd s.tr q r, xexTabUpd s.masks q.1.1 L, b⟩

/-- The forward step of the random permutation at the tweak block with a resampling flag. -/
noncomputable def xexMaskStep (log : List (W × W)) (T : W) : PMF (W × Bool) :=
  match log.lookup T with
  | some L => PMF.pure (L, false)
  | none => (PMF.uniformFintype W).bind fun L =>
    if L ∈ usedAnswers log then (freshDist (usedAnswers log)).map fun L' => (L', true)
    else PMF.pure (L, false)

/-- The step of the random permutation at the block `d` masked by `m`, answered unmasked,
with a resampling flag. -/
noncomputable def xexMainStep (log : List (W × W)) (m : W) : W ⊕ W → PMF (W × Bool)
  | .inl x =>
    match log.lookup (x + m) with
    | some v => PMF.pure (v - m, false)
    | none => (PMF.uniformFintype W).bind fun y =>
      if y + m ∈ usedAnswers log then (freshDist (usedAnswers log)).map fun v => (v - m, true)
      else PMF.pure (y, false)
  | .inr y =>
    match log.find? (fun p => decide (p.2 = y + m)) with
    | some p => PMF.pure (p.1 - m, false)
    | none => (PMF.uniformFintype W).bind fun x =>
      if x + m ∈ usedInputs log then (freshDist (usedInputs log)).map fun u => (u - m, true)
      else PMF.pure (x, false)

/-- The one-key masked oracle: the tweak value and the answer come from one random
permutation; the table of the tweak values is kept beside the state. -/
noncomputable def xexRealOracle (α : W) (σ : XexSt W n × List (W × W))
    (q : TQuery (W × Fin n) W) : PMF (W × (XexSt W n × List (W × W))) :=
  (xexMaskStep σ.1.log q.1.1).bind fun Lb =>
    (xexMainStep (xexTabUpd σ.1.log q.1.1 Lb.1) (xexMask α 1 (fun _ => Lb.1) q.1) q.2).map
      fun rb => (rb.1, (xexNext α σ.1 q Lb.1 rb.1 (σ.1.flag || Lb.2 || rb.2),
        xexTabUpd σ.2 q.1.1 Lb.1))

/-- The simulator of the ideal side: the tweak value from the oracle, the answer from the
ideal transcript oracle. -/
noncomputable def xexIdealImpl1 (α : W) (s : XexSt W n) (q : TQuery (W × Fin n) W) :
    OracleAdv W W (W × XexSt W n) :=
  .query q.1.1 fun L => .rand (trIdealOracle (s.tr, s.flag) q) fun z =>
    .ret (z.1, xexNext α s q L z.1 z.2.2)

/-- The value of the tweak block `T` in the table `masks`. -/
def xexMaskFn (masks : List (W × W)) (T : W) : W := (masks.lookup T).getD 0

/-- A bad relation between two entries under the tweak values `M`: a cross pair, the tweak
block of the first is the masked input of the second, its value is the masked output of the
second, or two tweak blocks share a value. -/
def xexRel (α : W) (M : W → W) (e e' : TEntry (W × Fin n) W) : Prop :=
  crossPair (xexMask α 1 M) e e' ∨ e.1.1 = e'.2.1 + xexMask α 1 M e'.1 ∨
    M e.1.1 = e'.2.2 + xexMask α 1 M e'.1 ∨ (e.1.1 ≠ e'.1.1 ∧ M e.1.1 = M e'.1.1)

/-- A transcript has two entries in a bad relation under the tweak values `M`. -/
def xexCollF (α : W) (M : W → W) (tr : List (TEntry (W × Fin n) W)) : Prop :=
  ∃ e ∈ tr, ∃ e' ∈ tr, xexRel α M e e'

/-- The invariant of the one-key states: the table of tweak values is the oracle table, the
tweak blocks with a value are those of the entries, two entries of one tweak agree on the
input exactly when they agree on the output, every tweak pair and every masked pair of the
transcript is in the permutation table, and every pair of that table is one of these. -/
def xexInv (α : W) (σ : XexSt W n × List (W × W)) : Prop :=
  σ.1.masks = σ.2 ∧
  (∀ e ∈ σ.1.tr, (σ.1.masks.lookup e.1.1).isSome) ∧
  (∀ T, (σ.1.masks.lookup T).isSome → ∃ e ∈ σ.1.tr, e.1.1 = T) ∧
  σ.1.tr.Pairwise (fun e e' => e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2)) ∧
  (∀ T L, σ.1.masks.lookup T = some L → (T, L) ∈ σ.1.log) ∧
  (∀ e ∈ σ.1.tr, (e.2.1 + xexMask α 1 (xexMaskFn σ.1.masks) e.1,
    e.2.2 + xexMask α 1 (xexMaskFn σ.1.masks) e.1) ∈ σ.1.log) ∧
  (∀ p ∈ σ.1.log, σ.1.masks.lookup p.1 = some p.2 ∨ ∃ e ∈ σ.1.tr,
    p = (e.2.1 + xexMask α 1 (xexMaskFn σ.1.masks) e.1,
      e.2.2 + xexMask α 1 (xexMaskFn σ.1.masks) e.1))

/-- A transition of the one-key oracles is bad when a flag is set, the invariant fails before
it, or the transcript has a bad relation before or after it. -/
def xexBad (α : W) (σ : XexSt W n × List (W × W)) (_ : TQuery (W × Fin n) W)
    (x : W × (XexSt W n × List (W × W))) : Prop :=
  σ.1.flag = true ∨ x.2.1.flag = true ∨ ¬ xexInv α σ ∨
    xexCollF α (xexMaskFn σ.1.masks) σ.1.tr ∨ xexCollF α (xexMaskFn x.2.1.masks) x.2.1.tr

/-- The empty one-key state. -/
def xexSt0 : XexSt W n := ⟨[], [], [], false⟩

/-! ### The one-key hop -/

/-- Forgetting all but the permutation table maps the one-key masked oracle to the simulation
of `xexImpl` against the random permutation. -/
theorem xexRealOracle_map (α : W) (σ : XexSt W n × List (W × W)) (q : TQuery (W × Fin n) W) :
    (xexRealOracle α σ q).map (Prod.map id fun σ => ((), σ.1.log)) =
      OracleAdv.simOracle (xexImpl α) sprpOracle ((), σ.1.log) q := by
  have hmask : ∀ (log : List (W × W)) (T : W),
      (xexMaskStep log T).map (fun Lb => (Lb.1, xexTabUpd log T Lb.1)) =
        sprpOracle log (.inl T) := by
    intro log T
    simp only [xexMaskStep, sprpOracle, xexTabUpd]
    cases h : log.lookup T with
    | some L => simp [PMF.pure_map]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, PMF.map_bind,
        apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map, Function.comp_def]
      exact uniform_bind_resample_map _ _
  have hmain : ∀ (log : List (W × W)) (q : TQuery (W × Fin n) W) (L : W),
      (xexMainStep (xexTabUpd log q.1.1 L) (xexMask α 1 (fun _ => L) q.1) q.2).map
          (fun rb => (rb.1, xexLogUpd α log q L rb.1)) =
        (sprpOracle (xexTabUpd log q.1.1 L) (q.2.map (· + xexMask α 1 (fun _ => L) q.1)
          (· + xexMask α 1 (fun _ => L) q.1))).map fun y =>
            (y.1 - xexMask α 1 (fun _ => L) q.1, y.2) := by
    intro log q L
    obtain ⟨t, x | y⟩ := q
    · simp only [xexMainStep, xexLogUpd, sprpOracle, Sum.map_inl]
      cases h : (xexTabUpd log t.1 L).lookup (x + xexMask α 1 (fun _ => L) t) with
      | some v => simp [PMF.pure_map]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, PMF.map_bind,
          apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map, Function.comp_def, sub_add_cancel]
        refine Eq.trans ?_ ((uniform_bind_add (fun z =>
          if z ∈ usedAnswers (xexTabUpd log t.1 L) then
            (freshDist (usedAnswers (xexTabUpd log t.1 L))).map fun v =>
              (v - xexMask α 1 (fun _ => L) t, (x + xexMask α 1 (fun _ => L) t, v) ::
                xexTabUpd log t.1 L)
          else PMF.pure (z - xexMask α 1 (fun _ => L) t, (x + xexMask α 1 (fun _ => L) t, z) ::
            xexTabUpd log t.1 L)) (xexMask α 1 (fun _ => L) t)).trans
          (uniform_bind_resample_map _ _))
        congr 1
        funext z
        split_ifs <;> simp
    · simp only [xexMainStep, xexLogUpd, sprpOracle, Sum.map_inr]
      cases h : (xexTabUpd log t.1 L).find?
          (fun p => decide (p.2 = y + xexMask α 1 (fun _ => L) t)) with
      | some p => simp [PMF.pure_map]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, PMF.map_bind,
          apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map, Function.comp_def, sub_add_cancel]
        refine Eq.trans ?_ ((uniform_bind_add (fun z =>
          if z ∈ usedInputs (xexTabUpd log t.1 L) then
            (freshDist (usedInputs (xexTabUpd log t.1 L))).map fun v =>
              (v - xexMask α 1 (fun _ => L) t, (v, y + xexMask α 1 (fun _ => L) t) ::
                xexTabUpd log t.1 L)
          else PMF.pure (z - xexMask α 1 (fun _ => L) t, (z, y + xexMask α 1 (fun _ => L) t) ::
            xexTabUpd log t.1 L)) (xexMask α 1 (fun _ => L) t)).trans
          (uniform_bind_resample_map _ _))
        congr 1
        funext z
        split_ifs <;> simp
  simp only [xexRealOracle, OracleAdv.simOracle, xexImpl, lrwImpl, OracleAdv.run_query,
    OracleAdv.run_ret, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map, id, xexNext]
  rw [← hmask, PMF.bind_map]
  refine congrArg _ (funext fun Lb => ?_)
  have h2 := congrArg (PMF.map fun y : W × List (W × W) => (y.1, ((), y.2)))
    (hmain σ.1.log q Lb.1)
  simp only [PMF.map_comp, Function.comp_def] at h2
  simp only [Function.comp_apply, PMF.pure_map]
  rw [h2]
  rfl

omit [Field W] in
/-- The ideal transcript oracle adds the entry of its answer exactly when the query is
fresh. -/
theorem trIdealOracle_tr_eq (s : List (TEntry (W × Fin n) W) × Bool) (q : TQuery (W × Fin n) W)
    {z : W × (List (TEntry (W × Fin n) W) × Bool)} (hz : z ∈ (trIdealOracle s q).support) :
    z.2.1 = xexTrUpd s.1 q z.1 := by
  obtain ⟨t, d | d⟩ := q
  · simp only [trIdealOracle] at hz
    split at hz
    · rename_i y hy
      rw [PMF.mem_support_pure_iff] at hz
      subst hz
      simp [xexTrUpd, hy]
    · rename_i hy
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨y, -, hy'⟩ := hz
      split_ifs at hy'
      · rw [PMF.support_map] at hy'
        obtain ⟨z, -, rfl⟩ := hy'
        simp [xexTrUpd, hy]
      · rw [PMF.mem_support_pure_iff] at hy'
        subst hy'
        simp [xexTrUpd, hy]
  · simp only [trIdealOracle] at hz
    split at hz
    · rename_i p hp
      rw [PMF.mem_support_pure_iff] at hz
      subst hz
      simp [xexTrUpd, hp]
    · rename_i hp
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨y, -, hy'⟩ := hz
      split_ifs at hy'
      · rw [PMF.support_map] at hy'
        obtain ⟨z, -, rfl⟩ := hy'
        simp [xexTrUpd, hp]
      · rw [PMF.mem_support_pure_iff] at hy'
        subst hy'
        simp [xexTrUpd, hp]

/-- Forgetting all but the transcript and the flag maps the simulation of the ideal side to
the ideal transcript oracle. -/
theorem xexIdeal_map (α : W) {U : Type} (O : U → W → PMF (W × U)) (σ : XexSt W n × U)
    (q : TQuery (W × Fin n) W) :
    (OracleAdv.simOracle (xexIdealImpl1 α) O σ q).map
        (Prod.map id fun σ => (σ.1.tr, σ.1.flag)) =
      trIdealOracle (σ.1.tr, σ.1.flag) q := by
  simp only [OracleAdv.simOracle, xexIdealImpl1, xexNext, OracleAdv.run_query, OracleAdv.run_rand,
    OracleAdv.run_ret, PMF.map_bind, PMF.pure_map, Prod.map, id]
  have h : ((trIdealOracle (σ.1.tr, σ.1.flag) q).bind fun b =>
      PMF.pure (b.1, xexTrUpd σ.1.tr q b.1, b.2.2)) = trIdealOracle (σ.1.tr, σ.1.flag) q := by
    conv_rhs => rw [← PMF.bind_pure (trIdealOracle (σ.1.tr, σ.1.flag) q)]
    refine PMF.bind_congr_support _ _ _ fun b hb => ?_
    rw [← trIdealOracle_tr_eq _ q hb]
  rw [h, PMF.bind_const]

omit [SampleableType W] in
/-- Two families of tweak values that agree on the tweak blocks of a transcript give it the same
bad relations. -/
theorem xexCollF_congr (α : W) {M M' : W → W} {tr : List (TEntry (W × Fin n) W)}
    (h : ∀ e ∈ tr, M e.1.1 = M' e.1.1) : xexCollF α M tr ↔ xexCollF α M' tr := by
  constructor
  · rintro ⟨e, he, e', he', hr⟩
    refine ⟨e, he, e', he', ?_⟩
    simpa only [xexRel, crossPair, xexMask, h e he, h e' he'] using hr
  · rintro ⟨e, he, e', he', hr⟩
    refine ⟨e, he, e', he', ?_⟩
    simpa only [xexRel, crossPair, xexMask, h e he, h e' he'] using hr

/-- The forward step of the random permutation at a masked block agrees, outside the bad
outcomes, with the ideal transcript oracle, when the permutation table holds exactly the tweak
pairs and the masked pairs of the transcript. -/
theorem xexMainStep_agree_inl {γ : Type} (α : W) (tr : List (TEntry (W × Fin n) W))
    (log : List (W × W)) (M : W → W) (t : W × Fin n) (d : W) (g : W → Bool → γ) (x : γ)
    (h6 : ∀ e ∈ tr, (e.2.1 + xexMask α 1 M e.1, e.2.2 + xexMask α 1 M e.1) ∈ log)
    (h7 : ∀ p ∈ log, (M p.1 = p.2 ∧ (p.1 = t.1 ∨ ∃ e ∈ tr, e.1.1 = p.1)) ∨
      ∃ e ∈ tr, p = (e.2.1 + xexMask α 1 M e.1, e.2.2 + xexMask α 1 M e.1))
    (h4 : ∀ e ∈ tr, ∀ e' ∈ tr, e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2))
    (hb : ¬ xexCollF α M tr)
    (hg : ∀ r b, g r b = x → b = false ∧ ¬ xexCollF α M (xexTrUpd tr (t, .inl d) r)) :
    ((xexMainStep log (xexMask α 1 M t) (.inl d)).map fun rb => g rb.1 rb.2) x =
      ((trIdealOracle (tr, false) (t, .inl d)).map fun z => g z.1 z.2.2) x := by
  have hzero : ∀ {β : Type} (P : PMF β) (f : β → γ), (∀ b, f b ≠ x) → (P.map f) x = 0 := by
    grind only [map_apply_eq_zero_of_ne]
  cases hI : (trTab tr t).lookup d with
  | some y =>
    have hmem : (t, d, y) ∈ tr := by
      grind only [mem_of_mem_trTab, List.lookup_eq_none_iff, HashThenRF.mem_of_lookup_eq_some]
    have hL : log.lookup (d + xexMask α 1 M t) = some (y + xexMask α 1 M t) := by
      have hm6 := h6 _ hmem
      cases hv : log.lookup (d + xexMask α 1 M t) with
      | none =>
        rw [List.lookup_eq_none_iff] at hv
        simpa using hv _ hm6
      | some v =>
        have hv' := HashThenRF.mem_of_lookup_eq_some _ _ _ hv
        rcases h7 _ hv' with ⟨-, hT | ⟨e0, he0, hT⟩⟩ | ⟨e, he, hpe⟩
        · exact absurd ⟨(t, d, y), hmem, (t, d, y), hmem,
            Or.inr (Or.inl (by simpa using hT.symm))⟩ hb
        · exact absurd ⟨e0, he0, (t, d, y), hmem, Or.inr (Or.inl (by simpa using hT))⟩ hb
        · simp only [Prod.mk.injEq] at hpe
          by_cases he1 : e.1 = t
          · have h1 : e.2.1 = d := by
              rw [he1] at hpe
              exact (add_right_cancel hpe.1).symm
            have h2 := (h4 e he _ hmem he1).1 h1
            simp_all
          · exact absurd ⟨e, he, (t, d, y), hmem, Or.inl ⟨he1, Or.inl hpe.1.symm⟩⟩ hb
    simp [xexMainStep, trIdealOracle, hI, hL, PMF.pure_map]
  | none =>
    have hfresh : ∀ e ∈ tr, e.1 = t → e.2.1 ≠ d := by
      intro e he het hed
      rw [List.lookup_eq_none_iff] at hI
      have := hI e.2 (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [het]⟩, rfl⟩)
      simp [hed] at this
    have htr : ∀ r, xexTrUpd tr (t, .inl d) r = (t, d, r) :: tr := by
      simp [xexTrUpd, hI]
    cases hR : log.lookup (d + xexMask α 1 M t) with
    | some v =>
      have hbad : ∀ r, xexCollF α M ((t, d, r) :: tr) := by
        intro r
        have hv' := HashThenRF.mem_of_lookup_eq_some _ _ _ hR
        rcases h7 _ hv' with ⟨-, hT | ⟨e0, he0, hT⟩⟩ | ⟨e, he, hpe⟩
        · exact ⟨(t, d, r), List.mem_cons_self .., (t, d, r), List.mem_cons_self ..,
            Or.inr (Or.inl (by simpa using hT.symm))⟩
        · exact ⟨e0, List.mem_cons_of_mem _ he0, (t, d, r), List.mem_cons_self ..,
            Or.inr (Or.inl (by simpa using hT))⟩
        · simp only [Prod.mk.injEq] at hpe
          by_cases he1 : e.1 = t
          · refine absurd ?_ (hfresh e he he1)
            rw [he1] at hpe
            exact (add_right_cancel hpe.1).symm
          · exact ⟨e, List.mem_cons_of_mem _ he, (t, d, r), List.mem_cons_self ..,
              Or.inl ⟨he1, Or.inl hpe.1.symm⟩⟩
      have hne : ∀ r b, g r b ≠ x := fun r b h => (hg r b h).2 (htr r ▸ hbad r)
      rw [hzero _ _ fun (rb : W × Bool) => hne rb.1 rb.2,
        hzero _ _ fun (z : W × (List (TEntry (W × Fin n) W) × Bool)) => hne z.1 z.2.2]
    | none =>
      simp only [xexMainStep, trIdealOracle, hI, hR, PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun y => ?_
      congr 1
      by_cases hy : y ∈ usedAnswers (trTab tr t)
      · have hy' : y + xexMask α 1 M t ∈ usedAnswers log := by
          simp [usedAnswers, trTab] at hy ⊢
          grind
        rw [ite_eq_left hy', ite_eq_left hy, PMF.map_comp, PMF.map_comp, hzero _ _ ?_,
          hzero _ _ ?_] <;> intro v h <;> simpa using (hg _ _ h).1
      · rw [ite_eq_right hy]
        by_cases hy' : y + xexMask α 1 M t ∈ usedAnswers log
        · have hbad : xexCollF α M ((t, d, y) :: tr) := by
            obtain ⟨p, hp, hp2⟩ : ∃ p ∈ log, p.2 = y + xexMask α 1 M t := by
              simpa [usedAnswers] using hy'
            rcases h7 _ hp with ⟨hMp, hT | ⟨e0, he0, hT⟩⟩ | ⟨e, he, hpe⟩
            · exact ⟨(t, d, y), List.mem_cons_self .., (t, d, y), List.mem_cons_self ..,
                Or.inr (Or.inr (Or.inl (show M t.1 = y + xexMask α 1 M t by rw [← hT, hMp, hp2])))⟩
            · exact ⟨e0, List.mem_cons_of_mem _ he0, (t, d, y), List.mem_cons_self ..,
                Or.inr (Or.inr (Or.inl (show M e0.1.1 = y + xexMask α 1 M t by
                  rw [hT, hMp, hp2])))⟩
            · rw [hpe] at hp2
              by_cases he1 : e.1 = t
              · refine absurd ?_ hy
                rw [he1] at hp2
                have h2 := add_right_cancel hp2
                simp only [usedAnswers, trTab, List.map_map, List.mem_toFinset, List.mem_map,
                  List.mem_filter]
                exact ⟨e, ⟨he, by simp [he1]⟩, h2⟩
              · exact ⟨(t, d, y), List.mem_cons_self .., e, List.mem_cons_of_mem _ he,
                  Or.inl ⟨Ne.symm he1, Or.inr hp2.symm⟩⟩
          rw [ite_eq_left hy', PMF.map_comp, hzero _ _ ?_, PMF.pure_map, PMF.pure_apply,
            ite_eq_right fun h => (hg _ _ h.symm).2 (htr y ▸ hbad)]
          intro v h
          simpa using (hg _ _ h).1
        · simp [hy', PMF.pure_map]

/-- The inverse step of the random permutation at a masked block agrees, outside the bad
outcomes, with the ideal transcript oracle, when the permutation table holds exactly the tweak
pairs and the masked pairs of the transcript. -/
theorem xexMainStep_agree_inr {γ : Type} (α : W) (tr : List (TEntry (W × Fin n) W))
    (log : List (W × W)) (M : W → W) (t : W × Fin n) (d : W) (g : W → Bool → γ) (x : γ)
    (h6 : ∀ e ∈ tr, (e.2.1 + xexMask α 1 M e.1, e.2.2 + xexMask α 1 M e.1) ∈ log)
    (h7 : ∀ p ∈ log, (M p.1 = p.2 ∧ (p.1 = t.1 ∨ ∃ e ∈ tr, e.1.1 = p.1)) ∨
      ∃ e ∈ tr, p = (e.2.1 + xexMask α 1 M e.1, e.2.2 + xexMask α 1 M e.1))
    (h4 : ∀ e ∈ tr, ∀ e' ∈ tr, e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2))
    (hb : ¬ xexCollF α M tr)
    (hg : ∀ r b, g r b = x → b = false ∧ ¬ xexCollF α M (xexTrUpd tr (t, .inr d) r)) :
    ((xexMainStep log (xexMask α 1 M t) (.inr d)).map fun rb => g rb.1 rb.2) x =
      ((trIdealOracle (tr, false) (t, .inr d)).map fun z => g z.1 z.2.2) x := by
  have hzero : ∀ {β : Type} (P : PMF β) (f : β → γ), (∀ b, f b ≠ x) → (P.map f) x = 0 := by
    grind only [map_apply_eq_zero_of_ne]
  cases hI : (trTab tr t).find? (fun p => decide (p.2 = d)) with
  | some p =>
    have hmem : (t, p.1, d) ∈ tr := by
      grind only [→ List.find?_some, → List.mem_of_find?_eq_some, mem_of_mem_trTab]
    have hL : log.find? (fun p' => decide (p'.2 = d + xexMask α 1 M t)) =
        some (p.1 + xexMask α 1 M t, d + xexMask α 1 M t) := by
      have hm6 := h6 _ hmem
      cases hv : log.find? (fun p' => decide (p'.2 = d + xexMask α 1 M t)) with
      | none =>
        rw [List.find?_eq_none] at hv
        simpa using hv _ hm6
      | some p' =>
        have hv' := List.mem_of_find?_eq_some hv
        have hp2 : p'.2 = d + xexMask α 1 M t := by simpa using List.find?_some hv
        rcases h7 _ hv' with ⟨hMp, hT | ⟨e0, he0, hT⟩⟩ | ⟨e, he, hpe⟩
        · exact absurd ⟨(t, p.1, d), hmem, (t, p.1, d), hmem, Or.inr (Or.inr (Or.inl
            (show M t.1 = d + xexMask α 1 M t by rw [← hT, hMp, hp2])))⟩ hb
        · exact absurd ⟨e0, he0, (t, p.1, d), hmem, Or.inr (Or.inr (Or.inl
            (show M e0.1.1 = d + xexMask α 1 M t by rw [hT, hMp, hp2])))⟩ hb
        · rw [hpe] at hp2 ⊢
          by_cases he1 : e.1 = t
          · rw [he1] at hp2 ⊢
            have h2 : e.2.2 = d := add_right_cancel hp2
            have h1 := (h4 e he _ hmem he1).2 h2
            simp_all
          · exact absurd ⟨e, he, (t, p.1, d), hmem, Or.inl ⟨he1, Or.inr hp2⟩⟩ hb
    simp [xexMainStep, trIdealOracle, hI, hL, PMF.pure_map]
  | none =>
    have hfresh : ∀ e ∈ tr, e.1 = t → e.2.2 ≠ d := by
      intro e he het hed
      rw [List.find?_eq_none] at hI
      have := hI e.2 (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [het]⟩, rfl⟩)
      simp [hed] at this
    have htr : ∀ r, xexTrUpd tr (t, .inr d) r = (t, r, d) :: tr := by
      simp [xexTrUpd, hI]
    cases hR : log.find? (fun p => decide (p.2 = d + xexMask α 1 M t)) with
    | some v =>
      have hbad : ∀ r, xexCollF α M ((t, r, d) :: tr) := by
        intro r
        have hv' := List.mem_of_find?_eq_some hR
        have hp2 : v.2 = d + xexMask α 1 M t := by simpa using List.find?_some hR
        rcases h7 _ hv' with ⟨hMp, hT | ⟨e0, he0, hT⟩⟩ | ⟨e, he, hpe⟩
        · exact ⟨(t, r, d), List.mem_cons_self .., (t, r, d), List.mem_cons_self ..,
            Or.inr (Or.inr (Or.inl (show M t.1 = d + xexMask α 1 M t by rw [← hT, hMp, hp2])))⟩
        · exact ⟨e0, List.mem_cons_of_mem _ he0, (t, r, d), List.mem_cons_self ..,
            Or.inr (Or.inr (Or.inl (show M e0.1.1 = d + xexMask α 1 M t by
              rw [hT, hMp, hp2])))⟩
        · rw [hpe] at hp2
          by_cases he1 : e.1 = t
          · refine absurd ?_ (hfresh e he he1)
            rw [he1] at hp2
            exact add_right_cancel hp2
          · exact ⟨(t, r, d), List.mem_cons_self .., e, List.mem_cons_of_mem _ he,
              Or.inl ⟨Ne.symm he1, Or.inr hp2.symm⟩⟩
      have hne : ∀ r b, g r b ≠ x := fun r b h => (hg r b h).2 (htr r ▸ hbad r)
      rw [hzero _ _ fun (rb : W × Bool) => hne rb.1 rb.2,
        hzero _ _ fun (z : W × (List (TEntry (W × Fin n) W) × Bool)) => hne z.1 z.2.2]
    | none =>
      simp only [xexMainStep, trIdealOracle, hI, hR, PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun y => ?_
      congr 1
      by_cases hy : y ∈ usedInputs (trTab tr t)
      · have hy' : y + xexMask α 1 M t ∈ usedInputs log := by
          simp [usedInputs, trTab] at hy ⊢
          grind
        rw [ite_eq_left hy', ite_eq_left hy, PMF.map_comp, PMF.map_comp, hzero _ _ ?_,
          hzero _ _ ?_] <;> intro v h <;> simpa using (hg _ _ h).1
      · rw [ite_eq_right hy]
        by_cases hy' : y + xexMask α 1 M t ∈ usedInputs log
        · have hbad : xexCollF α M ((t, y, d) :: tr) := by
            obtain ⟨p, hp, hp1⟩ : ∃ p ∈ log, p.1 = y + xexMask α 1 M t := by
              simpa [usedInputs] using hy'
            rcases h7 _ hp with ⟨-, hT | ⟨e0, he0, hT⟩⟩ | ⟨e, he, hpe⟩
            · exact ⟨(t, y, d), List.mem_cons_self .., (t, y, d), List.mem_cons_self ..,
                Or.inr (Or.inl (show t.1 = y + xexMask α 1 M t by rw [← hT, hp1]))⟩
            · exact ⟨e0, List.mem_cons_of_mem _ he0, (t, y, d), List.mem_cons_self ..,
                Or.inr (Or.inl (show e0.1.1 = y + xexMask α 1 M t by rw [hT, hp1]))⟩
            · rw [hpe] at hp1
              by_cases he1 : e.1 = t
              · refine absurd ?_ hy
                rw [he1] at hp1
                have h2 := add_right_cancel hp1
                simp only [usedInputs, trTab, List.map_map, List.mem_toFinset, List.mem_map,
                  List.mem_filter]
                exact ⟨e, ⟨he, by simp [he1]⟩, h2⟩
              · exact ⟨(t, y, d), List.mem_cons_self .., e, List.mem_cons_of_mem _ he,
                  Or.inl ⟨Ne.symm he1, Or.inl hp1.symm⟩⟩
          rw [ite_eq_left hy', PMF.map_comp, hzero _ _ ?_, PMF.pure_map, PMF.pure_apply,
            ite_eq_right fun h => (hg _ _ h.symm).2 (htr y ▸ hbad)]
          intro v h
          simpa using (hg _ _ h).1
        · simp [hy', PMF.pure_map]

/-- The step of the random permutation at a masked block agrees, outside the bad outcomes,
with the ideal transcript oracle, when the permutation table holds exactly the tweak pairs and
the masked pairs of the transcript. -/
theorem xexMainStep_agree {γ : Type} (α : W) (tr : List (TEntry (W × Fin n) W))
    (log : List (W × W)) (M : W → W) (q : TQuery (W × Fin n) W) (g : W → Bool → γ) (x : γ)
    (h6 : ∀ e ∈ tr, (e.2.1 + xexMask α 1 M e.1, e.2.2 + xexMask α 1 M e.1) ∈ log)
    (h7 : ∀ p ∈ log, (M p.1 = p.2 ∧ (p.1 = q.1.1 ∨ ∃ e ∈ tr, e.1.1 = p.1)) ∨
      ∃ e ∈ tr, p = (e.2.1 + xexMask α 1 M e.1, e.2.2 + xexMask α 1 M e.1))
    (h4 : ∀ e ∈ tr, ∀ e' ∈ tr, e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2))
    (hb : ¬ xexCollF α M tr)
    (hg : ∀ r b, g r b = x → b = false ∧ ¬ xexCollF α M (xexTrUpd tr q r)) :
    ((xexMainStep log (xexMask α 1 M q.1) q.2).map fun rb => g rb.1 rb.2) x =
      ((trIdealOracle (tr, false) q).map fun z => g z.1 z.2.2) x := by
  obtain ⟨t, d | d⟩ := q
  · exact xexMainStep_agree_inl α tr log M t d g x h6 h7 h4 hb hg
  · exact xexMainStep_agree_inr α tr log M t d g x h6 h7 h4 hb hg

/-- Outside the bad transitions the one-key masked oracle and the simulation of the ideal
side agree. -/
theorem xexRealOracle_agree (α : W) (σ : XexSt W n × List (W × W)) (q : TQuery (W × Fin n) W)
    (x : W × (XexSt W n × List (W × W))) (hx : ¬ xexBad α σ q x) :
    xexRealOracle α σ q x = OracleAdv.simOracle (xexIdealImpl1 α) rfOracle σ q x := by
  obtain ⟨hf0, hf1, hInv, hcb, hca⟩ : σ.1.flag = false ∧ x.2.1.flag = false ∧ xexInv α σ ∧
      ¬ xexCollF α (xexMaskFn σ.1.masks) σ.1.tr ∧
      ¬ xexCollF α (xexMaskFn x.2.1.masks) x.2.1.tr := by
    simpa [xexBad, not_or] using hx
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7⟩ := hInv
  have h4 : ∀ e ∈ σ.1.tr, ∀ e' ∈ σ.1.tr, e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2) := by
    intro e he e' he'
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => by simp) hI4
      (hI4.imp fun hab h'' => ⟨fun h1 => ((hab h''.symm).1 h1.symm).symm,
        fun h1 => ((hab h''.symm).2 h1.symm).symm⟩) he he'
  have hzero : ∀ {β : Type} (P : PMF β) (f : β → W × (XexSt W n × List (W × W))),
      (∀ b, f b ≠ x) → (P.map f) x = 0 := by
    grind only [map_apply_eq_zero_of_ne]
  simp only [xexRealOracle, OracleAdv.simOracle, xexIdealImpl1, OracleAdv.run_query,
    OracleAdv.run_rand, OracleAdv.run_ret, hf0, Bool.false_or]
  have hR : PMF.map (fun x => (x.1.1, x.1.2, x.2)) ((rfOracle σ.2 q.1.1).bind fun x =>
      (trIdealOracle (σ.1.tr, false) q).bind fun b =>
        PMF.pure ((b.1, xexNext α σ.1 q x.1 b.1 b.2.2), x.2)) =
      (rfOracle σ.2 q.1.1).bind fun Lt => (trIdealOracle (σ.1.tr, false) q).map fun z =>
        (z.1, xexNext α σ.1 q Lt.1 z.1 z.2.2, Lt.2) := by
    simp only [PMF.map_bind, PMF.pure_map]
    rfl
  rw [hR]
  cases hM : σ.1.masks.lookup q.1.1 with
  | some L =>
    have hL1 : σ.2.lookup q.1.1 = some L := hI1 ▸ hM
    have hlog : σ.1.log.lookup q.1.1 = some L := by
      have hmem := hI5 _ _ hM
      cases hv : σ.1.log.lookup q.1.1 with
      | none =>
        rw [List.lookup_eq_none_iff] at hv
        simpa using hv _ hmem
      | some v =>
        have hv' := HashThenRF.mem_of_lookup_eq_some _ _ _ hv
        rcases hI7 _ hv' with h | ⟨e, he, hpe⟩
        · simp_all
        · obtain ⟨e0, he0, he0T⟩ := hI3 q.1.1 (by simp [hM])
          exact absurd ⟨e0, he0, e, he, Or.inr (Or.inl (by
            rw [he0T]
            exact congrArg Prod.fst hpe))⟩ hcb
    have hML : xexMask α 1 (fun _ => L) q.1 = xexMask α 1 (xexMaskFn σ.1.masks) q.1 := by
      simp [xexMask, xexMaskFn, hM]
    have hmk : xexMaskStep σ.1.log q.1.1 = PMF.pure (L, false) := by
      simp [xexMaskStep, hlog]
    have hrf : rfOracle σ.2 q.1.1 = PMF.pure (L, σ.2) := by
      unfold rfOracle
      rw [hL1]
    have ht1 : xexTabUpd σ.1.log q.1.1 L = σ.1.log := by simp [xexTabUpd, hlog]
    have ht2 : xexTabUpd σ.2 q.1.1 L = σ.2 := by simp [xexTabUpd, hL1]
    rw [hmk, hrf, PMF.pure_bind, PMF.pure_bind]
    simp only [Bool.false_or, ht1, ht2, hML]
    refine xexMainStep_agree α σ.1.tr σ.1.log _ q
      (fun r b => (r, xexNext α σ.1 q L r b, σ.2)) x hI6 ?_ h4 hcb ?_
    · intro p hp
      rcases hI7 p hp with h | h
      · exact Or.inl ⟨by simp [xexMaskFn, h], Or.inr (hI3 _ (by simp [h]))⟩
      · exact Or.inr h
    · intro r b h
      subst h
      refine ⟨hf1, ?_⟩
      simpa [xexNext, xexTabUpd, hM] using hca
  | none =>
    have hnoT : ∀ e ∈ σ.1.tr, e.1.1 ≠ q.1.1 := by
      intro e he h
      have := hI2 e he
      rw [h, hM] at this
      simp at this
    have hMfn : ∀ L, ∀ e ∈ σ.1.tr,
        xexMaskFn ((q.1.1, L) :: σ.1.masks) e.1.1 = xexMaskFn σ.1.masks e.1.1 := by
      intro L e he
      have hb : (e.1.1 == q.1.1) = false := beq_eq_false_iff_ne.2 (hnoT e he)
      simp [xexMaskFn, List.lookup_cons, hb]
    have hMk : ∀ L, ∀ e ∈ σ.1.tr, xexMask α 1 (xexMaskFn ((q.1.1, L) :: σ.1.masks)) e.1 =
        xexMask α 1 (xexMaskFn σ.1.masks) e.1 := by
      intro L e he
      simp only [xexMask, hMfn L e he]
    have htab0 : ∀ t, t = q.1 → trTab σ.1.tr t = [] := by
      rintro t rfl
      simp only [trTab, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      exact fun e he h => hnoT e he (by rw [h])
    have htrE : ∀ r, xexTrUpd σ.1.tr q r = trEntry q r :: σ.1.tr := by
      intro r
      rcases q with ⟨t, d | d⟩
      · simp [xexTrUpd, trEntry, htab0 t rfl]
      · simp [xexTrUpd, trEntry, htab0 t rfl]
    have hfst : ∀ r, (trEntry q r).1 = q.1 := by
      intro r
      rcases q with ⟨t, d | d⟩ <;> rfl
    have hg' : ∀ L r b, (r, xexNext α σ.1 q L r b, (q.1.1, L) :: σ.2) = x → b = false ∧
        ¬ xexCollF α (xexMaskFn ((q.1.1, L) :: σ.1.masks)) (trEntry q r :: σ.1.tr) := by
      intro L r b h
      subst h
      refine ⟨hf1, ?_⟩
      simpa [xexNext, xexTabUpd, hM, htrE] using hca
    have hrf : rfOracle σ.2 q.1.1 =
        (PMF.uniformFintype W).map fun L => (L, (q.1.1, L) :: σ.2) := by
      unfold rfOracle
      rw [← hI1, hM]
    have ht2 : ∀ L, xexTabUpd σ.2 q.1.1 L = (q.1.1, L) :: σ.2 := by
      intro L
      simp [xexTabUpd, ← hI1, hM]
    rw [hrf, PMF.bind_map]
    cases hlog : σ.1.log.lookup q.1.1 with
    | some L0 =>
      obtain ⟨e', he', hT⟩ : ∃ e' ∈ σ.1.tr,
          q.1.1 = e'.2.1 + xexMask α 1 (xexMaskFn σ.1.masks) e'.1 := by
        rcases hI7 _ (HashThenRF.mem_of_lookup_eq_some _ _ _ hlog) with h | ⟨e, he, hpe⟩
        · simp [hM] at h
        · exact ⟨e, he, congrArg Prod.fst hpe⟩
      have hbad : ∀ L r,
          xexCollF α (xexMaskFn ((q.1.1, L) :: σ.1.masks)) (trEntry q r :: σ.1.tr) := by
        intro L r
        refine ⟨trEntry q r, List.mem_cons_self .., e', List.mem_cons_of_mem _ he',
          Or.inr (Or.inl ?_)⟩
        rw [hfst, hMk L e' he']
        exact hT
      have hmk : xexMaskStep σ.1.log q.1.1 = PMF.pure (L0, false) := by
        simp [xexMaskStep, hlog]
      trans 0
      · rw [hmk, PMF.pure_bind, hzero _ _ ?_]
        intro rb h
        rw [ht2] at h
        exact (hg' L0 rb.1 _ h).2 (hbad L0 rb.1)
      · rw [PMF.bind_apply]
        symm
        refine tsum_eq_zero_iff.2 fun L => ?_
        rw [Function.comp_apply, hzero _ _ ?_, mul_zero]
        intro z h
        exact (hg' L z.1 z.2.2 h).2 (hbad L z.1)
    | none =>
      have hmk : xexMaskStep σ.1.log q.1.1 = (PMF.uniformFintype W).bind fun L =>
          if L ∈ usedAnswers σ.1.log then
            (freshDist (usedAnswers σ.1.log)).map fun L' => (L', true)
          else PMF.pure (L, false) := by
        simp [xexMaskStep, hlog]
      rw [hmk, PMF.bind_bind, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun L => ?_
      congr 1
      simp only [Function.comp_apply, ht2]
      by_cases hLu : L ∈ usedAnswers σ.1.log
      · obtain ⟨p, hp, hp2⟩ : ∃ p ∈ σ.1.log, p.2 = L := by simpa [usedAnswers] using hLu
        have hbad : ∀ r,
            xexCollF α (xexMaskFn ((q.1.1, L) :: σ.1.masks)) (trEntry q r :: σ.1.tr) := by
          intro r
          rcases hI7 p hp with h | ⟨e, he, hpe⟩
          · obtain ⟨e0, he0, he0T⟩ := hI3 p.1 (by simp [h])
            refine ⟨trEntry q r, List.mem_cons_self .., e0, List.mem_cons_of_mem _ he0,
              Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
            · rw [hfst, he0T]
              intro h'
              rw [← h', hM] at h
              simp at h
            · rw [hfst, hMfn L e0 he0, he0T]
              simp [xexMaskFn, h, hp2]
          · refine ⟨trEntry q r, List.mem_cons_self .., e, List.mem_cons_of_mem _ he,
              Or.inr (Or.inr (Or.inl ?_))⟩
            rw [hfst, hMk L e he]
            simp only [xexMaskFn, List.lookup_cons, beq_self_eq_true, Option.getD_some]
            rw [← hp2, hpe]
        rw [ite_eq_left hLu]
        trans 0
        · rw [PMF.bind_map, PMF.bind_apply]
          refine tsum_eq_zero_iff.2 fun L' => ?_
          rw [Function.comp_apply, hzero _ _ ?_, mul_zero]
          intro rb h
          rw [← h] at hf1
          simp [xexNext] at hf1
        · symm
          rw [hzero _ _ ?_]
          intro z h
          exact (hg' L z.1 z.2.2 h).2 (hbad z.1)
      · rw [ite_eq_right hLu, PMF.pure_bind]
        have ht1 : xexTabUpd σ.1.log q.1.1 L = (q.1.1, L) :: σ.1.log := by
          simp [xexTabUpd, hlog]
        have hML : xexMask α 1 (fun _ => L) q.1 =
            xexMask α 1 (xexMaskFn ((q.1.1, L) :: σ.1.masks)) q.1 := by
          simp [xexMask, xexMaskFn]
        simp only [Bool.false_or, ht1, hML]
        refine xexMainStep_agree α σ.1.tr ((q.1.1, L) :: σ.1.log) _ q
          (fun r b => (r, xexNext α σ.1 q L r b, (q.1.1, L) :: σ.2)) x ?_ ?_ h4 ?_ ?_
        · intro e he
          rw [hMk L e he]
          exact List.mem_cons_of_mem _ (hI6 e he)
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact Or.inl ⟨by simp [xexMaskFn], Or.inl rfl⟩
          · rcases hI7 p hp with h | ⟨e, he, rfl⟩
            · have hne : p.1 ≠ q.1.1 := fun h' => by
                rw [h', hM] at h
                simp at h
              have hb : (p.1 == q.1.1) = false := beq_eq_false_iff_ne.2 hne
              exact Or.inl ⟨by simp [xexMaskFn, List.lookup_cons, hb, h],
                Or.inr (hI3 _ (by simp [h]))⟩
            · exact Or.inr ⟨e, he, by rw [hMk L e he]⟩
        · exact fun h => hcb ((xexCollF_congr α fun e he => (hMfn L e he).symm).2 h)
        · intro r b h
          rw [htrE]
          exact hg' L r b h

/-- The structural part of the invariant: the table of tweak values is the oracle table, and
the tweak blocks with a value are those of the entries. -/
def xexB (σ : XexSt W n × List (W × W)) : Prop :=
  σ.1.masks = σ.2 ∧ (∀ e ∈ σ.1.tr, (σ.1.masks.lookup e.1.1).isSome) ∧
    ∀ T, (σ.1.masks.lookup T).isSome → ∃ e ∈ σ.1.tr, e.1.1 = T

/-- The lazy random function either answers from its table or adds a uniform value. -/
theorem rfOracle_support {D R : Type} [DecidableEq D] [Fintype R] [Nonempty R]
    (t : List (D × R)) (d : D) {Lt : R × List (D × R)} (h : Lt ∈ (rfOracle t d).support) :
    (t.lookup d = some Lt.1 ∧ Lt.2 = t) ∨ (t.lookup d = none ∧ Lt.2 = (d, Lt.1) :: t) := by
  unfold rfOracle at h
  cases hl : t.lookup d with
  | some r =>
    simp only [hl, PMF.mem_support_pure_iff] at h
    subst h
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hl, PMF.support_map, Set.mem_image] at h
    obtain ⟨r, -, rfl⟩ := h
    exact Or.inr ⟨rfl, rfl⟩

/-- A step of the simulated ideal side: the tweak value from the lazy function, the answer
from the ideal transcript oracle. -/
theorem xexIdeal_step_support (α : W) (σ : XexSt W n × List (W × W))
    (q : TQuery (W × Fin n) W) {x : W × (XexSt W n × List (W × W))}
    (hx : x ∈ (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle σ q).support) :
    ∃ Lt ∈ (rfOracle σ.2 q.1.1).support, ∃ z ∈ (trIdealOracle (σ.1.tr, σ.1.flag) q).support,
      x = (z.1, xexNext α σ.1 q Lt.1 z.1 z.2.2, Lt.2) := by
  simp only [OracleAdv.simOracle, xexIdealImpl1, OracleAdv.run_query, OracleAdv.run_rand,
    OracleAdv.run_ret, PMF.support_map, Set.mem_image, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hx
  obtain ⟨y, ⟨Lt, hLt, z, hz, rfl⟩, rfl⟩ := hx
  exact ⟨Lt, hLt, z, hz, rfl⟩

omit [Field W] in
/-- An unflagged answer of the ideal transcript oracle is a recorded entry, or a new entry
whose blocks differ from those of the entries of its tweak. -/
theorem trIdealOracle_support_noflag (s : List (TEntry (W × Fin n) W) × Bool)
    (q : TQuery (W × Fin n) W) {z : W × (List (TEntry (W × Fin n) W) × Bool)}
    (hz : z ∈ (trIdealOracle s q).support) (hf : z.2.2 = false) :
    (z.2 = s ∧ trEntry q z.1 ∈ s.1) ∨ (z.2 = (trEntry q z.1 :: s.1, s.2) ∧
      ∀ e ∈ s.1, e.1 = q.1 → e.2.1 ≠ (trEntry q z.1).2.1 ∧ e.2.2 ≠ (trEntry q z.1).2.2) := by
  have hshape := mem_support_trIdealOracle s q hz
  obtain ⟨t, d | d⟩ := q
  · have hmem : ∀ e ∈ s.1, e.1 = t → e.2 ∈ trTab s.1 t := fun e he het => by
      simp only [trTab, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨e, ⟨he, het⟩, rfl⟩
    simp only [trIdealOracle] at hz
    split at hz
    · rcases hshape with h | ⟨h, -⟩
      · exact Or.inl h
      · rw [PMF.mem_support_pure_iff] at hz
        subst hz
        exact absurd (congrArg List.length h) (by simp)
    · rename_i hnone
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨y, -, hy⟩ := hz
      split_ifs at hy with hu
      · rw [PMF.support_map] at hy
        obtain ⟨z', -, rfl⟩ := hy
        simp at hf
      · rw [PMF.mem_support_pure_iff] at hy
        subst hy
        refine Or.inr ⟨by simp [trEntry], fun e he het => ⟨fun h => ?_, fun h => hu ?_⟩⟩
        · have := List.lookup_eq_none_iff.1 hnone _ (hmem e he het)
          simp [trEntry] at h
          simp [h] at this
        · simp only [usedAnswers, List.mem_toFinset, List.mem_map]
          simp only [trEntry] at h
          exact ⟨e.2, hmem e he het, h⟩
  · have hmem : ∀ e ∈ s.1, e.1 = t → e.2 ∈ trTab s.1 t := fun e he het => by
      simp only [trTab, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨e, ⟨he, het⟩, rfl⟩
    simp only [trIdealOracle] at hz
    split at hz
    · rcases hshape with h | ⟨h, -⟩
      · exact Or.inl h
      · rw [PMF.mem_support_pure_iff] at hz
        subst hz
        exact absurd (congrArg List.length h) (by simp)
    · rename_i hnone
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨x, -, hy⟩ := hz
      split_ifs at hy with hu
      · rw [PMF.support_map] at hy
        obtain ⟨z', -, rfl⟩ := hy
        simp at hf
      · rw [PMF.mem_support_pure_iff] at hy
        subst hy
        refine Or.inr ⟨by simp [trEntry], fun e he het => ⟨fun h => hu ?_, fun h => ?_⟩⟩
        · simp only [usedInputs, List.mem_toFinset, List.mem_map]
          simp only [trEntry] at h
          exact ⟨e.2, hmem e he het, h⟩
        · have := List.find?_eq_none.1 hnone _ (hmem e he het)
          simp [trEntry] at h
          simp [h] at this

omit [Field W] in
/-- A tweak block has a value in the updated table when it has one before or is the added
block. -/
theorem xexTabUpd_isSome_iff (t : List (W × W)) (T L T' : W) :
    ((xexTabUpd t T L).lookup T').isSome = true ↔ (t.lookup T').isSome = true ∨ T' = T := by
  grind [xexTabUpd]

omit [Field W] in
/-- The value of a tweak block that has one is not changed by adding a tweak block. -/
theorem xexTabUpd_lookup_of_isSome (t : List (W × W)) (T L T' : W)
    (h : (t.lookup T').isSome = true) : (xexTabUpd t T L).lookup T' = t.lookup T' := by
  grind [xexTabUpd]

omit [Field W] in
/-- The transcript after an answer keeps its entries. -/
theorem xexTrUpd_mem_of_mem (tr : List (TEntry (W × Fin n) W)) (q : TQuery (W × Fin n) W)
    (r : W) {e : TEntry (W × Fin n) W} (he : e ∈ tr) : e ∈ xexTrUpd tr q r := by
  grind [xexTrUpd]

omit [Field W] in
/-- The transcript after an answer has an entry of the tweak of the query. -/
theorem xexTrUpd_exists_tweak (tr : List (TEntry (W × Fin n) W)) (q : TQuery (W × Fin n) W)
    (r : W) : ∃ e ∈ xexTrUpd tr q r, e.1 = q.1 := by
  obtain ⟨t, d | d⟩ := q
  · simp only [xexTrUpd]
    split_ifs with h
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
      exact ⟨(t, d, y),
        mem_of_mem_trTab (p := (d, y)) (HashThenRF.mem_of_lookup_eq_some _ _ _ hy), rfl⟩
    · exact ⟨_, List.mem_cons_self .., rfl⟩
  · simp only [xexTrUpd]
    split_ifs with h
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
      have hp2 : p.2 = d := by simpa using List.find?_some hp
      exact ⟨(t, p.1, d), mem_of_mem_trTab (p := (p.1, d))
        (by grind), rfl⟩
    · exact ⟨_, List.mem_cons_self .., rfl⟩

omit [SampleableType W] in
/-- A bad relation persists in a longer transcript under tweak values that agree on the entries. -/
theorem xexCollF_mono {α : W} {M M' : W → W} {tr tr' : List (TEntry (W × Fin n) W)}
    (hsub : ∀ e ∈ tr, e ∈ tr') (hM : ∀ e ∈ tr, M e.1.1 = M' e.1.1) (h : xexCollF α M tr) :
    xexCollF α M' tr' := by
  obtain ⟨e, he, e', he', hr⟩ := (xexCollF_congr α hM).1 h
  exact ⟨e, hsub e he, e', hsub e' he', hr⟩

omit [Field W] in
/-- An entry of the transcript after an answer is an earlier entry or has the tweak of the
query. -/
theorem xexTrUpd_mem (tr : List (TEntry (W × Fin n) W)) (q : TQuery (W × Fin n) W) (r : W)
    {e : TEntry (W × Fin n) W} (he : e ∈ xexTrUpd tr q r) : e ∈ tr ∨ e.1 = q.1 := by
  obtain ⟨t, d | d⟩ := q
  · grind [xexTrUpd]
  · grind [xexTrUpd]

/-- A step of the simulated ideal side keeps the table shape `xexB`, the resampling flag and
the bad relations. -/
theorem xexIdeal_step_B (α : W) (σ : XexSt W n × List (W × W)) (q : TQuery (W × Fin n) W)
    {x : W × (XexSt W n × List (W × W))} (hσ : xexB σ)
    (hx : x ∈ (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle σ q).support) :
    xexB x.2 ∧ (σ.1.flag = true → x.2.1.flag = true) ∧
      (xexCollF α (xexMaskFn σ.1.masks) σ.1.tr →
        xexCollF α (xexMaskFn x.2.1.masks) x.2.1.tr) := by
  obtain ⟨Lt, hLt, z, hz, rfl⟩ := xexIdeal_step_support α σ q hx
  obtain ⟨hm, hsome, hex⟩ := hσ
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rcases rfOracle_support σ.2 q.1.1 hLt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [xexNext, xexTabUpd, hm, h1, h2]
    · simp [xexNext, xexTabUpd, hm, h1, h2]
  · intro e he
    simp only [xexNext] at he ⊢
    rw [xexTabUpd_isSome_iff]
    rcases xexTrUpd_mem _ q _ he with h | h
    · exact Or.inl (hsome e h)
    · exact Or.inr (congrArg Prod.fst h)
  · intro T hT
    simp only [xexNext] at hT ⊢
    rcases (xexTabUpd_isSome_iff _ _ _ _).1 hT with h | h
    · obtain ⟨e, he, rfl⟩ := hex T h
      exact ⟨e, xexTrUpd_mem_of_mem _ q _ he, rfl⟩
    · obtain ⟨e, he, het⟩ := xexTrUpd_exists_tweak σ.1.tr q z.1
      exact ⟨e, he, by rw [het, h]⟩
  · intro hf
    simp only [xexNext]
    rcases mem_support_trIdealOracle _ q hz with ⟨h1, -⟩ | ⟨-, h2 | h2⟩
    · simp [h1, hf]
    · simp [h2, hf]
    · exact h2
  · intro hc
    simp only [xexNext]
    refine xexCollF_mono (fun e he => xexTrUpd_mem_of_mem _ q _ he) (fun e he => ?_) hc
    simp only [xexMaskFn, xexTabUpd_lookup_of_isSome _ _ _ _ (hsome e he)]

omit [Field W] [SampleableType W] in
/-- The entry of an answer has the tweak of the query. -/
theorem trEntry_fst (q : TQuery (W × Fin n) W) (r : W) : (trEntry q r).1 = q.1 := by
  obtain ⟨t, d | d⟩ := q <;> rfl

/-- The permutation table after an answer: the table with the tweak pair, then the masked
pair `(a + m, b + m)` of the entry `(a, b)`, added unless a pair of the table has the masked
input (forward) or the masked output (inverse). -/
theorem xexLogUpd_cases (α : W) (log : List (W × W)) (q : TQuery (W × Fin n) W) (L r m : W)
    (hm : m = xexMask α 1 (fun _ => L) q.1) :
    (∀ p ∈ xexTabUpd log q.1.1 L, p ∈ xexLogUpd α log q L r) ∧
    (∀ p ∈ xexLogUpd α log q L r,
      p = ((trEntry q r).2.1 + m, (trEntry q r).2.2 + m) ∨ p ∈ xexTabUpd log q.1.1 L) ∧
    (((trEntry q r).2.1 + m, (trEntry q r).2.2 + m) ∈ xexLogUpd α log q L r ∨
      ∃ p ∈ xexTabUpd log q.1.1 L,
        p.1 = (trEntry q r).2.1 + m ∨ p.2 = (trEntry q r).2.2 + m) := by
  subst hm
  obtain ⟨t, d | d⟩ := q
  · simp only [xexLogUpd, trEntry, Sum.elim_inl]
    split_ifs with h
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
      exact ⟨fun p hp => hp, fun p hp => Or.inr hp,
        Or.inr ⟨_, HashThenRF.mem_of_lookup_eq_some _ _ _ hv, Or.inl rfl⟩⟩
    · grind
  · simp only [xexLogUpd, trEntry, Sum.elim_inr]
    split_ifs with h
    · grind
    · grind

/-- A recorded answer leaves the one-key state unchanged. -/
theorem xexNext_recorded (α : W) (σ : XexSt W n × List (W × W)) (q : TQuery (W × Fin n) W)
    (L r : W) (hinv : xexInv α σ) (hL : σ.1.masks.lookup q.1.1 = some L)
    (hmem : trEntry q r ∈ σ.1.tr) : xexNext α σ.1 q L r σ.1.flag = σ.1 := by
  obtain ⟨⟨log, tr, masks, fl⟩, U⟩ := σ
  obtain ⟨-, -, -, -, hlogT, hlogE, -⟩ := hinv
  simp only at hL hmem hlogT hlogE
  have hTr : xexTrUpd tr q r = tr := by
    obtain ⟨t, d | d⟩ := q
    · have hm : (d, r) ∈ trTab tr t := by
        simp only [trTab, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨_, ⟨hmem, rfl⟩, rfl⟩
      simp only [xexTrUpd]
      split_ifs with hc
      · rfl
      refine absurd (List.lookup_isSome_iff.2 ⟨_, hm, ?_⟩) hc
      simp
    · have hm : (r, d) ∈ trTab tr t := by
        simp only [trTab, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨_, ⟨hmem, rfl⟩, rfl⟩
      simp only [xexTrUpd]
      split_ifs with hc
      · rfl
      refine absurd (List.find?_isSome.2 ⟨_, hm, ?_⟩) hc
      simp
  have hMs : xexTabUpd masks q.1.1 L = masks := by
    grind [xexTabUpd]
  have hLg : xexLogUpd α log q L r = log := by
    have h1 : xexTabUpd log q.1.1 L = log := by
      simp only [xexTabUpd]
      split_ifs with hc
      · rfl
      refine absurd (List.lookup_isSome_iff.2 ⟨_, hlogT _ _ hL, ?_⟩) hc
      simp
    have hmq : xexMask α 1 (fun _ => L) q.1 = xexMask α 1 (xexMaskFn masks) q.1 := by
      simp only [xexMask, xexMaskFn, hL, Option.getD_some]
    have h2 := hlogE _ hmem
    rw [trEntry_fst, ← hmq] at h2
    obtain ⟨t, d | d⟩ := q
    · simp only [xexLogUpd, h1]
      split_ifs with hc
      · rfl
      refine absurd (List.lookup_isSome_iff.2 ⟨_, h2, ?_⟩) hc
      simp [trEntry]
    · simp only [xexLogUpd, h1]
      split_ifs with hc
      · rfl
      refine absurd (List.find?_isSome.2 ⟨_, h2, ?_⟩) hc
      simp [trEntry]
  simp only [xexNext, hTr, hMs, hLg]

/-- A fresh answer of the ideal side keeps the invariant `xexInv`, or the transcript after it has
a bad relation. -/
theorem xexInv_fresh (α : W) (σ : XexSt W n × List (W × W)) (q : TQuery (W × Fin n) W)
    (L r : W) (U : List (W × W)) (b : Bool) (hinv : xexInv α σ)
    (hU : (σ.2.lookup q.1.1 = some L ∧ U = σ.2) ∨
      (σ.2.lookup q.1.1 = none ∧ U = (q.1.1, L) :: σ.2))
    (htr : xexTrUpd σ.1.tr q r = trEntry q r :: σ.1.tr)
    (hfresh : ∀ e ∈ σ.1.tr, e.1 = q.1 →
      e.2.1 ≠ (trEntry q r).2.1 ∧ e.2.2 ≠ (trEntry q r).2.2) :
    xexCollF α (xexMaskFn (xexTabUpd σ.1.masks q.1.1 L)) (trEntry q r :: σ.1.tr) ∨
      xexInv α (xexNext α σ.1 q L r b, U) := by
  obtain ⟨⟨log, tr, masks, fl⟩, V⟩ := σ
  obtain ⟨hm, hsome, hex, hpw, hlogT, hlogE, hlogP⟩ := hinv
  simp only at hm hsome hex hpw hlogT hlogE hlogP hU htr hfresh ⊢
  subst hm
  obtain ⟨t, d⟩ := q
  have heT : (trEntry (t, d) r).1 = t := trEntry_fst _ r
  set e := trEntry (t, d) r with he
  set M' := xexMaskFn (xexTabUpd masks t.1 L) with hM'
  set m' := xexMask α 1 M' t with hm'
  have hUeq : xexTabUpd masks t.1 L = U := by
    rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [xexTabUpd, h1, h2]
    · simp [xexTabUpd, h1, h2]
  have hlkT : (xexTabUpd masks t.1 L).lookup t.1 = some L := by
    rcases hU with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [xexTabUpd, h1]
  have hlkO : ∀ T', (masks.lookup T').isSome = true →
      (xexTabUpd masks t.1 L).lookup T' = masks.lookup T' :=
    fun T' h => xexTabUpd_lookup_of_isSome _ _ _ _ h
  have hagree : ∀ e0 ∈ tr, M' e0.1.1 = xexMaskFn masks e0.1.1 := by
    intro e0 he0
    simp only [hM', xexMaskFn, hlkO _ (hsome e0 he0)]
  have hmask0 : ∀ e0 ∈ tr, xexMask α 1 M' e0.1 = xexMask α 1 (xexMaskFn masks) e0.1 := by
    intro e0 he0
    simp only [xexMask, hagree e0 he0]
  have hmaskq : xexMask α 1 (fun _ => L) t = m' := by
    simp only [hm', xexMask, hM', xexMaskFn, hlkT, Option.getD_some]
  have hcoll : ∀ e1 ∈ e :: tr, ∀ e2 ∈ e :: tr, xexRel α M' e1 e2 →
      xexCollF α M' (e :: tr) := fun e1 h1 e2 h2 h => ⟨e1, h1, e2, h2, h⟩
  have hold : ∀ p ∈ log, (∃ e0 ∈ tr, e0.1.1 = p.1 ∧ M' e0.1.1 = p.2) ∨
      ∃ e0 ∈ tr, p = (e0.2.1 + xexMask α 1 M' e0.1, e0.2.2 + xexMask α 1 M' e0.1) := by
    intro p hp
    rcases hlogP p hp with h | ⟨e0, he0, rfl⟩
    · obtain ⟨e0, he0, hT0⟩ := hex p.1 (by simp [h])
      refine Or.inl ⟨e0, he0, hT0, ?_⟩
      rw [hagree e0 he0, hT0]
      simp [xexMaskFn, h]
    · exact Or.inr ⟨e0, he0, by rw [hmask0 e0 he0]⟩
  have hlog1 : ∀ p ∈ xexTabUpd log t.1 L, p = (t.1, L) ∨ p ∈ log := by
    grind [xexTabUpd]
  have hlog1s : ∀ p ∈ log, p ∈ xexTabUpd log t.1 L := by
    grind [xexTabUpd]
  have hee : e ∈ e :: tr := List.mem_cons_self ..
  have hTL : (t.1, L) ∈ xexTabUpd log t.1 L ∨ xexCollF α M' (e :: tr) := by
    rcases hU with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (hlog1s _ (hlogT _ _ h1))
    · by_cases hs : (log.lookup t.1).isSome = true
      · obtain ⟨p, hp, hpT⟩ := List.lookup_isSome_iff.1 hs
        have hpT' : p.1 = t.1 := (by simpa using hpT : t.1 = p.1).symm
        right
        rcases hold p hp with ⟨e0, he0, h0, -⟩ | ⟨e0, he0, rfl⟩
        · exfalso
          have := hsome e0 he0
          rw [h0, hpT', h1] at this
          simp at this
        · exact hcoll e hee e0 (List.mem_cons_of_mem _ he0)
            (Or.inr (Or.inl (by rw [heT]; exact hpT'.symm)))
      · left
        simp [xexTabUpd, hs]
  have hhit1 : ∀ p ∈ xexTabUpd log t.1 L, p.1 = e.2.1 + m' → xexCollF α M' (e :: tr) := by
    intro p hp hp1
    rcases hlog1 p hp with rfl | hp'
    · exact hcoll e hee e hee (Or.inr (Or.inl (by rw [heT]; exact hp1)))
    · rcases hold p hp' with ⟨e0, he0, h0, -⟩ | ⟨e0, he0, rfl⟩
      · exact hcoll e0 (List.mem_cons_of_mem _ he0) e hee
          (Or.inr (Or.inl (by rw [h0, hp1, heT])))
      · by_cases ht : e0.1 = t
        · exfalso
          apply (hfresh e0 he0 ht).1
          simp only at hp1
          rw [ht] at hp1
          exact add_right_cancel hp1
        · exact hcoll e hee e0 (List.mem_cons_of_mem _ he0)
            (Or.inl ⟨by rw [heT]; exact Ne.symm ht, Or.inl (by rw [heT]; exact hp1.symm)⟩)
  have hM'T : M' t.1 = L := by simp [hM', xexMaskFn, hlkT]
  have hhit2 : ∀ p ∈ xexTabUpd log t.1 L, p.2 = e.2.2 + m' → xexCollF α M' (e :: tr) := by
    intro p hp hp2
    rcases hlog1 p hp with rfl | hp'
    · exact hcoll e hee e hee (Or.inr (Or.inr (Or.inl (by rw [heT, hM'T]; exact hp2))))
    · rcases hold p hp' with ⟨e0, he0, -, h0⟩ | ⟨e0, he0, rfl⟩
      · exact hcoll e0 (List.mem_cons_of_mem _ he0) e hee
          (Or.inr (Or.inr (Or.inl (by rw [h0, hp2, heT]))))
      · by_cases ht : e0.1 = t
        · exfalso
          apply (hfresh e0 he0 ht).2
          simp only at hp2
          rw [ht] at hp2
          exact add_right_cancel hp2
        · exact hcoll e hee e0 (List.mem_cons_of_mem _ he0)
            (Or.inl ⟨by rw [heT]; exact Ne.symm ht, Or.inr (by rw [heT]; exact hp2.symm)⟩)
  obtain ⟨hl1, hl2, hl3⟩ := xexLogUpd_cases α log (t, d) L r m' hmaskq.symm
  by_cases hC : xexCollF α M' (e :: tr)
  · exact Or.inl hC
  right
  have hPmem : (e.2.1 + m', e.2.2 + m') ∈ xexLogUpd α log (t, d) L r := by
    rcases hl3 with h | ⟨p, hp, h | h⟩
    · exact h
    · exact absurd (hhit1 p hp h) hC
    · exact absurd (hhit2 p hp h) hC
  have hTLmem := hTL.resolve_right hC
  simp only [xexInv, xexNext, htr]
  refine ⟨hUeq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 he1
    rcases List.mem_cons.1 he1 with rfl | he1
    · rw [heT, hlkT]
      rfl
    · rw [xexTabUpd_isSome_iff]
      exact Or.inl (hsome e1 he1)
  · intro T' hT'
    rcases (xexTabUpd_isSome_iff _ _ _ _).1 hT' with h | h
    · obtain ⟨e0, he0, rfl⟩ := hex T' h
      exact ⟨e0, List.mem_cons_of_mem _ he0, rfl⟩
    · exact ⟨e, hee, by rw [heT, h]⟩
  · refine List.Pairwise.cons (fun e0 he0 h0 => ?_) hpw
    have := hfresh e0 he0 (by rw [← h0, heT])
    exact iff_of_false (Ne.symm this.1) (Ne.symm this.2)
  · intro T' L' h
    by_cases hT : T' = t.1
    · subst hT
      rw [hlkT] at h
      cases h
      exact hl1 _ hTLmem
    · have hs : (List.lookup T' masks).isSome = true := by
        have := (xexTabUpd_isSome_iff masks t.1 L T').1 (by rw [h]; rfl)
        exact this.resolve_right hT
      rw [hlkO _ hs] at h
      exact hl1 _ (hlog1s _ (hlogT _ _ h))
  · intro e1 he1
    rcases List.mem_cons.1 he1 with rfl | he1
    · rw [heT]
      exact hPmem
    · rw [hmask0 e1 he1]
      exact hl1 _ (hlog1s _ (hlogE e1 he1))
  · intro p hp
    rcases hl2 p hp with rfl | hp
    · exact Or.inr ⟨e, hee, by rw [heT]⟩
    · rcases hlog1 p hp with rfl | hp
      · exact Or.inl hlkT
      · rcases hlogP p hp with h | ⟨e0, he0, rfl⟩
        · exact Or.inl (by rw [hlkO _ (by rw [h]; rfl), h])
        · exact Or.inr ⟨e0, List.mem_cons_of_mem _ he0, by rw [hmask0 e0 he0]⟩

/-- A step of the simulated ideal side from a state with the invariant `xexInv` reaches a state with
the resampling flag, with a bad relation, or with the invariant. -/
theorem xexIdeal_step_inv (α : W) (σ : XexSt W n × List (W × W)) (q : TQuery (W × Fin n) W)
    {x : W × (XexSt W n × List (W × W))} (hinv : xexInv α σ)
    (hx : x ∈ (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle σ q).support) :
    (x.2.1.flag = true ∨ xexCollF α (xexMaskFn x.2.1.masks) x.2.1.tr) ∨ xexInv α x.2 := by
  obtain ⟨Lt, hLt, z, hz, rfl⟩ := xexIdeal_step_support α σ q hx
  have htr := trIdealOracle_tr_eq _ q hz
  cases hf : z.2.2 with
  | true => exact Or.inl (Or.inl (by simp [xexNext]))
  | false =>
    rcases trIdealOracle_support_noflag _ q hz hf with ⟨hz2, hmem⟩ | ⟨hz2, hfr⟩
    · right
      have hT : (σ.1.masks.lookup q.1.1).isSome = true := by
        have := hinv.2.1 _ hmem
        rwa [trEntry_fst] at this
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 hT
      have hflag : σ.1.flag = false := by
        have := congrArg Prod.snd hz2
        simp only at this
        rw [← this, hf]
      rcases rfOracle_support σ.2 q.1.1 hLt with ⟨h1, h2⟩ | ⟨h1, -⟩
      · have hL1 : Lt.1 = L := by
          rw [← hinv.1, hL] at h1
          exact (Option.some_inj.1 h1).symm
        simp only
        rw [hL1, ← hflag, xexNext_recorded α σ q L z.1 hinv hL hmem, h2]
        exact hinv
      · rw [← hinv.1, hL] at h1
        exact absurd h1 (by simp)
    · have htr' : xexTrUpd σ.1.tr q z.1 = trEntry q z.1 :: σ.1.tr :=
        htr.symm.trans (congrArg Prod.fst hz2)
      rcases xexInv_fresh α σ q Lt.1 z.1 Lt.2 false hinv (rfOracle_support σ.2 q.1.1 hLt)
        htr' hfr with h | h
      · exact Or.inl (Or.inr (by simpa [xexNext, htr'] using h))
      · right
        simp only
        exact h

open Classical in
/-- The flag of `xexBad` along a run of the ideal side from the empty state is set only when
the final state has the resampling flag or a bad relation. -/
theorem run_flagWhen_xexBad_le (α : W) {β : Type} (A : OracleAdv (TQuery (W × Fin n) W) W β) :
    (OracleAdv.run (OracleAdv.flagWhen (xexBad α)
        (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle)) A ((xexSt0, []), false)).toOuterMeasure
        {y | y.2.2 = true} ≤
      (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
        (xexSt0, [])).toOuterMeasure
        {y | y.2.1.flag = true ∨ xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} := by
  have hinv := OracleAdv.run_support_inv (OracleAdv.flagWhen (xexBad α)
      (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle))
    (fun st => xexB st.1 ∧
      (xexInv α st.1 ∨ (st.1.1.flag = true ∨ xexCollF α (xexMaskFn st.1.1.masks) st.1.1.tr)) ∧
      (st.2 = true → st.1.1.flag = true ∨ xexCollF α (xexMaskFn st.1.1.masks) st.1.1.tr))
    (fun st d x hst hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hB, hI, hF⟩ := hst
      obtain ⟨hB', hfl, hco⟩ := xexIdeal_step_B α st.1 d hB hy
      have hstep : xexInv α st.1 → (y.2.1.flag = true ∨
          xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr) ∨ xexInv α y.2 :=
        fun h => xexIdeal_step_inv α st.1 d h hy
      refine ⟨hB', ?_, ?_⟩
      · grind
      · simp only [xexBad, Bool.or_eq_true]
        grind)
    A ((xexSt0, []), false) (by simp [xexB, xexInv, xexSt0])
  rw [← OracleAdv.run_flagWhen_map (xexBad α) _ A (xexSt0, []) false,
    PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro y ⟨h, hy⟩
  exact (hinv y hy).2.2 h

/-- The ideal side sets the resampling flag with probability at most `q (q - 1) / |W|`. -/
theorem run_xexIdeal_flag_le (α : W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
        (xexSt0, [])).toOuterMeasure {y | y.2.1.flag = true} ≤
      ((q * (q - 1) : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  have h1 : (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
      (xexSt0, [])).map (Prod.map id fun σ => (σ.1.tr, σ.1.flag)) =
      OracleAdv.run trIdealOracle A ([], false) :=
    OracleAdv.run_map_state _ trIdealOracle (fun σ => (σ.1.tr, σ.1.flag))
      (xexIdeal_map α rfOracle) A (xexSt0, [])
  have hflag : (OracleAdv.run trIdealOracle A
      (([] : List (TEntry (W × Fin n) W)), false)).toOuterMeasure {y | y.2.2 = true} ≤
      ((q * (q - 1) : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
    refine (OracleAdv.run_flag_le_sum_of_inv trIdealOracle (fun _ => True) List.length 1
      (fun L => (L : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹) (fun _ _ hab => by dsimp only; gcongr)
      (fun t d _ => trIdealOracle_flag_le t d) (fun t d _ x hx _ => ⟨trivial, ?_⟩)
      A q hA [] trivial).trans ?_
    · rcases mem_support_trIdealOracle _ d hx with ⟨h1, -⟩ | ⟨h1, -⟩
      · simp [h1]
      · simp [h1]
    · simp only [List.length_nil, zero_add, mul_one, ← Finset.sum_mul]
      rw [← Nat.cast_sum, Finset.sum_range_id]
      gcongr
      exact_mod_cast Nat.div_le_self _ _
  calc _ = ((OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
        (xexSt0, [])).map (Prod.map id fun σ => (σ.1.tr, σ.1.flag))).toOuterMeasure
          {y | y.2.2 = true} := (PMF.toOuterMeasure_map_apply _ _ _).symm
    _ = _ := by rw [h1]
    _ ≤ _ := hflag

/-- Against a uniform function of tweak values, a transcript of at most `q` entries has a bad
relation with probability at most `5 q² / |W|`. -/
theorem xexCollF_le [CharP W 2] (α : W) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + 1))
    (hα1 : ∀ i : Fin n, α ^ ((i : ℕ) + 1) ≠ 1) (tr : List (TEntry (W × Fin n) W)) (q : ℕ)
    (hq : tr.length ≤ q) :
    (PMF.uniformFintype (W → W)).toOuterMeasure {f | xexCollF α f tr} ≤
      ((5 * q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  classical
  have hlin : ∀ u a : W, u ≠ 0 →
      (PMF.uniformFintype W).toOuterMeasure {c | u * c = a} ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
    intro u a hu
    have hs : {c | u * c = a} = {a / u} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [eq_div_iff hu, mul_comm]
    rw [hs, PMF.toOuterMeasure_apply_singleton, PMF.uniformFintype_apply]
  have hpair : ∀ e e' : TEntry (W × Fin n) W,
      (PMF.uniformFintype (W → W)).toOuterMeasure {f | xexRel α f e e'} ≤
        5 * (Fintype.card W : ℝ≥0∞)⁻¹ := by
    intro e e'
    have h1 : (PMF.uniformFintype (W → W)).toOuterMeasure
        {f | crossPair (xexMask α 1 f) e e'} ≤ 2 * (Fintype.card W : ℝ≥0∞)⁻¹ := by
      calc _ ≤ (PMF.uniformFintype (W → W)).toOuterMeasure
            {f | trColl (xexMask (n := n) α 1 f) [e, e']} := by
            refine MeasureTheory.measure_mono fun f hf => ?_
            simpa [trColl] using hf
        _ ≤ (((2 * (2 - 1) : ℕ)) : ℝ≥0∞) * (1 / (Fintype.card W : ℝ≥0∞)) :=
            trColl_le (fun f : W → W => xexMask (n := n) α 1 f)
              (xexMask_deltaUniversal α 1 hα0 hα) [e, e']
        _ = 2 * (Fintype.card W : ℝ≥0∞)⁻¹ := by simp [one_div]
    have h2 : (PMF.uniformFintype (W → W)).toOuterMeasure
        {f | e.1.1 = e'.2.1 + xexMask α 1 f e'.1} ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
      have key := uniform_fun_coord_le (C := W) e'.1.1 (fun _ => ()) (fun _ _ => rfl)
        (fun _ c => decide (α ^ ((e'.1.2 : ℕ) + 1) * c = e.1.1 - e'.2.1))
        (ε := (Fintype.card W : ℝ≥0∞)⁻¹)
        (fun _ => by simpa only [decide_eq_true_eq] using hlin _ _ (pow_ne_zero _ hα0))
      refine le_trans (MeasureTheory.measure_mono fun f hf => ?_) key
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, xexMask] at hf ⊢
      linear_combination (-1 : W) * hf
    have h3 : (PMF.uniformFintype (W → W)).toOuterMeasure
        {f | f e.1.1 = e'.2.2 + xexMask α 1 f e'.1} ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
      by_cases hT : e.1.1 = e'.1.1
      · have hb : 1 - α ^ ((e'.1.2 : ℕ) + 1) ≠ 0 := sub_ne_zero.2 (hα1 e'.1.2).symm
        have key := uniform_fun_coord_le (C := W) e'.1.1 (fun _ => ()) (fun _ _ => rfl)
          (fun _ c => decide ((1 - α ^ ((e'.1.2 : ℕ) + 1)) * c = e'.2.2))
          (ε := (Fintype.card W : ℝ≥0∞)⁻¹)
          (fun _ => by simpa only [decide_eq_true_eq] using hlin _ _ hb)
        refine le_trans (MeasureTheory.measure_mono fun f hf => ?_) key
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq, xexMask, hT] at hf ⊢
        linear_combination hf
      · have key := uniform_fun_coord_le (C := W) e.1.1 (fun g => g e'.1.1)
          (fun g x => by simp [Function.update_of_ne (Ne.symm hT)])
          (fun z c => decide (1 * c = e'.2.2 + α ^ ((e'.1.2 : ℕ) + 1) * z))
          (ε := (Fintype.card W : ℝ≥0∞)⁻¹)
          (fun z => by simpa only [decide_eq_true_eq] using hlin _ _ one_ne_zero)
        refine le_trans (MeasureTheory.measure_mono fun f hf => ?_) key
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq, xexMask] at hf ⊢
        rw [one_mul]
        exact hf
    have h4 : (PMF.uniformFintype (W → W)).toOuterMeasure
        {f | e.1.1 ≠ e'.1.1 ∧ f e.1.1 = f e'.1.1} ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
      by_cases hT : e.1.1 = e'.1.1
      · have : {f : W → W | e.1.1 ≠ e'.1.1 ∧ f e.1.1 = f e'.1.1} = ∅ := by
          ext f
          simp [hT]
        simp [this]
      · have key := uniform_fun_coord_le (C := W) e.1.1 (fun g => g e'.1.1)
          (fun g x => by simp [Function.update_of_ne (Ne.symm hT)])
          (fun z c => decide (1 * c = z)) (ε := (Fintype.card W : ℝ≥0∞)⁻¹)
          (fun z => by simpa only [decide_eq_true_eq] using hlin _ _ one_ne_zero)
        refine le_trans (MeasureTheory.measure_mono fun f hf => ?_) key
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hf ⊢
        rw [one_mul]
        exact hf.2
    have hu : {f : W → W | xexRel α f e e'} = {f | crossPair (xexMask (n := n) α 1 f) e e'} ∪
        ({f | e.1.1 = e'.2.1 + xexMask α 1 f e'.1} ∪
          ({f | f e.1.1 = e'.2.2 + xexMask α 1 f e'.1} ∪
            {f | e.1.1 ≠ e'.1.1 ∧ f e.1.1 = f e'.1.1})) := rfl
    rw [hu]
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    refine (add_le_add h1 ((MeasureTheory.measure_union_le _ _).trans (add_le_add h2
      ((MeasureTheory.measure_union_le _ _).trans (add_le_add h3 h4))))).trans (le_of_eq ?_)
    ring
  have hunion : {f : W → W | xexCollF α f tr} ⊆
      ⋃ p ∈ (tr ×ˢ tr).toFinset, {f | xexRel α f p.1 p.2} := by
    rintro f ⟨e, he, e', he', hr⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨(e, e'), by simp [he, he'], hr⟩
  calc _ ≤ (PMF.uniformFintype (W → W)).toOuterMeasure
        (⋃ p ∈ (tr ×ˢ tr).toFinset, {f | xexRel α f p.1 p.2}) := MeasureTheory.measure_mono hunion
    _ ≤ ∑ p ∈ (tr ×ˢ tr).toFinset, (PMF.uniformFintype (W → W)).toOuterMeasure
        {f | xexRel α f p.1 p.2} := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ (tr ×ˢ tr).toFinset, 5 * (Fintype.card W : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun p _ => hpair p.1 p.2
    _ = ((tr ×ˢ tr).toFinset.card : ℝ≥0∞) * (5 * (Fintype.card W : ℝ≥0∞)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have hc : (tr ×ˢ tr).toFinset.card ≤ q ^ 2 := by
          refine (List.toFinset_card_le _).trans ?_
          rw [List.length_product, sq]
          exact Nat.mul_le_mul hq hq
        calc _ ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) * (5 * (Fintype.card W : ℝ≥0∞)⁻¹) := by
              gcongr
          _ = _ := by push_cast; ring

/-- Against a fixed function `f` of tweak values: the table of tweak values is `f`, and the
entries have tweak values. -/
def xexKeyInv (f : W → W) (σ : XexSt W n × Unit) : Prop :=
  (∀ p ∈ σ.1.masks, p.2 = f p.1) ∧ ∀ e ∈ σ.1.tr, (σ.1.masks.lookup e.1.1).isSome = true

/-- A step of the ideal side against a fixed function of tweak values. -/
theorem xexIdeal_keyed_step_support (α : W) (f : W → W) (σ : XexSt W n × Unit)
    (q : TQuery (W × Fin n) W) {x : W × (XexSt W n × Unit)}
    (hx : x ∈ (OracleAdv.simOracle (xexIdealImpl1 α)
      (keyedOracle (fun f p => f p) f) σ q).support) :
    ∃ z ∈ (trIdealOracle (σ.1.tr, σ.1.flag) q).support,
      x = (z.1, xexNext α σ.1 q (f q.1.1) z.1 z.2.2, ()) := by
  simp only [OracleAdv.simOracle, xexIdealImpl1, OracleAdv.run_query, OracleAdv.run_rand,
    OracleAdv.run_ret, keyedOracle, PMF.pure_bind, PMF.support_map, Set.mem_image,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
  exact ⟨z, hz, rfl⟩

/-- Against a fixed function of tweak values, every reachable state satisfies `xexKeyInv`. -/
theorem run_keyed_xexKeyInv (α : W) (f : W → W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) :
    ∀ y ∈ (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α)
      (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).support, xexKeyInv f y.2 := by
  refine OracleAdv.run_support_inv _ (xexKeyInv f) (fun σ q x hσ hx => ?_) A _
    ⟨by simp [xexSt0], by simp [xexSt0]⟩
  obtain ⟨z, -, rfl⟩ := xexIdeal_keyed_step_support α f σ q hx
  refine ⟨fun p hp => ?_, fun e he => ?_⟩
  · simp only [xexNext, xexTabUpd] at hp
    split_ifs at hp
    · exact hσ.1 p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hσ.1 p hp
  · simp only [xexNext]
    rw [xexTabUpd_isSome_iff]
    rcases xexTrUpd_mem _ q _ he with h | h
    · exact Or.inl (hσ.2 e h)
    · exact Or.inr (congrArg Prod.fst h)

/-- The ideal side ends with a bad relation with probability at most `5 q² / |W|`. -/
theorem run_xexIdeal_coll_le [CharP W 2] (α : W) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + 1))
    (hα1 : ∀ i : Fin n, α ^ ((i : ℕ) + 1) ≠ 1)
    (A : OracleAdv (TQuery (W × Fin n) W) W Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
        (xexSt0, [])).toOuterMeasure {y | xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} ≤
      ((5 * q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  classical
  set Q := OracleAdv.run trIdealOracle A (([] : List (TEntry (W × Fin n) W)), false) with hQ
  have hQf : ∀ f : W → W, (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α)
      (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).map
        (Prod.map id fun σ => (σ.1.tr, σ.1.flag)) = Q := fun f =>
    OracleAdv.run_map_state _ trIdealOracle _ (xexIdeal_map α _) A (xexSt0, ())
  have hper : ∀ f : W → W, (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α)
      (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).toOuterMeasure
        {y | xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} ≤
      Q.toOuterMeasure {z | xexCollF α f z.2.1} := by
    intro f
    calc _ ≤ (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α)
          (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).toOuterMeasure
            {y | xexCollF α f y.2.1.tr} := by
          refine PMF.toOuterMeasure_mono _ fun y hy => ?_
          have hinv := run_keyed_xexKeyInv α f A y hy.2
          refine (xexCollF_congr α fun e he => ?_).1 hy.1
          obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 (hinv.2 e he)
          have := hinv.1 _ (HashThenRF.mem_of_lookup_eq_some _ _ _ hL)
          simpa [xexMaskFn, hL] using this
      _ = ((OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α)
          (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).map
            (Prod.map id fun σ => (σ.1.tr, σ.1.flag))).toOuterMeasure
            {z | xexCollF α f z.2.1} := by
          rw [PMF.toOuterMeasure_map_apply]
          rfl
      _ = _ := by rw [hQf]
  have hswap : ∑' f : W → W, PMF.uniformFintype (W → W) f *
        Q.toOuterMeasure {z | xexCollF α f z.2.1} =
      ∑' z, Q z * (PMF.uniformFintype (W → W)).toOuterMeasure {f | xexCollF α f z.2.1} := by
    simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun y => tsum_congr fun f => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hlazy : (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
        (xexSt0, [])).toOuterMeasure {y | xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} ≤
      ∑' f : W → W, PMF.uniformFintype (W → W) f * (OracleAdv.run (OracleAdv.simOracle
        (xexIdealImpl1 α) (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).toOuterMeasure
          {y | xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} := by
    refine le_of_eq ?_
    have hJ := OracleAdv.uniform_bind_run_simOracle_keyed_joint (xexIdealImpl1 α) A xexSt0
    calc _ = ((OracleAdv.run (OracleAdv.simOracle (xexIdealImpl1 α) rfOracle) A
          (xexSt0, [])).map fun x => (x.1, x.2.1)).toOuterMeasure
            {z | xexCollF α (xexMaskFn z.2.masks) z.2.tr} :=
          (PMF.toOuterMeasure_map_apply _ _ _).symm
      _ = ((PMF.uniformFintype (W → W)).bind fun f => (OracleAdv.run (OracleAdv.simOracle
          (xexIdealImpl1 α) (keyedOracle (fun f p => f p) f)) A (xexSt0, ())).map
            fun x => (x.1, x.2.1)).toOuterMeasure
            {z | xexCollF α (xexMaskFn z.2.masks) z.2.tr} := by rw [hJ]
      _ = _ := by
          rw [PMF.toOuterMeasure_bind_apply]
          simp only [PMF.toOuterMeasure_map_apply]
          rfl
  calc _ ≤ _ := hlazy
    _ ≤ ∑' f : W → W, PMF.uniformFintype (W → W) f *
        Q.toOuterMeasure {z | xexCollF α f z.2.1} := by
      refine tsum_le_tsum fun f => ?_
      gcongr
      exact hper f
    _ = _ := hswap
    _ ≤ ∑' z, Q z * (((5 * q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹) := by
      refine tsum_le_tsum fun z => ?_
      by_cases hz : Q z = 0
      · simp [hz]
      have hl : z.2.1.length ≤ q := by
        have := run_trIdealOracle_length_le A q hA ([], false) z ((PMF.mem_support_iff _ _).mpr hz)
        simpa using this
      gcongr
      exact xexCollF_le α hα0 hα hα1 z.2.1 q hl
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The statistical hop of XEX with one key (Rogaway 2004, Theorem 8), in characteristic two,
for `α ≠ 0` whose powers `α ^ (i + 1)` at the indices used are distinct and differ from `1`. -/
theorem xex_ideal_le [CharP W 2] (α : W) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + 1))
    (hα1 : ∀ i : Fin n, α ^ ((i : ℕ) + 1) ≠ 1)
    (A : OracleAdv (TQuery (W × Fin n) W) W Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (SPRP_Ideal (xexRed α A)) (tsprpIdeal A) ≤
      ((19 * q ^ 2 : ℕ) : ℝ≥0∞) / (2 * Fintype.card W) := by
  classical
  set OR := xexRealOracle (n := n) α
  set OI := OracleAdv.simOracle (xexIdealImpl1 (n := n) α) rfOracle
  have hR : SPRP_Ideal (xexRed α A) =
      liftPMF ((OracleAdv.run OR A (xexSt0, [])).map Prod.fst) := by
    unfold SPRP_Ideal xexRed
    congr 1
    rw [OracleAdv.run_simulate_fst]
    have h1 := OracleAdv.run_map_state OR (OracleAdv.simOracle (xexImpl α) sprpOracle)
      (fun σ => ((), σ.1.log)) (xexRealOracle_map α) A (xexSt0, [])
    refine (congrArg (PMF.map Prod.fst) h1).symm.trans ?_
    rw [PMF.map_comp]
    rfl
  have hI : tsprpIdeal A = liftPMF ((OracleAdv.run OI A (xexSt0, [])).map Prod.fst) := by
    have h1 : (OracleAdv.run OI A (xexSt0, [])).map (Prod.map id fun σ => (σ.1.tr, σ.1.flag)) =
        OracleAdv.run trIdealOracle A ([], false) :=
      OracleAdv.run_map_state OI trIdealOracle (fun σ => (σ.1.tr, σ.1.flag))
        (xexIdeal_map α rfOracle) A (xexSt0, [])
    have h2 := OracleAdv.run_map_state trIdealOracle tsprpOracle (fun s => trTab s.1)
      trIdealOracle_map A (([] : List (TEntry (W × Fin n) W)), false)
    have h3 : trTab ([] : List (TEntry (W × Fin n) W)) = fun _ => [] := by
      funext t
      rfl
    rw [h3] at h2
    unfold tsprpIdeal
    rw [← h2, PMF.map_comp, ← h1, PMF.map_comp]
    rfl
  have hgap : absDiff (((OracleAdv.run OR A (xexSt0, [])).map Prod.fst) true)
      (((OracleAdv.run OI A (xexSt0, [])).map Prod.fst) true) ≤
      (OracleAdv.run OI A (xexSt0, [])).toOuterMeasure
        {y | y.2.1.flag = true ∨ xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} := by
    rw [map_fst_apply_true, map_fst_apply_true]
    exact (OracleAdv.run_gap_le_flagWhen (xexBad α) _ _ (xexRealOracle_agree α) A
      (xexSt0, []) {true}).trans (run_flagWhen_xexBad_le α A)
  have hsum : (OracleAdv.run OI A (xexSt0, [])).toOuterMeasure
        {y | y.2.1.flag = true ∨ xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} ≤
      ((19 * q ^ 2 : ℕ) : ℝ≥0∞) / (2 * Fintype.card W) := by
    have hu : {y : Bool × XexSt W n × List (W × W) |
          y.2.1.flag = true ∨ xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} =
        {y | y.2.1.flag = true} ∪ {y | xexCollF α (xexMaskFn y.2.1.masks) y.2.1.tr} := rfl
    rw [hu]
    refine (MeasureTheory.measure_union_le _ _).trans ((add_le_add
      (run_xexIdeal_flag_le α A q hA) (run_xexIdeal_coll_le α hα0 hα hα1 A q hA)).trans ?_)
    rw [← add_mul, ← Nat.cast_add, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm,
      mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc]
    gcongr
    rw [← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    have h := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    have hn : (q * (q - 1) + 5 * q ^ 2) * 2 ≤ 19 * q ^ 2 := by
      rw [sq]
      nlinarith [h]
    exact_mod_cast hn
  have hp : ∀ P : PMF Bool, prTrue (liftPMF P) Heap.empty = P true := by
    intro P
    conv_lhs => rw [← PMF.map_id P]
    rw [prTrue_liftPMF_map, ← PMF.toOuterMeasure_apply_singleton]
    rfl
  rw [hR, hI]
  change absDiff (prTrue (liftPMF _) Heap.empty) (prTrue (liftPMF _) Heap.empty) ≤ _
  rw [hp, hp]
  exact hgap.trans hsum

/-- **XEX with one key is a tweakable strong PRP.** For every adversary `A` with at most `q`
queries, the advantage is at most the strong PRP advantage of `xexRed` plus
`19 q² / 2 / |W|`. -/
theorem xex_tsprp_bound [CharP W 2] (α : W) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + 1))
    (hα1 : ∀ i : Fin n, α ^ ((i : ℕ) + 1) ≠ 1) (E D : K → W → W)
    (A : OracleAdv (TQuery (W × Fin n) W) W Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    TSPRP_Advantage (xexFn α E D) A ≤
      SPRP_q_Advantage E D (xexRed α A) + ((19 * q ^ 2 : ℕ) : ℝ≥0∞) / (2 * Fintype.card W) := by
  unfold TSPRP_Advantage SPRP_q_Advantage
  rw [← xex_real_eq α E D A]
  exact (advantage_triangle _ _ _).trans (add_le_add le_rfl (xex_ideal_le α hα0 hα hα1 A q hA))

end CatCrypt.Crypto.Constructions.XEX
