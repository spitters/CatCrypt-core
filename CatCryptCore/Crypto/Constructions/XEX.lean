/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.PRP
public import CatCryptCore.Crypto.HashThenRF
public import CatCryptCore.Crypto.LubyRackoff.Basic
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.StdCosts
import CatCryptCore.Crypto.OracleFlagCount
import CatCryptCore.Tactics.DeriveTimed

/-!
# XEX and XTS: tweakable strong pseudorandom permutations from a block cipher

The tweakable block cipher `E~(t, x) = E (x + Δ t) - Δ t` of Liskov–Rivest–Wagner over a mask
`Δ`, its instance XEX with the mask `Δ (T, i) = α ^ i * E (T)` of Rogaway, with two keys (the
form of XTS-AES, IEEE 1619) and with one key, and the bounds of their tweakable strong PRP
advantages. The block type `W` is a finite field and `α` an element whose powers of the
indices used are distinct; in a field of characteristic two the addition and the subtraction
are XOR. A data unit of XTS is `n` whole blocks; ciphertext stealing is outside this file.

## Main definitions

* `tsprpOracle`, `tsprpIdeal`, `TSPRP_Advantage` — the tweakable strong PRP game: a lazily
  sampled random permutation and its inverse for every tweak
* `SPRP_q_Advantage` — the strong PRP advantage of a cipher with any key type
* `lrwFn`, `lrwKeyed`, `lrwRed` — the masked cipher, its keyed form and its reduction
* `xexMask`, `xex2Fn`, `xexFn` — the XEX mask and the ciphers with two keys and with one key
* `xex2PrpRed`, `xex2SprpRed`, `xexRed` — the reductions of XEX
* `xtsFn`, `xtsRed` — XTS over data units of `n` whole blocks and its reduction to the blocks

## Main results

* `lrw_tsprp_bound` — for a mask family that is `ε`-almost Δ-universal and every adversary
  with at most `q` queries, the tweakable strong PRP advantage of the masked cipher is at most
  the strong PRP advantage of `lrwRed` plus `q (q - 1) (ε + 1 / |W|)`
* `xex2_tsprp_bound` — XEX with two keys: the PRP advantage of `xex2PrpRed`, the strong PRP
  advantage of `xex2SprpRed` and `5 q (q - 1) / 2 / |W|`
* `xts_bound` — XTS over data units of `n` blocks, with `n q` in place of `q`
* `xex_real_eq`, `isQueryBound_xexRed` — XEX with one key: its real game is the real strong
  PRP game of `xexRed`, which asks `2 q` queries

## References

* Liskov, Rivest, Wagner, *Tweakable block ciphers*, CRYPTO 2002, Theorem 2
* Rogaway, *Efficient instantiations of tweakable blockciphers and refinements to modes OCB
  and PMAC*, ASIACRYPT 2004, Theorem 8
* IEEE Std 1619-2018, *Cryptographic protection of data on block-oriented storage devices*
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.XEX

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.HashThenRF CatCrypt.Crypto.LubyRackoff
open scoped ENNReal

variable {K Kh Tw W : Type} [Fintype K] [Nonempty K] [Fintype Kh] [Nonempty Kh]
  [DecidableEq Tw] [SampleableType W]

/-! ## The tweakable strong PRP game -/

/-- A query of the tweakable strong PRP game: a tweak with a forward block (`.inl`) or an
inverse block (`.inr`). -/
abbrev TQuery (Tw W : Type) := Tw × (W ⊕ W)

/-- The ideal tweakable cipher: for every tweak a lazily sampled random permutation with its
inverse (`sprpOracle`), the tables indexed by the tweak. -/
noncomputable def tsprpOracle (s : Tw → List (W × W)) (q : TQuery Tw W) :
    PMF (W × (Tw → List (W × W))) :=
  (sprpOracle (s q.1) q.2).map fun r => (r.1, Function.update s q.1 r.2)

/-- The ideal tweakable strong PRP game. -/
noncomputable def tsprpIdeal (A : OracleAdv (TQuery Tw W) W Bool) : SPComp Bool :=
  liftPMF ((OracleAdv.run tsprpOracle A fun _ => []).map Prod.fst)

/-- The tweakable strong PRP advantage of `A` against the keyed two-sided tweakable function
`TF`. -/
noncomputable def TSPRP_Advantage (TF : K → TQuery Tw W → W)
    (A : OracleAdv (TQuery Tw W) W Bool) : ℝ≥0∞ :=
  Advantage (realGame TF A) (tsprpIdeal A)

/-- The two-sided function of a cipher `E` with the inverse `D`. -/
def sprpFn (E D : K → W → W) (k : K) : W ⊕ W → W := Sum.elim (E k) (D k)

/-- The strong PRP advantage of `A` against the cipher `E` with the inverse `D`, for any key
type. -/
noncomputable def SPRP_q_Advantage (E D : K → W → W) (A : OracleAdv (W ⊕ W) W Bool) : ℝ≥0∞ :=
  Advantage (realGame (sprpFn E D) A) (SPRP_Ideal A)

/-! ## The masked cipher of Liskov, Rivest and Wagner -/

section LRW

variable [AddCommGroup W]

/-- The masked two-sided function: the block plus the mask of the tweak goes through `P` in
the direction of the query, and the mask is subtracted from the result. -/
def lrwFn (m : Tw → W) (P : W ⊕ W → W) (q : TQuery Tw W) : W :=
  P (q.2.map (· + m q.1) (· + m q.1)) - m q.1

/-- The masked cipher with the key of the mask family `h` and the key of the cipher. -/
def lrwKeyed (h : Kh → Tw → W) (E D : K → W → W) (k : Kh × K) : TQuery Tw W → W :=
  lrwFn (h k.1) (sprpFn E D k.2)

/-- The answer of `lrwRed` to a query: one oracle query at the masked block. -/
def lrwImpl (m : Tw → W) (_ : Unit) (q : TQuery Tw W) : OracleAdv (W ⊕ W) W (W × Unit) :=
  .query (q.2.map (· + m q.1) (· + m q.1)) fun y => .ret (y - m q.1, ())

/-- The reduction of the masked cipher to the strong PRP game: draws the key of the mask
family, runs `A` once and asks one oracle query for each query of `A`. -/
noncomputable def lrwRed (h : Kh → Tw → W) (A : OracleAdv (TQuery Tw W) W Bool) :
    OracleAdv (W ⊕ W) W Bool :=
  .rand (PMF.uniformFintype Kh) fun kh =>
    (OracleAdv.simulate (lrwImpl (h kh)) A ()).bind fun x => .ret x.1

omit [DecidableEq Tw] [SampleableType W] in
/-- The real game of the masked cipher is the real strong PRP game of `lrwRed`. -/
theorem lrw_real_eq (h : Kh → Tw → W) (E D : K → W → W) (A : OracleAdv (TQuery Tw W) W Bool) :
    realGame (lrwKeyed h E D) A = realGame (sprpFn E D) (lrwRed h A) := by
  unfold realGame lrwRed
  congr 1
  simp only [PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, OracleAdv.run_rand]
  simp only [PMF.map_bind, OracleAdv.run_simulate_fst, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun k => congrArg _ (funext fun kh => ?_))
  refine (map_fst_run_eq _ _ (fun _ => ()) (fun s d => ?_) A ((), ())).symm
  simp [OracleAdv.simOracle, lrwImpl, lrwKeyed, lrwFn, keyedOracle, PMF.pure_map]

/-! ### The statistical hop on transcripts -/

/-- An entry of a transcript: the tweak, the input block and the output block of one answered
query. -/
abbrev TEntry (Tw W : Type) := Tw × W × W

/-- The table of the tweak `t` in a transcript: the input and output blocks of its entries. -/
def trTab (tr : List (TEntry Tw W)) (t : Tw) : List (W × W) :=
  (tr.filter fun e => decide (e.1 = t)).map Prod.snd

/-- The table of the masked blocks of a transcript under the mask `m`. -/
def trMasked (m : Tw → W) (tr : List (TEntry Tw W)) : List (W × W) :=
  tr.map fun e => (e.2.1 + m e.1, e.2.2 + m e.1)

/-- The entry of the answer `r` to the query `q`. -/
def trEntry (q : TQuery Tw W) (r : W) : TEntry Tw W :=
  q.2.elim (fun x => (q.1, x, r)) (fun y => (q.1, r, y))

/-- Two entries with distinct tweaks whose masked inputs or masked outputs coincide. -/
def crossPair (m : Tw → W) (e e' : TEntry Tw W) : Prop :=
  e.1 ≠ e'.1 ∧ (e.2.1 + m e.1 = e'.2.1 + m e'.1 ∨ e.2.2 + m e.1 = e'.2.2 + m e'.1)

instance (m : Tw → W) (e e' : TEntry Tw W) : Decidable (crossPair m e e') := by
  unfold crossPair; infer_instance

/-- A transcript has a cross pair. -/
def trColl (m : Tw → W) (tr : List (TEntry Tw W)) : Prop :=
  ¬ tr.Pairwise fun e e' => ¬ crossPair m e e'

instance (m : Tw → W) (tr : List (TEntry Tw W)) : Decidable (trColl m tr) := by
  unfold trColl; infer_instance

/-- The masked block of the query is the masked block, in the same direction, of an entry of
another tweak. -/
def queryHit (m : Tw → W) (tr : List (TEntry Tw W)) (q : TQuery Tw W) : Prop :=
  ∃ e ∈ tr, e.1 ≠ q.1 ∧
    q.2.elim (fun x => e.2.1 + m e.1 = x + m q.1) (fun y => e.2.2 + m e.1 = y + m q.1)

instance (m : Tw → W) (tr : List (TEntry Tw W)) (q : TQuery Tw W) :
    Decidable (queryHit m tr q) := by
  unfold queryHit
  obtain ⟨t, x | y⟩ := q <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- A transition of the transcript oracles is bad when the resampling flag is set before or
after it, when the transcript has a cross pair before or after it, or when the masked block of
the query is the masked block of an entry of another tweak. -/
def lrwBad (m : Tw → W) (s : List (TEntry Tw W) × Bool) (q : TQuery Tw W)
    (x : W × (List (TEntry Tw W) × Bool)) : Prop :=
  s.2 = true ∨ trColl m s.1 ∨ queryHit m s.1 q ∨ x.2.2 = true ∨ trColl m x.2.1

instance (m : Tw → W) (s : List (TEntry Tw W) × Bool) (q : TQuery Tw W)
    (x : W × (List (TEntry Tw W) × Bool)) : Decidable (lrwBad m s q x) := by
  unfold lrwBad; infer_instance

/-- The ideal tweakable cipher on a transcript with a resampling flag: a fresh answer is a
uniform block, drawn again from the unused blocks of its tweak, with the flag set, when its
tweak has used it. -/
noncomputable def trIdealOracle (s : List (TEntry Tw W) × Bool) :
    TQuery Tw W → PMF (W × (List (TEntry Tw W) × Bool))
  | (t, .inl x) =>
    match (trTab s.1 t).lookup x with
    | some y => PMF.pure (y, s)
    | none => (PMF.uniformFintype W).bind fun y =>
      if y ∈ usedAnswers (trTab s.1 t) then
        (freshDist (usedAnswers (trTab s.1 t))).map fun y' => (y', ((t, x, y') :: s.1, true))
      else PMF.pure (y, ((t, x, y) :: s.1, s.2))
  | (t, .inr y) =>
    match (trTab s.1 t).find? (fun p => decide (p.2 = y)) with
    | some p => PMF.pure (p.1, s)
    | none => (PMF.uniformFintype W).bind fun x =>
      if x ∈ usedInputs (trTab s.1 t) then
        (freshDist (usedInputs (trTab s.1 t))).map fun x' => (x', ((t, x', y) :: s.1, true))
      else PMF.pure (x, ((t, x, y) :: s.1, s.2))

/-- The masked random permutation on a transcript with a resampling flag: the masked block
goes through one lazy permutation on the masked table; a fresh answer is a uniform block whose
masked form is drawn again, with the flag set, when the masked table has used it. -/
noncomputable def trMaskOracle (m : Tw → W) (s : List (TEntry Tw W) × Bool) :
    TQuery Tw W → PMF (W × (List (TEntry Tw W) × Bool))
  | (t, .inl x) =>
    match (trMasked m s.1).lookup (x + m t) with
    | some v => PMF.pure (v - m t, s)
    | none => (PMF.uniformFintype W).bind fun y =>
      if y + m t ∈ usedAnswers (trMasked m s.1) then
        (freshDist (usedAnswers (trMasked m s.1))).map fun v =>
          (v - m t, ((t, x, v - m t) :: s.1, true))
      else PMF.pure (y, ((t, x, y) :: s.1, s.2))
  | (t, .inr y) =>
    match (trMasked m s.1).find? (fun p => decide (p.2 = y + m t)) with
    | some p => PMF.pure (p.1 - m t, s)
    | none => (PMF.uniformFintype W).bind fun x =>
      if x + m t ∈ usedInputs (trMasked m s.1) then
        (freshDist (usedInputs (trMasked m s.1))).map fun u =>
          (u - m t, ((t, u - m t, y) :: s.1, true))
      else PMF.pure (x, ((t, x, y) :: s.1, s.2))

omit [SampleableType W] [AddCommGroup W] in
/-- Adding an entry updates the table of its tweak. -/
theorem trTab_cons (e : TEntry Tw W) (tr : List (TEntry Tw W)) :
    trTab (e :: tr) = Function.update (trTab tr) e.1 (e.2 :: trTab tr e.1) := by
  funext t
  by_cases h : t = e.1
  · subst h
    simp [trTab]
  · simp [trTab, h, Ne.symm h]

omit [SampleableType W] [AddCommGroup W] in
/-- An entry found in the table of a tweak is an entry of the transcript. -/
theorem mem_of_mem_trTab {tr : List (TEntry Tw W)} {t : Tw} {p : W × W} (h : p ∈ trTab tr t) :
    (t, p) ∈ tr := by
  grind [trTab]

/-- Without a masked input collision across tweaks, the lookup of a masked input is the lookup
in the table of the tweak. -/
theorem lookup_trMasked (m : Tw → W) (tr : List (TEntry Tw W)) (t : Tw) (x : W)
    (h : ∀ e ∈ tr, e.1 ≠ t → e.2.1 + m e.1 ≠ x + m t) :
    (trMasked m tr).lookup (x + m t) = ((trTab tr t).lookup x).map (· + m t) := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    have ih' := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    by_cases he : e.1 = t
    · obtain ⟨t', x', y'⟩ := e
      simp only at he
      subst he
      by_cases hx : x' = x
      · subst hx
        simp [trMasked, trTab]
      · have hx' : x' + m t' ≠ x + m t' := fun h' => hx (add_right_cancel h')
        grind [trMasked, trTab, List.lookup]
    · have hne := h e List.mem_cons_self he
      grind [trMasked, trTab, List.lookup]

/-- Without a masked output collision across tweaks, the inverse search of a masked output is
the search in the table of the tweak. -/
theorem find?_trMasked (m : Tw → W) (tr : List (TEntry Tw W)) (t : Tw) (y : W)
    (h : ∀ e ∈ tr, e.1 ≠ t → e.2.2 + m e.1 ≠ y + m t) :
    (trMasked m tr).find? (fun p => decide (p.2 = y + m t)) =
      ((trTab tr t).find? fun p => decide (p.2 = y)).map fun p => (p.1 + m t, p.2 + m t) := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    have ih' := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    by_cases he : e.1 = t
    · obtain ⟨t', x', y'⟩ := e
      simp only at he
      subst he
      by_cases hy : y' = y
      · subst hy
        simp [trMasked, trTab]
      · have hy' : ¬ y' + m t' = y + m t' := fun h' => hy (add_right_cancel h')
        simpa [trMasked, trTab, hy, hy'] using ih'
    · have hne := h e List.mem_cons_self he
      simpa [trMasked, trTab, he, hne] using ih'

/-- A masked block is a used masked output exactly when the block is a used output of its tweak
or the masked output of an entry of another tweak. -/
theorem mem_usedAnswers_trMasked (m : Tw → W) (tr : List (TEntry Tw W)) (t : Tw) (r : W) :
    r + m t ∈ usedAnswers (trMasked m tr) ↔
      r ∈ usedAnswers (trTab tr t) ∨ ∃ e ∈ tr, e.1 ≠ t ∧ e.2.2 + m e.1 = r + m t := by
  simp only [usedAnswers, trMasked, trTab, List.mem_toFinset, List.mem_map, List.mem_filter]
  grind

/-- A masked block is a used masked input exactly when the block is a used input of its tweak
or the masked input of an entry of another tweak. -/
theorem mem_usedInputs_trMasked (m : Tw → W) (tr : List (TEntry Tw W)) (t : Tw) (r : W) :
    r + m t ∈ usedInputs (trMasked m tr) ↔
      r ∈ usedInputs (trTab tr t) ∨ ∃ e ∈ tr, e.1 ≠ t ∧ e.2.1 + m e.1 = r + m t := by
  simp only [usedInputs, trMasked, trTab, List.mem_toFinset, List.mem_map, List.mem_filter]
  grind

omit [AddCommGroup W] in
/-- A uniform block, drawn again from `freshDist u` when it lies in `u`, and mapped by `F` is
the fresh draw mapped by `F`. -/
theorem uniform_bind_resample_map {β : Type} (u : Finset W) (F : W → β) :
    (PMF.uniformFintype W).bind
        (fun y => if y ∈ u then (freshDist u).map F else PMF.pure (F y)) =
      (freshDist u).map F := by
  conv_rhs => rw [← uniform_bind_resample u]
  rw [PMF.map_bind]
  congr 1
  funext y
  split_ifs <;> simp [PMF.pure_map]

omit [DecidableEq Tw] in
/-- A uniform block shifted by a constant is uniform. -/
theorem uniform_bind_add {β : Type} (H : W → PMF β) (c : W) :
    (PMF.uniformFintype W).bind (fun y => H (y + c)) = (PMF.uniformFintype W).bind H := by
  conv_rhs => rw [← uniformFintype_map_equiv (Equiv.addRight c)]
  rw [PMF.bind_map]
  rfl

omit [AddCommGroup W] in
/-- Forgetting the flag and keeping the tables of the tweaks maps the transcript oracle to the
ideal tweakable cipher. -/
theorem trIdealOracle_map (s : List (TEntry Tw W) × Bool) (q : TQuery Tw W) :
    (trIdealOracle s q).map (Prod.map id fun s => trTab s.1) = tsprpOracle (trTab s.1) q := by
  obtain ⟨t, d | d⟩ := q
  · simp only [trIdealOracle, tsprpOracle, sprpOracle]
    cases (trTab s.1 t).lookup d with
    | some y => simp [PMF.pure_map]
    | none =>
      simp only [PMF.map_bind, apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map]
      simp only [Function.comp_def, Prod.map, id, trTab_cons]
      exact uniform_bind_resample_map _ _
  · simp only [trIdealOracle, tsprpOracle, sprpOracle]
    cases (trTab s.1 t).find? (fun p => decide (p.2 = d)) with
    | some p => simp [PMF.pure_map]
    | none =>
      simp only [PMF.map_bind, apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map]
      simp only [Function.comp_def, Prod.map, id, trTab_cons]
      exact uniform_bind_resample_map _ _

omit [DecidableEq Tw] in
/-- Forgetting the flag and keeping the masked table maps the masked transcript oracle to the
simulation of `lrwImpl` against the random permutation. -/
theorem trMaskOracle_map (m : Tw → W) (s : List (TEntry Tw W) × Bool) (q : TQuery Tw W) :
    (trMaskOracle m s q).map (Prod.map id fun s => ((), trMasked m s.1)) =
      OracleAdv.simOracle (lrwImpl m) sprpOracle ((), trMasked m s.1) q := by
  obtain ⟨t, d | d⟩ := q
  · simp only [trMaskOracle, OracleAdv.simOracle, lrwImpl, OracleAdv.run_query,
      OracleAdv.run_ret, sprpOracle]
    simp only [Sum.map_inl]
    cases (trMasked m s.1).lookup (d + m t) with
    | some v => simp [PMF.pure_map]
    | none =>
      simp only [PMF.map_bind, apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map, PMF.bind_map]
      refine (Eq.trans ?_ ((uniform_bind_add
        (fun z => if z ∈ usedAnswers (trMasked m s.1) then
          (freshDist (usedAnswers (trMasked m s.1))).map
            (fun z => (z - m t, ((), (d + m t, z) :: trMasked m s.1)))
        else PMF.pure ((fun z => (z - m t, ((), (d + m t, z) :: trMasked m s.1))) z)) (m t)).trans
        (uniform_bind_resample_map _ _))).trans ?_
      · congr 1
        funext a
        split_ifs
        · congr 1
          funext v
          simp [trMasked]
        · simp [trMasked]
      · rw [← PMF.bind_pure_comp]
        congr 1
        funext z
        simp [PMF.pure_map]
  · simp only [trMaskOracle, OracleAdv.simOracle, lrwImpl, OracleAdv.run_query,
      OracleAdv.run_ret, sprpOracle]
    simp only [Sum.map_inr]
    cases (trMasked m s.1).find? (fun p => decide (p.2 = d + m t)) with
    | some p => simp [PMF.pure_map]
    | none =>
      simp only [PMF.map_bind, apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map, PMF.bind_map]
      refine (Eq.trans ?_ ((uniform_bind_add
        (fun z => if z ∈ usedInputs (trMasked m s.1) then
          (freshDist (usedInputs (trMasked m s.1))).map
            (fun z => (z - m t, ((), (z, d + m t) :: trMasked m s.1)))
        else PMF.pure ((fun z => (z - m t, ((), (z, d + m t) :: trMasked m s.1))) z)) (m t)).trans
        (uniform_bind_resample_map _ _))).trans ?_
      · congr 1
        funext a
        split_ifs
        · congr 1
          funext v
          simp [trMasked]
        · simp [trMasked]
      · rw [← PMF.bind_pure_comp]
        congr 1
        funext z
        simp [PMF.pure_map]

omit [DecidableEq Tw] [SampleableType W] in
/-- A transcript with two entries that are a cross pair has a cross pair. -/
theorem trColl_of_mem {m : Tw → W} {tr : List (TEntry Tw W)} {e e' : TEntry Tw W}
    (he : e ∈ tr) (he' : e' ∈ tr) (h : crossPair m e e') : trColl m tr := by
  intro hp
  have hs : Std.Symm fun a b : TEntry Tw W => ¬ crossPair m a b :=
    ⟨fun a b hab hba => hab (by unfold crossPair at hba ⊢; grind)⟩
  exact hp.forall he he' (fun heq => h.1 (heq ▸ rfl)) h

omit [DecidableEq Tw] [SampleableType W] in
/-- A transcript with a new entry has a cross pair when the entry crosses an earlier one or
the earlier transcript has a cross pair. -/
theorem trColl_cons (m : Tw → W) (e : TEntry Tw W) (tr : List (TEntry Tw W)) :
    trColl m (e :: tr) ↔ (∃ e' ∈ tr, crossPair m e e') ∨ trColl m tr := by
  unfold trColl
  rw [List.pairwise_cons]
  grind

omit [AddCommGroup W] in
/-- An outcome of the ideal transcript oracle either leaves the state unchanged, with the entry
of the answer in the transcript, or adds that entry and keeps the flag or sets it. -/
theorem mem_support_trIdealOracle (s : List (TEntry Tw W) × Bool) (q : TQuery Tw W)
    {x : W × (List (TEntry Tw W) × Bool)} (hx : x ∈ (trIdealOracle s q).support) :
    (x.2 = s ∧ trEntry q x.1 ∈ s.1) ∨
      (x.2.1 = trEntry q x.1 :: s.1 ∧ (x.2.2 = s.2 ∨ x.2.2 = true)) := by
  obtain ⟨t, d | d⟩ := q
  · simp only [trIdealOracle] at hx
    split at hx
    · rename_i y hy
      rw [PMF.mem_support_pure_iff] at hx
      subst hx
      refine Or.inl ⟨rfl, mem_of_mem_trTab (p := (d, y)) ?_⟩
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp hy
      rw [hl]
      simp
    · rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨y, -, hy⟩ := hx
      split_ifs at hy
      · rw [PMF.support_map] at hy
        obtain ⟨z, -, rfl⟩ := hy
        exact Or.inr ⟨rfl, Or.inr rfl⟩
      · rw [PMF.mem_support_pure_iff] at hy
        subst hy
        exact Or.inr ⟨rfl, Or.inl rfl⟩
  · simp only [trIdealOracle] at hx
    split at hx
    · rename_i p hp
      rw [PMF.mem_support_pure_iff] at hx
      subst hx
      have h1 := List.mem_of_find?_eq_some hp
      have h2 : p.2 = d := by simpa using List.find?_some hp
      exact Or.inl ⟨rfl, mem_of_mem_trTab (p := (p.1, d)) (h2 ▸ h1)⟩
    · rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨y, -, hy⟩ := hx
      split_ifs at hy
      · rw [PMF.support_map] at hy
        obtain ⟨z, -, rfl⟩ := hy
        exact Or.inr ⟨rfl, Or.inr rfl⟩
      · rw [PMF.mem_support_pure_iff] at hy
        subst hy
        exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- Outside the bad transitions the masked transcript oracle and the ideal one agree. -/
theorem trMaskOracle_agree (m : Tw → W) (s : List (TEntry Tw W) × Bool) (q : TQuery Tw W)
    (x : W × (List (TEntry Tw W) × Bool)) (hx : ¬ lrwBad m s q x) :
    trMaskOracle m s q x = trIdealOracle s q x := by
  unfold lrwBad at hx
  simp only [not_or] at hx
  obtain ⟨-, -, h3, h4, h5⟩ := hx
  have hflag : ∀ (P : PMF W) (f : W → W × (List (TEntry Tw W) × Bool)),
      (∀ z, (f z).2.2 = true) → (P.map f) x = 0 := by
    intro P f hf
    refine (PMF.apply_eq_zero_iff _ _).2 fun hm => ?_
    rw [PMF.support_map] at hm
    obtain ⟨z, -, rfl⟩ := hm
    exact h4 (hf z)
  obtain ⟨t, d | d⟩ := q
  · have hq : ∀ e ∈ s.1, e.1 ≠ t → e.2.1 + m e.1 ≠ d + m t :=
      fun e he hne h => h3 ⟨e, he, hne, h⟩
    simp only [trMaskOracle, trIdealOracle, lookup_trMasked m s.1 t d hq]
    cases (trTab s.1 t).lookup d with
    | some y => simp
    | none =>
      simp only [Option.map_none, PMF.bind_apply]
      refine tsum_congr fun y => ?_
      congr 1
      by_cases hy : y ∈ usedAnswers (trTab s.1 t)
      · have hy' : y + m t ∈ usedAnswers (trMasked m s.1) :=
          (mem_usedAnswers_trMasked m s.1 t y).2 (Or.inl hy)
        rw [ite_eq_left hy', ite_eq_left hy, hflag _ _ fun _ => rfl, hflag _ _ fun _ => rfl]
      · rw [ite_eq_right hy]
        by_cases hy' : y + m t ∈ usedAnswers (trMasked m s.1)
        · rw [ite_eq_left hy', hflag _ _ fun _ => rfl, PMF.pure_apply, ite_eq_right]
          rintro rfl
          obtain ⟨e, he, hne, h⟩ :=
            ((mem_usedAnswers_trMasked m s.1 t y).1 hy').resolve_left hy
          exact h5 ((trColl_cons m _ _).2 (Or.inl ⟨e, he, Ne.symm hne, Or.inr h.symm⟩))
        · rw [ite_eq_right hy']
  · have hq : ∀ e ∈ s.1, e.1 ≠ t → e.2.2 + m e.1 ≠ d + m t :=
      fun e he hne h => h3 ⟨e, he, hne, h⟩
    simp only [trMaskOracle, trIdealOracle, find?_trMasked m s.1 t d hq]
    cases (trTab s.1 t).find? (fun p => decide (p.2 = d)) with
    | some p => simp
    | none =>
      simp only [Option.map_none, PMF.bind_apply]
      refine tsum_congr fun y => ?_
      congr 1
      by_cases hy : y ∈ usedInputs (trTab s.1 t)
      · have hy' : y + m t ∈ usedInputs (trMasked m s.1) :=
          (mem_usedInputs_trMasked m s.1 t y).2 (Or.inl hy)
        rw [ite_eq_left hy', ite_eq_left hy, hflag _ _ fun _ => rfl, hflag _ _ fun _ => rfl]
      · rw [ite_eq_right hy]
        by_cases hy' : y + m t ∈ usedInputs (trMasked m s.1)
        · rw [ite_eq_left hy', hflag _ _ fun _ => rfl, PMF.pure_apply, ite_eq_right]
          rintro rfl
          obtain ⟨e, he, hne, h⟩ :=
            ((mem_usedInputs_trMasked m s.1 t y).1 hy').resolve_left hy
          exact h5 ((trColl_cons m _ _).2 (Or.inl ⟨e, he, Ne.symm hne, Or.inl h.symm⟩))
        · rw [ite_eq_right hy']

omit [AddCommGroup W] in
/-- A call of the ideal transcript oracle from an unflagged state sets the flag with
probability at most the length of the transcript over `|W|`. -/
theorem trIdealOracle_flag_le (tr : List (TEntry Tw W)) (q : TQuery Tw W) :
    (trIdealOracle (tr, false) q).toOuterMeasure {x | x.2.2 = true} ≤
      tr.length * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  have key : ∀ (u : Finset W) (F : W → PMF (W × (List (TEntry Tw W) × Bool))),
      u.card ≤ tr.length → (∀ y ∉ u, (F y).toOuterMeasure {x | x.2.2 = true} = 0) →
      ((PMF.uniformFintype W).bind F).toOuterMeasure {x | x.2.2 = true} ≤
        tr.length * (Fintype.card W : ℝ≥0∞)⁻¹ := by
    intro u F hu hF
    rw [PMF.toOuterMeasure_bind_apply]
    calc _ ≤ ∑' y, (u : Set W).indicator (PMF.uniformFintype W) y := by
          refine tsum_le_tsum fun y => ?_
          by_cases hy : y ∈ u
          · rw [Set.indicator_of_mem (Finset.mem_coe.2 hy)]
            refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
            exact ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
              ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))
          · simp [hF y hy]
      _ = u.card * (Fintype.card W : ℝ≥0∞)⁻¹ := by
          rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_finset]
          simp [PMF.uniformFintype_apply]
      _ ≤ _ := by gcongr
  have hlen : (trTab tr q.1).length ≤ tr.length := by
    simp only [trTab, List.length_map]
    exact List.length_filter_le _ _
  obtain ⟨t, d | d⟩ := q
  · simp only [trIdealOracle]
    split
    · simp [PMF.toOuterMeasure_pure_apply]
    · refine key (usedAnswers (trTab tr t)) _ ((card_usedAnswers_le _).trans hlen) fun y hy => ?_
      simp [hy, PMF.toOuterMeasure_pure_apply]
  · simp only [trIdealOracle]
    split
    · simp [PMF.toOuterMeasure_pure_apply]
    · refine key (usedInputs (trTab tr t)) _ ?_ fun y hy => ?_
      · exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans hlen)
      · simp [hy, PMF.toOuterMeasure_pure_apply]

/-- The flag of `lrwBad` along a run of the ideal transcript oracle from the empty transcript
is set exactly when the final state has the resampling flag or a cross pair. -/
theorem run_flagWhen_lrwBad_eq (m : Tw → W) {α : Type} (A : OracleAdv (TQuery Tw W) W α) :
    (OracleAdv.run (OracleAdv.flagWhen (lrwBad m) trIdealOracle) A
        (([], false), false)).toOuterMeasure {y | y.2.2 = true} =
      (OracleAdv.run trIdealOracle A ([], false)).toOuterMeasure
        {y | y.2.2 = true ∨ trColl m y.2.1} := by
  have hinv := OracleAdv.run_support_inv (OracleAdv.flagWhen (lrwBad m) trIdealOracle)
    (fun st => (st.2 = true ↔ st.1.2 = true ∨ trColl m st.1.1))
    (fun st d x hst hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hs := mem_support_trIdealOracle st.1 d hz
      have hmono : st.1.2 = true ∨ trColl m st.1.1 → z.2.2 = true ∨ trColl m z.2.1 := by
        rintro (h | h)
        · rcases hs with ⟨h1, -⟩ | ⟨-, h2 | h2⟩
          · exact Or.inl (h1 ▸ h)
          · exact Or.inl (h2.trans h)
          · exact Or.inl h2
        · rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (h1 ▸ h)
          · exact Or.inr (h1 ▸ (trColl_cons m _ _).2 (Or.inr h))
      have hhit : queryHit m st.1.1 d → z.2.2 = true ∨ trColl m z.2.1 := by
        rintro ⟨e, he, hne, h⟩
        have hc : crossPair m (trEntry d z.1) e := by
          obtain ⟨t, y | y⟩ := d
          · exact ⟨Ne.symm hne, Or.inl h.symm⟩
          · exact ⟨Ne.symm hne, Or.inr h.symm⟩
        rcases hs with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact Or.inr (h1 ▸ trColl_of_mem h2 he hc)
        · exact Or.inr (h1 ▸ (trColl_cons m _ _).2 (Or.inl ⟨e, he, hc⟩))
      simp only [lrwBad, Bool.or_eq_true, decide_eq_true_eq]
      grind)
    A (([], false), false) (by simp [trColl])
  rw [← OracleAdv.run_flagWhen_map (lrwBad m) trIdealOracle A ([], false) false,
    PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_snd]
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨(hinv y hy).mp h, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨(hinv y hy).mpr h, hy⟩

omit [AddCommGroup W] in
/-- A run of at most `q` queries of the ideal transcript oracle adds at most `q` entries. -/
theorem run_trIdealOracle_length_le {α : Type} (A : OracleAdv (TQuery Tw W) W α) (q : ℕ)
    (hA : A.IsQueryBound q) (s : List (TEntry Tw W) × Bool) :
    ∀ y ∈ (OracleAdv.run trIdealOracle A s).support, y.2.1.length ≤ s.1.length + q := by
  induction A generalizing q s with
  | ret a =>
    intro y hy
    simp only [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    exact Nat.le_add_right _ _
  | rand p k ih =>
    intro y hy
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, -, hy⟩ := hy
    exact ih b q (hA b) s y hy
  | query d k ih =>
    intro y hy
    cases q with
    | zero => exact hA.elim
    | succ q =>
      rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
      obtain ⟨x, hx, hy⟩ := hy
      have h1 := ih x.1 q (hA x.1) x.2 y hy
      have h2 : x.2.1.length ≤ s.1.length + 1 := by
        rcases mem_support_trIdealOracle s d hx with ⟨h, -⟩ | ⟨h, -⟩
        · simp [h]
        · simp [h]
      omega

omit [DecidableEq Tw] [SampleableType W] in
/-- Under a uniform key of an `ε`-almost Δ-universal family a transcript of length `n` has a
cross pair with probability at most `n (n - 1) ε`. -/
theorem trColl_le (h : Kh → Tw → W) {ε : ℝ≥0∞}
    (hε : IsAlmostDeltaUniversal h ε) (tr : List (TEntry Tw W)) :
    (PMF.uniformFintype Kh).toOuterMeasure {kh | trColl (h kh) tr} ≤
      ((tr.length * (tr.length - 1) : ℕ) : ℝ≥0∞) * ε := by
  have hone : ∀ e e' : TEntry Tw W,
      (PMF.uniformFintype Kh).toOuterMeasure {kh | crossPair (h kh) e e'} ≤ 2 * ε := by
    intro e e'
    by_cases ht : e.1 = e'.1
    · have : {kh | crossPair (h kh) e e'} = ∅ := by
        ext kh
        simp [crossPair, ht]
      simp [this]
    · calc _ ≤ (PMF.uniformFintype Kh).toOuterMeasure
            ({kh | h kh e.1 - h kh e'.1 = e'.2.1 - e.2.1} ∪
              {kh | h kh e.1 - h kh e'.1 = e'.2.2 - e.2.2}) := by
            refine MeasureTheory.measure_mono fun kh hkh => ?_
            refine hkh.2.imp (fun h1 => ?_) (fun h1 => ?_)
            · rw [Set.mem_ofPred_eq, sub_eq_sub_iff_add_eq_add, add_comm, h1]
            · rw [Set.mem_ofPred_eq, sub_eq_sub_iff_add_eq_add, add_comm, h1]
        _ ≤ _ := MeasureTheory.measure_union_le _ _
        _ ≤ ε + ε := add_le_add (hε _ _ ht _) (hε _ _ ht _)
        _ = 2 * ε := (two_mul _).symm
  have hlist : ∀ (e : TEntry Tw W) (l : List (TEntry Tw W)),
      (PMF.uniformFintype Kh).toOuterMeasure {kh | ∃ e' ∈ l, crossPair (h kh) e e'} ≤
        l.length * (2 * ε) := by
    intro e l
    induction l with
    | nil => simp
    | cons a l ih =>
      calc _ ≤ (PMF.uniformFintype Kh).toOuterMeasure
            ({kh | crossPair (h kh) e a} ∪ {kh | ∃ e' ∈ l, crossPair (h kh) e e'}) :=
            MeasureTheory.measure_mono fun kh hkh => by simpa using hkh
        _ ≤ _ := MeasureTheory.measure_union_le _ _
        _ ≤ 2 * ε + l.length * (2 * ε) := add_le_add (hone _ _) ih
        _ = _ := by
            rw [List.length_cons]
            push_cast
            ring
  induction tr with
  | nil => simp [trColl]
  | cons e tr ih =>
    calc _ ≤ (PMF.uniformFintype Kh).toOuterMeasure
          ({kh | ∃ e' ∈ tr, crossPair (h kh) e e'} ∪ {kh | trColl (h kh) tr}) :=
          MeasureTheory.measure_mono fun kh hkh => (trColl_cons (h kh) e tr).1 hkh
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ tr.length * (2 * ε) + ((tr.length * (tr.length - 1) : ℕ) : ℝ≥0∞) * ε :=
          add_le_add (hlist _ _) ih
      _ = _ := by
          have hn : (e :: tr).length * ((e :: tr).length - 1) =
              tr.length * 2 + tr.length * (tr.length - 1) := by
            rw [List.length_cons, Nat.add_sub_cancel]
            cases tr.length with
            | zero => rfl
            | succ n =>
              rw [Nat.add_sub_cancel]
              ring
          rw [hn]
          push_cast
          ring

/-- The statistical hop: against the random permutation, `lrwRed` is at distance at most
`q (q - 1) (ε + 1 / |W|)` from the ideal tweakable cipher. -/
theorem lrw_ideal_le (h : Kh → Tw → W) {ε : ℝ≥0∞} (hε : IsAlmostDeltaUniversal h ε)
    (A : OracleAdv (TQuery Tw W) W Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (SPRP_Ideal (lrwRed h A)) (tsprpIdeal A) ≤
      ((q * (q - 1) : ℕ) : ℝ≥0∞) * (ε + 1 / Fintype.card W) := by
  have hI : tsprpIdeal A =
      liftPMF ((OracleAdv.run trIdealOracle A ([], false)).map Prod.fst) := by
    have h1 := OracleAdv.run_map_state trIdealOracle tsprpOracle (fun s => trTab s.1)
      trIdealOracle_map A (([] : List (TEntry Tw W)), false)
    have h2 : trTab ([] : List (TEntry Tw W)) = fun _ => [] := by
      funext t
      rfl
    rw [h2] at h1
    unfold tsprpIdeal
    rw [← h1, PMF.map_comp]
    rfl
  have hR : SPRP_Ideal (lrwRed h A) = liftPMF ((PMF.uniformFintype Kh).bind fun kh =>
      (OracleAdv.run (trMaskOracle (h kh)) A ([], false)).map Prod.fst) := by
    unfold SPRP_Ideal lrwRed
    rw [OracleAdv.run_rand, PMF.map_bind]
    congr 2
    funext kh
    rw [OracleAdv.run_simulate_fst]
    have h1 := OracleAdv.run_map_state (trMaskOracle (h kh))
      (OracleAdv.simOracle (lrwImpl (h kh)) sprpOracle) (fun s => ((), trMasked (h kh) s.1))
      (trMaskOracle_map (h kh)) A (([] : List (TEntry Tw W)), false)
    refine (congrArg (PMF.map Prod.fst) h1).symm.trans ?_
    rw [PMF.map_comp]
    rfl
  have hdist : ∀ kh, absDiff
      (((OracleAdv.run (trMaskOracle (h kh)) A ([], false)).map Prod.fst) true)
      (((OracleAdv.run trIdealOracle A ([], false)).map Prod.fst) true) ≤
      (OracleAdv.run trIdealOracle A ([], false)).toOuterMeasure
        {y | y.2.2 = true ∨ trColl (h kh) y.2.1} := by
    intro kh
    rw [map_fst_apply_true, map_fst_apply_true, ← run_flagWhen_lrwBad_eq]
    exact OracleAdv.run_gap_le_flagWhen (lrwBad (h kh)) _ _ (trMaskOracle_agree (h kh)) A
      ([], false) {true}
  have havg : ∑' kh, PMF.uniformFintype Kh kh *
      (OracleAdv.run trIdealOracle A ([], false)).toOuterMeasure
        {y | y.2.2 = true ∨ trColl (h kh) y.2.1} ≤
      ((q * (q - 1) : ℕ) : ℝ≥0∞) * (ε + 1 / Fintype.card W) := by
    set Q := OracleAdv.run trIdealOracle A (([] : List (TEntry Tw W)), false) with hQ
    have hflag : Q.toOuterMeasure {y | y.2.2 = true} ≤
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
    have hswap : ∑' kh, PMF.uniformFintype Kh kh *
          Q.toOuterMeasure {y | trColl (h kh) y.2.1} =
        ∑' y, Q y * (PMF.uniformFintype Kh).toOuterMeasure {kh | trColl (h kh) y.2.1} := by
      simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun y => tsum_congr fun kh => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> ring
    have hcoll : ∑' kh, PMF.uniformFintype Kh kh *
          Q.toOuterMeasure {y | trColl (h kh) y.2.1} ≤ ((q * (q - 1) : ℕ) : ℝ≥0∞) * ε := by
      rw [hswap]
      calc _ ≤ ∑' y, Q y * (((q * (q - 1) : ℕ) : ℝ≥0∞) * ε) := by
            refine tsum_le_tsum fun y => ?_
            by_cases hy : Q y = 0
            · simp [hy]
            have hl : y.2.1.length ≤ q := by
              have := run_trIdealOracle_length_le A q hA ([], false) y
                ((PMF.mem_support_iff _ _).mpr hy)
              simpa using this
            gcongr
            refine (trColl_le h hε _).trans ?_
            gcongr
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc _ ≤ ∑' kh, PMF.uniformFintype Kh kh * (Q.toOuterMeasure {y | y.2.2 = true} +
            Q.toOuterMeasure {y | trColl (h kh) y.2.1}) :=
          tsum_le_tsum fun kh => by
            gcongr
            have hu : {y : Bool × List (TEntry Tw W) × Bool |
                  y.2.2 = true ∨ trColl (h kh) y.2.1} =
                {y | y.2.2 = true} ∪ {y | trColl (h kh) y.2.1} := rfl
            rw [hu]
            exact MeasureTheory.measure_union_le _ _
      _ = Q.toOuterMeasure {y | y.2.2 = true} + ∑' kh, PMF.uniformFintype Kh kh *
            Q.toOuterMeasure {y | trColl (h kh) y.2.1} := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := add_le_add hflag hcoll
      _ = _ := by rw [one_div]; ring
  have hp : ∀ P : PMF Bool, prTrue (liftPMF P) Heap.empty = P true := by
    intro P
    conv_lhs => rw [← PMF.map_id P]
    rw [prTrue_liftPMF_map, ← PMF.toOuterMeasure_apply_singleton]
    rfl
  rw [hR, hI]
  change absDiff (prTrue (liftPMF _) Heap.empty) (prTrue (liftPMF _) Heap.empty) ≤ _
  rw [hp, hp, PMF.bind_apply]
  have hc : (PMF.map Prod.fst (OracleAdv.run trIdealOracle A ([], false))) true =
      ∑' kh, PMF.uniformFintype Kh kh *
        (PMF.map Prod.fst (OracleAdv.run trIdealOracle A ([], false))) true := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hc]
  refine (absDiff_tsum_mul_le _ _ _).trans (le_trans (tsum_le_tsum fun kh => ?_) havg)
  gcongr
  exact hdist kh

/-- **The masked cipher is a tweakable strong PRP.** -/
theorem lrw_tsprp_bound (h : Kh → Tw → W) {ε : ℝ≥0∞} (hε : IsAlmostDeltaUniversal h ε)
    (E D : K → W → W) (A : OracleAdv (TQuery Tw W) W Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    TSPRP_Advantage (lrwKeyed h E D) A ≤
      SPRP_q_Advantage E D (lrwRed h A) +
        ((q * (q - 1) : ℕ) : ℝ≥0∞) * (ε + 1 / Fintype.card W) := by
  have h2 := lrw_ideal_le h hε A q hA
  have t := advantage_triangle (realGame (lrwKeyed h E D) A) (SPRP_Ideal (lrwRed h A))
    (tsprpIdeal A)
  unfold TSPRP_Advantage SPRP_q_Advantage
  rw [lrw_real_eq h E D A] at t ⊢
  exact t.trans (add_le_add le_rfl h2)

end LRW

/-! ## XEX -/

section XEX

variable [Field W] {n : ℕ}

omit [Fintype K] [Nonempty K] [Fintype Kh] [Nonempty Kh] [DecidableEq Tw] [SampleableType W] in
/-- One coordinate of a uniform function: if `F` does not read the coordinate `i` and, for every
`z`, a uniform value satisfies `B z` with probability at most `ε`, then a uniform function `e`
satisfies `B (F e) (e i)` with probability at most `ε`. -/
theorem uniform_fun_coord_le {ι C Z : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [Nonempty C]
    (i : ι) (F : (ι → C) → Z) (hF : ∀ e c, F (Function.update e i c) = F e) (B : Z → C → Bool)
    {ε : ℝ≥0∞} (hB : ∀ z, (PMF.uniformFintype C).toOuterMeasure {c | B z c = true} ≤ ε) :
    (PMF.uniformFintype (ι → C)).toOuterMeasure {e | B (F e) (e i) = true} ≤ ε := by
  rw [← ECBCPRF.uniform_bind_update i, PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' e, PMF.uniformFintype (ι → C) e * ε := by
        refine tsum_le_tsum fun e => ?_
        gcongr
        rw [PMF.toOuterMeasure_map_apply]
        refine le_of_eq_of_le ?_ (hB (F e))
        congr 1
        ext c
        simp [hF]
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The XEX mask of the tweak `(T, i)` over the function `f`: `α ^ (i + c) * f T`. The offset
`c` is `0` in XEX with two keys and `1` in XEX with one key. -/
def xexMask (α : W) (c : ℕ) (f : W → W) (t : W × Fin n) : W := α ^ ((t.2 : ℕ) + c) * f t.1

/-- Over a uniform function `f` the XEX mask is `1 / |W|`-almost Δ-universal, for `α ≠ 0` with
distinct powers at the indices used. -/
theorem xexMask_deltaUniversal (α : W) (c : ℕ) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + c)) :
    IsAlmostDeltaUniversal (fun f : W → W => xexMask (n := n) α c f) (1 / Fintype.card W) := by
  intro m₁ m₂ hne δ
  classical
  have hu : ∀ (a b : W), a ≠ 0 →
      (PMF.uniformFintype W).toOuterMeasure {c | a * c - b = δ} ≤ 1 / Fintype.card W := by
    intro a b ha
    have hs : {c | a * c - b = δ} = {(δ + b) / a} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [eq_div_iff ha, sub_eq_iff_eq_add, mul_comm]
    rw [hs, PMF.toOuterMeasure_apply_singleton, PMF.uniformFintype_apply, one_div]
  by_cases hT : m₁.1 = m₂.1
  · have hij : m₁.2 ≠ m₂.2 := fun h => hne (Prod.ext hT h)
    have hco : α ^ ((m₁.2 : ℕ) + c) - α ^ ((m₂.2 : ℕ) + c) ≠ 0 :=
      fun h => hij (hα (sub_eq_zero.1 h))
    have key := uniform_fun_coord_le (C := W) m₁.1 (fun _ => ())
      (fun _ _ => rfl)
      (fun _ x => decide ((α ^ ((m₁.2 : ℕ) + c) - α ^ ((m₂.2 : ℕ) + c)) * x - 0 = δ))
      (ε := 1 / (Fintype.card W : ℝ≥0∞))
      (fun _ => by simpa only [decide_eq_true_eq] using hu _ 0 hco)
    refine le_trans (le_of_eq ?_) key
    congr 1
    ext f
    simp [xexMask, ← hT, sub_mul]
  · have key := uniform_fun_coord_le (C := W) m₁.1 (fun e => e m₂.1)
      (fun e x => by simp [Function.update_of_ne (Ne.symm hT)])
      (fun z x => decide (α ^ ((m₁.2 : ℕ) + c) * x - α ^ ((m₂.2 : ℕ) + c) * z = δ))
      (ε := 1 / (Fintype.card W : ℝ≥0∞))
      (fun z => by simpa only [decide_eq_true_eq] using hu _ _ (pow_ne_zero _ hα0))
    refine le_trans (le_of_eq ?_) key
    congr 1
    ext f
    simp [xexMask]

/-! ### Two keys -/

/-- XEX with two keys, the cipher of XTS: the data key `k.1` and the tweak key `k.2`. -/
def xex2Fn (α : W) (E D : K → W → W) (k : K × K) : TQuery (W × Fin n) W → W :=
  lrwFn (xexMask α 0 (E k.2)) (sprpFn E D k.1)

/-- The answer of `xex2PrpRed` to a query: the oracle at the tweak block, then the masked
cipher under the data key. -/
def xex2PrpImpl (α : W) (P : W ⊕ W → W) (_ : Unit) (q : TQuery (W × Fin n) W) :
    OracleAdv W W (W × Unit) :=
  .query q.1.1 fun L => .ret (lrwFn (xexMask α 0 fun _ => L) P q, ())

/-- The reduction for the tweak key: draws the data key, runs `A` once and asks one oracle
query for each query of `A`, with one evaluation of the cipher or of its inverse. -/
noncomputable def xex2PrpRed (α : W) (E D : K → W → W)
    (A : OracleAdv (TQuery (W × Fin n) W) W Bool) : OracleAdv W W Bool :=
  .rand (PMF.uniformFintype K) fun k₁ =>
    (OracleAdv.simulate (xex2PrpImpl α (sprpFn E D k₁)) A ()).bind fun x => .ret x.1

/-- The answer of `xex2SprpRed` to a query: the tweak block from the lazy table `tab`, then one
oracle query at the masked block. -/
noncomputable def xex2SprpImpl (α : W) (tab : List (W × W)) (q : TQuery (W × Fin n) W) :
    OracleAdv (W ⊕ W) W (W × List (W × W)) :=
  ((lazyRound tab q.1.1).mapQuery Sum.inl).bind fun L =>
    (lrwImpl (xexMask α 0 fun _ => L.1) () q).bind fun y => .ret (y.1, L.2)

/-- The reduction for the data key: keeps a lazy table for the tweak blocks, runs `A` once
and asks one oracle query for each query of `A`. -/
noncomputable def xex2SprpRed (α : W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) :
    OracleAdv (W ⊕ W) W Bool :=
  (OracleAdv.simulate (xex2SprpImpl α) A []).bind fun x => .ret x.1

omit [SampleableType W] in
/-- Hop 1: the real game of XEX with two keys is the real PRP game of `xex2PrpRed`. -/
theorem xex2_real_eq (α : W) (E D : K → W → W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) :
    realGame (xex2Fn α E D) A = realGame E (xex2PrpRed α E D A) := by
  unfold realGame xex2PrpRed
  congr 1
  simp only [PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, OracleAdv.run_rand]
  simp only [PMF.map_bind, OracleAdv.run_simulate_fst, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun k₂ => congrArg _ (funext fun k₁ => ?_))
  refine (map_fst_run_eq _ _ (fun _ => ()) (fun s d => ?_) A ((), ())).symm
  simp [OracleAdv.simOracle, xex2PrpImpl, xex2Fn, keyedOracle, PMF.pure_map, lrwFn, xexMask]

omit [SampleableType W] in
/-- `xex2PrpRed` asks as many queries as `A`. -/
theorem isQueryBound_xex2PrpRed (α : W) (E D : K → W → W)
    {A : OracleAdv (TQuery (W × Fin n) W) W Bool} {q : ℕ} (hA : A.IsQueryBound q) :
    (xex2PrpRed α E D A).IsQueryBound q := by
  intro k₁
  have hs := OracleAdv.isQueryBound_simulate_mul (impl := xex2PrpImpl α (sprpFn E D k₁)) (c := 1)
    (fun _ _ _ => trivial) hA ()
  simpa using OracleAdv.isQueryBound_bind (f := fun x => OracleAdv.ret x.1) (n := 0) hs
    fun _ => trivial

/-- Hop 3: the ideal PRF game of `xex2PrpRed` is the real strong PRP game of `xex2SprpRed`. -/
theorem rfGame_xex2PrpRed_eq (α : W) (E D : K → W → W)
    (A : OracleAdv (TQuery (W × Fin n) W) W Bool) :
    rfGame (xex2PrpRed α E D A) = realGame (sprpFn E D) (xex2SprpRed α A) := by
  unfold rfGame realGame xex2PrpRed xex2SprpRed
  congr 1
  simp only [OracleAdv.run_rand, PMF.map_bind, OracleAdv.run_simulate_fst]
  refine congrArg _ (funext fun k₁ => ?_)
  refine map_fst_run_eq _ _ (fun s : Unit × List (W × W) => (s.2, ())) (fun s d => ?_) A ((), [])
  simp [OracleAdv.simOracle, xex2PrpImpl, xex2SprpImpl, lrwImpl, lrwFn, keyedOracle,
    OracleAdv.run_bind, OracleAdv.run_mapQuery, run_lazyRound, PMF.map_bind, PMF.bind_map,
    Function.comp_def, PMF.pure_map]

/-- The one-step program of the lazy random permutation: draws the answer of `sprpOracle` at the
table `t`. -/
noncomputable def sprpStepProg {P V : Type} (t : List (W × W)) (d : W ⊕ W) :
    OracleAdv P V (W × List (W × W)) :=
  .rand (sprpOracle t d) fun z => .ret z

/-- The simulator of the ideal game with the tweak blocks read from a function: the oracle at
the tweak block, then the lazy permutation at the masked block. -/
noncomputable def xexIdealImpl (α : W) (tab : List (W × W)) (q : TQuery (W × Fin n) W) :
    OracleAdv W W (W × List (W × W)) :=
  .query q.1.1 fun L =>
    (sprpStepProg (P := W) (V := W) tab
      (q.2.map (· + xexMask α 0 (fun _ => L) q.1) (· + xexMask α 0 (fun _ => L) q.1))).bind
      fun z => .ret (z.1 - xexMask α 0 (fun _ => L) q.1, z.2)

omit [Field W] in
/-- Running the step program against any oracle is the lazy permutation step. -/
theorem run_sprpStepProg {U : Type} (O : U → W → PMF (W × U)) (t : List (W × W)) (d : W ⊕ W)
    (u : U) : OracleAdv.run O (sprpStepProg (P := W) (V := W) t d) u =
      (sprpOracle t d).map fun z => (z, u) := by
  simp [sprpStepProg, PMF.map, Function.comp_def]

/-- For a fixed function, the ideal simulator against the keyed oracle is the simulator
`lrwImpl` against the lazy permutation, up to the order of the two state components. -/
theorem simOracle_xexIdeal_step (α : W) (f : W → W) (s : Unit × List (W × W))
    (d : TQuery (W × Fin n) W) :
    (OracleAdv.simOracle (lrwImpl (xexMask (n := n) α 0 f)) sprpOracle s d).map
        (Prod.map id fun p => (p.2, p.1)) =
      OracleAdv.simOracle (xexIdealImpl α) (keyedOracle (fun f p => f p) f) (s.2, ()) d := by
  simp [OracleAdv.simOracle, xexIdealImpl, lrwImpl, keyedOracle, xexMask, OracleAdv.run_bind,
    run_sprpStepProg, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]

/-- The two simulations of the lazy tweak table coincide: the lazy random function is the
state of one and the oracle of the other. -/
theorem simOracle_xexLazy_step (α : W) (s : List (W × W) × List (W × W))
    (d : TQuery (W × Fin n) W) :
    (OracleAdv.simOracle (xex2SprpImpl α) sprpOracle s d).map
        (Prod.map id fun p => (p.2, p.1)) =
      OracleAdv.simOracle (xexIdealImpl α) rfOracle (s.2, s.1) d := by
  simp [OracleAdv.simOracle, xexIdealImpl, xex2SprpImpl, lrwImpl, OracleAdv.run_bind,
    OracleAdv.run_mapQuery, run_lazyRound, run_sprpStepProg, PMF.map_bind,
    PMF.bind_map, Function.comp_def, PMF.pure_map]

/-- Hop 4: against the random permutation, the lazy table of `xex2SprpRed` is a uniform
function drawn in advance, the mask key of `lrwRed`. -/
theorem sprpIdeal_xex2SprpRed_eq (α : W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) :
    SPRP_Ideal (xex2SprpRed α A) =
      SPRP_Ideal (lrwRed (fun f : W → W => xexMask (n := n) α 0 f) A) := by
  unfold SPRP_Ideal
  congr 1
  have hL := OracleAdv.run_simulate_fst (xex2SprpImpl α) sprpOracle A [] []
  have hR : ∀ f : W → W, (OracleAdv.run sprpOracle
      ((OracleAdv.simulate (lrwImpl (xexMask (n := n) α 0 f)) A ()).bind fun x => .ret x.1) []).map
        Prod.fst = (OracleAdv.run (OracleAdv.simOracle (xexIdealImpl α)
          (keyedOracle (fun f p => f p) f)) A ([], ())).map Prod.fst := fun f => by
    rw [OracleAdv.run_simulate_fst]
    exact map_fst_run_eq _ _ (fun s => (s.2, s.1)) (fun s d => simOracle_xexIdeal_step α f s d) A
      ((), [])
  have hJ := congrArg (PMF.map Prod.fst)
    (OracleAdv.uniform_bind_run_simOracle_keyed_joint (xexIdealImpl (n := n) α) A [])
  have hS := map_fst_run_eq _ _ (fun s : List (W × W) × List (W × W) => (s.2, s.1))
    (simOracle_xexLazy_step α) A ([], [])
  unfold lrwRed xex2SprpRed
  simp only [OracleAdv.run_rand, PMF.map_bind, hR]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hJ
  rw [hL, hS, ← hJ]

/-- **XEX with two keys is a tweakable strong PRP.** For every adversary `A` with at most `q`
queries, the advantage is at most the PRP advantage of `xex2PrpRed` against the cipher, the
strong PRP advantage of `xex2SprpRed`, the switching term `q (q - 1) / 2 / |W|` and the mask
term `2 q (q - 1) / |W|`. -/
theorem xex2_tsprp_bound (α : W) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + 0)) (E D : K → W → W)
    (A : OracleAdv (TQuery (W × Fin n) W) W Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    TSPRP_Advantage (xex2Fn α E D) A ≤
      PRP_q_Advantage E (xex2PrpRed α E D A) + SPRP_q_Advantage E D (xex2SprpRed α A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W +
        ((q * (q - 1) : ℕ) : ℝ≥0∞) * (1 / Fintype.card W + 1 / Fintype.card W) := by
  unfold TSPRP_Advantage SPRP_q_Advantage
  rw [xex2_real_eq, ← rfGame_xex2PrpRed_eq α E D A]
  have h3 : Advantage (realGame E (xex2PrpRed α E D A)) (rfGame (xex2PrpRed α E D A)) ≤
      PRP_q_Advantage E (xex2PrpRed α E D A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W :=
    PRF_q_Advantage_le E _ q (isQueryBound_xex2PrpRed α E D hA)
  have h5 : Advantage (SPRP_Ideal (xex2SprpRed α A)) (tsprpIdeal A) ≤
      ((q * (q - 1) : ℕ) : ℝ≥0∞) * (1 / Fintype.card W + 1 / Fintype.card W) := by
    rw [sprpIdeal_xex2SprpRed_eq]
    exact lrw_ideal_le _ (xexMask_deltaUniversal α 0 hα0 hα) A q hA
  have t1 := advantage_triangle (realGame E (xex2PrpRed α E D A)) (rfGame (xex2PrpRed α E D A))
    (tsprpIdeal A)
  have t3 := advantage_triangle (rfGame (xex2PrpRed α E D A)) (SPRP_Ideal (xex2SprpRed α A))
    (tsprpIdeal A)
  have t := t1.trans (add_le_add h3 (t3.trans (add_le_add le_rfl h5)))
  exact t.trans (le_of_eq (by ring))

/-! ### One key -/

/-- XEX with one key: the mask of the tweak `(T, i)` is `α ^ (i + 1) * E k T`. -/
def xexFn (α : W) (E D : K → W → W) (k : K) : TQuery (W × Fin n) W → W :=
  lrwFn (xexMask α 1 (E k)) (sprpFn E D k)

/-- The answer of `xexRed` to a query: a forward oracle query at the tweak block, then one
oracle query at the masked block. -/
def xexImpl (α : W) (_ : Unit) (q : TQuery (W × Fin n) W) : OracleAdv (W ⊕ W) W (W × Unit) :=
  .query (.inl q.1.1) fun L => lrwImpl (xexMask α 1 fun _ => L) () q

/-- The reduction of XEX with one key to the strong PRP game: runs `A` once and asks two
oracle queries for each query of `A`. -/
def xexRed (α : W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) : OracleAdv (W ⊕ W) W Bool :=
  (OracleAdv.simulate (xexImpl α) A ()).bind fun x => .ret x.1

omit [SampleableType W] in
/-- The real game of XEX with one key is the real strong PRP game of `xexRed`. -/
theorem xex_real_eq (α : W) (E D : K → W → W) (A : OracleAdv (TQuery (W × Fin n) W) W Bool) :
    realGame (xexFn α E D) A = realGame (sprpFn E D) (xexRed α A) := by
  unfold realGame xexRed
  congr 1
  simp only [OracleAdv.run_simulate_fst]
  refine congrArg _ (funext fun k => ?_)
  refine (map_fst_run_eq _ _ (fun _ => ()) (fun s d => ?_) A ((), ())).symm
  simp [OracleAdv.simOracle, xexImpl, xexFn, lrwImpl, lrwFn, xexMask, keyedOracle, sprpFn,
    PMF.pure_map]

omit [SampleableType W] in
/-- `xexRed` asks two queries for each query of `A`. -/
theorem isQueryBound_xexRed (α : W) {A : OracleAdv (TQuery (W × Fin n) W) W Bool} {q : ℕ}
    (hA : A.IsQueryBound q) : (xexRed α A).IsQueryBound (2 * q) := by
  unfold xexRed
  have hs := OracleAdv.isQueryBound_simulate_mul (impl := xexImpl (n := n) α) (c := 2)
    (fun _ _ _ _ => trivial) hA ()
  simpa [mul_comm] using OracleAdv.isQueryBound_bind (f := fun x => OracleAdv.ret x.1) (n := 0) hs
    fun _ => trivial

/-! ## XTS over data units of whole blocks -/

omit [SampleableType W] [Field W] in
/-- The program `readPoints l` asks one query for each point of `l`. -/
theorem isQueryBound_readPoints {D R : Type} (l : List D) :
    (OracleAdv.readPoints (R := R) l).IsQueryBound l.length := by
  induction l with
  | nil => trivial
  | cons d l ih =>
    intro r
    simpa using OracleAdv.isQueryBound_bind (f := fun rs => OracleAdv.ret (r :: rs)) (n := 0) ih
      fun _ => trivial

/-- A query of XTS: the block of the data unit number with the `n` plaintext blocks (`.inl`)
or the `n` ciphertext blocks (`.inr`) of the data unit. -/
abbrev XtsQuery (W : Type) (n : ℕ) := W × ((Fin n → W) ⊕ (Fin n → W))

/-- The block queries of a data unit: block `j` under the tweak `(T, j)`. -/
def xtsPts (q : XtsQuery W n) : List (TQuery (W × Fin n) W) :=
  (List.finRange n).map fun j => ((q.1, j), q.2.map (· j) (· j))

/-- XTS over a tweakable two-sided function: the blocks of the data unit one by one. -/
def xtsFn (TF : TQuery (W × Fin n) W → W) (q : XtsQuery W n) : List W := (xtsPts q).map TF

/-- The reduction of XTS to its tweakable cipher: runs `A` once and asks `n` block queries
for each query of `A`. -/
def xtsRed (A : OracleAdv (XtsQuery W n) (List W) Bool) :
    OracleAdv (TQuery (W × Fin n) W) W Bool :=
  (OracleAdv.simulate (OracleAdv.pointsImpl xtsPts fun _ rs (s : Unit) => (rs, s)) A ()).bind
    fun x => .ret x.1

omit [SampleableType W] [Field W] in
/-- The real game of XTS over `TF` is the real game of `TF` against `xtsRed`. -/
theorem xts_real_eq (TF : K → TQuery (W × Fin n) W → W)
    (A : OracleAdv (XtsQuery W n) (List W) Bool) :
    realGame (fun k => xtsFn (TF k)) A = realGame TF (xtsRed A) := by
  unfold realGame xtsRed
  congr 1
  simp only [OracleAdv.run_simulate_fst]
  refine congrArg _ (funext fun k => ?_)
  refine (map_fst_run_eq _ _ (fun _ => ()) (fun s d => ?_) A ((), ())).symm
  have h : OracleAdv.run (keyedOracle TF k) (OracleAdv.readPoints (xtsPts d)) s.2 =
      PMF.pure ((xtsPts d).map (TF k), ()) := OracleAdv.run_readPoints_keyed (TF k) (xtsPts d) s.2
  simp [OracleAdv.simOracle, xtsFn, keyedOracle, OracleAdv.pointsImpl, OracleAdv.run_bind, h,
    PMF.pure_map]

omit [SampleableType W] [Field W] in
/-- `xtsRed` asks `n` queries for each query of `A`. -/
theorem isQueryBound_xtsRed {A : OracleAdv (XtsQuery W n) (List W) Bool} {q : ℕ}
    (hA : A.IsQueryBound q) : (xtsRed A).IsQueryBound (n * q) := by
  have himpl : ∀ (s : Unit) (d : XtsQuery W n),
      (OracleAdv.pointsImpl xtsPts (fun _ rs (s : Unit) => (rs, s)) s d).IsQueryBound n :=
    fun s d => by
      simpa [xtsPts, OracleAdv.pointsImpl] using
        OracleAdv.isQueryBound_bind (f := fun rs => OracleAdv.ret (rs, s)) (n := 0)
          (isQueryBound_readPoints (R := W) (xtsPts d)) fun _ => trivial
  unfold xtsRed
  have hs := OracleAdv.isQueryBound_simulate_mul himpl hA ()
  simpa [mul_comm] using OracleAdv.isQueryBound_bind (f := fun x => OracleAdv.ret x.1) (n := 0) hs
    fun _ => trivial

/-- **XTS over whole blocks.** For every adversary `A` with at most `q` data-unit queries, the
advantage in distinguishing XTS from the ideal tweakable cipher applied block by block is the
bound of `xex2_tsprp_bound` for `xtsRed A` with `n * q` block queries. -/
theorem xts_bound (α : W) (hα0 : α ≠ 0)
    (hα : Function.Injective fun i : Fin n => α ^ ((i : ℕ) + 0)) (E D : K → W → W)
    (A : OracleAdv (XtsQuery W n) (List W) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (realGame (fun k => xtsFn (xex2Fn α E D k)) A) (tsprpIdeal (xtsRed A)) ≤
      PRP_q_Advantage E (xex2PrpRed α E D (xtsRed A)) +
        SPRP_q_Advantage E D (xex2SprpRed α (xtsRed A)) +
        ((n * q * (n * q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W +
        ((n * q * (n * q - 1) : ℕ) : ℝ≥0∞) * (1 / Fintype.card W + 1 / Fintype.card W) := by
  rw [xts_real_eq]
  exact xex2_tsprp_bound α hα0 hα E D (xtsRed A) (n * q) (isQueryBound_xtsRed hA)

end XEX

/-! ## Running times

The costed forms of the reductions, derived by `derive_timed` inside `time_cert_try`: a
derivation that the tactic does not complete is recorded as a time-certificate exception. -/

time_cert_try derive_timed lrwImpl

time_cert_try derive_timed lrwRed

time_cert_try derive_timed xex2PrpImpl

time_cert_try derive_timed xex2PrpRed

time_cert_try derive_timed xex2SprpImpl

time_cert_try derive_timed xex2SprpRed

time_cert_try derive_timed xexImpl

time_cert_try derive_timed xexRed

time_cert_try derive_timed xtsRed

end CatCrypt.Crypto.Constructions.XEX
