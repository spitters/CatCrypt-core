/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.CBCINDCPA
public import CatCryptCore.Crypto.Constructions.QueryList
public import CatCryptCore.Crypto.AEAD.NonceBased
public import CatCryptCore.Crypto.OracleQueryVec
public import CatCryptCore.Tactics.QueryBound

/-!
# CTR mode is IND-CPA secure

Counter mode encrypts a message `M = m₀ … mₙ₋₁` of at most `ℓ` blocks under a keyed
function `F k : D → B` with a keystream `F k (c 0), F k (c 1), …` over counter blocks
`c i : D`: the ciphertext blocks are `mᵢ ⊕ F k (c i)`. Two variants are modelled, each
against an adaptive adversary asking at most `q` encryption queries, with the key
sampled by the challenger.

* **CTR$** (random IV). Each query samples a uniform IV `s : N` and uses the counter
  blocks `ctr s 0, ctr s 1, …`. The real-or-random advantage (encryptions against a
  uniform IV with uniform blocks) is at most `PRF_q_Advantage F (ctrRorAdv ctr A)`
  plus the counter-overlap term `ℓ² · q(q-1)/2 / |N|`, provided that the counter blocks
  of one IV are distinct (`hdist`) and that the `j`-th counter block determines the IV
  (`hinj`). This is the CTR bound of Bellare–Desai–Jokipii–Rogaway (FOCS 1997).
* **CTR$ with per-query counter functions.** Each query `x` selects the counter blocks
  `ctr x s 0, ctr x s 1, …` of its uniform IV `s`; for queries `(c, M)` the context `c` is
  chosen by the adversary (the nonce of AES-GCM-SIV). If each counter block is the `j`-th
  block of a query for at most `m` IVs, the overlap term is `m ℓ² · q(q-1)/2 / |N|`; a
  counter map that fixes one bit of the IV has `m = 2`. CTR$ is the case of one query
  type `Msg B ℓ`, a constant counter function and `m = 1`.
* **Nonce-based CTR.** Each query `(n, M)` carries a nonce; the counter blocks are the
  pairs `(n, 1), (n, 2), …`, and the challenger refuses a query whose nonce is in its
  log or whose message has more than `ℓ` blocks. The real-or-random advantage equals
  `PRF_q_Advantage F (nonceCtrReduction F ℓ A)`.

## Main definitions

* `ctrEncrypt f ctr M`, `randIVCiphertext N n` — CTR$ encryption and a uniform ciphertext
* `ctrRealGame F ctr A`, `ctrRandGame A`, `CTR_ROR_Advantage F ctr A` — the CTR$
  real-or-random game
* `ctrRorAdv ctr A` — the reduction from CTR$ to the PRF games of `F`
* `ctxRealGame F ctr msg A`, `ctxRandGame msg A`, `CTRCtx_ROR_Advantage F ctr msg A`,
  `ctxRorAdv ctr msg A` — the game and reduction with per-query counter functions
* `nonceRealOracle`, `nonceIdealOracle`, `CTRN_ROR_Advantage F ℓ A` — the nonce-based game
* `ctrStreamMAC F`, `liftAdv A`, `nonceCtrReduction F ℓ A` — nonce-based CTR as the
  stream-cipher construction of `AEAD.NonceBased` with a trivial tag, and the reduction

## Main results

* `ctr_ror_bound`, `ctr_ror_bound_prp` — the CTR$ bounds over a PRF and a PRP
* `ctx_ror_bound`, `ctx_ror_bound_prp`, `ctr_ctx_ror_bound`, `ctr_ctx_ror_bound_prp` — the
  bounds with per-query counter functions and with an adversary-chosen context
* `ctrn_ror_advantage_eq`, `ctrn_ror_bound_prp` — the nonce-based equality and its PRP form

## Proof

`ctrRorAdv A` answers each encryption query by sampling the IV and querying its oracle at
the counter blocks, so the real game is the real PRF game against it
(`ctrRealGame_eq`). Against a lazy random function (`repFlagOracle`) and against an
oracle answering every query with a fresh uniform value (`freshFlagOracle`), with a flag
set on a repeated query, the runs agree on every outcome with the flag cleared. The
fresh-answer run is the random-ciphertext game (`run_ctrRandOracle_eq`). The queries of
one encryption do not depend on the answers; they repeat a query of an unflagged state
with `k` recorded queries only when some counter block `ctr s j` of the uniform IV `s` is
one of the `k`, which happens with probability at most `ℓ k / |N|`
(`run_keysFlag_ctrEncAdv_flag_le`).

The nonce-based game is the IND-CPA game of `AEAD.NonceBased` for the construction with
a trivial tag, under the translation `liftAdv` of queries and answers
(`nonceRealGame_eq`, `nonceIdealGame_eq`); `AEAD.NonceBased.indcpa_advantage_eq` gives
the equality. Its reduction also queries `(n, 0)` for the one-time key of the trivial
tag, so it asks at most `q(ℓ+1)` queries.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.CTRINDCPA

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.CBCINDCPA
open scoped ENNReal

/-! ## CTR$ encryption -/

section Random

variable {B D N : Type} [CryptoWord B] [DecidableEq D] [Fintype N] [Nonempty N]

/-- The adversary computing `g` of the blocks `mᵢ ⊕ uᵢ` of `ms`, where `uᵢ` is the answer
to the query `c i`, starting at index `i`. -/
def ctrBlocksAdv {X : Type} (c : ℕ → D) (g : List B → X) : ℕ → List B → OracleAdv D B X
  | _, [] => .ret (g [])
  | i, m :: ms => .query (c i) fun u =>
      ctrBlocksAdv c (fun cs => g (CryptoWord.wxor m u :: cs)) (i + 1) ms

/-- CTR$ encryption of `M` under `f` with counter blocks `ctr`: a uniform IV `s` with the
blocks `mᵢ ⊕ f (ctr s i)`. -/
noncomputable def ctrEncrypt (f : D → B) (ctr : N → ℕ → D) (M : List B) : PMF (N × List B) :=
  (PMF.uniformFintype N).map fun s =>
    (s, AEAD.NonceBased.keystreamXor (fun i => f (ctr s i)) 0 M)

variable (N) in
/-- A uniform IV with `n` uniform blocks. -/
noncomputable def randIVCiphertext (n : ℕ) : PMF (N × List B) :=
  (PMF.uniformFintype N).bind fun s => (randBlocks n).map (s, ·)

/-! ### Games -/

variable {K : Type} [Fintype K] [Nonempty K] {ℓ : ℕ}

/-- The CTR$ encryption oracle under `F k` on messages of at most `ℓ` blocks. -/
noncomputable def ctrEncOracle (F : K → D → B) (ctr : N → ℕ → D) (k : K) (_ : Unit)
    (M : Msg B ℓ) : PMF ((N × List B) × Unit) :=
  (ctrEncrypt (F k) ctr M.1).map fun c => (c, ())

variable (N) in
/-- The oracle answering a message with a uniform IV and as many uniform blocks. -/
noncomputable def ctrRandOracle (_ : Unit) (M : Msg B ℓ) : PMF ((N × List B) × Unit) :=
  (randIVCiphertext N M.1.length).map fun c => (c, ())

/-- CTR$ real game: sample a key, then run `A` against the CTR$ encryption oracle. -/
noncomputable def ctrRealGame (F : K → D → B) (ctr : N → ℕ → D)
    (A : OracleAdv (Msg B ℓ) (N × List B) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (OracleAdv.run (ctrEncOracle F ctr k) A ()).map Prod.fst)

/-- CTR$ random game: run `A` against uniform ciphertexts. -/
noncomputable def ctrRandGame (A : OracleAdv (Msg B ℓ) (N × List B) Bool) : SPComp Bool :=
  liftPMF ((OracleAdv.run (ctrRandOracle N) A ()).map Prod.fst)

/-- Real-or-random IND-CPA advantage of `A` against CTR$ over `F` with counter blocks
`ctr`. -/
noncomputable def CTR_ROR_Advantage (F : K → D → B) (ctr : N → ℕ → D)
    (A : OracleAdv (Msg B ℓ) (N × List B) Bool) : ℝ≥0∞ :=
  Advantage (ctrRealGame F ctr A) (ctrRandGame A)

/-! ### The reduction -/

/-- One CTR$ encryption of `M` with oracle queries for the keystream: sample the IV `s`,
then query the oracle at `ctr s 0, …, ctr s (|M|-1)`. -/
noncomputable def ctrEncAdv (ctr : N → ℕ → D) (M : Msg B ℓ) : OracleAdv D B (N × List B) :=
  .rand (PMF.uniformFintype N) fun s => ctrBlocksAdv (ctr s) (fun cs => (s, cs)) 0 M.1

/-- **Reduction** from real-or-random CTR$ to the PRF games of the keyed function: run
`A` once, answering each encryption query with `ctrEncAdv` (at most `ℓ` oracle queries
each), and output the output of `A`. -/
noncomputable def ctrRorAdv (ctr : N → ℕ → D) (A : OracleAdv (Msg B ℓ) (N × List B) Bool) :
    OracleAdv D B Bool :=
  OracleAdv.subst (ctrEncAdv ctr) A

/-! ### CTR$ with a per-query counter function

A query `x : Q` carries the message `msg x` and selects the counter function `ctr x`: its
encryption samples a uniform IV `s` and uses the counter blocks `ctr x s 0, ctr x s 1, …`.
For queries `(c, M) : C × Msg B ℓ` with `ctr x = ctr' x.1`, the context `c` is chosen by the
adversary with each query (the nonce of AES-GCM-SIV). The CTR$ game above is the case
`Q = Msg B ℓ`, `msg = id` and a constant `ctr`: `ctrEncOracle F ctr`, `ctrRealGame F ctr`,
`ctrEncAdv ctr` and `ctrRorAdv ctr` are by definition `ctxEncOracle F (fun _ => ctr) id`,
`ctxRealGame F (fun _ => ctr) id`, `ctxEncAdv (fun _ => ctr) id` and
`ctxRorAdv (fun _ => ctr) id`. -/

variable {Q : Type}

/-- The CTR$ encryption oracle under `F k` answering a query `x` with the encryption of
`msg x` over the counter blocks `ctr x`. -/
noncomputable def ctxEncOracle (F : K → D → B) (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ)
    (k : K) (_ : Unit) (x : Q) : PMF ((N × List B) × Unit) :=
  (ctrEncrypt (F k) (ctr x) (msg x).1).map fun c => (c, ())

variable (N) in
/-- The oracle answering a query `x` with a uniform IV and `|msg x|` uniform blocks. -/
noncomputable def ctxRandOracle (msg : Q → Msg B ℓ) (_ : Unit) (x : Q) :
    PMF ((N × List B) × Unit) :=
  (randIVCiphertext N (msg x).1.length).map fun c => (c, ())

/-- Real game of CTR$ with per-query counter functions: sample a key, then run `A` against
`ctxEncOracle`. -/
noncomputable def ctxRealGame (F : K → D → B) (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ)
    (A : OracleAdv Q (N × List B) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (OracleAdv.run (ctxEncOracle F ctr msg k) A ()).map Prod.fst)

/-- Random game of CTR$ with per-query counter functions: run `A` against uniform
ciphertexts. -/
noncomputable def ctxRandGame (msg : Q → Msg B ℓ) (A : OracleAdv Q (N × List B) Bool) :
    SPComp Bool :=
  liftPMF ((OracleAdv.run (ctxRandOracle N msg) A ()).map Prod.fst)

/-- Real-or-random IND-CPA advantage of `A` against CTR$ over `F` with the counter blocks
`ctr x` and the message `msg x` of each query `x`. -/
noncomputable def CTRCtx_ROR_Advantage (F : K → D → B) (ctr : Q → N → ℕ → D)
    (msg : Q → Msg B ℓ) (A : OracleAdv Q (N × List B) Bool) : ℝ≥0∞ :=
  Advantage (ctxRealGame F ctr msg A) (ctxRandGame msg A)

/-- One CTR$ encryption of the query `x` with oracle queries for the keystream: sample the
IV `s`, then query the oracle at `ctr x s 0, …, ctr x s (|msg x|-1)`. -/
noncomputable def ctxEncAdv (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (x : Q) :
    OracleAdv D B (N × List B) :=
  .rand (PMF.uniformFintype N) fun s => ctrBlocksAdv (ctr x s) (fun cs => (s, cs)) 0 (msg x).1

/-- **Reduction** from real-or-random CTR$ with per-query counter functions to the PRF
games of the keyed function: run `A` once, answering each query with `ctxEncAdv` (at most
`ℓ` oracle queries each), and output the output of `A`. -/
noncomputable def ctxRorAdv (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ)
    (A : OracleAdv Q (N × List B) Bool) : OracleAdv D B Bool :=
  OracleAdv.subst (ctxEncAdv ctr msg) A

omit [DecidableEq D] in
theorem isQueryBound_ctrBlocksAdv {X : Type} (c : ℕ → D) (g : List B → X) (i : ℕ)
    (ms : List B) : (ctrBlocksAdv c g i ms).IsQueryBound ms.length := by
  induction ms generalizing i g <;> query_bound

omit [DecidableEq D] in
theorem isQueryBound_ctxEncAdv (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (x : Q) :
    (ctxEncAdv ctr msg x).IsQueryBound ℓ :=
  fun _ => (isQueryBound_ctrBlocksAdv _ _ 0 (msg x).1).mono (msg x).2

omit [DecidableEq D] in
/-- With `A` asking at most `q` queries, `ctxRorAdv ctr msg A` asks at most `qℓ` oracle
queries. -/
theorem isQueryBound_ctxRorAdv (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ)
    {A : OracleAdv Q (N × List B) Bool} {q : ℕ} (hA : A.IsQueryBound q) :
    (ctxRorAdv ctr msg A).IsQueryBound (q * ℓ) := by
  query_bound [OracleAdv.isQueryBound_subst, isQueryBound_ctxEncAdv]

omit [DecidableEq D] in
theorem isQueryBound_ctrEncAdv (ctr : N → ℕ → D) (M : Msg B ℓ) :
    (ctrEncAdv ctr M).IsQueryBound ℓ :=
  isQueryBound_ctxEncAdv (fun _ => ctr) id M

omit [DecidableEq D] in
/-- With `A` asking at most `q` encryption queries, `ctrRorAdv ctr A` asks at most `qℓ`
oracle queries. -/
theorem isQueryBound_ctrRorAdv (ctr : N → ℕ → D) {A : OracleAdv (Msg B ℓ) (N × List B) Bool}
    {q : ℕ} (hA : A.IsQueryBound q) : (ctrRorAdv ctr A).IsQueryBound (q * ℓ) :=
  isQueryBound_ctxRorAdv (fun _ => ctr) id hA

omit [DecidableEq D] [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] in
theorem run_keyed_ctrBlocksAdv {X : Type} (F : K → D → B) (k : K) (c : ℕ → D)
    (g : List B → X) (i : ℕ) (ms : List B) (u : Unit) :
    OracleAdv.run (keyedOracle F k) (ctrBlocksAdv c g i ms) u =
      PMF.pure (g (AEAD.NonceBased.keystreamXor (fun j => F k (c j)) i ms), ()) := by
  induction ms generalizing i g with
  | nil => rfl
  | cons m ms ih =>
    simp only [ctrBlocksAdv, OracleAdv.run_query, keyedOracle, PMF.pure_bind, ih]
    rfl

omit [DecidableEq D] in
/-- The real game of CTR$ with per-query counter functions is the real PRF game of `F`
against `ctxRorAdv ctr msg A`. -/
theorem ctxRealGame_eq (F : K → D → B) (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ)
    (A : OracleAdv Q (N × List B) Bool) :
    ctxRealGame F ctr msg A = realGame F (ctxRorAdv ctr msg A) := by
  unfold ctxRealGame realGame ctxRorAdv
  congr 1
  refine congrArg _ (funext fun k => ?_)
  rw [OracleAdv.run_subst]
  congr 2
  funext u x
  simp only [ctxEncAdv, OracleAdv.run_rand, run_keyed_ctrBlocksAdv, ctxEncOracle, ctrEncrypt,
    PMF.map_comp, Function.comp_def]
  rw [← PMF.bind_pure_comp]
  rfl

omit [DecidableEq D] in
/-- The real game of CTR$ is the real PRF game of `F` against `ctrRorAdv ctr A`. -/
theorem ctrRealGame_eq (F : K → D → B) (ctr : N → ℕ → D)
    (A : OracleAdv (Msg B ℓ) (N × List B) Bool) :
    ctrRealGame F ctr A = realGame F (ctrRorAdv ctr A) :=
  ctxRealGame_eq F (fun _ => ctr) id A

omit [DecidableEq D] [Fintype N] [Nonempty N] in
theorem run_fresh_ctrBlocksAdv {X : Type} (c : ℕ → D) (g : List B → X) (i : ℕ)
    (ms : List B) :
    OracleAdv.run freshOracle (ctrBlocksAdv c g i ms) () =
      (randBlocks ms.length).map fun cs => (g cs, ()) := by
  induction ms generalizing i g with
  | nil => simp [ctrBlocksAdv, randBlocks, PMF.pure_map]
  | cons m ms ih =>
    let e : B ≃ B := ⟨fun u => CryptoWord.wxor m u, fun u => CryptoWord.wxor m u,
      CryptoWord.wxor_left_cancel m, CryptoWord.wxor_left_cancel m⟩
    have he : (PMF.uniformFintype B).map (fun u => CryptoWord.wxor m u) =
        PMF.uniformFintype B := PMF.uniformFintype_map_equiv e
    simp only [ctrBlocksAdv, OracleAdv.run_query, freshOracle, PMF.bind_map, Function.comp_def,
      ih, randBlocks, List.length_cons, PMF.map_bind, PMF.map_comp]
    conv_rhs => rw [← he, PMF.bind_map]
    rfl

omit [DecidableEq D] in
/-- The random game of CTR$ with per-query counter functions is the run of
`ctxRorAdv ctr msg A` against fresh answers. -/
theorem run_ctxRandOracle_eq (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ)
    (A : OracleAdv Q (N × List B) Bool) :
    OracleAdv.run (ctxRandOracle N msg) A () =
      OracleAdv.run freshOracle (ctxRorAdv ctr msg A) () := by
  unfold ctxRorAdv
  rw [OracleAdv.run_subst]
  congr 1
  funext u x
  cases u
  simp only [ctxEncAdv, OracleAdv.run_rand, run_fresh_ctrBlocksAdv, ctxRandOracle,
    randIVCiphertext, PMF.map_bind, PMF.map_comp, Function.comp_def]

omit [DecidableEq D] in
/-- The random game of CTR$ is the run of `ctrRorAdv ctr A` against fresh answers. -/
theorem run_ctrRandOracle_eq (ctr : N → ℕ → D) (A : OracleAdv (Msg B ℓ) (N × List B) Bool) :
    OracleAdv.run (ctrRandOracle N) A () = OracleAdv.run freshOracle (ctrRorAdv ctr A) () :=
  run_ctxRandOracle_eq (fun _ => ctr) id A

/-! ### The flag probability of CTR$ against fresh answers -/

omit [DecidableEq D] in
/-- The counter blocks `c i, c (i+1), …, c (i+n-1)`. -/
def ctrInputs (c : ℕ → D) (i n : ℕ) : List D :=
  (List.range n).map fun j => c (i + j)

/-- `repeats ks ds`: some query of `ds` is in `ks` or repeats an earlier query of `ds`. -/
def repeats : List D → List D → Bool
  | _, [] => false
  | ks, d :: ds => decide (d ∈ ks) || repeats (d :: ks) ds

omit [DecidableEq D] in
theorem ctrInputs_succ (c : ℕ → D) (i n : ℕ) :
    ctrInputs c i (n + 1) = c i :: ctrInputs c (i + 1) n := by
  unfold ctrInputs
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, add_zero, List.map_map, Function.comp_def, List.cons.injEq, true_and]
  exact List.map_congr_left fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem exists_mem_of_repeats (ks ds : List D) (h : repeats ks ds = true) :
    (∃ d ∈ ds, d ∈ ks) ∨ ¬ ds.Nodup := by
  induction ds generalizing ks with
  | nil => simp [repeats] at h
  | cons d ds ih =>
    simp only [repeats, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl ⟨d, List.mem_cons_self, h⟩
    · rcases ih _ h with ⟨d', hd', hk⟩ | hnd
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr fun hnd => (List.nodup_cons.mp hnd).1 hd'
        · exact Or.inl ⟨d', List.mem_cons_of_mem _ hd', hk⟩
      · exact Or.inr fun h' => hnd (List.nodup_cons.mp h').2

omit [Fintype N] [Nonempty N] in
/-- The flag after the queries of `ctrBlocksAdv c g i ms` against fresh answers is the
initial flag or a repeat among the counter blocks. -/
theorem flag_run_keysFlag_ctrBlocksAdv {X : Type} (c : ℕ → D) (g : List B → X) (i : ℕ)
    (ms : List B) (ks : List D) (b : Bool) :
    ∀ x ∈ (OracleAdv.run keysFlagOracle (ctrBlocksAdv c g i ms) (ks, b)).support,
      x.2.2 = (b || repeats ks (ctrInputs c i ms.length)) := by
  induction ms generalizing i g ks b with
  | nil =>
    intro x hx
    simp only [ctrBlocksAdv, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simp [ctrInputs, repeats]
  | cons m ms ih =>
    intro x hx
    simp only [ctrBlocksAdv, OracleAdv.run_query, keysFlagOracle, PMF.bind_map, Function.comp_def,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨r, -, hr⟩ := hx
    grind [List.length_cons, ctrInputs_succ, repeats, Bool.or_assoc]

omit [Fintype N] [Nonempty N] in
theorem length_run_keysFlag_ctrBlocksAdv {X : Type} (c : ℕ → D) (g : List B → X) (i : ℕ)
    (ms : List B) (ks : List D) (b : Bool) :
    ∀ x ∈ (OracleAdv.run keysFlagOracle (ctrBlocksAdv c g i ms) (ks, b)).support,
      x.2.1.length = ks.length + ms.length := by
  induction ms generalizing i g ks b with
  | nil =>
    intro x hx
    simp only [ctrBlocksAdv, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simp
  | cons m ms ih =>
    intro x hx
    simp only [ctrBlocksAdv, OracleAdv.run_query, keysFlagOracle, PMF.bind_map, Function.comp_def,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨r, -, hr⟩ := hx
    rw [ih _ _ _ _ x hr]
    simp only [List.length_cons]
    omega

theorem length_run_keysFlag_ctxEncAdv (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (x₀ : Q)
    (ks : List D) :
    ∀ x ∈ (OracleAdv.run keysFlagOracle (ctxEncAdv ctr msg x₀) (ks, false)).support,
      x.2.1.length ≤ ks.length + ℓ := by
  intro x hx
  simp only [ctxEncAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
  obtain ⟨s, -, hs⟩ := hx
  rw [length_run_keysFlag_ctrBlocksAdv _ _ _ _ _ _ x hs]
  exact Nat.add_le_add_left (msg x₀).2 _

theorem length_run_keysFlag_ctrEncAdv (ctr : N → ℕ → D) (M : Msg B ℓ) (ks : List D) :
    ∀ x ∈ (OracleAdv.run keysFlagOracle (ctrEncAdv ctr M) (ks, false)).support,
      x.2.1.length ≤ ks.length + ℓ :=
  length_run_keysFlag_ctxEncAdv (fun _ => ctr) id M ks

omit [CryptoWord B] [Nonempty N] in
/-- An injective map has at most one preimage of each value. -/
theorem card_fiber_le_one_of_injective {f : N → D} (hf : Function.Injective f) (d : D) :
    (Finset.univ.filter fun s => f s = d).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ ha _ hb =>
    hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

omit [CryptoWord B] in
/-- For a uniform `s` and a map `f` with at most `m` preimages of each value, `f s` is in
`ks` with probability at most `m |ks| / |N|`. -/
theorem uniform_mem_le_of_card_fiber (f : N → D) (m : ℕ)
    (hf : ∀ d, (Finset.univ.filter fun s => f s = d).card ≤ m) (ks : List D) :
    (PMF.uniformFintype N).toOuterMeasure {s | f s ∈ ks} ≤
      ((m * ks.length : ℕ) : ℝ≥0∞) / Fintype.card N := by
  classical
  rw [PMF.toOuterMeasure_uniformFintype_apply]
  gcongr
  rw [Fintype.card_subtype]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := f) (t := ks.toFinset)
    (fun s hs => ?_) m
    (fun d _ => le_trans (Finset.card_le_card fun s hs => ?_) (hf d))).trans
    (Nat.mul_le_mul_left m (List.toFinset_card_le _))
  · simpa using hs
  · simp_all

omit [CryptoWord B] in
/-- For a uniform IV `s` and a counter position `j` at which the counter block determines
the IV, the counter block is in `ks` with probability at most `|ks| / |N|`. -/
theorem uniform_ctr_mem_le (ctr : N → ℕ → D) (j : ℕ) (hj : Function.Injective fun s => ctr s j)
    (ks : List D) :
    (PMF.uniformFintype N).toOuterMeasure {s | ctr s j ∈ ks} ≤
      (ks.length : ℝ≥0∞) / Fintype.card N := by
  have h := uniform_mem_le_of_card_fiber (fun s => ctr s j) 1
    (card_fiber_le_one_of_injective hj) ks
  rwa [one_mul] at h

/-- One CTR$ encryption of a query `x` against fresh answers sets the flag from an
unflagged state with queries `ks` with probability at most `m ℓ |ks| / |N|`, provided that
the counter blocks `ctr x s i`, `i < ℓ`, of one IV `s` are distinct (`hdist`) and that at
every position `j < ℓ` each counter block is the `j`-th block of at most `m` IVs
(`hfib`). -/
theorem run_keysFlag_ctxEncAdv_flag_le (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (x₀ : Q)
    (m : ℕ) (hfib : ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr x₀ s j = d).card ≤ m)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr x₀ s i = ctr x₀ s j → i = j) (ks : List D) :
    (OracleAdv.run keysFlagOracle (ctxEncAdv ctr msg x₀) (ks, false)).toOuterMeasure
        {x | x.2.2 = true} ≤ ((m * (ℓ * ks.length) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  set M := msg x₀
  set S : Set N := {s | ∃ j ∈ Finset.range ℓ, ctr x₀ s j ∈ ks}
  have hpt : ∀ s, (OracleAdv.run keysFlagOracle
      (ctrBlocksAdv (ctr x₀ s) (fun cs => (s, cs)) 0 M.1)
      (ks, false)).toOuterMeasure {x | x.2.2 = true} ≤ S.indicator 1 s := by
    intro s
    by_cases hb : repeats ks (ctrInputs (ctr x₀ s) 0 M.1.length) = true
    · refine (toOuterMeasure_le_one _ _).trans_eq ?_
      rcases exists_mem_of_repeats _ _ hb with ⟨d, hd, hk⟩ | hnd
      · simp only [ctrInputs, List.mem_map, List.mem_range, zero_add] at hd
        obtain ⟨j, hj, rfl⟩ := hd
        rw [Set.indicator_of_mem
          (show s ∈ S from ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le hj M.2), hk⟩)]
        rfl
      · refine absurd (List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range) hnd
        have hM := M.2
        simp only [List.mem_range] at hi hj
        grind
    · refine le_trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)) zero_le
      rw [Set.disjoint_left]
      intro x hx hflag
      have h := flag_run_keysFlag_ctrBlocksAdv _ _ _ _ _ _ x hx
      change x.2.2 = true at hflag
      rw [hflag, Bool.false_or] at h
      simp_all
  rw [ctxEncAdv, OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
  calc ∑' s, PMF.uniformFintype N s *
        (OracleAdv.run keysFlagOracle (ctrBlocksAdv (ctr x₀ s) (fun cs => (s, cs)) 0 M.1)
          (ks, false)).toOuterMeasure {x | x.2.2 = true}
      ≤ ∑' s, PMF.uniformFintype N s * S.indicator 1 s :=
        ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hpt s) _
    _ = (PMF.uniformFintype N).toOuterMeasure
          (⋃ j ∈ Finset.range ℓ, {s | ctr x₀ s j ∈ ks}) := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun s => ?_
        have hS : S = ⋃ j ∈ Finset.range ℓ, {s | ctr x₀ s j ∈ ks} := by ext; simp [S]
        rw [← hS]
        by_cases hs : s ∈ S <;> simp [hs]
    _ ≤ ∑ j ∈ Finset.range ℓ,
          (PMF.uniformFintype N).toOuterMeasure {s | ctr x₀ s j ∈ ks} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range ℓ, ((m * ks.length : ℕ) : ℝ≥0∞) / Fintype.card N :=
        Finset.sum_le_sum fun j hj => uniform_mem_le_of_card_fiber (fun s => ctr x₀ s j) m
          (hfib j (Finset.mem_range.mp hj)) ks
    _ = _ := by
        simp [Finset.sum_const, ENNReal.div_eq_inv_mul]
        ring

/-- One CTR$ encryption query against fresh answers sets the flag from an unflagged state
with queries `ks` with probability at most `ℓ |ks| / |N|`. -/
theorem run_keysFlag_ctrEncAdv_flag_le (ctr : N → ℕ → D)
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j) (M : Msg B ℓ)
    (ks : List D) :
    (OracleAdv.run keysFlagOracle (ctrEncAdv ctr M) (ks, false)).toOuterMeasure
        {x | x.2.2 = true} ≤ ((ℓ * ks.length : ℕ) : ℝ≥0∞) / Fintype.card N := by
  have h := run_keysFlag_ctxEncAdv_flag_le (fun _ => ctr) id M 1
    (fun j hj => card_fiber_le_one_of_injective (hinj j hj)) hdist ks
  rw [one_mul] at h
  exact h

/-- **Random function to random ciphertexts, per-query counter functions.** Let the
counter blocks `ctr x s i`, `i < ℓ`, of one query `x` and IV `s` be distinct (`hdist`), and
let each counter block be the `j`-th block of query `x` for at most `m` IVs (`hfib`), for
positions `j < ℓ`. For an adversary asking at most `q` queries of at most `ℓ` blocks, CTR$
over the lazy random function is at advantage at most `m ℓ² · q(q-1)/2 / |N|` from uniform
ciphertexts. -/
theorem advantage_rfGame_ctxRorAdv_le (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (m : ℕ)
    (hfib : ∀ x, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr x s j = d).card ≤ m)
    (hdist : ∀ x s i j, i < ℓ → j < ℓ → ctr x s i = ctr x s j → i = j)
    (A : OracleAdv Q (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (rfGame (ctxRorAdv ctr msg A)) (ctxRandGame msg A) ≤
      ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  set p₁ := OracleAdv.run repFlagOracle (ctxRorAdv ctr msg A) ([], false)
  set p₂ := OracleAdv.run freshFlagOracle (ctxRorAdv ctr msg A) ([], false)
  have hagree : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := fun a t =>
    OracleAdv.run_apply_flag_false_eq _ _ repFlagOracle_apply_true_false
      freshFlagOracle_apply_true_false repFlagOracle_apply_false_eq _ _ a t
  have hreal : prTrue (rfGame (ctxRorAdv ctr msg A)) Heap.empty =
      p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
    unfold rfGame
    rw [← OracleAdv.run_map_state repFlagOracle rfOracle Prod.fst repFlagOracle_map _ ([], false),
      PMF.map_comp, prTrue_liftPMF_map]
    rfl
  have hideal : prTrue (ctxRandGame msg A) Heap.empty =
      p₂.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
    unfold ctxRandGame
    rw [run_ctxRandOracle_eq ctr, ← OracleAdv.run_map_state freshFlagOracle freshOracle
      (fun _ => ()) freshFlagOracle_map _ ([], false), PMF.map_comp, prTrue_liftPMF_map]
    rfl
  have hflag : p₂.toOuterMeasure {x | x.2.2 = true} ≤
      ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N := by
    have hmap := OracleAdv.run_map_state freshFlagOracle keysFlagOracle
      (fun s : List (D × B) × Bool => (s.1.map Prod.fst, s.2)) freshFlagOracle_map_keys
      (ctxRorAdv ctr msg A) ([], false)
    have h1 : p₂.toOuterMeasure {x | x.2.2 = true} =
        (OracleAdv.run keysFlagOracle (ctxRorAdv ctr msg A) ([], false)).toOuterMeasure
          {x | x.2.2 = true} := by
      rw [← List.map_nil (f := (Prod.fst : D × B → D)), ← hmap, PMF.toOuterMeasure_map_apply]
      rfl
    rw [h1, ctxRorAdv, OracleAdv.run_subst]
    have hmono : Monotone fun L : ℕ => ((m * (ℓ * L) : ℕ) : ℝ≥0∞) / Fintype.card N := by
      intro a b hab
      simp only
      gcongr
    refine (run_flag_le_of_step _ List.length ℓ _ hmono
      (fun t x => run_keysFlag_ctxEncAdv_flag_le ctr msg x m (hfib x) (hdist x) t)
      (fun t x => length_run_keysFlag_ctxEncAdv ctr msg x t) A q hA []).trans_eq ?_
    have e : ∀ i, m * (ℓ * (([] : List D).length + i * ℓ)) = m * (ℓ * ℓ) * i := fun i => by
      simp only [List.length_nil, zero_add]
      ring
    simp only [e, ENNReal.div_eq_inv_mul, ← Finset.mul_sum, ← Nat.cast_sum]
    rw [← Finset.mul_sum, CatCrypt.Prob.BirthdayBound.gauss_sum_nat, Nat.mul_assoc]
  simp only [Advantage, hreal, hideal]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · calc p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)}
        ≤ p₂.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
            p₂.toOuterMeasure {x | x.2.2 = true} :=
          toOuterMeasure_le_add_flag p₁ p₂ hagree _
      _ ≤ _ := add_le_add le_rfl hflag
  · calc p₂.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)}
        ≤ p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
            p₁.toOuterMeasure {x | x.2.2 = true} :=
          toOuterMeasure_le_add_flag p₂ p₁ (fun a t => (hagree a t).symm) _
      _ = p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} +
            p₂.toOuterMeasure {x | x.2.2 = true} := by
          rw [toOuterMeasure_flag_eq p₁ p₂ hagree]
      _ ≤ _ := add_le_add le_rfl hflag

/-- **Random function to random ciphertexts.** For an adversary asking at most `q`
queries of at most `ℓ` blocks, CTR$ over the lazy random function is at advantage at most
`ℓ² · q(q-1)/2 / |N|` from uniform ciphertexts. -/
theorem advantage_rfGame_ctrRorAdv_le (ctr : N → ℕ → D)
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (A : OracleAdv (Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (rfGame (ctrRorAdv ctr A)) (ctrRandGame A) ≤
      ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  have h := advantage_rfGame_ctxRorAdv_le (fun _ => ctr) id 1
    (fun _ j hj => card_fiber_le_one_of_injective (hinj j hj)) (fun _ => hdist) A q hA
  rw [one_mul] at h
  exact h

/-! ### The bounds with per-query counter functions -/

/-- **CTR$ with per-query counter functions is real-or-random IND-CPA secure over a PRF.**
Let the counter blocks `ctr x s i`, `i < ℓ`, of one query `x` and IV `s` be distinct
(`hdist`), and let each counter block be the `j`-th block of query `x` for at most `m` IVs
(`hfib`), for positions `j < ℓ`. For a keyed function `F` and an adversary asking at most
`q` queries of at most `ℓ` blocks, the real-or-random advantage is at most the PRF
advantage of `F` against `ctxRorAdv ctr msg A`, which runs `A` once and asks at most `qℓ`
queries, plus the counter-overlap term `m ℓ² · q(q-1)/2 / |N|`. -/
theorem ctx_ror_bound (F : K → D → B) (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (m : ℕ)
    (hfib : ∀ x, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr x s j = d).card ≤ m)
    (hdist : ∀ x s i j, i < ℓ → j < ℓ → ctr x s i = ctr x s j → i = j)
    (A : OracleAdv Q (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTRCtx_ROR_Advantage F ctr msg A ≤
      PRF_q_Advantage F (ctxRorAdv ctr msg A) +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  unfold CTRCtx_ROR_Advantage PRF_q_Advantage
  rw [ctxRealGame_eq]
  exact (advantage_triangle _ (rfGame (ctxRorAdv ctr msg A)) _).trans
    (add_le_add le_rfl (advantage_rfGame_ctxRorAdv_le ctr msg m hfib hdist A q hA))

/-- **CTR$ with per-query counter functions over a PRP.** `ctx_ror_bound` with the PRP
advantage of `F` against `ctxRorAdv ctr msg A` and the PRP/PRF switching term for `qℓ`
queries, `qℓ(qℓ-1)/2 / |B|`. -/
theorem ctx_ror_bound_prp (F : K → D → B) (ctr : Q → N → ℕ → D) (msg : Q → Msg B ℓ) (m : ℕ)
    (hfib : ∀ x, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr x s j = d).card ≤ m)
    (hdist : ∀ x s i j, i < ℓ → j < ℓ → ctr x s i = ctr x s j → i = j)
    (A : OracleAdv Q (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTRCtx_ROR_Advantage F ctr msg A ≤
      PRP_q_Advantage F (ctxRorAdv ctr msg A) +
        ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N :=
  (ctx_ror_bound F ctr msg m hfib hdist A q hA).trans
    (add_le_add (PRF_q_Advantage_le F _ _ (isQueryBound_ctxRorAdv ctr msg hA)) le_rfl)

/-- **CTR$ with an adversary-chosen context.** Each query `(c, M)` carries a context
`c : C` (for AES-GCM-SIV, the nonce) and a message `M` of at most `ℓ` blocks; its
encryption samples a uniform IV `s` and uses the counter blocks `ctr c s 0, ctr c s 1, …`.
Let the counter blocks of one context and IV be distinct (`hdist`) and let each counter
block be the `j`-th block under context `c` for at most `m` IVs (`hfib`; `m = 2` for a
counter map that fixes one bit of the IV). For an adversary asking at most `q` queries, the
real-or-random advantage is at most the PRF advantage of `F` against the reduction plus
`m ℓ² · q(q-1)/2 / |N|`. -/
theorem ctr_ctx_ror_bound {C : Type} (F : K → D → B) (ctr : C → N → ℕ → D) (m : ℕ)
    (hfib : ∀ c, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr c s j = d).card ≤ m)
    (hdist : ∀ c s i j, i < ℓ → j < ℓ → ctr c s i = ctr c s j → i = j)
    (A : OracleAdv (C × Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTRCtx_ROR_Advantage F (fun x => ctr x.1) Prod.snd A ≤
      PRF_q_Advantage F (ctxRorAdv (fun x => ctr x.1) Prod.snd A) +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N :=
  (ctx_ror_bound F (fun x : C × Msg B ℓ => ctr x.1) Prod.snd m (fun x => hfib x.1)
    (fun x => hdist x.1) A q hA :)

/-- **CTR$ with an adversary-chosen context over a PRP.** `ctr_ctx_ror_bound` with the PRP
advantage and the PRP/PRF switching term for `qℓ` queries. -/
theorem ctr_ctx_ror_bound_prp {C : Type} (F : K → D → B) (ctr : C → N → ℕ → D) (m : ℕ)
    (hfib : ∀ c, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr c s j = d).card ≤ m)
    (hdist : ∀ c s i j, i < ℓ → j < ℓ → ctr c s i = ctr c s j → i = j)
    (A : OracleAdv (C × Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTRCtx_ROR_Advantage F (fun x => ctr x.1) Prod.snd A ≤
      PRP_q_Advantage F (ctxRorAdv (fun x => ctr x.1) Prod.snd A) +
        ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N :=
  (ctx_ror_bound_prp F (fun x : C × Msg B ℓ => ctr x.1) Prod.snd m (fun x => hfib x.1)
    (fun x => hdist x.1) A q hA :)

/-! ### The bounds -/

/-- **CTR$ is real-or-random IND-CPA secure over a PRF.** Let the counter blocks of one
IV be distinct (`hdist`) and let the `j`-th counter block determine the IV (`hinj`), for
positions below `ℓ`. For a keyed function `F` and an adversary asking at most `q`
encryption queries of at most `ℓ` blocks, the real-or-random advantage is at most the
PRF advantage of `F` against `ctrRorAdv ctr A`, which runs `A` once and asks at most
`qℓ` queries, plus the counter-overlap term `ℓ² · q(q-1)/2 / |N|`. -/
theorem ctr_ror_bound (F : K → D → B) (ctr : N → ℕ → D)
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (A : OracleAdv (Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTR_ROR_Advantage F ctr A ≤
      PRF_q_Advantage F (ctrRorAdv ctr A) +
        ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  unfold CTR_ROR_Advantage PRF_q_Advantage
  rw [ctrRealGame_eq]
  exact (advantage_triangle _ (rfGame (ctrRorAdv ctr A)) _).trans
    (add_le_add le_rfl (advantage_rfGame_ctrRorAdv_le ctr hinj hdist A q hA))

/-- **CTR$ is real-or-random IND-CPA secure over a PRP.** `ctr_ror_bound` with the PRP
advantage of `F` against `ctrRorAdv ctr A` and the PRP/PRF switching term for `qℓ`
queries, `qℓ(qℓ-1)/2 / |B|`. -/
theorem ctr_ror_bound_prp (F : K → D → B) (ctr : N → ℕ → D)
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (A : OracleAdv (Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTR_ROR_Advantage F ctr A ≤
      PRP_q_Advantage F (ctrRorAdv ctr A) +
        ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B +
        ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card N :=
  (ctr_ror_bound F ctr hinj hdist A q hA).trans
    (add_le_add (PRF_q_Advantage_le F _ _ (isQueryBound_ctrRorAdv ctr hA)) le_rfl)

/-! ### Message lists chosen in advance -/

open QueryList in
/-- CTR$ encryptions of the messages `ms`, fixed in advance, under one uniform key. -/
noncomputable def ctrListReal (F : K → D → B) (ctr : N → ℕ → D) (ms : List (Msg B ℓ)) :
    SPComp (List (N × List B)) :=
  liftPMF ((PMF.uniformFintype K).bind fun k => answers (ctrEncOracle F ctr k) ms)

open QueryList in
/-- Uniform ciphertexts for the messages `ms`, fixed in advance. -/
noncomputable def ctrListRand (ms : List (Msg B ℓ)) : SPComp (List (N × List B)) :=
  liftPMF (answers (ctrRandOracle N) ms)

open QueryList in
/-- **CTR$ on a message list.** For messages `ms` fixed in advance and every distinguisher
`Dist` of the ciphertext list, the advantage is at most the PRF advantage of `F` against
`ctrRorAdv ctr (queryListAdv ms Dist)`, which asks at most `|ms| ℓ` queries, plus
`ℓ² · |ms|(|ms|-1)/2 / |N|`. -/
theorem ctr_list_bound (F : K → D → B) (ctr : N → ℕ → D)
    (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (ms : List (Msg B ℓ)) (Dist : List (N × List B) → SPComp Bool) :
    AdvantageA (ctrListReal F ctr ms) (ctrListRand ms) Dist ≤
      PRF_q_Advantage F (ctrRorAdv ctr (queryListAdv ms Dist)) +
        ((ℓ * ℓ * (ms.length * (ms.length - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  rw [ctrListReal, ctrListRand, advantageA_liftPMF_answers]
  exact ctr_ror_bound F ctr hinj hdist _ _ (isQueryBound_queryListAdv ms Dist)

omit [DecidableEq D] in
theorem ctrListReal_isPure (F : K → D → B) (ctr : N → ℕ → D) (ms : List (Msg B ℓ)) :
    SPComp.IsPure (ctrListReal F ctr ms) :=
  liftPMF_isPure _

omit [DecidableEq D] in
theorem ctrListRand_isPure (ms : List (Msg B ℓ)) :
    SPComp.IsPure (ctrListRand (N := N) ms) :=
  liftPMF_isPure _

end Random

/-! ## Nonce-based CTR -/

section Nonce

variable {K N B : Type} [Fintype K] [Nonempty K] [DecidableEq N] [CryptoWord B]

/-- A nonce-based query is refused when its nonce is in the log or its message has more
than `ℓ` blocks. -/
def NRefused (ℓ : ℕ) (log : List N) (d : N × List B) : Prop :=
  d.1 ∈ log ∨ ℓ < d.2.length

instance (ℓ : ℕ) (log : List N) (d : N × List B) : Decidable (NRefused ℓ log d) := by
  unfold NRefused; infer_instance

/-- The nonce-based CTR encryption oracle under key `k` with the log of nonces as state:
a query `(n, M)` that is not refused is answered with the blocks `mᵢ ⊕ F k (n, i)` for
`i = 1, …, |M|`. -/
noncomputable def nonceRealOracle (F : K → N × ℕ → B) (ℓ : ℕ) (k : K) (log : List N)
    (d : N × List B) : PMF (Option (List B) × List N) :=
  PMF.pure <| if NRefused ℓ log d then (none, log) else
    (some (AEAD.NonceBased.keystreamXor (fun i => F k (d.1, i)) 1 d.2), d.1 :: log)

omit [Fintype K] [Nonempty K] in
/-- The random nonce-based oracle: uniform blocks for every query that is not refused. -/
noncomputable def nonceIdealOracle (ℓ : ℕ) (log : List N) (d : N × List B) :
    PMF (Option (List B) × List N) :=
  if NRefused ℓ log d then PMF.pure (none, log) else
    (AEAD.NonceBased.unifList B d.2.length).map fun c => (some c, d.1 :: log)

/-- Nonce-based CTR real game: sample a key, then run `A` against the real oracle. -/
noncomputable def nonceRealGame (F : K → N × ℕ → B) (ℓ : ℕ)
    (A : OracleAdv (N × List B) (Option (List B)) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (OracleAdv.run (nonceRealOracle F ℓ k) A []).map Prod.fst)

omit [Fintype K] [Nonempty K] in
/-- Nonce-based CTR random game: run `A` against the random oracle. -/
noncomputable def nonceIdealGame (ℓ : ℕ) (A : OracleAdv (N × List B) (Option (List B)) Bool) :
    SPComp Bool :=
  liftPMF ((OracleAdv.run (nonceIdealOracle ℓ) A []).map Prod.fst)

/-- Real-or-random IND-CPA advantage of `A` against nonce-based CTR over `F` on messages
of at most `ℓ` blocks; the challenger refuses repeated nonces. -/
noncomputable def CTRN_ROR_Advantage (F : K → N × ℕ → B) (ℓ : ℕ)
    (A : OracleAdv (N × List B) (Option (List B)) Bool) : ℝ≥0∞ :=
  Advantage (nonceRealGame F ℓ A) (nonceIdealGame ℓ A)

omit [Fintype K] [Nonempty K] [DecidableEq N] in
/-- Nonce-based CTR as the stream-cipher construction of `AEAD.NonceBased` with trivial
associated data, hash key and tag. -/
noncomputable def ctrStreamMAC (F : K → N × ℕ → B) :
    AEAD.NonceBased.StreamMAC K N Unit B Unit Unit where
  prf := F
  otk := fun _ => ((), ())
  hash := fun _ _ _ => ()
  otk_uniform := by
    ext x
    have h₁ := PMF.tsum_coe ((PMF.uniformFintype B).map fun _ => ((), ()))
    have h₂ := PMF.tsum_coe (PMF.uniformFintype (Unit × Unit))
    rw [tsum_eq_single x fun y hy => absurd (Subsingleton.elim y x) hy] at h₁ h₂
    rw [h₁, h₂]

omit [Fintype K] [Nonempty K] [DecidableEq N] [CryptoWord B] in
/-- Translate a nonce-based CTR adversary to an adversary of `AEAD.NonceBased` with
trivial associated data and tag: queries `(n, M)` become `(n, (), M)`, and the tag of an
answer is dropped. -/
def liftAdv {α : Type} :
    OracleAdv (N × List B) (Option (List B)) α → OracleAdv (N × Unit × List B) (Option (List B × Unit)) α
  | .ret a => .ret a
  | .rand p k => .rand p fun b => liftAdv (k b)
  | .query d k => .query (d.1, (), d.2) fun r => liftAdv (k (r.map Prod.fst))

omit [Fintype K] [Nonempty K] [DecidableEq N] [CryptoWord B] in
theorem run_liftAdv {α S : Type}
    (O : S → N × Unit × List B → PMF (Option (List B × Unit) × S))
    (A : OracleAdv (N × List B) (Option (List B)) α) (s : S) :
    OracleAdv.run O (liftAdv A) s =
      OracleAdv.run (fun s d => (O s (d.1, (), d.2)).map (Prod.map (Option.map Prod.fst) id)) A s := by
  induction A generalizing s with
  | ret a => rfl
  | rand p k ih => simp only [liftAdv, OracleAdv.run_rand, ih]
  | query d k ih =>
    simp only [liftAdv, OracleAdv.run_query, ih, PMF.bind_map]
    rfl

omit [Fintype K] [Nonempty K] [DecidableEq N] [CryptoWord B] in
@[query_fold] theorem isQueryBound_liftAdv {α : Type}
    {A : OracleAdv (N × List B) (Option (List B)) α} {q : ℕ}
    (hA : A.IsQueryBound q) : (liftAdv A).IsQueryBound q := by
  induction A generalizing q <;> cases q <;> first | exact hA.elim | query_bound

/-- **Reduction** from nonce-based CTR to the PRF games of `F`: the reduction
`AEAD.NonceBased.cpaReduction` of the trivial-tag construction run on `liftAdv A`. It runs
`A` once and answers each encryption query `(n, M)` that is not refused by querying its
oracle at `(n, 1), …, (n, |M|)` for the blocks and at `(n, 0)` for the trivial tag. -/
noncomputable def nonceCtrReduction (F : K → N × ℕ → B) (ℓ : ℕ)
    (A : OracleAdv (N × List B) (Option (List B)) Bool) : OracleAdv (N × ℕ) B Bool :=
  AEAD.NonceBased.cpaReduction (ctrStreamMAC F) ℓ (liftAdv A)

omit [Fintype K] [Nonempty K] in
/-- With `A` asking at most `q` queries, `nonceCtrReduction F ℓ A` asks at most `q(ℓ+1)`. -/
theorem isQueryBound_nonceCtrReduction (F : K → N × ℕ → B) (ℓ : ℕ)
    {A : OracleAdv (N × List B) (Option (List B)) Bool} {q : ℕ} (hA : A.IsQueryBound q) :
    (nonceCtrReduction F ℓ A).IsQueryBound (q * (ℓ + 1)) := by
  query_bound

/-- The nonce-based real game is the real IND-CPA game of `ctrStreamMAC F` against
`liftAdv A`. -/
theorem nonceRealGame_eq (F : K → N × ℕ → B) (ℓ : ℕ)
    (A : OracleAdv (N × List B) (Option (List B)) Bool) :
    nonceRealGame F ℓ A = AEAD.NonceBased.cpaRealGame (ctrStreamMAC F) ℓ (liftAdv A) := by
  unfold nonceRealGame AEAD.NonceBased.cpaRealGame
  congr 1
  refine congrArg _ (funext fun k => ?_)
  rw [run_liftAdv]
  have h := OracleAdv.run_map_state (fun s d =>
      (AEAD.NonceBased.realOracle (ctrStreamMAC F) ℓ k s (d.1, (), d.2)).map
        (Prod.map (Option.map Prod.fst) id)) (nonceRealOracle F ℓ k)
    (fun log => log.map Prod.fst) (fun log d => ?_) A []
  · rw [List.map_nil] at h
    rw [← h, PMF.map_comp]
    rfl
  · unfold AEAD.NonceBased.realOracle nonceRealOracle
    have hr : AEAD.NonceBased.Refused ℓ log (d.1, (), d.2) ↔ NRefused ℓ (log.map Prod.fst) d :=
      Iff.rfl
    by_cases h : NRefused ℓ (log.map Prod.fst) d
    · simp_all [PMF.pure_map]
    · simp_all [PMF.pure_map, AEAD.NonceBased.StreamMAC.encrypt, ctrStreamMAC]

omit [Fintype K] [Nonempty K] in
/-- The nonce-based random game is the random IND-CPA game against `liftAdv A`. -/
theorem nonceIdealGame_eq (ℓ : ℕ) (A : OracleAdv (N × List B) (Option (List B)) Bool) :
    nonceIdealGame ℓ A =
      AEAD.NonceBased.cpaIdealGame (AD := Unit) (T := Unit) ℓ
        (liftAdv A) := by
  unfold nonceIdealGame AEAD.NonceBased.cpaIdealGame
  congr 1
  rw [run_liftAdv]
  have h := OracleAdv.run_map_state (fun s d =>
      (AEAD.NonceBased.idealOracle (AD := Unit) (T := Unit) ℓ s (d.1, (), d.2)).map
        (Prod.map (Option.map Prod.fst) id)) (nonceIdealOracle ℓ)
    (fun log => log.map Prod.fst) (fun log d => ?_) A []
  · rw [List.map_nil] at h
    rw [← h, PMF.map_comp]
    rfl
  · unfold AEAD.NonceBased.idealOracle nonceIdealOracle
    have hr : AEAD.NonceBased.Refused (T := Unit) ℓ log (d.1, (), d.2) ↔
        NRefused ℓ (log.map Prod.fst) d := Iff.rfl
    by_cases h : NRefused ℓ (log.map Prod.fst) d
    · simp [hr.mpr h, h, PMF.pure_map]
    · simp only [mt hr.mp h, h, ite_false, PMF.map_bind, PMF.map_comp]
      rw [← PMF.bind_pure_comp]
      refine congrArg _ (funext fun c => ?_)
      simp only [Function.comp_def, Prod.map, id, Option.map_some, List.map_cons]
      exact PMF.map_const _ _

/-- **Nonce-based CTR is real-or-random IND-CPA secure.** For every adversary `A`, with
repeated nonces refused by the challenger, the real-or-random advantage equals the PRF
advantage of `F` against the explicit reduction `nonceCtrReduction F ℓ A`, which runs `A`
once and asks at most `q(ℓ+1)` queries when `A` asks at most `q`. -/
theorem ctrn_ror_advantage_eq (F : K → N × ℕ → B) (ℓ : ℕ)
    (A : OracleAdv (N × List B) (Option (List B)) Bool) :
    CTRN_ROR_Advantage F ℓ A = PRF_q_Advantage F (nonceCtrReduction F ℓ A) := by
  rw [CTRN_ROR_Advantage, nonceRealGame_eq, nonceIdealGame_eq]
  exact AEAD.NonceBased.indcpa_advantage_eq (ctrStreamMAC F) ℓ (liftAdv A)

/-- **Nonce-based CTR over a PRP.** For `A` asking at most `q` queries, the advantage is at
most the PRP advantage of `F` against `nonceCtrReduction F ℓ A` plus the switching term for
`q(ℓ+1)` queries. -/
theorem ctrn_ror_bound_prp (F : K → N × ℕ → B) (ℓ : ℕ)
    (A : OracleAdv (N × List B) (Option (List B)) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    CTRN_ROR_Advantage F ℓ A ≤ PRP_q_Advantage F (nonceCtrReduction F ℓ A) +
      ((q * (ℓ + 1) * (q * (ℓ + 1) - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B := by
  rw [ctrn_ror_advantage_eq]
  exact PRF_q_Advantage_le _ _ _ (isQueryBound_nonceCtrReduction F ℓ hA)

end Nonce

end CatCrypt.Crypto.Constructions.CTRINDCPA
