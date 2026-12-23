/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.CTRINDCPATimed
public import CatCryptCore.Crypto.EagerLazyRF
public import CatCryptCore.Crypto.OracleBadDraw
public import CatCryptCore.Tactics.StdCosts
import CatCryptCore.Tactics.DeriveTimed

/-!
# SIV: deterministic authenticated encryption from a PRF and CTR$

The SIV construction of Rogaway and Shrimpton (EUROCRYPT 2006) encrypts a header `h`
and a message `M` of at most `ℓ` blocks under a key pair `(k₁, k₂)`: the synthetic IV
is `s = F₁ k₁ (h, M)`, and the ciphertext is `s` with the CTR encryption of `M` under
`F₂ k₂` from the counter blocks `ctr s 0, ctr s 1, …`.

The deterministic-AEAD (MRAE) privacy game samples both keys and answers each query
`(h, M)` of an adaptive adversary with its SIV encryption; the ideal game answers a new
query with a uniform IV and as many uniform blocks as `M`, and a repeated query with
its recorded answer. For an adversary asking at most `q` queries,
`SIV_MRAE_Advantage F₁ F₂ ctr A` is at most

* the PRF advantage of `F₁` against `sivPrfRed F₂ ctr A`,
* the PRF advantage of `F₂` against the CTR$ reduction `ctrRorAdv ctr (sivCtrRed A)`,
* the counter-overlap term `ℓ² · q(q-1)/2 / |N|` of CTR$,

and with a PRP in place of the PRF `F₂`, the PRP advantage and the switching term
`qℓ(qℓ-1)/2 / |B|` replace the second term.

## Main definitions

* `sivEncrypt`, `sivDecrypt` — the SIV construction
* `sivEncOracle`, `sivIdealOracle`, `sivRealGame`, `sivIdealGame`, `SIV_MRAE_Advantage`
* `sivPrfRed F₂ ctr A` — the reduction to the PRF games of `F₁`: sample `k₂`, answer
  each query `(h, M)` by querying the IV and encrypting under `F₂ k₂`
* `sivCtrRed A` — the reduction to the CTR$ games: answer a new query `(h, M)` by an
  encryption query `M` and a repeated query from the table of answers
* `sivPrfRed.timed`, `sivCtrRed.timed` — their costed forms

## Main results

* `sivDecrypt_sivEncrypt` — decryption inverts encryption
* `sivRealGame_eq`, `rfGame_sivPrfRed_eq`, `sivIdealGame_eq` — the three game equalities
* `siv_mrae_bound`, `siv_mrae_bound_prp` — the MRAE privacy bounds
* `sivPrfRed.timeBound_timed`, `sivCtrRed.timeBound_timed` — the reduction times

## Proof

`sivPrfRed F₂ ctr A` against `F₁ k₁` is the real game. Against the lazy random function,
an IV is sampled on the first query of `(h, M)` and recalled on a repeat, so the run is the
run of `sivCtrRed A` against CTR$ under `F₂ k₂`: the table of IVs maps to the table of
answers (`OracleAdv.run_map_state`). Against uniform ciphertexts the run of
`sivCtrRed A` is the ideal game. `ctr_ror_bound` bounds the middle hop.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.SIV

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.CBCINDCPA
open CatCrypt.Crypto.Constructions.CTRINDCPA
open scoped ENNReal

/-! ## Query bounds -/

/-- Looking up `d` in a table whose answers are transformed by `g` transforms the
looked-up answer by `g d`. -/
theorem lookup_map_snd {X Y Z : Type} [BEq X] [LawfulBEq X] (g : X → Y → Z) (d : X)
    (t : List (X × Y)) :
    List.lookup d (t.map fun p => (p.1, g p.1 p.2)) = (List.lookup d t).map (g d) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : d = a
    · subst h; simp [List.lookup]
    · simp only [List.map_cons, List.lookup, beq_false_of_ne h, ih]

variable {H B D N K₁ K₂ : Type} [DecidableEq H] [CryptoWord B] [DecidableEq D]
  [Fintype N] [Nonempty N] {ℓ : ℕ}

/-! ## The construction -/

/-- The CTR encryption of the blocks `M` under `f` from the counter blocks of the IV `s`. -/
def ctrXor (f : D → B) (ctr : N → ℕ → D) (s : N) (M : List B) : List B :=
  AEAD.NonceBased.keystreamXor (fun i => f (ctr s i)) 0 M

/-- SIV encryption of the query `(h, M)`: the synthetic IV `F₁ k₁ (h, M)` and the CTR
encryption of `M` under `F₂ k₂` from that IV. -/
def sivEncrypt (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    (k₁ : K₁) (k₂ : K₂) (x : H × Msg B ℓ) : N × List B :=
  (F₁ k₁ x, ctrXor (F₂ k₂) ctr (F₁ k₁ x) x.2.1)

/-- SIV decryption of the ciphertext `c = (s, C)` under the header `h`: the CTR decryption
`M` of `C` from the IV `s`, returned when it has at most `ℓ` blocks and its synthetic IV
is `s`. -/
def sivDecrypt (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    [DecidableEq N] (k₁ : K₁) (k₂ : K₂) (h : H) (c : N × List B) : Option (Msg B ℓ) :=
  let M := ctrXor (F₂ k₂) ctr c.1 c.2
  if hM : M.length ≤ ℓ then
    if F₁ k₁ (h, ⟨M, hM⟩) = c.1 then some ⟨M, hM⟩ else none
  else none

omit [DecidableEq H] [DecidableEq D] [Fintype N] [Nonempty N] in
theorem ctrXor_ctrXor (f : D → B) (ctr : N → ℕ → D) (s : N) (M : List B) :
    ctrXor f ctr s (ctrXor f ctr s M) = M := by
  unfold ctrXor
  generalize 0 = i
  induction M generalizing i with
  | nil => rfl
  | cons m ms ih =>
    simp only [AEAD.NonceBased.keystreamXor, CryptoWord.wxor_cancel, ih]

omit [DecidableEq H] [DecidableEq D] [Fintype N] [Nonempty N] in
/-- **Correctness.** SIV decryption inverts SIV encryption. -/
theorem sivDecrypt_sivEncrypt [DecidableEq N] (F₁ : K₁ → H × Msg B ℓ → N)
    (F₂ : K₂ → D → B) (ctr : N → ℕ → D) (k₁ : K₁) (k₂ : K₂) (x : H × Msg B ℓ) :
    sivDecrypt F₁ F₂ ctr k₁ k₂ x.1 (sivEncrypt F₁ F₂ ctr k₁ k₂ x) = some x.2 := by
  obtain ⟨h, M, hM⟩ := x
  simp [sivDecrypt, sivEncrypt, ctrXor_ctrXor, hM]

/-! ## The MRAE privacy games -/

/-- The table of answered queries of the ideal game. -/
abbrev SIVTable (H B N : Type) (ℓ : ℕ) : Type := List ((H × Msg B ℓ) × (N × List B))

/-- The SIV encryption oracle under the key pair `(k₁, k₂)`. -/
noncomputable def sivEncOracle (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (k₁ : K₁) (k₂ : K₂) (_ : Unit) (x : H × Msg B ℓ) :
    PMF ((N × List B) × Unit) :=
  PMF.pure (sivEncrypt F₁ F₂ ctr k₁ k₂ x, ())

/-- The ideal deterministic-AEAD oracle: a recorded query returns its recorded answer; a
new query `(h, M)` returns a uniform IV with `|M|` uniform blocks and records it. -/
noncomputable def sivIdealOracle (t : SIVTable H B N ℓ) (x : H × Msg B ℓ) :
    PMF ((N × List B) × SIVTable H B N ℓ) :=
  match List.lookup x t with
  | some c => PMF.pure (c, t)
  | none => (randIVCiphertext N x.2.1.length).map fun c => (c, (x, c) :: t)

variable [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]

/-- MRAE real game: sample both keys, then run `A` against SIV encryption. -/
noncomputable def sivRealGame (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K₁).bind fun k₁ => (PMF.uniformFintype K₂).bind fun k₂ =>
    (OracleAdv.run (sivEncOracle F₁ F₂ ctr k₁ k₂) A ()).map Prod.fst)

/-- MRAE ideal game: run `A` against the ideal deterministic-AEAD oracle. -/
noncomputable def sivIdealGame (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) :
    SPComp Bool :=
  liftPMF ((OracleAdv.run sivIdealOracle A []).map Prod.fst)

/-- MRAE (deterministic-AEAD privacy) advantage of `A` against SIV over `F₁`, `F₂` and the
counter blocks `ctr`. -/
noncomputable def SIV_MRAE_Advantage (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) : ℝ≥0∞ :=
  Advantage (sivRealGame F₁ F₂ ctr A) (sivIdealGame A)

/-! ## The reductions -/

/-- One SIV encryption with an oracle query for the IV and CTR encryption under `f`. -/
def sivPrfImpl (f : D → B) (ctr : N → ℕ → D) (_ : Unit) (x : H × Msg B ℓ) :
    OracleAdv (H × Msg B ℓ) N ((N × List B) × Unit) :=
  .query x fun s => .ret ((s, ctrXor f ctr s x.2.1), ())

/-- **Reduction** from SIV to the PRF games of `F₁`: sample `k₂`, then run `A`, answering
each query `(h, M)` by the oracle's IV for `(h, M)` and the CTR encryption of `M` under
`F₂ k₂`. -/
noncomputable def sivPrfRed (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) : OracleAdv (H × Msg B ℓ) N Bool :=
  .rand (PMF.uniformFintype K₂) fun k₂ =>
    (CatCrypt.Crypto.OracleAdv.simulate (sivPrfImpl (F₂ k₂) ctr) A ()).bind fun x => .ret x.1

/-- One query of `sivCtrRed`: a recorded query returns its recorded answer; a new query
`(h, M)` asks the encryption of `M` and records the answer. -/
def sivCacheImpl (t : SIVTable H B N ℓ) (x : H × Msg B ℓ) :
    OracleAdv (Msg B ℓ) (N × List B) ((N × List B) × SIVTable H B N ℓ) :=
  match List.lookup x t with
  | some c => .ret (c, t)
  | none => .query x.2 fun c => .ret (c, (x, c) :: t)

/-- **Reduction** from SIV with a random synthetic IV to CTR$: run `A`, answering a new
query `(h, M)` with the encryption of `M` and a repeated query with its recorded answer. -/
def sivCtrRed (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) :
    OracleAdv (Msg B ℓ) (N × List B) Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate sivCacheImpl A []).bind fun x => .ret x.1

/-! ## Game equalities -/

omit [DecidableEq H] [DecidableEq D] [Fintype N] [Nonempty N] in
/-- The real game of SIV is the real PRF game of `F₁` against `sivPrfRed F₂ ctr A`. -/
theorem sivRealGame_eq (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) :
    sivRealGame F₁ F₂ ctr A = realGame F₁ (sivPrfRed F₂ ctr A) := by
  unfold sivRealGame realGame sivPrfRed
  congr 1
  refine congrArg _ (funext fun k₁ => ?_)
  rw [OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun k₂ => ?_)
  rw [OracleAdv.run_simulate_fst]
  refine run_map_fst_eq_of_map_state _ _ (fun _ => ((), ())) (fun _ x => ?_) A ()
  simp only [sivEncOracle, OracleAdv.simOracle, sivPrfImpl, keyedOracle, sivEncrypt,
    OracleAdv.run_query, OracleAdv.run_ret, PMF.pure_bind, PMF.pure_map]
  rfl

omit [DecidableEq D] in
/-- Against the lazy random function, `sivPrfRed F₂ ctr A` is the CTR$ real game of `F₂`
against `sivCtrRed A`. -/
theorem rfGame_sivPrfRed_eq [DecidableEq N] (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) :
    rfGame (sivPrfRed F₂ ctr A) = ctrRealGame F₂ ctr (sivCtrRed A) := by
  unfold rfGame ctrRealGame sivPrfRed sivCtrRed
  congr 1
  rw [OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun k₂ => ?_)
  rw [OracleAdv.run_simulate_fst, OracleAdv.run_simulate_fst]
  refine run_map_fst_eq_of_map_state _ _
    (fun st => (st.2.map fun (p : (H × Msg B ℓ) × N) =>
      (p.1, (p.2, ctrXor (F₂ k₂) ctr p.2 p.1.2.1)), ()))
    (fun st x => ?_) A ((), [])
  obtain ⟨⟨⟩, t⟩ := st
  have e : (instBEqProd : BEq (H × Msg B ℓ)) = instBEqOfDecidableEq :=
    lawful_beq_subsingleton _ _
  simp only [CatCrypt.Crypto.OracleAdv.simOracle, sivPrfImpl, sivCacheImpl,
    OracleAdv.run_query, OracleAdv.run_ret, rfOracle]
  rw [lookup_map_snd (fun (y : H × Msg B ℓ) (s : N) => (s, ctrXor (F₂ k₂) ctr s y.2.1)), e]
  cases h : @List.lookup _ _ instBEqOfDecidableEq x t <;>
    simp [ctrEncOracle, ctrEncrypt, ctrXor, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, PMF.pure_bind, PMF.pure_map]

/-- The ideal game of SIV is the CTR$ random game against `sivCtrRed A`. -/
theorem sivIdealGame_eq (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) :
    sivIdealGame A = ctrRandGame (sivCtrRed A) := by
  unfold sivIdealGame ctrRandGame sivCtrRed
  congr 1
  rw [OracleAdv.run_simulate_fst]
  refine run_map_fst_eq_of_map_state _ _ (fun t => (t, ())) (fun t x => ?_) A []
  simp only [CatCrypt.Crypto.OracleAdv.simOracle, sivIdealOracle, sivCacheImpl]
  cases h : List.lookup x t
  · simp [ctrRandOracle, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    simp only [PMF.pure_map]
    rfl
  · simp [PMF.pure_map]

omit [DecidableEq D] [Fintype N] [Nonempty N]
  [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] in
/-- `sivCtrRed A` asks at most as many queries as `A`. -/
theorem isQueryBound_sivCtrRed {A : OracleAdv (H × Msg B ℓ) (N × List B) Bool}
    {q : ℕ} (hA : A.IsQueryBound q) : (sivCtrRed A).IsQueryBound q := by
  have himpl : ∀ (t : SIVTable H B N ℓ) (x : H × Msg B ℓ),
      (sivCacheImpl t x).IsQueryBound 1 := by
    intro t x
    unfold sivCacheImpl
    split
    · trivial
    · exact fun _ => trivial
  have h := OracleAdv.isQueryBound_bind
    (CatCrypt.Crypto.OracleAdv.isQueryBound_simulate sivCacheImpl (fun _ => 1) himpl
      hA.isQueryBoundBy_one [])
    (n := 0) (f := fun x => OracleAdv.ret x.1) (fun _ => trivial)
  rw [Nat.add_zero] at h
  exact h

/-! ## The bounds -/

/-- **SIV is an MRAE (deterministic-AEAD private) scheme over two PRFs.** Let the counter
blocks of one IV be distinct (`hdist`) and let the `j`-th counter block determine the IV
(`hinj`), for positions below `ℓ`. For an adversary asking at most `q` queries of at most
`ℓ` blocks, the MRAE advantage is at most the PRF advantage of `F₁` against
`sivPrfRed F₂ ctr A`, the PRF advantage of `F₂` against the CTR$ reduction
`ctrRorAdv ctr (sivCtrRed A)` (at most `qℓ` queries), and `ℓ² · q(q-1)/2 / |N|`. -/
theorem siv_mrae_bound [DecidableEq N] (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    SIV_MRAE_Advantage F₁ F₂ ctr A ≤
      PRF_q_Advantage F₁ (sivPrfRed F₂ ctr A) +
        PRF_q_Advantage F₂ (ctrRorAdv ctr (sivCtrRed A)) +
        ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  have hctr := ctr_ror_bound F₂ ctr hinj hdist (sivCtrRed A) q (isQueryBound_sivCtrRed hA)
  unfold SIV_MRAE_Advantage
  rw [sivRealGame_eq, sivIdealGame_eq]
  refine (advantage_triangle _ (rfGame (sivPrfRed F₂ ctr A)) _).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [rfGame_sivPrfRed_eq]
  exact hctr

/-- **SIV is an MRAE scheme over a PRF and a PRP.** `siv_mrae_bound` with the PRP advantage
of `F₂` against the CTR$ reduction and the PRP/PRF switching term for `qℓ` queries. -/
theorem siv_mrae_bound_prp [DecidableEq N] (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (hinj : ∀ j < ℓ, Function.Injective fun s => ctr s j)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    SIV_MRAE_Advantage F₁ F₂ ctr A ≤
      PRF_q_Advantage F₁ (sivPrfRed F₂ ctr A) +
        PRP_q_Advantage F₂ (ctrRorAdv ctr (sivCtrRed A)) +
        ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B +
        ((ℓ * ℓ * (q * (q - 1) / 2) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  have h1 := siv_mrae_bound F₁ F₂ ctr hinj hdist A q hA
  have h2 := PRF_q_Advantage_le F₂ (ctrRorAdv ctr (sivCtrRed A)) _
    (isQueryBound_ctrRorAdv ctr (isQueryBound_sivCtrRed hA))
  refine h1.trans ?_
  rw [add_assoc (PRF_q_Advantage F₁ _) (PRP_q_Advantage _ _)]
  gcongr

/-! ## Running times

The costs of `CatCryptCore.Crypto.OracleAdversaryTimed`: one unit per `rand` and per
`query` node. The costed forms of `sivPrfImpl` and `sivPrfRed` are derived by `derive_timed`:
the CTR encryption under `F₂ k₂` is priced from its code, with the cost companions `F₂Cost` of
`F₂` and `ctrCost` of `ctr`. The costed forms of `sivCacheImpl` and `sivCtrRed` are derived as
well: a query looks its key up in the table of answers, at the registered cost of `List.lookup`
(`CatCryptCore.Tactics.StdCosts`, at most five units per entry), so the `j`-th query of the
adversary costs at most `5 * j + 5`. -/

section Timed

/-- The output of a step-prefixed run, with the simulator state dropped. -/
def stepFst {D' R' α S : Type} (x : ℕ × OracleAdv.Timed D' R' (α × S)) :
    ℕ × OracleAdv.Timed D' R' α :=
  OracleAdv.Timed.delay x.1 (x.2.bind fun y => (0, .ret y.1))

theorem erase_stepFst {D' R' α S : Type} (x : ℕ × OracleAdv.Timed D' R' (α × S)) :
    (stepFst x).2.erase = x.2.erase.bind fun y => .ret y.1 := by
  simp only [stepFst, OracleAdv.Timed.delay, OracleAdv.Timed.erase_bind]
  rfl

theorem stepTimeBound_stepFst {D' R' α S : Type} {x : ℕ × OracleAdv.Timed D' R' (α × S)}
    {n : ℕ} (h : OracleAdv.Timed.StepTimeBound x n) :
    OracleAdv.Timed.StepTimeBound (stepFst x) n := by
  have h' := OracleAdv.Timed.stepTimeBound_delay (c := x.1)
    (OracleAdv.Timed.timeBound_bind (n := 0) (f := fun y => (0, .ret y.1)) h.2
      fun _ => ⟨le_rfl, trivial⟩)
  exact h'.mono (by have := h.1; omega)

derive_timed sivPrfImpl

derive_timed sivPrfRed

/-- The derived cost of the keystream XOR of `M` with a keystream of cost at most `K` per block
is at most `M.length * (5 + K) + 1`. -/
theorem keystreamXor_timedCost_le (f : ℕ → B) (fCost : ℕ → ℕ) {K : ℕ}
    (hf : ∀ i, fCost i ≤ K) (i : ℕ) (M : List B) :
    AEAD.NonceBased.keystreamXor.timedCost f fCost i M ≤ M.length * (5 + K) + 1 := by
  induction M generalizing i with
  | nil => simp only [AEAD.NonceBased.keystreamXor.timedCost, List.length_nil]; omega
  | cons m ms ih =>
    have h1 := ih (i + 1)
    have h2 := hf i
    simp only [AEAD.NonceBased.keystreamXor.timedCost, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

omit [DecidableEq H] [DecidableEq D] [Fintype N] [Nonempty N] in
/-- One query of `sivPrfImpl`: with the round function of cost at most `e` and the counter
blocks of cost at most `c`, the IV query and the CTR encryption of at most `ℓ` blocks take time
at most `4 + ℓ * (e + c + 7)`. -/
theorem sivPrfImpl.timeBound_timed (f : D → B) (fCost : D → ℕ) (ctr : N → ℕ → D)
    (ctrCost : N → ℕ → ℕ) {e c : ℕ} (hf : ∀ d, fCost d ≤ e) (hc : ∀ s i, ctrCost s i ≤ c)
    (u : Unit) (x : H × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (sivPrfImpl.timed f fCost ctr ctrCost u x)
      (4 + ℓ * (e + c + 7)) := by
  refine OracleAdv.Timed.stepTimeBound_zero.2 ⟨by omega, fun s => ⟨?_, trivial⟩⟩
  have hk := keystreamXor_timedCost_le (fun i => f (ctr s i))
    (fun i => 1 + (fCost (ctr s i) + (1 + ctrCost s i))) (K := e + c + 2)
    (fun i => by have := hf (ctr s i); have := hc s i; omega) 0 x.2.1
  have hl := Nat.mul_le_mul_right (5 + (e + c + 2)) x.2.2
  rw [show 5 + (e + c + 2) = e + c + 7 by omega] at hl hk
  dsimp only
  omega

omit [DecidableEq H] [DecidableEq D] [Fintype N] [Nonempty N] in
/-- **Time of the PRF reduction.** With `F₂` of cost at most `e` and the counter blocks of
cost at most `c`, an adversary of time `T` with at most `q` queries gives a reduction of time
at most `1 + (T + q * (5 + ℓ * (e + c + 8)))`. -/
theorem sivPrfRed.timeBound_timed (F₂ : K₂ → D → B) (F₂Cost : K₂ → D → ℕ) (ctr : N → ℕ → D)
    (ctrCost : N → ℕ → ℕ) {e c : ℕ} (he : ∀ k d, F₂Cost k d ≤ e) (hc : ∀ s i, ctrCost s i ≤ c)
    {A' : OracleAdv.Timed (H × Msg B ℓ) (N × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    OracleAdv.Timed.StepTimeBound (sivPrfRed.timed F₂ F₂Cost ctr ctrCost A')
      (1 + (T + q * (5 + ℓ * (e + c + 8)))) := by
  have himpl : ∀ (k₂ : K₂) (u : Unit) (x : H × Msg B ℓ),
      OracleAdv.Timed.StepTimeBound (OracleAdv.Timed.delay 1
        (sivPrfImpl.timed (F₂ k₂) (fun a => 1 + F₂Cost k₂ a) ctr ctrCost u x))
        (5 + ℓ * (e + c + 8)) := fun k₂ u x =>
    (OracleAdv.Timed.stepTimeBound_delay (c := 1) (sivPrfImpl.timeBound_timed (F₂ k₂) _ ctr
      ctrCost (e := e + 1) (fun d => by have := he k₂ d; omega) hc u x)).mono
      (by rw [show e + 1 + c + 7 = e + c + 8 by omega]; omega)
  refine OracleAdv.Timed.stepTimeBound_zero.2 ⟨by omega, fun k₂ => ?_⟩
  have h := stepTimeBound_stepFst
    (OracleAdv.Timed.timeBound_simulate _ (himpl k₂) hT hq ())
  exact OracleAdv.Timed.StepTimeBound.mono (n := 1 + (T + q * (5 + ℓ * (e + c + 8))) - 1) h
    (by omega)

derive_timed sivCacheImpl

derive_timed sivCtrRed

omit [Fintype N] [Nonempty N] in
/-- One query of `sivCtrRed` from a table of at most `i` entries takes time at most `5 * i + 5`:
the lookup, at most five units per entry, the call and the encryption query; the table it
returns has at most `i + 1` entries. -/
theorem sivCacheImpl.timeBound_timed {i : ℕ} (t : SIVTable H B N ℓ) (ht : t.length ≤ i)
    (x : H × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (OracleAdv.Timed.delay 1 (sivCacheImpl.timed t x))
        (5 * i + 5) ∧
      OracleAdv.Timed.AllRet (fun y => y.2.length ≤ i + 1) (sivCacheImpl.timed t x).2 := by
  have hl := List.lookup.timedCost_le x t
  unfold sivCacheImpl.timed
  split
  · refine ⟨⟨by simp only [OracleAdv.Timed.delay]; omega, trivial⟩, ?_⟩
    simp only [OracleAdv.Timed.delay, OracleAdv.Timed.AllRet]
    omega
  · refine ⟨⟨by simp only [OracleAdv.Timed.delay]; omega, ?_⟩, ?_⟩
    · simp only [OracleAdv.Timed.delay]
      exact ⟨by omega, fun _ => ⟨by beta_reduce; omega, trivial⟩⟩
    · intro _
      simp only [OracleAdv.Timed.AllRet, List.length_cons]
      omega

omit [Fintype N] [Nonempty N] in
/-- **Time of the CTR$ reduction.** An adversary of time `T` with at most `q` queries gives a
reduction of time at most `T + ∑_{j < q} (5 j + 5)`: its `j`-th query looks its key up in a
table of at most `j` entries. -/
theorem sivCtrRed.timeBound_timed
    {A' : OracleAdv.Timed (H × Msg B ℓ) (N × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    OracleAdv.Timed.StepTimeBound (sivCtrRed.timed A')
      (T + ∑ j ∈ Finset.range q, (5 * j + 5)) := by
  have h := OracleAdv.Timed.timeBound_simulateHat_inv id id
    (fun (t : SIVTable H B N ℓ) (x : H × Msg B ℓ) =>
      OracleAdv.Timed.delay 1 (sivCacheImpl.timed t x))
    (fun i t => t.length ≤ i) (fun i => 5 * i + 5)
    (fun _ t x ht => sivCacheImpl.timeBound_timed t ht x) hT hq 0 [] (Nat.zero_le _)
  simp only [Nat.zero_add] at h
  exact stepTimeBound_stepFst h

end Timed

end CatCrypt.Crypto.Constructions.SIV
