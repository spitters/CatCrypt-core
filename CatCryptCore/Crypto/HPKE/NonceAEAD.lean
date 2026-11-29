/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HPKE.BaseCCA
public import CatCryptCore.Crypto.AEAD.NonceBased
public import CatCryptCore.Crypto.OracleQueryVec
public import CatCryptCore.Tactics.QueryBound

/-!
# One-time AEAD games of HPKE from nonce-based AEAD games

HPKE Base mode seals one message under the AEAD key and the nonce `base_nonce ⊕ seq`
with `seq = 0` (RFC 9180, §5.2), so the one-time AEAD of `BaseCCA` is a nonce-based
AEAD whose key is the pair `(key, base_nonce)` produced by the key schedule. This
module bounds the one-time games `BaseCCA.otcpaGame` and `BaseCCA.otctxtGame` of that
AEAD by the nonce-based games of `AEAD.NonceBased`.

A `NonceAEAD K N AD Blk T` encrypts a list of blocks under a key, a nonce and
associated data to a list of blocks and a tag. Its nonce-based games are those of
`AEAD.NonceBased` with `encrypt` and `decrypt` in place of the stream-cipher
construction: `INDCPA_Advantage` is real-or-random against
`AEAD.NonceBased.cpaIdealGame`, and `INTCTXT_Advantage` is the probability of one
valid forgery outside the log with at most `ℓ` blocks.

`toOT E L` is the one-time AEAD on the key `(k, n)` with messages of exactly `L`
blocks: sealing is `E.encrypt k n`, and opening rejects ciphertexts of more than `L`
blocks. The fixed message length makes the random ciphertexts of the two challenge
messages identically distributed.

## Reductions

* `cpaAdv A b` — samples the nonce, runs the first stage of `A`, asks one encryption
  query for the message selected by `b`, and runs the second stage on the answer.
* `ctxtAdv₁ A i` — samples the nonce, runs the first stage of `A` answering every
  decryption query with `none`, and outputs its `i`-th decryption query as a forgery.
* `ctxtAdv₂ A j` — samples the nonce, runs the first stage of `A` answering `none`,
  asks one encryption query for the chosen message, runs the second stage answering
  `none`, and outputs its `j`-th decryption query as a forgery.

## Main results

* `otcpaAdvantage_le` — `otcpaAdvantage (toOT E L) A ≤
  INDCPA_Advantage E L (cpaAdv A true) + INDCPA_Advantage E L (cpaAdv A false)`
* `otctxtAdvantage_le` — for `A` with at most `q` decryption queries per stage,
  `otctxtAdvantage (toOT E L) A ≤ Σ_{i<q} INTCTXT_Advantage E L (ctxtAdv₁ A i) +
    Σ_{j<q} INTCTXT_Advantage E L (ctxtAdv₂ A j)`

## References

* R. Barnes, K. Bhargavan, B. Lipp, C. Wood, *Hybrid Public Key Encryption*,
  RFC 9180, §5.2.
* M. Bellare, C. Namprempre, *Authenticated Encryption*, ASIACRYPT 2000.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HPKE.BaseCCAAEAD

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD OTCPAAdversary OTCTXTAdversary otcpaGame otcpaAdvantage
  otDecOracle otctxtGame otctxtAdvantage advantage_symm)
open CatCrypt.Crypto.AEAD.NonceBased (EncQuery EncAnswer Entry Refused idealOracle cpaIdealGame)
open scoped ENNReal

/-! ## Adversaries whose decryption queries are answered `none` -/

section NoneAnswers

variable {Q M α D' R' : Type}

/-- The output distribution of `W` when every query is answered `none`. -/
noncomputable def noneRunDist : OracleAdv Q (Option M) α → PMF α
  | .ret a => PMF.pure a
  | .rand p k => p.bind fun b => noneRunDist (k b)
  | .query _ k => noneRunDist (k none)

/-- The distribution of the query of `W` with index `i` (counting from `0`) when every
query is answered `none`; the value is `none` when `W` asks at most `i` queries. -/
noncomputable def nthQueryDist : OracleAdv Q (Option M) α → ℕ → PMF (Option Q)
  | .ret _, _ => PMF.pure none
  | .rand p k, i => p.bind fun b => nthQueryDist (k b) i
  | .query d _, 0 => PMF.pure (some d)
  | .query _ k, i + 1 => nthQueryDist (k none) i

/-- `W` with every query answered `none`, as a program that asks no queries. -/
def noneRun : OracleAdv Q (Option M) α → OracleAdv D' R' α
  | .ret a => .ret a
  | .rand p k => .rand p fun b => noneRun (k b)
  | .query _ k => noneRun (k none)

/-- The query of `W` with index `i` when every query is answered `none`, as a program
that asks no queries. -/
def nthQuery : OracleAdv Q (Option M) α → ℕ → OracleAdv D' R' (Option Q)
  | .ret _, _ => .ret none
  | .rand p k, i => .rand p fun b => nthQuery (k b) i
  | .query d _, 0 => .ret (some d)
  | .query _ k, i + 1 => nthQuery (k none) i

theorem run_noneRun {S : Type} (O : S → D' → PMF (R' × S)) (W : OracleAdv Q (Option M) α)
    (s : S) : OracleAdv.run O (noneRun W) s = (noneRunDist W).map fun a => (a, s) := by
  induction W with
  | ret a => simp [noneRun, noneRunDist, PMF.pure_map]
  | rand p k ih => simp only [noneRun, noneRunDist, OracleAdv.run_rand, ih, PMF.map_bind]
  | query d k ih => exact ih none

theorem run_nthQuery {S : Type} (O : S → D' → PMF (R' × S)) (W : OracleAdv Q (Option M) α)
    (i : ℕ) (s : S) :
    OracleAdv.run O (nthQuery W i) s = (nthQueryDist W i).map fun o => (o, s) := by
  induction W generalizing i with
  | ret a => simp [nthQuery, nthQueryDist, PMF.pure_map]
  | rand p k ih => simp only [nthQuery, nthQueryDist, OracleAdv.run_rand, ih, PMF.map_bind]
  | query d k ih =>
    cases i with
    | zero => simp [nthQuery, nthQueryDist, PMF.pure_map]
    | succ i => exact ih none i

@[query_fold] theorem isQueryBound_noneRun (W : OracleAdv Q (Option M) α) :
    (noneRun (D' := D') (R' := R') W).IsQueryBound 0 := by
  induction W <;> query_bound

@[query_fold] theorem isQueryBound_nthQuery (W : OracleAdv Q (Option M) α) (i : ℕ) :
    (nthQuery (D' := D') (R' := R') W i).IsQueryBound 0 := by
  induction W generalizing i <;> cases i <;> query_bound

/-- A finite sum commutes with a weighted infinite sum in `ℝ≥0∞`. -/
theorem tsum_mul_finset_sum {β : Type} (p : β → ℝ≥0∞) (s : Finset ℕ) (g : ℕ → β → ℝ≥0∞) :
    ∑' b, p b * ∑ i ∈ s, g i b = ∑ i ∈ s, ∑' b, p b * g i b := by
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

variable {Kd AD CT : Type} [DecidableEq AD] [DecidableEq CT] (E : OTAEAD Kd AD M CT)

/-- The decryption query `q` wins against the key `kd` and the challenge `chal`: it is
not the challenge and opening does not reject. -/
def otWins (kd : Kd) (chal : Option (AD × CT)) (q : AD × CT) : Bool :=
  decide (chal ≠ some q) && (E.dec kd q.1 q.2).isSome

theorem otDecOracle_eq (kd : Kd) (chal : Option (AD × CT)) (fl : Bool) (q : AD × CT) :
    otDecOracle E kd chal fl q =
      PMF.pure (if otWins E kd chal q then (E.dec kd q.1 q.2, true) else (none, fl)) := by
  unfold otDecOracle otWins
  by_cases h : chal = some q
  · simp [h]
  · cases E.dec kd q.1 q.2 <;> simp [h]

/-- **Decryption queries answered `none`.** Against the one-time decryption oracle from
an unset flag, a run of `W` with at most `n` queries followed by `f` returns `true` with
probability at most the probability that one of the first `n` queries of `W` wins when
every query is answered `none`, plus the probability that `f` returns `true` on the
output of `W` with every query answered `none` and an unset flag. -/
theorem run_bind_apply_true_le (kd : Kd) (chal : Option (AD × CT)) (f : α × Bool → PMF Bool)
    (W : OracleAdv (AD × CT) (Option M) α) (n : ℕ) (hW : W.IsQueryBound n) :
    ((OracleAdv.run (otDecOracle E kd chal) W false).bind f) true ≤
      ∑ i ∈ Finset.range n, ((nthQueryDist W i).map fun o => o.any (otWins E kd chal)) true +
        ((noneRunDist W).bind fun a => f (a, false)) true := by
  induction W generalizing n with
  | ret a => simp [noneRunDist]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.bind_bind, nthQueryDist, noneRunDist, PMF.map_bind,
      PMF.bind_apply]
    calc ∑' b, p b * ((OracleAdv.run (otDecOracle E kd chal) (k b) false).bind f) true
        ≤ ∑' b, p b * (∑ i ∈ Finset.range n,
            ((nthQueryDist (k b) i).map fun o => o.any (otWins E kd chal)) true +
              ((noneRunDist (k b)).bind fun a => f (a, false)) true) :=
          tsum_le_tsum fun b => mul_le_mul_right (ih b n (hW b)) _
      _ = _ := by
          simp only [mul_add, tsum_add,tsum_mul_finset_sum, PMF.bind_apply]
  | query d k ih =>
    cases n with
    | zero => exact hW.elim
    | succ n =>
      rw [OracleAdv.run_query, otDecOracle_eq, PMF.pure_bind, Finset.sum_range_succ']
      by_cases hw : otWins E kd chal d = true
      · simp only [hw, ite_true]
        refine le_trans (PMF.coe_le_one _ _) (le_trans ?_ le_self_add)
        refine le_trans ?_ le_add_self
        simp [nthQueryDist, hw, PMF.pure_map]
      · simp only [hw, Bool.false_eq_true, ite_false]
        refine (ih none n (hW none)).trans ?_
        rw [add_assoc]
        exact add_le_add le_rfl le_add_self

theorem bind_apply_true_le_bind {β : Type} (p : PMF β) (f g : β → PMF Bool)
    (h : ∀ b, f b true ≤ g b true) : (p.bind f) true ≤ (p.bind g) true := by
  simp only [PMF.bind_apply]
  exact tsum_le_tsum fun b => mul_le_mul_right (h b) _

theorem pure_apply_true_le {b c : Bool} (h : b = true → c = true) :
    (PMF.pure b) true ≤ (PMF.pure c) true := by
  cases b
  · simp
  · simp [h rfl]

/-- **One-time INT-CTXT by query guessing.** For a one-time INT-CTXT adversary with at
most `q` decryption queries per stage, the probability that some decryption query wins
is at most the sum over the query indices `i < q` of the first stage of the probability
that query `i` wins, plus the sum over the query indices `j < q` of the second stage of
the probability that query `j` wins, both with every decryption query answered `none`. -/
theorem otctxtGame_apply_le [Fintype Kd] [Nonempty Kd] {q : ℕ} (A : OTCTXTAdversary AD M CT q) :
    otctxtGame E A true ≤
      ∑ i ∈ Finset.range q, ((PMF.uniformFintype Kd).bind fun kd =>
          (nthQueryDist A.choose i).map fun o => o.any (otWins E kd none)) true +
        ∑ j ∈ Finset.range q, ((PMF.uniformFintype Kd).bind fun kd =>
          (noneRunDist A.choose).bind fun x =>
            (nthQueryDist (A.guess x.2.2 (E.enc kd x.1 x.2.1)) j).map fun o =>
              o.any (otWins E kd (some (x.1, E.enc kd x.1 x.2.1)))) true := by
  unfold otctxtGame
  simp only [PMF.bind_apply]
  rw [← tsum_mul_finset_sum, ← tsum_mul_finset_sum, ← tsum_add]
  refine tsum_le_tsum fun kd => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [← PMF.bind_apply]
  refine (run_bind_apply_true_le E kd none _ A.choose q A.isQueryBound₁).trans
    (add_le_add le_rfl ?_)
  rw [PMF.bind_apply, ← tsum_mul_finset_sum]
  refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
  rw [← PMF.bind_pure_comp]
  refine (run_bind_apply_true_le E kd _ _ _ q (A.isQueryBound₂ _ _)).trans (le_of_eq ?_)
  simp

end NoneAnswers

/-- A nonce-based AEAD on lists of blocks:`encrypt k n ad m` returns the ciphertext
blocks and the tag, and `decrypt k n ad c t` returns the message or `none`. -/
structure NonceAEAD (K N AD Blk T : Type) where
  /-- Authenticated encryption. -/
  encrypt : K → N → AD → List Blk → List Blk × T
  /-- Authenticated decryption; `none` rejects. -/
  decrypt : K → N → AD → List Blk → T → Option (List Blk)

namespace NonceAEAD

variable {K N AD Blk T : Type} [Fintype K] [Nonempty K] [DecidableEq N] [DecidableEq AD]
  [CryptoWord Blk] [Fintype T] [Nonempty T] [DecidableEq T]

variable (E : NonceAEAD K N AD Blk T)

/-! ## Nonce-based games -/

/-- The real encryption oracle under key `k` with the log as state; it refuses a query
whose nonce is logged or whose message has more than `ℓ` blocks. -/
noncomputable def realOracle (ℓ : ℕ) (k : K) (log : List (Entry N AD Blk T))
    (d : EncQuery N AD Blk) : PMF (EncAnswer Blk T × List (Entry N AD Blk T)) :=
  PMF.pure <| if Refused ℓ log d then (none, log) else
    let e := E.encrypt k d.1 d.2.1 d.2.2
    (some e, (d.1, d.2.1, e.1, e.2) :: log)

/-- The real IND-CPA game: sample a key and run `A` against the real oracle. -/
noncomputable def cpaRealGame (ℓ : ℕ)
    (A : OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (OracleAdv.run (E.realOracle ℓ k) A []).map Prod.fst)

/-- The real-or-random IND-CPA advantage on messages of at most `ℓ` blocks. -/
noncomputable def INDCPA_Advantage (ℓ : ℕ)
    (A : OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) Bool) : ℝ≥0∞ :=
  Advantage (E.cpaRealGame ℓ A) (cpaIdealGame ℓ A)

/-- The forgery `fg` wins against key `k` and log `log`: it is not in the log, has at
most `ℓ` blocks, and decrypts. -/
def forges (ℓ : ℕ) (k : K) (fg : Entry N AD Blk T) (log : List (Entry N AD Blk T)) : Bool :=
  if fg ∈ log ∨ ℓ < fg.2.2.1.length then false
  else (E.decrypt k fg.1 fg.2.1 fg.2.2.1 fg.2.2.2).isSome

/-- The INT-CTXT game: sample a key, run `A` against the real oracle, and check its
output forgery against the final log. -/
noncomputable def intctxtGame (ℓ : ℕ)
    (A : OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) (Entry N AD Blk T)) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (OracleAdv.run (E.realOracle ℓ k) A []).map fun x => E.forges ℓ k x.1 x.2)

/-- The INT-CTXT advantage: the probability that `A` outputs a valid new ciphertext. -/
noncomputable def INTCTXT_Advantage (ℓ : ℕ)
    (A : OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) (Entry N AD Blk T)) : ℝ≥0∞ :=
  prTrue (E.intctxtGame ℓ A) Heap.empty

/-! ## The one-time AEAD -/

/-- Messages of exactly `L` blocks. -/
abbrev Msg (Blk : Type) (L : ℕ) : Type := {m : List Blk // m.length = L}

/-- The one-time AEAD on the key `(k, n)` with messages of `L` blocks: sealing is
`E.encrypt k n`; opening rejects ciphertexts of more than `L` blocks and decrypted
messages of another length, and is `E.decrypt k n` otherwise. -/
def toOT (L : ℕ) : OTAEAD (K × N) AD (Msg Blk L) (List Blk × T) where
  enc kd ad m := E.encrypt kd.1 kd.2 ad m.1
  dec kd ad ct := if ct.1.length ≤ L then
      (E.decrypt kd.1 kd.2 ad ct.1 ct.2).bind fun m =>
        if h : m.length = L then some ⟨m, h⟩ else none
    else none

/-! ## IND-CPA -/

section CPA

variable [Fintype N] [Nonempty N] {L : ℕ}

/-- The nonce-based IND-CPA adversary built from a one-time IND-CPA adversary `A` and a
bit `b`: sample a nonce, run the first stage of `A`, ask one encryption query for the
message selected by `b` under that nonce, and run the second stage on the answer. -/
noncomputable def cpaAdv (A : OTCPAAdversary AD (Msg Blk L) (List Blk × T)) (b : Bool) :
    OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) Bool :=
  .rand (PMF.uniformFintype N) fun n => .rand A.choose fun x =>
    .query (n, x.2.2.1, (if b then x.1 else x.2.1).1) fun r =>
      r.elim (.ret false) fun ct => .rand (A.guess x.2.2.2 ct) .ret

omit [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq N] [DecidableEq AD] [CryptoWord Blk]
  [Fintype N] [Nonempty N] in
theorem not_refused_nil (n : N) (ad : AD) (m : Msg Blk L) :
    ¬ Refused (T := T) L [] (n, ad, m.1) := by
  simp [Refused, m.2]

omit [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq AD] [CryptoWord Blk] in
/-- The real IND-CPA game of `cpaAdv A b` is the one-time IND-CPA experiment of
`toOT E L` with bit `b`. -/
theorem cpaRealGame_cpaAdv (A : OTCPAAdversary AD (Msg Blk L) (List Blk × T)) (b : Bool) :
    E.cpaRealGame L (cpaAdv A b) = liftPMF (otcpaGame (E.toOT L) A b) := by
  unfold cpaRealGame otcpaGame cpaAdv
  congr 1
  rw [PMF.uniform_prod_eq_bind, PMF.bind_bind]
  refine congrArg _ (funext fun k => ?_)
  simp only [OracleAdv.run_rand, OracleAdv.run_query, realOracle, PMF.map_bind, PMF.bind_map,
    PMF.pure_bind]
  refine congrArg _ (funext fun n => congrArg _ (funext fun x => ?_))
  cases b <;> simp [not_refused_nil, toOT, PMF.pure_map, PMF.map_bind]

omit [DecidableEq T] [DecidableEq AD] in
/-- The random IND-CPA game of `cpaAdv A b` does not depend on `b`. -/
theorem cpaIdealGame_cpaAdv (A : OTCPAAdversary AD (Msg Blk L) (List Blk × T)) :
    cpaIdealGame L (cpaAdv (N := N) A true) = cpaIdealGame L (cpaAdv (N := N) A false) := by
  unfold cpaIdealGame cpaAdv
  congr 1
  simp only [OracleAdv.run_rand, OracleAdv.run_query, PMF.map_bind]
  refine congrArg _ (funext fun n => congrArg _ (funext fun x => ?_))
  simp only [idealOracle, not_refused_nil, ite_false, Bool.false_eq_true, ite_true, x.1.2, x.2.1.2]

omit [DecidableEq T] [DecidableEq AD] in
/-- **One-time IND-CPA from nonce-based IND-CPA.** For messages of `L` blocks, the
one-time IND-CPA advantage of `toOT E L` is at most the sum over both challenge bits of
the nonce-based IND-CPA advantages of `cpaAdv A b`, each of which asks one encryption
query. -/
theorem otcpaAdvantage_le (A : OTCPAAdversary AD (Msg Blk L) (List Blk × T)) :
    otcpaAdvantage (E.toOT L) A ≤
      E.INDCPA_Advantage L (cpaAdv (N := N) A true) +
        E.INDCPA_Advantage L (cpaAdv (N := N) A false) := by
  unfold otcpaAdvantage INDCPA_Advantage
  rw [← cpaRealGame_cpaAdv E A true, ← cpaRealGame_cpaAdv E A false]
  refine (advantage_triangle _ (cpaIdealGame L (cpaAdv (N := N) A true)) _).trans
    (add_le_add le_rfl (le_of_eq ?_))
  rw [cpaIdealGame_cpaAdv, advantage_symm]

omit [DecidableEq N] [DecidableEq AD] [CryptoWord Blk] [Fintype T] [Nonempty T] [DecidableEq T] in
theorem isQueryBound_cpaAdv (A : OTCPAAdversary AD (Msg Blk L) (List Blk × T)) (b : Bool) :
    (cpaAdv (N := N) A b).IsQueryBound 1 := by
  query_bound

end CPA

/-! ## INT-CTXT -/

section CTXT

variable [Fintype N] [Nonempty N] {L q : ℕ}

/-- The nonce-based INT-CTXT adversary for the first stage built from a one-time INT-CTXT
adversary `A` and a query index `i`: sample a nonce, run the first stage of `A` with
every decryption query answered `none`, and output its query with index `i` under that
nonce as the forgery. When the first stage asks at most `i` queries, output an empty
ciphertext with a uniform tag. -/
noncomputable def ctxtAdv₁ (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) (i : ℕ) :
    OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) (Entry N AD Blk T) :=
  .rand (PMF.uniformFintype N) fun n => (nthQuery A.choose i).bind fun o =>
    o.elim ((noneRun A.choose).bind fun x =>
        .rand (PMF.uniformFintype T) fun t => .ret (n, x.1, [], t))
      fun d => .ret (n, d.1, d.2.1, d.2.2)

/-- The nonce-based INT-CTXT adversary for the second stage built from a one-time
INT-CTXT adversary `A` and a query index `j`: sample a nonce, run the first stage of `A`
with every decryption query answered `none`, ask one encryption query for the chosen
associated data and message under that nonce, run the second stage on the answer with
every decryption query answered `none`, and output its query with index `j` as the
forgery. When the second stage asks at most `j` queries, output the challenge. -/
noncomputable def ctxtAdv₂ (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) (j : ℕ) :
    OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) (Entry N AD Blk T) :=
  .rand (PMF.uniformFintype N) fun n => (noneRun A.choose).bind fun x =>
    .query (n, x.1, x.2.1.1) fun r =>
      r.elim (.rand (PMF.uniformFintype T) fun t => .ret (n, x.1, [], t)) fun ct =>
        (nthQuery (A.guess x.2.2 ct) j).bind fun o =>
          .ret (o.elim (n, x.1, ct.1, ct.2) fun d => (n, d.1, d.2.1, d.2.2))

omit [DecidableEq N] [DecidableEq AD] [CryptoWord Blk] [DecidableEq T] in
theorem isQueryBound_ctxtAdv₁ (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) (i : ℕ) :
    (ctxtAdv₁ (N := N) A i).IsQueryBound 0 := by
  query_bound

omit [DecidableEq N] [DecidableEq AD] [CryptoWord Blk] [DecidableEq T] in
theorem isQueryBound_ctxtAdv₂ (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) (j : ℕ) :
    (ctxtAdv₂ (N := N) A j).IsQueryBound 1 := by
  query_bound

omit [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq N] in
theorem uniform_prod_bind {β : Type} (g : K × N → PMF β) :
    (PMF.uniformFintype (K × N)).bind g =
      (PMF.uniformFintype K).bind fun k => (PMF.uniformFintype N).bind fun n => g (k, n) := by
  rw [PMF.uniform_prod_eq_bind, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

/-- The first-stage terms of `otctxtGame_apply_le` for `toOT E L` are bounded by the
nonce-based INT-CTXT advantage of `ctxtAdv₁ A i`. -/
theorem stage₁_le_intctxt (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) (i : ℕ) :
    ((PMF.uniformFintype (K × N)).bind fun kd =>
        (nthQueryDist A.choose i).map fun o => o.any (otWins (E.toOT L) kd none)) true ≤
      E.INTCTXT_Advantage L (ctxtAdv₁ A i) := by
  rw [INTCTXT_Advantage, intctxtGame, prTrue_liftPMF, uniform_prod_bind]
  refine bind_apply_true_le_bind _ _ _ fun k => ?_
  simp only [ctxtAdv₁, OracleAdv.run_rand, PMF.map_bind]
  refine bind_apply_true_le_bind _ _ _ fun n => ?_
  rw [OracleAdv.run_bind, run_nthQuery, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  refine bind_apply_true_le_bind _ _ _ fun o => ?_
  cases o with
  | none => simp
  | some d =>
    simp only [Function.comp_apply, Option.elim_some, OracleAdv.run_ret, PMF.pure_map]
    refine pure_apply_true_le fun h => ?_
    simp only [Option.any_some, otWins, toOT, ne_eq, reduceCtorEq, not_false_eq_true,
      decide_true, Bool.true_and] at h
    split_ifs at h with hlen
    · simp only [forges, List.not_mem_nil, false_or, not_lt.mpr hlen, ite_false]
      cases hd : E.decrypt k n d.1 d.2.1 d.2.2 <;> simp_all
    · simp at h

/-- The second-stage terms of `otctxtGame_apply_le` for `toOT E L` are bounded by the
nonce-based INT-CTXT advantage of `ctxtAdv₂ A j`. -/
theorem stage₂_le_intctxt (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) (j : ℕ) :
    ((PMF.uniformFintype (K × N)).bind fun kd =>
        (noneRunDist A.choose).bind fun x =>
          (nthQueryDist (A.guess x.2.2 ((E.toOT L).enc kd x.1 x.2.1)) j).map fun o =>
            o.any (otWins (E.toOT L) kd (some (x.1, (E.toOT L).enc kd x.1 x.2.1)))) true ≤
      E.INTCTXT_Advantage L (ctxtAdv₂ A j) := by
  rw [INTCTXT_Advantage, intctxtGame, prTrue_liftPMF, uniform_prod_bind]
  refine bind_apply_true_le_bind _ _ _ fun k => ?_
  simp only [ctxtAdv₂, OracleAdv.run_rand, PMF.map_bind]
  refine bind_apply_true_le_bind _ _ _ fun n => ?_
  rw [OracleAdv.run_bind, run_noneRun, PMF.bind_map, PMF.map_bind]
  refine bind_apply_true_le_bind _ _ _ fun x => ?_
  simp only [Function.comp_apply, OracleAdv.run_query, realOracle, PMF.pure_bind,
    not_refused_nil n x.1 x.2.1, ite_false, Option.elim_some, OracleAdv.run_bind, run_nthQuery,
    PMF.bind_map, PMF.map_bind, OracleAdv.run_ret, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  refine bind_apply_true_le_bind _ _ _ fun o => ?_
  cases o with
  | none => simp
  | some d =>
    simp only [Function.comp_apply, Option.elim_some]
    refine pure_apply_true_le fun h => ?_
    simp only [Option.any_some, otWins, toOT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hne, h⟩ := h
    split_ifs at h with hlen
    · have hmem : ¬ ((n, d.1, d.2.1, d.2.2) ∈ [(n, x.1, (E.encrypt k n x.1 x.2.1.1).1,
          (E.encrypt k n x.1 x.2.1.1).2)]) := by
        intro hm
        simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hm
        apply hne
        obtain ⟨a, c, t⟩ := d
        obtain ⟨rfl, rfl, rfl⟩ := hm
        rfl
      simp only [forges, hmem, false_or, not_lt.mpr hlen, ite_false]
      cases hd : E.decrypt k n d.1 d.2.1 d.2.2 <;> simp_all
    · simp at h

/-- **One-time INT-CTXT from nonce-based INT-CTXT.** For messages of `L` blocks and a
one-time INT-CTXT adversary `A` with at most `q` decryption queries per stage, the
one-time INT-CTXT advantage of `toOT E L` is at most the sum over `i < q` of the
nonce-based INT-CTXT advantages of `ctxtAdv₁ A i`, which ask no encryption query, plus
the sum over `j < q` of those of `ctxtAdv₂ A j`, which ask one. -/
theorem otctxtAdvantage_le (A : OTCTXTAdversary AD (Msg Blk L) (List Blk × T) q) :
    otctxtAdvantage (E.toOT L) A ≤
      ∑ i ∈ Finset.range q, E.INTCTXT_Advantage L (ctxtAdv₁ (N := N) A i) +
        ∑ j ∈ Finset.range q, E.INTCTXT_Advantage L (ctxtAdv₂ (N := N) A j) := by
  rw [otctxtAdvantage, prTrue_liftPMF]
  exact (otctxtGame_apply_le (E.toOT L) A).trans
    (add_le_add (Finset.sum_le_sum fun i _ => stage₁_le_intctxt E A i)
      (Finset.sum_le_sum fun j _ => stage₂_le_intctxt E A j))

end CTXT

end NonceAEAD

end CatCrypt.Crypto.HPKE.BaseCCAAEAD
