/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADNonceCtxtGame
public import CatCryptCore.Crypto.HPKE.NonceAEAD
/-!
# The ciphertext-integrity games of a nonce-based AEAD on blocks

The games of `ctxtGame` at the scheme `boundedOT E ℓ` of a nonce-based AEAD `E` on lists of blocks
(`NonceAEAD`), with messages of at most `ℓ` blocks. An adversary of the games that makes at most
`qd` decryption queries is turned into `qd` single-forgery adversaries `ctxtGuess x₀ B [] i`, the
`i`-th of which outputs its `i`-th decryption query as its forgery. The advantage between the games
is at most the sum of their INT-CTXT advantages (`ctxt_adv_le_intctxt`), under correctness.

## Main results

* `boundedOT` — the scheme `OTAEAD` of a `NonceAEAD` on messages of at most `ℓ` blocks.
* `ctxtGuess`, `ctxtDecCost` — the single-forgery adversary of the `i`-th decryption, and the
  decryption count of a query.
* `ctxt_flag_le_guess` — the bad-event probability at one key is at most the sum of the winning
  probabilities of the forgers.
* `ctxt_adv_le_intctxt` — the advantage between the games is at most the sum over `i < qd` of the
  INT-CTXT advantages of `ctxtGuess x₀ B [] i`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AEAD.NonceCtxt

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.HPKE.BaseCCAAEAD
open CatCrypt.Crypto.AEAD.NonceBased
open scoped ENNReal

variable {K N AD Blk T : Type} [DecidableEq N] [DecidableEq AD] [CryptoWord Blk] [DecidableEq T]

/-- The scheme of a nonce-based AEAD on messages of at most `ℓ` blocks, with the nonce and the
associated data as the header and the ciphertext blocks and the tag as the ciphertext. -/
def boundedOT (E : NonceAEAD K N AD Blk T) (ℓ : ℕ) :
    OTAEAD K (N × AD) {m : List Blk // m.length ≤ ℓ} (List Blk × T) where
  enc k h m := E.encrypt k h.1 h.2 m.1
  dec k h c :=
    if c.1.length ≤ ℓ then
      (E.decrypt k h.1 h.2 c.1 c.2).bind fun m => if hm : m.length ≤ ℓ then some ⟨m, hm⟩ else none
    else none

/-- The single-forgery adversary of the `i`-th decryption query of `B`: it runs `B` against the
log of its encryptions, answers the first `i` decryptions from the log, and outputs the `i`-th
decryption query as its forgery; it outputs `x₀` when `B` ends or corrupts first. -/
def ctxtGuess {ℓ : ℕ} (x₀ : Entry N AD Blk T) :
    OracleAdv (CtxtQ N AD {m : List Blk // m.length ≤ ℓ} (List Blk × T))
      (CtxtA K {m : List Blk // m.length ≤ ℓ} (List Blk × T)) Bool →
    List (((N × AD) × (List Blk × T)) × {m : List Blk // m.length ≤ ℓ}) → ℕ →
    OracleAdv (EncQuery N AD Blk) (EncAnswer Blk T) (Entry N AD Blk T)
  | .ret _, _, _ => .ret x₀
  | .rand p f, log, i => .rand p fun x => ctxtGuess x₀ (f x) log i
  | .query (.enc n ad m) f, log, i =>
    if nonceUsed log n then ctxtGuess x₀ (f (.ct none)) log i
    else .query (n, ad, m.1) fun
      | some c => ctxtGuess x₀ (f (.ct (some c))) ((((n, ad), c), m) :: log) i
      | none => .ret x₀
  | .query (.dec n ad c) _, _, 0 => .ret (n, ad, c.1, c.2)
  | .query (.dec n ad c) f, log, i + 1 =>
    ctxtGuess x₀ (f (.msg (log.lookup ((n, ad), c)))) log i
  | .query .corrupt _, _, _ => .ret x₀

/-- The decryption count of a query: one for a decryption, zero otherwise. -/
def ctxtDecCost {M CT : Type} : CtxtQ N AD M CT → ℕ
  | .dec _ _ _ => 1
  | _ => 0

/-- The log of the INT-CTXT game of `E` that corresponds to a log of the keyed games. -/
def nbLog {ℓ : ℕ} (log : List (((N × AD) × (List Blk × T)) × {m : List Blk // m.length ≤ ℓ})) :
    List (Entry N AD Blk T) :=
  log.map fun e => (e.1.1.1, e.1.1.2, e.1.2.1, e.1.2.2)

/-- The lookup in an association list does not depend on the instance of equality, when both are
lawful. -/
theorem lookup_inst_irrel {α β : Type} (i₁ i₂ : BEq α) (h₁ : @LawfulBEq α i₁)
    (h₂ : @LawfulBEq α i₂) (a : α) (l : List (α × β)) :
    @List.lookup α β i₁ a l = @List.lookup α β i₂ a l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    by_cases h : a = x
    · subst h
      simp [List.lookup]
    · have e₁ : (@BEq.beq α i₁ a x) = false := by
        rw [Bool.eq_false_iff]; intro e; exact h (@LawfulBEq.eq_of_beq α i₁ h₁ _ _ e)
      have e₂ : (@BEq.beq α i₂ a x) = false := by
        rw [Bool.eq_false_iff]; intro e; exact h (@LawfulBEq.eq_of_beq α i₂ h₂ _ _ e)
      simp only [List.lookup, e₁, e₂, ih]

/-- The bad event of a decryption at a clear flag is the failure of the logged answer to be the
decryption. -/
theorem ctxtBad_dec_false_iff (E : NonceAEAD K N AD Blk T) (ℓ : ℕ) (k : K)
    (log : List (((N × AD) × (List Blk × T)) × {m : List Blk // m.length ≤ ℓ})) (n : N) (ad : AD)
    (c : List Blk × T) :
    ctxtBad (boundedOT E ℓ) k (log, false) (.dec n ad c) = false ↔
      log.lookup ((n, ad), c) = (boundedOT E ℓ).dec k (n, ad) c := by
  simp only [ctxtBad, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, not_not]
  rw [lookup_inst_irrel _ _ inferInstance inferInstance]

/-- At one key, the probability of the bad event of `B` from a log of encryptions is at most the
sum over `i < m` of the winning probabilities of the forgers `ctxtGuess x₀ B log i`. -/
theorem ctxt_flag_le_guess (E : NonceAEAD K N AD Blk T) (ℓ : ℕ)
    (hc : ∀ k h m, (boundedOT E ℓ).dec k h ((boundedOT E ℓ).enc k h m) = some m)
    (x₀ : Entry N AD Blk T) (k : K) :
    ∀ (B : OracleAdv (CtxtQ N AD {m : List Blk // m.length ≤ ℓ} (List Blk × T))
      (CtxtA K {m : List Blk // m.length ≤ ℓ} (List Blk × T)) Bool)
      (log : List (((N × AD) × (List Blk × T)) × {m : List Blk // m.length ≤ ℓ})) (m : ℕ),
      (∀ e ∈ log, e.1.2 = (boundedOT E ℓ).enc k e.1.1 e.2) → B.IsQueryBoundBy ctxtDecCost m →
      ((OracleAdv.run (ctxtFlagOracle (boundedOT E ℓ) false k) B ((log, false), false)).map
          fun z => z.2.2) true ≤
        ∑ i ∈ Finset.range m,
          ((OracleAdv.run (E.realOracle ℓ k) (ctxtGuess x₀ B log i) (nbLog log)).map
            fun x => E.forges ℓ k x.1 x.2) true := by
  intro B
  induction B with
  | ret a => intro log m _ _; simp [PMF.pure_map]
  | rand p f ih =>
    intro log m hinv hB
    simp only [ctxtGuess, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    rw [← tsum_mul_finset_sum]
    exact tsum_le_tsum fun x => by gcongr; exact ih x log m hinv (hB x)
  | query d f ih =>
    intro log m hinv hB
    cases d with
    | enc n ad msg =>
      by_cases hn : nonceUsed log n = true
      · simp only [ctxtGuess, hn, ite_true, OracleAdv.run_query, ctxtFlagOracle, ctxtOracle,
          ctxtBad, PMF.pure_map, PMF.pure_bind, Bool.or_false]
        exact ih _ log m hinv (by simpa [ctxtDecCost, OracleAdv.IsQueryBoundBy] using hB.2 _)
      · have hn' : nonceUsed log n = false := by simpa using hn
        have hR : ¬ Refused ℓ (nbLog log) (n, ad, msg.1) := by
          simp only [nonceUsed, decide_eq_true_eq] at hn
          simp only [Refused, nbLog, List.map_map, Function.comp_def, not_or, not_lt]
          exact ⟨hn, msg.2⟩
        simp only [ctxtGuess, hn', Bool.false_eq_true, ite_false, OracleAdv.run_query,
          ctxtFlagOracle, ctxtOracle, ctxtBad, PMF.pure_map, PMF.pure_bind, Bool.or_false,
          NonceAEAD.realOracle, hR]
        refine ih _ _ m ?_ (by simpa [ctxtDecCost, OracleAdv.IsQueryBoundBy] using hB.2 _)
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hinv e he
    | dec n ad c =>
      have hm : 1 ≤ m := by simpa [ctxtDecCost, OracleAdv.IsQueryBoundBy] using hB.1
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      by_cases hb : ctxtBad (boundedOT E ℓ) k (log, false) (.dec n ad c) = false
      · rw [Finset.sum_range_succ']
        refine le_add_right ?_
        have hbad := (ctxtBad_dec_false_iff E ℓ k log n ad c).mp hb
        have hB' := hB.2 (.msg ((boundedOT E ℓ).dec k (n, ad) c))
        simp only [ctxtDecCost, Nat.add_sub_cancel] at hB'
        simp only [ctxtGuess, OracleAdv.run_query, ctxtFlagOracle, ctxtOracle, hb,
          ctxtDecAns, PMF.pure_map, PMF.pure_bind, Bool.or_false, hbad, Bool.false_eq_true,
          Bool.false_and, ite_false]
        exact ih (.msg ((boundedOT E ℓ).dec k (n, ad) c)) log m' hinv hB'
      · have hbad : ¬ log.lookup ((n, ad), c) = (boundedOT E ℓ).dec k (n, ad) c :=
          fun h => hb ((ctxtBad_dec_false_iff E ℓ k log n ad c).mpr h)
        obtain ⟨h1, h2⟩ := ctxt_lookup_key (boundedOT E ℓ) hc k log hinv n ad c
          (by simpa [ctxtBad] using hb)
        have hl : c.1.length ≤ ℓ ∧ (E.decrypt k n ad c.1 c.2).isSome = true := by
          simp only [boundedOT] at h2
          split_ifs at h2 with hh
          · refine ⟨hh, ?_⟩
            cases hd : E.decrypt k n ad c.1 c.2 <;> simp_all
          · simp at h2
        have hf : E.forges ℓ k (n, ad, c.1, c.2) (nbLog log) = true := by
          have hn : ¬ ((n, ad, c.1, c.2) ∈ nbLog log ∨ ℓ < c.1.length) := by
            simp only [nbLog, List.mem_map, not_or, not_lt]
            refine ⟨?_, hl.1⟩
            rintro ⟨e, he, hee⟩
            apply h1
            simp only [List.mem_map]
            refine ⟨e, he, ?_⟩
            grind
          simp [NonceAEAD.forges, hn, hl.2]
        have h0 : (PMF.map (fun x => E.forges ℓ k x.1 x.2)
            (OracleAdv.run (E.realOracle ℓ k) (ctxtGuess x₀ (OracleAdv.query (CtxtQ.dec n ad c) f)
              log 0) (nbLog log))) true = 1 := by
          simp only [ctxtGuess, OracleAdv.run_ret, PMF.pure_map, hf, PMF.pure_apply]
          simp
        refine (PMF.coe_le_one _ _).trans (le_trans (le_of_eq h0.symm) ?_)
        exact Finset.single_le_sum (f := fun i => (PMF.map (fun x => E.forges ℓ k x.1 x.2)
            (OracleAdv.run (E.realOracle ℓ k) (ctxtGuess x₀ (OracleAdv.query (CtxtQ.dec n ad c) f)
              log i) (nbLog log))) true) (fun _ _ => zero_le)
          (Finset.mem_range.mpr (Nat.succ_pos m'))
    | corrupt =>
      simp only [OracleAdv.run_query, ctxtFlagOracle, ctxtOracle, ctxtBad,
        PMF.pure_map, PMF.pure_bind, Bool.or_false]
      rw [ctxtFlag_corrupted]
      exact bot_le

/-- **The decryption oracle by guessing.** For an adversary `B` of the games with at most `qd`
decryption queries, the advantage between the games is at most the sum over `i < qd` of the
INT-CTXT advantages of the forgers `ctxtGuess x₀ B [] i`. -/
theorem ctxt_adv_le_intctxt [Fintype K] [Nonempty K] (E : NonceAEAD K N AD Blk T) (ℓ : ℕ)
    (hc : ∀ k h m, (boundedOT E ℓ).dec k h ((boundedOT E ℓ).enc k h m) = some m)
    (x₀ : Entry N AD Blk T)
    (B : OracleAdv (CtxtQ N AD {m : List Blk // m.length ≤ ℓ} (List Blk × T))
      (CtxtA K {m : List Blk // m.length ≤ ℓ} (List Blk × T)) Bool)
    (qd : ℕ) (hB : B.IsQueryBoundBy ctxtDecCost qd) :
    KeyedGame.advantage (ctxtGame (boundedOT E ℓ) false) (ctxtGame (boundedOT E ℓ) true) B ≤
      ∑ i ∈ Finset.range qd, E.INTCTXT_Advantage ℓ (ctxtGuess x₀ B [] i) := by
  refine (ctxt_adv_le_bad (boundedOT E ℓ) B).trans ?_
  simp only [NonceAEAD.INTCTXT_Advantage, NonceAEAD.intctxtGame, prTrue_liftPMF, PMF.map_bind,
    PMF.bind_apply]
  rw [← tsum_mul_finset_sum]
  exact tsum_le_tsum fun k => by
    gcongr
    exact ctxt_flag_le_guess E ℓ hc x₀ k B [] qd (by simp) hB

end CatCrypt.Crypto.AEAD.NonceCtxt
