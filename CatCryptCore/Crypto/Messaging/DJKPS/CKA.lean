/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.CKACorrupt

/-!
# Key indistinguishability of continuous key agreement (Triple Ratchet, Definition 2.12)

Definitions 2.10 and 2.12 and Figure 4 of Dodis, Jost, Katsumata, Prest and Schmidt, with two
repairs, and the relation to `CKA_Corrupt_Advantage` of the core library.

Repairs of the printed definition:

* **K1.** `Corr-P` prints two `req` lines, `t_A, t_B ≤ t* - ΔPCS` and `t_P ≥ t* + ΔFS`. Their
  conjunction is unsatisfiable for `ΔPCS > 0`, and the comments of the two lines describe two
  permitted cases. The corruption condition is their disjunction.
* **K2.** The order of Remark 2.11 is a condition on the adversary in the text of Definition 2.12
  and is absent from Figure 4. Without it a party that sends repeatedly lets its peer reach
  `t* + ΔFS` by receipts alone, with the secret of the challenge still in the state of the peer.
  The oracles of the game check the order.

Readings of notation:

* `req` restricts the valid adversaries (§2.1). An oracle whose condition fails answers `none`
  and undoes the call; all conditions are functions of the calls, so the adversary knows them.
* `assert` is a winning condition (Lemma 4.4, footnote 11). Its failure sets a flag that stays
  set, and the game then returns 1 whatever the adversary outputs.
* `t ≤ t* - Δ` is over the integers and is written `t + Δ ≤ t*`.
* `max` over the challenge epochs is a supremum over `ℕ` in the reals. The advantage is signed,
  as printed.
* `CKA-Rec-P` is deterministic, as Definition 2.10 states, although line 2 of `Receive-P`
  writes it with a sampling arrow.
* `CKA-Send-P(st_P; rand)` with `rand` uniform in `R` is the algorithm `CKA-Send-P(st_P)`.

The differences from the game `cka_corrupt_game` of core are terms or hypotheses of the
theorems:

* *challenge epoch*: core draws `t*` from a distribution of the adversary; the supremum over
  these distributions is the supremum over the fixed epochs (`iSup_tStar`);
* *public value*: the adversary of the paper receives `t*` only. Its embedding `toCore` ignores
  the public value of the initialisation of core, and a core adversary is in the image when its
  oracle tree does not depend on that value (`eq_toCore`);
* *normalisation and sign*: core has the distance of the real and the ideal game. Its supremum
  over `t*` is twice the maximum of the signed advantages of an adversary and of its negation
  when the assertion does not fail;
* *correctness*: core does not check the received key. The term is `assertGain`, at most
  `failProb`, and it is zero for a scheme whose assertion does not fail;
* *scheme*: a scheme of core is a scheme of Definition 2.10 (`Scheme.ofCKADef`) when its
  initialisation is a distribution and its sending algorithm is the one with explicit coins.

## Main definitions

* `Scheme`: Definition 2.10
* `GameSt`, `oracle`, `game`: Figure 4 with the repairs K1 and K2
* `advantage`: Definition 2.12
* `failProb`, `assertGain`: the probability that the assertion fails, and the part of it at
  which the guess is wrong
* `Scheme.ofCKADef`, `toCore`: schemes and adversaries in the two games

## Main results

* `corruptAdvantage_eq_two_mul_abs`: at each challenge epoch the core advantage is twice the
  absolute value of the winning probability minus `1/2` and `assertGain`
* `iSup_tStar`: distributions of the challenge epoch give the supremum over the fixed epochs
* `half_corruptAdvantage_le_max`: half the core advantage is at most the larger advantage of
  Definition 2.12 of the adversary and of its negation
* `max_advantage_le`: the converse bound, with the term `failProb`
* `max_advantage_eq`: equality for a scheme whose assertion does not fail
* `corruptAdvantage_le_of_play_const`: the bound for a core adversary that ignores the public
  value

## References

* Y. Dodis, D. Jost, S. Katsumata, T. Prest, R. Schmidt, *Triple Ratchet: A Bandwidth Efficient
  Hybrid-Secure Signal Protocol*, EUROCRYPT 2025, full version IACR ePrint 2025/078, §2.1,
  Definition 2.10, Remark 2.11, Definition 2.12, Figure 4, Lemma 4.4
* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019, Definition 12 and Figure 3
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging.DJKPS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## Definition 2.10 -/

/-- **Definition 2.10.** A CKA protocol with initial key space `IKey`, states `St`, messages
`Msg`, key space `Key` and coins `Rand` of the sending algorithms. The algorithms are indexed by
the party `P ∈ {A, B}`. -/
structure Scheme (IKey St Msg Key Rand : Type) where
  /-- `CKA-Init-KeyGen(1^λ) →$ I_CKA`. -/
  initKeyGen : PMF IKey
  /-- `CKA-Init-P(I_CKA) →$ st_P`. -/
  initP : CKAParty → IKey → PMF St
  /-- `CKA-Send-P(st_P; rand) → (K, ρ, st_P)`. -/
  send : CKAParty → St → Rand → Key × Msg × St
  /-- `CKA-Rec-P(st_P, ρ) → (K, st_P)` with `K ∈ 𝒦 ∪ {⊥}`, deterministic. -/
  recv : CKAParty → St → Msg → Option Key × St

/-! ## Figure 4 -/

/-- The variables of Figure 4: `st_P`, `t_P`, the pairs `(K_t, ρ_t)`, and whether an `assert`
has failed. -/
structure GameSt (St Msg Key : Type) where
  /-- The states `st_P`. -/
  st : CKAParty → St
  /-- The epoch counters `t_P`. -/
  t : CKAParty → ℕ
  /-- The key and the message `(K_t, ρ_t)` of each epoch. -/
  sentAt : ℕ → Option (Key × Msg)
  /-- An `assert` has failed. -/
  won : Bool

namespace GameSt

variable {St Msg Key : Type}

/-- **Figure 4, lines 3 to 5**: the states of the two parties and the counters `t_P ← 0`. -/
def init (stA stB : St) : GameSt St Msg Key where
  st := fun | .A => stA | .B => stB
  t := fun _ => 0
  sentAt := fun _ => none
  won := false

/-- The states and the counters, on which the conditions of the game depend. -/
def counters (σ : GameSt St Msg Key) : CKAGameSt St Unit := ⟨σ.st, σ.t, ()⟩

/-- The assignments of a send of `P` with result `o`: `t_P ← t_P + 1` and
`(K_{t_P}, ρ_{t_P}, st_P) ← o`. -/
def sent (σ : GameSt St Msg Key) (P : CKAParty) (o : Key × Msg × St) : GameSt St Msg Key where
  st := Function.update σ.st P o.2.2
  t := Function.update σ.t P (σ.t P + 1)
  sentAt := Function.update σ.sentAt (σ.t P + 1) (some (o.1, o.2.1))
  won := σ.won

/-- The assignments of a receipt of `P` with result `o` at the recorded key `K`:
`t_P ← t_P + 1`, the new state, and `assert [K' = K_{t_P}]` for the received key `K'`. -/
def received [DecidableEq Key] (σ : GameSt St Msg Key) (P : CKAParty) (K : Key)
    (o : Option Key × St) : GameSt St Msg Key where
  st := Function.update σ.st P o.2
  t := Function.update σ.t P (σ.t P + 1)
  sentAt := σ.sentAt
  won := σ.won || decide (o.1 ≠ some K)

/-- **`Send-P`, lines 1 to 3, with K2.** Printed: `t_P ← t_P + 1`, then
`req [t_A, t_B ≤ t* - ΔPCS]` if the randomness is leaked; the condition reads the incremented
counter. K2 adds that `P` is the next sender of Remark 2.11, since the figure does not test
the order. -/
def allowLeak (σ : GameSt St Msg Key) (ΔPCS tStar : ℕ) (P : CKAParty) : Bool :=
  let t' := Function.update σ.t P (σ.t P + 1)
  σ.counters.canSend P && decide (max (t' .A) (t' .B) + ΔPCS ≤ tStar)

end GameSt

variable {IKey St Msg Key Rand : Type}

/-- **The oracles of Figure 4.** A refused call is the answer `none`, as is the empty answer of
`Receive-P`.

* `Send-P(rleak)` is `send P` for `rleak = false` and `sendLeak P` for `rleak = true`. It
  returns `(K_{t_P}, ρ_{t_P}, rand)`, where `rand = ⊥` without a leak.
* `Receive-P()` increments `t_P`, runs `CKA-Rec-P` on `ρ_{t_P}` and asserts `K = K_{t_P}`. With
  K2 the pair of this epoch is recorded in every reachable state (`oracle_recorded`).
* `Chall-P()` increments `t_P`, requires `t_P = t*`, sends, and returns `ρ_{t_P}` with the key
  `K_{t_P}` for `b = 0` and with a uniform key for `b = 1`.
* `Corr-P()` returns `st_P`. **K1**: printed are `req [t_A, t_B ≤ t* - ΔPCS]` and
  `req [t_P ≥ t* + ΔFS]`, whose conjunction is unsatisfiable for `ΔPCS > 0`; the condition is
  the disjunction `ckaAllowCorr`, as the comments of the two lines state.
* **K2**: printed is, in Definition 2.12 only, that the adversary "respects alternating
  communications" and that `Chall-P` has the effect of `Send-P` in this order. The figure does
  not exclude repeated sends, so the sends require `canSend` and the receipt `canRecv`. -/
noncomputable def oracle [DecidableEq Key] [Fintype Key] [Nonempty Key] [Fintype Rand]
    [Nonempty Rand] (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ) (b : Bool)
    (σ : GameSt St Msg Key) :
    CKAQuery → PMF (CKAAns St Msg Key Rand × GameSt St Msg Key)
  | .send P =>
    if σ.counters.canSend P then
      (PMF.uniformFintype Rand).map fun rand =>
        let o := S.send P (σ.st P) rand
        (.out o.2.1 o.1, σ.sent P o)
    else PMF.pure (.none, σ)
  | .sendLeak P =>
    if σ.allowLeak ΔPCS tStar P then
      (PMF.uniformFintype Rand).map fun rand =>
        let o := S.send P (σ.st P) rand
        (.leak o.2.1 o.1 rand, σ.sent P o)
    else PMF.pure (.none, σ)
  | .recv P =>
    if σ.counters.canRecv P then
      match σ.sentAt (σ.t P + 1) with
      | some (K, ρ) => PMF.pure (.none, σ.received P K (S.recv P (σ.st P) ρ))
      | none => PMF.pure (.none, σ)
    else PMF.pure (.none, σ)
  | .chall P =>
    if σ.counters.canSend P && σ.t P + 1 == tStar then
      (PMF.uniformFintype Rand).bind fun rand =>
        let o := S.send P (σ.st P) rand
        (if b then PMF.uniformFintype Key else PMF.pure o.1).map fun K =>
          (.out o.2.1 K, σ.sent P o)
    else PMF.pure (.none, σ)
  | .corrupt P =>
    if ckaAllowCorr ΔFS ΔPCS tStar σ.counters P then PMF.pure (.state (σ.st P), σ)
    else PMF.pure (.none, σ)

/-- The adversary of Figure 4: from `t*`, oracle calls and the guess `b'`. The queries and
answers are those of the core game. -/
abbrev Adversary (St Msg Key Rand : Type) : Type 1 :=
  ℕ → OracleAdv CKAQuery (CKAAns St Msg Key Rand) Bool

/-- The adversary with the negated guess. -/
def Adversary.negate (A : Adversary St Msg Key Rand) : Adversary St Msg Key Rand :=
  fun tStar => (A tStar).bind fun b' => .ret (!b')

variable [DecidableEq Key] [Fintype Key] [Nonempty Key] [Fintype Rand] [Nonempty Rand]

/-- **Figure 4, lines 2 to 6**, at the bit `b`: the guess and the final variables. -/
noncomputable def gameRun (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ) (b : Bool)
    (A : Adversary St Msg Key Rand) : PMF (Bool × GameSt St Msg Key) :=
  S.initKeyGen.bind fun I =>
    (S.initP .A I).bind fun stA =>
      (S.initP .B I).bind fun stB =>
        OracleAdv.run (oracle S ΔFS ΔPCS tStar b) (A tStar) (GameSt.init stA stB)

/-- **Figure 4**, the game at the challenge epoch `t*`: `b ←$ {0, 1}`, the run, and
`return [b = b']`; it returns 1 also when an `assert` has failed. -/
noncomputable def game (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ)
    (A : Adversary St Msg Key Rand) : PMF Bool :=
  (PMF.uniformFintype Bool).bind fun b =>
    (gameRun S ΔFS ΔPCS tStar b A).map fun x => x.2.won || (x.1 == b)

/-- **Definition 2.12 (key indistinguishability)**, the advantage
`max_{t*} (Pr[Game_{A,ΔFS,ΔPCS,t*} = 1] - 1/2)` for positive integers `ΔFS` and `ΔPCS`, in the
game of Figure 4 with the repairs K1 and K2. -/
noncomputable def advantage (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS : ℕ+)
    (A : Adversary St Msg Key Rand) : ℝ :=
  ⨆ tStar : ℕ, ((game S ΔFS ΔPCS tStar A true).toReal - 1 / 2)

/-! ## The terms of the comparison -/

/-- The probability that an `assert` of Figure 4 fails. -/
noncomputable def failProb (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ)
    (A : Adversary St Msg Key Rand) : ℝ≥0∞ :=
  ((PMF.uniformFintype Bool).bind fun b =>
    (gameRun S ΔFS ΔPCS tStar b A).map fun x => x.2.won) true

/-- The probability that an `assert` fails and the guess is wrong: the part of the winning
probability that is due to correctness. -/
noncomputable def assertGain (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ)
    (A : Adversary St Msg Key Rand) : ℝ≥0∞ :=
  ((PMF.uniformFintype Bool).bind fun b =>
    (gameRun S ΔFS ΔPCS tStar b A).map fun x => x.2.won && !(x.1 == b)) true

/-- The probability of the guess `b' = 1` at the bit `b`. -/
noncomputable def outProb (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ) (b : Bool)
    (A : Adversary St Msg Key Rand) : ℝ≥0∞ :=
  (gameRun S ΔFS ΔPCS tStar b A).map Prod.fst true

/-! ## Probabilities of events -/

private theorem map_true_split {X : Type} (p : PMF X) (f g : X → Bool) :
    p.map f true = p.map (fun x => f x && g x) true + p.map (fun x => f x && !g x) true := by
  simp only [PMF.map_apply, ← tsum_add]
  refine tsum_congr fun x => ?_
  cases f x <;> cases g x <;> simp

private theorem toReal_map_not {X : Type} (p : PMF X) (f : X → Bool) :
    (p.map (fun x => !f x) true).toReal = 1 - (p.map f true).toReal := by
  have h : (1 : ℝ≥0∞) = p.map f true + p.map (fun x => !f x) true := by
    simpa [PMF.map_const] using map_true_split p (fun _ => true) f
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
  linarith

private theorem toReal_coin_bind (f : Bool → PMF Bool) :
    (((PMF.uniformFintype Bool).bind f) true).toReal =
      ((f true true).toReal + (f false true).toReal) / 2 := by
  simp [PMF.bind_apply, tsum_fintype, ENNReal.toReal_add, ENNReal.mul_ne_top, PMF.apply_ne_top]
  ring

private theorem toReal_apply_le_one {X : Type} (p : PMF X) (x : X) : (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

private theorem toReal_tsub_max {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ((x - y) ⊔ (y - x)).toReal = |x.toReal - y.toReal| := by
  rcases le_total x y with h | h
  · have := ENNReal.toReal_mono hy h
    simp [tsub_eq_zero_of_le h, ENNReal.toReal_sub_of_le h hy, abs_of_nonpos, this]
  · have := ENNReal.toReal_mono hx h
    simp [tsub_eq_zero_of_le h, ENNReal.toReal_sub_of_le h hx, abs_of_nonneg, this]

variable (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ)
  (A : Adversary St Msg Key Rand)

/-- The winning probability minus `1/2` is half the signed difference of the probabilities of
the guess 1 at the two bits, plus `assertGain`. -/
theorem game_sub_half :
    (game S ΔFS ΔPCS tStar A true).toReal - 1 / 2 =
      ((outProb S ΔFS ΔPCS tStar true A).toReal - (outProb S ΔFS ΔPCS tStar false A).toReal) / 2
        + (assertGain S ΔFS ΔPCS tStar A).toReal := by
  have h : ∀ b, ((gameRun S ΔFS ΔPCS tStar b A).map (fun x => x.2.won || (x.1 == b)) true) =
      (gameRun S ΔFS ΔPCS tStar b A).map (fun x => x.1 == b) true +
        (gameRun S ΔFS ΔPCS tStar b A).map (fun x => x.2.won && !(x.1 == b)) true := by
    intro b
    rw [map_true_split _ _ fun x => x.1 == b]
    congr 3 <;> funext x <;> grind
  have h₁ : (fun x : Bool × GameSt St Msg Key => x.1 == true) = Prod.fst := by grind
  have h₀ : (fun x : Bool × GameSt St Msg Key => x.1 == false) = fun x => !x.1 := by grind
  simp only [game, assertGain, outProb, toReal_coin_bind, h,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h₁, h₀, toReal_map_not]
  ring

/-- Negating the guess negates the output of the run and keeps the final variables. -/
theorem gameRun_negate (b : Bool) :
    gameRun S ΔFS ΔPCS tStar b A.negate =
      (gameRun S ΔFS ΔPCS tStar b A).map fun x => (!x.1, x.2) := by
  simp only [gameRun, Adversary.negate, OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind]
  rfl

/-- The probability of the guess 1 of the negated adversary. -/
theorem outProb_negate (b : Bool) :
    (outProb S ΔFS ΔPCS tStar b A.negate).toReal =
      1 - (outProb S ΔFS ΔPCS tStar b A).toReal := by
  simp only [outProb, gameRun_negate, PMF.map_comp]
  exact toReal_map_not _ _

/-- The terms `assertGain` of an adversary and of its negation sum to `failProb`. -/
theorem assertGain_add_negate :
    (assertGain S ΔFS ΔPCS tStar A).toReal + (assertGain S ΔFS ΔPCS tStar A.negate).toReal =
      (failProb S ΔFS ΔPCS tStar A).toReal := by
  have h : ∀ b, (gameRun S ΔFS ΔPCS tStar b A).map (fun x => x.2.won) true =
      (gameRun S ΔFS ΔPCS tStar b A).map (fun x => x.2.won && !(x.1 == b)) true +
        (gameRun S ΔFS ΔPCS tStar b A.negate).map (fun x => x.2.won && !(x.1 == b)) true := by
    intro b
    rw [map_true_split _ _ fun x => !(x.1 == b), gameRun_negate, PMF.map_comp]
    congr 3
    funext x
    cases b <;> simp
  simp only [assertGain, failProb, toReal_coin_bind, h,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  ring

/-- `assertGain` is at most `failProb`. -/
theorem assertGain_le_failProb :
    (assertGain S ΔFS ΔPCS tStar A).toReal ≤ (failProb S ΔFS ΔPCS tStar A).toReal := by
  grind [assertGain_add_negate, ENNReal.toReal_nonneg]

/-- At one challenge epoch, half the distance of the two bits is at most the larger of the
signed advantages of the adversary and of its negation. -/
theorem half_abs_le_max :
    |(outProb S ΔFS ΔPCS tStar false A).toReal - (outProb S ΔFS ΔPCS tStar true A).toReal| / 2 ≤
      max ((game S ΔFS ΔPCS tStar A true).toReal - 1 / 2)
        ((game S ΔFS ΔPCS tStar A.negate true).toReal - 1 / 2) := by
  grind [game_sub_half, outProb_negate, ENNReal.toReal_nonneg]

/-- At one challenge epoch, the signed advantages of the adversary and of its negation are at
most half the distance of the two bits plus `failProb`. -/
theorem max_le_half_abs :
    max ((game S ΔFS ΔPCS tStar A true).toReal - 1 / 2)
        ((game S ΔFS ΔPCS tStar A.negate true).toReal - 1 / 2) ≤
      |(outProb S ΔFS ΔPCS tStar false A).toReal - (outProb S ΔFS ΔPCS tStar true A).toReal| / 2
        + (failProb S ΔFS ΔPCS tStar A).toReal := by
  grind [game_sub_half, outProb_negate, assertGain_add_negate, ENNReal.toReal_nonneg]

omit S ΔFS ΔPCS tStar A

/-! ## The game of core -/

variable (C : CKADef St Msg Key) [CKACoins C Rand]

/-- A scheme of core as a scheme of Definition 2.10: the initial key is the triple of the
public value and the two states, distributed as `ι`, and both parties have the same algorithms. -/
noncomputable def Scheme.ofCKADef (ι : PMF (Msg × St × St)) :
    Scheme (Msg × St × St) St Msg Key Rand where
  initKeyGen := ι
  initP := fun P I => PMF.pure (match P with | .A => I.2.1 | .B => I.2.2)
  send _ s r :=
    let o := CKACoins.sendR (C := C) s r
    (o.2.2, o.2.1, o.1)
  recv _ s ρ := (some (C.recv s ρ).2, (C.recv s ρ).1)

/-- An adversary of Figure 4 as an adversary of core, with the distribution `τ` of the challenge
epoch: it ignores the public value of the initialisation. -/
def toCore (A : Adversary St Msg Key Rand) (τ : PMF ℕ) : CKACorruptAdv St Msg Key Rand Bool where
  tStar := τ
  play tStar _ := A tStar

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] [Fintype Rand] [Nonempty Rand] in
/-- A core adversary whose oracle tree does not depend on the public value is an adversary of
Figure 4 with a distribution of the challenge epoch. -/
theorem eq_toCore (B : CKACorruptAdv St Msg Key Rand Bool) (pub₀ : Msg)
    (hB : ∀ t pub, B.play t pub = B.play t pub₀) :
    B = toCore (fun t => B.play t pub₀) B.tStar := by
  obtain ⟨τ, play⟩ := B
  simp only [toCore, CKACorruptAdv.mk.injEq, true_and]
  funext t pub
  exact hB t pub

namespace GameSt

/-- The variables of Figure 4 as a state of the core game: the message in transit is that of
the latest epoch, and `pub` before the first. -/
def toCKAGameSt (σ : GameSt St Msg Key) (pub : Msg) : CKAGameSt St Msg where
  st := σ.st
  t := σ.t
  msg := ((σ.sentAt (max (σ.t .A) (σ.t .B))).map Prod.snd).getD pub

/-- Each epoch up to the larger counter has a recorded key and message. -/
def Recorded (σ : GameSt St Msg Key) : Prop :=
  ∀ e, e < max (σ.t .A) (σ.t .B) → ∃ x, σ.sentAt (e + 1) = some x

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] in
/-- Before the first epoch there is no pair to record. -/
theorem recorded_init (stA stB : St) : (init stA stB : GameSt St Msg Key).Recorded := by
  simp [Recorded, init]

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] in
/-- After a send in turn, the larger counter is the counter of the sender. -/
theorem max_update_of_canSend {σ : GameSt St Msg Key} {P : CKAParty}
    (h : σ.counters.canSend P = true) :
    max (Function.update σ.t P (σ.t P + 1) .A) (Function.update σ.t P (σ.t P + 1) .B) =
      σ.t P + 1 := by
  cases P <;> simp [counters, CKAGameSt.canSend] at h ⊢ <;> omega

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] in
/-- A receipt in turn keeps the larger counter, which is the epoch that the receiver enters. -/
theorem max_update_of_canRecv {σ : GameSt St Msg Key} {P : CKAParty}
    (h : σ.counters.canRecv P = true) :
    max (Function.update σ.t P (σ.t P + 1) .A) (Function.update σ.t P (σ.t P + 1) .B) =
        max (σ.t .A) (σ.t .B) ∧
      max (σ.t .A) (σ.t .B) = σ.t P + 1 := by
  cases P <;> simp [counters, CKAGameSt.canRecv] at h ⊢ <;> omega

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] in
/-- A send in turn is a send of the core game. -/
theorem toCKAGameSt_sent {σ : GameSt St Msg Key} {P : CKAParty}
    (h : σ.counters.canSend P = true) (o : Key × Msg × St) (pub : Msg) :
    (σ.sent P o).toCKAGameSt pub = (σ.toCKAGameSt pub).sent P o.2.2 o.2.1 := by
  simp [toCKAGameSt, sent, CKAGameSt.sent, max_update_of_canSend h]

omit [Fintype Key] [Nonempty Key] in
/-- A receipt in turn is a receipt of the core game. -/
theorem toCKAGameSt_received {σ : GameSt St Msg Key} {P : CKAParty}
    (h : σ.counters.canRecv P = true) (K : Key) (o : Option Key × St) (pub : Msg) :
    (σ.received P K o).toCKAGameSt pub = (σ.toCKAGameSt pub).recvd P o.2 := by
  simp [toCKAGameSt, received, CKAGameSt.recvd, (max_update_of_canRecv h).1]

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] in
/-- A send in turn records the pair of the epoch it opens. -/
theorem Recorded.sent {σ : GameSt St Msg Key} (hσ : σ.Recorded) {P : CKAParty}
    (h : σ.counters.canSend P = true) (o : Key × Msg × St) : (σ.sent P o).Recorded := by
  intro e he
  simp only [GameSt.sent, max_update_of_canSend h] at he ⊢
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
  · obtain ⟨x, hx⟩ := hσ e (by cases P <;> omega)
    exact ⟨x, by simp [hx, hlt.ne]⟩
  · simp

omit [Fintype Key] [Nonempty Key] in
/-- A receipt in turn opens no epoch. -/
theorem Recorded.received {σ : GameSt St Msg Key} (hσ : σ.Recorded) {P : CKAParty}
    (h : σ.counters.canRecv P = true) (K : Key) (o : Option Key × St) :
    (σ.received P K o).Recorded := by
  intro e he
  simp only [GameSt.received, (max_update_of_canRecv h).1] at he ⊢
  exact hσ e he

omit [DecidableEq Key] [Fintype Key] [Nonempty Key] in
/-- The condition of the leaking send of Figure 4 with K2 is the leakage gate of core. -/
theorem allowLeak_eq (σ : GameSt St Msg Key) (pub : Msg) (ΔPCS tStar : ℕ) (P : CKAParty) :
    σ.allowLeak ΔPCS tStar P = ckaAllowLeak ΔPCS tStar (σ.toCKAGameSt pub) P := by
  have hs : (σ.toCKAGameSt pub).canSend P = σ.counters.canSend P :=
    CKAGameSt.canSend_eq_of_t rfl P
  simp only [allowLeak, ckaAllowLeak, hs]
  cases h : σ.counters.canSend P
  · simp
  · simp only [max_update_of_canSend h]
    rfl

end GameSt

/-- Every oracle of Figure 4 preserves `GameSt.Recorded`. -/
theorem oracle_recorded (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS tStar : ℕ) (b : Bool)
    (σ : GameSt St Msg Key) (q : CKAQuery) (x : CKAAns St Msg Key Rand × GameSt St Msg Key)
    (hσ : σ.Recorded) (hx : x ∈ (oracle S ΔFS ΔPCS tStar b σ q).support) : x.2.Recorded := by
  cases q with
  | send P =>
    cases h : σ.counters.canSend P <;> simp [oracle, h] at hx <;>
      grind [GameSt.Recorded.sent]
  | recv P =>
    cases h : σ.counters.canRecv P <;> rcases h' : σ.sentAt (σ.t P + 1) with _ | ⟨K, ρ⟩ <;>
      simp [oracle, h, h'] at hx <;> grind [GameSt.Recorded.received]
  | chall P =>
    cases h : σ.counters.canSend P <;> cases h' : (σ.t P + 1 == tStar) <;>
      simp [oracle, h, h'] at hx <;> grind [GameSt.Recorded.sent]
  | corrupt P =>
    cases h : ckaAllowCorr ΔFS ΔPCS tStar σ.counters P <;> simp [oracle, h] at hx <;> grind
  | sendLeak P =>
    cases h : σ.allowLeak ΔPCS tStar P <;> simp [oracle, h] at hx <;>
      grind [GameSt.Recorded.sent, GameSt.allowLeak]

/-- One call of the oracle of core is one call of the oracle of Figure 4, with the variables
mapped by `GameSt.toCKAGameSt`. -/
theorem ckaCorruptOracle_eq (ι : PMF (Msg × St × St)) (hC : CKACoins.Sound C)
    (ΔFS ΔPCS tStar : ℕ) (b : Bool) (pub : Msg) (σ : GameSt St Msg Key) (hσ : σ.Recorded)
    (q : CKAQuery) :
    ckaCorruptOracle C ΔFS ΔPCS tStar b (σ.toCKAGameSt pub) q =
      liftPMF ((oracle (Scheme.ofCKADef C ι) ΔFS ΔPCS tStar b σ q).map
        fun x => (x.1, x.2.toCKAGameSt pub)) := by
  have hs : ∀ P, (σ.toCKAGameSt pub).canSend P = σ.counters.canSend P :=
    fun P => CKAGameSt.canSend_eq_of_t rfl P
  have hr : ∀ P, (σ.toCKAGameSt pub).canRecv P = σ.counters.canRecv P :=
    fun P => CKAGameSt.canRecv_eq_of_t rfl P
  have hst : (σ.toCKAGameSt pub).st = σ.st := rfl
  have ht : (σ.toCKAGameSt pub).t = σ.t := rfl
  cases q with
  | send P =>
    simp only [ckaCorruptOracle, oracle, hs, hst]
    cases h : σ.counters.canSend P <;>
      simp [hC _, Scheme.ofCKADef, GameSt.toCKAGameSt_sent, h, sample_eq_liftPMF, liftPMF_pure,
        liftPMF_bind_liftPMF, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | recv P =>
    simp only [ckaCorruptOracle, oracle, hr, hst]
    cases h : σ.counters.canRecv P
    · simp [liftPMF_pure, PMF.pure_map]
    · obtain ⟨x, hx⟩ := hσ (σ.t P) (by have := (GameSt.max_update_of_canRecv h).2; omega)
      have hm : (σ.toCKAGameSt pub).msg = x.2 := by
        simp [GameSt.toCKAGameSt, (GameSt.max_update_of_canRecv h).2, hx]
      simp [hx, hm, Scheme.ofCKADef, GameSt.toCKAGameSt_received h, liftPMF_pure, PMF.pure_map]
  | chall P =>
    simp only [ckaCorruptOracle, oracle, hs, hst, ht]
    cases h : σ.counters.canSend P <;> cases h' : (σ.t P + 1 == tStar) <;> cases b <;>
      simp [hC _, Scheme.ofCKADef, GameSt.toCKAGameSt_sent, h, sample_eq_liftPMF, liftPMF_pure,
        liftPMF_bind_liftPMF, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | corrupt P =>
    have hc : ckaAllowCorr ΔFS ΔPCS tStar (σ.toCKAGameSt pub) P =
        ckaAllowCorr ΔFS ΔPCS tStar σ.counters P :=
      CKAGameSt.allowCorr_eq_of_t rfl ΔFS ΔPCS tStar P
    simp only [ckaCorruptOracle, oracle, hst, hc]
    cases ckaAllowCorr ΔFS ΔPCS tStar σ.counters P <;> simp [liftPMF_pure, PMF.pure_map]
  | sendLeak P =>
    simp only [ckaCorruptOracle, oracle, ← GameSt.allowLeak_eq, hst]
    cases h : σ.allowLeak ΔPCS tStar P
    · simp [liftPMF_pure, PMF.pure_map]
    · have h' : σ.counters.canSend P = true := by grind [GameSt.allowLeak]
      simp [Scheme.ofCKADef, GameSt.toCKAGameSt_sent h', sample_eq_liftPMF, liftPMF_pure,
        liftPMF_bind_liftPMF, ← PMF.bind_pure_comp, Function.comp_def]

/-- A run against the oracle of core is the run against the oracle of Figure 4, with the
variables mapped by `GameSt.toCKAGameSt`. -/
theorem runSP_eq (ι : PMF (Msg × St × St)) (hC : CKACoins.Sound C)
    (ΔFS ΔPCS tStar : ℕ) (b : Bool) (pub : Msg)
    (T : OracleAdv CKAQuery (CKAAns St Msg Key Rand) Bool) (σ : GameSt St Msg Key)
    (hσ : σ.Recorded) :
    OracleAdv.runSP (ckaCorruptOracle C ΔFS ΔPCS tStar b) T (σ.toCKAGameSt pub) =
      liftPMF ((OracleAdv.run (oracle (Scheme.ofCKADef C ι) ΔFS ΔPCS tStar b) T σ).map
        fun x => (x.1, x.2.toCKAGameSt pub)) := by
  induction T generalizing σ with
  | ret a => simp [OracleAdv.runSP, liftPMF_pure, PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.runSP, ih _ _ hσ, liftPMF_bind_liftPMF, OracleAdv.run_rand, PMF.map_bind]
  | query d k ih =>
    simp only [OracleAdv.runSP, OracleAdv.run_query,
      ckaCorruptOracle_eq C ι hC ΔFS ΔPCS tStar b pub σ hσ, PMF.map_bind]
    funext h
    rw [liftPMF_bind_apply, PMF.bind_map]
    simp only [liftPMF, PMF.map_bind]
    refine PMF.bind_congr_support _ _ _ fun x hx => ?_
    exact congrFun (ih x.1 x.2 (oracle_recorded _ _ _ _ _ _ _ _ hσ hx)) h

/-- **The game of core as Figure 4.** With the bit `b`, core returns the guess of Figure 4 at a
challenge epoch drawn from `τ`. -/
theorem cka_corrupt_game_toCore (ι : PMF (Msg × St × St)) (hι : C.init = liftPMF ι)
    (hC : CKACoins.Sound C) (ΔFS ΔPCS : ℕ) (b : Bool) (A : Adversary St Msg Key Rand)
    (τ : PMF ℕ) :
    cka_corrupt_game C ΔFS ΔPCS b (toCore A τ) =
      liftPMF (τ.bind fun t =>
        (gameRun (Scheme.ofCKADef C ι) ΔFS ΔPCS t b A).map Prod.fst) := by
  have h : ∀ (t : ℕ) (i : Msg × St × St),
      OracleAdv.runSP (ckaCorruptOracle C ΔFS ΔPCS t b) (A t) (CKAGameSt.init i.1 i.2.1 i.2.2) =
        liftPMF ((OracleAdv.run (oracle (Scheme.ofCKADef C ι) ΔFS ΔPCS t b) (A t)
          (GameSt.init i.2.1 i.2.2)).map fun x => (x.1, x.2.toCKAGameSt i.1)) :=
    fun t i => runSP_eq C ι hC ΔFS ΔPCS t b i.1 (A t) _ (GameSt.recorded_init _ _)
  simp [cka_corrupt_game, toCore, hι, h, gameRun, Scheme.ofCKADef, liftPMF_bind_pure,
    liftPMF_bind_liftPMF, PMF.map_comp, PMF.map_bind, PMF.pure_bind, Function.comp_def]

variable (ι : PMF (Msg × St × St)) (hι : C.init = liftPMF ι) (hC : CKACoins.Sound C)

include hι hC

/-- The core advantage as a distance of probabilities of the guess 1 of Figure 4. -/
theorem corruptAdvantage_toCore (ΔFS ΔPCS : ℕ) (A : Adversary St Msg Key Rand) (τ : PMF ℕ) :
    CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ) =
      ((∑' t, τ t * outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t false A) -
          ∑' t, τ t * outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t true A) ⊔
        ((∑' t, τ t * outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t true A) -
          ∑' t, τ t * outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t false A) := by
  simp only [CKA_Corrupt_Advantage, Advantage, cka_corrupt_game_toCore C ι hι hC, prTrue_liftPMF,
    PMF.bind_apply, outProb]

/-- The core advantage at a fixed challenge epoch. -/
theorem corruptAdvantage_pure (ΔFS ΔPCS tStar : ℕ) (A : Adversary St Msg Key Rand) :
    (CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A (PMF.pure tStar))).toReal =
      |(outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS tStar false A).toReal -
        (outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS tStar true A).toReal| := by
  simp only [CKA_Corrupt_Advantage, Advantage, cka_corrupt_game_toCore C ι hι hC, prTrue_liftPMF,
    PMF.pure_bind]
  exact toReal_tsub_max (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- **The core advantage and Figure 4 at each challenge epoch**: twice the distance from `1/2`
of the winning probability without the term `assertGain` of correctness. -/
theorem corruptAdvantage_eq_two_mul_abs (ΔFS ΔPCS tStar : ℕ) (A : Adversary St Msg Key Rand) :
    (CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A (PMF.pure tStar))).toReal =
      2 * |(game (Scheme.ofCKADef C ι) ΔFS ΔPCS tStar A true).toReal - 1 / 2 -
        (assertGain (Scheme.ofCKADef C ι) ΔFS ΔPCS tStar A).toReal| := by
  rw [corruptAdvantage_pure C ι hι hC, game_sub_half]
  grind

omit [DecidableEq Key] in
/-- **The quantification over `t*`**: the supremum of the core advantage over the distributions
of the challenge epoch is its supremum over the fixed epochs. -/
theorem iSup_tStar (ΔFS ΔPCS : ℕ) (A : Adversary St Msg Key Rand) :
    (⨆ τ : PMF ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ)) =
      ⨆ t : ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A (PMF.pure t)) := by
  classical
  set s := ⨆ t : ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A (PMF.pure t))
  refine le_antisymm (iSup_le fun τ => ?_)
    (iSup_le fun t => le_iSup_of_le (PMF.pure t) le_rfl)
  have mix : ∀ f g : ℕ → ℝ≥0∞, (∀ t, f t - g t ≤ s) →
      (∑' t, τ t * f t) - ∑' t, τ t * g t ≤ s := by
    intro f g hfg
    rw [tsub_le_iff_right]
    calc ∑' t, τ t * f t ≤ ∑' t, τ t * (s + g t) := by
          gcongr with t
          exact tsub_le_iff_right.mp (hfg t)
      _ = s + ∑' t, τ t * g t := by
          simp [mul_add, tsum_add, ENNReal.tsum_mul_right]
  have hp : ∀ t,
      (outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t false A -
          outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t true A) ⊔
        (outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t true A -
          outProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t false A) ≤ s := by
    intro t
    refine le_trans (le_of_eq ?_) (le_iSup _ t)
    simp [corruptAdvantage_toCore C ι hι hC, PMF.pure_apply]
  rw [corruptAdvantage_toCore C ι hι hC]
  exact sup_le (mix _ _ fun t => le_sup_left.trans (hp t))
    (mix _ _ fun t => le_sup_right.trans (hp t))

omit hι hC in
private theorem advantage_bddAbove (S : Scheme IKey St Msg Key Rand) (ΔFS ΔPCS : ℕ)
    (A : Adversary St Msg Key Rand) :
    BddAbove (Set.range fun t : ℕ => (game S ΔFS ΔPCS t A true).toReal - 1 / 2) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; grind [toReal_apply_le_one]⟩

omit hι hC [DecidableEq Key] in
private theorem corruptAdvantage_le_one (ΔFS ΔPCS : ℕ)
    (B : CKACorruptAdv St Msg Key Rand Bool) : CKA_Corrupt_Advantage C ΔFS ΔPCS B ≤ 1 :=
  sup_le (tsub_le_self.trans (prTrue_le_one _ _)) (tsub_le_self.trans (prTrue_le_one _ _))

omit hι hC [DecidableEq Key] in
private theorem iSup_corruptAdvantage_ne_top (ΔFS ΔPCS : ℕ) (A : Adversary St Msg Key Rand) :
    (⨆ τ : PMF ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => corruptAdvantage_le_one C _ _ _)

/-- **Definition 2.12 bounds the core advantage**: for every distribution of the challenge epoch,
half the core advantage is at most the larger of the advantages of the adversary and of its
negation. No correctness hypothesis is needed, since a failed `assert` only adds wins. -/
theorem half_corruptAdvantage_le_max (ΔFS ΔPCS : ℕ+) (A : Adversary St Msg Key Rand) :
    (⨆ τ : PMF ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ)).toReal / 2 ≤
      max (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS A)
        (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS A.negate) := by
  rw [iSup_tStar C ι hι hC, ENNReal.toReal_iSup fun t =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (corruptAdvantage_le_one C _ _ _),
    div_le_iff₀ two_pos]
  refine ciSup_le fun t => ?_
  rw [corruptAdvantage_pure C ι hι hC, ← div_le_iff₀ two_pos]
  exact (half_abs_le_max _ _ _ t A).trans
    (max_le_max (le_ciSup (advantage_bddAbove _ _ _ A) t)
      (le_ciSup (advantage_bddAbove _ _ _ A.negate) t))

/-- **The core advantage bounds Definition 2.12**, up to the probability that the assertion of
correctness fails. -/
theorem max_advantage_le (ΔFS ΔPCS : ℕ+) (A : Adversary St Msg Key Rand) :
    max (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS A)
        (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS A.negate) ≤
      (⨆ τ : PMF ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ)).toReal / 2 +
        (⨆ t : ℕ, failProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t A).toReal := by
  have hadv := iSup_corruptAdvantage_ne_top C ΔFS ΔPCS A
  have hfail : (⨆ t : ℕ, failProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t A) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun t => PMF.coe_le_one _ _)
  have h : ∀ t, max ((game (Scheme.ofCKADef C ι) ΔFS ΔPCS t A true).toReal - 1 / 2)
      ((game (Scheme.ofCKADef C ι) ΔFS ΔPCS t A.negate true).toReal - 1 / 2) ≤
      (⨆ τ : PMF ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ)).toReal / 2 +
        (⨆ t : ℕ, failProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t A).toReal := by
    intro t
    refine (max_le_half_abs _ _ _ t A).trans ?_
    rw [← corruptAdvantage_pure C ι hι hC]
    gcongr
    · exact le_iSup_of_le (PMF.pure t) le_rfl
    · exact le_iSup_of_le t le_rfl
  exact max_le (ciSup_le fun t => (le_max_left _ _).trans (h t))
    (ciSup_le fun t => (le_max_right _ _).trans (h t))

/-- **Definition 2.12 is the corruption game of core**, for a scheme whose assertion does not
fail: the larger of the advantages of an adversary and of its negation is half the supremum of
`CKA_Corrupt_Advantage` over the distributions of the challenge epoch. -/
theorem max_advantage_eq (ΔFS ΔPCS : ℕ+) (A : Adversary St Msg Key Rand)
    (hcorr : ∀ t, failProb (Scheme.ofCKADef C ι) ΔFS ΔPCS t A = 0) :
    max (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS A)
        (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS A.negate) =
      (⨆ τ : PMF ℕ, CKA_Corrupt_Advantage C ΔFS ΔPCS (toCore A τ)).toReal / 2 :=
  le_antisymm (by simpa [hcorr] using max_advantage_le C ι hι hC ΔFS ΔPCS A)
    (half_corruptAdvantage_le_max C ι hι hC ΔFS ΔPCS A)

/-- **The public value**: a core adversary whose oracle tree does not depend on the public value
has at most twice the larger advantage of Definition 2.12 of its tree and of the negation. -/
theorem corruptAdvantage_le_of_play_const (ΔFS ΔPCS : ℕ+)
    (B : CKACorruptAdv St Msg Key Rand Bool) (pub₀ : Msg)
    (hB : ∀ t pub, B.play t pub = B.play t pub₀) :
    (CKA_Corrupt_Advantage C ΔFS ΔPCS B).toReal / 2 ≤
      max (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS fun t => B.play t pub₀)
        (advantage (Scheme.ofCKADef C ι) ΔFS ΔPCS
          (Adversary.negate fun t => B.play t pub₀)) := by
  refine le_trans ?_ (half_corruptAdvantage_le_max C ι hι hC ΔFS ΔPCS _)
  gcongr
  · exact iSup_corruptAdvantage_ne_top C _ _ _
  · conv_lhs => rw [eq_toCore B pub₀ hB]
    exact le_iSup_of_le B.tStar le_rfl

end CatCrypt.Crypto.Messaging.DJKPS
