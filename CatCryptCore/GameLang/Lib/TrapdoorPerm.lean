/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.TrapdoorPermutation
public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.MultiKey
public import CatCryptCore.GameLang.Lib.SideRelabel
public import CatCryptCore.ForMathlib.PMFUniformBind
public import CatCryptCore.Crypto.UCRoundHybrid
public import CatCryptCore.ForMathlib.PMFPi
public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.TypedAdv
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# CryptoVerif's equivalences for a trapdoor permutation, in the library

CryptoVerif's library states two equivalences for a one-way trapdoor permutation. `ow` has `nK`
key pairs, each with `nF` uniform preimages; the oracle `Oeq` compares a guess with a preimage,
and the right side answers `Oeq` by `false` until the preimage has been opened by `Ox`. Its
difference is at most `nK × nF` times one-wayness. `remove_invf` replaces the inverse of a
uniform value by the value and the value by its image, with difference 0.

The games of both equivalences are keyed games over eager key material. The equivalence of side
packages of `remove_invf`, `removeInvfEquiv`, is built by `CvEquiv.ofReuse` from the one-shot
games of its two stateless sides (`Side.game`). In a side the key pair is one key and the `n`
uniform values are one key of a type whose carrier is the functions `Fin n → X`, read at the slot
`i` by the function symbol `at(xs, i)`; the slot of `ant` is the argument `vi` and that of `im`
the argument `vj`. The symbols of the permutation in a signature are given by `TdpSyms`. The
keyed game of each side answers as the corresponding keyed game above through a relabelling of
queries and answers (`side_accept_eq_mapQueryAnswer_of_safeQ`), so the advantage between the
replications is the advantage of the relabelled adversary between `removeInvfL` and
`removeInvfR`, which is 0. The equivalence of the one-way game of `ow` is `Lib/OneWay.lean`.

## Main results

* `OwQ`, `OwA`, `owOracle`, `owGame` — the games of `ow` on eager keys and preimages.
* `owGuessOrc`, `owGuessRed` — the reduction at one key and one preimage to `OW_Advantage`.
* `ow_adv_le` — the bound on the advantage by the sum over keys and preimages of `OW_Advantage`
  of `owGuessRed`.
* `RemoveQ`, `removeInvfL`, `removeInvfR`, `removeInvf_adv` — the games of `remove_invf`, with
  advantage 0.
* `TdpSyms` — a trapdoor permutation and uniform tables of `n` values in a signature, with
  the admission `Ok` of the slot arguments (by default every value).
* `side_accept_eq_mapQueryAnswer_of_safeQ` — the keyed game of a side whose keys and answers
  are those of a stateless keyed game, along encodings, accepts as that game against the
  relabelled adversary, for an adversary asking admitted queries.
* `RemoveOp`, `removeSide`, `removeSide_toPkgOk`, `removeNq`,
  `removeOne`, `removeInvfEquiv` — the operations, sides, side conditions, replication
  parameters, one-shot games and equivalence of side packages of `remove_invf`, at bound 0.
* `removeQOk`, `removeAOk`, `accept_removeSide_left_of_safeQ`,
  `accept_removeSide_right_of_safeQ` — the admitted queries and answers, and the sides for
  adversaries asking admitted queries.
* `removeInvfEquivTyped` — `remove_invf` against typed adversaries, at a signature whose
  slots are read at the values of their type (a signature of typed primitives), at bound 0.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.SquirrelLogic CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable (T : TrapdoorPerm) (nK nF : ℕ)

/-- Indices of the preimages: a key and a preimage under it. -/
abbrev OwIdx (nK nF : ℕ) := Fin nK × Fin nF

/-- Queries of `ow`: the public key, the image of a preimage, a comparison with a preimage, and
the opening of a preimage. -/
inductive OwQ (X : Type) (nK nF : ℕ)
  /-- The public key `k`. -/
  | pk (k : Fin nK)
  /-- The image of the preimage `i`. -/
  | y (i : OwIdx nK nF)
  /-- The comparison of `x'` with the preimage `i`. -/
  | eq (i : OwIdx nK nF) (x' : X)
  /-- The opening of the preimage `i`. -/
  | opn (i : OwIdx nK nF)

/-- The answers of `ow`: public keys, preimages or images, comparisons. -/
abbrev OwA := T.PK ⊕ T.X ⊕ Bool

/-- The eager key material of `ow`: key pairs, and preimages. -/
abbrev OwKey := (Fin nK → T.PK × T.SK) × (OwIdx nK nF → T.X)

variable {nK nF}

/-- The answer of `ow` to a query. With `ideal` true, a comparison is `false` until the preimage
is opened. -/
def owAns (ideal : Bool) (κ : OwKey T nK nF) (op : OwIdx nK nF → Bool) :
    OwQ T.X nK nF → OwA T
  | .pk k => .inl (κ.1 k).1
  | .y i => .inr (.inl (T.f (κ.1 i.1).1 (κ.2 i)))
  | .eq i x' => .inr (.inr (if ideal && !op i then false else decide (x' = κ.2 i)))
  | .opn i => .inr (.inl (κ.2 i))

/-- The state update of `ow`: opening marks the preimage. -/
def owNext (op : OwIdx nK nF → Bool) : OwQ T.X nK nF → (OwIdx nK nF → Bool)
  | .opn i => Function.update op i true
  | _ => op

/-- The oracle of `ow` on the key material `κ`, from the opened preimages. -/
noncomputable def owOracle (ideal : Bool) (κ : OwKey T nK nF) (op : OwIdx nK nF → Bool)
    (q : OwQ T.X nK nF) : PMF (OwA T × (OwIdx nK nF → Bool)) :=
  PMF.pure (owAns T ideal κ op q, owNext T op q)

variable (nK nF)

/-- The distribution of the eager key material: independent key pairs, uniform preimages. -/
noncomputable def owKeyDist : PMF (OwKey T nK nF) :=
  (PMF.piFin fun _ => T.keygen).bind fun ks =>
    (PMF.uniformFintype (OwIdx nK nF → T.X)).map fun xs => (ks, xs)

/-- The game of `ow`: eager key pairs and uniform preimages; `ideal` selects the right side. -/
noncomputable def owGame (ideal : Bool) : KeyedGame (OwQ T.X nK nF) (OwA T) where
  Key := OwKey T nK nF
  State := OwIdx nK nF → Bool
  keyDist := owKeyDist T nK nF
  oracle := owOracle T ideal
  init := fun _ => false

variable {nK nF}

/-! ## The event of a comparison hit before the opening -/

/-- A hit at the target `t`: a comparison at `t` with the preimage, before `t` is opened. -/
def owHit (κ : OwKey T nK nF) (t : OwIdx nK nF) (op : OwIdx nK nF → Bool) :
    OwQ T.X nK nF → Bool
  | .eq i x' => decide (i = t) && decide (x' = κ.2 t) && !op t
  | _ => false

/-- The left oracle of `ow` with a flag set by a hit at `t`. -/
noncomputable def owFlagOrc (κ : OwKey T nK nF) (t : OwIdx nK nF)
    (st : (OwIdx nK nF → Bool) × Bool) (q : OwQ T.X nK nF) :
    PMF (OwA T × ((OwIdx nK nF → Bool) × Bool)) :=
  PMF.pure (owAns T false κ st.1 q, (owNext T st.1 q, st.2 || owHit T κ t st.1 q))

/-- The probability that the flag of a hit at `t` is set in a run from the opened set `op`, from
the flag `fl`. -/
noncomputable def owFlagPr (κ : OwKey T nK nF) (t : OwIdx nK nF)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) (fl : Bool) : ℝ≥0∞ :=
  (OracleAdv.run (owFlagOrc T κ t) B (op, fl)).map (fun r => r.2.2) true

/-- The probability that `B` outputs `true` against the oracle of `ow` on `κ`. -/
noncomputable def owAcc (ideal : Bool) (κ : OwKey T nK nF)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) : ℝ≥0∞ :=
  (OracleAdv.run (owOracle T ideal κ) B op).map Prod.fst true

/-- A set flag stays set. -/
theorem owFlagPr_true (κ : OwKey T nK nF) (t : OwIdx nK nF)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) :
    owFlagPr T κ t B op true = 1 := by
  induction B generalizing op with
  | ret _ => simp [owFlagPr, PMF.pure_map]
  | rand p k ih =>
    simp only [owFlagPr, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    simp only [ih, mul_one, PMF.tsum_coe]
  | query d k ih =>
    simp only [owFlagPr, OracleAdv.run_query, owFlagOrc, Bool.true_or, PMF.pure_bind] at ih ⊢
    exact ih _ _

/-- After the target is opened the flag is not set. -/
theorem owFlagPr_opened (κ : OwKey T nK nF) (t : OwIdx nK nF)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) (hop : op t = true) :
    owFlagPr T κ t B op false = 0 := by
  induction B generalizing op with
  | ret _ => simp [owFlagPr]
  | rand p k ih =>
    simp only [owFlagPr, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    simp [ih _ op hop]
  | query d k ih =>
    have hkeep : owNext T op d t = true := by
      cases d with
      | opn i =>
        by_cases hi : i = t
        · subst hi; simp [owNext]
        · simp [owNext, Function.update_of_ne (Ne.symm hi), hop]
      | _ => exact hop
    have hhit : owHit T κ t op d = false := by
      cases d <;> simp [owHit, hop]
    simp only [owFlagPr, OracleAdv.run_query, owFlagOrc, hhit, Bool.false_or, PMF.pure_bind] at ih ⊢
    exact ih _ _ hkeep

/-- One query of the acceptance probability against the oracle of `ow`. -/
theorem owAcc_query (b : Bool) (κ : OwKey T nK nF) (d : OwQ T.X nK nF)
    (k : OwA T → OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) :
    owAcc T b κ (.query d k) op = owAcc T b κ (k (owAns T b κ op d)) (owNext T op d) := by
  simp [owAcc, OracleAdv.run_query, owOracle, PMF.pure_bind]

/-- One query of the probability of the flag of a hit. -/
theorem owFlagPr_query (κ : OwKey T nK nF) (t : OwIdx nK nF) (d : OwQ T.X nK nF)
    (k : OwA T → OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) (fl : Bool) :
    owFlagPr T κ t (.query d k) op fl =
      owFlagPr T κ t (k (owAns T false κ op d)) (owNext T op d) (fl || owHit T κ t op d) := by
  simp [owFlagPr, OracleAdv.run_query, owFlagOrc, PMF.pure_bind]

/-- **Up to the first hit.** For each key material, the two oracles differ by at most the sum over
the targets of the probabilities of a hit at the target. -/
theorem owAcc_le (b : Bool) (κ : OwKey T nK nF) (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) :
    ∀ op, owAcc T b κ B op ≤ owAcc T (!b) κ B op +
      ∑ t : OwIdx nK nF, owFlagPr T κ t B op false := by
  have hle1 : ∀ c s, owAcc T b κ c s ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  induction B with
  | ret r => intro op; simp [owAcc, PMF.pure_map]
  | rand p k ih =>
    intro op
    simp only [owAcc, owFlagPr, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    have hswap : (∑ t : OwIdx nK nF, ∑' x, p x *
        (OracleAdv.run (owFlagOrc T κ t) (k x) (op, false)).map (fun r => r.2.2) true) =
        ∑' x, p x * ∑ t : OwIdx nK nF,
          (OracleAdv.run (owFlagOrc T κ t) (k x) (op, false)).map (fun r => r.2.2) true := by
      simp only [Finset.mul_sum]
      exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    exact ih x op
  | query d k ih =>
    intro op
    cases d with
    | eq i x' =>
      by_cases hhit : x' = κ.2 i ∧ op i = false
      · have hF : owFlagPr T κ i (.query (.eq i x') k) op false = 1 := by
          rw [owFlagPr_query]
          simp only [owHit, decide_true, hhit.1, hhit.2, Bool.not_false,
            Bool.and_self, Bool.or_true]
          exact owFlagPr_true T κ i _ _
        calc owAcc T b κ (.query (.eq i x') k) op ≤ 1 := hle1 _ _
          _ = owFlagPr T κ i (.query (.eq i x') k) op false := hF.symm
          _ ≤ ∑ t : OwIdx nK nF, owFlagPr T κ t (.query (.eq i x') k) op false :=
            Finset.single_le_sum (f := fun t => owFlagPr T κ t (.query (.eq i x') k) op false)
              (fun t _ => zero_le) (Finset.mem_univ i)
          _ ≤ _ := le_add_self
      · have hans : ∀ c : Bool, owAns T c κ op (.eq i x') = .inr (.inr (decide (x' = κ.2 i))) := by
          intro c
          cases c <;> cases hop : op i <;> simp [owAns, hop]
          grind
        have hft : ∀ t, owFlagPr T κ t (.query (.eq i x') k) op false =
            owFlagPr T κ t (k (.inr (.inr (decide (x' = κ.2 i))))) op false := by
          intro t
          rw [owFlagPr_query, hans false]
          have hh : owHit T κ t op (.eq i x') = false := by
            simp only [owHit]
            by_cases hit : i = t
            · subst hit; simpa using fun hx => by simpa [hx] using hhit
            · simp [hit]
          rw [hh]
          rfl
        rw [owAcc_query, owAcc_query, hans b, hans (!b)]
        simp only [hft]
        exact ih _ op
    | pk k' =>
      have hans : ∀ c : Bool, owAns T c κ op (.pk k') = .inl (κ.1 k').1 := fun _ => rfl
      rw [owAcc_query, owAcc_query, hans b, hans (!b)]
      simp only [owFlagPr_query, owHit, hans false, Bool.or_false]
      exact ih _ op
    | y i =>
      rw [owAcc_query, owAcc_query]
      simp only [owFlagPr_query, owHit, Bool.or_false]
      exact ih _ op
    | opn i =>
      rw [owAcc_query, owAcc_query]
      simp only [owFlagPr_query, owHit, Bool.or_false]
      exact ih _ _

/-! ## The reduction to one-wayness at one target -/

section Guess

variable (t : OwIdx nK nF) (pk : T.PK) (y : T.X) (ks : Fin nK → T.PK × T.SK)
  (xs : OwIdx nK nF → T.X)

/-- The public key at index `k` of the simulated game: `pk` at the target key. -/
def owPkAt (k : Fin nK) : T.PK := if k = t.1 then pk else (ks k).1

/-- The answer of the reduction at the target `t`. -/
def owGuessAns : OwQ T.X nK nF → OwA T
  | .pk k => .inl (owPkAt T t pk ks k)
  | .y i => .inr (.inl (if i = t then y else T.f (owPkAt T t pk ks i.1) (xs i)))
  | .eq i x' =>
    if i = t then .inr (.inr (decide (T.f pk x' = y))) else .inr (.inr (decide (x' = xs i)))
  | .opn i => .inr (.inl (xs i))

/-- The record of the found preimage: a hit at the target before it is opened records `x'`. -/
def owGuessFound (op : OwIdx nK nF → Bool) (found : Option T.X) : OwQ T.X nK nF → Option T.X
  | .eq i x' =>
    if i = t ∧ op t = false ∧ T.f pk x' = y then (found <|> some x') else found
  | _ => found

/-- The oracle of the reduction at the target `t`, on the public key `pk`, the image `y`, and
self-drawn other keys and preimages. -/
noncomputable def owGuessOrc (st : (OwIdx nK nF → Bool) × Option T.X) (q : OwQ T.X nK nF) :
    PMF (OwA T × ((OwIdx nK nF → Bool) × Option T.X)) :=
  PMF.pure (owGuessAns T t pk y ks xs q,
    (owNext T st.1 q, owGuessFound T t pk y st.1 st.2 q))

end Guess

/-- **The reduction to one-wayness at the target `t`.** It draws key pairs and preimages,
simulates the left oracle of `ow` with the target public key and image embedded, records the first
hit, and returns it. -/
noncomputable def owGuessRed (t : OwIdx nK nF)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) : T.Inverter := fun pk y =>
  (PMF.piFin fun _ => T.keygen).bind fun ks =>
    (PMF.uniformFintype (OwIdx nK nF → T.X)).bind fun xs =>
      (OracleAdv.run (owGuessOrc T t pk y ks xs) B (fun _ => false, none)).map fun r =>
        r.2.2.getD (xs t)

section Bound

variable (t : OwIdx nK nF) (pk : T.PK) (y : T.X) (ks : Fin nK → T.PK × T.SK)
  (xs : OwIdx nK nF → T.X)

/-- One query of the run of the reduction. -/
theorem run_owGuessOrc_query (d : OwQ T.X nK nF)
    (k : OwA T → OracleAdv (OwQ T.X nK nF) (OwA T) Bool)
    (st : (OwIdx nK nF → Bool) × Option T.X) :
    OracleAdv.run (owGuessOrc T t pk y ks xs) (.query d k) st =
      OracleAdv.run (owGuessOrc T t pk y ks xs) (k (owGuessAns T t pk y ks xs d))
        (owNext T st.1 d, owGuessFound T t pk y st.1 st.2 d) := by
  simp [OracleAdv.run_query, owGuessOrc, PMF.pure_bind]

/-- A run of the reduction from a found preimage of `y` succeeds. -/
theorem owGuess_found (x₀ : T.X) (hx₀ : T.f pk x₀ = y)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) (op : OwIdx nK nF → Bool) :
    (OracleAdv.run (owGuessOrc T t pk y ks xs) B (op, some x₀)).map
      (fun r => decide (T.f pk (r.2.2.getD (xs t)) = y)) true = 1 := by
  have hf : ∀ (op' : OwIdx nK nF → Bool) (d : OwQ T.X nK nF),
      owGuessFound T t pk y op' (some x₀) d = some x₀ := by
    intro op' d
    cases d with
    | eq i x' =>
      simp only [owGuessFound]
      split_ifs <;> simp
    | _ => rfl
  induction B generalizing op with
  | ret r => simp [PMF.pure_map, hx₀]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    simp only [ih, mul_one, PMF.tsum_coe]
  | query d k ih =>
    rw [run_owGuessOrc_query, hf]
    exact ih _ _

end Bound

/-- A flagged run on the embedded key material is bounded by the success of the reduction. -/
theorem owFlag_le_guess (kp : T.PK × T.SK) (hk : kp ∈ T.keygen.support) (x : T.X)
    (t : OwIdx nK nF) (ks : Fin nK → T.PK × T.SK) (xs : OwIdx nK nF → T.X)
    (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) :
    ∀ op, owFlagPr T (Function.update ks t.1 kp, Function.update xs t x) t B op false ≤
      (OracleAdv.run (owGuessOrc T t kp.1 (T.f kp.1 x) ks xs) B (op, none)).map
        (fun r => decide (T.f kp.1 (r.2.2.getD (xs t)) = T.f kp.1 x)) true := by
  have hinj : Function.Injective (T.f kp.1) := T.f_injective hk
  induction B with
  | ret r => intro op; simp [owFlagPr, PMF.pure_map]
  | rand p k ih =>
    intro op
    simp only [owFlagPr, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    exact tsum_le_tsum fun z => by gcongr; exact ih z op
  | query d k ih =>
    intro op
    cases d with
    | pk k' =>
      have hans : owAns T false (Function.update ks t.1 kp, Function.update xs t x) op (.pk k') =
          owGuessAns T t kp.1 (T.f kp.1 x) ks xs (.pk k') := by
        by_cases h : k' = t.1
        · subst h; simp [owAns, owGuessAns, owPkAt]
        · simp [owAns, owGuessAns, owPkAt, h]
      simp only [owFlagPr_query, run_owGuessOrc_query, owHit, owGuessFound, Bool.or_false, hans]
      exact ih _ _
    | y i =>
      have hans : owAns T false (Function.update ks t.1 kp, Function.update xs t x) op (.y i) =
          owGuessAns T t kp.1 (T.f kp.1 x) ks xs (.y i) := by
        by_cases h : i = t
        · subst h; simp [owAns, owGuessAns]
        · have h' : (Function.update xs t x) i = xs i := Function.update_of_ne h _ _
          by_cases h₁ : i.1 = t.1
          · simp [owAns, owGuessAns, owPkAt, h, h₁]
          · simp [owAns, owGuessAns, owPkAt, h, h₁]
      simp only [owFlagPr_query, run_owGuessOrc_query, owHit, owGuessFound, Bool.or_false, hans]
      exact ih _ _
    | opn i =>
      by_cases h : i = t
      · subst h
        rw [owFlagPr_query]
        simp only [owHit, Bool.or_false]
        rw [owFlagPr_opened T _ i _ _ (by simp [owNext])]
        exact zero_le
      · have hans : owAns T false (Function.update ks t.1 kp, Function.update xs t x) op (.opn i) =
            owGuessAns T t kp.1 (T.f kp.1 x) ks xs (.opn i) := by
          simp [owAns, owGuessAns, Function.update_of_ne h]
        simp only [owFlagPr_query, run_owGuessOrc_query, owHit, owGuessFound, Bool.or_false, hans]
        exact ih _ _
    | eq i x' =>
      by_cases hit : i = t
      · subst hit
        have hans : owAns T false (Function.update ks i.1 kp, Function.update xs i x) op
            (.eq i x') = owGuessAns T i kp.1 (T.f kp.1 x) ks xs (.eq i x') := by
          simp [owAns, owGuessAns, hinj.eq_iff]
        cases hop : op i with
        | true =>
          simp only [owFlagPr_query, run_owGuessOrc_query, owHit, owGuessFound, hans, hop,
            Bool.not_true, Bool.and_false, Bool.or_false]
          exact ih _ _
        | false =>
          by_cases hx : x' = x
          · subst hx
            rw [owFlagPr_query]
            simp only [owHit, decide_true, Function.update_self, Bool.and_self, hop,
              Bool.not_false, Bool.or_true]
            rw [owFlagPr_true, run_owGuessOrc_query]
            simp only [owGuessFound, hop, and_self, ↓reduceIte]
            rw [show ((none : Option T.X) <|> some x') = some x' from rfl]
            exact (owGuess_found T i kp.1 (T.f kp.1 x') ks xs x' rfl _ _).ge
          · have hnf : ¬ T.f kp.1 x' = T.f kp.1 x := fun h => hx (hinj h)
            simp only [owFlagPr_query, run_owGuessOrc_query, owHit, owGuessFound, hans, hop,
              decide_true, Function.update_self, hx, decide_false, Bool.and_false, Bool.false_and,
              Bool.or_false, hnf, and_false, ↓reduceIte]
            exact ih _ _
      · have hans : owAns T false (Function.update ks t.1 kp, Function.update xs t x) op
            (.eq i x') = owGuessAns T t kp.1 (T.f kp.1 x) ks xs (.eq i x') := by
          simp [owAns, owGuessAns, hit]
        simp only [owFlagPr_query, run_owGuessOrc_query, owHit, owGuessFound, hans, hit,
          decide_false, Bool.false_and, Bool.or_false, false_and, ↓reduceIte]
        exact ih _ _

/-- The distribution of the flag of a hit at the target `t` on the key material `(ks, xs)`. -/
noncomputable def owFlagPMF (ks : Fin nK → T.PK × T.SK) (xs : OwIdx nK nF → T.X)
    (t : OwIdx nK nF) (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) : PMF Bool :=
  (OracleAdv.run (owFlagOrc T (ks, xs) t) B (fun _ => false, false)).map fun r => r.2.2

/-- The expected flag of a hit at the target `t` is at most the one-wayness advantage of the
reduction at `t`. -/
theorem owFlag_expect_le (t : OwIdx nK nF) (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) :
    ((PMF.piFin fun _ => T.keygen).bind fun ks =>
      (PMF.uniformFintype (OwIdx nK nF → T.X)).bind fun xs => owFlagPMF T ks xs t B) true ≤
      T.OW_Advantage (owGuessRed T t B) := by
  have hL : ((PMF.piFin fun _ => T.keygen).bind fun ks =>
      (PMF.uniformFintype (OwIdx nK nF → T.X)).bind fun xs => owFlagPMF T ks xs t B) =
      T.keygen.bind fun kp => (PMF.uniformFintype T.X).bind fun x =>
        (PMF.piFin fun _ => T.keygen).bind fun ks =>
          (PMF.uniformFintype (OwIdx nK nF → T.X)).bind fun xs =>
            owFlagPMF T (Function.update ks t.1 kp) (Function.update xs t x) t B := by
    rw [bind_piFin_update T.keygen t.1, PMF.bind_comm]
    refine congrArg _ (funext fun kp => ?_)
    rw [show (fun ks : Fin nK → T.PK × T.SK =>
        (PMF.uniformFintype (OwIdx nK nF → T.X)).bind fun xs =>
          owFlagPMF T (Function.update ks t.1 kp) xs t B) =
        fun ks => (PMF.uniformFintype T.X).bind fun x =>
          (PMF.uniformFintype (OwIdx nK nF → T.X)).bind fun xs =>
            owFlagPMF T (Function.update ks t.1 kp) (Function.update xs t x) t B from
      funext fun ks => (bind_uniform_update t _).trans (PMF.bind_comm _ _ _)]
    rw [PMF.bind_comm]
  rw [hL]
  have hOW : T.OW_Advantage (owGuessRed T t B) = T.owDist (owGuessRed T t B) true := by
    simp only [TrapdoorPerm.OW_Advantage, TrapdoorPerm.owGame, prTrue_liftPMF]
  rw [hOW]
  simp only [TrapdoorPerm.owDist]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun kp => ?_
  by_cases hk : kp ∈ T.keygen.support
  · gcongr
    have hU : ∀ H : T.X → PMF Bool, (PMF.uniformFintype T.X).bind H =
        (PMF.uniformFintype T.X).bind fun x => H (T.f kp.1 x) := fun H => by
      conv_lhs => rw [← T.map_f_uniform hk, PMF.bind_map]
      rfl
    rw [hU fun y => (owGuessRed T t B kp.1 y).map fun x => decide (T.f kp.1 x = y),
      PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun x => ?_
    gcongr
    simp only [owGuessRed, PMF.map_bind, PMF.bind_apply, PMF.map_comp, Function.comp_def]
    refine tsum_le_tsum fun ks => ?_
    gcongr
    exact owFlag_le_guess T kp hk x t ks _ B _
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hk
    simp [hk]

variable (nK nF) in
/-- **The `ow` equivalence.** The advantage of `B` between the left and right games of `ow` is at
most the sum over the keys and preimages of the one-wayness advantages of `owGuessRed`. -/
theorem ow_adv_le (B : OracleAdv (OwQ T.X nK nF) (OwA T) Bool) :
    KeyedGame.advantage (owGame T nK nF false) (owGame T nK nF true) B ≤
      ∑ k : Fin nK, ∑ j : Fin nF, T.OW_Advantage (owGuessRed T (k, j) B) := by
  have hacc : ∀ b, (owGame T nK nF b).accept B =
      ∑' κ : OwKey T nK nF, owKeyDist T nK nF κ * owAcc T b κ B fun _ => false := fun b => by
    rw [KeyedGame.accept, PMF.bind_apply]
    rfl
  have hexpect : ∀ t, (∑' κ : OwKey T nK nF, owKeyDist T nK nF κ *
      owFlagPr T κ t B (fun _ => false) false) ≤ T.OW_Advantage (owGuessRed T t B) := by
    intro t
    refine le_trans (le_of_eq ?_) (owFlag_expect_le T t B)
    trans (owKeyDist T nK nF).bind (fun κ => owFlagPMF T κ.1 κ.2 t B) true
    · rw [PMF.bind_apply]
      rfl
    · simp only [owKeyDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hle : ∀ b, (owGame T nK nF b).accept B ≤ (owGame T nK nF (!b)).accept B +
      ∑ t : OwIdx nK nF, T.OW_Advantage (owGuessRed T t B) := by
    intro b
    rw [hacc, hacc]
    calc (∑' κ : OwKey T nK nF, owKeyDist T nK nF κ * owAcc T b κ B fun _ => false)
        ≤ ∑' κ : OwKey T nK nF, owKeyDist T nK nF κ * (owAcc T (!b) κ B (fun _ => false) +
            ∑ t : OwIdx nK nF, owFlagPr T κ t B (fun _ => false) false) :=
          tsum_le_tsum fun κ => by
            gcongr
            exact owAcc_le T b κ B _
      _ = (∑' κ : OwKey T nK nF, owKeyDist T nK nF κ * owAcc T (!b) κ B fun _ => false) +
          ∑ t : OwIdx nK nF, ∑' κ : OwKey T nK nF, owKeyDist T nK nF κ *
            owFlagPr T κ t B (fun _ => false) false := by
          simp only [mul_add, tsum_add, Finset.mul_sum]
          congr 1
          exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ ≤ _ := by
          gcongr
          exact hexpect _
  have hsum : (∑ t : OwIdx nK nF, T.OW_Advantage (owGuessRed T t B)) =
      ∑ k : Fin nK, ∑ j : Fin nF, T.OW_Advantage (owGuessRed T (k, j) B) :=
    Fintype.sum_prod_type _
  rw [KeyedGame.advantage, ← hsum]
  exact max_le (tsub_le_iff_left.2 (hle false)) (tsub_le_iff_left.2 (hle true))

/-! ## `remove_invf` -/

/-- Queries of `remove_invf`: the public key, and the antecedent and image of a uniform value. -/
inductive RemoveQ (nF : ℕ)
  /-- The public key. -/
  | pk
  /-- The antecedent of the value `i`. -/
  | ant (i : Fin nF)
  /-- The image of the value `i`. -/
  | im (i : Fin nF)

/-- The answers of `remove_invf`. -/
abbrev RemoveA := T.PK ⊕ T.X

/-- The answer of the left side of `remove_invf`: the inverse of the value `i` and the value. -/
def removeAnsL (κ : (T.PK × T.SK) × (Fin nF → T.X)) : RemoveQ nF → RemoveA T
  | .pk => .inl κ.1.1
  | .ant i => .inr (T.inv κ.1.2 (κ.2 i))
  | .im i => .inr (κ.2 i)

/-- The answer of the right side of `remove_invf`: the value `i` and its image. -/
def removeAnsR (κ : (T.PK × T.SK) × (Fin nF → T.X)) : RemoveQ nF → RemoveA T
  | .pk => .inl κ.1.1
  | .ant i => .inr (κ.2 i)
  | .im i => .inr (T.f κ.1.1 (κ.2 i))

variable (nF) in
/-- The left side of `remove_invf`: a generated key pair and `nF` uniform values. -/
noncomputable def removeInvfL : KeyedGame (RemoveQ nF) (RemoveA T) where
  Key := (T.PK × T.SK) × (Fin nF → T.X)
  State := Unit
  keyDist := T.keygen.bind fun k => (PMF.uniformFintype (Fin nF → T.X)).map fun xs => (k, xs)
  oracle κ _ q := PMF.pure (removeAnsL T κ q, ())
  init := ()

variable (nF) in
/-- The right side of `remove_invf`. -/
noncomputable def removeInvfR : KeyedGame (RemoveQ nF) (RemoveA T) where
  Key := (T.PK × T.SK) × (Fin nF → T.X)
  State := Unit
  keyDist := T.keygen.bind fun k => (PMF.uniformFintype (Fin nF → T.X)).map fun xs => (k, xs)
  oracle κ _ q := PMF.pure (removeAnsR T κ q, ())
  init := ()

/-- **`remove_invf`.** The advantage between the two sides is 0. -/
theorem removeInvf_adv (B : OracleAdv (RemoveQ nF) (RemoveA T) Bool) :
    KeyedGame.advantage (removeInvfL T nF) (removeInvfR T nF) B = 0 := by
  have hacc : (removeInvfL T nF).accept B = (removeInvfR T nF).accept B := by
    refine congrFun (congrArg DFunLike.coe ?_) true
    simp only [removeInvfL, removeInvfR, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_support _ _ _ fun k hk => ?_
    let e : (Fin nF → T.X) ≃ (Fin nF → T.X) :=
      Equiv.piCongrRight fun _ => (T.fEquiv hk).symm
    have heq : ∀ y, e.toFun y = fun i => T.inv k.2 (y i) := fun y => by
      funext i
      apply (T.fEquiv hk).injective
      simp [e, Equiv.piCongrRight, T.f_inv hk]
    have hU := PMF.uniformFintype_map_equiv e
    conv_rhs => rw [← hU, PMF.bind_map]
    refine congrArg _ (funext fun xs => ?_)
    have horacle : (fun (_ : Unit) q => PMF.pure (removeAnsR T (k, e xs) q, ())) =
        fun (_ : Unit) q => PMF.pure (removeAnsL T (k, xs) q, ()) := by
      funext _ q
      congr 2
      cases q with
      | pk => rfl
      | ant i =>
        simp only [removeAnsR, removeAnsL]
        rw [show e xs i = T.inv k.2 (xs i) from congrFun (heq xs) i]
      | im i =>
        simp only [removeAnsR, removeAnsL]
        rw [show e xs i = T.inv k.2 (xs i) from congrFun (heq xs) i, T.f_inv hk]
    simp only [Function.comp_apply]
    rw [show (fun (_ : Unit) q => PMF.pure (removeAnsR T (k, e xs) q, ())) = _ from horacle]
  simp [KeyedGame.advantage, hacc, absDiff]

end CatCrypt.GameLang.Lib

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Keyed games of sides along encodings -/

section Transfer

variable {S : CvSig} {Op Q' A' : Type}

/-- **A side as a stateless keyed game, for a safe adversary.** As
`side_accept_eq_mapQueryAnswer`, when the side answers the queries `Pq` admits as `G` answers
them, read through `h`, by answers that `Pa` admits, for an adversary asking queries `Pq` admits
along answers `Pa` admits. -/
theorem side_accept_eq_mapQueryAnswer_of_safeQ (s : Side S Op) (G : KeyedGame Q' A')
    (κ : G.Key → List (Val S)) (hkey : keyListDist s.keys = G.keyDist.map κ)
    (ans : G.Key → Q' → A') (hor : ∀ k st q, G.oracle k st q = PMF.pure (ans k q, st))
    (g : Op × List (Val S) → Q') (h : A' → List (Val S)) {Pq : Op × List (Val S) → Prop}
    {Pa : Op × List (Val S) → List (Val S) → Prop}
    (hans : ∀ k q, Pq q → s.answer (κ k) q.1 q.2 = h (ans k (g q)) ∧ Pa q (h (ans k (g q))))
    (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) (hB : B.SafeQ Pq Pa fun _ => True) :
    s.keyed.accept B = G.accept (OracleAdv.mapQueryAnswer g h B) := by
  simp only [KeyedGame.accept, Side.keyed, hkey, PMF.bind_map, Function.comp_def,
    OracleAdv.run_mapQueryAnswer]
  congr 2
  funext k
  exact OracleAdv.run_map_fst_eq_of_safeQ (fun _ q => PMF.pure (s.answer (κ k) q.1 q.2, ()))
    (fun st d => PMF.map (fun x => (h x.1, x.2)) (G.oracle k st (g d)))
    (fun q => s.answer (κ k) q.1 q.2)
    (fun q => h (ans k (g q))) (fun _ _ => rfl) (fun st q => by rw [hor, PMF.pure_map])
    (fun q hq => ⟨(hans k q hq).1, (hans k q hq).1 ▸ (hans k q hq).2⟩) B hB () G.init

end Transfer

/-! ## A trapdoor permutation in a signature -/

/-- **A trapdoor permutation `T` and uniform tables of `n` values in the signature `S`.** Type
codes of key pairs and of tables, the encodings of key pairs, public keys, domain elements and
tables as values, the slot read from a value, and the function symbols `pk(k)`, `f(pk, x)`,
`invf(k, x)` and `at(xs, i)`, with their interpretations on encoded arguments. Key pairs are
drawn by key generation and tables uniformly.

The entry of a table is asked at the slot values `Ok` admits at the type of slots: by default
every value (`fun _ _ => True`), so that every value, of the type of slots or not, is read as a
slot; at a signature of typed primitives (`PrimSig.toCvSig`), where a symbol is the default
element of its result type on ill-typed arguments, the values of the types (`fun v t => v.1 =
t`), against typed adversaries (`OracleAdv.Typed`). The encodings of public keys and of domain
elements are admitted at their types. -/
structure TdpSyms (S : CvSig) (T : TrapdoorPerm) (n : ℕ)
    (Ok : Val S → S.Ty → Prop := fun _ _ => True) where
  /-- The type of key pairs. -/
  kpTy : S.Ty
  /-- The type of tables of `n` domain elements. -/
  tabTy : S.Ty
  /-- The type of public keys. -/
  pkTy : S.Ty
  /-- The type of domain elements. -/
  xTy : S.Ty
  /-- The type of slots. -/
  iTy : S.Ty
  /-- The encoding of key pairs. -/
  kpVal : T.PK × T.SK → Val S
  /-- The encoding of public keys. -/
  pkVal : T.PK → Val S
  /-- The encoding of domain elements. -/
  xVal : T.X → Val S
  /-- The encoding of tables. -/
  tabVal : (Fin n → T.X) → Val S
  /-- The slot read from a value. -/
  slotOf : Val S → Fin n
  /-- Key pairs are drawn by key generation. -/
  dist_kp : (S.dist kpTy).map (Sigma.mk kpTy) = T.keygen.map kpVal
  /-- Tables are drawn uniformly. -/
  dist_tab :
    (S.dist tabTy).map (Sigma.mk tabTy) = (PMF.uniformFintype (Fin n → T.X)).map tabVal
  /-- The public key of a key pair. -/
  pkFn : S.Fn
  /-- The permutation. -/
  fFn : S.Fn
  /-- The inverse. -/
  invFn : S.Fn
  /-- The entry of a table at a slot. -/
  atFn : S.Fn
  /-- `pk(k)` is the public key of `k`. -/
  interp_pk : ∀ kp, S.interp pkFn [kpVal kp] = pkVal kp.1
  /-- `f(pk, x)` is the permutation of `x` under `pk`. -/
  interp_f : ∀ pk x, S.interp fFn [pkVal pk, xVal x] = xVal (T.f pk x)
  /-- `invf(k, x)` is the inverse of `x` under the secret key of `k`. -/
  interp_inv : ∀ kp x, S.interp invFn [kpVal kp, xVal x] = xVal (T.inv kp.2 x)
  /-- `at(xs, i)` is the entry of `xs` at the slot of `i`. -/
  interp_at : ∀ xs v, Ok v iTy → S.interp atFn [tabVal xs, v] = xVal (xs (slotOf v))
  /-- The encodings of public keys are admitted. -/
  ok_pk : ∀ pk, Ok (pkVal pk) pkTy := by intros; trivial
  /-- The encodings of domain elements are admitted. -/
  ok_x : ∀ x, Ok (xVal x) xTy := by intros; trivial

/-! ## `remove_invf` -/

/-- The operations of `remove_invf`: the public key, and the antecedent and the image of the
value at a slot. -/
inductive RemoveOp
  /-- The public key. -/
  | pk
  /-- The antecedent of the value at the slot given as argument. -/
  | ant
  /-- The image of the value at the slot given as argument. -/
  | im
  deriving DecidableEq

section Admitted

variable {S : CvSig} {T : TrapdoorPerm} {n : ℕ} {Ok : Val S → S.Ty → Prop}
  (Y : TdpSyms S T n Ok) (vk vt vi vj : Var)

/-- **The sides of `remove_invf`.** Keys: the key pair `vk` and the table `vt`; the argument of
`ant` is the slot `vi` and that of `im` the slot `vj`. The left side (`ideal = false`) returns
`invf(vk, at(vt, vi))` at `ant` and `at(vt, vj)` at `im`; the right side returns `at(vt, vi)` at
`ant` and `f(pk(vk), at(vt, vj))` at `im`. Both return `pk(vk)` at `pk`. -/
def removeSide (ideal : Bool) : Side S RemoveOp where
  keys := [(vk, Y.kpTy), (vt, Y.tabTy)]
  args
    | .pk => []
    | .ant => [vi]
    | .im => [vj]
  res
    | .pk => [.app Y.pkFn [.var vk []]]
    | .ant => if ideal then [.app Y.atFn [.var vt [], .var vi []]]
      else [.app Y.invFn [.var vk [], .app Y.atFn [.var vt [], .var vi []]]]
    | .im => if ideal
      then [.app Y.fFn [.app Y.pkFn [.var vk []], .app Y.atFn [.var vt [], .var vj []]]]
      else [.app Y.atFn [.var vt [], .var vj []]]

/-- The query of `remove_invf` asked for an operation on argument values: the slot is read from
the first argument. -/
def removeQ : RemoveOp × List (Val S) → RemoveQ n
  | (.pk, _) => .pk
  | (.ant, vs) => .ant (Y.slotOf (vs.headD S.dfltVal))
  | (.im, vs) => .im (Y.slotOf (vs.headD S.dfltVal))

/-- The answer of `remove_invf` as a list of values. -/
def removeA : RemoveA T → List (Val S)
  | .inl pk => [Y.pkVal pk]
  | .inr x => [Y.xVal x]

/-- The key values of a key pair and a table. -/
def removeKeys (κ : (T.PK × T.SK) × (Fin n → T.X)) : List (Val S) := [Y.kpVal κ.1, Y.tabVal κ.2]

/-- The keys of a side of `remove_invf` are distributed as those of `removeInvfL`. -/
theorem keyListDist_removeSide (ideal : Bool) :
    keyListDist (removeSide Y vk vt vi vj ideal).keys =
      (removeInvfL T n).keyDist.map (removeKeys Y) := by
  simp only [removeSide, keyListDist, PMF.pure_map, PMF.map_bind, removeInvfL]
  refine (dist_bind_of_map Y.dist_kp
    (fun a => (S.dist Y.tabTy).bind fun w => PMF.pure [a, ⟨Y.tabTy, w⟩])).trans ?_
  refine congrArg _ (funext fun kp => ?_)
  refine (dist_bind_of_map Y.dist_tab (fun b => PMF.pure [Y.kpVal kp, b])).trans ?_
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

variable {vk vt vi vj}

/-- The argument types of the operations of `remove_invf`: a slot for `ant` and `im`. -/
def removeArgTy : RemoveOp → List S.Ty
  | .pk => []
  | .ant | .im => [Y.iTy]

/-- The result types of the operations of `remove_invf`. -/
def removeResTy : RemoveOp → List S.Ty
  | .pk => [Y.pkTy]
  | .ant | .im => [Y.xTy]

/-- The queries whose slot argument `Ok` admits at the type of slots. -/
def removeQOk : RemoveOp × List (Val S) → Prop
  | (.pk, _) => True
  | (.ant, vs) => Ok (vs.headD S.dfltVal) Y.iTy
  | (.im, vs) => Ok (vs.headD S.dfltVal) Y.iTy

/-- The answers that `Ok` admits at the result types of their operation. -/
def removeAOk (d : RemoveOp × List (Val S)) (r : List (Val S)) : Prop :=
  List.Forall₂ Ok r (removeResTy Y d.1)

/-- The answers of a side of `remove_invf` at an admitted query are those of the shallow game,
read through `removeA`, and admitted. -/
theorem answer_removeSide_of_ok (ideal : Bool) (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj)
    (κ : (T.PK × T.SK) × (Fin n → T.X)) (q : RemoveOp × List (Val S)) (hq : removeQOk Y q) :
    (removeSide Y vk vt vi vj ideal).answer (removeKeys Y κ) q.1 q.2 =
        removeA Y (if ideal then removeAnsR T κ (removeQ Y q) else removeAnsL T κ (removeQ Y q)) ∧
      removeAOk Y q
        (removeA Y
          (if ideal then removeAnsR T κ (removeQ Y q) else removeAnsL T κ (removeQ Y q))) := by
  obtain ⟨op, vs⟩ := q
  obtain ⟨kp, xs⟩ := κ
  refine ⟨?_, ?_⟩
  · cases op <;> cases ideal <;> rcases vs with _ | ⟨v, vs⟩ <;>
      simp only [removeQOk, List.headD_nil, List.headD_cons] at hq <;>
      simp [Side.answer, Side.keyMem, Side.keyVars, removeSide, removeKeys, removeQ, removeA,
        removeAnsL, removeAnsR, Exp.evalList, Exp.eval, Mem.env, Mem.write, Mem.empty,
        Function.update_of_ne, hkt, hki, hti, hkt.symm, hki.symm, hti.symm, hkj, htj, hkj.symm,
        htj.symm, Y.interp_pk, Y.interp_f, Y.interp_inv, Y.interp_at, hq]
  · cases op <;> cases ideal <;>
      simp [removeAOk, removeResTy, removeA, removeAnsL, removeAnsR, removeQ, Y.ok_pk, Y.ok_x]

/-- The left side of `remove_invf` accepts as `removeInvfL` against the relabelled adversary,
for an adversary asking admitted queries along admitted answers. -/
theorem accept_removeSide_left_of_safeQ (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj)
    (B : OracleAdv (RemoveOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.SafeQ (removeQOk Y) (removeAOk Y) fun _ => True) :
    (removeSide Y vk vt vi vj false).keyed.accept B =
      (removeInvfL T n).accept (OracleAdv.mapQueryAnswer (removeQ Y) (removeA Y) B) :=
  side_accept_eq_mapQueryAnswer_of_safeQ _ _ _ (keyListDist_removeSide Y vk vt vi vj false)
    (fun κ q => removeAnsL T κ q) (fun _ _ _ => rfl) _ _
    (fun κ q hq => answer_removeSide_of_ok Y false hkt hki hti hkj htj κ q hq) B hB

/-- The right side of `remove_invf` accepts as `removeInvfR` against the relabelled adversary,
for an adversary asking admitted queries along admitted answers. -/
theorem accept_removeSide_right_of_safeQ (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj)
    (B : OracleAdv (RemoveOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.SafeQ (removeQOk Y) (removeAOk Y) fun _ => True) :
    (removeSide Y vk vt vi vj true).keyed.accept B =
      (removeInvfR T n).accept (OracleAdv.mapQueryAnswer (removeQ Y) (removeA Y) B) :=
  side_accept_eq_mapQueryAnswer_of_safeQ _ (removeInvfR T n) _
    (keyListDist_removeSide Y vk vt vi vj true)
    (fun κ q => removeAnsR T κ q) (fun _ _ _ => rfl) _ _
    (fun κ q hq => answer_removeSide_of_ok Y true hkt hki hti hkj htj κ q hq) B hB

/-- The side conditions of the package of a side of `remove_invf` over its three operations. -/
theorem removeSide_toPkgOk (ideal : Bool) (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj) (hij : vi ≠ vj) :
    (removeSide Y vk vt vi vj ideal).toPkgOk [.pk, .ant, .im] = true := by
  cases ideal <;>
    simp [Side.toPkgOk, removeSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn, hkt, hki,
      hti, hkj, htj, hij, hki.symm, hti.symm, hkj.symm, htj.symm, hij.symm]

/-- The replication parameters of the operations of `remove_invf`: `0`, `1` and `2`. -/
def removeNq : RemoveOp → ParamId
  | .pk => 0
  | .ant => 1
  | .im => 2

/-- The replication parameters of the operations of `remove_invf` are distinct. -/
theorem removeNq_injective : Function.Injective removeNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [removeNq]

variable (vk vt vi vj) in
/-- **The one-shot games of `remove_invf`**: the one-shot games of the sides `removeSide`. -/
def removeOne (ideal : Bool) : Game S (slotIface S RemoveOp fun _ => 1) :=
  (removeSide Y vk vt vi vj ideal).game [.pk, .ant, .im] (removeArgTy Y)

/-- The replications of the one-shot games of `remove_invf` are side packages. -/
theorem removeOne_sideB (ideal : Bool) (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj) (hij : vi ≠ vj) (q : RemoveOp → ℕ) :
    ((removeOne Y vk vt vi vj ideal).reuse q 0 removeNq).SideB = true := by
  rw [removeOne, Side.reuse_game]
  exact Side.sideB_toPkg _ _ _ _ _ (removeSide_toPkgOk Y ideal hkt hki hti hkj htj hij)

/-- The replications of the one-shot games of `remove_invf` declare every operation. -/
theorem removeOne_sideDecl (ideal : Bool) (o : RemoveOp) :
    (OSet.sideDecl? o ((removeOne Y vk vt vi vj ideal).reuse 0 0 removeNq).oracles).isSome =
      true := by
  rw [removeOne, Side.reuse_game]
  change (OSet.sideDecl? o ((removeSide Y vk vt vi vj ideal).oset (removeArgTy Y) removeNq 0
    [.pk, .ant, .im])).isSome = true
  rw [Side.sideDecl?_oset _ _ _ 0 o [.pk, .ant, .im] (by cases o <;> simp)]

/-- **The advantage of `remove_invf` between the replications, for a safe adversary**: at a grade
equal to the replication parameters, the advantage of an adversary within the grade that asks
admitted queries along admitted answers between the replications of the one-shot games is 0. -/
theorem removeInvfEquiv_adv_le_of_safeQ (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj) (hij : vi ≠ vj) (dflt : List (Val S)) (q : RemoveOp → ℕ)
    (ρ : ParamVal) (hρ : ∀ o, ρ (removeNq o) = q o)
    (B : OracleAdv (RemoveOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hS : B.SafeQ (removeQOk Y) (removeAOk Y) fun _ => True) :
    KeyedGame.advantage (((removeOne Y vk vt vi vj false).reuse q 0 removeNq).repl ρ dflt)
      (((removeOne Y vk vt vi vj true).reuse q 0 removeNq).repl ρ dflt) B ≤ 0 := by
  have hρ' : ∀ o, q o ≤ ρ (removeNq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage, removeOne, Side.reuse_game]
  rw [Side.accept_toPkg _ [.pk, .ant, .im] (removeArgTy Y) removeNq q ρ hρ'
      (fun o => by cases o <;> simp) (removeSide_toPkgOk Y false hkt hki hti hkj htj hij) dflt B hB,
    Side.accept_toPkg _ [.pk, .ant, .im] (removeArgTy Y) removeNq q ρ hρ'
      (fun o => by cases o <;> simp) (removeSide_toPkgOk Y true hkt hki hti hkj htj hij) dflt B hB,
    accept_removeSide_left_of_safeQ Y hkt hki hti hkj htj B hS,
    accept_removeSide_right_of_safeQ Y hkt hki hti hkj htj B hS]
  exact (removeInvf_adv T _).le

end Admitted

/-! ## `remove_invf` at every argument -/

section Every

variable {S : CvSig} {T : TrapdoorPerm} {n : ℕ} (Y : TdpSyms S T n) {vk vt vi vj : Var}

/-- At the default admission every query is admitted. -/
theorem removeQOk_every (q : RemoveOp × List (Val S)) : removeQOk Y q := by
  rcases q with ⟨o, vs⟩
  cases o <;> trivial

/-- The answers of a side of `remove_invf` are those of the shallow game, read through
`removeA`. -/
theorem answer_removeSide (ideal : Bool) (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj)
    (κ : (T.PK × T.SK) × (Fin n → T.X)) (q : RemoveOp × List (Val S)) :
    (removeSide Y vk vt vi vj ideal).answer (removeKeys Y κ) q.1 q.2 =
      removeA Y (if ideal then removeAnsR T κ (removeQ Y q) else removeAnsL T κ (removeQ Y q)) :=
  (answer_removeSide_of_ok Y ideal hkt hki hti hkj htj κ q (removeQOk_every Y q)).1

/-- The left side of `remove_invf` accepts as `removeInvfL` against the relabelled adversary. -/
theorem accept_removeSide_left (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj)
    (B : OracleAdv (RemoveOp × List (Val S)) (List (Val S)) Bool) :
    (removeSide Y vk vt vi vj false).keyed.accept B =
      (removeInvfL T n).accept (OracleAdv.mapQueryAnswer (removeQ Y) (removeA Y) B) :=
  side_accept_eq_mapQueryAnswer _ _ _ (keyListDist_removeSide Y vk vt vi vj false)
    (fun κ q => removeAnsL T κ q) (fun _ _ _ => rfl) _ _
    (fun κ q => answer_removeSide Y false hkt hki hti hkj htj κ q) B

/-- The right side of `remove_invf` accepts as `removeInvfR` against the relabelled adversary. -/
theorem accept_removeSide_right (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj)
    (B : OracleAdv (RemoveOp × List (Val S)) (List (Val S)) Bool) :
    (removeSide Y vk vt vi vj true).keyed.accept B =
      (removeInvfR T n).accept (OracleAdv.mapQueryAnswer (removeQ Y) (removeA Y) B) :=
  side_accept_eq_mapQueryAnswer _ (removeInvfR T n) _
    (keyListDist_removeSide Y vk vt vi vj true)
    (fun κ q => removeAnsR T κ q) (fun _ _ _ => rfl) _ _
    (fun κ q => answer_removeSide Y true hkt hki hti hkj htj κ q) B

/-- **CryptoVerif's `remove_invf(f)` as an equivalence of side packages**, from the one-shot
games `removeOne false` and `removeOne true`, at bound 0: the key pair `vk`, the table `vt` and
the slot arguments `vi` and `vj` are distinct variables. -/
noncomputable def removeInvfEquiv (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj) (hij : vi ≠ vj) : CvEquiv S :=
  CvEquiv.ofReuse (removeArgTy Y) (removeResTy Y) (removeOne Y vk vt vi vj false)
    (removeOne Y vk vt vi vj true) 0 removeNq removeNq_injective []
    (removeOne_sideB Y false hkt hki hti hkj htj hij) (removeOne_sideDecl Y false)
    (removeOne_sideB Y true hkt hki hti hkj htj hij) (removeOne_sideDecl Y true)
    (fun _ _ => 0) (fun _ => monotone_const)
    fun q ρ hρ B hB => removeInvfEquiv_adv_le_of_safeQ Y hkt hki hti hkj htj hij [] q ρ hρ B hB
      (OracleAdv.SafeQ.of_forall (removeQOk_every Y) (fun _ => trivial) B)

end Every

/-! ## `remove_invf` against typed adversaries -/

section Typed

variable {S : CvSig} {T : TrapdoorPerm} {n : ℕ} (Y : TdpSyms S T n (fun v t => v.1 = t))
  {vk vt vi vj : Var}

/-- A query whose values have the argument types of its operation is admitted. -/
theorem removeQOk_of_typed (e : RemoveOp × List (Val S))
    (he : e.2.map Sigma.fst = removeArgTy Y e.1) : removeQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o <;> rcases vs with _ | ⟨v0, vs⟩ <;> simp_all [removeQOk, removeArgTy]

/-- Admitted answers have the result types of their operation. -/
theorem removeAOk_typed (e : RemoveOp × List (Val S)) (r : List (Val S)) (hr : removeAOk Y e r) :
    r.map Sigma.fst = removeResTy Y e.1 := by
  unfold removeAOk at hr
  generalize removeResTy Y e.1 = ts at hr ⊢
  induction hr with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- **A typed adversary of `remove_invf` asks admitted queries along admitted answers.** -/
theorem removeSafeQ_of_typed (B : OracleAdv (RemoveOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (removeArgTy Y) (removeResTy Y) B) :
    B.SafeQ (removeQOk Y) (removeAOk Y) fun _ => True :=
  OracleAdv.SafeQ.imp (fun e he => removeQOk_of_typed Y e he)
    (fun e r hr => removeAOk_typed Y e r hr) hB

/-- **CryptoVerif's `remove_invf(f)` as an equivalence of side packages against typed
adversaries**, at a signature whose slots are read at the values of their type (a signature of
typed primitives, `PrimSig.toCvSig`): the packages of `removeInvfEquiv`, and the bound `0` asked of
the typed adversaries (`typedBound`), `⊤` at the others. -/
noncomputable def removeInvfEquivTyped (hkt : vk ≠ vt) (hki : vk ≠ vi) (hti : vt ≠ vi)
    (hkj : vk ≠ vj) (htj : vt ≠ vj) (hij : vi ≠ vj) : CvEquiv S :=
  CvEquiv.ofReuse (removeArgTy Y) (removeResTy Y) (removeOne Y vk vt vi vj false)
    (removeOne Y vk vt vi vj true) 0 removeNq removeNq_injective []
    (removeOne_sideB Y false hkt hki hti hkj htj hij) (removeOne_sideDecl Y false)
    (removeOne_sideB Y true hkt hki hti hkj htj hij) (removeOne_sideDecl Y true)
    (typedBound (removeArgTy Y) (removeResTy Y) fun _ _ => 0)
    (typedBound_mono _ _ fun _ => monotone_const)
    fun q ρ hρ B hB => adv_le_typedBound q B fun hT =>
      removeInvfEquiv_adv_le_of_safeQ Y hkt hki hti hkj htj hij [] q ρ hρ B hB
        (removeSafeQ_of_typed Y B hT)

end Typed

end CatCrypt.GameLang.Lib
