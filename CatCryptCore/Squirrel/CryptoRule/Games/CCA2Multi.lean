/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.BudgetVal
public import CatCryptCore.Squirrel.CryptoRule.Games.CCA2
public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Squirrel.Tactic.Attr
public import CatCryptCore.Crypto.PKE.OracleCCA
import CatCryptCore.Tactics.DeriveTimed
import CatCryptCore.Tactics.StdCosts

/-!
# The IND-CCA2 equivalence with many challenges

The multi-challenge IND-CCA2 game of a public-key scheme `S`: the challenge `chal[j](m₀, m₁)`
at the slot `j` encrypts `m₀` (left) or `m₁` (right) under the public key with the coins `r[j]`
of the slot; a repeated challenge at a slot with the same messages returns the same ciphertext,
and with other messages is refused; a decryption is refused on every challenge ciphertext that
the game has returned. Both sides are hybrid games `ccaHybGame i` of one key seed and the coins
of every slot, at the extreme hybrids `i = 0` and `i = card J`. The step from `i` to `i + 1` is
the IND-CCA oracle game of core (`CatCryptCore.Crypto.PKE.OracleCCA`) against the reduction
`ccaHybRed i`, which embeds the challenge of that game at the slot of number `i`, encrypts the
challenges of the other slots itself, refuses the decryptions of their ciphertexts and forwards
every other decryption.

Each side of the equivalence is the replicated package of a slot specification over the raw
interface, with one cell per slot holding `false` before the challenge at that slot and the pair
of its messages after it. The hybrid oracle answers some calls outside the conditions of the
sides, so a side is the extreme hybrid game behind the guard filter `ccamFilter`, which keeps the
logs and answers the other calls with no value.

## Main results

* `ccaHybGame` — the hybrid game `i`: the slots numbered below `i` encrypt the right message.
* `ccaHybRed` — the reduction of the hybrid step `i` to `indccaOracleAdvantage`.
* `accept_ccaHybGame` — the hybrids `i` and `i + 1` accept with the probabilities of the IND-CCA
  oracle game of `ccaHybRed i` with challenge bits `true` and `false`.
* `advantage_ccaHybGame_le` — the advantage between the extreme hybrids is at most the sum over
  the slots of the IND-CCA oracle advantages of `ccaHybRed`.
* `ccamIface`, `CCAMSpot` — the oracles `pk`, `dec` and `chal`; `dec` takes the messages of every
  slot and flags of the logged slots, so that its template refuses the challenge ciphertexts.
* `ccamSpec`, `ccamSide`, `ccamEquiv` — the slot specification of a side, with one cell per slot
  for its log, the sides `EquivSide.ofTmpl` and the equivalence on the raw interface
  `ccamRawIface`; `condE_eval_iff`, `ccamSpec_preU_iff`, `ccamSpec_next_abs` — the user
  precondition is `ccamPre` at the logs held by the cells, and an answered call moves them as
  `ccamNext`.
* `ccamFilter`, `accept_ccamSide` — the guard filter, and the side `b` as the extreme hybrid game
  behind it.
* `ccamEquiv_adv_le` — the advantage of the equivalence at `B` is at most the sum over the slots of
  the IND-CCA oracle advantages of `ccaHybRed` at the reduction of `B` through `ccamFilter`.
* `ccamTypedSide` — the side on the typed interface `ccamIface`, on which the values, game states
  and preconditions of a simulator are computed.
* `SimProto.ccam_deduces` — a simulator whose activations meet the typed precondition and compute
  the protocol's values against `ccamTypedSide` deduces the protocol in its raw form against
  `ccamSide`, through `SimProto.deduces_of_val_budget`.
* `SimProto.deduces_of_val` — the deduction criterion by values, for a simulator whose terms equal
  the protocol's only in value.
* `val_call_chal`, `post_call_chal`, `pre_call_chal`, `val_call_dec`, `post_call_dec`,
  `pre_call_dec`, `post_of_onlyPk`, `pre_of_onlyPk` — the calls of a simulator against the typed
  side.
* `ccaHybRed.timed`, `ccaHybRed.erase_timed`, `ccaHybRed.timeBound_timed` — the costed reduction,
  its erasure and its time.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PKE.Games
open scoped ENNReal

/-! ## The hybrid games -/

/-- Queries of the multi-challenge IND-CCA game: the public key, a decryption, and the challenge
on two messages at the slot `j`. -/
inductive CCAMQuery (J M C : Type)
  /-- The public key. -/
  | pk
  /-- Decryption of a ciphertext. -/
  | dec (c : C)
  /-- The challenge on two messages at the slot `j`. -/
  | chal (j : J) (m₀ m₁ : M)

section Games

variable {V J R PK SK M C : Type} [Fintype J]

/-- The message the slot `j` encrypts in the hybrid `i` for the numbering `num` of the slots: the
right message when the number of `j` is below `i`, the left message otherwise. -/
def hybSel (num : J → ℕ) (i : ℕ) (j : J) (m : M × M) : M := if num j < i then m.2 else m.1

/-- The number of a slot determines the slot. -/
theorem offNum_inj {j j' : J} (h : offNum j = offNum j') : j = j' :=
  (Fintype.equivFin J).injective (Fin.ext h)

/-- In the hybrid `i` (bit `true`) or `i + 1` (bit `false`), the slot of number `i` encrypts the
message the bit selects. -/
theorem hybSel_self (b : Bool) (i : ℕ) (j₀ : J) (hj₀ : offNum j₀ = i) (m : M × M) :
    hybSel offNum (if b then i else i + 1) j₀ m = if b then m.1 else m.2 := by
  cases b <;> simp [hybSel, hj₀]

/-- The hybrids `i` and `i + 1` agree on every slot other than the slot of number `i`. -/
theorem hybSel_ne (b : Bool) (i : ℕ) (j : J) (hj : offNum j ≠ i) (m : M × M) :
    hybSel offNum (if b then i else i + 1) j m = hybSel offNum i j m := by
  cases b
  · have h : offNum j < i + 1 ↔ offNum j < i := by omega
    simp [hybSel, h]
  · rfl

variable [DecidableEq J]

open Classical in
/-- The oracle of the hybrid game `i` at the key `(v, ρ)`: the public key of `kg v`; a
decryption, refused on the ciphertext of every logged challenge; the challenge at the slot `j`,
which encrypts `hybSel i j` of its messages with the coins `ρ j` when the slot is free or logged
with the same messages, and is refused otherwise. The state logs the messages of each slot. -/
noncomputable def ccaHybOracle (S : Scheme PK SK M C R) (kg : V → PK × SK) (i : ℕ)
    (κ : V × (J → R)) (s : J → Option (M × M)) :
    CCAMQuery J M C → PMF (INDCCAAns PK M C × (J → Option (M × M)))
  | .pk => PMF.pure (.pk (kg κ.1).1, s)
  | .dec c => PMF.pure ((if ∃ j m, s j = some m ∧
        c = S.enc (kg κ.1).1 (hybSel offNum i j m) (κ.2 j)
      then .refused else .dec (S.dec (kg κ.1).2 c)), s)
  | .chal j m₀ m₁ => if s j = none ∨ s j = some (m₀, m₁) then
      PMF.pure (.chal (S.enc (kg κ.1).1 (hybSel offNum i j (m₀, m₁)) (κ.2 j)),
        Function.update s j (some (m₀, m₁)))
    else PMF.pure (.refused, s)

/-- **The hybrid game `i`**: a uniform key seed and uniform coins for every slot, and the oracle
`ccaHybOracle` from the empty log. -/
noncomputable abbrev ccaHybGame [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
    (S : Scheme PK SK M C R) (kg : V → PK × SK) (i : ℕ) :
    KeyedGame (CCAMQuery J M C) (INDCCAAns PK M C) where
  Key := V × (J → R)
  State := J → Option (M × M)
  keyDist := PMF.uniformFintype _
  oracle := ccaHybOracle S kg i
  init := fun _ => none

/-- Whether `c` is the ciphertext of a logged slot of the list, other than the slot of number
`i`, encrypted by the reduction with its coins `ρ`. -/
def ccaHybSeen [DecidableEq C] (num : J → ℕ) (S : Scheme PK SK M C R) (i : ℕ) (pk : PK)
    (ρ : J → R) (s : J → Option (M × M)) (c : C) : List J → Bool
  | [] => false
  | j :: l =>
    match s j with
    | some m =>
      if num j ≠ i ∧ c = S.enc pk (hybSel num i j m) (ρ j) then true
      else ccaHybSeen num S i pk ρ s c l
    | none => ccaHybSeen num S i pk ρ s c l

omit [Fintype J] [DecidableEq J] in
/-- `ccaHybSeen` decides whether a slot of the list other than the slot of number `i` is logged
with the ciphertext `c`. -/
theorem ccaHybSeen_iff [DecidableEq C] (num : J → ℕ) (S : Scheme PK SK M C R) (i : ℕ) (pk : PK)
    (ρ : J → R) (s : J → Option (M × M)) (c : C) (l : List J) :
    ccaHybSeen num S i pk ρ s c l = true ↔
      ∃ j ∈ l, num j ≠ i ∧ ∃ m, s j = some m ∧ c = S.enc pk (hybSel num i j m) (ρ j) := by
  induction l with
  | nil => simp [ccaHybSeen]
  | cons j l ih =>
    grind [ccaHybSeen]

/-- The run of the reduction of the hybrid step `i` on the public key `pk` and its own coins
`ρ`, with the log `s` of the slots and the answer `a` of the embedded challenge: the slot of
number `i` asks the challenge of the IND-CCA oracle game once and replays its answer `a` on a
repetition; the other slots are encrypted with `ρ`; a decryption of the ciphertext of a logged
slot other than `i` is refused, and every other decryption is forwarded. -/
def ccaHybRedRun [DecidableEq M] [DecidableEq C] (num : J → ℕ) (slots : List J)
    (S : Scheme PK SK M C R) (i : ℕ) (pk : PK) (ρ : J → R) :
    (J → Option (M × M)) → INDCCAAns PK M C →
      OracleAdv (CCAMQuery J M C) (INDCCAAns PK M C) Bool →
      OracleAdv (INDCCAQuery M C) (INDCCAAns PK M C) Bool
  | _, _, .ret x => .ret x
  | s, a, .rand p k => .rand p fun y => ccaHybRedRun num slots S i pk ρ s a (k y)
  | s, a, .query .pk k => ccaHybRedRun num slots S i pk ρ s a (k (.pk pk))
  | s, a, .query (.dec c) k =>
    if ccaHybSeen num S i pk ρ s c slots = true then
      ccaHybRedRun num slots S i pk ρ s a (k .refused)
    else .query (.dec c) fun x => ccaHybRedRun num slots S i pk ρ s a (k x)
  | s, a, .query (.chal j m₀ m₁) k =>
    if s j = none then
      if num j = i then
        .query (.chal m₀ m₁) fun x =>
          ccaHybRedRun num slots S i pk ρ (Function.update s j (some (m₀, m₁))) x (k x)
      else
        ccaHybRedRun num slots S i pk ρ (Function.update s j (some (m₀, m₁))) a
          (k (.chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j))))
    else if s j = some (m₀, m₁) then
      ccaHybRedRun num slots S i pk ρ s a
        (k (if num j = i then a else .chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j))))
    else ccaHybRedRun num slots S i pk ρ s a (k .refused)

/-- **The reduction of the hybrid step `i`** for the numbering `num` of the slots. It draws
coins for every slot, asks the public key and runs `B` through `ccaHybRedRun` from the empty
log. -/
noncomputable def ccaHybRed [DecidableEq M] [DecidableEq C] [Fintype R] [Nonempty R]
    (num : J → ℕ) (slots : List J) (S : Scheme PK SK M C R)
    (B : OracleAdv (CCAMQuery J M C) (INDCCAAns PK M C) Bool) (i : ℕ) :
    OracleAdv (INDCCAQuery M C) (INDCCAAns PK M C) Bool :=
  .rand (PMF.uniformFintype (J → R)) fun ρ => .query .pk fun
    | .pk pk => ccaHybRedRun num slots S i pk ρ (fun _ => none) .refused B
    | _ => .ret false

variable [DecidableEq M] [DecidableEq C]

/-- **The run of the reduction is the hybrid.** From a log `s` whose slot `j₀` of number `i` is
the state `u` of the IND-CCA oracle game, and an answer `a` that is the challenge ciphertext once
the challenge is asked, the reduction run against the oracle of bit `b` with key pair `kg v` and
coins `r` outputs as `B` run against the hybrid `i` (`b = true`) or `i + 1` (`b = false`) with
the coins `ρ` updated at `j₀` to `r`. -/
theorem run_ccaHybRedRun (S : Scheme PK SK M C R) (kg : V → PK × SK) (v : V) (b : Bool) (i : ℕ)
    (j₀ : J) (hj₀ : offNum j₀ = i) (ρ : J → R) (r : R) (slots : List J) (hslots : ∀ j, j ∈ slots)
    (B : OracleAdv (CCAMQuery J M C) (INDCCAAns PK M C) Bool) :
    ∀ (s : J → Option (M × M)) (a : INDCCAAns PK M C) (u : Option (M × M)), s j₀ = u →
      (∀ m, u = some m → a = .chal (chalCt S b (kg v).1 r m)) →
      (OracleAdv.run (ccaOracle S b (kg v) r)
          (ccaHybRedRun offNum slots S i (kg v).1 ρ s a B) u).map Prod.fst =
        (OracleAdv.run (ccaHybOracle S kg (if b then i else i + 1) (v, Function.update ρ j₀ r))
          B s).map Prod.fst := by
  have hne : ∀ j, j ≠ j₀ → offNum j ≠ i := fun j hj h => hj (offNum_inj (h.trans hj₀.symm))
  induction B with
  | ret x =>
    intro s a u _ _
    simp [ccaHybRedRun, PMF.pure_map]
  | rand p k ih =>
    intro s a u hs ha
    simp only [ccaHybRedRun, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun y => ih y s a u hs ha)
  | query q k ih =>
    intro s a u hs ha
    cases q with
    | pk =>
      simp only [ccaHybRedRun, OracleAdv.run_query, ccaHybOracle, PMF.pure_bind]
      exact ih _ s a u hs ha
    | dec c =>
      have hseen := ccaHybSeen_iff offNum S i (kg v).1 ρ s c slots
      by_cases hA : ∃ j, offNum j ≠ i ∧
          ∃ m, s j = some m ∧ c = S.enc (kg v).1 (hybSel offNum i j m) (ρ j)
      · have hA' : ccaHybSeen offNum S i (kg v).1 ρ s c slots = true := by
          obtain ⟨j, hj, h⟩ := hA
          exact hseen.2 ⟨j, hslots j, hj, h⟩
        obtain ⟨j, hj, m, hsj, hc⟩ := hA
        have hH : ∃ j m, s j = some m ∧ c = S.enc (kg v).1
            (hybSel offNum (if b then i else i + 1) j m) (Function.update ρ j₀ r j) :=
          ⟨j, m, hsj, by
            rw [hybSel_ne b i j hj, Function.update_of_ne (fun h => hj (by rw [h]; exact hj₀))]
            exact hc⟩
        rw [ccaHybRedRun, ite_eq_left hA']
        simp only [OracleAdv.run_query, ccaHybOracle, ite_eq_left hH, PMF.pure_bind]
        exact ih _ s a u hs ha
      · have hcond : (∃ j m, s j = some m ∧ c = S.enc (kg v).1
            (hybSel offNum (if b then i else i + 1) j m) (Function.update ρ j₀ r j)) ↔
            ∃ m, u = some m ∧ c = chalCt S b (kg v).1 r m := by
          constructor
          · rintro ⟨j, m, hsj, hc⟩
            by_cases hj : j = j₀
            · subst hj
              refine ⟨m, hs ▸ hsj, ?_⟩
              rw [Function.update_self, hybSel_self b i j hj₀] at hc
              simpa [chalCt] using hc
            · refine (hA ⟨j, hne j hj, m, hsj, ?_⟩).elim
              rwa [hybSel_ne b i j (hne j hj), Function.update_of_ne hj] at hc
          · rintro ⟨m, hu, hc⟩
            refine ⟨j₀, m, hs.trans hu, ?_⟩
            rw [Function.update_self, hybSel_self b i j₀ hj₀]
            simpa [chalCt] using hc
        have hA' : ¬ ccaHybSeen offNum S i (kg v).1 ρ s c slots = true := fun h => by
          obtain ⟨j, -, hj, h⟩ := hseen.1 h
          exact hA ⟨j, hj, h⟩
        rw [ccaHybRedRun, ite_eq_right hA']
        cases u with
        | none =>
          simp only [OracleAdv.run_query, ccaOracle, ccaHybOracle, PMF.pure_bind, hcond]
          simp only [reduceCtorEq, false_and, exists_false, ite_false]
          exact ih _ s a none hs ha
        | some m =>
          simp only [OracleAdv.run_query, ccaOracle, ccaHybOracle, PMF.pure_bind, hcond,
            Option.some.injEq, exists_eq_left']
          by_cases hc' : c = chalCt S b (kg v).1 r m <;>
            simp only [hc', ↓reduceIte] <;> exact ih _ s a _ hs ha
    | chal j m₀ m₁ =>
      by_cases hj : j = j₀
      · subst hj
        cases u with
        | none =>
          rw [ccaHybRedRun, ite_eq_left hs, ite_eq_left hj₀]
          have hH : s j = none ∨ s j = some (m₀, m₁) := Or.inl hs
          simp only [OracleAdv.run_query, ccaOracle, ccaHybOracle, ite_eq_left hH, PMF.pure_bind,
            Function.update_self, hybSel_self b i j hj₀, chalCt]
          refine ih _ _ _ _ (Function.update_self ..) ?_
          rintro m hm
          cases hm
          simp [chalCt]
        | some m =>
          have hsn : s j ≠ none := by simp [hs]
          rw [ccaHybRedRun, ite_eq_right hsn]
          by_cases hm : m = (m₀, m₁)
          · subst hm
            have ha' := ha _ rfl
            subst ha'
            rw [ite_eq_left hs, ite_eq_left hj₀]
            have hH : s j = none ∨ s j = some (m₀, m₁) := Or.inr hs
            have hu : Function.update s j (some (m₀, m₁)) = s := by
              rw [← hs]
              exact Function.update_eq_self _ _
            simp only [OracleAdv.run_query, ccaHybOracle, ite_eq_left hH, PMF.pure_bind, hu,
              Function.update_self, hybSel_self b i j hj₀]
            exact ih _ s _ _ hs ha
          · rw [ite_eq_right (by simp [hs, hm])]
            have hH : ¬ (s j = none ∨ s j = some (m₀, m₁)) := by simp [hs, hm]
            simp only [OracleAdv.run_query, ccaHybOracle, ite_eq_right hH, PMF.pure_bind]
            exact ih _ s a _ hs ha
      · have hi := hne j hj
        by_cases hsj : s j = none
        · rw [ccaHybRedRun, ite_eq_left hsj, ite_eq_right hi]
          have hH : s j = none ∨ s j = some (m₀, m₁) := Or.inl hsj
          simp only [OracleAdv.run_query, ccaHybOracle, ite_eq_left hH, PMF.pure_bind,
            Function.update_of_ne hj, hybSel_ne b i j hi]
          exact ih _ _ a u (by rw [Function.update_of_ne (Ne.symm hj)]; exact hs) ha
        · rw [ccaHybRedRun, ite_eq_right hsj]
          by_cases hsm : s j = some (m₀, m₁)
          · rw [ite_eq_left hsm, ite_eq_right hi]
            have hH : s j = none ∨ s j = some (m₀, m₁) := Or.inr hsm
            have hu : Function.update s j (some (m₀, m₁)) = s := by
              rw [← hsm]
              exact Function.update_eq_self _ _
            simp only [OracleAdv.run_query, ccaHybOracle, ite_eq_left hH, PMF.pure_bind, hu,
              Function.update_of_ne hj, hybSel_ne b i j hi]
            exact ih _ s a u hs ha
          · rw [ite_eq_right hsm]
            have hH : ¬ (s j = none ∨ s j = some (m₀, m₁)) := by simp [hsj, hsm]
            simp only [OracleAdv.run_query, ccaHybOracle, ite_eq_right hH, PMF.pure_bind]
            exact ih _ s a u hs ha

variable [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]

/-- **The hybrids are the IND-CCA oracle game of the reduction.** The hybrid `i` (`b = true`)
and the hybrid `i + 1` (`b = false`) accept with the probability that the IND-CCA oracle game of
bit `b` outputs `true` against `ccaHybRed S B i`, for a scheme whose key generation is `kg` of a
uniform seed and a slot `j₀` of number `i`. -/
theorem accept_ccaHybGame (S : Scheme PK SK M C R) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg)
    (B : OracleAdv (CCAMQuery J M C) (INDCCAAns PK M C) Bool) (b : Bool) (i : ℕ) (j₀ : J)
    (hj₀ : offNum j₀ = i) (slots : List J) (hslots : ∀ j, j ∈ slots) :
    (ccaHybGame S kg (if b then i else i + 1)).accept B =
      indccaOracleGame S (ccaHybRed offNum slots S B i) b true := by
  unfold KeyedGame.accept indccaOracleGame ccaHybRed
  congr 1
  simp only [ccaHybGame, hkg, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, OracleAdv.run_rand, OracleAdv.run_query, ccaOracle, PMF.pure_bind,
    PMF.map_bind]
  congr 1
  funext v
  rw [bind_uniform_update j₀, PMF.bind_comm]
  congr 1
  funext r
  congr 1
  funext ρ
  exact (run_ccaHybRedRun S kg v b i j₀ hj₀ ρ r slots hslots B _ _ none rfl (by simp)).symm

/-- **The hybrid argument.** The advantage between the extreme hybrids `0` and `card J` is at
most the sum over the slots of the IND-CCA oracle advantages of `ccaHybRed`. -/
theorem advantage_ccaHybGame_le (S : Scheme PK SK M C R) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg)
    (B : OracleAdv (CCAMQuery J M C) (INDCCAAns PK M C) Bool) :
    KeyedGame.advantage (ccaHybGame S kg 0) (ccaHybGame S kg (Fintype.card J)) B ≤
      ∑ i ∈ Finset.range (Fintype.card J),
        indccaOracleAdvantage S (ccaHybRed offNum Finset.univ.toList S B i) := by
  unfold KeyedGame.advantage
  refine (absDiff_le_sum_range (fun i => (ccaHybGame S kg i).accept B)
    _).trans (Finset.sum_le_sum fun i hi => le_of_eq ?_)
  have hi' := Finset.mem_range.mp hi
  have hj₀ : offNum ((Fintype.equivFin J).symm ⟨i, hi'⟩) = i := by grind
  have h₁ := accept_ccaHybGame S kg hkg B true i _ hj₀ Finset.univ.toList (by simp)
  have h₂ := accept_ccaHybGame S kg hkg B false i _ hj₀ Finset.univ.toList (by simp)
  simp only [ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  rw [h₁, h₂]
  simp only [indccaOracleAdvantage, Advantage, prTrue_liftPMF, absDiff]

end Games

/-! ## The equivalence -/

/-- The oracles of the multi-challenge IND-CCA2 game. -/
inductive CCAMOrc
  /-- The public key, of no argument. -/
  | pk
  /-- Decryption, of the ciphertext and the two messages of every slot; its offset marks the
  logged slots. -/
  | dec
  /-- The challenge at a slot, of two arguments. -/
  | chal
  deriving DecidableEq

variable {N : NameSig} {F : FunSig N}

/-- The number of arguments of an oracle. -/
abbrev CCAMOrc.arity (r : N.Sym) : CCAMOrc → ℕ
  | .pk => 0
  | .dec => 1 + 2 * Fintype.card (N.Idx r)
  | .chal => 2

/-- The offsets of an oracle: the flags of the logged slots for `dec`, the slot for `chal`. -/
abbrev CCAMOrc.Ix (r : N.Sym) : CCAMOrc → Type
  | .pk => Unit
  | .dec => N.Idx r → Bool
  | .chal => N.Idx r

/-- The offsets of each oracle have decidable equality. -/
instance CCAMOrc.decIx (r : N.Sym) : ∀ o, DecidableEq (CCAMOrc.Ix (N := N) r o)
  | .pk => inferInstanceAs (DecidableEq Unit)
  | .dec => inferInstanceAs (DecidableEq (N.Idx r → Bool))
  | .chal => inferInstanceAs (DecidableEq (N.Idx r))

/-- The position of the ciphertext among the arguments of `dec`. -/
def decX (n : ℕ) : Fin (1 + 2 * n) := ⟨0, by omega⟩

/-- The position of the left message of the slot `j` among the arguments of `dec`. -/
noncomputable def decL (r : N.Sym) (j : N.Idx r) : Fin (1 + 2 * Fintype.card (N.Idx r)) :=
  ⟨1 + 2 * offNum j, by have := (Fintype.equivFin (N.Idx r) j).isLt; grind⟩

/-- The position of the right message of the slot `j` among the arguments of `dec`. -/
noncomputable def decR (r : N.Sym) (j : N.Idx r) : Fin (1 + 2 * Fintype.card (N.Idx r)) :=
  ⟨2 + 2 * offNum j, by have := (Fintype.equivFin (N.Idx r) j).isLt; grind⟩

/-- The arguments of `dec` from the ciphertext `x` and the messages `ml j`, `mr j` of every
slot `j`. -/
noncomputable def decArgs (r : N.Sym) {α : Type} (x : α) (ml mr : N.Idx r → α) :
    Fin (1 + 2 * Fintype.card (N.Idx r)) → α := fun p =>
  if h : p.val = 0 then x
  else
    have hk : (p.val - 1) / 2 < Fintype.card (N.Idx r) := by have := p.isLt; omega
    if (p.val - 1) % 2 = 0 then ml ((Fintype.equivFin (N.Idx r)).symm ⟨_, hk⟩)
    else mr ((Fintype.equivFin (N.Idx r)).symm ⟨_, hk⟩)

/-- The position `decX` of `decArgs` holds the ciphertext. -/
@[simp] theorem decArgs_decX (r : N.Sym) {α : Type} (x : α) (ml mr : N.Idx r → α) :
    decArgs r x ml mr (decX _) = x := by
  simp [decArgs, decX]

/-- The position `decL` of `decArgs` holds the left message. -/
@[simp] theorem decArgs_decL (r : N.Sym) {α : Type} (x : α) (ml mr : N.Idx r → α)
    (j : N.Idx r) : decArgs r x ml mr (decL r j) = ml j := by
  have h1 : (1 + 2 * offNum j - 1) / 2 = offNum j := by omega
  have h2 : (1 + 2 * offNum j - 1) % 2 = 0 := by omega
  simp only [decArgs, decL, h1, h2]
  simp [offNum]

/-- The position `decR` of `decArgs` holds the right message. -/
@[simp] theorem decArgs_decR (r : N.Sym) {α : Type} (x : α) (ml mr : N.Idx r → α)
    (j : N.Idx r) : decArgs r x ml mr (decR r j) = mr j := by
  have h1 : (2 + 2 * offNum j - 1) / 2 = offNum j := by omega
  have h2 : ¬ (2 + 2 * offNum j - 1) % 2 = 0 := by omega
  simp only [decArgs, decR, h1, h2]
  simp [offNum]

/-- The query of a call of an oracle. -/
def CCAMOrc.query (r : N.Sym) {M' : Type} :
    (o : CCAMOrc) → CCAMOrc.Ix r o → (Fin (CCAMOrc.arity r o) → M') →
      CCAMQuery (N.Idx r) M' M'
  | .pk, _, _ => .pk
  | .dec, _, args => .dec (args (decX _))
  | .chal, j, args => .chal j (args 0) (args 1)

/-- The query interface of the multi-challenge equivalence, with the coins of the symbol `r`. -/
abbrev ccamIface {PK : Type} (r : N.Sym) (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) : GameIface N F where
  Orc := CCAMOrc
  arity := CCAMOrc.arity r
  Ix := CCAMOrc.Ix r
  Q := CCAMQuery (N.Idx r) (SqMsg F) (SqMsg F)
  A := INDCCAAns PK (SqMsg F) (SqMsg F)
  query := CCAMOrc.query r
  read := cca2Read pkMsg decMsg

/-- The raw interface of the multi-challenge equivalence, the raw form of `ccamIface`: the oracles
of `CCAMOrc` with their offsets, a query a list of values and an answer a list of values. -/
abbrev ccamRawIface (r : N.Sym) : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) CCAMOrc (CCAMOrc.arity r) (CCAMOrc.Ix r)

/-- The encryption shapes of the multi-challenge equivalence over `F`: the public key function
`fpk`, decryption `hdec`, encryption `henc`, the key seed `sk[isk]` and the coin symbol `r`, whose
indices are the slots. -/
structure CCAMSpot (N : NameSig) (F : FunSig N) where
  /-- The public key of a key seed. -/
  fpk : F.Fn
  /-- Decryption. -/
  hdec : F.Hs
  /-- Encryption. -/
  henc : F.Hs
  /-- Symbol of the key seed. -/
  sk : N.Sym
  /-- Index of the key seed. -/
  isk : N.Idx sk
  /-- Symbol of the coins. -/
  r : N.Sym

namespace CCAMSpot

variable (d : CCAMSpot N F)

/-- The encryption `henc(t, ⟨fpk(sk[isk]), r[j]⟩)` of a term at the slot `j`. -/
def encV {V : Type} (t : STm N F V) (j : N.Idx d.r) : STm N F V :=
  .hash d.henc t (.pair (.fn d.fpk (.name d.sk d.isk)) (.name d.r j))

/-- The term of `dec` over a list of slots: `false` when the ciphertext is the encryption at a
flagged slot of the list of its message selected by `b`, and the decryption otherwise. -/
noncomputable def decFold (b : Bool) (L : N.Idx d.r → Bool) :
    List (N.Idx d.r) → STm N F (Fin (1 + 2 * Fintype.card (N.Idx d.r)))
  | [] => .hash d.hdec (.var (decX _)) (.name d.sk d.isk)
  | j :: l =>
    if L j then
      .ite (.eq (.var (decX _)) (d.encV (.var (if b then decL d.r j else decR d.r j)) j))
        (.bool false) (decFold b L l)
    else decFold b L l

/-- The templates of the side `b` of the multi-challenge equivalence. -/
noncomputable def tmpl (b : Bool) :
    (o : CCAMOrc) → CCAMOrc.Ix d.r o → STm N F (Fin (CCAMOrc.arity d.r o))
  | .pk, _ => .fn d.fpk (.name d.sk d.isk)
  | .dec, L => d.decFold b L Finset.univ.toList
  | .chal, j => d.encV (.var (if b then 0 else 1)) j

/-- The lens onto the key seed `sk[isk]` and the coins of `r`. -/
def lens (hsr : d.sk ≠ d.r) : NameLens N (N.Val d.sk × (N.Idx d.r → N.Val d.r)) :=
  (NameLens.name d.sk d.isk (Equiv.refl _)).prod (NameLens.sym d.r)
    (fun ν κ => by simp [NameLens.name, NameLens.sym, Function.update_of_ne hsr])
    (fun ν κ₁ κ₂ => by
      simp only [NameLens.name, NameLens.sym, NameVal.set, Equiv.refl_apply]
      rw [Function.update_of_ne hsr, Function.update_comm hsr])

open Classical in
/-- The value of `decFold`: `false` when the ciphertext is the encryption at a flagged slot of
the list, and the decryption otherwise. -/
theorem eval_decFold (b : Bool) (L : N.Idx d.r → Bool) (l : List (N.Idx d.r)) (ν : NameVal N)
    (inp : SqMsg F) (args : Fin (1 + 2 * Fintype.card (N.Idx d.r)) → SqMsg F) :
    (d.decFold b L l).eval ν inp args =
      if ∃ j ∈ l, L j = true ∧ args (decX _) =
          (d.encV (.var (if b then decL d.r j else decR d.r j)) j).eval ν inp args
      then .bool false else F.hash d.hdec (args (decX _)) (.name d.sk (ν d.sk d.isk)) := by
  induction l with
  | nil => simp [decFold, STm.eval]
  | cons j l ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases hL : L j = true
    · simp only [decFold, hL, ↓reduceIte, STm.eval, Msg.isTrue, ih, true_and]
      by_cases hx : args (decX _) =
          (d.encV (.var (if b then decL d.r j else decR d.r j)) j).eval ν inp args
      · simp only [hx, decide_true, ↓reduceIte, true_or]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
    · simp [decFold, hL, ih]

end CCAMSpot

/-- The precondition of a call: `dec` at flags that mark exactly the logged slots, whose messages
are its arguments; `chal` at a free slot or a slot logged with the same messages. -/
def ccamPre (r : N.Sym) (s : N.Idx r → Option (SqMsg F × SqMsg F)) :
    (o : CCAMOrc) → CCAMOrc.Ix r o → (Fin (CCAMOrc.arity r o) → SqMsg F) → Prop
  | .pk, _, _ => True
  | .dec, L, args => ∀ j, s j = if L j then some (args (decL r j), args (decR r j)) else none
  | .chal, j, args => s j = none ∨ s j = some (args 0, args 1)

/-- The game state after a call: `chal` logs its messages at its slot. -/
def ccamNext (r : N.Sym) (s : N.Idx r → Option (SqMsg F × SqMsg F)) :
    (o : CCAMOrc) → CCAMOrc.Ix r o → (Fin (CCAMOrc.arity r o) → SqMsg F) →
      N.Idx r → Option (SqMsg F × SqMsg F)
  | .chal, j, args => Function.update s j (some (args 0, args 1))
  | _, _, _ => s

/-- The extreme hybrids select the left and the right message. -/
theorem hybSel_extreme {J M : Type} [Fintype J] (b : Bool) (j : J) (m : M × M) :
    hybSel offNum (if b then 0 else Fintype.card J) j m = if b then m.1 else m.2 := by
  cases b
  · have := (Fintype.equivFin J j).isLt
    simp [hybSel, this]
  · simp [hybSel]

section Side

variable {PK SK : Type} (d : CCAMSpot N F) (hsr : d.sk ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)

include hpk hdec henc in
open Classical in
/-- **A call within the precondition** is answered by the hybrid oracle of the side `b` (the
hybrid `0` for `b = true`, `card` of the slots for `b = false`) with the template of the side at
the valuation `ν`, read as a message, and moves the log as `ccamNext`. -/
theorem ccaHybOracle_ccamPre (b : Bool) (ν : NameVal N)
    (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) (o : CCAMOrc) (ix : CCAMOrc.Ix d.r o)
    (args : Fin (CCAMOrc.arity d.r o) → SqMsg F) (hpre : ccamPre d.r s o ix args) :
    (ccaHybOracle S kg (if b then 0 else Fintype.card (N.Idx d.r)) ((d.lens hsr).get ν) s
        (CCAMOrc.query d.r o ix args)).map (Prod.map (cca2Read pkMsg decMsg) id) =
      PMF.pure ((d.tmpl b o ix).eval ν .empty args, ccamNext d.r s o ix args) := by
  have hget : (d.lens hsr).get ν = (ν d.sk d.isk, ν d.r) := rfl
  cases o with
  | pk =>
    simp [CCAMOrc.query, cca2Read, ccaHybOracle, hget, CCAMSpot.tmpl, ccamNext,
      STm.eval, hpk, PMF.pure_map]
  | chal =>
    have hc : s ix = none ∨ s ix = some (args 0, args 1) := hpre
    simp only [CCAMOrc.query, ccaHybOracle, hget, ite_eq_left hc, PMF.pure_map]
    simp [cca2Read, CCAMSpot.tmpl, CCAMSpot.encV, ccamNext, STm.eval, hpk, henc,
      hybSel_extreme]
    cases b <;> simp
  | dec =>
    have hc : ∀ j, s j =
        if ix j then some (args (decL d.r j), args (decR d.r j)) else none := hpre
    have henc' : ∀ j, (d.encV (.var (if b then decL d.r j else decR d.r j)) j).eval ν .empty
        args = S.enc (kg (ν d.sk d.isk)).1 (if b then args (decL d.r j) else args (decR d.r j))
          (ν d.r j) := by
      intro j
      cases b <;> simp [CCAMSpot.encV, STm.eval, hpk, henc]
    have hiff : (∃ j m, s j = some m ∧ args (decX _) = S.enc (kg (ν d.sk d.isk)).1
          (hybSel offNum (if b then 0 else Fintype.card (N.Idx d.r)) j m) (ν d.r j)) ↔
        ∃ j ∈ (Finset.univ : Finset (N.Idx d.r)).toList, ix j = true ∧ args (decX _) =
          (d.encV (.var (if b then decL d.r j else decR d.r j)) j).eval ν .empty args := by
      constructor
      · rintro ⟨j, m, hs, hx⟩
        have hL : ix j = true := by
          by_contra h
          simp [hc j, h] at hs
        rw [hc j, ite_eq_left hL, Option.some.injEq] at hs
        subst hs
        refine ⟨j, by simp, hL, ?_⟩
        rw [henc', hx, hybSel_extreme]
      · rintro ⟨j, -, hL, hx⟩
        refine ⟨j, _, by rw [hc j, ite_eq_left hL], ?_⟩
        rw [henc'] at hx
        rw [hybSel_extreme]
        exact hx
    simp only [CCAMOrc.query, ccaHybOracle, hget, PMF.pure_map, CCAMSpot.tmpl,
      d.eval_decFold, ccamNext, hiff]
    by_cases hE : ∃ j ∈ (Finset.univ : Finset (N.Idx d.r)).toList, ix j = true ∧
        args (decX _) =
          (d.encV (.var (if b then decL d.r j else decR d.r j)) j).eval ν .empty args
    · simp only [hE, ↓reduceIte]
      rfl
    · simp only [hE, ↓reduceIte, hdec]
      rfl

open Classical in
/-- **The typed side `b`** of the multi-challenge IND-CCA2 equivalence on the interface
`ccamIface`: the hybrid game `0` (`b = true`) or `card` of the slots (`b = false`), keyed by the
key seed and the coins of every slot, with the precondition `ccamPre` and the log `ccamNext`. The
values, game states and preconditions of a simulator against it are those of its raw form against
`ccamSide` (`SimProto.ccam_deduces`). -/
noncomputable abbrev ccamTypedSide (b : Bool) :
    EquivSide (ccamIface (N := N) d.r pkMsg decMsg) where
  game := ccaHybGame S kg (if b then 0 else Fintype.card (N.Idx d.r))
  lens := d.lens hsr
  key_eq := (NameLens.map_get_nameDist _).symm
  tmpl := d.tmpl b
  pre _ s o ix args := ccamPre d.r s o ix args
  next _ s o ix args := ccamNext d.r s o ix args
  coh ν s o ix args hpre :=
    ccaHybOracle_ccamPre d hsr S kg pkMsg decMsg hpk hdec henc b ν s o ix args hpre

end Side

/-! ## The slot specification -/

/-- The conjunction of conditions, as an expression: `true` at the empty list. -/
noncomputable def ccamAllE : List (CatCrypt.GameLang.Exp (sqSig N F)) →
    CatCrypt.GameLang.Exp (sqSig N F)
  | [] => .app (SqFn.bool true) []
  | e :: es => .app SqFn.ite [e, ccamAllE es, .app (SqFn.bool false) []]

namespace CCAMSpot

open CatCrypt.GameLang

variable (d : CCAMSpot N F)

/-- The names of the sides: the key seed `sk[isk]` and the coins `r[j]` of every slot. -/
noncomputable def names : List ((s : N.Sym) × N.Idx s) :=
  ⟨d.sk, d.isk⟩ :: (Finset.univ : Finset (N.Idx d.r)).toList.map (Sigma.mk d.r)

/-- The argument `p` of a call, as an expression: the array after the names, at the call
index. -/
noncomputable def argE (p : ℕ) : Exp (sqSig N F) := .var (d.names.length + p) [.idx 0]

/-- The Boolean that the cell of the slot `j` holds the value of `m`, as an expression. -/
noncomputable def cellEqE (j : N.Idx d.r) (m : Exp (sqSig N F)) : Exp (sqSig N F) :=
  .app SqFn.eq [.cell (offNum j), m]

/-- The condition of a slot: `true` at `pk`; at `dec` with the flags `L`, the cell of every slot
holds the pair of its messages among the arguments when flagged and `false` otherwise; at
`chal` at the slot `j`, the cell of `j` holds `false` or the pair of the arguments. -/
noncomputable def condE : (o : CCAMOrc) → CCAMOrc.Ix d.r o → Exp (sqSig N F)
  | .pk, _ => .app (SqFn.bool true) []
  | .dec, L => ccamAllE ((Finset.univ : Finset (N.Idx d.r)).toList.map fun j =>
      d.cellEqE j (if L j then .app SqFn.pair [d.argE (decL d.r j), d.argE (decR d.r j)]
        else .app (SqFn.bool false) []))
  | .chal, j => .app SqFn.ite [d.cellEqE j (.app (SqFn.bool false) []),
      .app (SqFn.bool true) [], d.cellEqE j (.app SqFn.pair [d.argE 0, d.argE 1])]

/-- The cell writes of a slot: the pair of the arguments at the cell of the slot at `chal`, none
otherwise. -/
noncomputable def writesE : (o : CCAMOrc) → CCAMOrc.Ix d.r o → List (CellId × Exp (sqSig N F))
  | .chal, j => [(offNum j, .app SqFn.pair [d.argE 0, d.argE 1])]
  | _, _ => []

/-- The returned term of a slot of the side `b`: its template, with each name read at its
position among `names` and each argument by `argE`. -/
noncomputable def retE (b : Bool) (o : CCAMOrc) (ix : CCAMOrc.Ix d.r o) : Exp (sqSig N F) :=
  (d.tmpl b o ix).toExp (fun s i => .var (d.names.idxOf ⟨s, i⟩) [])
    (.app SqFn.fst [.app (SqFn.bool false) []]) fun p : Fin (CCAMOrc.arity d.r o) => d.argE p

end CCAMSpot

namespace CCAMSpot

open CatCrypt.GameLang

variable (d : CCAMSpot N F)

/-- Every name occurring in a template of the sides is among `names`. -/
theorem mem_names_of_occurs (b : Bool) (o : CCAMOrc) (ix : CCAMOrc.Ix d.r o) (s : N.Sym)
    (i : N.Idx s) (h : (d.tmpl b o ix).occurs s i = true) : ⟨s, i⟩ ∈ d.names := by
  have key : s = d.r ∨ (⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.sk, d.isk⟩ := by
    cases o with
    | pk => simp [CCAMSpot.tmpl, STm.occurs] at h; grind
    | chal => simp [CCAMSpot.tmpl, CCAMSpot.encV, STm.occurs] at h; grind
    | dec =>
      have hl : ∀ l : List (N.Idx d.r), (d.decFold b ix l).occurs s i = true →
          s = d.r ∨ (⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.sk, d.isk⟩ := by
        intro l
        induction l with
        | nil => intro h; simp [CCAMSpot.decFold, STm.occurs] at h; grind
        | cons j l ih =>
          intro h
          simp only [CCAMSpot.decFold] at h
          split at h
          · simp [CCAMSpot.encV, STm.occurs] at h
            grind
          · exact ih h
      exact hl _ h
  rcases key with rfl | hk
  · simp [names]
  · rw [hk]
    exact List.mem_cons_self

/-- An argument expression evaluates to the argument written at the call index. -/
theorem argE_eval (M : Mem (sqSig N F)) (n p : ℕ) (m : SqMsg F)
    (h : M.arr (d.names.length + p) [n] = some (msgVal m)) :
    (d.argE p).eval (M.env [(0, n)]) = msgVal m := by
  simp [argE, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h]

open Classical in
/-- Unfolding lemma of `cellEqE`: its value is the Boolean that the cell of `j` holds the message
of `m`. -/
theorem cellEqE_eval (j : N.Idx d.r) (m : Exp (sqSig N F)) (e : ExpEnv (sqSig N F)) :
    (d.cellEqE j m).eval e =
      msgVal (.bool (decide (asMsg (e.cell (offNum j)) = asMsg (m.eval e)))) := by
  rfl

end CCAMSpot

/-- The Boolean of a proposition is `true` exactly when it holds. -/
private theorem ccam_decide_iff (P : Prop) :
    (Msg.bool (@decide P (Classical.propDecidable P)) : SqMsg F) = .bool true ↔ P := by
  by_cases h : P <;> simp [h]

/-- The conditional of two Booleans is `true` exactly when one of them holds. -/
private theorem ccam_ite_decide_iff (P Q : Prop) :
    ((if @decide P (Classical.propDecidable P) then .bool true
      else .bool (@decide Q (Classical.propDecidable Q))) : SqMsg F) = .bool true ↔ P ∨ Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h, h']

/-- The value of a conditional whose condition is a Boolean and whose branches are messages. -/
private theorem ccamIteE_eval (e : CatCrypt.GameLang.ExpEnv (sqSig N F))
    (a b c : CatCrypt.GameLang.Exp (sqSig N F)) (ba : Bool) (mb mc : SqMsg F)
    (ha : a.eval e = msgVal (.bool ba)) (hb : b.eval e = msgVal mb)
    (hc : c.eval e = msgVal mc) :
    (CatCrypt.GameLang.Exp.app SqFn.ite [a, b, c]).eval e = msgVal (if ba then mb else mc) := by
  simp only [CatCrypt.GameLang.Exp.eval, CatCrypt.GameLang.Exp.evalList, ha, hb, hc,
    sqSig_interp]
  cases ba <;> rfl

/-- The conjunction holds exactly when every condition holds, at conditions of Boolean value. -/
theorem ccamAllE_eval (e : CatCrypt.GameLang.ExpEnv (sqSig N F)) :
    ∀ es : List (CatCrypt.GameLang.Exp (sqSig N F)),
      (∀ x ∈ es, ∃ bb : Bool, x.eval e = msgVal (.bool bb)) →
      ((ccamAllE es).eval e = msgVal (.bool true) ↔ ∀ x ∈ es, x.eval e = msgVal (.bool true))
  | [], _ => by simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true]; rfl
  | x :: es, hb => by
    have ih := ccamAllE_eval e es fun y hy => hb y (List.mem_cons_of_mem _ hy)
    obtain ⟨bb, hx⟩ := hb x List.mem_cons_self
    obtain ⟨m, hm⟩ : ∃ m, (ccamAllE es).eval e = msgVal m := by cases es <;> exact ⟨_, rfl⟩
    rw [hm] at ih
    have hv : (ccamAllE (x :: es)).eval e =
        msgVal (if bb then m else .bool false) := by
      simp only [ccamAllE, CatCrypt.GameLang.Exp.eval, CatCrypt.GameLang.Exp.evalList, hx, hm,
        sqSig_interp]
      cases bb <;> rfl
    rw [hv, List.forall_mem_cons, hx]
    cases bb <;> simp_all [msgVal_inj]

/-- The message a cell holds for the log of a slot: `false` before its challenge, the pair of its
challenge messages after it. -/
noncomputable def ccamAbs (r : N.Sym) (c : CatCrypt.GameLang.CellId →
    CatCrypt.GameLang.Val (sqSig N F)) : N.Idx r → Option (SqMsg F × SqMsg F) :=
  fun j => cca2Abs fun _ => c (offNum j)

/-- The cells hold the log of every slot of `r` in the cell of its number. -/
def CcamCells (r : N.Sym) (c : CatCrypt.GameLang.CellId → CatCrypt.GameLang.Val (sqSig N F)) :
    Prop :=
  ∀ j : N.Idx r, c (offNum j) = msgVal (cca2CellMsg (ccamAbs r c j))

/-- Cells holding the logs `φ` hold `φ`. -/
theorem ccamAbs_eq {r : N.Sym} {c : CatCrypt.GameLang.CellId → CatCrypt.GameLang.Val (sqSig N F)}
    {φ : N.Idx r → Option (SqMsg F × SqMsg F)}
    (h : ∀ j, c (offNum j) = msgVal (cca2CellMsg (φ j))) : ccamAbs r c = φ :=
  funext fun j => cca2Abs_eq (c := fun _ => c (offNum j)) (h j)

/-- Cells holding logs hold their logs. -/
theorem ccamCells_of {r : N.Sym} {c : CatCrypt.GameLang.CellId → CatCrypt.GameLang.Val (sqSig N F)}
    {φ : N.Idx r → Option (SqMsg F × SqMsg F)}
    (h : ∀ j, c (offNum j) = msgVal (cca2CellMsg (φ j))) : CcamCells r c := by
  intro j
  rw [ccamAbs_eq h]
  exact h j

section Spec

open CatCrypt.GameLang

variable (d : CCAMSpot N F) (hsr : d.sk ≠ d.r)

/-- **The condition of a slot against the logs in the cells.** At a memory whose cells hold the
logs `φ` and whose arrays hold the arguments at the call index `n`, the condition of a slot holds
exactly under `ccamPre φ`. -/
theorem condE_eval_iff (o : CCAMOrc) (ix : CCAMOrc.Ix d.r o) (M : Mem (sqSig N F)) (n : ℕ)
    (args : Fin (CCAMOrc.arity d.r o) → SqMsg F) (φ : N.Idx d.r → Option (SqMsg F × SqMsg F))
    (h0 : ∀ j, M.cell (offNum j) = msgVal (cca2CellMsg (φ j)))
    (hA : ∀ p : Fin (CCAMOrc.arity d.r o),
      M.arr (d.names.length + p) [n] = some (msgVal (args p))) :
    (d.condE o ix).eval (M.env [(0, n)]) = (sqSig N F).boolVal true ↔
      ccamPre d.r φ o ix args := by
  have hb : ∀ j m, ∃ bb : Bool, (d.cellEqE j m).eval (M.env [(0, n)]) = msgVal (.bool bb) :=
    fun j m => ⟨_, d.cellEqE_eval j m _⟩
  have hc : ∀ j, asMsg ((M.env [(0, n)]).cell (offNum j)) = cca2CellMsg (φ j) := fun j => by
    change asMsg (M.cell (offNum j)) = _
    rw [h0]
    rfl
  cases o with
  | pk => exact iff_of_true rfl trivial
  | chal =>
    have hpair : asMsg ((Exp.app SqFn.pair [d.argE 0, d.argE 1]).eval (M.env [(0, n)])) =
        .pair (args 0) (args 1) := by
      simp only [Exp.eval, Exp.evalList]
      rw [d.argE_eval M n 0 (args 0) (hA 0), d.argE_eval M n 1 (args 1) (hA 1)]
      rfl
    change (Exp.app SqFn.ite [d.cellEqE ix (.app (SqFn.bool false) []),
      .app (SqFn.bool true) [], d.cellEqE ix (.app SqFn.pair [d.argE 0, d.argE 1])]).eval
        (M.env [(0, n)]) = msgVal (.bool true) ↔ _
    rw [ccamIteE_eval _ _ _ _ _ (.bool true) _ (d.cellEqE_eval ix _ _) rfl
        (d.cellEqE_eval ix _ _),
      msgVal_inj, ccam_ite_decide_iff, hc ix, hpair]
    have hf : asMsg ((Exp.app (SqFn.bool false) [] : Exp (sqSig N F)).eval (M.env [(0, n)])) =
        .bool false := rfl
    rw [hf]
    simp only [ccamPre]
    rcases φ ix with _ | ⟨m₀, m₁⟩ <;> simp [cca2CellMsg]
  | dec =>
    change (ccamAllE _).eval _ = msgVal (.bool true) ↔ _
    rw [ccamAllE_eval _ _ fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact hb j _]
    simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies, ccamPre]
    refine forall_congr' fun j => ?_
    have hm : asMsg ((if ix j then .app SqFn.pair [d.argE (decL d.r j), d.argE (decR d.r j)]
        else .app (SqFn.bool false) [] : Exp (sqSig N F)).eval (M.env [(0, n)])) =
        if ix j then .pair (args (decL d.r j)) (args (decR d.r j)) else .bool false := by
      split
      · simp only [Exp.eval, Exp.evalList]
        rw [d.argE_eval M n _ _ (hA (decL d.r j)), d.argE_eval M n _ _ (hA (decR d.r j))]
        rfl
      · rfl
    rw [d.cellEqE_eval, msgVal_inj,ccam_decide_iff, hc j, hm]
    cases ix j <;> rcases φ j with _ | ⟨m₀, m₁⟩ <;> simp [cca2CellMsg]

include hsr in
/-- **The slot specification of the side `b`** of the multi-challenge IND-CCA2 equivalence: the
names `sk[isk]` and `r[j]` of every slot, the slots of `pk`, of `dec` at every flag map and of
`chal` at every slot, each answered at most `q` times, the cell of every slot for its log,
initially `false`, the conditions `condE`, the writes `writesE` and the templates `tmpl b`
returned by `retE b`. -/
noncomputable def ccamSpec (b : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) CCAMOrc (CCAMOrc.arity d.r) (CCAMOrc.Ix d.r) where
  names := d.names
  names_nodup := by
    simp only [CCAMSpot.names, List.nodup_cons, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and, Sigma.mk.inj_iff, not_exists, not_and]
    exact ⟨fun _ h => absurd h.symm hsr,
      (Finset.nodup_toList _).map sigma_mk_injective⟩
  ops := ⟨.pk, ()⟩ :: ((Finset.univ : Finset (N.Idx d.r → Bool)).toList.map
      (fun L => ⟨.dec, L⟩) ++ (Finset.univ : Finset (N.Idx d.r)).toList.map fun j => ⟨.chal, j⟩)
  mem_ops := by
    rintro ⟨_ | _ | _, ix⟩ <;> simp
  q _ := q
  cells := List.ofFn fun i : Fin (Fintype.card (N.Idx d.r)) =>
    ((i : ℕ), SqTy.msg, .app (SqFn.bool false) [])
  cond := d.condE
  writes := d.writesE
  ret := d.retE b
  tmpl := d.tmpl b
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM hA
    have hn : ∀ x ∈ d.names, (M.env [(0, n)]).read (d.names.idxOf x) [] =
        (⟨SqTy.name x.1, ν x.1 x.2⟩ : Val (sqSigX N F SqExt.none)) := by
      intro x hx
      have h := hM ⟨_, List.idxOf_lt_length_of_mem hx⟩
      simp only [List.get_eq_getElem] at h
      rw [List.getElem_idxOf] at h
      simp [Mem.env, h]
    refine STm.eval_toExp_of_occurs _ ν .empty args
      (fun s i => .var (d.names.idxOf ⟨s, i⟩) []) (.app SqFn.fst [.app (SqFn.bool false) []])
      (fun p => d.argE p) rfl (fun p => d.argE_eval M n p (args p) (hA p)) _ fun s i hs => ?_
    exact hn _ (d.mem_names_of_occurs b o ix s i hs)

/-- **The side of challenge bit `b`** of the multi-challenge IND-CCA2 equivalence at the call
bound `q`: the replication of the package of `ccamSpec b q`, each slot parameter at `q`. -/
noncomputable def ccamSide (b : Bool) (q : ℕ) : EquivSide (ccamRawIface (N := N) (F := F) d.r) :=
  EquivSide.ofTmpl (ccamSpec d hsr b q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The multi-challenge IND-CCA2 equivalence** at the call bound `q`: every challenge encrypts
its left message on the left and its right message on the right, on the raw interface
`ccamRawIface`. -/
noncomputable def ccamEquiv (q : ℕ) : GameEquiv N F where
  I := ccamRawIface d.r
  L := ccamSide d hsr true q
  R := ccamSide d hsr false q

variable (b : Bool) (q : ℕ)

/-- The initial cells hold `false`, the empty log. -/
theorem ccamSpec_initMem_cell (j : N.Idx d.r) :
    ((ccamSpec d hsr b q).pkg (fun _ => 0)).initMem.cell (offNum j) =
      msgVal (cca2CellMsg none) := by
  simp only [Pkg.initMem, SlotSpec.pkg]
  split
  · rename_i ctm hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some hf)
    rfl
  · rename_i hf
    exact absurd (List.find?_eq_none.1 hf _ (List.mem_ofFn.2 ⟨Fintype.equivFin _ j, rfl⟩))
      (by simp)

/-- **The condition of a call against the logs in the cells.** From a state whose cells hold the
logs `φ`, the user part of the precondition of a call holds exactly under `ccamPre φ`. -/
theorem ccamSpec_preU_iff (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccamSpec d hsr b q).St (fun _ => q) (fun _ => 0)) (o : CCAMOrc)
    (ix : CCAMOrc.Ix d.r o) (args : Fin (CCAMOrc.arity d.r o) → SqMsg F)
    (φ : N.Idx d.r → Option (SqMsg F × SqMsg F))
    (h0 : ∀ j, (ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s (offNum j) =
      msgVal (cca2CellMsg (φ j))) :
    (ccamSpec d hsr b q).preU (fun _ => q) (fun _ => 0) k s o ix args ↔
      ccamPre d.r φ o ix args := by
  have hc := (ccamSpec d hsr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ix⟩) args
  refine (and_iff_right trivial).trans (condE_eval_iff d o ix _ _ args φ ?_
    fun p => (ccamSpec d hsr b q).callMem_arg k s.2.st.1 _ args p)
  intro j
  rw [hc]
  exact h0 j

/-- **The cells after an answered call** hold the logs `ccamNext` of the logs they held. -/
theorem ccamSpec_next_abs (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccamSpec d hsr b q).St (fun _ => q) (fun _ => 0)) (o : CCAMOrc)
    (ix : CCAMOrc.Ix d.r o) (args : Fin (CCAMOrc.arity d.r o) → SqMsg F)
    (φ : N.Idx d.r → Option (SqMsg F × SqMsg F)) (hlt : s.1 ⟨o, ix⟩ < q)
    (h0 : ∀ j, (ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s (offNum j) =
      msgVal (cca2CellMsg (φ j)))
    (hpre : ccamPre d.r φ o ix args) (j : N.Idx d.r) :
    (ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((ccamSpec d hsr b q).next (fun _ => q) (fun _ => 0) k s o ix args) (offNum j) =
      msgVal (cca2CellMsg (ccamNext d.r φ o ix args j)) := by
  have hU := (ccamSpec_preU_iff d hsr b q k s o ix args φ h0).2 hpre
  rw [(ccamSpec d hsr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) _ s o ix args hlt hU.2]
  have hc := (ccamSpec d hsr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ix⟩) args
  cases o with
  | pk =>
    change ((ccamSpec d hsr b q).callMem k s.2.st.1 (s.1 ⟨.pk, ix⟩) args).cell (offNum j) = _
    rw [hc]
    exact h0 j
  | dec =>
    change ((ccamSpec d hsr b q).callMem k s.2.st.1 (s.1 ⟨.dec, ix⟩) args).cell (offNum j) = _
    rw [hc]
    exact h0 j
  | chal =>
    have hp : (Exp.app SqFn.pair [d.argE 0, d.argE 1] : Exp (sqSig N F)).eval
        (((ccamSpec d hsr b q).callMem k s.2.st.1 (s.1 ⟨.chal, ix⟩) args).env
          [(0, s.1 ⟨.chal, ix⟩)]) = msgVal (.pair (args 0) (args 1)) := by
      simp only [Exp.eval, Exp.evalList]
      rw [d.argE_eval _ _ 0 (args 0) ((ccamSpec d hsr b q).callMem_arg k s.2.st.1 _ args 0),
        d.argE_eval _ _ 1 (args 1) ((ccamSpec d hsr b q).callMem_arg k s.2.st.1 _ args 1)]
      rfl
    change Function.update
      ((ccamSpec d hsr b q).callMem k s.2.st.1 (s.1 ⟨.chal, ix⟩) args).cell (offNum ix)
      ((Exp.app SqFn.pair [d.argE 0, d.argE 1] : Exp (sqSig N F)).eval
        (((ccamSpec d hsr b q).callMem k s.2.st.1 (s.1 ⟨.chal, ix⟩) args).env
          [(0, s.1 ⟨.chal, ix⟩)])) (offNum j) = _
    by_cases hj : j = ix
    · subst hj
      rw [Function.update_self, hp]
      simp [ccamNext, cca2CellMsg]
    · rw [Function.update_of_ne (fun h => hj (offNum_inj h)), hc]
      simp only [ccamNext, Function.update_of_ne hj]
      exact h0 j

end Spec

/-! ## The guard filter -/

section Filter

open CatCrypt.GameLang

variable {PK : Type}

/-- The arguments of a raw query: the messages of its values, the empty message past them. -/
def ccamArgs (r : N.Sym) (x : (ccamRawIface (N := N) (F := F) r).Q) :
    Fin (CCAMOrc.arity r x.1.1) → SqMsg F :=
  fun j => asMsg (x.2.getD j (msgVal .empty))

/-- The arguments of the raw query of a call are its arguments. -/
theorem ccamArgs_argVals (r : N.Sym) (o : CCAMOrc) (ix : CCAMOrc.Ix r o)
    (args : Fin (CCAMOrc.arity r o) → SqMsg F) :
    ccamArgs (N := N) r (⟨o, ix⟩, SlotSpec.argVals SqExt.none args) = args := by
  funext j
  simp only [ccamArgs, SlotSpec.argVals, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [Fin.is_lt, Fin.eta]
  rfl

open Classical in
/-- The guard of the filter: the precondition `ccamPre` of the call at the logs of the filter. -/
noncomputable def ccamGuard (r : N.Sym) (φ : N.Idx r → Option (SqMsg F × SqMsg F))
    (x : (ccamRawIface (N := N) (F := F) r).Q) : Bool :=
  decide (ccamPre r φ x.1.1 x.1.2 (ccamArgs r x))

/-- The update of the logs of the filter: the logs `ccamNext` after the call. -/
def ccamUpd (r : N.Sym) (φ : N.Idx r → Option (SqMsg F × SqMsg F))
    (x : (ccamRawIface (N := N) (F := F) r).Q) : N.Idx r → Option (SqMsg F × SqMsg F) :=
  ccamNext r φ x.1.1 x.1.2 (ccamArgs r x)

/-- **The guard filter of the multi-challenge sides**: from empty logs, a raw call meeting
`ccamPre` at the logs is forwarded as its query to the hybrid oracle and its answer returned as
the value of the message it stands for (`cca2Read`), the logs moving as `ccamNext`; any other call
is answered with no value. -/
noncomputable def ccamFilter (r : N.Sym) (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) :
    OProt (N.Idx r → Option (SqMsg F × SqMsg F)) (ccamRawIface (N := N) (F := F) r).Q
      (ccamRawIface (N := N) (F := F) r).A (CCAMQuery (N.Idx r) (SqMsg F) (SqMsg F))
      (INDCCAAns PK (SqMsg F) (SqMsg F)) :=
  OProt.guardFilter (fun _ => none) (ccamGuard r) (ccamUpd r) []
    ((ccamIface (N := N) r pkMsg decMsg).rawDec SqExt.none)
    fun a => [msgVal (cca2Read pkMsg decMsg a)]

end Filter

/-! ## The sides as the hybrid games behind the filter -/

section Accept

open CatCrypt.GameLang

variable {PK SK : Type} (d : CCAMSpot N F) (hsr : d.sk ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)

/-- The key of the hybrid games read from the names drawn by the side: the seed and the coins of
the valuation that the lens of `ccamSpec` sets from the typed key. -/
theorem ccamSpec_key (b : Bool) (q : ℕ) (ν₀ ν : NameVal N) :
    (d.lens hsr).get ((ccamSpec d hsr b q).lens.set ν₀ ((ccamSpec d hsr b q).lens.get ν)) =
      (d.lens hsr).get ν := by
  have hag : ∀ s i, (⟨s, i⟩ : (s : N.Sym) × N.Idx s) ∈ d.names →
      ((ccamSpec d hsr b q).lens.set ν₀ ((ccamSpec d hsr b q).lens.get ν)) s i = ν s i :=
    fun s i h => (nameKeySet_mem SqExt.none 0 d.names ν₀ ν _ s i h).trans
      (congrFun (congrFun (nameKeySet_get SqExt.none 0 d.names ν) s) i)
  simp only [CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym, Equiv.refl_apply]
  refine Prod.ext (hag _ _ List.mem_cons_self) (funext fun j => hag _ _ ?_)
  simp [CCAMSpot.names]

/-- The key of the hybrid games read from the typed key drawn by the side is uniform. -/
theorem ccamSpec_keyDist (b : Bool) (q : ℕ) (ν₀ : NameVal N) :
    PMF.uniformFintype (N.Val d.sk × (N.Idx d.r → N.Val d.r)) =
      (tkeyDist (nameKeys SqExt.none 0 (ccamSpec d hsr b q).names)).map
        fun t => (d.lens hsr).get ((ccamSpec d hsr b q).lens.set ν₀ t) := by
  rw [tkeyDist_nameKeys_eq_map SqExt.none 0 _ (ccamSpec d hsr b q).names_nodup, PMF.map_comp]
  exact (NameLens.map_get_nameDist (d.lens hsr)).symm.trans
    (congrArg (fun f => PMF.map f (nameDist N))
      (funext fun ν => (ccamSpec_key d hsr b q ν₀ ν).symm))

include hpk hdec henc in
open Classical in
/-- **A side accepts as the hybrid game behind the filter.** Against every adversary whose queries
are calls within `q` calls of each slot, the side `b` accepts as the hybrid game `0` (`b = true`)
or `card` of the slots (`b = false`) accepts the reduction of the adversary through
`ccamFilter`. -/
theorem accept_ccamSide (b : Bool) (q : ℕ)
    (B : OracleAdv (ccamRawIface (N := N) (F := F) d.r).Q
      (ccamRawIface (N := N) (F := F) d.r).A Bool)
    (hwf : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) (CCAMOrc.arity d.r)
      (Ix := CCAMOrc.Ix d.r)) (wfBudget fun _ => q)) :
    (ccamSide d hsr b q).game.accept B =
      (ccaHybGame S kg (if b then 0 else Fintype.card (N.Idx d.r))).accept
        ((ccamFilter d.r pkMsg decMsg).simRed B) := by
  let ν₀ : NameVal N := fun _ _ => Classical.arbitrary _
  have hπ : ccamAbs d.r ((ccamSpec d hsr b q).pkg (fun _ => 0)).initMem.cell = fun _ => none :=
    ccamAbs_eq fun j => ccamSpec_initMem_cell d hsr b q j
  have h := (ccamSpec d hsr b q).accept_repl_guard (fun _ => q) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => trivial) (ccaHybGame S kg (if b then 0 else Fintype.card (N.Idx d.r)))
    (fun t => (d.lens hsr).get ((ccamSpec d hsr b q).lens.set ν₀ t))
    (ccamSpec_keyDist d hsr b q ν₀)
    ((ccamIface (N := N) d.r pkMsg decMsg).rawDec SqExt.none) (cca2Read pkMsg decMsg)
    (ccamAbs d.r) (ccamGuard d.r) (ccamUpd d.r) (fun _ c => ccamAbs d.r c)
    (fun _ c => CcamCells d.r c)
    (fun _ => ⟨ccamCells_of fun j => ccamSpec_initMem_cell d hsr b q j, hπ⟩) ?_ ?_ ?_ B hwf
  · rw [hπ] at h
    exact h
  · intro k s o ix args hR hJ hlt
    have hc := (ccamSpec d hsr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ix⟩) args
    refine (condE_eval_iff d o ix _ _ args _ (fun j => by rw [hc]; exact hJ j)
      fun p => (ccamSpec d hsr b q).callMem_arg k s.2.st.1 _ args p).trans ?_
    simp only [ccamGuard, ccamArgs_argVals, decide_eq_true_iff]
  · intro k s o ix args hR hJ hpre
    obtain ⟨hlt, -, -, -, -, -, hcnd⟩ := hpre
    have hp := (ccamSpec_preU_iff d hsr b q k s o ix args _ hJ).1 ⟨trivial, hcnd⟩
    rw [ccamAbs_eq (ccamSpec_next_abs d hsr b q k s o ix args _ hlt hJ hp)]
    simp only [ccamUpd, ccamArgs_argVals]
  · intro ν s o ix args hR hJ hpre
    obtain ⟨hlt, -, -, -, -, -, hcnd⟩ := hpre
    have hp := (ccamSpec_preU_iff d hsr b q _ s o ix args _ hJ).1 ⟨trivial, hcnd⟩
    have n0 := ccamSpec_next_abs d hsr b q ((ccamSpec d hsr b q).lens.get ν) s o ix args _ hlt
      hJ hp
    refine ⟨?_, ccamCells_of n0⟩
    have hq : (ccamIface (N := N) d.r pkMsg decMsg).rawDec SqExt.none
        (⟨o, ix⟩, SlotSpec.argVals SqExt.none args) = CCAMOrc.query d.r o ix args :=
      GameIface.rawDec_query SqExt.none (ccamIface (N := N) d.r pkMsg decMsg) o ix args
    simp only [ccamAbs_eq n0, hq, ccamSpec_key d hsr b q ν₀ ν]
    exact ccaHybOracle_ccamPre d hsr S kg pkMsg decMsg hpk hdec henc b ν _ o ix args hp

include hpk hdec henc in
open Classical in
/-- **The advantage of the multi-challenge IND-CCA2 equivalence** at an adversary whose queries
are calls and that asks at most `q` queries is at most the sum over the slots of the IND-CCA
oracle advantages of `ccaHybRed` at its reduction through `ccamFilter`, when the key generation of
`S` is `kg` of a uniform seed. -/
theorem ccamEquiv_adv_le (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg) (q : ℕ)
    (B : OracleAdv (ccamRawIface (N := N) (F := F) d.r).Q
      (ccamRawIface (N := N) (F := F) d.r).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F))
      (CCAMOrc.arity d.r) (Ix := CCAMOrc.Ix d.r) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (ccamEquiv d hsr q).adv B ≤
      ∑ i ∈ Finset.range (Fintype.card (N.Idx d.r)),
        indccaOracleAdvantage S (ccaHybRed offNum Finset.univ.toList S
          ((ccamFilter d.r pkMsg decMsg).simRed B) i) := by
  have hB' : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) (CCAMOrc.arity d.r)
      (Ix := CCAMOrc.Ix d.r)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((ccamSide d hsr true q).game.accept B)
    ((ccamSide d hsr false q).game.accept B) ≤ _
  rw [accept_ccamSide d hsr S kg pkMsg decMsg hpk hdec henc true q B hB',
    accept_ccamSide d hsr S kg pkMsg decMsg hpk hdec henc false q B hB']
  exact advantage_ccaHybGame_le S kg hkg _

end Accept

/-! ## Deduction by values -/

namespace DTm

variable {I : GameIface N F} {A : ActSig} (S : EquivSide I)

/-- A term without oracle calls leaves the game state. -/
theorem post_of_calls_eq_zero (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A)
    (hd : d.calls = 0) : ∀ env s, d.post S ν h inp env s = s := by
  induction d with
  | call o ix args ih => simp [calls] at hd
  | ite c t e ihc iht ihe =>
    intro env s
    simp only [calls, Nat.add_eq_zero_iff, Nat.max_eq_zero_iff] at hd
    simp only [post, ihc hd.1, iht hd.2.1, ihe hd.2.2, ite_self]
  | _ =>
    simp_all [calls, post]

/-- A term without oracle calls has no precondition. -/
theorem pre_of_calls_eq_zero (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A)
    (hd : d.calls = 0) : ∀ env s, d.Pre S ν h inp env s := by
  induction d with
  | call o ix args ih => simp [calls] at hd
  | ite c t e ihc iht ihe =>
    intro env s
    simp only [calls, Nat.add_eq_zero_iff, Nat.max_eq_zero_iff] at hd
    refine ⟨ihc hd.1 env s, ?_⟩
    split
    · exact iht hd.2.1 env _
    · exact ihe hd.2.2 env _
  | _ =>
    simp_all [calls, Pre]

/-- State transformers that fix every state compose to the identity. -/
theorem postSeq_of_fixed {σ : Type} : ∀ (n : ℕ) (g : Fin n → σ → σ), (∀ j s, g j s = s) →
    ∀ s, postSeq n g s = s
  | 0, _, _, _ => rfl
  | n + 1, g, hg, s => by
    simp only [postSeq, hg 0 s]
    exact postSeq_of_fixed n _ (fun j => hg j.succ) s

/-- The game state after a call whose arguments make no call. -/
theorem post_call_of (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (o : I.Orc) (ix : I.Ix o)
    (args : Fin (I.arity o) → DTm I A) (hargs : ∀ j, (args j).calls = 0) (env : List (SqMsg F))
    (s : S.game.State) :
    (DTm.call o ix args).post S ν h inp env s =
      S.next (S.lens.get ν) s o ix fun j => (args j).val S ν h inp env := by
  simp only [post]
  rw [postSeq_of_fixed _ _ (fun j s => post_of_calls_eq_zero S ν h inp _ (hargs j) env s)]

/-- The precondition of a call whose arguments make no call. -/
theorem pre_call_of (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (o : I.Orc) (ix : I.Ix o)
    (args : Fin (I.arity o) → DTm I A) (hargs : ∀ j, (args j).calls = 0) (env : List (SqMsg F))
    (s : S.game.State) :
    (DTm.call o ix args).Pre S ν h inp env s ↔
      S.pre (S.lens.get ν) s o ix fun j => (args j).val S ν h inp env := by
  simp only [Pre]
  rw [postSeq_of_fixed _ _ (fun j s => post_of_calls_eq_zero S ν h inp _ (hargs j) env s)]
  exact ⟨fun hp => hp.2, fun hp => ⟨preSeq_of_forall _ _ _
    (fun j s => pre_of_calls_eq_zero S ν h inp _ (hargs j) env s) s, hp⟩⟩

end DTm

namespace SimProto

variable {I : GameIface N F} {A : ActSig} (S : EquivSide I)

/-- **The criterion by values.** `D` deduces `P` against the side `S` when, at every enabled
activation under the invariant, it meets the precondition and the values it computes are the
condition and the output of `P`. This is the criterion for a simulator whose terms on the side
equal the protocol's only in value, such as one that compares its input with a challenge before
a decryption. -/
theorem deduces_of_val (D : SimProto I A) (P : SqProto N F A)
    (Inv : NameVal N → SqHist F A → Prop) (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S)
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hval : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
      D.StepPre S ν h e ∧
        P.condVal ν e.act e.ix e.inp = ((D.cond e.act e.ix).val S ν h e.inp []).isTrue ∧
        ((histExec h && P.condVal ν e.act e.ix e.inp) = true →
          P.outVal ν e.act e.ix e.inp = (D.out e.act e.ix).val S ν h e.inp [])) :
    D.Deduces S P Inv := by
  refine ⟨hdep, hnames, hinit, hpres, fun ν h e hI hen => ?_⟩
  obtain ⟨hpre, hcv, hov⟩ := hval ν h e hI hen
  exact D.run_prog_of_val S P hdep ν h e hen hpre hcv hov

end SimProto

/-! ## The calls of a simulator against a side -/

/-- A property of the ciphertext and of all the messages holds at every argument of `decArgs`. -/
theorem decArgs_forall (r : N.Sym) {α : Type} (P : α → Prop) {x : α} {ml mr : N.Idx r → α}
    (hx : P x) (hl : ∀ j, P (ml j)) (hr : ∀ j, P (mr j))
    (p : Fin (1 + 2 * Fintype.card (N.Idx r))) : P (decArgs r x ml mr p) := by
  unfold decArgs
  split
  · exact hx
  · split
    · exact hl _
    · exact hr _

section Calls

variable {PK SK : Type} (d : CCAMSpot N F) (hsr : d.sk ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)
  {A : ActSig} (b : Bool) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)
  (env : List (SqMsg F))

/-- The value of a call of `pk`. -/
theorem val_call_pk :
    (DTm.call (I := ccamIface d.r pkMsg decMsg) (A := A) CCAMOrc.pk () Fin.elim0).val
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env =
      F.fn d.fpk (.name d.sk (ν d.sk d.isk)) := rfl

/-- A call of `pk` leaves the game state. -/
theorem post_call_pk (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) :
    (DTm.call (I := ccamIface d.r pkMsg decMsg) (A := A) CCAMOrc.pk () Fin.elim0).post
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env s = s := rfl

/-- A call of `pk` has no precondition. -/
theorem pre_call_pk (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) :
    (DTm.call (I := ccamIface d.r pkMsg decMsg) (A := A) CCAMOrc.pk () Fin.elim0).Pre
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env s :=
  (DTm.pre_call_of (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp CCAMOrc.pk ()
    Fin.elim0 (fun j => j.elim0) env s).2 trivial

/-- The value of a challenge at the slot `j`: the encryption of the message the side selects. -/
theorem val_call_chal (j : N.Idx d.r) (m₀ m₁ : DTm (ccamIface d.r pkMsg decMsg) A) :
    (DTm.call CCAMOrc.chal j ![m₀, m₁]).val
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env =
      F.hash d.henc
        (if b then m₀.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env
          else m₁.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env)
        (.pair (F.fn d.fpk (.name d.sk (ν d.sk d.isk))) (.name d.r (ν d.r j))) := by
  cases b <;> rfl

/-- A challenge whose messages make no call logs them at its slot. -/
theorem post_call_chal (j : N.Idx d.r) (m₀ m₁ : DTm (ccamIface d.r pkMsg decMsg) A)
    (h₀ : m₀.calls = 0) (h₁ : m₁.calls = 0) (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) :
    (DTm.call CCAMOrc.chal j ![m₀, m₁]).post
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env s =
      Function.update s j (some
        (m₀.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env,
          m₁.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env)) :=
  DTm.post_call_of (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp CCAMOrc.chal j
    ![m₀, m₁] (by intro p; fin_cases p <;> assumption) env s

/-- The precondition of a challenge whose messages make no call: the slot is free or logged
with the same messages. -/
theorem pre_call_chal (j : N.Idx d.r) (m₀ m₁ : DTm (ccamIface d.r pkMsg decMsg) A)
    (h₀ : m₀.calls = 0) (h₁ : m₁.calls = 0) (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) :
    (DTm.call CCAMOrc.chal j ![m₀, m₁]).Pre
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env s ↔
      s j = none ∨ s j = some
        (m₀.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env,
          m₁.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env) :=
  DTm.pre_call_of (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp CCAMOrc.chal j
    ![m₀, m₁] (by intro p; fin_cases p <;> assumption) env s

open Classical in
/-- The value of a decryption whose ciphertext differs from the encryption at every flagged slot
is the decryption of the ciphertext. -/
theorem val_call_dec (L : N.Idx d.r → Bool) (x : DTm (ccamIface d.r pkMsg decMsg) A)
    (ml mr : N.Idx d.r → DTm (ccamIface d.r pkMsg decMsg) A)
    (hne : ∀ j, L j = true →
      x.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env ≠
        F.hash d.henc
          (if b then (ml j).val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env
            else (mr j).val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env)
          (.pair (F.fn d.fpk (.name d.sk (ν d.sk d.isk))) (.name d.r (ν d.r j)))) :
    (DTm.call CCAMOrc.dec L (decArgs d.r x ml mr)).val
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env =
      F.hash d.hdec (x.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env)
        (.name d.sk (ν d.sk d.isk)) := by
  change (d.decFold b L Finset.univ.toList).eval ν .empty _ = _
  rw [d.eval_decFold, ite_eq_right]
  · simp only [decArgs_decX]
  · rintro ⟨j, -, hL, hx⟩
    refine hne j hL ?_
    simp only [decArgs_decX] at hx
    rw [hx]
    cases b <;> simp [CCAMSpot.encV, STm.eval]

/-- A decryption whose arguments make no call leaves the game state. -/
theorem post_call_dec (L : N.Idx d.r → Bool) (x : DTm (ccamIface d.r pkMsg decMsg) A)
    (ml mr : N.Idx d.r → DTm (ccamIface d.r pkMsg decMsg) A) (hx : x.calls = 0)
    (hl : ∀ j, (ml j).calls = 0) (hr : ∀ j, (mr j).calls = 0)
    (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) :
    (DTm.call CCAMOrc.dec L (decArgs d.r x ml mr)).post
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env s = s :=
  DTm.post_call_of (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp CCAMOrc.dec L
    (decArgs d.r x ml mr) (decArgs_forall d.r (fun t => DTm.calls t = 0) hx hl hr) env s

/-- The precondition of a decryption whose arguments make no call: the flags mark the logged
slots, whose messages are the arguments. -/
theorem pre_call_dec (L : N.Idx d.r → Bool) (x : DTm (ccamIface d.r pkMsg decMsg) A)
    (ml mr : N.Idx d.r → DTm (ccamIface d.r pkMsg decMsg) A) (hx : x.calls = 0)
    (hl : ∀ j, (ml j).calls = 0) (hr : ∀ j, (mr j).calls = 0)
    (s : N.Idx d.r → Option (SqMsg F × SqMsg F)) :
    (DTm.call CCAMOrc.dec L (decArgs d.r x ml mr)).Pre
      (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env s ↔
      ∀ j, s j = if L j then some
        ((ml j).val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env,
          (mr j).val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env)
        else none := by
  refine (DTm.pre_call_of (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp
    CCAMOrc.dec L (decArgs d.r x ml mr) (decArgs_forall d.r (fun t => DTm.calls t = 0) hx hl hr) env
    s).trans ?_
  change (∀ j, s j = if L j then some (_, _) else none) ↔ _
  simp only [decArgs_decL, decArgs_decR]

/-- A simulator term whose only oracle calls are calls of the public key. -/
def DTm.OnlyPk {r : N.Sym} {PK : Type} {pkMsg : PK → SqMsg F}
    {decMsg : Option (SqMsg F) → SqMsg F} : DTm (ccamIface r pkMsg decMsg) A → Prop
  | .fn _ t => t.OnlyPk
  | .hash _ t k => t.OnlyPk ∧ k.OnlyPk
  | .pair t u => t.OnlyPk ∧ u.OnlyPk
  | .fst t => t.OnlyPk
  | .snd t => t.OnlyPk
  | .eq t u => t.OnlyPk ∧ u.OnlyPk
  | .ite c t e => c.OnlyPk ∧ t.OnlyPk ∧ e.OnlyPk
  | .call o _ _ => o = CCAMOrc.pk
  | .letv t u => t.OnlyPk ∧ u.OnlyPk
  | _ => True

/-- A term whose only calls are calls of the public key leaves the game state. -/
theorem post_of_onlyPk (t : DTm (ccamIface d.r pkMsg decMsg) A) (ht : t.OnlyPk) :
    ∀ env' (s : N.Idx d.r → Option (SqMsg F × SqMsg F)),
      t.post (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env' s = s := by
  induction t with
  | call o ix args ih =>
    intro env' s
    cases o with
    | pk => rfl
    | dec => simp [DTm.OnlyPk] at ht
    | chal => simp [DTm.OnlyPk] at ht
  | ite c t e ihc iht ihe =>
    intro env' s
    simp only [DTm.OnlyPk] at ht
    simp only [DTm.post, ihc ht.1, iht ht.2.1, ihe ht.2.2, ite_self]
  | _ =>
    simp_all [DTm.OnlyPk, DTm.post]

/-- A term whose only calls are calls of the public key has no precondition. -/
theorem pre_of_onlyPk (t : DTm (ccamIface d.r pkMsg decMsg) A) (ht : t.OnlyPk) :
    ∀ env' (s : N.Idx d.r → Option (SqMsg F × SqMsg F)),
      t.Pre (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env' s := by
  induction t with
  | call o ix args ih =>
    intro env' s
    cases o with
    | pk => exact ⟨trivial, trivial⟩
    | dec => simp [DTm.OnlyPk] at ht
    | chal => simp [DTm.OnlyPk] at ht
  | ite c t e ihc iht ihe =>
    intro env' s
    simp only [DTm.OnlyPk] at ht
    refine ⟨ihc ht.1 env' s, ?_⟩
    split
    · exact iht ht.2.1 env' _
    · exact ihe ht.2.2 env' _
  | _ =>
    simp_all [DTm.OnlyPk, DTm.Pre]

end Calls

/-! ## From the typed side to the raw side -/

/-- **Preconditions in order through an abstraction.** If each step of the concrete sequence,
from a state of the invariant `Cs` whose counter plus the step's cost is at most `B`, meets `q`
where the abstract step meets `p`, keeps `Cs` and commutes with the abstraction `α`, then the
concrete sequence meets its preconditions, keeps `Cs` and commutes with `α`. -/
theorem DTm.preSeq_sim {σ τ : Type} (α : σ → τ) (Cs : σ → Prop) (μ : σ → ℕ) (B : ℕ) :
    ∀ (n : ℕ) (p : Fin n → τ → Prop) (q : Fin n → σ → Prop) (g : Fin n → τ → τ)
      (g' : Fin n → σ → σ) (c : Fin n → ℕ), (∀ j s, μ (g' j s) ≤ μ s + c j) →
      (∀ j s, Cs s → μ s + c j ≤ B → p j (α s) →
        q j s ∧ Cs (g' j s) ∧ α (g' j s) = g j (α s)) →
      ∀ s, Cs s → μ s + ∑ j, c j ≤ B → preSeq n p g (α s) →
        preSeq n q g' s ∧ Cs (postSeq n g' s) ∧ α (postSeq n g' s) = postSeq n g (α s)
  | 0, _, _, _, _, _, _, _, _, hC, _, _ => ⟨trivial, hC, rfl⟩
  | n + 1, p, q, g, g', c, hg, hpq, s, hC, hB, hp => by
    rw [Fin.sum_univ_succ] at hB
    obtain ⟨h0, hC0, hα0⟩ := hpq 0 s hC (by omega) hp.1
    have hg0 := hg 0 s
    have hp1 : preSeq n (fun j => p j.succ) (fun j => g j.succ) (α (g' 0 s)) := by
      rw [hα0]
      exact hp.2
    obtain ⟨h1, hC1, hα1⟩ := preSeq_sim α Cs μ B n (fun j => p j.succ) (fun j => q j.succ)
      (fun j => g j.succ) (fun j => g' j.succ) (fun j => c j.succ) (fun j => hg j.succ)
      (fun j => hpq j.succ) (g' 0 s) hC0 (by omega) hp1
    refine ⟨⟨h0, h1⟩, hC1, ?_⟩
    simp only [postSeq]
    rw [hα1, hα0]

section Transfer

open CatCrypt.GameLang

variable {PK SK : Type} (d : CCAMSpot N F) (hsr : d.sk ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)
  {A : ActSig} (b : Bool) (q : ℕ) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)

/-- **The raw form of a term has its values.** The value of the raw form of a term against
`ccamSide` is its value against the typed side `ccamTypedSide`. -/
theorem val_toRaw_ccam (t : DTm (ccamIface d.r pkMsg decMsg) A) :
    ∀ env, (t.toRaw SqExt.none).val (ccamSide d hsr b q) ν h inp env =
      t.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env := by
  induction t <;> intro env <;> simp_all [DTm.toRaw, DTm.val]
  rfl

/-- **The raw form of a term simulates the term.** From a raw state whose cells hold the logs
of its slots and whose counter plus the calls of the term is at most `q`, the raw form of a term
whose typed precondition holds at the logs meets the user precondition `SlotSpec.preU` of
`ccamSpec`, and leaves cells that hold the typed game state after the term. -/
theorem pre_toRaw_ccam (t : DTm (ccamIface d.r pkMsg decMsg) A) :
    ∀ env (s : (ccamSide d hsr b q).game.State),
      CcamCells d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s) →
      (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0) s + t.calls ≤ q →
      t.Pre (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env
        (ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s)) →
      (t.toRaw SqExt.none).PreP (ccamSide d hsr b q)
          ((ccamSpec d hsr b q).preU (fun _ => q) (fun _ => 0)) ν h inp env s ∧
        CcamCells d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
          ((t.toRaw SqExt.none).post (ccamSide d hsr b q) ν h inp env s)) ∧
        ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
          ((t.toRaw SqExt.none).post (ccamSide d hsr b q) ν h inp env s)) =
          t.post (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp env
            (ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s)) := by
  have hμ : ∀ (s : (ccamSide d hsr b q).game.State) o ix args,
      (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
        ((ccamSide d hsr b q).next ((ccamSide d hsr b q).lens.get ν) s o ix args) ≤
        (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0) s + 1 :=
    fun s o ix args => (ccamSpec d hsr b q).cntSum_next_le _ _ _ s o ix args
  have hle : ∀ (t : DTm (ccamIface d.r pkMsg decMsg) A) env s,
      (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
          ((t.toRaw SqExt.none).post (ccamSide d hsr b q) ν h inp env s) ≤
        (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0) s + t.calls := fun t env s => by
    have := DTm.post_le (ccamSide d hsr b q) ν h inp _ hμ (t.toRaw SqExt.none) env s
    rwa [DTm.calls_toRaw] at this
  have hval := val_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q ν h inp
  induction t with
  | call o ix args ih =>
    intro env s hC hB hP
    simp only [DTm.toRaw, DTm.PreP, DTm.post, DTm.Pre, DTm.calls, hval] at hB hP ⊢
    obtain ⟨hseq, hCs, hαs⟩ := DTm.preSeq_sim
      (fun s => ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s))
      (fun s => CcamCells d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0) s))
      ((ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)) q _ _ _ _ _
      (fun j => (args j).calls) (fun j s => hle (args j) env s)
      (fun j s hC hB hp => ih j env s hC hB hp) s hC (by grind) hP.1
    have hs1 : (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0) (DTm.postSeq _
        (fun j => (DTm.toRaw SqExt.none (args j)).post (ccamSide d hsr b q) ν h inp env) s) ≤
        (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0) s +
          ∑ j : Fin (CCAMOrc.arity d.r o), (args j).calls :=
      DTm.postSeq_le ((ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)) _ _
        (fun j => (args j).calls) (fun j s => hle (args j) env s) s
    have hpre1 := hP.2
    rw [← hαs] at hpre1
    have hU := (ccamSpec_preU_iff d hsr b q ((ccamSpec d hsr b q).lens.get ν) _ o ix _ _
      hCs).2 hpre1
    have hlt := lt_of_le_of_lt ((ccamSpec d hsr b q).cnt_le_cntSum (fun _ => q) (fun _ => 0)
      (DTm.postSeq _
        (fun j => (DTm.toRaw SqExt.none (args j)).post (ccamSide d hsr b q) ν h inp env) s)
      ⟨o, ix⟩) (show _ < q by omega)
    have n0 := ccamSpec_next_abs d hsr b q ((ccamSpec d hsr b q).lens.get ν) _ o ix _ _ hlt hCs
      hpre1
    exact ⟨⟨hseq, hU⟩, ccamCells_of n0, (ccamAbs_eq n0).trans (by rw [hαs])⟩
  | ite c t e ihc iht ihe =>
    intro env s hC hB hP
    simp only [DTm.toRaw, DTm.PreP, DTm.post, DTm.Pre, DTm.calls, hval] at hB hP ⊢
    have hc := hle c env s
    obtain ⟨p1, c1, a1⟩ := ihc env s hC (by omega) hP.1
    by_cases hv : (c.val (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h inp
      env).isTrue = true
    · simp only [hv, ↓reduceIte] at hP ⊢
      have hP2 := hP.2
      rw [← a1] at hP2
      obtain ⟨p2, c2, a2⟩ := iht env _ c1 (by omega) hP2
      exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1)⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hP ⊢
      have hP2 := hP.2
      rw [← a1] at hP2
      obtain ⟨p2, c2, a2⟩ := ihe env _ c1 (by omega) hP2
      exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1)⟩
  | letv t u iht ihu =>
    intro env s hC hB hP
    simp only [DTm.toRaw, DTm.PreP, DTm.post, DTm.Pre, DTm.calls, hval] at hB hP ⊢
    have ht := hle t env s
    obtain ⟨p1, c1, a1⟩ := iht env s hC (by omega) hP.1
    have hP2 := hP.2
    rw [← a1] at hP2
    obtain ⟨p2, c2, a2⟩ := ihu _ _ c1 (by omega) hP2
    exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1)⟩
  | hash g t u iht ihu =>
    intro env s hC hB hP
    simp only [DTm.toRaw, DTm.PreP, DTm.post, DTm.Pre, DTm.calls] at hB hP ⊢
    have ht := hle t env s
    obtain ⟨p1, c1, a1⟩ := iht env s hC (by omega) hP.1
    have hP2 := hP.2
    rw [← a1] at hP2
    obtain ⟨p2, c2, a2⟩ := ihu env _ c1 (by omega) hP2
    exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1)⟩
  | pair t u iht ihu =>
    intro env s hC hB hP
    simp only [DTm.toRaw, DTm.PreP, DTm.post, DTm.Pre, DTm.calls] at hB hP ⊢
    have ht := hle t env s
    obtain ⟨p1, c1, a1⟩ := iht env s hC (by omega) hP.1
    have hP2 := hP.2
    rw [← a1] at hP2
    obtain ⟨p2, c2, a2⟩ := ihu env _ c1 (by omega) hP2
    exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1)⟩
  | eq t u iht ihu =>
    intro env s hC hB hP
    simp only [DTm.toRaw, DTm.PreP, DTm.post, DTm.Pre, DTm.calls] at hB hP ⊢
    have ht := hle t env s
    obtain ⟨p1, c1, a1⟩ := iht env s hC (by omega) hP.1
    have hP2 := hP.2
    rw [← a1] at hP2
    obtain ⟨p2, c2, a2⟩ := ihu env _ c1 (by omega) hP2
    exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1)⟩
  | fn f t ih => intro env s hC hB hP; exact ih env s hC hB hP
  | fst t ih => intro env s hC hB hP; exact ih env s hC hB hP
  | snd t ih => intro env s hC hB hP; exact ih env s hC hB hP
  | _ => intro env s hC _ _; exact ⟨trivial, hC, rfl⟩

/-- **One activation of the raw form simulates the activation.** From a replayed raw state whose
cells hold the typed replayed state and whose counter plus the calls of the instance is at most
`q`, an activation whose typed precondition holds meets the user precondition of `ccamSpec`, and
its raw step leaves cells that hold the typed step, with the counter raised by at most the calls
of the instance. -/
theorem stepPost_toRaw_ccam (D : SimProto (ccamIface d.r pkMsg decMsg) A) (e : SqEv F A)
    (hC : CcamCells d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
      ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h)))
    (hB : (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
      ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h) + D.instCalls ⟨e.act, e.ix⟩ ≤ q)
    (habs : ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
      ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h)) =
      D.replay (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h)
    (hpre : D.StepPre (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e) :
    (D.toRaw SqExt.none).StepPreP (ccamSide d hsr b q)
        ((ccamSpec d hsr b q).preU (fun _ => q) (fun _ => 0)) ν h e ∧
      CcamCells d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).stepPost (ccamSide d hsr b q) ν h e
          ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h))) ∧
      ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).stepPost (ccamSide d hsr b q) ν h e
          ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h))) =
        D.stepPost (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e
          (D.replay (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h) ∧
      (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).stepPost (ccamSide d hsr b q) ν h e
          ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h)) ≤
        (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
          ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h) + D.instCalls ⟨e.act, e.ix⟩ := by
  have hμ : ∀ (s : (ccamSide d hsr b q).game.State) o ix args,
      (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
        ((ccamSide d hsr b q).next ((ccamSide d hsr b q).lens.get ν) s o ix args) ≤
        (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0) s + 1 :=
    fun s o ix args => (ccamSpec d hsr b q).cntSum_next_le _ _ _ s o ix args
  have hval := val_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q ν h e.inp
  simp only [SimProto.instCalls] at hB
  obtain ⟨hpc, hpo⟩ := hpre
  rw [← habs] at hpc hpo
  obtain ⟨p1, c1, a1⟩ := pre_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q ν h e.inp
    (D.cond e.act e.ix) [] _ hC (by omega) hpc
  have hl1 := DTm.post_le (ccamSide d hsr b q) ν h e.inp _ hμ
    ((D.cond e.act e.ix).toRaw SqExt.none) [] ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h)
  rw [DTm.calls_toRaw] at hl1
  have hcr : (D.toRaw SqExt.none).cond e.act e.ix = (D.cond e.act e.ix).toRaw SqExt.none := rfl
  have hor : (D.toRaw SqExt.none).out e.act e.ix = (D.out e.act e.ix).toRaw SqExt.none := rfl
  simp only [SimProto.StepPreP, SimProto.stepPost, hcr, hor, SimProto.instCalls, hval, ← habs]
  by_cases hx : (histExec h && ((D.cond e.act e.ix).val
    (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e.inp []).isTrue) = true
  · have hpo' := hpo hx
    rw [← a1] at hpo'
    obtain ⟨p2, c2, a2⟩ := pre_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q ν h e.inp
      (D.out e.act e.ix) [] _ c1 (by omega) hpo'
    have hl2 := DTm.post_le (ccamSide d hsr b q) ν h e.inp _ hμ
      ((D.out e.act e.ix).toRaw SqExt.none) []
      (((D.cond e.act e.ix).toRaw SqExt.none).post (ccamSide d hsr b q) ν h e.inp []
        ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h))
    rw [DTm.calls_toRaw] at hl2
    simp only [hx, ↓reduceIte, forall_const]
    exact ⟨⟨p1, p2⟩, c2, a2.trans (congrArg _ a1), by omega⟩
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff]
    exact ⟨⟨p1, trivial⟩, c1, a1, by omega⟩

/-- **The deduction criterion through the typed side.** A simulator over `ccamIface` whose budget
is at most `q` deduces `P` in its raw form against the side `ccamSide b q` when its raw form
samples no name the side owns, `Inv` holds initially and is kept by the steps of `P`, and every
enabled activation under `Inv` meets the typed precondition against `ccamTypedSide b` and computes
the condition and the output of `P` as values there. The invariant of the deduction is
`SimProto.budgetInv` of `SimProto.deduces_of_val_budget`, over `Inv`, the logs held by the cells
of the raw replayed state, which are the typed replayed state, and the counter bound. -/
theorem SimProto.ccam_deduces (D : SimProto (ccamIface d.r pkMsg decMsg) A) (P : SqProto N F A)
    (hq : D.budget ≤ q) (Inv : NameVal N → SqHist F A → Prop) (hdep : D.dep = P.dep)
    (hnames : ∀ a i, ((D.cond a i).toRaw SqExt.none).SimNames (ccamSide d hsr b q) ∧
      ((D.out a i).toRaw SqExt.none).SimNames (ccamSide d hsr b q))
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hval : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
      D.StepPre (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e ∧
        P.condVal ν e.act e.ix e.inp = ((D.cond e.act e.ix).val
          (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e.inp []).isTrue ∧
        ((histExec h && P.condVal ν e.act e.ix e.inp) = true →
          P.outVal ν e.act e.ix e.inp = (D.out e.act e.ix).val
            (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e.inp [])) :
    ∃ Inv', (D.toRaw SqExt.none).Deduces (ccamSide d hsr b q) P Inv' := by
  let Inv2 : NameVal N → SqHist F A → Prop := fun ν h =>
    Inv ν h ∧ CcamCells d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h)) ∧
      ccamAbs d.r ((ccamSpec d hsr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h)) =
        D.replay (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h ∧
      (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h) + histPot D.instCalls h ≤
        D.budget
  refine ⟨_, SimProto.deduces_of_val_budget (ccamSpec d hsr b q) (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (D.toRaw SqExt.none) P Inv2
    (fun _ => (SimProto.budget_toRaw _ _).trans_le hq) hdep hnames ?_ ?_ ?_⟩
  · intro ν
    refine ⟨hinit ν, ccamCells_of fun j => ccamSpec_initMem_cell d hsr b q j,
      ccamAbs_eq fun j => ccamSpec_initMem_cell d hsr b q j, ?_⟩
    have h0 : (ccamSpec d hsr b q).cntSum (fun _ => q) (fun _ => 0)
        ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν []) = 0 :=
      (ccamSpec d hsr b q).cntSum_init (fun _ => q) (fun _ => 0)
    rw [h0, histPot_nil]
    simp [SimProto.budget]
  · intro ν h e hI
    by_cases hen : P.Enabled h e.act e.ix
    · obtain ⟨hpre, -, -⟩ := hval ν h e hI.1 hen
      have hle := le_histPot D.instCalls h ⟨e.act, e.ix⟩ hen.1
      obtain ⟨-, c2, a2, hcnt⟩ := stepPost_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q
        ν h D e hI.2.1 (by have := hI.2.2.2; omega) hI.2.2.1 hpre
      have hstepK : (P.stepK ν h e).1 =
          ⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
            if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
            else .empty⟩ :: h := by
        simp only [SqProto.stepK, hen, ↓reduceIte]
      have hrep : (D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν (P.stepK ν h e).1 =
          (D.toRaw SqExt.none).stepPost (ccamSide d hsr b q) ν h e
            ((D.toRaw SqExt.none).replay (ccamSide d hsr b q) ν h) := by
        rw [hstepK]
        rfl
      have hrepY : D.replay (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν
          (P.stepK ν h e).1 =
          D.stepPost (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h e
            (D.replay (ccamTypedSide d hsr S kg pkMsg decMsg hpk hdec henc b) ν h) := by
        rw [hstepK]
        rfl
      have hx : histPot D.instCalls (P.stepK ν h e).1 + D.instCalls ⟨e.act, e.ix⟩ =
          histPot D.instCalls h := by
        rw [hstepK]
        exact histPot_cons D.instCalls _ h hen.1
      refine ⟨hpres ν h e hI.1, ?_, ?_, ?_⟩
      · rw [hrep]
        exact c2
      · rw [hrep, hrepY]
        exact a2
      · rw [hrep]
        have := hI.2.2.2
        omega
    · have hh : (P.stepK ν h e).1 = h := by
        simp only [SqProto.stepK, hen, ↓reduceIte]
      rw [hh]
      exact hI
  · intro ν h e hB hen
    obtain ⟨hpre, hcv, hov⟩ := hval ν h e hB.1.1 hen
    have hle := le_histPot D.instCalls h ⟨e.act, e.ix⟩ hen.1
    obtain ⟨hsp, -, -, -⟩ := stepPost_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q
      ν h D e hB.1.2.1 (by have := hB.1.2.2.2; omega) hB.1.2.2.1 hpre
    refine ⟨hsp, ?_, fun hx => ?_⟩
    · rw [hcv]
      exact congrArg Msg.isTrue
        (val_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q ν h e.inp _ []).symm
    · rw [hov hx]
      exact (val_toRaw_ccam d hsr S kg pkMsg decMsg hpk hdec henc b q ν h e.inp _ []).symm

end Transfer

/-! ## Running time of the reduction -/

section Timed

open OracleAdv.Timed

derive_timed ccaHybRedRun

derive_timed ccaHybRed

/-- The time of the run of the reduction at the slot-list factor `W`, the constant `K` of a step,
the bound `X` of the cost of reading the log and the time `n` of the adversary. -/
def ccaHybBnd (W K X n : ℕ) : ℕ := W * (X + 3 * n + K) * n + 1

/-- The arithmetic of one node of the reduction: a node of step cost `E` and step cost `cb` of
the adversary before a remainder of time `n'`, whose log bound grows to `X'`. -/
theorem ccaHybBnd_step {W K X X' n n' cb E : ℕ} (hE : E ≤ W * (X + 3 * n + K))
    (hP : X' + 3 * n' ≤ X + 3 * n) (hn : n' + 1 + cb ≤ n) (hW : 1 ≤ W * (X + 3 * n + K)) :
    ccaHybBnd W K X' n' + E + cb ≤ ccaHybBnd W K X n := by
  unfold ccaHybBnd
  have h1 : W * (X' + 3 * n' + K) * n' ≤ W * (X + 3 * n + K) * n' := by gcongr
  have h2 : W * (X + 3 * n + K) * (n' + 1 + cb) ≤ W * (X + 3 * n + K) * n := by gcongr
  nlinarith

/-- The cost of `ccaHybSeen` on the list `l`: at most `length l + 1` steps, each reading the log,
the numbering, the coins and one encryption. -/
theorem ccaHybSeen.timedCost_le {J R PK SK M C : Type} [DecidableEq C] (num numCost : J → ℕ)
    (S : Scheme PK SK M C R) (i : ℕ) (pk : PK) (ρ : J → R) (ρCost : J → ℕ)
    (s : J → Option (M × M)) (sCost : J → ℕ) (c : C) (encCost : PK → M → R → ℕ) {Nc Rc Ec X : ℕ}
    (hN : ∀ j, numCost j ≤ Nc) (hR : ∀ j, ρCost j ≤ Rc) (hE : ∀ p m r, encCost p m r ≤ Ec)
    (hX : ∀ j, sCost j ≤ X) (l : List J) :
    ccaHybSeen.timedCost num numCost S i pk ρ ρCost s sCost c l encCost ≤
      (l.length + 1) * (X + (2 * Nc + Rc + Ec + 20)) := by
  induction l with
  | nil =>
    rw [ccaHybSeen.timedCost.eq_1]
    simp only [List.length_nil]
    omega
  | cons j l ih =>
    rw [ccaHybSeen.timedCost.eq_2, List.length_cons, Nat.add_mul (l.length + 1) 1]
    have h1 := hX j
    have h2 := hN j
    have h3 := hR j
    split
    · rename_i m _
      have h4 := hE pk (hybSel num i j m) (ρ j)
      split <;> omega
    · omega

/-- **Time of the run of the reduction.** If the costed adversary `Bt` takes time `n`, the
numbering, the coins and the encryption cost at most `Nc`, `Rc`, `Ec`, and reading the log costs
at most `X`, the run takes time at most
`ccaHybBnd (length slots + 2) (2 Nc + Rc + Ec + 20) X n`: a step per node of the adversary, of
the cost of a scan of the slots, and a cost of reading the log that grows by three units per
node. -/
theorem ccaHybRedRun.timeBound_timed {J R PK SK M C : Type} [DecidableEq J] [DecidableEq M]
    [DecidableEq C] (num numCost : J → ℕ) (slots : List J) (S : Scheme PK SK M C R) (i : ℕ)
    (pk : PK) (ρ : J → R) (ρCost : J → ℕ) (encCost : PK → M → R → ℕ) {Nc Rc Ec : ℕ}
    (hN : ∀ j, numCost j ≤ Nc) (hR : ∀ j, ρCost j ≤ Rc) (hE : ∀ p m r, encCost p m r ≤ Ec) :
    ∀ (Bt : OracleAdv.Timed (CCAMQuery J M C) (INDCCAAns PK M C) Bool)
      (x : J → Option (M × M)) (xCost : J → ℕ) (a : INDCCAAns PK M C) {X n : ℕ},
      (∀ j, xCost j ≤ X) → Bt.TimeBound n →
      StepTimeBound (ccaHybRedRun.timed num numCost slots S i pk ρ ρCost x xCost a Bt encCost)
        (ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X n) := by
  intro Bt
  have hbase : ∀ {X n : ℕ}, 2 * (X + (2 * Nc + Rc + Ec + 20)) + 3 * n ≤
      (slots.length + 2) * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) := by
    intro X n
    have : 2 * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) ≤
        (slots.length + 2) * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  induction Bt with
  | ret a' =>
    intro x xCost a X n _ _
    rw [ccaHybRedRun.timed.eq_1]
    refine ⟨?_, trivial⟩
    simp only [ccaHybBnd]
    omega
  | rand p c k ih =>
    intro x xCost a X n hX hT
    rw [ccaHybRedRun.timed.eq_1]
    dsimp only
    obtain ⟨h1, h2⟩ := hT
    have hZ := hbase (X := X) (n := n)
    have hk : ∀ b, ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X (n - 1 - c b) + 4 + c b ≤
        ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X n := fun b =>
      ccaHybBnd_step (by omega) (by omega) (by have := (h2 b).1; omega) (by omega)
    have hpos : ∀ X' n', 1 ≤ ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X' n' :=
      fun _ _ => Nat.le_add_left _ _
    obtain ⟨b₀⟩ := p.support_nonempty
    have hB := hk b₀
    have hB' := hpos X (n - 1 - c b₀)
    refine ⟨by omega, (timeBound_rand_iff _ _ _ _).2 ⟨by omega, fun b => ?_⟩⟩
    have hs := ih b x xCost a hX (h2 b).2
    have := hk b
    exact (stepTimeBound_delay (c := 2 + c b) hs).mono (by omega)
  | query d c k ih =>
    intro x xCost a X n hX hT
    rw [ccaHybRedRun.timed.eq_1]
    dsimp only
    obtain ⟨h1, h2⟩ := hT
    have hZ := hbase (X := X) (n := n)
    have hnc : ∀ y, n - 1 - c y + 1 + c y ≤ n := fun y => by have := (h2 y).1; omega
    have hB : ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X n =
        (slots.length + 2) * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) * n + 1 := rfl
    have hZn : (slots.length + 2) * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) ≤
        (slots.length + 2) * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) * n :=
      Nat.le_mul_of_pos_right _ h1
    cases d with
    | pk =>
      have hs := ih (.pk pk) x xCost a hX (h2 _).2
      have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20) (E := 4)
        (X := X) (X' := X) (by omega) (by omega) (hnc (.pk pk)) (by omega)
      exact (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + c (.pk pk)) hs)).mono
        (by omega)
    | dec c₁ =>
      have hsee := ccaHybSeen.timedCost_le num numCost S i pk ρ ρCost x xCost c₁ encCost hN hR hE
        hX slots
      have hsd : (slots.length + 1) * (X + (2 * Nc + Rc + Ec + 20)) +
          (X + (2 * Nc + Rc + Ec + 20)) ≤
          (slots.length + 2) * (X + 3 * n + (2 * Nc + Rc + Ec + 20)) := by
        calc _ = (slots.length + 2) * (X + (2 * Nc + Rc + Ec + 20)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      dsimp only
      split
      · have hs := ih .refused x xCost a hX (h2 _).2
        have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20)
          (E := 6 + ccaHybSeen.timedCost num numCost S i pk ρ ρCost x xCost c₁ slots encCost)
          (X := X) (X' := X) (by omega) (by omega) (hnc .refused) (by omega)
        exact (stepTimeBound_delay (c := 2) (stepTimeBound_delay
          (c := 2 + ccaHybSeen.timedCost num numCost S i pk ρ ρCost x xCost c₁ slots encCost)
          (stepTimeBound_delay (c := 2 + c .refused) hs))).mono (by omega)
      · refine (stepTimeBound_delay (c := 2) (stepTimeBound_delay
          (c := 2 + ccaHybSeen.timedCost num numCost S i pk ρ ρCost x xCost c₁ slots encCost)
          (n := ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X n - 2 -
            (2 + ccaHybSeen.timedCost num numCost S i pk ρ ρCost x xCost c₁ slots encCost))
          ⟨by omega, (timeBound_query_iff _ _ _ _).2 ⟨by omega, fun r => ?_⟩⟩)).mono (by omega)
        have hs := ih r x xCost a hX (h2 r).2
        have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20)
          (E := 7 + ccaHybSeen.timedCost num numCost S i pk ρ ρCost x xCost c₁ slots encCost)
          (X := X) (X' := X) (by omega) (by omega) (hnc r) (by omega)
        exact (stepTimeBound_delay (c := 2 + c r) hs).mono (by omega)
    | chal j m₀ m₁ =>
      have hxj := hX j
      have hnj := hN j
      have hrj := hR j
      have henc := hE pk (hybSel num i j (m₀, m₁)) (ρ j)
      have hX' : ∀ a', (2 + if _ : a' = j then 0 else 1 + xCost a') ≤ X + 3 := by
        intro a'
        have := hX a'
        split <;> omega
      dsimp only
      split
      · split
        · refine (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + xCost j)
            (stepTimeBound_delay (c := 2 + numCost j)
            (n := ccaHybBnd (slots.length + 2) (2 * Nc + Rc + Ec + 20) X n - 2 - (2 + xCost j) -
              (2 + numCost j))
            ⟨by omega, (timeBound_query_iff _ _ _ _).2 ⟨by omega, fun r => ?_⟩⟩))).mono (by omega)
          have hs := ih r (Function.update x j (some (m₀, m₁))) _ r hX' (h2 r).2
          have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20)
            (E := 9 + X + Nc) (X := X) (X' := X + 3) (by omega)
            (by have := (h2 r).1; omega) (hnc r) (by omega)
          exact (stepTimeBound_delay (c := 2 + c r) hs).mono (by omega)
        · have hs := ih (.chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j)))
            (Function.update x j (some (m₀, m₁))) _ a hX' (h2 _).2
          have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20)
            (E := 13 + X + 2 * Nc + Ec + Rc) (X := X) (X' := X + 3) (by omega)
            (by have := (h2 (.chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j)))).1; omega)
            (hnc (.chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j)))) (by omega)
          exact (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + xCost j)
            (stepTimeBound_delay (c := 2 + numCost j) (stepTimeBound_delay hs)))).mono
            (by omega)
      · split
        · have hite : (if num j = i then 0 else
              1 + (encCost pk (hybSel num i j (m₀, m₁)) (ρ j) + (3 + numCost j + (1 + ρCost j)))) ≤
              1 + (Ec + (3 + Nc + (1 + Rc))) := by
            split <;> omega
          have hs := ih (if num j = i then a else
            .chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j))) x xCost a hX (h2 _).2
          have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20)
            (E := 16 + 2 * X + 2 * Nc + Ec + Rc) (X := X) (X' := X) (by omega) (by omega)
            (hnc (if num j = i then a else .chal (S.enc pk (hybSel num i j (m₀, m₁)) (ρ j))))
            (by omega)
          exact (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + xCost j)
            (stepTimeBound_delay (c := 2 + xCost j) (stepTimeBound_delay hs)))).mono (by omega)
        · have hs := ih .refused x xCost a hX (h2 _).2
          have hk := ccaHybBnd_step (W := slots.length + 2) (K := 2 * Nc + Rc + Ec + 20)
            (E := 8 + 2 * X) (X := X) (X' := X) (by omega) (by omega) (hnc .refused) (by omega)
          exact (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + xCost j)
            (stepTimeBound_delay (c := 2 + xCost j)
              (stepTimeBound_delay (c := 2 + c .refused) hs)))).mono (by omega)

/-- **Time of the reduction of the hybrid step.** If the costed adversary `Bt` takes time `n` and
the numbering and the encryption cost at most `Nc` and `Ec`, the costed reduction takes time at
most `ccaHybBnd (length slots + 2) (2 Nc + Ec + 20) 0 n + 5`. -/
theorem ccaHybRed.timeBound_timed {J R PK SK M C : Type} [Fintype J] [DecidableEq J]
    [DecidableEq M]
    [DecidableEq C] [Fintype R] [Nonempty R] (num numCost : J → ℕ) (slots : List J)
    (S : Scheme PK SK M C R) (i : ℕ) (encCost : PK → M → R → ℕ) {Nc Ec : ℕ}
    (hN : ∀ j, numCost j ≤ Nc) (hE : ∀ p m r, encCost p m r ≤ Ec)
    (Bt : OracleAdv.Timed (CCAMQuery J M C) (INDCCAAns PK M C) Bool) {n : ℕ}
    (hT : Bt.TimeBound n) :
    StepTimeBound (ccaHybRed.timed num numCost slots S Bt i encCost)
      (ccaHybBnd (slots.length + 2) (2 * Nc + 0 + Ec + 20) 0 n + 5) := by
  unfold ccaHybRed.timed
  rw [stepTimeBound_zero, timeBound_rand_iff]
  refine ⟨by omega, fun ρ => ?_⟩
  rw [stepTimeBound_zero, timeBound_query_iff]
  refine ⟨by omega, fun r => ?_⟩
  cases r with
  | pk p =>
    have hs := ccaHybRedRun.timeBound_timed num numCost slots S i p ρ (fun _ => 0) encCost hN
      (fun _ => le_rfl) hE Bt (fun _ => none) (fun _ => 0) .refused (X := 0) (fun _ => le_rfl) hT
    exact (stepTimeBound_delay (c := 1) (stepTimeBound_delay (c := 1) hs)).mono (by omega)
  | dec o => dsimp only; exact ⟨by omega, trivial⟩
  | chal c => dsimp only; exact ⟨by omega, trivial⟩
  | refused => dsimp only; exact ⟨by omega, trivial⟩

end Timed

end CatCrypt.Crypto.SquirrelLogic
