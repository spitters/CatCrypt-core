/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.MultiKey
public import CatCryptCore.GameLang.Lib.KEMKeys
public import CatCryptCore.ForMathlib.PMFUniformBind
public import CatCryptCore.Crypto.KEM.Games
public import CatCryptCore.ForMathlib.PMFPi
public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# CryptoVerif's `ind_cca2` of a KEM as an equivalence of the library

CryptoVerif's `ind_cca2(Encap)` has `N` users, each with a public key and `Qe` challenge
encapsulations. On both sides a query reveals the public key of a user. On the left, encapsulation
returns the key and ciphertext of the KEM and decapsulation is the KEM's. On the right, a challenge
carries an independent uniform key, and decapsulation of a challenge ciphertext returns that key.

The games are eager: the encapsulations of all the challenge slots of a user are drawn with
its key, and a decapsulation of the ciphertext of a slot returns the key of the slot from the
start of the run. The reduction embeds its challenge in one slot before the run, so a
decapsulation of the embedded ciphertext before the slot has been used is answered with the
embedded key.

The keyed games are the single-user hybrids `kemHyb` and the multi-user sides `kemMUReal`,
`kemMUIdeal`; the advantage between the multi-user sides is bounded by IND-CCA advantages of the
reductions `kemHybRed` (`kemMU_adv_le`).

The equivalence of side packages `kemEquiv` is built by `CvEquiv.ofReuse` from the two one-shot
games `kemOneShot false` and `kemOneShot true`. In a one-shot game the keys are two tables drawn
at the first activation: the ideal keys of the `N * Qc` slots, the variable `7`, a uniform table
`Fin (N * Qc) → K` read at the slot `hpkeIdx u j` of the user `u` and its challenge `j`, and the
key pairs and encapsulations of the users, the variable `0`, drawn as `hpkeOmega`. The ideal keys
come first, so that in the game with the right side plugged they head the initial draws and are
the key of the next `crypto` step (the PRF of a key schedule). Both sides draw both tables; the
left side does not depend on the ideal keys. Together the two tables are distributed as the keys
of the eager single-user games at every user (`kemKeyDist`, through `hpke_keyDist_A`). The
numbers of challenges used are the value of the cell `0`, a function `Fin N → ℕ`. Both sides keep
the cell; the two games differ in the answers of `enc` and `dec`. The symbols of the signature
are given by `KemCcaSyms`.

The replication of each one-shot game, within the grade, accepts every adversary as the
multi-user game `kemMUReal` or `kemMUIdeal` against the relabelled adversary
(`accept_kemPkg_false`, `accept_kemPkg_true`): the map from the configurations of the package to
the numbers of challenges read from the cell commutes with the calls. The bound of the
equivalence is the advantage between the two multi-user games at the relabelled adversary
(`kemBound`), which `kemMU_adv_le` bounds by IND-CCA advantages of the reduction `kemHybRed`.

## Main results

* `KemQ`, `KemA`, `kemCcaOracle`, `kemHyb` — the single-user hybrid games over the slots.
* `kemCcaReal`, `kemCcaIdeal` — the single-user sides.
* `kemChalRun`, `kemChalRed` — the reduction at one slot to the core IND-CCA game.
* `advantage_kemHyb_step` — the advantage between hybrids `j` and `j + 1` is the IND-CCA
  advantage of the reduction at slot `j`.
* `kemMUReal`, `kemMUIdeal`, `kemHybRed`, `kemMU_adv_le` — the multi-user sides and the bound by
  the sum over the users and slots of IND-CCA advantages.
* `kemStep`, `kemNext`, `kemMUOracle` — one query of a user of a side, and the multi-user oracle.
* `KemCcaSyms` — the key tables, counters, users, ciphertexts and answers of `ind_cca2` in a
  signature.
* `KemCcaOp`, `kemOneShot`, `kemPkg` — the operations, the one-shot games and the
  side packages as their replications.
* `kemDec`, `kemEncA` — the relabelling of queries and answers to those of the
  multi-user games.
* `accept_kemPkg_false`, `accept_kemPkg_true` — the replication of a side accepts as
  the multi-user game against the relabelled adversary.
* `kemEquiv_adv_le`, `kemEquiv` — the advantage bound and `ind_cca2` as an equivalence
  of side packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable {PK SK K C : Type}

/-- Queries of the KEM games: the public key, a challenge encapsulation, or a decapsulation of a
ciphertext. -/
inductive KemQ (C : Type)
  /-- The public key. -/
  | pk
  /-- A challenge encapsulation. -/
  | enc
  /-- Decapsulation of `c`. -/
  | dec (c : C)

variable (PK K C) in
/-- Answers of the KEM games: for an encapsulation, the key and ciphertext of the next slot, or
`none` when the slots are used up; for a decapsulation, its result; for the public-key query, the
public key. -/
abbrev KemA := Option (K × C) ⊕ Option K ⊕ PK

/-- The first slot whose ciphertext is `c`. -/
def kemSlot [DecidableEq C] {Qe : ℕ} (xs : Fin Qe → K × C) (c : C) : Option (Fin Qe) :=
  (List.finRange Qe).find? fun j => decide ((xs j).2 = c)

/-- The key of a slot in hybrid `ρ`: the independent key below `ρ`, the encapsulated key above. -/
def kemSlotKey {Qe : ℕ} (ρ : ℕ) (κ : KemKey PK SK K C Qe) (j : Fin Qe) : K :=
  if j.val < ρ then κ.2.2 j else (κ.2.1 j).1

variable [DecidableEq C]

/-- The oracle of the hybrid `ρ`, with the number `n` of challenges used as state. The public-key
query returns the public key. The challenge `n` is the slot `n`; a decapsulation of the ciphertext
of a slot returns the key of the slot, any other ciphertext is decapsulated by the KEM. -/
def kemCcaOracle (S : Scheme PK SK K C) {Qe : ℕ} (ρ : ℕ) (κ : KemKey PK SK K C Qe) (n : ℕ) :
    KemQ C → KemA PK K C × ℕ
  | .pk => (.inr (.inr κ.1.1), n)
  | .enc =>
    if h : n < Qe then
      (.inl (some (kemSlotKey ρ κ ⟨n, h⟩, (κ.2.1 ⟨n, h⟩).2)), n + 1)
    else (.inl none, n)
  | .dec c =>
    match kemSlot κ.2.1 c with
    | some j => (.inr (.inl (some (kemSlotKey ρ κ j))), n)
    | none => (.inr (.inl (S.decaps κ.1.2 c)), n)

variable [Fintype K] [Nonempty K] (S : Scheme PK SK K C) (Qe : ℕ)

/-- The single-user hybrid game `ρ`: the slots below `ρ` have independent keys. -/
noncomputable def kemHyb (ρ : ℕ) : KeyedGame (KemQ C) (KemA PK K C) where
  Key := KemKey PK SK K C Qe
  State := ℕ
  keyDist := kemKeyDist S Qe
  oracle κ n q := PMF.pure (kemCcaOracle S ρ κ n q)
  init := 0

/-- The single-user ideal side: every slot has an independent key. -/
noncomputable abbrev kemCcaIdeal : KeyedGame (KemQ C) (KemA PK K C) :=
  kemHyb S Qe Qe

/-- The single-user real side: the public key, the eager encapsulations of the slots, and
decapsulation of the KEM on every ciphertext. -/
noncomputable def kemCcaReal : KeyedGame (KemQ C) (KemA PK K C) where
  Key := KemKey PK SK K C Qe
  State := ℕ
  keyDist := kemKeyDist S Qe
  oracle κ n
    | .pk => PMF.pure (kemCcaOracle S 0 κ n .pk)
    | .enc => PMF.pure (kemCcaOracle S 0 κ n .enc)
    | .dec c => PMF.pure (.inr (.inl (S.decaps κ.1.2 c)), n)
  init := 0

omit [Fintype K] [Nonempty K] in
/-- The key of a slot in the reduction at slot `j`: independent below `j`, the challenge key at
`j`, encapsulated above `j`. -/
def kemRedKey {Qe : ℕ} (j : Fin Qe) (k : K) (xs : Fin Qe → K × C) (rs : Fin Qe → K)
    (j' : Fin Qe) : K :=
  if j'.val < j.val then rs j' else if j' = j then k else (xs j').1

omit [Fintype K] [Nonempty K] in
/-- One query of the reduction at slot `j`: it answers the public-key query with the public key
of its challenge, answers challenges and decapsulations of slot ciphertexts from the table with
the challenge at `j`, and forwards other decapsulations. -/
def kemChalImpl {Qe : ℕ} (pk : PK) (j : Fin Qe) (c : C) (k : K) (xs : Fin Qe → K × C)
    (rs : Fin Qe → K) (n : ℕ) : KemQ C → OracleAdv C (Option K) (KemA PK K C × ℕ)
  | .pk => .ret (.inr (.inr pk), n)
  | .enc =>
    if h : n < Qe then
      .ret (.inl (some (kemRedKey j k xs rs ⟨n, h⟩, (Function.update xs j (k, c) ⟨n, h⟩).2)), n + 1)
    else .ret (.inl none, n)
  | .dec c' =>
    match kemSlot (Function.update xs j (k, c)) c' with
    | some j' => .ret (.inr (.inl (some (kemRedKey j k xs rs j'))), n)
    | none => .query c' fun r => .ret (.inr (.inl r), n)

variable {Qe} in
omit [Fintype K] [Nonempty K] in
/-- A query of the reduction asks at most one query. -/
theorem isQueryBound_kemChalImpl (pk : PK) (j : Fin Qe) (c : C) (k : K) (xs : Fin Qe → K × C)
    (rs : Fin Qe → K) (n : ℕ) (q : KemQ C) :
    (kemChalImpl pk j c k xs rs n q).IsQueryBound 1 := by
  cases q with
  | pk => trivial
  | enc =>
    simp only [kemChalImpl]
    split_ifs <;> trivial
  | dec c' =>
    simp only [kemChalImpl]
    split <;> first | trivial | exact fun _ => trivial

/-- The program of the reduction at slot `j`: it draws the encapsulations and independent keys of
the other slots and simulates the oracle of the hybrids with the challenge embedded at `j`. -/
noncomputable def kemChalRun (j : Fin Qe) (B : OracleAdv (KemQ C) (KemA PK K C) Bool) (pk : PK)
    (c : C) (k : K) : OracleAdv C (Option K) Bool :=
  .rand (PMF.piFin fun _ => S.encaps pk) fun xs =>
    .rand (PMF.uniformFintype (Fin Qe → K)) fun rs =>
      (OracleAdv.simulate (kemChalImpl pk j c k xs rs) B 0).bind fun x => .ret x.1

/-- **The reduction at slot `j`** to the IND-CCA game of the KEM: the program `kemChalRun` as an
adversary with at most `q` decapsulation queries. -/
noncomputable def kemChalRed (j : Fin Qe) (q : ℕ) (B : OracleAdv (KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) : INDCCAAdversary PK K C q where
  run pk c k := kemChalRun S Qe j B pk c k
  isQueryBound pk c k := fun xs rs => by
    have h := OracleAdv.isQueryBound_simulate_mul
      (fun n q => isQueryBound_kemChalImpl pk j c k xs rs n q) hB 0
    rw [Nat.mul_one] at h
    simpa using OracleAdv.isQueryBound_bind h (f := fun x => OracleAdv.ret x.1) (n := 0)
      fun _ => trivial

omit [Fintype K] [Nonempty K] in
/-- `kemSlot` reads the ciphertexts only. -/
theorem kemSlot_congr {Qe : ℕ} {xs ys : Fin Qe → K × C} (h : ∀ j, (xs j).2 = (ys j).2) (c : C) :
    kemSlot xs c = kemSlot ys c := by
  simp only [kemSlot, h]

omit [Fintype K] [Nonempty K] in
/-- If no slot has the ciphertext `c`, then no slot's ciphertext is `c`. -/
theorem kemSlot_none {Qe : ℕ} {xs : Fin Qe → K × C} {c : C} (h : kemSlot xs c = none)
    (j : Fin Qe) : (xs j).2 ≠ c := by
  have := List.find?_eq_none.1 h j (List.mem_finRange j)
  simpa using this

omit [Fintype K] [Nonempty K] in
/-- The public-key query of `kemCcaOracle` (unfolding lemma). -/
theorem kemOracle_pk (S : Scheme PK SK K C) {Qe : ℕ} (ρ : ℕ) (κ : KemKey PK SK K C Qe) (n : ℕ) :
    kemCcaOracle S ρ κ n .pk = (.inr (.inr κ.1.1), n) := rfl

omit [Fintype K] [Nonempty K] in
/-- The challenge query of `kemCcaOracle` (unfolding lemma). -/
theorem kemOracle_enc (S : Scheme PK SK K C) {Qe : ℕ} (ρ : ℕ) (κ : KemKey PK SK K C Qe) (n : ℕ) :
    kemCcaOracle S ρ κ n .enc = if h : n < Qe then
      (.inl (some (kemSlotKey ρ κ ⟨n, h⟩, (κ.2.1 ⟨n, h⟩).2)), n + 1) else (.inl none, n) := rfl

omit [Fintype K] [Nonempty K] in
/-- The decapsulation query of `kemCcaOracle` (unfolding lemma). -/
theorem kemOracle_dec (S : Scheme PK SK K C) {Qe : ℕ} (ρ : ℕ) (κ : KemKey PK SK K C Qe) (n : ℕ)
    (c : C) : kemCcaOracle S ρ κ n (.dec c) = match kemSlot κ.2.1 c with
      | some j => (.inr (.inl (some (kemSlotKey ρ κ j))), n)
      | none => (.inr (.inl (S.decaps κ.1.2 c)), n) := rfl

omit [Fintype K] [Nonempty K] in
/-- The simulated run of the reduction against the decapsulation oracle with the challenge `c` is
the run of the hybrid oracle on a key with the public key of the reduction, whose slot ciphertexts
are the table of the reduction and whose slot keys are those of the reduction. -/
theorem run_kemChalImpl (S : Scheme PK SK K C) {Qe : ℕ} (pk : PK) (j : Fin Qe) (c : C) (k : K)
    (xs : Fin Qe → K × C) (rs : Fin Qe → K) (sk : SK) (ρ : ℕ) (κ : KemKey PK SK K C Qe)
    (hpk : κ.1.1 = pk) (hsk : κ.1.2 = sk)
    (hx : ∀ j', (κ.2.1 j').2 = (Function.update xs j (k, c) j').2)
    (hkey : ∀ j', kemSlotKey ρ κ j' = kemRedKey j k xs rs j')
    (B : OracleAdv (KemQ C) (KemA PK K C) Bool) :
    ∀ n : ℕ, (OracleAdv.run (OracleAdv.simOracle (kemChalImpl pk j c k xs rs)
        (decapsOracle S sk c)) B (n, ())).map Prod.fst =
      (OracleAdv.run (fun n q => PMF.pure (kemCcaOracle S ρ κ n q)) B n).map Prod.fst := by
  induction B with
  | ret _ => intro n; simp [PMF.pure_map]
  | rand p k ih =>
    intro n
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query q k' ih =>
    intro n
    cases q with
    | pk =>
      simp only [OracleAdv.run_query, OracleAdv.simOracle, kemChalImpl, kemOracle_pk, hpk,
        PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map, ih]
    | enc =>
      simp only [OracleAdv.run_query, OracleAdv.simOracle, kemChalImpl, kemOracle_enc,
        PMF.pure_bind, PMF.map_bind]
      split_ifs with h
      · simp only [OracleAdv.run_ret, PMF.pure_bind, PMF.pure_map, hkey, hx, ih]
      · simp only [OracleAdv.run_ret, PMF.pure_bind, PMF.pure_map, ih]
    | dec c' =>
      simp only [OracleAdv.run_query, OracleAdv.simOracle, kemChalImpl, kemOracle_dec,
        kemSlot_congr hx c', hsk, PMF.pure_bind, PMF.map_bind]
      cases hs : kemSlot (Function.update xs j (k, c)) c' with
      | some j' =>
        simp only [OracleAdv.run_ret, PMF.pure_bind, PMF.pure_map, hkey, ih]
      | none =>
        have hne : c ≠ c' := by
          simpa [Function.update_self] using kemSlot_none hs j
        have hd : decapsOracle S sk c () c' = PMF.pure (S.decaps sk c', ()) := by
          simp [decapsOracle, hne.symm]
        simp only [OracleAdv.run_query, hd, OracleAdv.run_ret, PMF.pure_bind, PMF.pure_map, ih]

/-- The run of the reduction against the decapsulation oracle, drawing the other slots first. -/
theorem run_kemChalRed (j : Fin Qe) (q : ℕ) (B : OracleAdv (KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) (pk : PK) (sk : SK) (c : C) (k : K) :
    (OracleAdv.run (decapsOracle S sk c) ((kemChalRed S Qe j q B hB).run pk c k) ()).map
        Prod.fst =
      (PMF.piFin fun _ => S.encaps pk).bind fun xs =>
        (PMF.uniformFintype (Fin Qe → K)).bind fun rs =>
          (OracleAdv.run (OracleAdv.simOracle (kemChalImpl pk j c k xs rs) (decapsOracle S sk c))
            B (0, ())).map Prod.fst := by
  simp only [kemChalRed, kemChalRun, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun xs => congrArg _ (funext fun rs => ?_))
  rw [OracleAdv.run_simulate_fst]

/-- The acceptance probability of the hybrid `j` is that of the IND-CCA game of the reduction at
slot `j` with the real key. -/
theorem accept_kemHyb_true (j : Fin Qe) (q : ℕ) (B : OracleAdv (KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) :
    (kemHyb S Qe j.val).accept B = indccaGame S (kemChalRed S Qe j q B hB) true true := by
  refine congrFun (congrArg DFunLike.coe ?_) true
  simp only [kemHyb, kemKeyDist, indccaGame, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    ↓reduceIte, run_kemChalRed]
  refine congrArg S.keygen.bind (funext fun ks => ?_)
  simp only [PMF.bind_const]
  rw [bind_piFin_update (S.encaps ks.1) j, PMF.bind_comm]
  refine congrArg _ (funext fun x => congrArg _ (funext fun xs =>
    congrArg _ (funext fun rs => ?_)))
  refine (run_kemChalImpl S ks.1 j x.2 x.1 xs rs ks.2 j (ks, Function.update xs j x, rs) rfl rfl
    (fun j' => rfl) (fun j' => ?_) B 0).symm
  by_cases h₁ : j'.val < j.val
  · simp [kemSlotKey, kemRedKey, h₁]
  · by_cases h₂ : j' = j
    · subst h₂; simp [kemSlotKey, kemRedKey]
    · simp [kemSlotKey, kemRedKey, h₁, h₂]

/-- The acceptance probability of the hybrid `j + 1` is that of the IND-CCA game of the reduction
at slot `j` with the random key. -/
theorem accept_kemHyb_false (j : Fin Qe) (q : ℕ) (B : OracleAdv (KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) :
    (kemHyb S Qe (j.val + 1)).accept B = indccaGame S (kemChalRed S Qe j q B hB) false true := by
  refine congrFun (congrArg DFunLike.coe ?_) true
  simp only [kemHyb, kemKeyDist, indccaGame, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    Bool.false_eq_true, ↓reduceIte, run_kemChalRed]
  refine congrArg S.keygen.bind (funext fun ks => ?_)
  rw [bind_piFin_update (S.encaps ks.1) j, PMF.bind_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_comm (PMF.uniformFintype K)]
  refine congrArg _ (funext fun xs => ?_)
  rw [bind_uniform_update j, PMF.bind_comm]
  refine congrArg _ (funext fun k₁ => congrArg _ (funext fun rs => ?_))
  refine (run_kemChalImpl S ks.1 j x.2 k₁ xs rs ks.2 (j.val + 1)
    (ks, Function.update xs j x, Function.update rs j k₁) rfl rfl (fun j' => ?_) (fun j' => ?_)
    B 0).symm
  · by_cases h₂ : j' = j
    · subst h₂; simp
    · simp [Function.update_of_ne h₂]
  · by_cases h₁ : j'.val < j.val
    · grind [kemSlotKey, kemRedKey, Nat.lt_succ_of_lt h₁, lt_irrefl]
    · by_cases h₂ : j' = j
      · subst h₂; simp [kemSlotKey, kemRedKey]
      · have h₃ : ¬ j'.val < j.val + 1 := fun h => h₂ (Fin.ext (by omega))
        simp [kemSlotKey, kemRedKey, h₁, h₂, h₃]

/-- Between hybrids `j` and `j + 1`, the advantage of `B` is the IND-CCA advantage of the
reduction at slot `j`. -/
theorem advantage_kemHyb_step (j : Fin Qe) (q : ℕ) (B : OracleAdv (KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (kemHyb S Qe j.val) (kemHyb S Qe (j.val + 1)) B =
      indccaAdvantage S (kemChalRed S Qe j q B hB) := by
  rw [KeyedGame.advantage, accept_kemHyb_true S Qe j q B hB, accept_kemHyb_false S Qe j q B hB]
  simp only [indccaAdvantage, Advantage, prTrue_liftPMF]
  rfl

omit [DecidableEq C] in
/-- A key in the support of the eager distribution has a key pair in the support of the key
generation, and encapsulations in the support of the encapsulation. -/
theorem mem_support_kemKeyDist {κ : KemKey PK SK K C Qe} (h : κ ∈ (kemKeyDist S Qe).support) :
    κ.1 ∈ S.keygen.support ∧ ∀ j, κ.2.1 j ∈ (S.encaps κ.1.1).support := by
  simp only [kemKeyDist, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨ks, hks, xs, hxs, rs, -, rfl⟩ := h
  exact ⟨hks, fun j => mem_support_piFin hxs j⟩

/-- For a perfectly correct KEM, the real game accepts as the hybrid 0. -/
theorem accept_kemCcaReal (hc : ∀ ks ∈ S.keygen.support, ∀ x ∈ (S.encaps ks.1).support,
    S.decaps ks.2 x.2 = some x.1) (B : OracleAdv (KemQ C) (KemA PK K C) Bool) :
    (kemCcaReal S Qe).accept B = (kemHyb S Qe 0).accept B := by
  refine congrFun (congrArg DFunLike.coe ?_) true
  refine PMF.bind_congr_support _ _ _ fun κ hκ => ?_
  obtain ⟨h₁, h₂⟩ := mem_support_kemKeyDist S Qe hκ
  have hO : (kemCcaReal S Qe).oracle κ = (kemHyb S Qe 0).oracle κ := by
    funext n q
    cases q with
    | pk => rfl
    | enc => rfl
    | dec c =>
      change PMF.pure _ = PMF.pure _
      congr 1
      rw [show kemCcaOracle S 0 κ n (KemQ.dec c) = _ from kemOracle_dec S 0 κ n c]
      cases hs : kemSlot κ.2.1 c with
      | none => rfl
      | some j =>
        have hjc : (κ.2.1 j).2 = c := by
          simpa using List.find?_some hs
        simp [kemSlotKey, ← hc κ.1 h₁ _ (h₂ j), hjc]
  rw [show ((kemCcaReal S Qe).oracle κ) = _ from hO]
  rfl

/-- **Single user.** For a perfectly correct KEM, the advantage of a `q`-query adversary between
the real and ideal games is at most the sum over the slots of the IND-CCA advantages of the
reductions. -/
theorem kemSU_adv_le (hc : ∀ ks ∈ S.keygen.support, ∀ x ∈ (S.encaps ks.1).support,
    S.decaps ks.2 x.2 = some x.1) (q : ℕ) (B : OracleAdv (KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (kemCcaReal S Qe) (kemCcaIdeal S Qe) B ≤
      ∑ j : Fin Qe, indccaAdvantage S (kemChalRed S Qe j q B hB) := by
  rw [KeyedGame.advantage, accept_kemCcaReal S Qe hc]
  refine (absDiff_le_sum_range (fun i => (kemHyb S Qe i).accept B) Qe).trans (le_of_eq ?_)
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => advantage_kemHyb_step S Qe j q B hB

/-! ## Many users -/

/-- The left side of the multi-user equivalence: `N` users, the real game of each. -/
noncomputable def kemMUReal (N : ℕ) : KeyedGame (Fin N × KemQ C) (KemA PK K C) :=
  instL (kemCcaReal S Qe) (kemCcaIdeal S Qe) N

/-- The right side of the multi-user equivalence: `N` users, the ideal game of each. -/
noncomputable def kemMUIdeal (N : ℕ) : KeyedGame (Fin N × KemQ C) (KemA PK K C) :=
  instR (kemCcaReal S Qe) (kemCcaIdeal S Qe) N

/-- The reduction to IND-CCA at the user `i` and the slot `j`: the session reduction of `B` at
`i`, then the reduction at `j`. -/
noncomputable def kemHybRed {N : ℕ} (q : ℕ) (i : Fin N) (j : Fin Qe)
    (B : OracleAdv (Fin N × KemQ C) (KemA PK K C) Bool) (hB : B.IsQueryBound q) :
    INDCCAAdversary PK K C q :=
  kemChalRed S Qe j q
    (KeyedGame.sessReduction (kemCcaReal S Qe) (kemCcaIdeal S Qe) i.val (embedQ B))
    (isQueryBound_sessReduction _ _ _ (isQueryBound_embedQ hB))

/-- **Multi-user, multi-challenge IND-CCA2 of a KEM.** For a perfectly correct KEM and a
`q`-query adversary, the advantage between the multi-user real and ideal games is at most the sum
over the users and slots of the IND-CCA advantages of `kemHybRed`. -/
theorem kemMU_adv_le (hc : ∀ ks ∈ S.keygen.support, ∀ x ∈ (S.encaps ks.1).support,
    S.decaps ks.2 x.2 = some x.1) (N q : ℕ) (B : OracleAdv (Fin N × KemQ C) (KemA PK K C) Bool)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (kemMUReal S Qe N) (kemMUIdeal S Qe N) B ≤
      ∑ i : Fin N, ∑ j : Fin Qe, indccaAdvantage S (kemHybRed S Qe q i j B hB) := by
  refine (advantage_inst_le _ _ N B).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_le_sum fun i _ => kemSU_adv_le S Qe hc q _ _

end CatCrypt.GameLang.Lib

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.KEM.Games
open scoped ENNReal

variable {PK SK K C : Type} [DecidableEq C]

/-! ## One query of a user -/

section Step

variable (Sch : Scheme PK SK K C) (Qc : ℕ)

/-- **One query of a user of a side of `ind_cca2`** with the key `κ` and `n` challenges used: the
answer and the number of challenges after it. The left side (`ideal = false`) answers as
`kemCcaReal`, the right side as `kemCcaIdeal`. -/
def kemStep (ideal : Bool) (κ : KemKey PK SK K C Qc) (n : ℕ) : KemQ C → KemA PK K C × ℕ
  | .pk => kemCcaOracle Sch (if ideal then Qc else 0) κ n .pk
  | .enc => kemCcaOracle Sch (if ideal then Qc else 0) κ n .enc
  | .dec c => if ideal then kemCcaOracle Sch Qc κ n (.dec c)
    else (.inr (.inl (Sch.decaps κ.1.2 c)), n)

/-- The number of challenges after a challenge: one more, up to `Qc`. -/
def kemNext (n : ℕ) : ℕ := if n < Qc then n + 1 else n

/-- The public-key query of a side returns the public key and keeps the count. -/
theorem kemStep_pk (ideal : Bool) (κ : KemKey PK SK K C Qc) (n : ℕ) :
    kemStep Sch Qc ideal κ n .pk = (.inr (.inr κ.1.1), n) := by
  cases ideal <;> rfl

/-- A challenge of a side moves the count to `kemNext`. -/
theorem kemStep_enc_snd (ideal : Bool) (κ : KemKey PK SK K C Qc) (n : ℕ) :
    (kemStep Sch Qc ideal κ n .enc).2 = kemNext Qc n := by
  simp only [kemStep, kemCcaOracle, kemNext]
  split <;> rfl

/-- A decapsulation of a side keeps the count, and its answer does not depend on the count. -/
theorem kemStep_dec (ideal : Bool) (κ : KemKey PK SK K C Qc) (n : ℕ) (c : C) :
    kemStep Sch Qc ideal κ n (.dec c) = ((kemStep Sch Qc ideal κ 0 (.dec c)).1, n) := by
  cases ideal
  · rfl
  · simp only [kemStep, ↓reduceIte, kemCcaOracle]
    split <;> rfl

variable (N : ℕ)

/-- **The multi-user oracle of a side**, with the keys `κ` of the users and their counts `s` as
state. -/
noncomputable def kemMUOracle (ideal : Bool) (κ : Fin N → KemKey PK SK K C Qc) (s : Fin N → ℕ)
    (d : Fin N × KemQ C) : PMF (KemA PK K C × (Fin N → ℕ)) :=
  PMF.pure ((kemStep Sch Qc ideal (κ d.1) (s d.1) d.2).1,
    Function.update s d.1 (kemStep Sch Qc ideal (κ d.1) (s d.1) d.2).2)

variable [Fintype K] [Nonempty K]

/-- The eager sessions of `kemCcaReal` answer as the multi-user oracle of the left side. -/
theorem accept_eagerSess_kemReal (B : OracleAdv (Fin N × KemQ C) (KemA PK K C) Bool) :
    (eagerSess (kemCcaReal Sch Qc) N).accept B =
      ((PMF.piFin fun _ => kemKeyDist Sch Qc).bind fun κ =>
        (OracleAdv.run (kemMUOracle Sch Qc N false κ) B fun _ => 0).map Prod.fst) true := by
  have h : ∀ κ : Fin N → KemKey PK SK K C Qc,
      (eagerSess (kemCcaReal Sch Qc) N).oracle κ = kemMUOracle Sch Qc N false κ := by
    intro κ
    funext s d
    rcases d with ⟨u, q⟩
    cases q <;> simp [eagerSess, kemCcaReal, kemMUOracle, kemStep, PMF.pure_map]
  unfold KeyedGame.accept
  exact congrFun (congrArg DFunLike.coe (congrArg _ (funext fun κ => by rw [← h κ]; rfl))) true

/-- The eager sessions of `kemCcaIdeal` answer as the multi-user oracle of the right side. -/
theorem accept_eagerSess_kemIdeal (B : OracleAdv (Fin N × KemQ C) (KemA PK K C) Bool) :
    (eagerSess (kemCcaIdeal Sch Qc) N).accept B =
      ((PMF.piFin fun _ => kemKeyDist Sch Qc).bind fun κ =>
        (OracleAdv.run (kemMUOracle Sch Qc N true κ) B fun _ => 0).map Prod.fst) true := by
  have h : ∀ κ : Fin N → KemKey PK SK K C Qc,
      (eagerSess (kemCcaIdeal Sch Qc) N).oracle κ = kemMUOracle Sch Qc N true κ := by
    intro κ
    funext s d
    rcases d with ⟨u, q⟩
    cases q <;> simp [eagerSess, kemCcaIdeal, kemHyb, kemMUOracle, kemStep, PMF.pure_map]
  unfold KeyedGame.accept
  exact congrFun (congrArg DFunLike.coe (congrArg _ (funext fun κ => by rw [← h κ]; rfl))) true

end Step

/-! ## `ind_cca2` in a signature -/

/-- **The keys, counters, users, ciphertexts and answers of `ind_cca2`** for the KEM `Sch` with
`N` users and `Qc` slots each, in the signature `S`. Type codes of the tables of key pairs and
encapsulations, of the tables of ideal keys, of the counters, of users, of ciphertexts and of
answers; their decodings and the encoding of answers; the function symbols `pk(kp, i)`,
`enc(rk, kp, n, i)` and `dec(rk, kp, i, c)` of each side, `inc(n, i)` and the zero counters, with
their interpretations at the KEM keys `hpkeKeyA` of the two tables. The tables of key pairs are
drawn as `hpkeOmega`, the tables of ideal keys uniformly. -/
structure KemCcaSyms (S : CvSig) (Sch : Scheme PK SK K C) (N Qc : ℕ)
    [Fintype K] [Nonempty K] where
  /-- The type of tables of key pairs and encapsulations. -/
  kpTy : S.Ty
  /-- The type of tables of ideal keys. -/
  rkTy : S.Ty
  /-- The type of counters. -/
  cntTy : S.Ty
  /-- The type of users. -/
  iTy : S.Ty
  /-- The type of ciphertexts. -/
  cTy : S.Ty
  /-- The type of answers. -/
  aTy : S.Ty
  /-- The table of key pairs and encapsulations of a value. -/
  kpOf : Val S → Fin N → (PK × SK) × (Fin Qc → K × C)
  /-- The table of ideal keys of a value. -/
  rkOf : Val S → Fin (N * Qc) → K
  /-- The counters of a value. -/
  cntOf : Val S → Fin N → ℕ
  /-- The user of a value. -/
  keyOf : Val S → Fin N
  /-- The ciphertext of a value. -/
  cOf : Val S → C
  /-- The encoding of answers. -/
  aVal : KemA PK K C → Val S
  /-- Tables of key pairs are drawn as `hpkeOmega`. -/
  dist_kp : (S.dist kpTy).map (fun v => kpOf ⟨kpTy, v⟩) = hpkeOmega Sch N Qc
  /-- Tables of ideal keys are drawn uniformly. -/
  dist_rk : (S.dist rkTy).map (fun v => rkOf ⟨rkTy, v⟩) = PMF.uniformFintype (Fin (N * Qc) → K)
  /-- The public key of a user. -/
  pkFn : S.Fn
  /-- The next challenge of a user, on each side. -/
  encFn : Bool → S.Fn
  /-- The decapsulation of a user, on each side. -/
  decFn : Bool → S.Fn
  /-- The counters after a challenge of a user. -/
  incFn : S.Fn
  /-- The zero counters. -/
  zeroFn : S.Fn
  /-- `pk(kp, i)` is the public key of the user of `i`. -/
  interp_pk : ∀ w i, S.interp pkFn [w, i] = aVal (.inr (.inr (kpOf w (keyOf i)).1.1))
  /-- `enc(rk, kp, n, i)` is the challenge of the user of `i` at its count. -/
  interp_enc : ∀ ideal r w n i, S.interp (encFn ideal) [r, w, n, i] =
    aVal (kemStep Sch Qc ideal ((hpkeKeyA N Qc (kpOf w, rkOf r)).2 (keyOf i))
      (cntOf n (keyOf i)) .enc).1
  /-- `dec(rk, kp, i, c)` is the decapsulation of `c` by the user of `i`. -/
  interp_dec : ∀ ideal r w i c, S.interp (decFn ideal) [r, w, i, c] =
    aVal (kemStep Sch Qc ideal ((hpkeKeyA N Qc (kpOf w, rkOf r)).2 (keyOf i)) 0
      (.dec (cOf c))).1
  /-- `inc(n, i)` moves the count of the user of `i` to `kemNext`. -/
  interp_inc : ∀ n i, cntOf (S.interp incFn [n, i]) =
    Function.update (cntOf n) (keyOf i) (kemNext Qc (cntOf n (keyOf i)))
  /-- The zero counters count no challenge. -/
  cntOf_zero : cntOf (S.interp zeroFn []) = fun _ => 0

/-- The operations of `ind_cca2`: the public key, a challenge and a decapsulation. -/
inductive KemCcaOp
  /-- `pk(i)`. -/
  | pk
  /-- `enc(i)`. -/
  | enc
  /-- `dec(i, c)`. -/
  | dec
  deriving DecidableEq

/-- All operations of `ind_cca2`. -/
def kemCcaOps : List KemCcaOp := [.pk, .enc, .dec]

/-- Every operation of `ind_cca2` is in `kemCcaOps`. -/
theorem mem_kemCcaOps (o : KemCcaOp) : o ∈ kemCcaOps := by
  cases o <;> simp [kemCcaOps]

/-- The argument variables of the operations of `ind_cca2`, distinct across operations and from
the keys `0`, `7` and the temporary `5` of `enc`. -/
def kemVars : KemCcaOp → List Var
  | .pk => [1]
  | .enc => [2]
  | .dec => [3, 4]

/-- The argument variables of two distinct operations are disjoint. -/
theorem kemVars_disjoint {o o' : KemCcaOp} (h : o ≠ o') {b : Var} (hb : b ∈ kemVars o) :
    b ∉ kemVars o' := by
  cases o <;> cases o' <;> simp_all [kemVars] <;> grind

/-- No argument variable is the temporary `5` of `enc`. -/
theorem kemVars_ne_five {o : KemCcaOp} {b : Var} (hb : b ∈ kemVars o) : b ≠ 5 := by
  cases o <;> simp_all [kemVars]
  grind

variable {S : CvSig} {Sch : Scheme PK SK K C} {N Qc : ℕ} [Fintype K] [Nonempty K]
  (Y : KemCcaSyms S Sch N Qc)

/-- The argument types of the operations of `ind_cca2`. -/
def kemCcaArgTy : KemCcaOp → List S.Ty
  | .pk | .enc => [Y.iTy]
  | .dec => [Y.iTy, Y.cTy]

/-- The result types of the operations of `ind_cca2`: one answer. -/
def kemResTy : KemCcaOp → List S.Ty := fun _ => [Y.aTy]

/-- The argument declarations of an operation of `ind_cca2`. -/
def kemArgs (o : KemCcaOp) : List (Var × S.Ty) := (kemVars o).zip (kemCcaArgTy Y o)

/-- The argument variable `a` read at the call index. -/
def kemArg (a : Var) : Exp S := .var a [.idx 0]

/-- **The bodies of `ind_cca2`**, with the ideal keys `rk` in the variable `7` and the key pairs
`kp` in the variable `0`. `pk(i)` returns `pk(kp, i)`; `enc(i)` computes `enc(rk, kp, n, i)` from
the counters `n` of the cell `0`, moves the cell to `inc(n, i)` and returns the challenge;
`dec(i, c)` returns `dec(rk, kp, i, c)`. The side `ideal` selects the symbols of `enc` and
`dec`. -/
def kemBody (ideal : Bool) : KemCcaOp → Body S (ImpSig.empty S)
  | .pk => .ret [.app Y.pkFn [.var 0 [], kemArg 1]] 0
  | .enc => .assign 5 (.app (Y.encFn ideal) [.var 7 [], .var 0 [], .cell 0, kemArg 2])
      (.setCell 0 (.app Y.incFn [.cell 0, kemArg 2]) (.ret [.var 5 [.idx 0]] 0))
  | .dec => .ret [.app (Y.decFn ideal) [.var 7 [], .var 0 [], kemArg 3, kemArg 4]] 0

/-- The one-shot oracle set of `ind_cca2` over the operations `ops`: a declaration per
operation. -/
def kemOneOSet (ideal : Bool) :
    List KemCcaOp → OSet S (ImpSig.empty S) (slotIface S KemCcaOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (kemArgs Y o) (kemBody Y ideal o)) (kemOneOSet ideal os)

/-- The keys of `ind_cca2`: the table `7` of the ideal keys, then the table `0` of the key pairs
and encapsulations of all users. -/
abbrev kemInit : List (Var × S.Ty) := [(7, Y.rkTy), (0, Y.kpTy)]

/-- **The one-shot games of `ind_cca2`.** The key `kemInit`, the cell `0` of the counters,
initially zero, and the one-shot oracle set over all operations. -/
def kemOneShot (ideal : Bool) : Game S (slotIface S KemCcaOp fun _ => 1) where
  init := kemInit Y
  cells := [(0, Y.cntTy, .app Y.zeroFn [])]
  oracles := kemOneOSet Y ideal kemCcaOps
  sites := []

/-- The oracle set of `ind_cca2` over the operations `ops`: the replication of the one-shot oracle
set, each declaration under the replication `0` bounded by the parameter `nq o`. -/
abbrev kemOset (ideal : Bool) (nq : KemCcaOp → ParamId) (q : KemCcaOp → ℕ)
    (ops : List KemCcaOp) :
    OSet S (ImpSig.empty S) (slotIface S KemCcaOp q) :=
  (kemOneOSet Y ideal ops).reuse q 0 nq

/-- **The side packages of `ind_cca2`**: the replications of the one-shot games. -/
def kemPkg (ideal : Bool) (nq : KemCcaOp → ParamId) (q : KemCcaOp → ℕ) :
    Game S (slotIface S KemCcaOp q) :=
  (kemOneShot Y ideal).reuse q 0 nq

/-- The packages of `ind_cca2` are side packages. -/
theorem kemPkg_sideB (ideal : Bool) (nq : KemCcaOp → ParamId) (q : KemCcaOp → ℕ) :
    (kemPkg Y ideal nq q).SideB = true := by
  cases ideal <;> rfl

/-! ## Relabelling to the multi-user games -/

/-- The query of the multi-user games asked by an operation on argument values. -/
def kemDec : KemCcaOp × List (Val S) → Fin N × KemQ C
  | (.pk, vs) => (Y.keyOf (vs.getD 0 S.dfltVal), .pk)
  | (.enc, vs) => (Y.keyOf (vs.getD 0 S.dfltVal), .enc)
  | (.dec, vs) => (Y.keyOf (vs.getD 0 S.dfltVal), .dec (Y.cOf (vs.getD 1 S.dfltVal)))

/-- The answer of the multi-user games as a list of values. -/
def kemEncA (a : KemA PK K C) : List (Val S) := [Y.aVal a]

/-- The KEM keys of the multi-user games of a key of the package: `hpkeKeyA` of its two
tables. -/
def kemKey (k : TKey S (kemInit Y)) : Fin N → KemKey PK SK K C Qc :=
  (hpkeKeyA N Qc (Y.kpOf ⟨Y.kpTy, k.2.1⟩, Y.rkOf ⟨Y.rkTy, k.1⟩)).2

/-- The keys of the packages of `ind_cca2` are distributed as the keys of the multi-user
games. -/
theorem tkeyDist_kemInit_map :
    (tkeyDist (kemInit Y)).map (kemKey Y) = PMF.piFin fun _ => kemKeyDist Sch Qc := by
  have hA := congrArg (PMF.map Prod.snd) (hpke_keyDist_A N Qc Sch)
  simp only [PMF.map_comp, PMF.pure_bind, Function.comp_def] at hA
  refine Eq.trans ?_ (hA.trans (PMF.map_id _))
  have hL : (tkeyDist (kemInit Y)).map (kemKey Y) = (S.dist Y.rkTy).bind fun a =>
      (S.dist Y.kpTy).bind fun b =>
        PMF.pure (hpkeKeyA N Qc (Y.kpOf ⟨Y.kpTy, b⟩, Y.rkOf ⟨Y.rkTy, a⟩)).2 := by
    simp only [tkeyDist, PMF.map_bind]
    exact congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans ((PMF.map_bind _ _ _).trans
      (congrArg _ (funext fun b => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)))))
  rw [hL, PMF.bind_comm, ← Y.dist_kp, ← Y.dist_rk]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun b => PMF.bind_pure_comp _ _)

/-! ## A call of the replicated packages -/

section Repl

variable (ideal : Bool) (nq : KemCcaOp → ParamId) (q : KemCcaOp → ℕ) (ρ : ParamVal)

/-- The instance of an operation of the oracle set of `ind_cca2` at a call index below its
bound. -/
theorem kemOset_inst? (ι : IdxEnv) (o : KemCcaOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List KemCcaOp, o ∈ ops →
      (kemOset Y ideal nq q ops).inst? ρ ι o [v] =
        some (ι ++ [(0, v)], kemArgs Y o, kemBody Y ideal o)
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [kemOset, kemOneOSet, OSet.reuse, OSet.inst?, hv]
    · have h' : o ∈ os := by grind
      simp [kemOset, kemOneOSet, OSet.reuse, OSet.inst?, ho,
        kemOset_inst? ι o v hv os h']

/-- The guard of an operation of the oracle set of `ind_cca2` at a call index below its bound is
empty. -/
theorem kemOset_guard? (ι : IdxEnv) (o : KemCcaOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List KemCcaOp, o ∈ ops →
      (kemOset Y ideal nq q ops).guard? ρ ι o [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [kemOset, kemOneOSet, OSet.reuse, OSet.guard?, hv]
    · have h' : o ∈ os := by grind
      simp [kemOset, kemOneOSet, OSet.reuse, OSet.guard?, ho,
        kemOset_guard? ι o v hv os h']

/-- The counters of a configuration of a package of `ind_cca2`: the decoding of its cell `0`. -/
def kemCnt (c : CvConf ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q))) : Fin N → ℕ :=
  Y.cntOf (c.st.1.mem.cell 0)

/-- **The invariant of the replicated package of `ind_cca2`** with the key `k` and the counts
`cnt`: the game has not aborted, the used instances of an operation are those below its count,
the initial oracle set is available, and the memory with the key fixed holds the two tables of
the key at the empty index list and no argument of an operation at an index from its count on. -/
def KemInv (k : TKey S (kemInit Y)) (cnt : KemCcaOp → ℕ)
    (c : CvConf ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    (c.st.1.fixKey (kemInit Y) k.toList).mem.arr 0 [] = some ⟨Y.kpTy, k.2.1⟩ ∧
    (c.st.1.fixKey (kemInit Y) k.toList).mem.arr 7 [] = some ⟨Y.rkTy, k.1⟩ ∧
    ∀ o, ∀ a ∈ kemVars o, ∀ n, cnt o ≤ n →
      (c.st.1.fixKey (kemInit Y) k.toList).mem.arr a [n] = none

/-- The invariant holds at the initial configuration with the counts `0`, whose counters are
zero. -/
theorem kemInv_init (k : TKey S (kemInit Y)) :
    KemInv Y ideal nq q ρ k (fun _ => 0)
        ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)).sys.init ∧
      kemCnt Y ideal nq q ρ ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)).sys.init =
        fun _ => 0 := by
  refine ⟨⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, keyBinds, Mem.write, kemPkg,
      kemOneShot, Pkg.reuse, TKey.toList]
  · simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, keyBinds, Mem.write, kemPkg,
      kemOneShot, Pkg.reuse, TKey.toList]
  · intro o a ha n _
    cases o <;> simp only [kemVars, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl <;>
      simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, keyBinds, Mem.write,
        kemPkg, kemOneShot, Pkg.reuse, TKey.toList, Function.update]
  · simp [kemCnt, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, kemPkg, kemOneShot, Pkg.reuse,
      Exp.eval, Exp.evalList, Y.cntOf_zero]

/-- The argument variables of the declaration of an operation of `ind_cca2` are `kemVars`. -/
theorem kemArgs_fst (o : KemCcaOp) : (kemArgs Y o).map Prod.fst = kemVars o := by
  cases o <;> rfl

/-- **The run of a body of `ind_cca2`** from a memory holding the tables `w₀` and `r₀` with the
KEM keys `κ` at the empty index list and no argument of the operation at the call index `n`, with
the arguments `vs` written there: it returns the encoded answer of the multi-user oracle at the
decoded query, from the counters of the cell `0`, moves the cell as the multi-user oracle moves
its state, and keeps the arrays other than the temporary `5`. -/
theorem kemBody_run (κ : Fin N → KemKey PK SK K C Qc) (M₀ : Mem S) (n : ℕ) (o : KemCcaOp)
    (vs : List (Val S)) (w₀ r₀ : Val S) (hk0 : M₀.arr 0 [] = some w₀)
    (hk7 : M₀.arr 7 [] = some r₀) (hks : (hpkeKeyA N Qc (Y.kpOf w₀, Y.rkOf r₀)).2 = κ)
    (hfresh : ∀ a ∈ kemVars o, M₀.arr a [n] = none) :
    ∃ vals M', runL ρ ((kemBody Y ideal o).lower ρ [(0, n)])
        (M₀.write [n] (((kemArgs Y o).map Prod.fst).zip vs), []) =
          PMF.pure (((.ret vals, some 0), (M', [])), ()) ∧
      (∀ a, a ≠ 5 → M'.arr a = (M₀.write [n] (((kemArgs Y o).map Prod.fst).zip vs)).arr a) ∧
      vals = kemEncA Y (kemStep Sch Qc ideal (κ (kemDec Y (o, vs)).1)
        (Y.cntOf (M₀.cell 0) (kemDec Y (o, vs)).1) (kemDec Y (o, vs)).2).1 ∧
      Y.cntOf (M'.cell 0) = Function.update (Y.cntOf (M₀.cell 0)) (kemDec Y (o, vs)).1
        (kemStep Sch Qc ideal (κ (kemDec Y (o, vs)).1)
          (Y.cntOf (M₀.cell 0) (kemDec Y (o, vs)).1) (kemDec Y (o, vs)).2).2 := by
  rw [kemArgs_fst]
  cases o
  · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, fun _ _ => rfl, ?_, ?_⟩
    · have h1 := hfresh 1 (by simp [kemVars])
      rcases vs with _ | ⟨v0, vs⟩ <;>
        simp [Exp.evalList, Exp.eval, kemArg, Mem.env, Mem.write, Function.update_apply, hk0,
          ← hks, h1, Y.interp_pk, kemEncA, kemStep_pk, kemDec, IdxEnv.get, kemVars, hpkeKeyA]
    · simp [kemDec, kemStep_pk]
  · have h2 := hfresh 2 (by simp [kemVars])
    refine ⟨_, _, (Body.runL_lower_assign _ _ _ _ _ _).trans
      ((Body.runL_lower_setCell _ _ _ _ _ _).trans (Body.runL_lower_ret _ _ _ _ _)),
      fun a ha => ?_, ?_, ?_⟩
    · simp [Mem.write, Function.update_of_ne ha]
    · rcases vs with _ | ⟨v0, vs⟩ <;>
        simp [Exp.evalList, Exp.eval, kemArg, Mem.env, Mem.write, Function.update_apply, hk0,
          hk7, ← hks, h2, Y.interp_enc, kemEncA, kemDec, IdxEnv.get, IdxEnv.vals, kemVars]
    · rcases vs with _ | ⟨v0, vs⟩ <;>
        simp [Exp.evalList, Exp.eval, kemArg, Mem.env, Mem.write, Function.update_apply, h2,
          Y.interp_inc, kemStep_enc_snd, kemDec, IdxEnv.get, kemVars]
  · have h3 := hfresh 3 (by simp [kemVars])
    have h4 := hfresh 4 (by simp [kemVars])
    have hd := kemStep_dec Sch Qc ideal (κ (kemDec Y (KemCcaOp.dec, vs)).1)
      (Y.cntOf (M₀.cell 0) (kemDec Y (KemCcaOp.dec, vs)).1)
    refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, fun _ _ => rfl, ?_, ?_⟩
    · simp only [kemDec] at hd ⊢
      rw [hd]
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
        simp [Exp.evalList, Exp.eval, kemArg, Mem.env, Mem.write, Function.update_apply, hk0,
          hk7, ← hks, h3, h4, Y.interp_dec, kemEncA, IdxEnv.get, kemVars]
    · simp only [kemDec] at hd ⊢
      rw [hd]
      simp

/-- The oracle of the replication of a package of `ind_cca2`, on its states as pairs of counts
and configurations of the game. -/
noncomputable def kemReplOracle (dflt : List (Val S)) (k : TKey S (kemInit Y)) :
    (KemCcaOp → ℕ) × CvConf ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)) →
      KemCcaOp × List (Val S) → PMF (List (Val S) ×
        ((KemCcaOp → ℕ) × CvConf ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)))) :=
  ((kemPkg Y ideal nq q).repl ρ dflt).oracle k

/-- **One call of the replicated package of `ind_cca2`** within the grade: the point mass at the
answer of the multi-user oracle to the decoded query, encoded, with the count of the operation
incremented; the counters move as in the multi-user oracle, and the invariant is kept. -/
theorem kemPkg_repl_oracle {nq : KemCcaOp → ParamId} {q : KemCcaOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S)) (k : TKey S (kemInit Y))
    (cnt : KemCcaOp → ℕ)
    (c : CvConf ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)))
    (hinv : KemInv Y ideal nq q ρ k cnt c) (e : KemCcaOp × List (Val S)) (he : cnt e.1 < q e.1) :
    ∃ c' : CvConf ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)),
      kemReplOracle Y ideal nq q ρ dflt k (cnt, c) e =
        PMF.pure (kemEncA Y (kemStep Sch Qc ideal (kemKey Y k (kemDec Y e).1)
            (kemCnt Y ideal nq q ρ c (kemDec Y e).1) (kemDec Y e).2).1,
          (Function.update cnt e.1 (cnt e.1 + 1), c')) ∧
      kemCnt Y ideal nq q ρ c' = Function.update (kemCnt Y ideal nq q ρ c) (kemDec Y e).1
        (kemStep Sch Qc ideal (kemKey Y k (kemDec Y e).1)
          (kemCnt Y ideal nq q ρ c (kemDec Y e).1) (kemDec Y e).2).2 ∧
      KemInv Y ideal nq q ρ k (Function.update cnt e.1 (cnt e.1 + 1)) c' := by
  obtain ⟨hst, hused, hav, hk0, hk7, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ (nq e.1) := lt_of_lt_of_le he (hρ e.1)
  let a : CvCall (slotIface S KemCcaOp q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (kemPkg Y ideal nq q).inst? ρ c.st.1.avail a.1 ((slotEnc S KemCcaOp q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], kemArgs Y e.1, kemBody Y ideal e.1) := by
    simp [Pkg.inst?, Pkg.siteList, kemPkg, kemOneShot, Pkg.reuse, Pkg.oset?, hav, a, slotEnc,
      kemOset_inst? Y ideal nq q ρ [] e.1 _ hv kemCcaOps (mem_kemCcaOps _)]
  have hb : ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)).blocked c a = false := by
    have hg : (kemPkg Y ideal nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S KemCcaOp q).idx a.1 a.2.1) ((slotEnc S KemCcaOp q).arg a.1 a.2.2) = true := by
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, kemPkg, kemOneShot, Pkg.reuse, Pkg.oset?, hav,
        a, slotEnc, kemOset_guard? Y ideal nq q ρ [] e.1 _ hv kemCcaOps (mem_kemCcaOps _),
        Mem.guardHolds]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : kemReplOracle Y ideal nq q ρ dflt k (cnt, c) e =
      (((kemPkg Y ideal nq q).keyedGame ρ (slotEnc S KemCcaOp q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [kemReplOracle, Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
      OProt.number, he, ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hcell : Y.cntOf ((c.st.1.fixKey (kemInit Y) k.toList).mem.cell 0) =
      kemCnt Y ideal nq q ρ c := by
    unfold DenSt.fixKey kemCnt
    by_cases h : c.st.1.started <;> simp [h]
  obtain ⟨vals, M', hrun, harr, hvals, hnext⟩ := kemBody_run Y ideal ρ (kemKey Y k)
    (c.st.1.fixKey (kemInit Y) k.toList).mem (cnt e.1) e.1 e.2 _ _ hk0 hk7 rfl
    (fun b hb => hfresh e.1 b hb _ le_rfl)
  rw [hcell] at hvals hnext
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  erw [hrun]
  refine ⟨_, Eq.trans (PMF.map_comp _ _ _) (Eq.trans (PMF.pure_map _ _)
    (congrArg PMF.pure (Prod.ext ?_ rfl))), ?_, ?_⟩
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode,
      CvRet.map, a, slotEnc]
    exact hvals
  · simpa only [kemCnt, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after] using hnext
  · rw [kemArgs_fst] at harr
    simp only [KemInv, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, List.map_nil, a, slotEnc]
    have hfix : ∀ st : DenSt S, st.started = true → st.fixKey (kemInit Y) k.toList = st :=
      fun st h => by simp [DenSt.fixKey, h]
    have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
      by_cases ho : o = e.1
      · subst ho
        simp
      · simp [Function.update_of_ne ho]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, ?_, ?_,
      fun o b hb n hn => ?_⟩
    · by_cases ho : o = e.1
      · subst ho
        by_cases hj : j = ⟨cnt e.1, he⟩
        · subst hj
          simp
        · have hj' : j.val ≠ cnt e.1 := fun h => hj (Fin.ext h)
          simp only [Function.update_self, Function.update_of_ne hj, hused]
          grind
      · simp [Function.update_of_ne ho, hused]
    · simp only [DenSt.after, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
      exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr 0 (by decide), Mem.write_arr_of_ne 0 [cnt e.1] [] (by simp), hk0]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr 7 (by decide), Mem.write_arr_of_ne 7 [cnt e.1] [] (by simp), hk7]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr b (kemVars_ne_five hb)]
      by_cases hn' : n = cnt e.1
      · subst hn'
        have ho : o ≠ e.1 := by
          rintro rfl
          simp at hn
        rw [Mem.write_arr_eq_of_not_mem _ b _ _ (fun h => kemVars_disjoint ho hb (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1))]
        exact hfresh o b hb _ (by simpa [Function.update_of_ne ho] using hn)
      · rw [Mem.write_arr_of_ne b [cnt e.1] [n] (by simpa using hn')]
        exact hfresh o b hb n ((hup o).trans hn)

end Repl

/-! ## `ind_cca2` as an equivalence of side packages -/

/-- **The replication of a side of `ind_cca2` is the multi-user oracle.** At a grade `q` within
the replication parameters, the replication of the package of `ind_cca2` accepts every adversary
within the grade as the multi-user oracle of the side, with eager keys, accepts the adversary
with its queries decoded by `kemDec` and its answers encoded by `kemEncA`. -/
theorem accept_kemPkg (ideal : Bool) {nq : KemCcaOp → ParamId} {q : KemCcaOp → ℕ}
    {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (KemCcaOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((kemPkg Y ideal nq q).repl ρ dflt).accept B =
      ((PMF.piFin fun _ => kemKeyDist Sch Qc).bind fun κ =>
        (OracleAdv.run (kemMUOracle Sch Qc N ideal κ)
          (OracleAdv.mapQueryAnswer (kemDec Y) (kemEncA Y) B) fun _ => 0).map Prod.fst) true := by
  unfold KeyedGame.accept
  change ((tkeyDist (kemInit Y)).bind fun k => (OracleAdv.run
      (kemReplOracle Y ideal nq q ρ dflt k) B
      ((fun _ => 0), ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)).sys.init)).map
        Prod.fst) true = _
  rw [← tkeyDist_kemInit_map Y, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, OracleAdv.run_mapQueryAnswer,
    ← (kemInv_init Y ideal nq q ρ k).2]
  have h := OracleAdv.run_map_state_budget Prod.fst
    (kemReplOracle Y ideal nq q ρ dflt k)
    (fun s d => (kemMUOracle Sch Qc N ideal (kemKey Y k) s (kemDec Y d)).map
      fun x => (kemEncA Y x.1, x.2))
    (fun p => kemCnt Y ideal nq q ρ p.2)
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ KemInv Y ideal nq q ρ k p.1 p.2)
    ?hstep ?hpres B q
      ((fun _ => 0), ((kemPkg Y ideal nq q).game ρ (slotEnc S KemCcaOp q)).sys.init)
    hB ⟨by simp, (kemInv_init Y ideal nq q ρ k).1⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos
    obtain ⟨c', heq, hop, -⟩ := kemPkg_repl_oracle Y ideal hρ dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.pure_map]
    simp [kemMUOracle, hop, PMF.pure_map]
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos z hz
    obtain ⟨c', heq, -, hinv'⟩ := kemPkg_repl_oracle Y ideal hρ dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun o => ?_, hinv'⟩
    have := hr o
    by_cases ho : o = e.1
    · subst ho
      simp only [Function.update_self] at this ⊢
      omega
    · simp only [Function.update_of_ne ho] at this ⊢
      omega

/-- The replication of the left side of `ind_cca2` accepts as `kemMUReal` against the relabelled
adversary. -/
theorem accept_kemPkg_false {nq : KemCcaOp → ParamId} {q : KemCcaOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (KemCcaOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((kemPkg Y false nq q).repl ρ dflt).accept B =
      (kemMUReal Sch Qc N).accept (OracleAdv.mapQueryAnswer (kemDec Y) (kemEncA Y) B) := by
  rw [accept_kemPkg Y false hρ dflt B hB, kemMUReal, accept_instL_eq,
    accept_eagerSess_kemReal]

/-- The replication of the right side of `ind_cca2` accepts as `kemMUIdeal` against the
relabelled adversary. -/
theorem accept_kemPkg_true {nq : KemCcaOp → ParamId} {q : KemCcaOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (KemCcaOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((kemPkg Y true nq q).repl ρ dflt).accept B =
      (kemMUIdeal Sch Qc N).accept (OracleAdv.mapQueryAnswer (kemDec Y) (kemEncA Y) B) := by
  rw [accept_kemPkg Y true hρ dflt B hB, kemMUIdeal, accept_instR_eq,
    accept_eagerSess_kemIdeal]

/-- The bound of `ind_cca2` at an adversary of the package: the advantage between the
multi-user games `kemMUReal` and `kemMUIdeal` at the relabelled adversary. -/
noncomputable def kemBound
    (B : OracleAdv (KemCcaOp × List (Val S)) (List (Val S)) Bool) : ℝ≥0∞ :=
  KeyedGame.advantage (kemMUReal Sch Qc N) (kemMUIdeal Sch Qc N)
    (OracleAdv.mapQueryAnswer (kemDec Y) (kemEncA Y) B)

/-- **The `ind_cca2` equivalence of side packages.** At a grade `q` equal to the replication
parameters, the advantage of an adversary within the grade between the replications of the left
and right packages of `ind_cca2` is the advantage between `kemMUReal` and `kemMUIdeal` at the
relabelled adversary. -/
theorem kemEquiv_adv_le (nq : KemCcaOp → ParamId) (q : KemCcaOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (KemCcaOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((kemPkg Y false nq q).repl ρ dflt) ((kemPkg Y true nq q).repl ρ dflt) B ≤
      kemBound Y B := by
  have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage, kemBound]
  rw [accept_kemPkg_false Y hρ' dflt B hB, accept_kemPkg_true Y hρ' dflt B hB]

/-- **CryptoVerif's `ind_cca2(Encap)` as an equivalence of side packages**, from the one-shot
games `kemOneShot false` and `kemOneShot true`, with the distinct replication parameters `nq o`
of the operations and the answer `dflt` past the grade; the bound is `kemBound`. -/
noncomputable def kemEquiv (nq : KemCcaOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (kemCcaArgTy Y) (kemResTy Y) (kemOneShot Y false) (kemOneShot Y true) 0 nq hnq
    dflt (fun q => kemPkg_sideB Y false nq q) (fun o => by cases o <;> rfl)
    (fun q => kemPkg_sideB Y true nq q) (fun o => by cases o <;> rfl)
    (fun _ B => kemBound Y B) (fun _ => monotone_const)
    (fun q ρ hρ B hB => kemEquiv_adv_le Y nq q ρ hρ dflt B hB)

end CatCrypt.GameLang.Lib
