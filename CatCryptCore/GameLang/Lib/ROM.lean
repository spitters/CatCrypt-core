/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyedGames.PRF
public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.MultiKey
public import CatCryptCore.GameLang.Lib.SideRelabel
public import CatCryptCore.GameLang.TypedAdv
public import CatCryptCore.CryptoVerif.Find
public import CatCryptCore.Crypto.EagerLazyRF
public import CatCryptCore.Crypto.OracleGameUpToBad
public import CatCryptCore.Crypto.PKE.FOTransformT
public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.RandomFunction
/-!
# CryptoVerif's `rom` as an equivalence of the library

CryptoVerif's random oracle (the macro `ROM_hash_large` of its library, equivalence `rom(hash)`)
relates a keyed function `hash(hk, x)`, with the key `hk` drawn once, to lazy sampling: the
left side answers `O(x)` by `hash(hk, x)`, `Oeq(x, X)` by `X = hash(hk, x)` and `Ocoll(y, z)` by
`hash(hk, y) = hash(hk, z)`; the right side answers `O(x)` by the answer recorded for `x`, or a
fresh uniform draw recorded for `x`, `Oeq(x, X)` by the comparison of `X` with the recorded
answer, `false` when `x` has none, and `Ocoll(y, z)` by `y = z`. CryptoVerif bounds the
difference by `#Oeq / |D| + #Ocoll / |D|` per key.

The equivalence holds when the key is the function: this module reads the type of keys as the
functions from messages (a finite type) to `D`, drawn uniformly, and `hash(hk, x)` as `hk x`.
That reading is a definition of the model, not an assumption about an adversary.

## The bound

The shallow games are `romGameL` (the uniform function) and `romGameR` (the lazily sampled
function from the empty table, `roOracle`). For an adversary with at most `qe` comparisons and
no collision test the advantage is at most `qe / |D|` (`rom_adv_le`), in three steps:

* lazy and eager sampling (`run_romOracleR_eq`): the right side is the uniform function `f`
  answering through the set of messages queried at `O`, where a comparison at a message not yet
  queried is `false`;
* up to the first hit (`romAccL_le`, `romAccE_le`): for each `f`, the two oracles differ only at
  a comparison `Oeq(x, f x)` at a message `x` not yet queried at `O`;
* the probability of a hit (`romFlagE_le`): averaged over `f` uniform outside the messages already
  queried, each comparison at a fresh message hits with probability `1 / |D|`.

A collision test is not bounded by CryptoVerif's term `#Ocoll / |D|` against every context: a
context that finds two messages with equal answers of `O` (probability about `#O² / 2|D|`) and
asks `Ocoll` on them distinguishes the sides. The equivalence of this module bounds the
replications at a grade with collision tests by `1` (`romBound`); the FDH model asks none.

## The sides as side packages

The signature roles are given by `RomSyms`: keys encode the functions from `M` to `D`, and the
interpretations of `hash`, of the equalities and of the table symbols decode the arguments that
its parameter `Ok` admits at their types. By default `Ok` admits every value, so that every
argument value, of the expected type or not, is read as a message or a hash value, and the sides
are equivalent against every adversary (`romEquiv`). At a signature of typed primitives
(`PrimSig.toCvSig`) a symbol is the default element of its result type on an ill-typed argument,
where the sides differ (two calls `O(v)` at a value `v` that is not a message: the default hash
value twice on the left, two independent draws on the right); there `Ok` admits the values of
the types, and the sides are equivalent against the typed adversaries of CryptoVerif
(`romEquivTyped`, `GameLang/TypedAdv.lean`). The proofs hold at every admission, for the
adversaries that ask admitted queries along admitted answers (`OracleAdv.SafeQ`).
The left side is the side `romSide` of `Crypto.lean`, whose one-shot game (`Side.game`) draws the
key at the first activation and answers each operation by its returned term. The one-shot game
`romOneShotR` of the right side keeps the table in the cell `0`, as `rfPkg` does
(`GameLang/RandomFunction.lean`):
CryptoVerif's right side reads the earlier answers of `O` by `find` over the arrays of `O`, which
the fragment of side packages (`Pkg.SideB`: no `find`, temporaries read at the call only) does
not have, so the table is kept as a value. The replication of each one-shot game accepts as the
shallow game against the relabelled adversary (`accept_romPkgL`, `accept_romPkgR`), and
`romEquiv` and `romEquivTyped` are the equivalences of side packages built by `CvEquiv.ofReuse`
from the one-shot games, with the bound `romBound`.

The keyed games of the lemma `rom_adv` are `romL`, the lazily sampled random function of core, and
`romR`, the right side of CryptoVerif with `cvGet`, for a query type `M` with decidable equality
only. The test signature of the shallow games (`romTestSig`, `romTestSyms`) is the signature of
the tests of `Lib/ROMTest.lean`.

## Main results

* `romR`, `rom_adv` — CryptoVerif's right side of `rom` with `cvGet`, and its advantage 0 against
  the lazily sampled random function `romL`.
* `RomQ`, `romAnsL`, `romGameL`, `romOracleR`, `romGameR` — the shallow games of `rom`.
* `romAnsE`, `romOracleE`, `run_romOracleR_eq` — the right side as the uniform function through
  the queried set.
* `romFlagOrc`, `romFlagPr`, `romAccL_le`, `romAccE_le` — the flag of a hit and the comparison
  up to it.
* `romFlagE_le` — the expected flag of an adversary with `k` comparisons is at most `k / |D|`.
* `rom_adv_le` — the advantage between the shallow games.
* `RomSyms`, `RomOp`, `romDec`, `romEncA` — a random oracle in a signature, the operations of
  `rom` and the relabelling to the shallow games.
* `romQOk`, `romAOk`, `romAOk_ansL`, `romAOk_of_mem_oracleR` — the admitted queries and answers.
* `romSide_answer_of_ok`, `accept_romPkgL_of_safeQ`, `romBodyR_run_of_ok`,
  `romPkgR_repl_oracle_of_ok`, `accept_romPkgR_of_safeQ`, `romEquiv_adv_le_of_safeQ` — the sides
  and the bound at admitted queries; the statements below are their instances at the default
  admission (`romQOk_every`, `safeQ_every`).
* `romQOk_of_typed`, `safeQ_of_typed`, `romEquivTyped` — `rom` against typed adversaries.
* `romSide`, `romPkgL`, `accept_romPkgL` — the left side and its replication, the uniform
  function.
* `romBodyR`, `romPkgR`, `romBodyR_run`, `romPkgR_repl_oracle`, `accept_romPkgR` — the right
  side, lazy sampling into the table of a cell, and its replication, `romGameR`.
* `romBound`, `romEquiv_adv_le`, `romEquiv` — the bound and `rom` as an equivalence of side
  packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.SquirrelLogic CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

section Lazy

variable (M D : Type) [DecidableEq M] [Fintype D] [Nonempty D]

/-- The right side of `rom`: on the query `m`, `cvGet` looks up an earlier entry at `m` in the
table; without one, a fresh uniform value is entered. -/
noncomputable def romR : KeyedGame M D where
  Key := Unit
  State := List (M × D)
  keyDist := PMF.pure ()
  oracle _ tbl m := (cvGet tbl fun p => decide (p.1 = m)).bind fun o => match o with
    | some p => PMF.pure (p.2, tbl)
    | none => (PMF.uniformFintype D).map fun v => (v, (m, v) :: tbl)
  init := []

variable {M D}

omit [Fintype D] [Nonempty D] in
/-- `find?` on an association list by key, mapped to the second component, is `lookup`. -/
theorem find?_map_snd (tbl : List (M × D)) (m : M) :
    (tbl.find? fun p => decide (p.1 = m)).map Prod.snd = tbl.lookup m := by
  induction tbl with
  | nil => simp
  | cons p tl ih =>
    obtain ⟨m', v⟩ := p
    by_cases h : m' = m
    · subst h; simp
    · have hne : (m == m') = false := beq_false_of_ne (Ne.symm h)
      simp [h, List.lookup_cons, hne, ih]

/-- From a table with distinct keys, the oracle of `romR` is `rfOracle`. -/
theorem romR_oracle_eq (tbl : List (M × D)) (m : M) (hd : (tbl.map Prod.fst).Nodup) :
    (romR M D).oracle () tbl m = rfOracle tbl m := by
  have hget := cvGet_eq_find? tbl Prod.fst m hd
  simp only [romR, hget, PMF.pure_bind]
  have hl := find?_map_snd tbl m
  cases hf : tbl.find? (fun p => decide (p.1 = m)) with
  | some p =>
    rw [hf] at hl
    simp only [Option.map_some] at hl
    simp [rfOracle, ← hl]
  | none =>
    rw [hf] at hl
    simp only [Option.map_none] at hl
    simp [rfOracle, ← hl]

/-- **The random oracle equivalence.** The advantage between `romL` and `romR` is 0, for every
`M` with decidable equality. -/
theorem rom_adv (B : OracleAdv M D Bool) :
    KeyedGame.advantage (romL M D) (romR M D) B = 0 := by
  have hrun := OracleAdv.run_eq_run_of_inv (fun tbl m => rfOracle tbl m)
    (fun tbl m => (romR M D).oracle () tbl m) (fun tbl => (tbl.map Prod.fst).Nodup)
    (fun tbl m hd x hx => by
      simp only [rfOracle] at hx
      split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact hd
      · rename_i h
        simp only [PMF.support_map, Set.mem_image] at hx
        obtain ⟨v, -, rfl⟩ := hx
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hd⟩
        obtain ⟨⟨m', v'⟩, hp, rfl⟩ := List.mem_map.1 hm
        have := List.lookup_eq_none_iff.1 h (m', v') hp
        simp at this)
    (fun tbl m hd => romR_oracle_eq tbl m hd) B ([] : List (M × D)) (by simp)
  have hL : (romL M D).accept B = ((OracleAdv.run rfOracle B []).map Prod.fst) true := by
    simp [KeyedGame.accept, romL, rfKeyedGame]
  have hR : (romR M D).accept B = ((OracleAdv.run rfOracle B []).map Prod.fst) true := by
    change ((PMF.pure ()).bind fun _ =>
      (OracleAdv.run ((romR M D).oracle ()) B []).map Prod.fst) true = _
    rw [PMF.pure_bind]
    exact congrArg (fun p => PMF.map Prod.fst p true) hrun
  rw [KeyedGame.advantage, hL, hR]
  simp [absDiff]

/-- `rom_adv` holds for messages of an infinite type, here `List Bool`. -/
example (D : Type) [Fintype D] [Nonempty D] (B : OracleAdv (List Bool) D Bool) :
    KeyedGame.advantage (romL (List Bool) D) (romR (List Bool) D) B = 0 :=
  rom_adv B

end Lazy

end CatCrypt.GameLang.Lib

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PKE.FOTransformT (extDist extDist_map_pair extDist_empty complete)
open scoped ENNReal

/-! ## The shallow games -/

section Shallow

variable (M D : Type) [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] [Nonempty D]

/-- Queries of `rom`: `O(x)`, `Oeq(x, X)` and `Ocoll(y, z)`. -/
inductive RomQ (M D : Type)
  /-- The hash `O(x)`. -/
  | hash (x : M)
  /-- The comparison `Oeq(x, X)`. -/
  | eq (x : M) (X : D)
  /-- The collision test `Ocoll(y, z)`. -/
  | coll (y z : M)

/-- Answers of `rom`: a hash value or a Boolean. -/
abbrev RomA (D : Type) := D ⊕ Bool

variable {M D}

/-- The answer of the left side of `rom` with the function `f`. -/
def romAnsL (f : M → D) : RomQ M D → RomA D
  | .hash x => .inl (f x)
  | .eq x X => .inr (decide (X = f x))
  | .coll y z => .inr (decide (f y = f z))

variable (M D) in
/-- **The left side of `rom`**: the uniform function, without state. -/
noncomputable def romGameL : KeyedGame (RomQ M D) (RomA D) where
  Key := M → D
  State := Unit
  keyDist := PMF.uniformFintype (M → D)
  oracle f _ d := PMF.pure (romAnsL f d, ())
  init := ()

/-- The oracle of the right side of `rom` on the table `T`: `O` is the lazily sampled random
oracle, `Oeq` compares with the recorded answer (`false` without one), `Ocoll` compares the
messages. -/
noncomputable def romOracleR (T : M → Option D) : RomQ M D → PMF (RomA D × (M → Option D))
  | .hash x => (roOracle T x).map fun p => (.inl p.1, p.2)
  | .eq x X => PMF.pure (.inr ((T x).elim false fun r => decide (X = r)), T)
  | .coll y z => PMF.pure (.inr (decide (y = z)), T)

variable (M D) in
/-- **The right side of `rom`**: lazy sampling from the empty table. -/
noncomputable def romGameR : KeyedGame (RomQ M D) (RomA D) where
  Key := Unit
  State := M → Option D
  keyDist := PMF.pure ()
  oracle _ := romOracleR
  init := emptyTable

/-- The cost of a comparison. -/
def romEqCost : RomQ M D → ℕ
  | .eq .. => 1
  | _ => 0

/-- The cost of a collision test. -/
def romCollCost : RomQ M D → ℕ
  | .coll .. => 1
  | _ => 0

/-! ## The right side through the queried set -/

/-- The answer of the right side of `rom` with the function `f` and the set `R` of messages
queried at `O`: a comparison at a message outside `R` is `false`. -/
def romAnsE (f : M → D) (R : M → Bool) : RomQ M D → RomA D
  | .hash x => .inl (f x)
  | .eq x X => .inr (R x && decide (X = f x))
  | .coll y z => .inr (decide (y = z))

/-- The queried set after a query. -/
def romNext (R : M → Bool) : RomQ M D → M → Bool
  | .hash x => Function.update R x true
  | _ => R

/-- The right side of `rom` with the function `f`, on the queried set. -/
noncomputable def romOracleE (f : M → D) (R : M → Bool) (d : RomQ M D) :
    PMF (RomA D × (M → Bool)) :=
  PMF.pure (romAnsE f R d, romNext R d)

omit [DecidableEq D] in
/-- A bind over `extDist T` of a function of the value at a message recorded in `T`. -/
theorem extDist_bind_of_some {β : Type} (T : M → Option D) (x : M) (r : D) (hT : T x = some r)
    (F : D → (M → D) → PMF β) :
    (extDist T).bind (fun f => F (f x) f) = (extDist T).bind (F r) := by
  simp only [extDist, PMF.bind_map, Function.comp_def, complete, hT, Option.getD_some]

omit [DecidableEq D] in
/-- A bind over `extDist T` of a function of the value at a message missing from `T`: the value
is drawn uniformly and recorded. -/
theorem extDist_bind_of_none {β : Type} (T : M → Option D) (x : M) (hT : T x = none)
    (F : D → (M → D) → PMF β) :
    (extDist T).bind (fun f => F (f x) f) =
      (PMF.uniformFintype D).bind fun r => (extDist (Function.update T x (some r))).bind (F r) := by
  have h := extDist_map_pair T x hT
  calc (extDist T).bind (fun f => F (f x) f)
      = ((extDist T).map fun f => (f x, f)).bind fun p => F p.1 p.2 := by
        rw [PMF.bind_map]; rfl
    _ = _ := by
        rw [h, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def]

/-- **The right side through the queried set.** A run against the right side of `rom` from the
table `T` has the output distribution of a run against `romOracleE f` from the messages recorded
in `T`, for `f` uniform outside `T` and agreeing with `T` on it. -/
theorem run_romOracleR_eq {β : Type} (B : OracleAdv (RomQ M D) (RomA D) β) (T : M → Option D) :
    (OracleAdv.run romOracleR B T).map Prod.fst =
      (extDist T).bind fun f =>
        (OracleAdv.run (romOracleE f) B (fun x => (T x).isSome)).map Prod.fst := by
  induction B generalizing T with
  | ret b => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
    exact PMF.bind_comm _ _ _
  | query d k ih =>
    simp only [OracleAdv.run_query, romOracleE, PMF.pure_bind, PMF.map_bind]
    cases d with
    | hash x =>
      cases hT : T x with
      | some r =>
        have hR : Function.update (fun y => (T y).isSome) x true = fun y => (T y).isSome := by
          funext y
          by_cases hy : y = x
          · subst hy
            simp [hT]
          · simp [Function.update_of_ne hy]
        simp only [romOracleR, roOracle, hT, PMF.pure_map, PMF.pure_bind, romAnsE, romNext, hR]
        rw [ih]
        exact (extDist_bind_of_some T x r hT
          (fun v f => (OracleAdv.run (romOracleE f) (k (.inl v)) fun y => (T y).isSome).map
            Prod.fst)).symm
      | none =>
        simp only [romOracleR, roOracle, hT, PMF.map_comp, Function.comp_def, PMF.bind_map,
          romAnsE, romNext, ih]
        rw [extDist_bind_of_none T x hT
          (fun v f => (OracleAdv.run (romOracleE f) (k (.inl v))
            (Function.update (fun y => (T y).isSome) x true)).map Prod.fst)]
        refine congrArg _ (funext fun r => ?_)
        have hR : (fun y => (Function.update T x (some r) y).isSome) =
            Function.update (fun y => (T y).isSome) x true := by
          funext y
          by_cases hy : y = x
          · subst hy
            simp
          · simp [Function.update_of_ne hy]
        rw [hR]
    | eq x X =>
      cases hT : T x with
      | some r =>
        simp only [romOracleR, hT, Option.elim, PMF.pure_bind, romAnsE, romNext, ih,
          Option.isSome_some, Bool.true_and]
        exact (extDist_bind_of_some T x r hT
          (fun v f => (OracleAdv.run (romOracleE f) (k (.inr (decide (X = v))))
            fun y => (T y).isSome).map Prod.fst)).symm
      | none =>
        simp only [romOracleR, hT, Option.elim, PMF.pure_bind, romAnsE, romNext, ih,
          Option.isSome_none, Bool.false_and]
    | coll y z =>
      simp only [romOracleR, PMF.pure_bind, romAnsE, romNext, ih]

/-! ## Up to the first hit -/

/-- A hit: a comparison `Oeq(x, f x)` at a message `x` outside the queried set. -/
def romHit (f : M → D) (R : M → Bool) : RomQ M D → Bool
  | .eq x X => !R x && decide (X = f x)
  | _ => false

/-- The right side of `rom` through the queried set, with a flag set by a hit. -/
noncomputable def romFlagOrc (f : M → D) (st : (M → Bool) × Bool) (d : RomQ M D) :
    PMF (RomA D × ((M → Bool) × Bool)) :=
  PMF.pure (romAnsE f st.1 d, (romNext st.1 d, st.2 || romHit f st.1 d))

/-- The probability that the flag of a hit is set in a run from the queried set `R`, from the
flag `fl`. -/
noncomputable def romFlagPr (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool) (R : M → Bool)
    (fl : Bool) : ℝ≥0∞ :=
  (OracleAdv.run (romFlagOrc f) B (R, fl)).map (fun r => r.2.2) true

/-- The probability that `B` outputs `true` against the left side of `rom` with `f`. -/
noncomputable def romAccL (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (fun (_ : Unit) d => PMF.pure (romAnsL f d, ())) B ()).map Prod.fst true

/-- The probability that `B` outputs `true` against the right side of `rom` with `f`, from the
queried set `R`. -/
noncomputable def romAccE (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool)
    (R : M → Bool) : ℝ≥0∞ :=
  (OracleAdv.run (romOracleE f) B R).map Prod.fst true

omit [Fintype M] [Fintype D] [Nonempty D] in
/-- A set flag stays set. -/
theorem romFlagPr_true (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool) (R : M → Bool) :
    romFlagPr f B R true = 1 := by
  induction B generalizing R with
  | ret _ => simp [romFlagPr, PMF.pure_map]
  | rand p k ih =>
    simp only [romFlagPr, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    simp only [ih, mul_one, PMF.tsum_coe]
  | query d k ih =>
    simp only [romFlagPr, OracleAdv.run_query, romFlagOrc, Bool.true_or, PMF.pure_bind] at ih ⊢
    exact ih _ _

omit [Fintype M] [Fintype D] [Nonempty D] in
theorem romFlagPr_query (f : M → D) (d : RomQ M D)
    (k : RomA D → OracleAdv (RomQ M D) (RomA D) Bool) (R : M → Bool) (fl : Bool) :
    romFlagPr f (.query d k) R fl =
      romFlagPr f (k (romAnsE f R d)) (romNext R d) (fl || romHit f R d) := by
  simp [romFlagPr, OracleAdv.run_query, romFlagOrc, PMF.pure_bind]

omit [Fintype M] [DecidableEq M] [Fintype D] [Nonempty D] in
theorem romAccL_query (f : M → D) (d : RomQ M D)
    (k : RomA D → OracleAdv (RomQ M D) (RomA D) Bool) :
    romAccL f (.query d k) = romAccL f (k (romAnsL f d)) := by
  simp [romAccL, OracleAdv.run_query, PMF.pure_bind]

omit [Fintype M] [Fintype D] [Nonempty D] in
theorem romAccE_query (f : M → D) (d : RomQ M D)
    (k : RomA D → OracleAdv (RomQ M D) (RomA D) Bool) (R : M → Bool) :
    romAccE f (.query d k) R = romAccE f (k (romAnsE f R d)) (romNext R d) := by
  simp [romAccE, OracleAdv.run_query, romOracleE, PMF.pure_bind]

omit [Fintype M] [Fintype D] [Nonempty D] in
/-- **Up to the first hit.** For each function `f` and an adversary without collision tests, the
left side and the right side through the queried set accept within the probability of a hit of
each other. -/
theorem romAcc_le (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool)
    (hB : B.IsQueryBoundBy romCollCost 0) : ∀ R,
    romAccL f B ≤ romAccE f B R + romFlagPr f B R false ∧
      romAccE f B R ≤ romAccL f B + romFlagPr f B R false := by
  induction B with
  | ret r => intro R; simp [romAccL, romAccE, PMF.pure_map]
  | rand p k ih =>
    intro R
    simp only [romAccL, romAccE, romFlagPr, OracleAdv.run_rand, PMF.map_bind,
      PMF.bind_apply] at ih ⊢
    constructor
    · rw [← tsum_add]
      refine tsum_le_tsum fun b => ?_
      rw [← mul_add]
      gcongr
      exact (ih b (hB b) R).1
    · rw [← tsum_add]
      refine tsum_le_tsum fun b => ?_
      rw [← mul_add]
      gcongr
      exact (ih b (hB b) R).2
  | query d k ih =>
    intro R
    cases d with
    | hash x =>
      have hk := fun a => ih a (by simpa [romCollCost] using hB.2 a)
      rw [romAccL_query, romAccE_query, romFlagPr_query]
      simp only [romAnsL, romAnsE, romHit, Bool.or_false]
      exact hk _ _
    | eq x X =>
      have hk := fun a => ih a (by simpa [romCollCost] using hB.2 a)
      by_cases hhit : R x = false ∧ X = f x
      · have hF : romFlagPr f (.query (.eq x X) k) R false = 1 := by
          rw [romFlagPr_query]
          simp only [romHit, hhit.1, hhit.2, Bool.not_false, decide_true, Bool.and_self,
            Bool.false_or]
          exact romFlagPr_true f _ _
        rw [hF]
        exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
      · have hans : romAnsE f R (.eq x X) = romAnsL f (.eq x X) := by
          simp only [romAnsE, romAnsL]
          cases hR : R x <;> simp_all
        have hh : romHit f R (.eq x X) = false := by
          simp only [romHit]
          cases hR : R x <;> simp_all
        rw [romAccL_query, romAccE_query, romFlagPr_query, hans, hh, Bool.or_false]
        exact hk _ _
    | coll y z => exact absurd hB.1 (by simp [romCollCost])

/-! ## The probability of a hit -/

/-- The expected flag of a hit, for `f` uniform outside the table `T` and agreeing with `T` on
it, from the messages recorded in `T`. -/
noncomputable def romFlagE (T : M → Option D) (B : OracleAdv (RomQ M D) (RomA D) Bool) : ℝ≥0∞ :=
  ∑' f, extDist T f * romFlagPr f B (fun x => (T x).isSome) false

omit [DecidableEq D] in
/-- The value at a message missing from `T` of a function drawn from `extDist T` is uniform. -/
theorem extDist_map_apply_of_none (T : M → Option D) (x : M) (hT : T x = none) :
    (extDist T).map (fun f => f x) = PMF.uniformFintype D := by
  have h := congrArg (PMF.map Prod.fst) (extDist_map_pair T x hT)
  rw [PMF.map_comp, PMF.map_bind] at h
  have hc : ∀ a : D, (extDist (Function.update T x (some a))).map (fun _ => a) = PMF.pure a :=
    fun a => PMF.map_const _ _
  simp only [PMF.map_comp, Function.comp_def, hc] at h
  exact h.trans (PMF.bind_pure _)

/-- The expected flag of a hit as the probability of a bind over `extDist T`. -/
theorem romFlagE_eq_bind (T : M → Option D) (B : OracleAdv (RomQ M D) (RomA D) Bool) :
    romFlagE T B = ((extDist T).bind fun f =>
      (OracleAdv.run (romFlagOrc f) B (fun x => (T x).isSome, false)).map fun r => r.2.2) true := by
  rw [PMF.bind_apply]
  rfl

/-- **The probability of a hit.** For `f` uniform outside the table `T`, the flag of a hit of an
adversary with at most `k` comparisons is set with probability at most `k / |D|`. -/
theorem romFlagE_le (B : OracleAdv (RomQ M D) (RomA D) Bool) : ∀ (k : ℕ) (T : M → Option D),
    B.IsQueryBoundBy romEqCost k → romFlagE T B ≤ k / Fintype.card D := by
  induction B with
  | ret b =>
    intro k T _
    simp [romFlagE, romFlagPr, PMF.pure_map]
  | rand p c ih =>
    intro k T hB
    rw [romFlagE_eq_bind]
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_apply]
    calc ∑' b, p b * ((extDist T).bind fun f =>
          (OracleAdv.run (romFlagOrc f) (c b) (fun x => (T x).isSome, false)).map
            fun r => r.2.2) true
        = ∑' b, p b * romFlagE T (c b) := by simp only [romFlagE_eq_bind]
      _ ≤ ∑' b, p b * ((k : ℝ≥0∞) / Fintype.card D) :=
          tsum_le_tsum fun b => by gcongr; exact ih b k T (hB b)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d c ih =>
    intro k T hB
    cases d with
    | hash x =>
      have hc : ∀ a, (c a).IsQueryBoundBy romEqCost k := fun a => by
        simpa [romEqCost] using hB.2 a
      rw [romFlagE_eq_bind]
      simp only [OracleAdv.run_query, romFlagOrc, PMF.pure_bind, romAnsE, romNext, romHit,
        Bool.or_false]
      cases hT : T x with
      | some r =>
        have hR : Function.update (fun y => (T y).isSome) x true = fun y => (T y).isSome := by
          funext y
          by_cases hy : y = x
          · subst hy
            simp [hT]
          · simp [Function.update_of_ne hy]
        rw [hR, extDist_bind_of_some T x r hT (fun v f =>
          (OracleAdv.run (romFlagOrc f) (c (.inl v)) (fun y => (T y).isSome, false)).map
            fun r => r.2.2), ← romFlagE_eq_bind]
        exact ih _ k T (hc _)
      | none =>
        rw [extDist_bind_of_none T x hT (fun v f =>
          (OracleAdv.run (romFlagOrc f) (c (.inl v))
            (Function.update (fun y => (T y).isSome) x true, false)).map fun r => r.2.2),
          PMF.bind_apply]
        have hR : ∀ r, Function.update (fun y => (T y).isSome) x true =
            fun y => (Function.update T x (some r) y).isSome := fun r => by
          funext y
          by_cases hy : y = x
          · subst hy
            simp
          · simp [Function.update_of_ne hy]
        calc ∑' r, PMF.uniformFintype D r * ((extDist (Function.update T x (some r))).bind
              fun f => (OracleAdv.run (romFlagOrc f) (c (.inl r))
                (Function.update (fun y => (T y).isSome) x true, false)).map fun r => r.2.2) true
            = ∑' r, PMF.uniformFintype D r *
                romFlagE (Function.update T x (some r)) (c (.inl r)) := by
              simp only [romFlagE_eq_bind, ← hR]
          _ ≤ ∑' r, PMF.uniformFintype D r * ((k : ℝ≥0∞) / Fintype.card D) :=
              tsum_le_tsum fun r => by gcongr; exact ih _ k _ (hc _)
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | eq x X =>
      obtain ⟨hk1, hc⟩ := hB
      simp only [romEqCost] at hk1 hc
      cases hT : T x with
      | some r =>
        rw [romFlagE_eq_bind]
        simp only [OracleAdv.run_query, romFlagOrc, PMF.pure_bind, romAnsE, romNext, romHit, hT,
          Option.isSome_some, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        rw [extDist_bind_of_some T x r hT (fun v f =>
          (OracleAdv.run (romFlagOrc f) (c (.inr (decide (X = v)))) (fun y => (T y).isSome,
            false)).map fun r => r.2.2), ← romFlagE_eq_bind]
        refine (ih _ (k - 1) T (hc _)).trans ?_
        gcongr
        exact_mod_cast Nat.sub_le k 1
      | none =>
        have hstep : ∀ f, romFlagPr f (.query (.eq x X) c) (fun y => (T y).isSome) false ≤
            (if X = f x then 1 else 0) +
              romFlagPr f (c (.inr false)) (fun y => (T y).isSome) false := by
          intro f
          rw [romFlagPr_query]
          simp only [romAnsE, romNext, romHit, hT, Option.isSome_none, Bool.false_and,
            Bool.not_false, Bool.true_and, Bool.false_or]
          by_cases hX : X = f x
          · simp only [hX, decide_true, ↓reduceIte, romFlagPr_true]
            exact le_self_add
          · simp [hX]
        have hhit : ∑' f, extDist T f * (if X = f x then 1 else 0) =
            1 / (Fintype.card D : ℝ≥0∞) := by
          have h := congrArg (fun μ : PMF D => μ X) (extDist_map_apply_of_none T x hT)
          simp only [PMF.map_apply, PMF.uniformFintype_apply] at h
          rw [one_div, ← h]
          refine tsum_congr fun f => ?_
          split_ifs <;> simp
        calc romFlagE T (.query (.eq x X) c)
            ≤ ∑' f, extDist T f * ((if X = f x then 1 else 0) +
                romFlagPr f (c (.inr false)) (fun y => (T y).isSome) false) :=
              tsum_le_tsum fun f => by gcongr; exact hstep f
          _ = 1 / (Fintype.card D : ℝ≥0∞) + romFlagE T (c (.inr false)) := by
              simp only [mul_add, tsum_add, hhit, romFlagE]
          _ ≤ 1 / (Fintype.card D : ℝ≥0∞) + ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card D := by
              gcongr; exact ih _ (k - 1) T (hc _)
          _ = _ := by
              rw [ENNReal.div_add_div_same, ← Nat.cast_one, ← Nat.cast_add,
                Nat.add_sub_cancel' hk1]
    | coll y z =>
      have hc : ∀ a, (c a).IsQueryBoundBy romEqCost k := fun a => by
        simpa [romEqCost] using hB.2 a
      have h : ∀ f, romFlagPr f (.query (.coll y z) c) (fun y => (T y).isSome) false =
          romFlagPr f (c (.inr (decide (y = z)))) (fun y => (T y).isSome) false := fun f => by
        rw [romFlagPr_query]
        rfl
      simp only [romFlagE, h]
      exact ih _ k T (hc _)

/-- **The `rom` equivalence of the shallow games.** The advantage of an adversary with at most
`k` comparisons and no collision test between the uniform function and lazy sampling is at most
`k / |D|`. -/
theorem rom_adv_le (B : OracleAdv (RomQ M D) (RomA D) Bool) (k : ℕ)
    (hEq : B.IsQueryBoundBy romEqCost k) (hColl : B.IsQueryBoundBy romCollCost 0) :
    KeyedGame.advantage (romGameL M D) (romGameR M D) B ≤ k / Fintype.card D := by
  have hL : (romGameL M D).accept B =
      ∑' f, PMF.uniformFintype (M → D) f * romAccL f B := by
    rw [KeyedGame.accept, PMF.bind_apply]
    rfl
  have hR : (romGameR M D).accept B =
      ∑' f, PMF.uniformFintype (M → D) f * romAccE f B (fun _ => false) := by
    rw [KeyedGame.accept]
    simp only [romGameR, PMF.pure_bind]
    rw [run_romOracleR_eq B emptyTable, extDist_empty, PMF.bind_apply]
    rfl
  have hF : ∑' f, PMF.uniformFintype (M → D) f * romFlagPr f B (fun _ => false) false ≤
      k / Fintype.card D := by
    have h := romFlagE_le B k emptyTable hEq
    rw [romFlagE, extDist_empty] at h
    exact h
  have hsplit : ∀ a : (M → D) → ℝ≥0∞,
      ∑' f, PMF.uniformFintype (M → D) f * (a f + romFlagPr f B (fun _ => false) false) ≤
        ∑' f, PMF.uniformFintype (M → D) f * a f + k / Fintype.card D := fun a => by
    simp only [mul_add, tsum_add]
    gcongr
  have h1 : (romGameL M D).accept B ≤ (romGameR M D).accept B + k / Fintype.card D := by
    rw [hL, hR]
    refine le_trans (tsum_le_tsum fun f => ?_) (hsplit _)
    gcongr
    exact (romAcc_le f B hColl _).1
  have h2 : (romGameR M D).accept B ≤ (romGameL M D).accept B + k / Fintype.card D := by
    rw [hL, hR]
    refine le_trans (tsum_le_tsum fun f => ?_) (hsplit _)
    gcongr
    exact (romAcc_le f B hColl _).2
  rw [KeyedGame.advantage]
  exact max_le (tsub_le_iff_left.2 h1) (tsub_le_iff_left.2 h2)

end Shallow

/-! ## `rom` in a signature -/

/-- **A random oracle from `M` to `D` in the signature `S`.** Type codes of keys, messages,
hash values and tables; the encoding of keys (functions from `M` to `D`, drawn uniformly) and of
hash values, the decodings of messages, hash values and tables (partial functions from `M` to
`D`); the function symbols `hash(hk, x)`, the equalities of hash values and of messages, the
constant `false`, and `mem(t, x)`, `lookup(t, x)`, `cons(x, r, t)` and the empty table, with their
interpretations. Hash values are drawn uniformly.

The interpretations are asked at the arguments `Ok` admits at their types: by default every
value (`fun _ _ => True`), so that every argument value, of the expected type or not, is read as
a message or a hash value; at a signature of typed primitives (`PrimSig.toCvSig`), where a
symbol is the default element of its result type on ill-typed arguments, the values of the
types (`fun v t => v.1 = t`), against typed adversaries (`OracleAdv.Typed`). The encodings of
hash values and of Booleans, the extended and the empty table are admitted at their types. -/
structure RomSyms (S : CvSig) (M D : Type) [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
    [Nonempty D] (Ok : Val S → S.Ty → Prop := fun _ _ => True) where
  /-- The type of keys. -/
  hkTy : S.Ty
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of hash values. -/
  dTy : S.Ty
  /-- The type of tables. -/
  tabTy : S.Ty
  /-- The encoding of keys, the functions from messages to hash values. -/
  hkVal : (M → D) → Val S
  /-- The message of a value. -/
  mOf : Val S → M
  /-- The hash value of a value. -/
  dOf : Val S → D
  /-- The encoding of hash values. -/
  encD : D → Val S
  /-- The table of a value. -/
  tabOf : Val S → M → Option D
  /-- Keys are drawn uniformly. -/
  dist_hk : (S.dist hkTy).map (Sigma.mk hkTy) = (PMF.uniformFintype (M → D)).map hkVal
  /-- Hash values are drawn uniformly. -/
  dist_d : (S.dist dTy).map (fun v => dOf ⟨dTy, v⟩) = PMF.uniformFintype D
  /-- A drawn hash value is the encoding of its hash value. -/
  encD_dOf : ∀ v : S.Car dTy, encD (dOf ⟨dTy, v⟩) = ⟨dTy, v⟩
  /-- The hash value of an encoding. -/
  dOf_encD : ∀ d, dOf (encD d) = d
  /-- The keyed hash. -/
  hashFn : S.Fn
  /-- The equality of hash values. -/
  eqDFn : S.Fn
  /-- The equality of messages. -/
  eqMFn : S.Fn
  /-- The constant `false`. -/
  falseFn : S.Fn
  /-- Whether a message is in a table. -/
  memFn : S.Fn
  /-- The recorded hash value of a message. -/
  lookupFn : S.Fn
  /-- The table extended by an entry. -/
  consFn : S.Fn
  /-- The empty table. -/
  emptyFn : S.Fn
  /-- `hash(hk, x)` is the key applied to the message of `x`. -/
  interp_hash : ∀ f v, Ok v mTy → S.interp hashFn [hkVal f, v] = encD (f (mOf v))
  /-- The equality of hash values compares the hash values of its arguments. -/
  interp_eqD : ∀ v w, Ok v dTy → Ok w dTy →
    S.interp eqDFn [v, w] = S.boolVal (decide (dOf v = dOf w))
  /-- The equality of messages compares the messages of its arguments. -/
  interp_eqM : ∀ v w, Ok v mTy → Ok w mTy →
    S.interp eqMFn [v, w] = S.boolVal (decide (mOf v = mOf w))
  /-- The constant `false`. -/
  interp_false : S.interp falseFn [] = S.boolVal false
  /-- `mem(t, x)` is true exactly when the message of `x` is recorded in `t`. -/
  interp_mem : ∀ t x, Ok t tabTy → Ok x mTy →
    (S.interp memFn [t, x] = S.boolVal true ↔ (tabOf t (mOf x)).isSome)
  /-- `lookup(t, x)` is the recorded hash value of the message of `x`. -/
  interp_lookup : ∀ t x r, Ok t tabTy → Ok x mTy → tabOf t (mOf x) = some r →
    S.interp lookupFn [t, x] = encD r
  /-- `cons(x, r, t)` is `t` with the message of `x` recorded at the hash value of `r`. -/
  interp_cons : ∀ x r t, Ok x mTy → Ok r dTy → Ok t tabTy →
    tabOf (S.interp consFn [x, r, t]) = Function.update (tabOf t) (mOf x) (some (dOf r))
  /-- The empty table records no message. -/
  tabOf_empty : tabOf (S.interp emptyFn []) = fun _ => none
  /-- The encodings of hash values are admitted. -/
  ok_encD : ∀ d, Ok (encD d) dTy := by intros; trivial
  /-- The Booleans are admitted. -/
  ok_bool : ∀ b, Ok (S.boolVal b) S.boolTy := by intros; trivial
  /-- An extended table is admitted. -/
  ok_cons : ∀ x r t, Ok x mTy → Ok r dTy → Ok t tabTy → Ok (S.interp consFn [x, r, t]) tabTy := by
    intros; trivial
  /-- The empty table is admitted. -/
  ok_empty : Ok (S.interp emptyFn []) tabTy := by trivial

/-- The operations of `rom`: the hash, the comparison and the collision test. -/
inductive RomOp
  /-- `O(x)`. -/
  | O
  /-- `Oeq(x, X)`. -/
  | Oeq
  /-- `Ocoll(y, z)`. -/
  | Ocoll
  deriving DecidableEq

/-- All operations of `rom`. -/
def romOps : List RomOp := [.O, .Oeq, .Ocoll]

/-- Every operation of `rom` is in `romOps`. -/
theorem mem_romOps (o : RomOp) : o ∈ romOps := by
  cases o <;> simp [romOps]

/-- The argument variables of the operations of `rom`, distinct across operations, from the key
`0` and from the draw `2`. -/
def romVars : RomOp → List Var
  | .O => [1]
  | .Oeq => [3, 4]
  | .Ocoll => [5, 6]

/-- The argument variables of two distinct operations are disjoint. -/
theorem romVars_disjoint {o o' : RomOp} (h : o ≠ o') {b : Var} (hb : b ∈ romVars o) :
    b ∉ romVars o' := by
  cases o <;> cases o' <;> simp_all [romVars] <;> grind

/-- The argument variables are not the draw `2`. -/
theorem romVars_ne_two (o : RomOp) (b : Var) (hb : b ∈ romVars o) : b ≠ 2 := by
  cases o <;> simp [romVars] at hb <;> grind

section Admitted

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] {Ok : Val S → S.Ty → Prop} (Y : RomSyms S M D Ok)

/-- The argument types of the operations of `rom`. -/
def romArgTy : RomOp → List S.Ty
  | .O => [Y.mTy]
  | .Oeq => [Y.mTy, Y.dTy]
  | .Ocoll => [Y.mTy, Y.mTy]

/-- The result types of the operations of `rom`. -/
def romResTy : RomOp → List S.Ty
  | .O => [Y.dTy]
  | .Oeq | .Ocoll => [S.boolTy]

/-- The query of the shallow games asked by an operation on argument values. -/
def romDec : RomOp × List (Val S) → RomQ M D
  | (.O, vs) => .hash (Y.mOf (vs.getD 0 S.dfltVal))
  | (.Oeq, vs) => .eq (Y.mOf (vs.getD 0 S.dfltVal)) (Y.dOf (vs.getD 1 S.dfltVal))
  | (.Ocoll, vs) => .coll (Y.mOf (vs.getD 0 S.dfltVal)) (Y.mOf (vs.getD 1 S.dfltVal))

/-- The answer of the shallow games as a list of values. -/
def romEncA : RomA D → List (Val S)
  | .inl d => [Y.encD d]
  | .inr b => [S.boolVal b]

/-- The queries whose arguments `Ok` admits at the argument types of their operation. -/
def romQOk : RomOp × List (Val S) → Prop
  | (.O, vs) => Ok (vs.getD 0 S.dfltVal) Y.mTy
  | (.Oeq, vs) => Ok (vs.getD 0 S.dfltVal) Y.mTy ∧ Ok (vs.getD 1 S.dfltVal) Y.dTy
  | (.Ocoll, vs) => Ok (vs.getD 0 S.dfltVal) Y.mTy ∧ Ok (vs.getD 1 S.dfltVal) Y.mTy

/-- The answers that `Ok` admits at the result types of their operation. -/
def romAOk (d : RomOp × List (Val S)) (r : List (Val S)) : Prop :=
  List.Forall₂ Ok r (romResTy Y d.1)

/-- An answer of the shallow games of the shape of the query is admitted: a hash value for
`O(x)`, a Boolean for the comparisons. -/
theorem romAOk_encA (d : RomOp × List (Val S)) (x : RomA D)
    (hx : (d.1 = .O ∧ x.isLeft) ∨ (d.1 ≠ .O ∧ x.isRight)) : romAOk Y d (romEncA Y x) := by
  rcases d with ⟨o, vs⟩
  rcases x with x | b <;> cases o <;> simp_all [romAOk, romEncA, romResTy, Y.ok_encD, Y.ok_bool]

/-- The answer of the left side has the shape of its query. -/
theorem romAOk_ansL (f : M → D) (d : RomOp × List (Val S)) :
    romAOk Y d (romEncA Y (romAnsL f (romDec Y d))) := by
  refine romAOk_encA Y d _ ?_
  rcases d with ⟨o, vs⟩
  cases o <;> simp [romAnsL, romDec]

/-- The answers of the lazily sampled function have the shape of their query. -/
theorem romAOk_of_mem_oracleR (T : M → Option D) (d : RomOp × List (Val S))
    (x : RomA D × (M → Option D)) (hx : x ∈ (romOracleR T (romDec Y d)).support) :
    romAOk Y d (romEncA Y x.1) := by
  refine romAOk_encA Y d _ ?_
  rcases d with ⟨o, vs⟩
  cases o <;> simp only [romDec, romOracleR, PMF.support_map, PMF.support_pure,
    Set.mem_image, Set.mem_singleton_iff] at hx
  · obtain ⟨p, -, rfl⟩ := hx
    simp
  · subst hx
    simp
  · subst hx
    simp

/-! ## The left side -/

/-- **The left side of `rom`** as a side: the key `0`, `O(x)` returns `hash(hk, x)`,
`Oeq(x, X)` returns `X = hash(hk, x)` and `Ocoll(y, z)` returns `hash(hk, y) = hash(hk, z)`. -/
def romSide : Side S RomOp where
  keys := [(0, Y.hkTy)]
  args := romVars
  res
    | .O => [.app Y.hashFn [.var 0 [], .var 1 []]]
    | .Oeq => [.app Y.eqDFn [.var 4 [], .app Y.hashFn [.var 0 [], .var 3 []]]]
    | .Ocoll => [.app Y.eqDFn [.app Y.hashFn [.var 0 [], .var 5 []],
        .app Y.hashFn [.var 0 [], .var 6 []]]]

/-- The left side meets the side conditions of its package. -/
theorem romSide_toPkgOk : (romSide Y).toPkgOk romOps = true := rfl

/-- **The one-shot game of the left side of `rom`**: the one-shot game of the side `romSide`. -/
def romOneShotL : Game S (slotIface S RomOp fun _ => 1) :=
  (romSide Y).game romOps (romArgTy Y)

/-- The package of the left side of `rom`: the replication of its one-shot game. -/
def romPkgL (nq : RomOp → ParamId) (q : RomOp → ℕ) : Game S (slotIface S RomOp q) :=
  (romOneShotL Y).reuse q 0 nq

/-- The package of the left side of `rom` is the package of the side `romSide`. -/
theorem romPkgL_eq (nq : RomOp → ParamId) (q : RomOp → ℕ) :
    romPkgL Y nq q = (romSide Y).toPkg romOps (romArgTy Y) nq q :=
  Side.reuse_game _ _ _ _ _

/-- The replications of the one-shot game of the left side of `rom` are side packages. -/
theorem romOneShotL_sideB (q : RomOp → ℕ) (nq : RomOp → ParamId) :
    ((romOneShotL Y).reuse q 0 nq).SideB = true := by
  rw [romOneShotL, Side.reuse_game]
  exact Side.sideB_toPkg _ _ _ _ _ (romSide_toPkgOk Y)

/-- The replications of the one-shot game of the left side of `rom` declare every operation. -/
theorem romOneShotL_sideDecl (nq : RomOp → ParamId) (o : RomOp) :
    (OSet.sideDecl? o ((romOneShotL Y).reuse 0 0 nq).oracles).isSome = true := by
  rw [romOneShotL, Side.reuse_game]
  change (OSet.sideDecl? o ((romSide Y).oset (romArgTy Y) nq 0 romOps)).isSome = true
  rw [Side.sideDecl?_oset _ _ _ 0 o romOps (mem_romOps o)]

/-- The keys of the left side are distributed as the uniform function. -/
theorem keyListDist_romSide :
    keyListDist (romSide Y).keys = (PMF.uniformFintype (M → D)).map fun f => [Y.hkVal f] := by
  have h : (PMF.uniformFintype (M → D)).map (fun f => [Y.hkVal f]) =
      ((PMF.uniformFintype (M → D)).map Y.hkVal).map fun v => [v] := by
    rw [PMF.map_comp]
    rfl
  rw [h, ← Y.dist_hk, PMF.map_comp]
  simp only [romSide, keyListDist, PMF.pure_map]
  rfl

/-- The left side answers an admitted query as the uniform function. -/
theorem romSide_answer_of_ok (f : M → D) (e : RomOp × List (Val S)) (he : romQOk Y e) :
    (romSide Y).answer [Y.hkVal f] e.1 e.2 = romEncA Y (romAnsL f (romDec Y e)) := by
  rcases e with ⟨o, vs⟩
  cases o <;> rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
    simp only [romQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at he <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, romSide, romVars, Exp.evalList, Exp.eval,
      Mem.env, Mem.write, Mem.empty, Function.update_apply, Y.interp_hash, Y.interp_eqD,
      Y.dOf_encD, Y.ok_encD, he, romEncA, romAnsL, romDec]

/-- **The replication of the left side of `rom` is the uniform function, at admitted queries.**
At a grade within the replication parameters, it accepts every adversary within the grade whose
queries along admitted answers are admitted as `romGameL` accepts the adversary with its queries
decoded by `romDec` and its answers encoded by `romEncA`. -/
theorem accept_romPkgL_of_safeQ {nq : RomOp → ParamId} {q : RomOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hB' : B.SafeQ (romQOk Y) (romAOk Y) fun _ => True) :
    ((romPkgL Y nq q).repl ρ dflt).accept B =
      (romGameL M D).accept (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B) := by
  rw [romPkgL_eq, Side.accept_toPkg _ _ _ _ _ _ hρ mem_romOps (romSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, keyListDist_romSide Y, PMF.bind_map,
    Function.comp_def, OracleAdv.run_mapQueryAnswer]
  congr 2
  funext f
  refine OracleAdv.run_map_fst_eq_of_safeQ _ _ (fun e => (romSide Y).answer [Y.hkVal f] e.1 e.2)
    (fun e => romEncA Y (romAnsL f (romDec Y e))) (fun _ _ => rfl) ?_ ?_ B hB' _ _
  · intro st e
    rw [show (romGameL M D).oracle f st (romDec Y e) = PMF.pure (romAnsL f (romDec Y e), st) from
      rfl, PMF.pure_map]
  · intro e he
    refine ⟨romSide_answer_of_ok Y f e he, ?_⟩
    rw [romSide_answer_of_ok Y f e he]
    exact romAOk_ansL Y f e

/-! ## The right side -/

/-- The argument variable `a` read at the call index. -/
def romArg (a : Var) : Exp S := .var a [.idx 0]

/-- **The bodies of the right side of `rom`.** `O(x)` returns the hash value recorded for `x` in
the table of the cell `0`, or draws `r`, records it for `x` and returns it; `Oeq(x, X)` compares
`X` with the hash value recorded for `x`, `false` without one; `Ocoll(y, z)` returns `y = z`. -/
def romBodyR : RomOp → Body S (ImpSig.empty S)
  | .O => .ite (.app Y.memFn [.cell 0, romArg 1])
      (.ret [.app Y.lookupFn [.cell 0, romArg 1]] 0)
      (.sample 2 Y.dTy
        (.setCell 0 (.app Y.consFn [romArg 1, romArg 2, .cell 0]) (.ret [romArg 2] 0)))
  | .Oeq => .ite (.app Y.memFn [.cell 0, romArg 3])
      (.ret [.app Y.eqDFn [romArg 4, .app Y.lookupFn [.cell 0, romArg 3]]] 0)
      (.ret [.app Y.falseFn []] 0)
  | .Ocoll => .ret [.app Y.eqMFn [romArg 5, romArg 6]] 0

/-- The argument declarations of an operation of `rom`. -/
def romArgs (o : RomOp) : List (Var × S.Ty) := (romVars o).zip (romArgTy Y o)

/-- The argument variables of the declaration of an operation of `rom` are `romVars`. -/
theorem romArgs_fst (o : RomOp) : (romArgs Y o).map Prod.fst = romVars o := by
  cases o <;> rfl

/-- The one-shot oracle set of the right side of `rom` over the operations `ops`: a declaration
per operation. -/
def romOneOSetR : List RomOp → OSet S (ImpSig.empty S) (slotIface S RomOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (romArgs Y o) (romBodyR Y o)) (romOneOSetR os)

/-- **The one-shot game of the right side of `rom`**: no draws at the first activation, the cell
`0` of the table, initially empty, and the one-shot oracle set over all operations. -/
def romOneShotR : Game S (slotIface S RomOp fun _ => 1) where
  init := []
  cells := [(0, Y.tabTy, .app Y.emptyFn [])]
  oracles := romOneOSetR Y romOps
  sites := []

/-- The oracle set of the right side of `rom` over the operations `ops`: the replication of the
one-shot oracle set, each declaration under the replication `0` bounded by the parameter
`nq o`. -/
abbrev romOsetR (nq : RomOp → ParamId) (q : RomOp → ℕ) (ops : List RomOp) :
    OSet S (ImpSig.empty S) (slotIface S RomOp q) :=
  (romOneOSetR Y ops).reuse q 0 nq

/-- **The right side of `rom`** as a package: the replication of its one-shot game. -/
def romPkgR (nq : RomOp → ParamId) (q : RomOp → ℕ) : Game S (slotIface S RomOp q) :=
  (romOneShotR Y).reuse q 0 nq

/-- The replications of the one-shot game of the right side of `rom` are side packages. -/
theorem romPkgR_sideB (nq : RomOp → ParamId) (q : RomOp → ℕ) : (romPkgR Y nq q).SideB = true :=
  rfl

/-- The replications of the one-shot game of the right side of `rom` declare every operation. -/
theorem romOneShotR_sideDecl (nq : RomOp → ParamId) (o : RomOp) :
    (OSet.sideDecl? o ((romOneShotR Y).reuse 0 0 nq).oracles).isSome = true := by
  cases o <;> rfl

/-- **The run of a body of the right side of `rom`** from a memory `M₀` with no argument of the
operation at the call index `n`, with the arguments `vs` written there: the returned values and
the memory after the call are drawn from a distribution `out` whose image under the table of the
cell `0` is the step of `romOracleR` from the table of `M₀` at the decoded query, with the answer
encoded; the arrays other than the draw `2` are kept, and the table stays admitted. The query and
the table of `M₀` are admitted. -/
theorem romBodyR_run_of_ok (ρ : ParamVal) (M₀ : Mem S) (n : ℕ) (o : RomOp) (vs : List (Val S))
    (hfresh : ∀ a ∈ romVars o, M₀.arr a [n] = none) (hvs : romQOk Y (o, vs))
    (hcell : Ok (M₀.cell 0) Y.tabTy) :
    ∃ out : PMF (List (Val S) × Mem S),
      runL ρ ((romBodyR Y o).lower ρ [(0, n)])
          (M₀.write [n] (((romArgs Y o).map Prod.fst).zip vs), []) =
        out.map (fun p => (((.ret p.1, some 0), (p.2, [])), ())) ∧
      out.map (fun p => (p.1, Y.tabOf (p.2.cell 0))) =
        (romOracleR (Y.tabOf (M₀.cell 0)) (romDec Y (o, vs))).map
          (fun x => (romEncA Y x.1, x.2)) ∧
      (∀ p ∈ out.support, ∀ a, a ≠ 2 →
        p.2.arr a = (M₀.write [n] (((romArgs Y o).map Prod.fst).zip vs)).arr a) ∧
      ∀ p ∈ out.support, Ok (p.2.cell 0) Y.tabTy := by
  rw [romArgs_fst]
  have hv0 : Ok (vs[0]?.getD S.dfltVal) Y.mTy := by
    cases o <;> simp only [romQOk, List.getD_eq_getElem?_getD] at hvs <;>
      first | exact hvs | exact hvs.1
  have hdraw : ∀ v : S.Car Y.dTy, Ok ⟨Y.dTy, v⟩ Y.dTy := fun v => by
    rw [← Y.encD_dOf v]
    exact Y.ok_encD _
  have hrd : ∀ a ∈ romVars o, (((M₀.write [n] ((romVars o).zip vs)).arr a [n]).getD S.dfltVal) =
      vs.getD ((romVars o).idxOf a) S.dfltVal := by
    intro a ha
    cases o <;> simp only [romVars, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl <;>
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
      simp_all [romVars, Mem.write]
  cases o with
  | O =>
    simp only [romVars] at hrd hfresh ⊢
    have hr1 := hrd 1 (by simp)
    simp only [List.idxOf_cons_self, List.getD_eq_getElem?_getD] at hr1
    have hcond : (Exp.app Y.memFn [.cell 0, romArg 1]).eval
        ((M₀.write [n] ([1].zip vs)).env [(0, n)]) =
        S.interp Y.memFn [M₀.cell 0, vs[0]?.getD S.dfltVal] := by
      simp [Exp.eval, Exp.evalList, romArg, Mem.env, IdxEnv.get, hr1]
    simp only [romBodyR, Body.runL_lower_ite, hcond, Body.runL_lower_ret, Body.runL_lower_sample,
      Body.runL_lower_setCell]
    cases hl : Y.tabOf (M₀.cell 0) (Y.mOf (vs[0]?.getD S.dfltVal)) with
    | some r =>
      have hm := (Y.interp_mem (M₀.cell 0) (vs[0]?.getD S.dfltVal) hcell hv0).2 (by rw [hl]; rfl)
      have hlk := Y.interp_lookup _ _ r hcell hv0 hl
      simp only [hm, ↓reduceIte]
      refine ⟨PMF.pure ([Y.encD r], M₀.write [n] ([1].zip vs)), ?_, ?_, ?_, ?_⟩
      · rw [PMF.pure_map]
        simp [Exp.evalList, Exp.eval, romArg, Mem.env, IdxEnv.get, hr1, hlk]
      · simp [PMF.pure_map, romOracleR, roOracle, romDec, hl, romEncA]
      · intro p hp a _
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        rw [hp]
      · intro p hp
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        rw [hp, Mem.write_cell]
        exact hcell
    | none =>
      have hm : ¬ S.interp Y.memFn [M₀.cell 0, vs[0]?.getD S.dfltVal] = S.boolVal true :=
          fun h => by
        have := (Y.interp_mem _ _ hcell hv0).1 h
        rw [hl] at this
        cases this
      simp only [hm, ↓reduceIte]
      have hw2 : ∀ v : S.Car Y.dTy, ((M₀.write [n] ([1].zip vs)).write (IdxEnv.vals [(0, n)])
          [(2, ⟨Y.dTy, v⟩)]).arr 2 [n] = some ⟨Y.dTy, v⟩ := fun v => by
        simp [Mem.write, IdxEnv.vals]
      have hw1 : ∀ v : S.Car Y.dTy, ((M₀.write [n] ([1].zip vs)).write (IdxEnv.vals [(0, n)])
          [(2, ⟨Y.dTy, v⟩)]).arr 1 = (M₀.write [n] ([1].zip vs)).arr 1 := fun v =>
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)
      have hcv : ∀ v : S.Car Y.dTy, Exp.eval (((M₀.write [n] ([1].zip vs)).write
          (IdxEnv.vals [(0, n)]) [(2, ⟨Y.dTy, v⟩)]).env [(0, n)])
          (Exp.app Y.consFn [romArg 1, romArg 2, Exp.cell 0]) =
          S.interp Y.consFn [vs[0]?.getD S.dfltVal, ⟨Y.dTy, v⟩, M₀.cell 0] := fun v => by
        simp only [Exp.eval, Exp.evalList, romArg, Mem.env, IdxEnv.get, Mem.write_cell]
        simp [hw2, hw1, hr1]
      simp only [hcv]
      let W (v : S.Car Y.dTy) : Mem S :=
        (M₀.write [n] ([1].zip vs)).write (IdxEnv.vals [(0, n)]) [(2, ⟨Y.dTy, v⟩)]
      let t' (v : S.Car Y.dTy) : Val S :=
        S.interp Y.consFn [vs[0]?.getD S.dfltVal, ⟨Y.dTy, v⟩, M₀.cell 0]
      refine ⟨(S.dist Y.dTy).map fun v => ([⟨Y.dTy, v⟩],
        { arr := (W v).arr, cell := Function.update (W v).cell 0 (t' v), tbl := (W v).tbl }),
        ?_, ?_, ?_, ?_⟩
      · rw [PMF.map_comp, ← PMF.bind_pure_comp]
        refine congrArg _ (funext fun v => ?_)
        simp [Exp.evalList, Exp.eval, romArg, Mem.env, IdxEnv.get, hw2, W, t']
      · simp only [romOracleR, roOracle, romDec, List.getD_eq_getElem?_getD, hl]
        rw [← Y.dist_d]
        simp only [PMF.map_comp]
        refine congrArg (fun g => PMF.map g _) (funext fun v => ?_)
        simp [t', Y.interp_cons _ _ _ hv0 (hdraw v) hcell, romEncA, Y.encD_dOf]
      · intro p hp a ha
        rw [PMF.support_map] at hp
        obtain ⟨v, -, rfl⟩ := hp
        exact Mem.write_arr_eq_of_not_mem (IdxEnv.vals [(0, n)]) a [(2, ⟨Y.dTy, v⟩)] _
          (by simpa using ha)
      · intro p hp
        rw [PMF.support_map] at hp
        obtain ⟨v, -, rfl⟩ := hp
        simp only [Function.update_self]
        exact Y.ok_cons _ _ _ hv0 (hdraw v) hcell
  | Oeq =>
    simp only [romVars] at hrd hfresh ⊢
    have hr3 := hrd 3 (by simp)
    have hr4 := hrd 4 (by simp)
    rw [show List.idxOf 3 [3, 4] = 0 from rfl, List.getD_eq_getElem?_getD] at hr3
    rw [show List.idxOf 4 [3, 4] = 1 from rfl, List.getD_eq_getElem?_getD] at hr4
    have hcond : (Exp.app Y.memFn [.cell 0, romArg 3]).eval
        ((M₀.write [n] ([3, 4].zip vs)).env [(0, n)]) =
        S.interp Y.memFn [M₀.cell 0, vs[0]?.getD S.dfltVal] := by
      simp [Exp.eval, Exp.evalList, romArg, Mem.env, IdxEnv.get, hr3]
    simp only [romBodyR, Body.runL_lower_ite, hcond, Body.runL_lower_ret]
    cases hl : Y.tabOf (M₀.cell 0) (Y.mOf (vs[0]?.getD S.dfltVal)) with
    | some r =>
      have hm := (Y.interp_mem (M₀.cell 0) (vs[0]?.getD S.dfltVal) hcell hv0).2 (by rw [hl]; rfl)
      have hlk := Y.interp_lookup _ _ r hcell hv0 hl
      have hv1 : Ok (vs[1]?.getD S.dfltVal) Y.dTy := by
        simpa only [romQOk, List.getD_eq_getElem?_getD] using hvs.2
      simp only [hm, ↓reduceIte]
      refine ⟨PMF.pure ([S.boolVal (decide (Y.dOf (vs[1]?.getD S.dfltVal) = r))],
        M₀.write [n] ([3, 4].zip vs)), ?_, ?_, ?_, ?_⟩
      · rw [PMF.pure_map]
        simp [Exp.evalList, Exp.eval, romArg, Mem.env, IdxEnv.get, hr3, hr4, hlk,
          Y.interp_eqD _ _ hv1 (Y.ok_encD r), Y.dOf_encD]
      · simp [PMF.pure_map, romOracleR, romDec, List.getD_eq_getElem?_getD, hl, romEncA]
      · intro p hp a _
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        rw [hp]
      · intro p hp
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        rw [hp, Mem.write_cell]
        exact hcell
    | none =>
      have hm : ¬ S.interp Y.memFn [M₀.cell 0, vs[0]?.getD S.dfltVal] = S.boolVal true :=
        fun h => by
          have := (Y.interp_mem _ _ hcell hv0).1 h
          rw [hl] at this
          cases this
      simp only [hm, ↓reduceIte]
      refine ⟨PMF.pure ([S.boolVal false], M₀.write [n] ([3, 4].zip vs)), ?_, ?_, ?_, ?_⟩
      · rw [PMF.pure_map]
        simp [Exp.evalList, Exp.eval, Y.interp_false]
      · simp [PMF.pure_map, romOracleR, romDec, List.getD_eq_getElem?_getD, hl, romEncA]
      · intro p hp a _
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        rw [hp]
      · intro p hp
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        rw [hp, Mem.write_cell]
        exact hcell
  | Ocoll =>
    simp only [romVars] at hrd hfresh ⊢
    have hr5 := hrd 5 (by simp)
    have hr6 := hrd 6 (by simp)
    rw [show List.idxOf 5 [5, 6] = 0 from rfl, List.getD_eq_getElem?_getD] at hr5
    rw [show List.idxOf 6 [5, 6] = 1 from rfl, List.getD_eq_getElem?_getD] at hr6
    simp only [romBodyR, Body.runL_lower_ret]
    have hv1 : Ok (vs[1]?.getD S.dfltVal) Y.mTy := by
      simpa only [romQOk, List.getD_eq_getElem?_getD] using hvs.2
    refine ⟨PMF.pure ([S.boolVal (decide (Y.mOf (vs[0]?.getD S.dfltVal) =
      Y.mOf (vs[1]?.getD S.dfltVal)))], M₀.write [n] ([5, 6].zip vs)), ?_, ?_, ?_, ?_⟩
    · rw [PMF.pure_map]
      simp [Exp.evalList, Exp.eval, romArg, Mem.env, IdxEnv.get, hr5, hr6,
        Y.interp_eqM _ _ hv0 hv1]
    · simp [PMF.pure_map, romOracleR, romDec, List.getD_eq_getElem?_getD, romEncA]
    · intro p hp a _
      rw [PMF.support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
    · intro p hp
      rw [PMF.support_pure, Set.mem_singleton_iff] at hp
      rw [hp, Mem.write_cell]
      exact hcell

/-! ## A call of the replicated right side -/

section StepR

variable (nq : RomOp → ParamId) (q : RomOp → ℕ) (ρ : ParamVal)

/-- The instance of an operation of the oracle set of the right side at a call index below its
bound. -/
theorem romOsetR_inst? (ι : IdxEnv) (o : RomOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List RomOp, o ∈ ops →
      (romOsetR Y nq q ops).inst? ρ ι o [v] = some (ι ++ [(0, v)], romArgs Y o, romBodyR Y o)
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [romOsetR, romOneOSetR, OSet.reuse, OSet.inst?, hv]
    · have h' : o ∈ os := by grind
      simp [romOsetR, romOneOSetR, OSet.reuse, OSet.inst?, ho, romOsetR_inst? ι o v hv os h']

/-- The guard of an operation of the oracle set of the right side at a call index below its
bound is empty. -/
theorem romOsetR_guard? (ι : IdxEnv) (o : RomOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List RomOp, o ∈ ops →
      (romOsetR Y nq q ops).guard? ρ ι o [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [romOsetR, romOneOSetR, OSet.reuse, OSet.guard?, hv]
    · have h' : o ∈ os := by grind
      simp [romOsetR, romOneOSetR, OSet.reuse, OSet.guard?, ho, romOsetR_guard? ι o v hv os h']

/-- The table of a configuration of the right side: the decoding of its cell `0`. -/
def romTable (c : CvConf ((romPkgR Y nq q).game ρ (slotEnc S RomOp q))) : M → Option D :=
  Y.tabOf (c.st.1.mem.cell 0)

/-- **The invariant of the replicated right side** with the counts `cnt`: the game has not
aborted, the used instances of an operation are those below its count, the initial oracle set is
available, and the memory holds no argument of an operation at an index from its count on. -/
def RomInv (cnt : RomOp → ℕ) (c : CvConf ((romPkgR Y nq q).game ρ (slotEnc S RomOp q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    ∀ o, ∀ a ∈ romVars o, ∀ n, cnt o ≤ n → c.st.1.mem.arr a [n] = none

/-- The invariant holds at the initial configuration with the counts `0`, whose table is
empty. -/
theorem romInv_init :
    RomInv Y nq q ρ (fun _ => 0) ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).sys.init ∧
      romTable Y nq q ρ ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).sys.init =
        fun _ => none := by
  refine ⟨⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, fun _ _ _ _ _ => rfl⟩, ?_⟩
  simp [romTable, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, romPkgR, romOneShotR, Pkg.reuse,
    Exp.eval, Exp.evalList, Y.tabOf_empty]

/-- The table of the initial configuration, the empty table, is admitted. -/
theorem romCellOk_init :
    Ok (((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).sys.init.st.1.mem.cell 0) Y.tabTy := by
  simpa [CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, romPkgR, romOneShotR, Pkg.reuse, Exp.eval,
    Exp.evalList] using Y.ok_empty

/-- The oracle of the replication of the right side, on its states as pairs of counts and
configurations of the game. -/
noncomputable def romReplOracleR (dflt : List (Val S)) (k : TKey S (romPkgR Y nq q).init) :
    (RomOp → ℕ) × CvConf ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)) → RomOp × List (Val S) →
      PMF (List (Val S) ×
        ((RomOp → ℕ) × CvConf ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)))) :=
  ((romPkgR Y nq q).repl ρ dflt).oracle k

/-- **One call of the replicated right side** within the grade, at an admitted query from an
admitted table: its image under the table is the step of `romOracleR` at the decoded query, with
the answer encoded; every state it reaches has the count of the operation incremented, satisfies
the invariant and has an admitted table. -/
theorem romPkgR_repl_oracle_of_ok {nq : RomOp → ParamId} {q : RomOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S)) (k : TKey S (romPkgR Y nq q).init)
    (cnt : RomOp → ℕ) (c : CvConf ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)))
    (hinv : RomInv Y nq q ρ cnt c) (hcell : Ok (c.st.1.mem.cell 0) Y.tabTy)
    (e : RomOp × List (Val S)) (he : cnt e.1 < q e.1) (he' : romQOk Y e) :
    (romReplOracleR Y nq q ρ dflt k (cnt, c) e).map
        (Prod.map id fun p => romTable Y nq q ρ p.2) =
        (romOracleR (romTable Y nq q ρ c) (romDec Y e)).map (fun x => (romEncA Y x.1, x.2)) ∧
      ∀ z ∈ (romReplOracleR Y nq q ρ dflt k (cnt, c) e).support,
        z.2.1 = Function.update cnt e.1 (cnt e.1 + 1) ∧ RomInv Y nq q ρ z.2.1 z.2.2 ∧
          Ok (z.2.2.st.1.mem.cell 0) Y.tabTy := by
  obtain ⟨hst, hused, hav, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ (nq e.1) := lt_of_lt_of_le he (hρ e.1)
  let a : CvCall (slotIface S RomOp q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (romPkgR Y nq q).inst? ρ c.st.1.avail a.1 ((slotEnc S RomOp q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], romArgs Y e.1, romBodyR Y e.1) := by
    simp [Pkg.inst?, Pkg.siteList, romPkgR, romOneShotR, Pkg.reuse, Pkg.oset?, hav, a, slotEnc,
      romOsetR_inst? Y nq q ρ [] e.1 _ hv romOps (mem_romOps _)]
  have hb : ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).blocked c a = false := by
    have hg : (romPkgR Y nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S RomOp q).idx a.1 a.2.1) ((slotEnc S RomOp q).arg a.1 a.2.2) = true := by
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, romPkgR, romOneShotR, Pkg.reuse, Pkg.oset?, hav,
        a, slotEnc, romOsetR_guard? Y nq q ρ [] e.1 _ hv romOps (mem_romOps _), Mem.guardHolds]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : romReplOracleR Y nq q ρ dflt k (cnt, c) e =
      (((romPkgR Y nq q).keyedGame ρ (slotEnc S RomOp q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [romReplOracleR, Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
      OProt.number, he, ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hmem := DenSt.fixKey_nil_mem k.toList c.st.1
  obtain ⟨out, hrun, hmap, harr, hok⟩ := romBodyR_run_of_ok Y ρ (c.st.1.fixKey [] k.toList).mem
    (cnt e.1) e.1 e.2 (by rw [hmem]; exact fun b hb => hfresh e.1 b hb _ le_rfl) he'
    (by rw [hmem]; exact hcell)
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  erw [hrun]
  rw [hmem] at hmap harr
  refine ⟨?_, ?_⟩
  · rw [romTable, ← hmap]
    exact (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans
      ((PMF.map_comp _ _ _).trans rfl))
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz'
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, ?_, ?_⟩
    rotate_left
    · exact hok p hp
    have hp' := harr p hp
    rw [romArgs_fst] at hp'
    simp only [RomInv, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, a, slotEnc]
    have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
      by_cases ho : o = e.1
      · subst ho
        simp
      · simp [Function.update_of_ne ho]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, fun o b hb n hn => ?_⟩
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
    · have hb2 : b ≠ 2 := romVars_ne_two o b hb
      simp only [DenSt.after]
      rw [hp' b hb2]
      by_cases hn' : n = cnt e.1
      · subst hn'
        have ho : o ≠ e.1 := by
          rintro rfl
          simp at hn
        rw [Mem.write_arr_eq_of_not_mem _ b _ _ (fun h => romVars_disjoint ho hb (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1))]
        exact hfresh o b hb _ (by simpa [Function.update_of_ne ho] using hn)
      · rw [Mem.write_arr_of_ne b [cnt e.1] [n] (by simpa using hn')]
        exact hfresh o b hb n ((hup o).trans hn)

end StepR

/-! ## `rom` as an equivalence of side packages -/

/-- **The replication of the right side of `rom` is lazy sampling, at admitted queries.** At a
grade within the replication parameters, it accepts every adversary within the grade whose
queries along admitted answers are admitted as `romGameR` accepts the adversary with its queries
decoded by `romDec` and its answers encoded by `romEncA`. -/
theorem accept_romPkgR_of_safeQ {nq : RomOp → ParamId} {q : RomOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hB' : B.SafeQ (romQOk Y) (romAOk Y) fun _ => True) :
    ((romPkgR Y nq q).repl ρ dflt).accept B =
      (romGameR M D).accept (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B) := by
  unfold KeyedGame.accept
  change ((tkeyDist (romPkgR Y nq q).init).bind fun k => (OracleAdv.run
      (romReplOracleR Y nq q ρ dflt k) B
      ((fun _ => 0), ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).sys.init)).map Prod.fst) true =
    ((PMF.pure ()).bind fun _ => (OracleAdv.run romOracleR
      (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B) emptyTable).map Prod.fst) true
  rw [show tkeyDist (romPkgR Y nq q).init =
      PMF.pure (show TKey S (romPkgR Y nq q).init from ()) from rfl, PMF.pure_bind, PMF.pure_bind,
    OracleAdv.run_mapQueryAnswer,
    show (emptyTable : M → Option D) = romTable Y nq q ρ
      ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).sys.init from (romInv_init Y nq q ρ).2.symm]
  congr 1
  have h := OracleAdv.run_map_state_budget_of_safeQ Prod.fst (romReplOracleR Y nq q ρ dflt ())
    (fun t d => (romOracleR t (romDec Y d)).map fun x => (romEncA Y x.1, x.2))
    (fun p => romTable Y nq q ρ p.2)
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ RomInv Y nq q ρ p.1 p.2 ∧
      Ok (p.2.st.1.mem.cell 0) Y.tabTy)
    ?hstep ?hpres B q ((fun _ => 0), ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)).sys.init)
    hB hB' ⟨by simp, (romInv_init Y nq q ρ).1, romCellOk_init Y nq q ρ⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv, hcell⟩ hpos he'
    exact (romPkgR_repl_oracle_of_ok Y hρ dflt () cnt c hinv hcell e
      (by have := hr e.1; simp only at this; omega) he').1
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv, hcell⟩ hpos he' z hz
    have hcnt : cnt e.1 < q e.1 := by have := hr e.1; simp only at this; omega
    obtain ⟨hmap, hsupp⟩ := romPkgR_repl_oracle_of_ok Y hρ dflt () cnt c hinv hcell e hcnt he'
    obtain ⟨h1, h2, h3⟩ := hsupp z hz
    refine ⟨?_, fun o => ?_, h2, h3⟩
    · have hz' : (z.1, romTable Y nq q ρ z.2.2) ∈ ((romOracleR (romTable Y nq q ρ c)
          (romDec Y e)).map fun x => (romEncA Y x.1, x.2)).support := by
        rw [← hmap]
        exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxe⟩ := (PMF.mem_support_map_iff _ _ _).1 hz'
      have hz1 : romEncA Y x.1 = z.1 := congrArg Prod.fst hxe
      rw [← hz1]
      exact romAOk_of_mem_oracleR Y _ e x hx
    · have := hr o
      rw [h1]
      by_cases ho : o = e.1
      · subst ho
        simp only [Function.update_self] at this ⊢
        omega
      · simp only [Function.update_of_ne ho] at this ⊢
        omega

variable (D) in
/-- **The bound of `rom` at a grade**: `q(Oeq) / |D|` for the comparisons, and `1` when the
grade allows a collision test (CryptoVerif's `q(Ocoll) / |D|` does not bound a context that finds
two messages with equal answers of `O`). -/
noncomputable def romBound (q : RomOp → ℕ) : ℝ≥0∞ :=
  (q .Oeq : ℝ≥0∞) / Fintype.card D + if q .Ocoll = 0 then 0 else 1

omit [DecidableEq D] [Nonempty D] in
/-- The bound of `rom` is monotone in the grade. -/
theorem romBound_mono : Monotone (romBound D) := by
  intro q q' hq
  simp only [romBound]
  gcongr
  · exact hq _
  · split_ifs with h h' h'
    · exact le_rfl
    · exact zero_le
    · exact absurd (Nat.le_zero.1 ((hq RomOp.Ocoll).trans_eq h')) h
    · exact le_rfl

/-- **The `rom` equivalence of side packages, at admitted queries.** At a grade `q` equal to the
replication parameters, the advantage of an adversary within the grade whose queries along
admitted answers are admitted, between the replications of the left and right sides of `rom`, is
at most `romBound D q`. -/
theorem romEquiv_adv_le_of_safeQ (nq : RomOp → ParamId) (q : RomOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hB' : B.SafeQ (romQOk Y) (romAOk Y) fun _ => True) :
    KeyedGame.advantage ((romPkgL Y nq q).repl ρ dflt) ((romPkgR Y nq q).repl ρ dflt) B ≤
      romBound D q := by
  have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage]
  rw [accept_romPkgL_of_safeQ Y hρ' dflt B hB hB', accept_romPkgR_of_safeQ Y hρ' dflt B hB hB']
  by_cases hc : q .Ocoll = 0
  · have hEq : (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B).IsQueryBoundBy romEqCost
        (q .Oeq) :=
      OracleAdv.isQueryBoundBy_mapQueryAnswer _ _ (fun d => by
        rcases d with ⟨o, vs⟩
        cases o <;> simp [romDec, romEqCost]) (hB .Oeq)
    have hColl : (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B).IsQueryBoundBy
        romCollCost 0 := by
      have h := hB .Ocoll
      rw [hc] at h
      exact OracleAdv.isQueryBoundBy_mapQueryAnswer _ _ (fun d => by
        rcases d with ⟨o, vs⟩
        cases o <;> simp [romDec, romCollCost]) h
    refine (rom_adv_le _ (q .Oeq) hEq hColl).trans ?_
    simp [romBound, hc]
  · have h1 : (1 : ℝ≥0∞) ≤ romBound D q := by
      simp [romBound, hc]
    exact max_le ((tsub_le_self.trans (PMF.coe_le_one _ _)).trans h1)
      ((tsub_le_self.trans (PMF.coe_le_one _ _)).trans h1)

end Admitted

/-! ## `rom` against typed adversaries -/

section Typed

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] (Y : RomSyms S M D (fun v t => v.1 = t))

/-- A query whose values have the argument types of its operation is admitted. -/
theorem romQOk_of_typed (e : RomOp × List (Val S)) (he : e.2.map Sigma.fst = romArgTy Y e.1) :
    romQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o <;> rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
    simp_all [romQOk, romArgTy]

/-- Admitted answers have the result types of their operation. -/
theorem romAOk_typed (e : RomOp × List (Val S)) (r : List (Val S)) (hr : romAOk Y e r) :
    r.map Sigma.fst = romResTy Y e.1 := by
  unfold romAOk at hr
  generalize romResTy Y e.1 = ts at hr ⊢
  induction hr with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- **A typed adversary asks admitted queries along admitted answers.** -/
theorem safeQ_of_typed (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (romArgTy Y) (romResTy Y) B) :
    B.SafeQ (romQOk Y) (romAOk Y) fun _ => True :=
  OracleAdv.SafeQ.imp (fun e he => romQOk_of_typed Y e he)
    (fun e r hr => romAOk_typed Y e r hr) hB

/-- **CryptoVerif's `rom(hash)` as an equivalence of side packages against typed adversaries**,
at a signature whose symbols of `rom` are read at the values of their types (a signature of typed
primitives, `PrimSig.toCvSig`): the sides of `romEquiv`, and the bound `romBound` asked of the
typed adversaries (`typedBound`), `⊤` at the others. -/
noncomputable def romEquivTyped (nq : RomOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (romArgTy Y) (romResTy Y) (romOneShotL Y) (romOneShotR Y) 0 nq hnq dflt
    (fun q => romOneShotL_sideB Y q nq) (romOneShotL_sideDecl Y nq)
    (fun q => romPkgR_sideB Y nq q) (romOneShotR_sideDecl Y nq)
    (typedBound (romArgTy Y) (romResTy Y) fun q _ => romBound D q)
    (typedBound_mono _ _ fun _ => romBound_mono)
    (fun q ρ hρ B hB => adv_le_typedBound q B fun hT =>
      romEquiv_adv_le_of_safeQ Y nq q ρ hρ dflt B hB (safeQ_of_typed Y B hT))

end Typed

/-! ## `rom` at every argument -/

section Every

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] (Y : RomSyms S M D)

/-- At the default admission every query is admitted. -/
theorem romQOk_every (e : RomOp × List (Val S)) : romQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o
  · exact ⟨⟩
  · exact ⟨⟨⟩, ⟨⟩⟩
  · exact ⟨⟨⟩, ⟨⟩⟩

/-- At the default admission every adversary asks admitted queries. -/
theorem safeQ_every (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) :
    B.SafeQ (romQOk Y) (romAOk Y) fun _ => True :=
  OracleAdv.SafeQ.of_forall (romQOk_every Y) (fun _ => trivial) B

/-- The left side answers as the uniform function. -/
theorem romSide_answer (f : M → D) (e : RomOp × List (Val S)) :
    (romSide Y).answer [Y.hkVal f] e.1 e.2 = romEncA Y (romAnsL f (romDec Y e)) := by
  exact romSide_answer_of_ok Y f e (romQOk_every Y e)

/-- **The replication of the left side of `rom` is the uniform function.** At a grade within the
replication parameters, it accepts every adversary within the grade as `romGameL` accepts the
adversary with its queries decoded by `romDec` and its answers encoded by `romEncA`. -/
theorem accept_romPkgL {nq : RomOp → ParamId} {q : RomOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((romPkgL Y nq q).repl ρ dflt).accept B =
      (romGameL M D).accept (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B) := by
  exact accept_romPkgL_of_safeQ Y hρ dflt B hB (safeQ_every Y B)

/-- **The run of a body of the right side of `rom`** from a memory `M₀` with no argument of the
operation at the call index `n`, with the arguments `vs` written there: the returned values and
the memory after the call are drawn from a distribution `out` whose image under the table of the
cell `0` is the step of `romOracleR` from the table of `M₀` at the decoded query, with the answer
encoded; the arrays other than the draw `2` are kept. -/
theorem romBodyR_run (ρ : ParamVal) (M₀ : Mem S) (n : ℕ) (o : RomOp) (vs : List (Val S))
    (hfresh : ∀ a ∈ romVars o, M₀.arr a [n] = none) :
    ∃ out : PMF (List (Val S) × Mem S),
      runL ρ ((romBodyR Y o).lower ρ [(0, n)])
          (M₀.write [n] (((romArgs Y o).map Prod.fst).zip vs), []) =
        out.map (fun p => (((.ret p.1, some 0), (p.2, [])), ())) ∧
      out.map (fun p => (p.1, Y.tabOf (p.2.cell 0))) =
        (romOracleR (Y.tabOf (M₀.cell 0)) (romDec Y (o, vs))).map
          (fun x => (romEncA Y x.1, x.2)) ∧
      ∀ p ∈ out.support, ∀ a, a ≠ 2 →
        p.2.arr a = (M₀.write [n] (((romArgs Y o).map Prod.fst).zip vs)).arr a := by
  obtain ⟨out, h₁, h₂, h₃, -⟩ :=
    romBodyR_run_of_ok Y ρ M₀ n o vs hfresh (romQOk_every Y (o, vs)) ⟨⟩
  exact ⟨out, h₁, h₂, h₃⟩

/-- **One call of the replicated right side** within the grade: its image under the table is the
step of `romOracleR` at the decoded query, with the answer encoded; every state it reaches has
the count of the operation incremented and satisfies the invariant. -/
theorem romPkgR_repl_oracle {nq : RomOp → ParamId} {q : RomOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S)) (k : TKey S (romPkgR Y nq q).init)
    (cnt : RomOp → ℕ) (c : CvConf ((romPkgR Y nq q).game ρ (slotEnc S RomOp q)))
    (hinv : RomInv Y nq q ρ cnt c) (e : RomOp × List (Val S)) (he : cnt e.1 < q e.1) :
    (romReplOracleR Y nq q ρ dflt k (cnt, c) e).map
        (Prod.map id fun p => romTable Y nq q ρ p.2) =
        (romOracleR (romTable Y nq q ρ c) (romDec Y e)).map (fun x => (romEncA Y x.1, x.2)) ∧
      ∀ z ∈ (romReplOracleR Y nq q ρ dflt k (cnt, c) e).support,
        z.2.1 = Function.update cnt e.1 (cnt e.1 + 1) ∧ RomInv Y nq q ρ z.2.1 z.2.2 := by
  obtain ⟨h₁, h₂⟩ := romPkgR_repl_oracle_of_ok Y hρ dflt k cnt c hinv ⟨⟩ e he (romQOk_every Y e)
  exact ⟨h₁, fun z hz => ⟨(h₂ z hz).1, (h₂ z hz).2.1⟩⟩

/-- **The replication of the right side of `rom` is lazy sampling.** At a grade within the
replication parameters, it accepts every adversary within the grade as `romGameR` accepts the
adversary with its queries decoded by `romDec` and its answers encoded by `romEncA`. -/
theorem accept_romPkgR {nq : RomOp → ParamId} {q : RomOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((romPkgR Y nq q).repl ρ dflt).accept B =
      (romGameR M D).accept (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B) := by
  exact accept_romPkgR_of_safeQ Y hρ dflt B hB (safeQ_every Y B)

/-- **The `rom` equivalence of side packages.** At a grade `q` equal to the replication
parameters, the advantage of an adversary within the grade between the replications of the left
and right sides of `rom` is at most `romBound D q`. -/
theorem romEquiv_adv_le (nq : RomOp → ParamId) (q : RomOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((romPkgL Y nq q).repl ρ dflt) ((romPkgR Y nq q).repl ρ dflt) B ≤
      romBound D q := by
  exact romEquiv_adv_le_of_safeQ Y nq q ρ hρ dflt B hB (safeQ_every Y B)

/-- **CryptoVerif's `rom(hash)` as an equivalence of side packages**, with the distinct
replication parameters `nq o` of the operations and the answer `dflt` past the grade. The left
side is the side `romSide` (the key, a uniform function, drawn at the first activation), the
right side lazy sampling into the table of the cell `0` (`romPkgR`), and the bound `romBound`:
`q(Oeq) / |D|` at a grade without collision tests. -/
noncomputable def romEquiv (nq : RomOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (romArgTy Y) (romResTy Y) (romOneShotL Y) (romOneShotR Y) 0 nq hnq dflt
    (fun q => romOneShotL_sideB Y q nq) (romOneShotL_sideDecl Y nq)
    (fun q => romPkgR_sideB Y nq q) (romOneShotR_sideDecl Y nq)
    (fun q _ => romBound D q) (fun _ => romBound_mono)
    (fun q ρ hρ B hB => romEquiv_adv_le Y nq q ρ hρ dflt B hB)

/-! ## Test: a comparison before the hash query -/

section Test

/-- The adversary of the test: it compares `vX` with the hash of `vx`, then asks the hash of
`vx`, and outputs the comparison. -/
def romTestAdv (vx vX : Val S) : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool :=
  .query (.Oeq, [vx, vX]) fun b => .query (.O, [vx]) fun _ => .ret (b == [S.boolVal true])

/-- The grade of the test: one hash query, one comparison, no collision test. -/
def romTestGrade : RomOp → ℕ
  | .O => 1
  | .Oeq => 1
  | .Ocoll => 0

/-- The adversary of the test is within its grade. -/
theorem romTestAdv_isSlotBound (vx vX : Val S) :
    (romTestAdv vx vX).IsSlotBound Prod.fst romTestGrade := by
  intro s
  cases s <;> simp [romTestAdv, romTestGrade, OracleAdv.IsQueryBoundBy]

/-- `romEquiv_adv_le` at the adversary of the test: one comparison, advantage at most
`1 / |D|`. -/
example (nq : RomOp → ParamId) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = romTestGrade o)
    (dflt : List (Val S)) (vx vX : Val S) :
    KeyedGame.advantage ((romPkgL Y nq romTestGrade).repl ρ dflt)
      ((romPkgR Y nq romTestGrade).repl ρ dflt) (romTestAdv vx vX) ≤ 1 / Fintype.card D := by
  refine (romEquiv_adv_le Y nq _ ρ hρ dflt _ (romTestAdv_isSlotBound vx vX)).trans ?_
  simp [romBound, romTestGrade]

end Test

end Every

/-! ## Test: a signature with the symbols of `rom` -/

section TestSig

/-- Type codes of the test signature: keys, messages, hash values, tables, Booleans and
indices. -/
inductive RomTestTy
  /-- Keys. -/
  | hk
  /-- Messages. -/
  | m
  /-- Hash values. -/
  | d
  /-- Tables. -/
  | tab
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Function symbols of the test signature. -/
inductive RomTestFn
  /-- `hash(hk, x)`. -/
  | hash
  /-- The equality of hash values. -/
  | eqD
  /-- The equality of messages. -/
  | eqM
  /-- `false`. -/
  | ff
  /-- `mem(t, x)`. -/
  | mem
  /-- `lookup(t, x)`. -/
  | lookup
  /-- `cons(x, r, t)`. -/
  | cons
  /-- The empty table. -/
  | empty
  deriving DecidableEq

variable (Msg Hv : Type) [Fintype Msg] [DecidableEq Msg] [Inhabited Msg] [Fintype Hv]
  [DecidableEq Hv] [Inhabited Hv]

/-- The carriers of the test signature: keys are the functions from messages to hash values and
tables the partial functions. -/
@[reducible] def romTestCar : RomTestTy → Type
  | .hk => Msg → Hv
  | .m => Msg
  | .d => Hv
  | .tab => Msg → Option Hv
  | .bool => Bool
  | .idx => ℕ

instance romTestCar.instDecidableEq (t : RomTestTy) : DecidableEq (romTestCar Msg Hv t) := by
  cases t <;> unfold romTestCar <;> infer_instance

instance romTestCar.instInhabited (t : RomTestTy) : Inhabited (romTestCar Msg Hv t) := by
  cases t <;> unfold romTestCar <;> infer_instance

variable {Msg Hv} in
/-- The element of the carrier of `t` held by a value, the default element for a value of
another type. -/
def romTestGet (t : RomTestTy) (v : (t : RomTestTy) × romTestCar Msg Hv t) : romTestCar Msg Hv t :=
  if h : v.1 = t then h ▸ v.2 else default

omit [Fintype Msg] [DecidableEq Msg] [Fintype Hv] [DecidableEq Hv] in
@[simp] theorem romTestGet_mk (t : RomTestTy) (a : romTestCar Msg Hv t) :
    romTestGet t ⟨t, a⟩ = a := by
  simp [romTestGet]

/-- **The test signature**, whose interpretations read every argument at its type
(`romTestGet`). -/
noncomputable def romTestSig : CvSig where
  Ty := RomTestTy
  Car := romTestCar Msg Hv
  dist
    | .hk => PMF.uniformFintype (Msg → Hv)
    | .m => PMF.pure default
    | .d => PMF.uniformFintype Hv
    | .tab => PMF.pure default
    | .bool => PMF.uniformFintype Bool
    | .idx => PMF.pure 0
  Fn := RomTestFn
  dom
    | .hash => [.hk, .m]
    | .eqD => [.d, .d]
    | .eqM => [.m, .m]
    | .ff => []
    | .mem => [.tab, .m]
    | .lookup => [.tab, .m]
    | .cons => [.m, .d, .tab]
    | .empty => []
  cod
    | .hash | .lookup => .d
    | .eqD | .eqM | .ff | .mem => .bool
    | .cons | .empty => .tab
  interp
    | .hash, vs => ⟨.d, romTestGet .hk (vs.getD 0 ⟨.bool, false⟩)
        (romTestGet .m (vs.getD 1 ⟨.bool, false⟩))⟩
    | .eqD, vs => ⟨.bool, decide (romTestGet .d (vs.getD 0 ⟨.bool, false⟩) =
        romTestGet .d (vs.getD 1 ⟨.bool, false⟩))⟩
    | .eqM, vs => ⟨.bool, decide (romTestGet .m (vs.getD 0 ⟨.bool, false⟩) =
        romTestGet .m (vs.getD 1 ⟨.bool, false⟩))⟩
    | .ff, _ => ⟨.bool, false⟩
    | .mem, vs => ⟨.bool, (romTestGet .tab (vs.getD 0 ⟨.bool, false⟩)
        (romTestGet .m (vs.getD 1 ⟨.bool, false⟩))).isSome⟩
    | .lookup, vs => ⟨.d, (romTestGet .tab (vs.getD 0 ⟨.bool, false⟩)
        (romTestGet .m (vs.getD 1 ⟨.bool, false⟩))).getD default⟩
    | .cons, vs => ⟨.tab, Function.update (romTestGet .tab (vs.getD 2 ⟨.bool, false⟩))
        (romTestGet .m (vs.getD 0 ⟨.bool, false⟩))
          (some (romTestGet .d (vs.getD 1 ⟨.bool, false⟩)))⟩
    | .empty, _ => ⟨.tab, fun _ => none⟩
  boolTy := .bool
  ofBool b := b
  idxTy := .idx
  ofIdx n := n
  toIdx n := n
  toIdx_ofIdx _ := rfl
  EvName := Empty
  TblName := Empty
  tblTy e := e.elim

/-- **The symbols of `rom` in the test signature**: the laws of `RomSyms` hold. -/
noncomputable def romTestSyms : RomSyms (romTestSig Msg Hv) Msg Hv where
  hkTy := .hk
  mTy := .m
  dTy := .d
  tabTy := .tab
  hkVal f := ⟨.hk, f⟩
  mOf v := romTestGet .m v
  dOf v := romTestGet .d v
  encD r := ⟨.d, r⟩
  tabOf v := romTestGet .tab v
  dist_hk := rfl
  dist_d := PMF.map_id _
  encD_dOf _ := rfl
  dOf_encD _ := rfl
  hashFn := .hash
  eqDFn := .eqD
  eqMFn := .eqM
  falseFn := .ff
  memFn := .mem
  lookupFn := .lookup
  consFn := .cons
  emptyFn := .empty
  interp_hash _ _ _ := rfl
  interp_eqD _ _ _ _ := rfl
  interp_eqM _ _ _ _ := rfl
  interp_false := rfl
  interp_mem _ _ _ _ := by
    simp only [romTestSig, CvSig.boolVal, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Iff.rfl
  interp_lookup t x r _ _ h := by
    change (⟨RomTestTy.d, (romTestGet RomTestTy.tab t (romTestGet RomTestTy.m x)).getD default⟩ :
      Val (romTestSig Msg Hv)) = ⟨RomTestTy.d, r⟩
    rw [h]
    rfl
  interp_cons _ _ _ _ _ _ := rfl
  tabOf_empty := rfl

/-- The replication parameters of the test: distinct for the three operations. -/
def romTestNq : RomOp → ParamId
  | .O => 0
  | .Oeq => 1
  | .Ocoll => 2

/-- The replication parameters of the test are injective. -/
theorem romTestNq_injective : Function.Injective romTestNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [romTestNq]

/-- `romEquiv` at the test signature: its bound at a grade with one comparison and no collision
test is `1 / |Hv|`. -/
example : (romEquiv (romTestSyms Msg Hv) romTestNq romTestNq_injective []).bound romTestGrade
    (OracleAdv.ret true) = 1 / Fintype.card Hv := by
  simp [romEquiv, CvEquiv.ofReuse, romBound, romTestGrade]

end TestSig

end CatCrypt.GameLang.Lib
