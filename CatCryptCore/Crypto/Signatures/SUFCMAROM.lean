/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleSimulation

/-!
# Strong unforgeability of signatures in the random-oracle model

A signature scheme in the random-oracle model has key generation, signing and verification
as oracle programs (`OracleAdv D R`) over a hash oracle `D → R`. The strong-unforgeability
game runs key generation, the adversary and the final verification against one hash oracle
whose state is threaded through the whole experiment. The adversary asks hash queries
`inl d`, answered `inl` of the hash value, and signing queries `inr m`, answered
`inr (some σ)` with signing run against the same oracle state; the challenger logs every
signing query and answer. The adversary wins when its output pair `(m, σ)` verifies and is
absent from the log.

The game is stated for an arbitrary stateful hash oracle `O : St → D → PMF (R × St)` and an
initial state; the random-oracle game instantiates it with the lazily sampled table
`roOracle` from `emptyTable`.

## Main definitions

* `SigSchemeRO` — a signature scheme whose algorithms query a hash oracle `D → R`.
* `SUFCMAROAdversary` — an adversary with hash and signing queries.
* `sufcmaROOracle` — the challenger's oracle on the hash state and the signing log.
* `sufcmaROGameWith`, `sufcmaROGame` — the strong-unforgeability game against a given hash
  oracle, and against the lazily sampled random oracle.
* `sufcmaROAdvantage` — the probability that the random-oracle game returns `true`.

## Main results

* `sufcmaROOracle_inl`, `sufcmaROOracle_inr` — the two branches of the challenger's oracle.
* `sufcmaROAdvantage_le_one` — the advantage is a probability.
* `ToyRO.replay_advantage` — on a toy scheme over `Bool` whose signature of `m` is the
  hash of `m`, replaying a signing answer wins with probability `0`.
* `ToyRO.hashForge_advantage` — on the same scheme, an adversary that hashes a message and
  outputs the hash as its signature wins with probability `1`.

## References

* Boneh & Shoup, *A Graduate Course in Applied Cryptography*, §13.3 (strong unforgeability)
  and §8.10 (random-oracle model).
* Bellare & Rogaway. *Random Oracles are Practical.* CCS 1993.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Crypto.Signatures

open CatCrypt.Crypto

variable {Msg PK SK Sig D R : Type}

variable (Msg PK SK Sig D R) in
/-- A signature scheme in the random-oracle model with hash oracle `D → R`: key generation,
signing and verification are oracle programs over the hash oracle. -/
structure SigSchemeRO where
  /-- Key generation, returning `(pk, sk)`. -/
  keygen : OracleAdv D R (PK × SK)
  /-- Signing of a message under a secret key. -/
  sign : SK → Msg → OracleAdv D R Sig
  /-- Verification of a message and signature under a public key. -/
  verify : PK → Msg → Sig → OracleAdv D R Bool

variable (Msg PK Sig D R) in
/-- A strong-unforgeability adversary in the random-oracle model: on the public key, an
oracle program with hash queries `inl d` (answered `inl`) and signing queries `inr m`
(answered `inr`), returning a candidate forgery. -/
structure SUFCMAROAdversary : Type 1 where
  /-- The adversary's program on public key `pk`. -/
  run : PK → OracleAdv (D ⊕ Msg) (R ⊕ Option Sig) (Msg × Sig)

/-- The challenger's oracle of the strong-unforgeability game against the hash oracle `O`,
for secret key `sk`, on the hash state and the signing log: a hash query is answered by
`O`, a signing query `m` runs signing against `O` from the current hash state and appends
`(m, σ)` to the log. -/
noncomputable def sufcmaROOracle {St : Type} (O : St → D → PMF (R × St))
    (S : SigSchemeRO Msg PK SK Sig D R) (sk : SK) (st : St × List (Msg × Sig)) :
    D ⊕ Msg → PMF ((R ⊕ Option Sig) × (St × List (Msg × Sig)))
  | .inl d => (O st.1 d).map fun x => (.inl x.1, (x.2, st.2))
  | .inr m => (OracleAdv.run O (S.sign sk m) st.1).map fun x =>
      (.inr (some x.1), (x.2, st.2 ++ [(m, x.1)]))

/-- Unfolding lemma: the hash branch of the challenger's oracle. -/
@[simp, grind =] theorem sufcmaROOracle_inl {St : Type} (O : St → D → PMF (R × St))
    (S : SigSchemeRO Msg PK SK Sig D R) (sk : SK) (st : St × List (Msg × Sig)) (d : D) :
    sufcmaROOracle O S sk st (.inl d) = (O st.1 d).map fun x => (.inl x.1, (x.2, st.2)) := rfl

/-- Unfolding lemma: the signing branch of the challenger's oracle. -/
@[simp, grind =] theorem sufcmaROOracle_inr {St : Type} (O : St → D → PMF (R × St))
    (S : SigSchemeRO Msg PK SK Sig D R) (sk : SK) (st : St × List (Msg × Sig)) (m : Msg) :
    sufcmaROOracle O S sk st (.inr m) = (OracleAdv.run O (S.sign sk m) st.1).map fun x =>
      (.inr (some x.1), (x.2, st.2 ++ [(m, x.1)])) := rfl

variable [DecidableEq Msg] [DecidableEq Sig]

/-- The strong-unforgeability game against the hash oracle `O` from state `st₀`: key
generation, the adversary (with the challenger's oracle and an empty log) and verification
of the output pair run in sequence on one hash state; the adversary wins when the pair
verifies and is absent from the signing log. -/
noncomputable def sufcmaROGameWith {St : Type} (O : St → D → PMF (R × St)) (st₀ : St)
    (S : SigSchemeRO Msg PK SK Sig D R) (A : SUFCMAROAdversary Msg PK Sig D R) : PMF Bool :=
  (OracleAdv.run O S.keygen st₀).bind fun k =>
    (OracleAdv.run (sufcmaROOracle O S k.1.2) (A.run k.1.1) (k.2, [])).bind fun a =>
      (OracleAdv.run O (S.verify k.1.1 a.1.1 a.1.2) a.2.1).map fun v =>
        v.1 && !a.2.2.contains a.1

variable [DecidableEq D] [Fintype R] [Nonempty R]

/-- The strong-unforgeability game in the random-oracle model: `sufcmaROGameWith` against
the lazily sampled random oracle from the empty table. -/
noncomputable def sufcmaROGame (S : SigSchemeRO Msg PK SK Sig D R)
    (A : SUFCMAROAdversary Msg PK Sig D R) : PMF Bool :=
  sufcmaROGameWith roOracle emptyTable S A

/-- The strong-unforgeability advantage in the random-oracle model: the probability that the
game returns `true`. -/
noncomputable def sufcmaROAdvantage (S : SigSchemeRO Msg PK SK Sig D R)
    (A : SUFCMAROAdversary Msg PK Sig D R) : ℝ≥0∞ :=
  sufcmaROGame S A true

/-- The strong-unforgeability advantage in the random-oracle model is at most one. -/
theorem sufcmaROAdvantage_le_one (S : SigSchemeRO Msg PK SK Sig D R)
    (A : SUFCMAROAdversary Msg PK Sig D R) : sufcmaROAdvantage S A ≤ 1 :=
  PMF.coe_le_one _ _

/-! ## A toy instance over `Bool` -/

namespace ToyRO

/-- The toy scheme over `Bool`: the signature of `m` is the hash of `m`, and verification
compares the signature with the hash. -/
def scheme : SigSchemeRO Bool Unit Unit Bool Bool Bool where
  keygen := .ret ((), ())
  sign _ m := .query m fun r => .ret r
  verify _ m σ := .query m fun r => .ret (r == σ)

/-- The adversary that asks for a signature of `true` and outputs it. -/
def replay : SUFCMAROAdversary Bool Unit Bool Bool Bool where
  run _ := .query (.inr true) fun a => .ret (true, (a.elim (fun _ => false) fun s => s.getD false))

/-- The adversary that hashes `false` and outputs the hash as the signature of `false`. -/
def hashForge : SUFCMAROAdversary Bool Unit Bool Bool Bool where
  run _ := .query (.inl false) fun a => .ret (false, a.elim id fun _ => false)

/-- Replaying a signing answer never wins: the pair is in the signing log. -/
theorem replay_advantage : sufcmaROAdvantage scheme replay = 0 := by
  simp [sufcmaROAdvantage, sufcmaROGame, sufcmaROGameWith, scheme, replay, roOracle,
    emptyTable]

/-- Hashing a fresh message gives a valid pair outside the signing log. -/
theorem hashForge_advantage : sufcmaROAdvantage scheme hashForge = 1 := by
  simp only [sufcmaROAdvantage, sufcmaROGame, sufcmaROGameWith, scheme, OracleAdv.run_ret,
    hashForge, OracleAdv.run_query, sufcmaROOracle_inl, roOracle, PMF.bind_map,
    List.contains_eq_mem, PMF.bind_bind, Function.comp_apply, Sum.elim_inl, id_eq, PMF.pure_bind,
    List.not_mem_nil, decide_false, Bool.not_false, Bool.and_true, emptyTable, PMF.bind_apply,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Function.update_self, BEq.rfl,
    PMF.map_apply, Bool.true_eq, PMF.pure_apply, tsum_fintype, Fintype.univ_bool]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true]
  rw [Finset.sum_eq_single (true, Function.update emptyTable false (some true)) (by grind)
      (by simp),
    Finset.sum_eq_single (true, Function.update emptyTable false (some false)) (by grind)
      (by simp)]
  simp [ENNReal.inv_two_add_inv_two]

end ToyRO

end CatCrypt.Crypto.Signatures
