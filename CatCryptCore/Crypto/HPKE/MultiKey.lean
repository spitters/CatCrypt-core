/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HPKE.BaseCCA

/-!
# Multi-key, multi-recipient HPKE Base mode

HPKE Base mode `S` (`HPKE.BaseCCA.HPKEBase`) with `n` independent key pairs. The adversary
fixes at the start a set of corrupted keys and a duplicate-free list of honest recipients
(the selective game of the MLS tree design note, §4); it receives every public key and the
secret keys of the corrupted ones, has the random oracle and a decryption oracle for every
key, and chooses two messages and associated data. The challenger seals the left
(`b = true`) or right (`b = false`) message to every recipient in list order, each seal with
its own encapsulation; the second stage receives the challenge ciphertexts, and the
decryption oracle of key `i` refuses the challenge ciphertext of `i`. Challenger, oracles
and adversary share one lazily sampled random-oracle table, as in `hpkeGame`.

This is the multi-key HPKE game the tree-epoch game of MLS reduces to: one key per member of
the resolution of a copath node, one message (the path secret) sealed to each of them.

## Main definitions

* `MKAdversary` — the two-stage adversary with its corrupted set and recipient list
* `mkGame S A b`, `mkAdvantage S A` — the multi-key IND-CCA game and its advantage
* `mkHyb S A f` — the game in which recipient `i` receives the left message when `f i`
* `mkReduction S A hE hD t` — the single-key HPKE adversary of the hybrid step `t`

## Main results

* `hpkeGame_mkRed` — the single-key game of the reduction at the recipient `i` with bits `f`
  and challenge bit `b` is the hybrid `mkHyb S A (Function.update f i b)`; at the hybrid
  step `t` (bits `hybBits A t`: the recipients before position `t` receive the right
  message) the two values of `b` give the hybrids `t` and `t + 1`
* `mkAdvantage_le` — **the bound**: for a KEM whose encapsulation asks at most `cE` and
  decapsulation at most `cD` random-oracle queries,
  `mkAdvantage S A ≤ Σ_{t < |recips|} hpkeAdvantage S (mkReduction S A hE hD t)`;
  each reduction asks at most `qH + cD * qD + |recips| * cE` random-oracle and `qD`
  decryption queries per stage
* `mkAdvantage_le_base` — with `hpke_base_indcca` at each step: the sum over the recipient
  positions of the KEM, key-schedule and one-time AEAD terms
* `sampleKeys_bind_update` — resampling one of `n` independent key pairs leaves the
  distribution unchanged

## The reduction

`mkReduction S A hE hD t` embeds the challenge public key at the recipient `i` at position
`t`. It draws all `n` key pairs itself and replaces the public key of `i` by the challenge
key (the sampling lemma `sampleKeys_bind_update` shows the distribution is unchanged), hands
`A` the secret keys of the corrupted set (which does not contain `i`), forwards the random
oracle and the decryption queries for `i`, and answers the decryption queries for other keys
with their secret keys, the decapsulation queries going to the random oracle. Before handing
the message pair to its challenger it seals the right message to the recipients before `t`;
on the challenge it seals the left message to the recipients after `t`. It asks at most
`qH + cD * qD + |recips| * cE` random-oracle and `qD` decryption queries in each stage.

## The adaptive game

Corruption and the recipient list are fixed before the keys are drawn. The adaptive game, in
which the adversary corrupts keys after seeing ciphertexts, needs a guess of the recipient
(a factor `n`) or the generalised selective decryption argument; it is not treated here.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HPKE.MultiKey

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.HPKE.BaseCCA
open scoped ENNReal

/-! ## Sampling `n` key pairs -/

section Keys

variable {X : Type}

/-- `n` independent samples of `kg`, as a function on `Fin n`. -/
noncomputable def sampleKeys (kg : PMF X) : (n : ℕ) → PMF (Fin n → X)
  | 0 => PMF.pure finZeroElim
  | n + 1 => kg.bind fun x => (sampleKeys kg n).map (Fin.cons x)

/-- **Resampling one coordinate.** Replacing the coordinate `i` of `n` independent samples
by a fresh sample does not change the distribution. -/
theorem sampleKeys_bind_update (kg : PMF X) {β : Type} :
    ∀ (n : ℕ) (i : Fin n) (F : (Fin n → X) → PMF β),
      (sampleKeys kg n).bind F =
        kg.bind fun x => (sampleKeys kg n).bind fun ks => F (Function.update ks i x)
  | 0, i, _ => i.elim0
  | n + 1, i, F => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [sampleKeys, PMF.bind_bind, PMF.bind_map, Function.comp_def,
        Fin.update_cons_zero, PMF.bind_const]
    · simp only [sampleKeys, PMF.bind_bind, PMF.bind_map, Function.comp_def, ← Fin.cons_update]
      rw [PMF.bind_comm kg kg]
      exact congrArg _ (funext fun y => sampleKeys_bind_update kg n j fun ks => F (Fin.cons y ks))

end Keys

/-! ## Lifting a random-oracle program -/

section Lift

variable {D H Q R α : Type} [Nonempty H]

/-- A program against the random oracle, as a program against the random oracle and a second
oracle: each query `d` is asked as `inl d`; an answer from the second oracle, which a caller
of the lifted program never gives, is replaced by an arbitrary value. -/
noncomputable def liftRO : OracleAdv D H α → OracleAdv (D ⊕ Q) (H ⊕ R) α
  | .ret a => .ret a
  | .rand p k => .rand p fun b => liftRO (k b)
  | .query d k => .query (.inl d) fun r => liftRO (k (r.elim id fun _ => Classical.arbitrary H))

theorem liftRO_bind {β : Type} (P : OracleAdv D H α) (f : α → OracleAdv D H β) :
    (liftRO (Q := Q) (R := R) (P.bind f)) = (liftRO P).bind fun a => liftRO (f a) := by
  induction P with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.bind, liftRO, ih]
  | query d k ih => simp only [OracleAdv.bind, liftRO, ih]

/-- Substituting a program that answers `inl d` by the random-oracle query `d` undoes the
lift. -/
theorem subst_liftRO (impl : D ⊕ Q → OracleAdv D H (H ⊕ R))
    (himpl : ∀ d, impl (.inl d) = .query d fun h => .ret (.inl h)) (P : OracleAdv D H α) :
    OracleAdv.subst impl (liftRO P) = P := by
  induction P with
  | ret a => rfl
  | rand p k ih => simp only [liftRO, OracleAdv.subst_rand, ih]
  | query d k ih =>
    simp only [liftRO, OracleAdv.subst_query, himpl, OracleAdv.bind, Sum.elim_inl, id, ih]

/-- The lift asks no query of the second oracle. -/
theorem isQueryBoundBy_liftRO_inr (P : OracleAdv D H α) (n : ℕ) :
    (liftRO (Q := Q) (R := R) P).IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1) n := by
  induction P generalizing n with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b n
  | query d k ih => exact ⟨Nat.zero_le _, fun r => ih _ _⟩

/-- The lift asks as many random-oracle queries as the program. -/
theorem isQueryBoundBy_liftRO_inl {P : OracleAdv D H α} {n : ℕ} (hP : P.IsQueryBound n) :
    (liftRO (Q := Q) (R := R) P).IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0) n := by
  induction P generalizing n with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b (hP b)
  | query d k ih =>
    cases n with
    | zero => exact hP.elim
    | succ n => exact ⟨Nat.succ_pos n, fun r => ih _ (hP _)⟩

end Lift

/-- Substitution composes. -/
theorem subst_subst {D D' D'' R R' R'' α : Type} (f : D → OracleAdv D' R' R)
    (g : D' → OracleAdv D'' R'' R') (A : OracleAdv D R α) :
    OracleAdv.subst g (OracleAdv.subst f A) =
      OracleAdv.subst (fun d => OracleAdv.subst g (f d)) A := by
  induction A with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.subst_rand, ih]
  | query d k ih => simp only [OracleAdv.subst_query, OracleAdv.subst_bind, ih]

/-! ## The game -/

section Game

variable {PK SK K C D H Kd AD M CT : Type} {n : ℕ}

variable (S : HPKEBase PK SK K C D H Kd AD M CT)

/-- The query type of the multi-key adversary: random-oracle queries and decryption queries
`(i, enc, ad, ct)` for the key `i`. -/
abbrev MKQuery (n : ℕ) (C D AD CT : Type) : Type := D ⊕ (Fin n × (C × AD × CT))

/-- The challenge ciphertexts, by key: `some (enc, ad, ct)` for a recipient. -/
abbrev Chal (n : ℕ) (C AD CT : Type) : Type := Fin n → Option (C × AD × CT)

/-- The secret keys handed to the adversary: those of the corrupted keys. -/
def leak (cor : Finset (Fin n)) (ks : Fin n → PK × SK) : Fin n → Option SK :=
  fun i => if i ∈ cor then some (ks i).2 else none

/-- The public keys. -/
def pubs (ks : Fin n → PK × SK) : Fin n → PK := fun i => (ks i).1

/-- Sealing the message `m` with associated data `ad` to the public key `pk`. -/
def sealOne (pk : PK) (ad : AD) (m : M) : OracleAdv D H (C × AD × CT) :=
  (S.kem.encaps pk).bind fun e => .ret (e.2, ad, S.aead.enc (S.sched e.1) ad m)

/-- Sealing to the recipients `rs` in order: recipient `i` receives `m₀` when `f i` and `m₁`
otherwise, and its ciphertext is recorded in the challenge table. -/
def sealAll (pks : Fin n → PK) (f : Fin n → Bool) (m₀ m₁ : M) (ad : AD) :
    List (Fin n) → Chal n C AD CT → OracleAdv D H (Chal n C AD CT)
  | [], ch => .ret ch
  | i :: rs, ch => (sealOne S (pks i) ad (if f i then m₀ else m₁)).bind fun c =>
      sealAll pks f m₀ m₁ ad rs (Function.update ch i (some c))

variable [DecidableEq C] [DecidableEq AD] [DecidableEq CT]

/-- The program answering one query of the multi-key adversary against the random oracle:
the decryption query `(i, q)` is answered as `hpkeProg` does for the key `i` and its
challenge. -/
def mkProg (ks : Fin n → PK × SK) (chal : Chal n C AD CT) :
    MKQuery n C D AD CT → OracleAdv D H (H ⊕ Option M)
  | .inl d => .query d fun h => .ret (.inl h)
  | .inr p => hpkeProg S (ks p.1).2 (chal p.1) (.inr p.2)

variable (PK SK C D H AD M CT) in
/-- A two-stage multi-key adversary with `n` keys, at most `qH` random-oracle and `qD`
decryption queries (over all keys) in each stage. The corrupted set and the recipients are
fixed in advance; the recipients are distinct and honest. -/
structure MKAdversary (n qH qD : ℕ) : Type 1 where
  /-- The corrupted keys. -/
  corrupt : Finset (Fin n)
  /-- The recipients of the challenge, in sealing order. -/
  recips : List (Fin n)
  /-- No key receives two challenges. -/
  nodup : recips.Nodup
  /-- No recipient is corrupted. -/
  honest : ∀ i ∈ recips, i ∉ corrupt
  /-- The state passed from the first to the second stage. -/
  St : Type
  /-- The first stage on the public keys and the corrupted secret keys. -/
  choose : (Fin n → PK) → (Fin n → Option SK) →
    OracleAdv (MKQuery n C D AD CT) (H ⊕ Option M) (M × M × AD × St)
  /-- The second stage on the challenge table. -/
  guess : St → Chal n C AD CT → OracleAdv (MKQuery n C D AD CT) (H ⊕ Option M) Bool
  /-- The first-stage random-oracle query bound. -/
  isQueryBoundH₁ : ∀ pk sk, (choose pk sk).IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0) qH
  /-- The first-stage decryption query bound. -/
  isQueryBoundD₁ : ∀ pk sk, (choose pk sk).IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1) qD
  /-- The second-stage random-oracle query bound. -/
  isQueryBoundH₂ : ∀ st ch, (guess st ch).IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0) qH
  /-- The second-stage decryption query bound. -/
  isQueryBoundD₂ : ∀ st ch, (guess st ch).IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1) qD

variable [DecidableEq D] [Fintype H] [Nonempty H]

/-- The game for the key pairs `ks`, recipient `i` receiving the left message when `f i`. -/
noncomputable def mkBody {qH qD : ℕ} (A : MKAdversary PK SK C D H AD M CT n qH qD)
    (f : Fin n → Bool) (ks : Fin n → PK × SK) : PMF Bool :=
  (OracleAdv.run roOracle (OracleAdv.subst (mkProg S ks fun _ => none)
      (A.choose (pubs ks) (leak A.corrupt ks))) emptyTable).bind fun x =>
    (OracleAdv.run roOracle
        (sealAll S (pubs ks) f x.1.1 x.1.2.1 x.1.2.2.1 A.recips fun _ => none) x.2).bind fun y =>
      (OracleAdv.run roOracle (OracleAdv.subst (mkProg S ks y.1) (A.guess x.1.2.2.2 y.1))
        y.2).map Prod.fst

/-- The hybrid game: `n` fresh key pairs, recipient `i` receives the left message when
`f i`. -/
noncomputable def mkHyb {qH qD : ℕ} (A : MKAdversary PK SK C D H AD M CT n qH qD)
    (f : Fin n → Bool) : PMF Bool :=
  (sampleKeys S.kem.keygen n).bind (mkBody S A f)

/-- The multi-key IND-CCA game with challenge bit `b`. -/
noncomputable def mkGame {qH qD : ℕ} (A : MKAdversary PK SK C D H AD M CT n qH qD) (b : Bool) :
    PMF Bool :=
  mkHyb S A fun _ => b

/-- The multi-key IND-CCA advantage. -/
noncomputable def mkAdvantage {qH qD : ℕ} (A : MKAdversary PK SK C D H AD M CT n qH qD) :
    ℝ≥0∞ :=
  Advantage (liftPMF (mkGame S A true)) (liftPMF (mkGame S A false))

end Game

/-! ## Sealing -/

section Sealing

variable {PK SK K C D H Kd AD M CT : Type} {n : ℕ}
variable (S : HPKEBase PK SK K C D H Kd AD M CT)

theorem bind_ret_right {Q R α : Type} (P : OracleAdv Q R α) : P.bind OracleAdv.ret = P := by
  induction P with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.bind, ih]
  | query d k ih => simp only [OracleAdv.bind, ih]

theorem isQueryBound_bind_ret {Q R α β : Type} {P : OracleAdv Q R α} {m : ℕ}
    (hP : P.IsQueryBound m) (g : α → β) :
    (P.bind fun a => OracleAdv.ret (g a)).IsQueryBound m := by
  simpa using OracleAdv.isQueryBound_bind (n := 0) (f := fun a => OracleAdv.ret (g a)) hP
    fun _ => trivial

theorem isQueryBoundBy_bind_ret {Q R α β : Type} {c : Q → ℕ} {P : OracleAdv Q R α} {m : ℕ}
    (hP : P.IsQueryBoundBy c m) (g : α → β) :
    (P.bind fun a => OracleAdv.ret (g a)).IsQueryBoundBy c m := by
  simpa using OracleAdv.isQueryBoundBy_bind (b := 0) (f := fun a => OracleAdv.ret (g a)) hP
    fun _ => trivial

theorem sealAll_append (pks : Fin n → PK) (f : Fin n → Bool) (m₀ m₁ : M) (ad : AD)
    (l₁ l₂ : List (Fin n)) (ch : Chal n C AD CT) :
    sealAll S pks f m₀ m₁ ad (l₁ ++ l₂) ch =
      (sealAll S pks f m₀ m₁ ad l₁ ch).bind (sealAll S pks f m₀ m₁ ad l₂) := by
  induction l₁ generalizing ch with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append, sealAll, OracleAdv.bind_assoc, ih]

theorem sealAll_congr (pks : Fin n → PK) {f g : Fin n → Bool} (m₀ m₁ : M) (ad : AD)
    (l : List (Fin n)) (hfg : ∀ j ∈ l, f j = g j) (ch : Chal n C AD CT) :
    sealAll S pks f m₀ m₁ ad l ch = sealAll S pks g m₀ m₁ ad l ch := by
  induction l generalizing ch with
  | nil => rfl
  | cons j l ih =>
    simp only [sealAll, hfg j List.mem_cons_self,
      ih (fun k hk => hfg k (List.mem_cons_of_mem _ hk))]

/-- Sealing to recipients other than `i` leaves the entry of `i` alone. -/
theorem sealAll_update (pks : Fin n → PK) (f : Fin n → Bool) (m₀ m₁ : M) (ad : AD)
    {i : Fin n} (v : Option (C × AD × CT)) (l : List (Fin n)) (hi : i ∉ l)
    (ch : Chal n C AD CT) :
    sealAll S pks f m₀ m₁ ad l (Function.update ch i v) =
      (sealAll S pks f m₀ m₁ ad l ch).bind fun ch' => .ret (Function.update ch' i v) := by
  induction l generalizing ch with
  | nil => rfl
  | cons j l ih =>
    have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    have hl : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    simp only [sealAll, OracleAdv.bind_assoc]
    refine congrArg _ (funext fun c => ?_)
    rw [Function.update_comm hij, ih hl]

theorem isQueryBound_sealAll {cE : ℕ} (hE : ∀ pk, (S.kem.encaps pk).IsQueryBound cE)
    (pks : Fin n → PK) (f : Fin n → Bool) (m₀ m₁ : M) (ad : AD) (l : List (Fin n))
    (ch : Chal n C AD CT) : (sealAll S pks f m₀ m₁ ad l ch).IsQueryBound (l.length * cE) := by
  induction l generalizing ch with
  | nil => trivial
  | cons j l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact OracleAdv.isQueryBound_bind (isQueryBound_bind_ret (hE _) _) fun c => ih _

end Sealing

/-! ## The reduction -/

section Reduction

variable {PK SK K C D H Kd AD M CT : Type} {n : ℕ}
variable (S : HPKEBase PK SK K C D H Kd AD M CT)
variable [DecidableEq C] [DecidableEq AD] [DecidableEq CT] [Nonempty H]

/-- The program of the reduction embedding the challenge key at `i`: decryption queries for
`i` and random-oracle queries are forwarded; a decryption query for another key `j` is
answered with the secret key of `j` and the challenge `chal j`. -/
noncomputable def redProg (i : Fin n) (ks : Fin n → PK × SK) (chal : Chal n C AD CT) :
    MKQuery n C D AD CT → OracleAdv (D ⊕ (C × AD × CT)) (H ⊕ Option M) (H ⊕ Option M)
  | .inl d => .query (.inl d) .ret
  | .inr p => if p.1 = i then .query (.inr p.2) .ret
      else liftRO (hpkeProg S (ks p.1).2 (chal p.1) (.inr p.2))

/-- The reduction's program under the single-key challenger with key pair `kp` and challenge
`ci` is the multi-key program with `kp` at `i` and `ci` as the challenge of `i`. -/
theorem subst_redProg (i : Fin n) (ks : Fin n → PK × SK) (kp : PK × SK) (chal : Chal n C AD CT)
    (ci : Option (C × AD × CT)) (d : MKQuery n C D AD CT) :
    OracleAdv.subst (hpkeProg S kp.2 ci) (redProg S i ks chal d) =
      mkProg S (Function.update ks i kp) (Function.update chal i ci) d := by
  cases d with
  | inl d => rfl
  | inr p =>
    obtain ⟨j, q⟩ := p
    by_cases hj : j = i
    · subst hj
      simp only [redProg, ite_true, OracleAdv.subst_query, mkProg, Function.update_self]
      exact bind_ret_right _
    · simp only [redProg, hj, ite_false, mkProg, Function.update_of_ne hj]
      exact subst_liftRO _ (fun _ => rfl) _

theorem pubs_update (ks : Fin n → PK × SK) (i : Fin n) (kp : PK × SK) :
    pubs (Function.update ks i kp) = Function.update (pubs ks) i kp.1 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [pubs]
  · simp [pubs, Function.update_of_ne hj]

theorem leak_update (cor : Finset (Fin n)) (ks : Fin n → PK × SK) {i : Fin n} (hi : i ∉ cor)
    (kp : PK × SK) : leak cor (Function.update ks i kp) = leak cor ks := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [leak, hi]
  · simp [leak, Function.update_of_ne hj]

variable {qH qD : ℕ} (A : MKAdversary PK SK C D H AD M CT n qH qD)

/-- The state of the reduction between its stages: its key pairs, the public keys with the
challenge key at `i`, the first-stage output of `A`, and the challenges sealed so far. -/
abbrev RedSt : Type :=
  (Fin n → PK × SK) × (Fin n → PK) × (M × M × AD × A.St) × Chal n C AD CT

/-- The first stage of the reduction at `i` with bits `f`, sealing to `pre`. -/
noncomputable def redChoose (i : Fin n) (f : Fin n → Bool) (pre : List (Fin n)) (pk : PK) :
    OracleAdv (D ⊕ (C × AD × CT)) (H ⊕ Option M) (M × M × AD × RedSt A) :=
  .rand (sampleKeys S.kem.keygen n) fun ks =>
    (OracleAdv.subst (redProg S i ks fun _ => none)
      (A.choose (Function.update (pubs ks) i pk) (leak A.corrupt ks))).bind fun x =>
    (liftRO (sealAll S (Function.update (pubs ks) i pk) f x.1 x.2.1 x.2.2.1 pre
        fun _ => none)).bind fun ch =>
      .ret (x.1, x.2.1, x.2.2.1, (ks, Function.update (pubs ks) i pk, x, ch))

/-- The second stage of the reduction at `i` with bits `f`: it records the challenge `c` as
the ciphertext of `i`, seals to `post` and runs the second stage of `A`. -/
noncomputable def redGuess (i : Fin n) (f : Fin n → Bool) (post : List (Fin n))
    (st : RedSt A) (c : C × CT) : OracleAdv (D ⊕ (C × AD × CT)) (H ⊕ Option M) Bool :=
  (liftRO (sealAll S st.2.1 f st.2.2.1.1 st.2.2.1.2.1 st.2.2.1.2.2.1 post
      (Function.update st.2.2.2 i (some (c.1, st.2.2.1.2.2.1, c.2))))).bind fun ch =>
    OracleAdv.subst (redProg S i st.1 ch) (A.guess st.2.2.1.2.2.2 ch)

/-- The cost charged to a query of `A` for the random-oracle queries of the reduction: one for
a random-oracle query, `cD` for a decryption query. -/
def redCostH (cD : ℕ) (d : MKQuery n C D AD CT) : ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0) d + cD * Sum.elim (fun _ => 0) (fun _ => 1) d

theorem isQueryBoundBy_redProgH {cD : ℕ} (hD : ∀ sk c, (S.kem.decaps sk c).IsQueryBound cD)
    (i : Fin n) (ks : Fin n → PK × SK) (chal : Chal n C AD CT) (d : MKQuery n C D AD CT) :
    (redProg (M := M) S i ks chal d).IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0)
      (redCostH cD d) := by
  cases d with
  | inl d => exact ⟨by simp [redCostH], fun _ => trivial⟩
  | inr p =>
    by_cases hj : p.1 = i
    · simp only [redProg, hj, ite_true]
      exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · simp only [redProg, hj, ite_false]
      refine isQueryBoundBy_liftRO_inl ?_
      simp only [hpkeProg, redCostH, Sum.elim_inr, mul_one, zero_add]
      split_ifs
      · trivial
      · exact isQueryBound_bind_ret (hD _ _) _

theorem isQueryBoundBy_redProgD (i : Fin n) (ks : Fin n → PK × SK) (chal : Chal n C AD CT)
    (d : MKQuery n C D AD CT) :
    (redProg (M := M) S i ks chal d).IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim (fun _ => 0) (fun _ => 1) d) := by
  cases d with
  | inl d => exact ⟨le_rfl, fun _ => trivial⟩
  | inr p =>
    by_cases hj : p.1 = i
    · simp only [redProg, hj, ite_true]
      exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [redProg, hj, ite_false]
      exact isQueryBoundBy_liftRO_inr _ _

omit [DecidableEq C] [DecidableEq AD] [DecidableEq CT] [Nonempty H] in
theorem isQueryBoundBy_redCostH {α : Type} (cD : ℕ)
    {P : OracleAdv (MKQuery n C D AD CT) (H ⊕ Option M) α}
    (hH : P.IsQueryBoundBy (Sum.elim (fun _ => 1) fun _ => 0) qH)
    (hD : P.IsQueryBoundBy (Sum.elim (fun _ => 0) fun _ => 1) qD) :
    P.IsQueryBoundBy (redCostH cD) (qH + cD * qD) :=
  hH.add (hD.mul_left cD)

variable [DecidableEq D] [Fintype H]

/-- **The reduction of the hybrid step** at recipient `i`, with bits `f` (for the recipients
other than `i`), sealing to `pre` before the challenge and to `post` after it. It asks at most
`qH + cD * qD + L * cE` random-oracle and `qD` decryption queries in each stage. -/
noncomputable def mkRed {cE cD : ℕ} (hE : ∀ pk, (S.kem.encaps pk).IsQueryBound cE)
    (hD : ∀ sk c, (S.kem.decaps sk c).IsQueryBound cD) (L : ℕ) (i : Fin n) (f : Fin n → Bool)
    (pre post : List (Fin n)) (hpre : pre.length ≤ L) (hpost : post.length ≤ L) :
    HPKEAdversary PK C D H AD M CT (qH + cD * qD + L * cE) qD where
  St := RedSt A
  choose := redChoose S A i f pre
  guess := redGuess S A i f post
  isQueryBoundH₁ pk := fun ks => by
    refine OracleAdv.isQueryBoundBy_bind
      (OracleAdv.isQueryBoundBy_subst _ _ (isQueryBoundBy_redProgH S hD i ks _)
        (isQueryBoundBy_redCostH cD (A.isQueryBoundH₁ _ _) (A.isQueryBoundD₁ _ _)))
      (fun x => ?_)
    refine (isQueryBoundBy_bind_ret
      (isQueryBoundBy_liftRO_inl (isQueryBound_sealAll S hE _ _ _ _ _ _ _)) _).mono ?_
    have := Nat.mul_le_mul_right cE hpre
    omega
  isQueryBoundD₁ pk := fun ks => by
    refine (OracleAdv.isQueryBoundBy_bind
      (OracleAdv.isQueryBoundBy_subst _ _ (isQueryBoundBy_redProgD S i ks _)
        (A.isQueryBoundD₁ _ _))
      (fun x => isQueryBoundBy_bind_ret (isQueryBoundBy_liftRO_inr _ 0) _)).mono (by omega)
  isQueryBoundH₂ st c := by
    refine OracleAdv.isQueryBoundBy_bind (a := L * cE)
      ((isQueryBoundBy_liftRO_inl (isQueryBound_sealAll S hE _ _ _ _ _ _ _)).mono
        (Nat.mul_le_mul_right cE hpost))
      (fun ch => OracleAdv.isQueryBoundBy_subst _ _ (isQueryBoundBy_redProgH S hD i _ _)
        (isQueryBoundBy_redCostH cD (A.isQueryBoundH₂ _ _) (A.isQueryBoundD₂ _ _))) |>.mono ?_
    omega
  isQueryBoundD₂ st c :=
    (OracleAdv.isQueryBoundBy_bind (isQueryBoundBy_liftRO_inr _ 0)
      (fun ch => OracleAdv.isQueryBoundBy_subst _ _ (isQueryBoundBy_redProgD S i _ _)
        (A.isQueryBoundD₂ _ _))).mono (by omega)

/-! ### The reduction under the single-key challenger -/

/-- The first stage of the reduction against the challenger with key pair `kp`. -/
theorem run_redChoose (i : Fin n) (hi : i ∉ A.corrupt) (f : Fin n → Bool)
    (pre : List (Fin n)) (kp : PK × SK) (T : D → Option H) :
    OracleAdv.run roOracle (OracleAdv.subst (hpkeProg S kp.2 none) (redChoose S A i f pre kp.1))
      T =
    (sampleKeys S.kem.keygen n).bind fun ks =>
      (OracleAdv.run roOracle (OracleAdv.subst (mkProg S (Function.update ks i kp) fun _ => none)
          (A.choose (pubs (Function.update ks i kp)) (leak A.corrupt (Function.update ks i kp))))
          T).bind fun x =>
        (OracleAdv.run roOracle (sealAll S (pubs (Function.update ks i kp)) f x.1.1 x.1.2.1
          x.1.2.2.1 pre fun _ => none) x.2).bind fun y =>
          PMF.pure ((x.1.1, x.1.2.1, x.1.2.2.1,
            (ks, pubs (Function.update ks i kp), x.1, y.1)), y.2) := by
  simp only [redChoose, OracleAdv.subst_rand, OracleAdv.run_rand]
  refine congrArg _ (funext fun ks => ?_)
  have hprog : (fun d => OracleAdv.subst (hpkeProg S kp.2 none)
      (redProg S i ks (fun _ => none) d)) = mkProg S (Function.update ks i kp) fun _ => none := by
    funext d
    rw [subst_redProg]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [OracleAdv.subst_bind, subst_subst, hprog, OracleAdv.run_bind, pubs_update,
    leak_update A.corrupt ks hi]
  refine congrArg _ (funext fun x => ?_)
  rw [OracleAdv.subst_bind, subst_liftRO _ (fun _ => rfl), OracleAdv.run_bind]
  rfl

/-- The second stage of the reduction against the challenger with key pair `kp` and the
challenge `ci` for `i`. -/
theorem run_redGuess (i : Fin n) (f : Fin n → Bool) (post : List (Fin n)) (hpost : i ∉ post)
    (kp : PK × SK) (ks : Fin n → PK × SK) (pks : Fin n → PK) (xA : M × M × AD × A.St)
    (ch : Chal n C AD CT) (c₁ : C) (c₂ : CT) (T : D → Option H) :
    OracleAdv.run roOracle
      (OracleAdv.subst (hpkeProg S kp.2 (some (c₁, xA.2.2.1, c₂)))
        (redGuess S A i f post (ks, pks, xA, ch) (c₁, c₂))) T =
    (OracleAdv.run roOracle (sealAll S pks f xA.1 xA.2.1 xA.2.2.1 post ch) T).bind fun w =>
      OracleAdv.run roOracle
        (OracleAdv.subst
          (mkProg S (Function.update ks i kp) (Function.update w.1 i (some (c₁, xA.2.2.1, c₂))))
          (A.guess xA.2.2.2 (Function.update w.1 i (some (c₁, xA.2.2.1, c₂)))))
        w.2 := by
  rw [redGuess]
  dsimp only
  rw [sealAll_update S _ _ _ _ _ _ _ hpost, liftRO_bind, OracleAdv.bind_assoc,
    OracleAdv.subst_bind, subst_liftRO _ (fun _ => rfl), OracleAdv.run_bind]
  refine congrArg _ (funext fun w => ?_)
  simp only [liftRO, OracleAdv.bind_ret, subst_subst]
  congr 2
  funext d
  rw [subst_redProg, Function.update_idem]

/-- **The hybrid step.** For recipients `pre ++ i :: post` with `i` neither in `pre` nor in
`post` nor corrupted, the single-key game of the reduction at `i` with bits `f` and
challenge bit `b` is the hybrid with the bits `f` updated at `i` to `b`. -/
theorem hpkeGame_mkRed {cE cD : ℕ} (hE : ∀ pk, (S.kem.encaps pk).IsQueryBound cE)
    (hD : ∀ sk c, (S.kem.decaps sk c).IsQueryBound cD) (L : ℕ) (i : Fin n) (f : Fin n → Bool)
    (pre post : List (Fin n)) (hpre : pre.length ≤ L) (hpost : post.length ≤ L)
    (hrs : A.recips = pre ++ i :: post) (hipre : i ∉ pre) (hipost : i ∉ post)
    (hi : i ∉ A.corrupt) (b : Bool) :
    hpkeGame S (mkRed S A hE hD L i f pre post hpre hpost) b =
      mkHyb S A (Function.update f i b) := by
  have hfpre : ∀ j ∈ pre, Function.update f i b j = f j := fun j hj =>
    Function.update_of_ne (fun h : j = i => hipre (h ▸ hj)) _ _
  have hfpost : ∀ j ∈ post, Function.update f i b j = f j := fun j hj =>
    Function.update_of_ne (fun h : j = i => hipost (h ▸ hj)) _ _
  unfold hpkeGame mkHyb
  rw [sampleKeys_bind_update S.kem.keygen n i]
  refine congrArg _ (funext fun kp => ?_)
  simp only [mkRed]
  rw [run_redChoose S A i hi f pre kp emptyTable, PMF.bind_bind]
  refine congrArg _ (funext fun ks => ?_)
  rw [mkBody, PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [hrs, sealAll_append, sealAll_congr S _ _ _ _ pre hfpre, OracleAdv.run_bind,
    PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [PMF.pure_bind, chalCT]
  simp only [run_redGuess S A i f post hipost kp]
  simp only [sealAll, sealOne, OracleAdv.bind_assoc, OracleAdv.bind_ret, OracleAdv.run_bind,
    PMF.bind_bind, Function.update_self, pubs_update]
  refine congrArg _ (funext fun e => ?_)
  rw [sealAll_update S _ _ _ _ _ _ _ hipost, sealAll_congr S _ _ _ _ post hfpost,
    OracleAdv.run_bind, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun w => ?_)
  simp only [OracleAdv.run_ret, PMF.pure_bind]

end Reduction

/-! ## The hybrid argument -/

section Hybrid

variable {PK SK K C D H Kd AD M CT : Type} {n : ℕ}
variable (S : HPKEBase PK SK K C D H Kd AD M CT)
variable [DecidableEq C] [DecidableEq AD] [DecidableEq CT] [Nonempty H] [DecidableEq D]
  [Fintype H]
variable {qH qD : ℕ} (A : MKAdversary PK SK C D H AD M CT n qH qD)

/-- The bits of the hybrid `t`: the recipients at the positions before `t` receive the right
message, the others the left one. -/
def hybBits (t : ℕ) : Fin n → Bool := fun j => decide (j ∉ A.recips.take t)

/-- **The reduction of the hybrid step `t`**: the single-key HPKE adversary embedding the
challenge key at the recipient at position `t`. -/
noncomputable def mkReduction {cE cD : ℕ} (hE : ∀ pk, (S.kem.encaps pk).IsQueryBound cE)
    (hD : ∀ sk c, (S.kem.decaps sk c).IsQueryBound cD) (t : Fin A.recips.length) :
    HPKEAdversary PK C D H AD M CT (qH + cD * qD + A.recips.length * cE) qD :=
  mkRed S A hE hD A.recips.length A.recips[t] (hybBits A t) (A.recips.take t)
    (A.recips.drop (t + 1)) (by rw [List.length_take]; exact min_le_right _ _)
    (by rw [List.length_drop]; exact Nat.sub_le _ _)

omit [DecidableEq C] [DecidableEq AD] [DecidableEq CT] [Nonempty H] [DecidableEq D]
  [Fintype H] in
theorem notMem_of_nodup_middle {pre post : List (Fin n)} {i : Fin n}
    (h : (pre ++ i :: post).Nodup) : i ∉ pre ∧ i ∉ post := by
  have h' := List.nodup_middle.1 h
  rw [List.nodup_cons, List.mem_append, not_or] at h'
  exact h'.1

/-- The hybrid game depends on the bits only at the recipients. -/
theorem mkHyb_congr {f g : Fin n → Bool} (h : ∀ j ∈ A.recips, f j = g j) :
    mkHyb S A f = mkHyb S A g := by
  unfold mkHyb
  refine congrArg _ (funext fun ks => ?_)
  unfold mkBody
  refine congrArg _ (funext fun x => ?_)
  rw [sealAll_congr S _ _ _ _ _ h]

omit [DecidableEq C] [DecidableEq AD] [DecidableEq CT] [Nonempty H] [DecidableEq D]
  [Fintype H] in
/-- **Telescoping.** The advantage between the first and the last of `m + 1` games is at most
the sum of the advantages of consecutive games. -/
theorem advantage_telescope (G : ℕ → SPComp Bool) (m : ℕ) :
    Advantage (G 0) (G m) ≤ ∑ t ∈ Finset.range m, Advantage (G t) (G (t + 1)) := by
  induction m with
  | zero => simp [Advantage]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (advantage_triangle _ (G m) _).trans (add_le_add ih le_rfl)

/-- **Multi-key HPKE Base mode is IND-CCA secure, by a hybrid over the recipients.** For a
KEM whose encapsulation asks at most `cE` and decapsulation at most `cD` random-oracle
queries, every multi-key adversary `A` with at most `qH` random-oracle and `qD` decryption
queries in each stage has

`mkAdvantage S A ≤ Σ_{t < |A.recips|} hpkeAdvantage S (mkReduction S A hE hD t)`,

where each `mkReduction S A hE hD t` is a single-key HPKE adversary with at most
`qH + cD * qD + |A.recips| * cE` random-oracle and `qD` decryption queries in each stage. -/
theorem mkAdvantage_le {cE cD : ℕ} (hE : ∀ pk, (S.kem.encaps pk).IsQueryBound cE)
    (hD : ∀ sk c, (S.kem.decaps sk c).IsQueryBound cD) :
    mkAdvantage S A ≤ ∑ t : Fin A.recips.length, hpkeAdvantage S (mkReduction S A hE hD t) := by
  set G : ℕ → SPComp Bool := fun t => liftPMF (mkHyb S A (hybBits A t)) with hG
  have h0 : liftPMF (mkGame S A true) = G 0 := by
    simp only [hG, mkGame]
    exact congrArg liftPMF (congrArg (mkHyb S A) (funext fun j => by simp [hybBits]))
  have hL : liftPMF (mkGame S A false) = G A.recips.length := by
    simp only [hG, mkGame]
    refine congrArg _ (mkHyb_congr S A fun j hj => ?_)
    simp [hybBits, List.take_length, hj]
  have hstep : ∀ t : Fin A.recips.length,
      Advantage (G t) (G (t + 1)) = hpkeAdvantage S (mkReduction S A hE hD t) := by
    intro t
    have hrs : A.recips = A.recips.take t ++ A.recips[t] :: A.recips.drop (t + 1) := by
      conv_lhs => rw [← List.take_append_drop (t : ℕ) A.recips]
      rw [List.drop_eq_getElem_cons t.2]
      rfl
    have hnd := notMem_of_nodup_middle (hrs ▸ A.nodup)
    have hi : A.recips[t] ∉ A.corrupt := A.honest _ (List.getElem_mem _)
    have htrue : Function.update (hybBits A t) A.recips[t] true = hybBits A t := by
      have : hybBits A t A.recips[t] = true := by
        simp only [hybBits, decide_eq_true_eq]; exact hnd.1
      rw [← this, Function.update_eq_self]
    have htake : A.recips.take (t + 1) = A.recips.take t ++ [A.recips[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem t.2]
      rfl
    have hfalse : Function.update (hybBits A t) A.recips[t] false = hybBits A (t + 1) := by
      funext j
      simp only [hybBits, htake, List.mem_append, List.mem_singleton, not_or]
      by_cases hj : j = A.recips[t]
      · rw [hj, Function.update_self]; simp
      · have hj' : ¬ j = A.recips[(t : ℕ)] := hj
        rw [Function.update_of_ne hj]; simp [hybBits, hj']
    unfold hpkeAdvantage mkReduction
    rw [hpkeGame_mkRed S A hE hD _ _ _ _ _ _ _ hrs hnd.1 hnd.2 hi,
      hpkeGame_mkRed S A hE hD _ _ _ _ _ _ _ hrs hnd.1 hnd.2 hi, htrue, hfalse]
  unfold mkAdvantage
  rw [h0, hL]
  refine (advantage_telescope G _).trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ => hstep t

/-- **The bound in base-primitive terms.** With `hpke_base_indcca` at each hybrid step: for a
KEM correct for every random-oracle function, the multi-key advantage is at most the sum over
the recipient positions `t` of the KEM, key-schedule and one-time AEAD terms of the single-key
proof at `mkReduction S A hE hD t`. -/
theorem mkAdvantage_le_base {cE cD : ℕ} [Fintype K] [Nonempty K] [Fintype D] [Fintype Kd]
    [Nonempty Kd] (hcorr : ROMCorrect S.kem)
    (hE : ∀ pk, (S.kem.encaps pk).IsQueryBound cE)
    (hD : ∀ sk c, (S.kem.decaps sk c).IsQueryBound cD) :
    mkAdvantage S A ≤ ∑ t : Fin A.recips.length,
      (romINDCCAAdvantage S.kem (kemReduction S (mkReduction S A hE hD t) true) +
        schedAdvantage S.sched (schedReduction S (mkReduction S A hE hD t) true) +
        otctxtAdvantage S.aead (ctxtReduction S (mkReduction S A hE hD t) true) +
        otcpaAdvantage S.aead (cpaReduction S (mkReduction S A hE hD t)) +
        otctxtAdvantage S.aead (ctxtReduction S (mkReduction S A hE hD t) false) +
        schedAdvantage S.sched (schedReduction S (mkReduction S A hE hD t) false) +
        romINDCCAAdvantage S.kem (kemReduction S (mkReduction S A hE hD t) false)) :=
  (mkAdvantage_le S A hE hD).trans
    (Finset.sum_le_sum fun t _ => hpke_base_indcca S hcorr (mkReduction S A hE hD t))

end Hybrid

end CatCrypt.Crypto.HPKE.MultiKey
