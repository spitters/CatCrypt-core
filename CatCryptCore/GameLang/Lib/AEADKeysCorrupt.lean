/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADKeys
/-!
# CryptoVerif's `int_ctxt_corrupt` of a one-time AEAD as an equivalence of the library

The equivalence is built by `CvEquiv.ofReuse` from the one-shot games `ctxtCorOne`, whose
replications are its sides.

The INT-CTXT equivalence with corruption of a one-time AEAD `E` with `n` keys. The keys are one
table of `n` uniform keys, the key variable `vk`; the seals are recorded in the log of the cell
`cl`, as in `int_ctxt` (`AEADKeys.lean`); the corruptions are recorded in the table of flags of
the cell `cf`. `enc(j, ad, m)` seals as in `int_ctxt`; `corrupt(j)` sets the flag of the slot `j`
and returns the key of the slot on both sides; `dec(j, ad, ct)` decrypts really on the left side,
and on the right side really once the slot is corrupted and from the log before.

The shallow game `ctxtCorGame E ideal` is the one-time game of one slot, whose state is the sealed
triple and the corruption flag. The replication of each side, within the grade, accepts every
adversary as the eager sessions of `ctxtCorGame E ideal`, hence as `aeadCtxtCorL` or
`aeadCtxtCorR`, against the relabelled adversary (`accept_ctxtCorPkg`). The bound of the
equivalence is the advantage between `aeadCtxtCorL` and `aeadCtxtCorR` at the relabelled
adversary. For a correct AEAD and a query-bounded adversary, `aeadCtxtCor_adv_le` bounds it by
one-time INT-CTXT advantages of the reduction `ctxtCorKeyRed`: at a slot, the reduction runs the
adversary until its corruption of the slot and stops there, since after the corruption both games
decrypt really, and before it the ideal decryption is the lookup in the sealed triple, which the
reduction computes itself.

## Main results

* `CtxtCorQ`, `ctxtCorOracle`, `ctxtCorGame`, `aeadCtxtCorL`, `aeadCtxtCorR` — the one-time
  INT-CTXT games with corruption and their multi-slot pair.
* `ctxtCorStage₁`, `ctxtCorStage₂`, `ctxtCorOneRed`, `ctxtCorKeyRed` — the reduction to one-time
  INT-CTXT.
* `ctxtCor_le_otctxt`, `aeadCtxtCor_adv_le` — the bounds by one-time INT-CTXT advantages.
* `CtxtCorSyms` — a one-time AEAD, its key tables, its logs and its tables of corruption flags in
  a signature.
* `CtxtCorOp`, `ctxtCorOne`, `ctxtCorPkg`, `ctxtCorPkg_sideB` — the operations, the one-shot game
  and the side packages of `int_ctxt_corrupt`.
* `ctxtCorDec`, `ctxtCorEncA` — the relabelling of queries and answers to those of the eager
  sessions.
* `accept_ctxtCorPkg` — the replication of a side accepts as the eager sessions of `ctxtCorGame`.
* `aeadCtxtCorEquiv`, `aeadCtxtCorBound_le` — `int_ctxt_corrupt` as an equivalence of the
  library, and its bound by one-time INT-CTXT advantages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HPKE.BaseCCA
open scoped ENNReal

section Shallow

variable {Kd AD M CT : Type}

/-- Queries of the one-time INT-CTXT games with corruption: encrypt a message, decrypt a
ciphertext, or reveal the key. -/
inductive CtxtCorQ (AD M CT : Type)
  /-- Encrypt `m` under the associated data `ad`. -/
  | enc (ad : AD) (m : M)
  /-- Decrypt `ct` under the associated data `ad`. -/
  | dec (ad : AD) (ct : CT)
  /-- Reveal the key. -/
  | corrupt

/-- An adversary of the one-time INT-CTXT game with corruption: the answers are those of the
one-time INT-CTXT game or the key. -/
abbrev CtxtCorAdv (Kd AD M CT : Type) :=
  OracleAdv (CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) Bool

variable [DecidableEq AD] [DecidableEq CT]

/-- The answer of the one-time INT-CTXT oracle with corruption, with key `kd`, from the sealed
triple and the corruption flag `s`: an encryption is answered as by `ctxtAns`, a decryption as by
`ctxtAns`, ideally only while the flag is unset, and the corruption reveals `kd`. -/
def ctxtCorAns (E : OTAEAD Kd AD M CT) (ideal : Bool) (kd : Kd)
    (s : Option (AD × M × CT) × Bool) : CtxtCorQ AD M CT → Option (CT ⊕ M) ⊕ Kd
  | .enc ad m => .inl (ctxtAns E ideal kd s.1 (.enc ad m))
  | .dec ad ct => .inl (ctxtAns E (ideal && !s.2) kd s.1 (.dec ad ct))
  | .corrupt => .inr kd

/-- The sealed triple and the corruption flag after a query of the one-time INT-CTXT oracle with
corruption: an encryption moves the triple as `ctxtNext`, and the corruption sets the flag. -/
def ctxtCorNext (E : OTAEAD Kd AD M CT) (kd : Kd) (s : Option (AD × M × CT) × Bool) :
    CtxtCorQ AD M CT → Option (AD × M × CT) × Bool
  | .enc ad m => (ctxtNext E kd s.1 (.enc ad m), s.2)
  | .dec _ _ => s
  | .corrupt => (s.1, true)

/-- **The one-time INT-CTXT oracle with corruption**, the point mass at `ctxtCorAns` and
`ctxtCorNext`. -/
noncomputable def ctxtCorOracle (E : OTAEAD Kd AD M CT) (ideal : Bool) (kd : Kd)
    (s : Option (AD × M × CT) × Bool) (d : CtxtCorQ AD M CT) :
    PMF ((Option (CT ⊕ M) ⊕ Kd) × (Option (AD × M × CT) × Bool)) :=
  PMF.pure (ctxtCorAns E ideal kd s d, ctxtCorNext E kd s d)

variable [Fintype Kd] [Nonempty Kd] (E : OTAEAD Kd AD M CT)

/-- **The one-time INT-CTXT game with corruption**: a uniform key, no seal and the flag unset at
the start; real decryption when `ideal` is false, and, when `ideal` is true, decryption that
accepts only the sealed ciphertext until the corruption and is real after it. -/
noncomputable def ctxtCorGame (ideal : Bool) :
    KeyedGame (CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) where
  Key := Kd
  State := Option (AD × M × CT) × Bool
  keyDist := PMF.uniformFintype Kd
  oracle := ctxtCorOracle E ideal
  init := (none, false)

/-- The left game of multi-key INT-CTXT with corruption: `n` keys, real decryption. -/
noncomputable def aeadCtxtCorL (n : ℕ) :
    KeyedGame (Fin n × CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) :=
  instL (ctxtCorGame E false) (ctxtCorGame E true) n

/-- The right game of multi-key INT-CTXT with corruption: `n` keys, decryption accepting only
sealed ciphertexts at the slots not corrupted. -/
noncomputable def aeadCtxtCorR (n : ℕ) :
    KeyedGame (Fin n × CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) :=
  instR (ctxtCorGame E false) (ctxtCorGame E true) n

end Shallow

/-! ## The reduction to one-time INT-CTXT -/

section Reduction

variable {Kd AD M CT : Type} [DecidableEq AD] [DecidableEq CT]

/-- The second stage of the reduction with corruption: a run after the seal of `(ad, m, ct)`
until the corruption. Encryptions are refused; a decryption of the sealed ciphertext is answered
with the sealed message, any other decryption is forwarded, and the corruption ends the run. -/
def ctxtCorStage₂ (ad : AD) (m : M) (ct : CT) :
    CtxtCorAdv Kd AD M CT → OracleAdv (AD × CT) (Option M) Unit
  | .ret _ => .ret ()
  | .rand p k => .rand p fun x => ctxtCorStage₂ ad m ct (k x)
  | .query (.enc _ _) k => ctxtCorStage₂ ad m ct (k (.inl none))
  | .query (.dec a c) k =>
    if a = ad ∧ c = ct then ctxtCorStage₂ ad m ct (k (.inl (some (.inr m))))
    else .query (a, c) fun r => ctxtCorStage₂ ad m ct (k (.inl (r.map .inr)))
  | .query .corrupt _ => .ret ()

omit [DecidableEq AD] [DecidableEq CT] in
variable (Kd AD M CT) in
/-- The paths of an adversary with corruption to an encryption query: at a sampling node the
sampled value, at a decryption query its answer, and at an encryption query the end of the path;
a run that ends or corrupts before encrypting has no path. The type of paths is in `Type`. -/
def CtxtCorPos : CtxtCorAdv Kd AD M CT → Type
  | .ret _ => Empty
  | .rand (β := β) _ k => (x : β) × CtxtCorPos (k x)
  | .query (.enc _ _) _ => Unit
  | .query (.dec _ _) k => (r : Option M) × CtxtCorPos (k (.inl (r.map .inr)))
  | .query .corrupt _ => Empty

omit [DecidableEq AD] [DecidableEq CT] in
/-- The associated data and message at the end of a path, and the continuation of the adversary
on the ciphertext. -/
def ctxtCorSeal : (B : CtxtCorAdv Kd AD M CT) → CtxtCorPos Kd AD M CT B →
    AD × M × (CT → CtxtCorAdv Kd AD M CT)
  | .ret _, p => p.elim
  | .rand _ k, ⟨x, p⟩ => ctxtCorSeal (k x) p
  | .query (.enc ad m) k, _ => (ad, m, fun ct => k (.inl (some (.inl ct))))
  | .query (.dec _ _) k, ⟨r, p⟩ => ctxtCorSeal (k (.inl (r.map .inr))) p
  | .query .corrupt _, p => p.elim

omit [DecidableEq AD] [DecidableEq CT] in
/-- The first stage of the reduction with corruption: a run until the first encryption,
decryptions forwarded; the path reached is passed to the second stage through `w`. An adversary
that ends or corrupts before encrypting returns the default pair and no path. -/
def ctxtCorStage₁ [Inhabited AD] [Inhabited M] {T : Type} :
    (B : CtxtCorAdv Kd AD M CT) → (CtxtCorPos Kd AD M CT B → T) →
      OracleAdv (AD × CT) (Option M) (AD × M × Option T)
  | .ret _, _ => .ret (default, default, none)
  | .rand p k, w => .rand p fun x => ctxtCorStage₁ (k x) fun y => w ⟨x, y⟩
  | .query (.enc ad m) _, w => .ret (ad, m, some (w ()))
  | .query (.dec a c) k, w =>
    .query (a, c) fun r => ctxtCorStage₁ (k (.inl (r.map .inr))) fun y => w ⟨r, y⟩
  | .query .corrupt _, _ => .ret (default, default, none)

omit [DecidableEq AD] [DecidableEq CT] in
/-- The continuation at the end of a path of a `q`-query adversary asks at most `q` queries. -/
theorem isQueryBound_ctxtCorSeal (B : CtxtCorAdv Kd AD M CT) (p : CtxtCorPos Kd AD M CT B)
    (ct : CT) : ∀ q, B.IsQueryBound q → ((ctxtCorSeal B p).2.2 ct).IsQueryBound q := by
  induction B with
  | ret _ => exact p.elim
  | rand _ k ih => intro q h; exact ih _ p.2 q (h p.1)
  | query d k ih =>
    intro q h
    cases d with
    | enc ad m =>
      cases q with
      | zero => exact h.elim
      | succ q => exact (h _).mono (Nat.le_succ q)
    | dec a c =>
      cases q with
      | zero => exact h.elim
      | succ q => exact (ih _ p.2 q (h _)).mono (Nat.le_succ q)
    | corrupt => exact p.elim

omit [DecidableEq AD] [DecidableEq CT] in
/-- The first stage of a `q`-query adversary asks at most `q` queries. -/
theorem isQueryBound_ctxtCorStage₁ [Inhabited AD] [Inhabited M] {T : Type}
    (B : CtxtCorAdv Kd AD M CT) : ∀ (w : CtxtCorPos Kd AD M CT B → T) (q : ℕ),
      B.IsQueryBound q → (ctxtCorStage₁ B w).IsQueryBound q := by
  induction B with
  | ret _ => intro _ _ _; trivial
  | rand _ k ih => intro w q h; exact fun x => ih x _ q (h x)
  | query d k ih =>
    intro w q h
    cases d with
    | enc ad m => trivial
    | dec a c =>
      cases q with
      | zero => exact h.elim
      | succ q => exact fun r => ih _ _ q (h _)
    | corrupt => trivial

/-- The second stage of a `q`-query adversary asks at most `q` queries. -/
theorem isQueryBound_ctxtCorStage₂ (ad : AD) (m : M) (ct : CT) (B : CtxtCorAdv Kd AD M CT) :
    ∀ q, B.IsQueryBound q → (ctxtCorStage₂ ad m ct B).IsQueryBound q := by
  induction B with
  | ret _ => intro _ _; trivial
  | rand _ k ih => intro q h; exact fun x => ih x q (h x)
  | query d k ih =>
    intro q h
    cases d with
    | enc a m' =>
      cases q with
      | zero => exact h.elim
      | succ q => exact (ih _ q (h _)).mono (Nat.le_succ q)
    | dec a c =>
      cases q with
      | zero => exact h.elim
      | succ q =>
        simp only [ctxtCorStage₂]
        split_ifs
        · exact (ih _ q (h _)).mono (Nat.le_succ q)
        · exact fun r => ih _ q (h _)
    | corrupt => trivial

/-- **The reduction with corruption to one-time INT-CTXT.** The first stage runs `B` until its
first encryption, forwarding decryptions, and stops at a corruption; the path reached is the state
of the adversary of core. The second stage continues `B` from the path, with the sealed triple in
hand, until the corruption. -/
def ctxtCorOneRed [Inhabited AD] [Inhabited M] (q : ℕ) (B : CtxtCorAdv Kd AD M CT)
    (hB : B.IsQueryBound q) : OTCTXTAdversary AD M CT q where
  St := Option (CtxtCorPos Kd AD M CT B)
  choose := ctxtCorStage₁ B id
  guess := fun st ct => match st with
    | none => .ret ()
    | some p =>
      ctxtCorStage₂ (ctxtCorSeal B p).1 (ctxtCorSeal B p).2.1 ct ((ctxtCorSeal B p).2.2 ct)
  isQueryBound₁ := isQueryBound_ctxtCorStage₁ B id q hB
  isQueryBound₂ := fun st ct => by
    rcases st with _ | p
    · trivial
    · exact isQueryBound_ctxtCorStage₂ _ _ _ _ _ (isQueryBound_ctxtCorSeal B p ct q hB)

variable (E : OTAEAD Kd AD M CT)

/-- The probability that `B` outputs `true` against the oracle with corruption with key `kd`
from `s`. -/
noncomputable def ctxtCorAcc (ideal : Bool) (kd : Kd) (B : CtxtCorAdv Kd AD M CT)
    (s : Option (AD × M × CT) × Bool) : ℝ≥0∞ :=
  (OracleAdv.run (ctxtCorOracle E ideal kd) B s).map Prod.fst true

/-- After the corruption, a run against the oracle with corruption does not depend on the ideal
flag. -/
theorem run_ctxtCorOracle_corrupted {α : Type} (b : Bool) (kd : Kd)
    (B : OracleAdv (CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) α) :
    ∀ s : Option (AD × M × CT), OracleAdv.run (ctxtCorOracle E b kd) B (s, true) =
      OracleAdv.run (ctxtCorOracle E false kd) B (s, true) := by
  induction B with
  | ret a => intro s; rfl
  | rand p k ih => intro s; simp only [OracleAdv.run_rand, ih]
  | query d k ih =>
    intro s
    cases d <;> simp only [OracleAdv.run_query, ctxtCorOracle, PMF.pure_bind, ctxtCorAns,
      ctxtCorNext, ctxtAns, Bool.not_true, Bool.and_false] <;> exact ih _ _

/-- After the seal of `(ad, m, ct)`, with `ct` the encryption of `m`, and before the corruption,
two runs with ideal flags of opposite values accept with probabilities differing by at most the
probability that the second stage forges. -/
theorem ctxtCorAcc_stage₂_le (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (kd : Kd)
    (ad : AD) (m : M) (ct : CT) (hct : ct = E.enc kd ad m) (b : Bool)
    (B : CtxtCorAdv Kd AD M CT) :
    ∀ fl, ctxtCorAcc E b kd B (some (ad, m, ct), false) ≤
      ctxtCorAcc E (!b) kd B (some (ad, m, ct), false) +
        ((OracleAdv.run (otDecOracle E kd (some (ad, ct))) (ctxtCorStage₂ ad m ct B) fl).map
          Prod.snd) true := by
  have hle1 : ∀ c s, ctxtCorAcc E b kd c s ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  induction B with
  | ret r => intro fl; simp [ctxtCorAcc]
  | rand p k ih =>
    intro fl
    simp only [ctxtCorAcc, ctxtCorStage₂, OracleAdv.run_rand, PMF.map_bind,
      PMF.bind_apply] at ih ⊢
    rw [← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    exact ih x fl
  | query d k ih =>
    intro fl
    cases d with
    | enc a m' =>
      simp only [ctxtCorAcc, ctxtCorStage₂, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns,
        ctxtCorNext, ctxtAns, ctxtNext, PMF.pure_bind]
      exact ih _ fl
    | dec a c =>
      by_cases hd : a = ad ∧ c = ct
      · obtain ⟨rfl, rfl⟩ := hd
        have hans : ∀ i : Bool, ctxtCorAcc E i kd (.query (.dec a c) k) (some (a, m, c), false) =
            ctxtCorAcc E i kd (k (.inl (some (.inr m)))) (some (a, m, c), false) := by
          intro i
          cases i <;> simp [ctxtCorAcc, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns,
            ctxtCorNext, ctxtAns, ctxtLookup, hct, hc]
        rw [hans, hans]
        simp only [ctxtCorStage₂, and_self, ↓reduceIte]
        exact ih _ fl
      · have hne : ((ad, ct) : AD × CT) ≠ (a, c) := fun h =>
          hd ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
        have hd' : ¬ (ad = a ∧ ct = c) := fun h => hne (Prod.ext h.1 h.2)
        have hans : ∀ i : Bool,
            ctxtCorAcc E i kd (.query (.dec a c) k) (some (ad, m, ct), false) =
              ctxtCorAcc E i kd (k (.inl (if i then none else (E.dec kd a c).map .inr)))
                (some (ad, m, ct), false) := by
          intro i
          cases i <;> simp [ctxtCorAcc, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns,
            ctxtCorNext, ctxtAns, ctxtLookup, hd']
        have hotd : OracleAdv.run (otDecOracle E kd (some (ad, ct)))
            (ctxtCorStage₂ ad m ct (.query (.dec a c) k)) fl =
            OracleAdv.run (otDecOracle E kd (some (ad, ct)))
              (ctxtCorStage₂ ad m ct (k (.inl ((E.dec kd a c).map .inr))))
              (fl || (E.dec kd a c).isSome) := by
          simp [ctxtCorStage₂, hd, OracleAdv.run_query, otDecOracle, hne]
        rw [hans, hans, hotd]
        cases hr : E.dec kd a c with
        | none =>
          simp only [Option.map_none, ite_self, Option.isSome_none, Bool.or_false]
          exact ih _ fl
        | some m' =>
          simp only [Option.isSome_some, Bool.or_true, Option.map_some]
          rw [run_otDecOracle_flag]
          simp only [PMF.pure_apply, ↓reduceIte]
          exact (hle1 _ _).trans le_add_self
    | corrupt =>
      have hacc : ∀ i : Bool, ctxtCorAcc E i kd (.query .corrupt k) (some (ad, m, ct), false) =
          ctxtCorAcc E false kd (k (.inr kd)) (some (ad, m, ct), true) := by
        intro i
        simp only [ctxtCorAcc, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns, ctxtCorNext,
          PMF.pure_bind, run_ctxtCorOracle_corrupted]
      rw [hacc, hacc]
      exact le_self_add

/-- Before the seal and the corruption, two runs with ideal flags of opposite values accept with
probabilities differing by at most the probability that the first stage or its continuation
forges. -/
theorem ctxtCorAcc_stage₁_le [Inhabited AD] [Inhabited M] {T : Type}
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (kd : Kd) (b : Bool)
    (g : Option T → CT → OracleAdv (AD × CT) (Option M) Unit) (B : CtxtCorAdv Kd AD M CT) :
    ∀ (w : CtxtCorPos Kd AD M CT B → T), (∀ y ct, g (some (w y)) ct =
        ctxtCorStage₂ (ctxtCorSeal B y).1 (ctxtCorSeal B y).2.1 ct ((ctxtCorSeal B y).2.2 ct)) →
      ∀ fl, ctxtCorAcc E b kd B (none, false) ≤ ctxtCorAcc E (!b) kd B (none, false) +
        ((OracleAdv.run (otDecOracle E kd none) (ctxtCorStage₁ B w) fl).bind fun x =>
          (OracleAdv.run (otDecOracle E kd (some (x.1.1, E.enc kd x.1.1 x.1.2.1)))
            (g x.1.2.2 (E.enc kd x.1.1 x.1.2.1)) x.2).map Prod.snd) true := by
  have hle1 : ∀ c s, ctxtCorAcc E b kd c s ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  induction B with
  | ret r => intro _ _ fl; simp [ctxtCorAcc]
  | rand p k ih =>
    intro w hg fl
    simp only [ctxtCorAcc, ctxtCorStage₁, OracleAdv.run_rand, PMF.map_bind, PMF.bind_bind,
      PMF.bind_apply] at ih ⊢
    rw [← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    exact ih x (fun y => w ⟨x, y⟩) (fun y ct => hg ⟨x, y⟩ ct) fl
  | query d k ih =>
    intro w hg fl
    cases d with
    | enc ad m =>
      have hacc : ∀ i : Bool, ctxtCorAcc E i kd (.query (.enc ad m) k) (none, false) =
          ctxtCorAcc E i kd (k (.inl (some (.inl (E.enc kd ad m)))))
            (some (ad, m, E.enc kd ad m), false) := by
        intro i
        simp [ctxtCorAcc, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns, ctxtCorNext, ctxtAns,
          ctxtNext]
      rw [hacc, hacc]
      simp only [ctxtCorStage₁, OracleAdv.run_ret, PMF.pure_bind]
      rw [hg () (E.enc kd ad m)]
      exact ctxtCorAcc_stage₂_le E hc kd ad m _ rfl b _ fl
    | dec a c =>
      have hans : ∀ i : Bool, ctxtCorAcc E i kd (.query (.dec a c) k) (none, false) =
          ctxtCorAcc E i kd (k (.inl (if i then none else (E.dec kd a c).map .inr)))
            (none, false) := by
        intro i
        cases i <;> simp [ctxtCorAcc, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns,
          ctxtCorNext, ctxtAns, ctxtLookup]
      rw [hans, hans]
      simp only [ctxtCorStage₁, OracleAdv.run_query, otDecOracle, PMF.pure_bind, reduceCtorEq,
        ↓reduceIte]
      cases hr : E.dec kd a c with
      | none =>
        simp only [Option.map_none, ite_self, Option.isSome_none, Bool.or_false]
        exact ih _ (fun y => w ⟨none, y⟩) (fun y ct => hg ⟨none, y⟩ ct) fl
      | some m' =>
        simp only [Option.isSome_some, Bool.or_true, Option.map_some]
        rw [bind_otDecOracle_flag (α := AD × M × Option T) (β := Unit) E kd none _
          (fun a => some (a.1, E.enc kd a.1 a.2.1)) (fun a => g a.2.2 (E.enc kd a.1 a.2.1))]
        simp only [PMF.pure_apply, ↓reduceIte]
        exact (hle1 _ _).trans le_add_self
    | corrupt =>
      have hacc : ∀ i : Bool, ctxtCorAcc E i kd (.query .corrupt k) (none, false) =
          ctxtCorAcc E false kd (k (.inr kd)) (none, true) := by
        intro i
        simp only [ctxtCorAcc, OracleAdv.run_query, ctxtCorOracle, ctxtCorAns, ctxtCorNext,
          PMF.pure_bind, run_ctxtCorOracle_corrupted]
      rw [hacc, hacc]
      exact le_self_add

variable [Fintype Kd] [Nonempty Kd]

/-- **Single-key INT-CTXT with corruption.** For a correct AEAD and a `q`-query adversary `B`, the
advantage between the real and ideal decryption games with corruption is at most the one-time
INT-CTXT advantage of the reduction `ctxtCorOneRed q B hB`. -/
theorem ctxtCor_le_otctxt [Inhabited AD] [Inhabited M]
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (q : ℕ) (B : CtxtCorAdv Kd AD M CT)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (ctxtCorGame E false) (ctxtCorGame E true) B ≤
      otctxtAdvantage E (ctxtCorOneRed q B hB) := by
  have hac : ∀ i, (ctxtCorGame E i).accept B =
      ∑' kd, PMF.uniformFintype Kd kd * ctxtCorAcc E i kd B (none, false) := fun i => by
    simp [KeyedGame.accept, ctxtCorGame, ctxtCorAcc, PMF.bind_apply]
  have hadv : otctxtAdvantage E (ctxtCorOneRed q B hB) = ∑' kd, PMF.uniformFintype Kd kd *
      ((OracleAdv.run (otDecOracle E kd none) (ctxtCorStage₁ B id) false).bind fun x =>
        (OracleAdv.run (otDecOracle E kd (some (x.1.1, E.enc kd x.1.1 x.1.2.1)))
          ((ctxtCorOneRed q B hB).guess x.1.2.2 (E.enc kd x.1.1 x.1.2.1)) x.2).map
            Prod.snd) true := by
    simp [otctxtAdvantage, otctxtGame, prTrue_liftPMF, ctxtCorOneRed, PMF.bind_apply]
  have hle : ∀ i, (ctxtCorGame E i).accept B ≤ (ctxtCorGame E (!i)).accept B +
      otctxtAdvantage E (ctxtCorOneRed q B hB) := by
    intro i
    rw [hac, hac, hadv, ← tsum_add]
    refine tsum_le_tsum fun kd => ?_
    rw [← mul_add]
    gcongr
    exact ctxtCorAcc_stage₁_le E hc kd i (ctxtCorOneRed q B hB).guess B id (fun _ _ => rfl) false
  exact max_le (tsub_le_iff_left.2 (hle false)) (tsub_le_iff_left.2 (hle true))

/-- The reduction with corruption to one-time INT-CTXT at the key `j`: the session reduction of
the adversary at `j`, then the reduction of `ctxtCor_le_otctxt`. -/
noncomputable def ctxtCorKeyRed [Inhabited AD] [Inhabited M] (q j : ℕ) {n : ℕ}
    (B : OracleAdv (Fin n × CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) Bool)
    (hB : B.IsQueryBound q) : OTCTXTAdversary AD M CT q :=
  ctxtCorOneRed q
    (KeyedGame.sessReduction (ctxtCorGame E false) (ctxtCorGame E true) j (embedQ B))
    (isQueryBound_sessReduction _ _ j (isQueryBound_embedQ hB))

/-- **Multi-key INT-CTXT with corruption.** For a correct AEAD and a `q`-query adversary `B`, the
advantage between the multi-key real and ideal games with corruption is at most the sum over the
keys of the one-time INT-CTXT advantages of `ctxtCorKeyRed`. -/
theorem aeadCtxtCor_adv_le [Inhabited AD] [Inhabited M]
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (q n : ℕ)
    (B : OracleAdv (Fin n × CtxtCorQ AD M CT) (Option (CT ⊕ M) ⊕ Kd) Bool)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (aeadCtxtCorL E n) (aeadCtxtCorR E n) B ≤
      ∑ j ∈ Finset.range n, otctxtAdvantage E (ctxtCorKeyRed E q j B hB) :=
  (advantage_inst_le _ _ n B).trans
    (Finset.sum_le_sum fun _ _ => ctxtCor_le_otctxt E hc q _ _)

end Reduction

/-! ## `int_ctxt_corrupt` in a signature -/

/-- **A one-time AEAD `E` with tables of `n` keys, logs of seals and tables of corruption flags,
in the signature `S`.** The symbols of `CtxtSyms`; the type codes of keys and of tables of flags,
the decoding of tables of flags, and the function symbols `isCor(f, j)`, `setCor(f, j)` and the
table `noCor` with no flag set, with their interpretations. -/
structure CtxtCorSyms (S : CvSig) {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] [DecidableEq AD]
    [DecidableEq CT] (E : OTAEAD Kd AD M CT) (n : ℕ) extends CtxtSyms S E n where
  /-- The type of keys. -/
  keyTy : S.Ty
  /-- The type of tables of corruption flags. -/
  flagTy : S.Ty
  /-- The table of corruption flags of a value. -/
  flagOf : Val S → Fin n → Bool
  /-- Whether a table of flags has the flag of a slot set. -/
  isCorFn : S.Fn
  /-- The table of flags with the flag of a slot set. -/
  setCorFn : S.Fn
  /-- The table with no flag set. -/
  noCorFn : S.Fn
  /-- `isCor(f, j)` is whether the table of `f` has the flag of the slot of `j` set. -/
  interp_isCor : ∀ f j, S.interp isCorFn [f, j] = S.boolVal (flagOf f (slotOf j))
  /-- `setCor(f, j)` sets the flag of the slot of `j`. -/
  interp_setCor : ∀ f j,
    flagOf (S.interp setCorFn [f, j]) = Function.update (flagOf f) (slotOf j) true
  /-- The table `noCor` has no flag set. -/
  flagOf_noCor : flagOf (S.interp noCorFn []) = fun _ => false

/-- The operations of `int_ctxt_corrupt`: the seal, the decryption and the corruption at a
slot. -/
inductive CtxtCorOp
  /-- `enc(j, ad, m)`. -/
  | enc
  /-- `dec(j, ad, ct)`. -/
  | dec
  /-- `corrupt(j)`. -/
  | corrupt
  deriving DecidableEq

/-- All operations of `int_ctxt_corrupt`. -/
def ctxtCorOps : List CtxtCorOp := [.enc, .dec, .corrupt]

/-- Every operation of `int_ctxt_corrupt` is in `ctxtCorOps`. -/
theorem mem_ctxtCorOps (o : CtxtCorOp) : o ∈ ctxtCorOps := by
  cases o <;> simp [ctxtCorOps]

/-- The argument variables of the operations of `int_ctxt_corrupt`, distinct across
operations. -/
def ctxtCorVars : CtxtCorOp → List Var
  | .enc => [1, 2, 3]
  | .dec => [4, 5, 6]
  | .corrupt => [7]

/-- The argument variables of two distinct operations are disjoint. -/
theorem ctxtCorVars_disjoint {o o' : CtxtCorOp} (h : o ≠ o') {b : Var}
    (hb : b ∈ ctxtCorVars o) : b ∉ ctxtCorVars o' := by
  cases o <;> cases o' <;> simp_all [ctxtCorVars] <;> grind

variable {S : CvSig} {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] [DecidableEq AD]
  [DecidableEq CT] {E : OTAEAD Kd AD M CT} {n : ℕ} (Y : CtxtCorSyms S E n) (vk : Var)
  (cl cf : CellId)

/-- The argument types of the operations of `int_ctxt_corrupt`. -/
def ctxtCorArgTy : CtxtCorOp → List S.Ty
  | .enc => [Y.slotTy, Y.adTy, Y.mTy]
  | .dec => [Y.slotTy, Y.adTy, Y.ctTy]
  | .corrupt => [Y.slotTy]

/-- The result types of the operations of `int_ctxt_corrupt`: answers, and the key for the
corruption. -/
def ctxtCorResTy : CtxtCorOp → List S.Ty
  | .enc => [Y.ansTy]
  | .dec => [Y.ansTy]
  | .corrupt => [Y.keyTy]

/-- The argument declarations of an operation of `int_ctxt_corrupt`. -/
def ctxtCorArgs (o : CtxtCorOp) : List (Var × S.Ty) := (ctxtCorVars o).zip (ctxtCorArgTy Y o)

/-- **The bodies of `int_ctxt_corrupt`.** `enc(j, ad, m)` is the seal of `int_ctxt`;
`dec(j, ad, ct)` is the real decryption of `int_ctxt` on the left side, and on the right side
(`ideal`) the real decryption when the table of flags of the cell `cf` has the flag of `j` set and
the ideal decryption of `int_ctxt` otherwise; `corrupt(j)` sets the flag of `j` in the cell `cf`
and returns `at(vk, j)`. -/
def ctxtCorBody (ideal : Bool) : CtxtCorOp → Body S (ImpSig.empty S)
  | .enc => ctxtBody Y.toCtxtSyms vk cl ideal .enc
  | .dec => if ideal then .ite (.app Y.isCorFn [.cell cf, ctxtArg 4])
        (ctxtBody Y.toCtxtSyms vk cl false .dec) (ctxtBody Y.toCtxtSyms vk cl true .dec)
      else ctxtBody Y.toCtxtSyms vk cl false .dec
  | .corrupt => .setCell cf (.app Y.setCorFn [.cell cf, ctxtArg 7])
      (.ret [ctxtKeyAt Y.toCtxtSyms vk 7] 0)

/-- The one-shot oracle set of `int_ctxt_corrupt` over the operations `ops`: a declaration per
operation. -/
def ctxtCorOSet1 (ideal : Bool) :
    List CtxtCorOp → OSet S (ImpSig.empty S) (slotIface S CtxtCorOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (ctxtCorArgs Y o) (ctxtCorBody Y vk cl cf ideal o))
      (ctxtCorOSet1 ideal os)

/-- The oracle set of `int_ctxt_corrupt` over the operations `ops`: each a declaration under the
replication `0` bounded by the parameter `nq o`, the replication of `ctxtCorOSet1`. -/
def ctxtCorOset (ideal : Bool) (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ)
    (ops : List CtxtCorOp) : OSet S (ImpSig.empty S) (slotIface S CtxtCorOp q) :=
  (ctxtCorOSet1 Y vk cl cf ideal ops).reuse q 0 nq

/-- Unfolding lemma of `ctxtCorOset`: the oracle set of no operation. -/
theorem ctxtCorOset_nil (ideal : Bool) (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ) :
    ctxtCorOset Y vk cl cf ideal nq q [] = .nil := rfl

/-- Unfolding lemma of `ctxtCorOset`: the oracle set of an operation followed by `os`. -/
theorem ctxtCorOset_cons (ideal : Bool) (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ)
    (o : CtxtCorOp) (os : List CtxtCorOp) : ctxtCorOset Y vk cl cf ideal nq q (o :: os) =
      .par (.repl 0 (nq o) (.decl o (ctxtCorArgs Y o) (ctxtCorBody Y vk cl cf ideal o)))
        (ctxtCorOset Y vk cl cf ideal nq q os) := rfl

/-- **The one-shot game of `int_ctxt_corrupt`.** The key table of `int_ctxt`, the cell `cl` of
the log, initially empty, the cell `cf` of the table of flags, initially with no flag set, and the
one-shot oracle set `ctxtCorOSet1` over the three operations. -/
def ctxtCorOne (ideal : Bool) : Game S (slotIface S CtxtCorOp fun _ => 1) where
  init := ctxtInit Y.toCtxtSyms vk
  cells := [(cl, Y.logTy, .app Y.emptyFn []), (cf, Y.flagTy, .app Y.noCorFn [])]
  oracles := ctxtCorOSet1 Y vk cl cf ideal ctxtCorOps
  sites := []

/-- **The side packages of `int_ctxt_corrupt`**: the replication of the one-shot game
`ctxtCorOne`. -/
def ctxtCorPkg (ideal : Bool) (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ) :
    Game S (slotIface S CtxtCorOp q) :=
  (ctxtCorOne Y vk cl cf ideal).reuse q 0 nq

/-- Unfolding lemma of `ctxtCorPkg`: the key of the package of `int_ctxt_corrupt`. -/
@[simp] theorem ctxtCorPkg_init (ideal : Bool) (nq : CtxtCorOp → ParamId)
    (q : CtxtCorOp → ℕ) : (ctxtCorPkg Y vk cl cf ideal nq q).init = ctxtInit Y.toCtxtSyms vk :=
  rfl

/-- Unfolding lemma of `ctxtCorPkg`: the cells of the package of `int_ctxt_corrupt`. -/
@[simp] theorem ctxtCorPkg_cells (ideal : Bool) (nq : CtxtCorOp → ParamId)
    (q : CtxtCorOp → ℕ) : (ctxtCorPkg Y vk cl cf ideal nq q).cells =
      [(cl, Y.logTy, .app Y.emptyFn []), (cf, Y.flagTy, .app Y.noCorFn [])] := rfl

/-- Unfolding lemma of `ctxtCorPkg`: the oracle set of the package of `int_ctxt_corrupt`. -/
@[simp] theorem ctxtCorPkg_oracles (ideal : Bool) (nq : CtxtCorOp → ParamId)
    (q : CtxtCorOp → ℕ) : (ctxtCorPkg Y vk cl cf ideal nq q).oracles =
      ctxtCorOset Y vk cl cf ideal nq q ctxtCorOps := rfl

/-- Unfolding lemma of `ctxtCorPkg`: the package of `int_ctxt_corrupt` has no sites. -/
@[simp] theorem ctxtCorPkg_sites (ideal : Bool) (nq : CtxtCorOp → ParamId)
    (q : CtxtCorOp → ℕ) : (ctxtCorPkg Y vk cl cf ideal nq q).sites = [] := rfl

variable {vk} in
/-- The packages of `int_ctxt_corrupt` are side packages when the key variable is not an
argument variable. -/
theorem ctxtCorPkg_sideB (hk : ∀ o, vk ∉ ctxtCorVars o) (ideal : Bool)
    (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ) :
    (ctxtCorPkg Y vk cl cf ideal nq q).SideB = true := by
  have h := hk .enc
  have h' := hk .dec
  have h'' := hk .corrupt
  simp only [ctxtCorVars, List.mem_cons, List.not_mem_nil, or_false, not_or] at h h' h''
  cases ideal <;> simp [Pkg.SideB, ctxtCorPkg, ctxtCorOne, Pkg.reuse, ctxtCorOSet1, OSet.reuse,
    ctxtCorOps, ctxtCorBody, ctxtBody, ctxtCorArgs, ctxtCorVars, ctxtCorArgTy, OSet.sideB,
    Body.sideB, Pkg.locB, OSet.locB, Body.locB, Exp.locOk, Exp.locOkList, locRd, OSet.temps,
    Body.defs, ctxtSealCt, ctxtKeyAt, ctxtArg, Exp.simpleIn, Exp.simpleInList, h, h', h''] <;> grind

/-! ## Relabelling to the eager sessions -/

/-- The query of the eager INT-CTXT sessions with corruption asked by an operation on argument
values. -/
def ctxtCorDec : CtxtCorOp × List (Val S) → Fin n × CtxtCorQ AD M CT
  | (.enc, vs) => (Y.slotOf (vs.getD 0 S.dfltVal),
      .enc (Y.adOf (vs.getD 1 S.dfltVal)) (Y.mOf (vs.getD 2 S.dfltVal)))
  | (.dec, vs) => (Y.slotOf (vs.getD 0 S.dfltVal),
      .dec (Y.adOf (vs.getD 1 S.dfltVal)) (Y.ctOf (vs.getD 2 S.dfltVal)))
  | (.corrupt, vs) => (Y.slotOf (vs.getD 0 S.dfltVal), .corrupt)

/-- The answer of the eager INT-CTXT sessions with corruption as a list of values: an answer of
`int_ctxt` by its encoding, a key by its encoding. -/
def ctxtCorEncA : Option (CT ⊕ M) ⊕ Kd → List (Val S)
  | .inl a => [Y.ansVal a]
  | .inr k => [Y.kdVal k]

/-- The states of the slots held by a memory: at each slot, the entry of the log of the cell `cl`
and the flag of the table of the cell `cf`. -/
def ctxtCorMemSt (m : Mem S) (i : Fin n) : Option (AD × M × CT) × Bool :=
  (Y.logOf (m.cell cl) i, Y.flagOf (m.cell cf) i)

/-- The states of the slots held by a memory move at one slot when the log and the table of
flags move at that slot. -/
theorem ctxtCorMemSt_eq_update (m m' : Mem S) (j : Fin n) (x : Option (AD × M × CT) × Bool)
    (hl : Y.logOf (m'.cell cl) = Function.update (Y.logOf (m.cell cl)) j x.1)
    (hf : Y.flagOf (m'.cell cf) = Function.update (Y.flagOf (m.cell cf)) j x.2) :
    ctxtCorMemSt Y cl cf m' = Function.update (ctxtCorMemSt Y cl cf m) j x := by
  funext i
  by_cases h : i = j
  · subst h
    simp [ctxtCorMemSt, hl, hf]
  · simp [ctxtCorMemSt, hl, hf, Function.update_of_ne h]

/-! ## A call of the replicated packages -/

section Step

variable (ideal : Bool) (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ) (ρ : ParamVal)

/-- The instance of an operation of the oracle set of `int_ctxt_corrupt` at a call index below
its bound. -/
theorem ctxtCorOset_inst? (ι : IdxEnv) (o : CtxtCorOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List CtxtCorOp, o ∈ ops →
      (ctxtCorOset Y vk cl cf ideal nq q ops).inst? ρ ι o [v] =
        some (ι ++ [(0, v)], ctxtCorArgs Y o, ctxtCorBody Y vk cl cf ideal o)
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [ctxtCorOset_cons, OSet.inst?, hv]
    · have h' : o ∈ os := by grind
      simp [ctxtCorOset_cons, OSet.inst?, ho,ctxtCorOset_inst? ι o v hv os h']

/-- The guard of an operation of the oracle set of `int_ctxt_corrupt` at a call index below its
bound is empty. -/
theorem ctxtCorOset_guard? (ι : IdxEnv) (o : CtxtCorOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List CtxtCorOp, o ∈ ops →
      (ctxtCorOset Y vk cl cf ideal nq q ops).guard? ρ ι o [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [ctxtCorOset_cons, OSet.guard?, hv]
    · have h' : o ∈ os := by grind
      simp [ctxtCorOset_cons, OSet.guard?, ho,ctxtCorOset_guard? ι o v hv os h']

/-- The states of the slots of a configuration of a package of `int_ctxt_corrupt`: the decodings
of its cells `cl` and `cf`. -/
def ctxtCorSt (c : CvConf ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q))) :
    Fin n → Option (AD × M × CT) × Bool :=
  ctxtCorMemSt Y cl cf c.st.1.mem

/-- **The invariant of the replicated package of `int_ctxt_corrupt`** with the key `k` and the
counts `cnt`: the game has not aborted, the used instances of an operation are those below its
count, the initial oracle set is available, and the memory with the key fixed holds the key at the
empty index list and no argument of an operation at an index from its count on. -/
def CtxtCorInv (k : TKey S (ctxtInit Y.toCtxtSyms vk)) (cnt : CtxtCorOp → ℕ)
    (c : CvConf ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    (c.st.1.fixKey (ctxtInit Y.toCtxtSyms vk) k.toList).mem.arr vk [] =
      some ⟨Y.tabTy, k.1⟩ ∧
    ∀ o, ∀ a ∈ ctxtCorVars o, ∀ n', cnt o ≤ n' →
      (c.st.1.fixKey (ctxtInit Y.toCtxtSyms vk) k.toList).mem.arr a [n'] = none

/-- The invariant holds at the initial configuration with the counts `0`, at which no slot has a
seal or a corruption. -/
theorem ctxtCorInv_init (hcl : cl ≠ cf) (k : TKey S (ctxtInit Y.toCtxtSyms vk)) :
    CtxtCorInv Y vk cl cf ideal nq q ρ k (fun _ => 0)
        ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)).sys.init ∧
      ctxtCorSt Y vk cl cf ideal nq q ρ
          ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)).sys.init =
        fun _ => (none, false) := by
  refine ⟨⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, ?_, ?_⟩, ?_⟩
  · simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, keyBinds, Mem.write,
      TKey.toList]
  · intro o a ha n' _
    cases o <;> simp only [ctxtCorVars, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;>
      simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, keyBinds, Mem.write,
        TKey.toList, Function.update] <;>
      split <;> simp [Function.update]
  · funext i
    simp [ctxtCorSt, ctxtCorMemSt, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem,
      Exp.eval, Exp.evalList, Y.logOf_empty, Y.flagOf_noCor, hcl]

/-- The argument variables of the declaration of an operation of `int_ctxt_corrupt` are
`ctxtCorVars`. -/
theorem ctxtCorArgs_fst (o : CtxtCorOp) : (ctxtCorArgs Y o).map Prod.fst = ctxtCorVars o := by
  cases o <;> rfl

/-- **The run of a body of `int_ctxt_corrupt`** from a memory holding the key `u₀` of the key
table `κ` at the empty index list and no argument of the operation at the call index `m`, with the
arguments `vs` written there: it returns the encoded answer of the one-time game with corruption
at the decoded slot, from the log of the cell `cl` and the table of flags of the cell `cf`, and
moves the states of the slots at that slot as the one-time game moves its state, keeping the
arrays. -/
theorem ctxtCorBody_run (hcl : cl ≠ cf) (κ : Fin n → Kd) (M₀ : Mem S) (m : ℕ) (o : CtxtCorOp)
    (vs : List (Val S)) (u₀ : Val S) (hk0 : M₀.arr vk [] = some u₀) (htab : Y.tabOf u₀ = κ)
    (hfresh : ∀ a ∈ ctxtCorVars o, M₀.arr a [m] = none) :
    ∃ vals M', runL ρ ((ctxtCorBody Y vk cl cf ideal o).lower ρ [(0, m)])
        (M₀.write [m] (((ctxtCorArgs Y o).map Prod.fst).zip vs), []) =
          PMF.pure (((.ret vals, some 0), (M', [])), ()) ∧
      M'.arr = (M₀.write [m] (((ctxtCorArgs Y o).map Prod.fst).zip vs)).arr ∧
      vals = ctxtCorEncA Y (ctxtCorAns E ideal (κ (ctxtCorDec Y (o, vs)).1)
        (ctxtCorMemSt Y cl cf M₀ (ctxtCorDec Y (o, vs)).1) (ctxtCorDec Y (o, vs)).2) ∧
      ctxtCorMemSt Y cl cf M' =
        Function.update (ctxtCorMemSt Y cl cf M₀) (ctxtCorDec Y (o, vs)).1
          (ctxtCorNext E (κ (ctxtCorDec Y (o, vs)).1)
            (ctxtCorMemSt Y cl cf M₀ (ctxtCorDec Y (o, vs)).1) (ctxtCorDec Y (o, vs)).2) := by
  rw [ctxtCorArgs_fst]
  have hst : ctxtCorMemSt Y cl cf (M₀.write [m] ((ctxtCorVars o).zip vs)) =
      ctxtCorMemSt Y cl cf M₀ := by
    funext i
    simp [ctxtCorMemSt]
  cases o
  · simp only [ctxtCorDec, ctxtCorMemSt]
    have h1 := hfresh 1 (by simp [ctxtCorVars])
    have h2 := hfresh 2 (by simp [ctxtCorVars])
    have h3 := hfresh 3 (by simp [ctxtCorVars])
    have hcond : Exp.eval ((M₀.write [m] ((ctxtCorVars .enc).zip vs)).env [(0, m)])
        (.app Y.usedFn [.cell cl, ctxtArg 1]) =
          S.boolVal (Y.logOf (M₀.cell cl) (Y.slotOf (vs.getD 0 S.dfltVal))).isSome := by
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
        simp [Exp.evalList, Exp.eval, ctxtArg, Mem.env, Mem.write, Function.update_apply, h1,
          Y.interp_used, IdxEnv.get, ctxtCorVars]
    cases hl : Y.logOf (M₀.cell cl) (Y.slotOf (vs.getD 0 S.dfltVal)) with
    | some s =>
      have hpos : Exp.eval ((M₀.write [m] ((ctxtCorVars .enc).zip vs)).env [(0, m)])
          (.app Y.usedFn [.cell cl, ctxtArg 1]) = S.boolVal true := by
        rw [hcond, hl]
        rfl
      refine ⟨_, _, (Body.runL_lower_ite _ _ _ _ _ _).trans ((ite_eq_left hpos).trans
        (Body.runL_lower_ret _ _ _ _ _)), rfl, ?_, ?_⟩
      · simp [Exp.evalList, Exp.eval, Y.interp_none, ctxtCorEncA, ctxtCorAns, ctxtAns]
      · rw [hst]
        refine (Function.update_eq_self_iff.2 ?_).symm
        rw [ctxtCorMemSt, hl]
        rfl
    | none =>
      have hneg : ¬Exp.eval ((M₀.write [m] ((ctxtCorVars .enc).zip vs)).env [(0, m)])
          (.app Y.usedFn [.cell cl, ctxtArg 1]) = S.boolVal true := by
        rw [hcond, hl]
        exact Y.bool_ne
      refine ⟨_, _, (Body.runL_lower_ite _ _ _ _ _ _).trans ((ite_eq_right hneg).trans
        ((Body.runL_lower_setCell _ _ _ _ _ _).trans (Body.runL_lower_ret _ _ _ _ _))), rfl, ?_,
        ?_⟩
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, ctxtSealCt, Mem.env, Mem.write,
            Function.update_apply, hk0, htab, h1, h2, h3, Y.interp_at, Y.interp_enc,
            Y.interp_sealed, Y.ctOf_ctVal, ctxtCorEncA, ctxtCorAns, ctxtAns, IdxEnv.get,
            ctxtCorVars] <;>
          grind
      · refine ctxtCorMemSt_eq_update Y cl cf _ _ _ _ ?_ ?_
        · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
            simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, ctxtSealCt, Mem.env, Mem.write,
              Function.update_apply, hk0, htab, h1, h2, h3, Y.interp_at, Y.interp_enc,
              Y.interp_seal, Y.ctOf_ctVal, ctxtCorNext, ctxtNext, IdxEnv.get, ctxtCorVars] <;>
            grind
        · simp [Ne.symm hcl, ctxtCorNext]
  · simp only [ctxtCorDec, ctxtCorMemSt]
    have h4 := hfresh 4 (by simp [ctxtCorVars])
    have h5 := hfresh 5 (by simp [ctxtCorVars])
    have h6 := hfresh 6 (by simp [ctxtCorVars])
    have hreal : runL ρ ((ctxtBody Y.toCtxtSyms vk cl false .dec).lower ρ [(0, m)])
        (M₀.write [m] ((ctxtCorVars .dec).zip vs), []) =
        PMF.pure (((.ret [Y.ansVal ((E.dec (κ (Y.slotOf (vs.getD 0 S.dfltVal)))
          (Y.adOf (vs.getD 1 S.dfltVal)) (Y.ctOf (vs.getD 2 S.dfltVal))).map .inr)], some 0),
            (M₀.write [m] ((ctxtCorVars .dec).zip vs), [])), ()) := by
      refine (Body.runL_lower_ret _ _ _ _ _).trans ?_
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
        simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, Mem.env, Mem.write,
          Function.update_apply, hk0, htab, h4, h5, h6, Y.interp_at, Y.interp_dec, IdxEnv.get,
          ctxtCorVars] <;>
        grind
    have hlook : runL ρ ((ctxtBody Y.toCtxtSyms vk cl true .dec).lower ρ [(0, m)])
        (M₀.write [m] ((ctxtCorVars .dec).zip vs), []) =
        PMF.pure (((.ret [Y.ansVal (ctxtLookup (Y.logOf (M₀.cell cl)
          (Y.slotOf (vs.getD 0 S.dfltVal))) (Y.adOf (vs.getD 1 S.dfltVal))
            (Y.ctOf (vs.getD 2 S.dfltVal)))], some 0),
              (M₀.write [m] ((ctxtCorVars .dec).zip vs), [])), ()) := by
      refine (Body.runL_lower_ret _ _ _ _ _).trans ?_
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
        simp [Exp.evalList, Exp.eval, ctxtArg, Mem.env, Mem.write, Function.update_apply,
          h4, h5, h6, Y.interp_lookup, IdxEnv.get, ctxtCorVars]
    have hnext : ctxtCorMemSt Y cl cf (M₀.write [m] ((ctxtCorVars .dec).zip vs)) =
        Function.update (ctxtCorMemSt Y cl cf M₀) (Y.slotOf (vs.getD 0 S.dfltVal))
          (ctxtCorNext E (κ (Y.slotOf (vs.getD 0 S.dfltVal)))
            (Y.logOf (M₀.cell cl) (Y.slotOf (vs.getD 0 S.dfltVal)),
              Y.flagOf (M₀.cell cf) (Y.slotOf (vs.getD 0 S.dfltVal)))
            (.dec (Y.adOf (vs.getD 1 S.dfltVal)) (Y.ctOf (vs.getD 2 S.dfltVal)))) := by
      rw [hst]
      exact (Function.update_eq_self_iff.2 rfl).symm
    cases ideal
    · refine ⟨_, _, hreal, rfl, ?_, hnext⟩
      simp [ctxtCorEncA, ctxtCorAns, ctxtAns]
    · have hcond : Exp.eval ((M₀.write [m] ((ctxtCorVars .dec).zip vs)).env [(0, m)])
          (.app Y.isCorFn [.cell cf, ctxtArg 4]) =
            S.boolVal (Y.flagOf (M₀.cell cf) (Y.slotOf (vs.getD 0 S.dfltVal))) := by
        rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, Mem.env, Mem.write, Function.update_apply, h4,
            Y.interp_isCor, IdxEnv.get, ctxtCorVars]
      cases hf : Y.flagOf (M₀.cell cf) (Y.slotOf (vs.getD 0 S.dfltVal))
      · have hneg : ¬Exp.eval ((M₀.write [m] ((ctxtCorVars .dec).zip vs)).env [(0, m)])
            (.app Y.isCorFn [.cell cf, ctxtArg 4]) = S.boolVal true := by
          rw [hcond, hf]
          exact Y.bool_ne
        refine ⟨_, _, (Body.runL_lower_ite _ _ _ _ _ _).trans ((ite_eq_right hneg).trans hlook),
          rfl, ?_, hf ▸ hnext⟩
        simp [ctxtCorEncA, ctxtCorAns, ctxtAns]
      · have hpos : Exp.eval ((M₀.write [m] ((ctxtCorVars .dec).zip vs)).env [(0, m)])
            (.app Y.isCorFn [.cell cf, ctxtArg 4]) = S.boolVal true := by
          rw [hcond, hf]
        refine ⟨_, _, (Body.runL_lower_ite _ _ _ _ _ _).trans ((ite_eq_left hpos).trans hreal),
          rfl, ?_, hf ▸ hnext⟩
        simp [ctxtCorEncA, ctxtCorAns, ctxtAns]
  · simp only [ctxtCorDec, ctxtCorMemSt]
    have h7 := hfresh 7 (by simp [ctxtCorVars])
    refine ⟨_, _, (Body.runL_lower_setCell _ _ _ _ _ _).trans (Body.runL_lower_ret _ _ _ _ _),
      rfl, ?_, ?_⟩
    · rcases vs with _ | ⟨v0, vs⟩ <;>
        simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, Mem.env, Mem.write,
          Function.update_apply, hk0, htab, h7, Y.interp_at, ctxtCorEncA, ctxtCorAns, IdxEnv.get,
          ctxtCorVars]
      grind
    · refine ctxtCorMemSt_eq_update Y cl cf _ _ _ _ ?_ ?_
      · simp [hcl, ctxtCorNext]
      · rcases vs with _ | ⟨v0, vs⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, Mem.env, Mem.write, Function.update_apply, h7,
            Y.interp_setCor, ctxtCorNext, IdxEnv.get, ctxtCorVars]

/-- The oracle of the replication of a package of `int_ctxt_corrupt`, on its states as pairs of
counts and configurations of the game. -/
noncomputable def ctxtCorReplOracle (dflt : List (Val S))
    (k : TKey S (ctxtInit Y.toCtxtSyms vk)) :
    (CtxtCorOp → ℕ) × CvConf ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)) →
      CtxtCorOp × List (Val S) → PMF (List (Val S) × ((CtxtCorOp → ℕ) ×
        CvConf ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)))) :=
  ((ctxtCorPkg Y vk cl cf ideal nq q).repl ρ dflt).oracle k

/-- **One call of the replicated package of `int_ctxt_corrupt`** within the grade: the point mass
at the encoded answer of the one-time game with corruption at the decoded slot, with the count of
the operation incremented; the states of the slots move at that slot as the one-time state, and
the invariant is kept. -/
theorem ctxtCorPkg_repl_oracle (hcl : cl ≠ cf) {nq : CtxtCorOp → ParamId} {q : CtxtCorOp → ℕ}
    {ρ : ParamVal} (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (k : TKey S (ctxtInit Y.toCtxtSyms vk)) (cnt : CtxtCorOp → ℕ)
    (c : CvConf ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)))
    (hinv : CtxtCorInv Y vk cl cf ideal nq q ρ k cnt c) (e : CtxtCorOp × List (Val S))
    (he : cnt e.1 < q e.1) :
    ∃ c' : CvConf ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)),
      ctxtCorReplOracle Y vk cl cf ideal nq q ρ dflt k (cnt, c) e =
        PMF.pure (ctxtCorEncA Y (ctxtCorAns E ideal (ctxtKey Y.toCtxtSyms vk k (ctxtCorDec Y e).1)
            (ctxtCorSt Y vk cl cf ideal nq q ρ c (ctxtCorDec Y e).1) (ctxtCorDec Y e).2),
          (Function.update cnt e.1 (cnt e.1 + 1), c')) ∧
      ctxtCorSt Y vk cl cf ideal nq q ρ c' =
        Function.update (ctxtCorSt Y vk cl cf ideal nq q ρ c) (ctxtCorDec Y e).1
          (ctxtCorNext E (ctxtKey Y.toCtxtSyms vk k (ctxtCorDec Y e).1)
            (ctxtCorSt Y vk cl cf ideal nq q ρ c (ctxtCorDec Y e).1) (ctxtCorDec Y e).2) ∧
      CtxtCorInv Y vk cl cf ideal nq q ρ k (Function.update cnt e.1 (cnt e.1 + 1)) c' := by
  obtain ⟨hst, hused, hav, hk0, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ (nq e.1) := lt_of_lt_of_le he (hρ e.1)
  let a : CvCall (slotIface S CtxtCorOp q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (ctxtCorPkg Y vk cl cf ideal nq q).inst? ρ c.st.1.avail a.1
      ((slotEnc S CtxtCorOp q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], ctxtCorArgs Y e.1, ctxtCorBody Y vk cl cf ideal e.1) := by
    simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, hav, a, slotEnc,
      ctxtCorOset_inst? Y vk cl cf ideal nq q ρ [] e.1 _ hv ctxtCorOps (mem_ctxtCorOps _)]
  have hb : ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)).blocked c a =
      false := by
    have hg : (ctxtCorPkg Y vk cl cf ideal nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S CtxtCorOp q).idx a.1 a.2.1) ((slotEnc S CtxtCorOp q).arg a.1 a.2.2) =
          true := by
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, Pkg.oset?, hav, a, slotEnc,
        ctxtCorOset_guard? Y vk cl cf ideal nq q ρ [] e.1 _ hv ctxtCorOps (mem_ctxtCorOps _),
        Mem.guardHolds]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : ctxtCorReplOracle Y vk cl cf ideal nq q ρ dflt k (cnt, c) e =
      (((ctxtCorPkg Y vk cl cf ideal nq q).keyedGame ρ (slotEnc S CtxtCorOp q)).oracle k c
        a).map fun z => (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [ctxtCorReplOracle, Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
      OProt.number, he, ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hcell : ctxtCorMemSt Y cl cf (c.st.1.fixKey (ctxtInit Y.toCtxtSyms vk) k.toList).mem =
      ctxtCorSt Y vk cl cf ideal nq q ρ c := by
    funext i
    unfold DenSt.fixKey ctxtCorSt
    by_cases h : c.st.1.started <;> simp [h, ctxtCorMemSt]
  obtain ⟨vals, M', hrun, harr, hvals, hnext⟩ := ctxtCorBody_run Y vk cl cf ideal ρ hcl
    (ctxtKey Y.toCtxtSyms vk k) (c.st.1.fixKey (ctxtInit Y.toCtxtSyms vk) k.toList).mem
    (cnt e.1) e.1 e.2 _ hk0 rfl (fun b hb => hfresh e.1 b hb _ le_rfl)
  rw [hcell] at hvals hnext
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  erw [hrun]
  refine ⟨_, Eq.trans (PMF.map_comp _ _ _) (Eq.trans (PMF.pure_map _ _)
    (congrArg PMF.pure (Prod.ext ?_ rfl))), ?_, ?_⟩
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode,
      CvRet.map, a, slotEnc]
    exact hvals
  · simpa only [ctxtCorSt, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after] using hnext
  · rw [ctxtCorArgs_fst] at harr
    simp only [CtxtCorInv, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, List.map_nil, a,
      slotEnc]
    have hfix : ∀ st : DenSt S, st.started = true →
        st.fixKey (ctxtInit Y.toCtxtSyms vk) k.toList = st :=
      fun st h => by simp [DenSt.fixKey, h]
    have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
      by_cases ho : o = e.1
      · subst ho
        simp
      · simp [Function.update_of_ne ho]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, ?_,
      fun o b hb n' hn => ?_⟩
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
      rw [harr, Mem.write_arr_of_ne vk [cnt e.1] [] (by simp), hk0]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr]
      by_cases hn' : n' = cnt e.1
      · subst hn'
        have ho : o ≠ e.1 := by
          rintro rfl
          simp at hn
        rw [Mem.write_arr_eq_of_not_mem _ b _ _ (fun h => ctxtCorVars_disjoint ho hb (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1))]
        exact hfresh o b hb _ (by simpa [Function.update_of_ne ho] using hn)
      · rw [Mem.write_arr_of_ne b [cnt e.1] [n'] (by simpa using hn')]
        exact hfresh o b hb n' ((hup o).trans hn)

end Step

/-! ## `int_ctxt_corrupt` as an equivalence of side packages -/

/-- **The replication of a side of `int_ctxt_corrupt` is the eager sessions of `ctxtCorGame`.**
At a grade `q` within the replication parameters, the replication of the package of
`int_ctxt_corrupt` accepts every adversary within the grade as the eager sessions of
`ctxtCorGame E ideal` accept the adversary with its queries decoded by `ctxtCorDec` and its
answers encoded by `ctxtCorEncA`. -/
theorem accept_ctxtCorPkg (hcl : cl ≠ cf) (ideal : Bool) {nq : CtxtCorOp → ParamId}
    {q : CtxtCorOp → ℕ} {ρ : ParamVal} (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (CtxtCorOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    ((ctxtCorPkg Y vk cl cf ideal nq q).repl ρ dflt).accept B =
      (eagerSess (ctxtCorGame E ideal) n).accept
        (OracleAdv.mapQueryAnswer (ctxtCorDec Y) (ctxtCorEncA Y) B) := by
  have hR : (eagerSess (ctxtCorGame E ideal) n).accept
      (OracleAdv.mapQueryAnswer (ctxtCorDec Y) (ctxtCorEncA Y) B) =
      ((PMF.uniformFintype (Fin n → Kd)).bind fun κ => (OracleAdv.run
        (fun (s : Fin n → Option (AD × M × CT) × Bool) (d : Fin n × CtxtCorQ AD M CT) =>
          (ctxtCorOracle E ideal (κ d.1) (s d.1) d.2).map
            fun x => (x.1, Function.update s d.1 x.2))
        (OracleAdv.mapQueryAnswer (ctxtCorDec Y) (ctxtCorEncA Y) B)
          (fun _ => (none, false))).map Prod.fst) true := by
    simp only [KeyedGame.accept, ctxtCorGame, piFin_uniform]
  rw [hR]
  unfold KeyedGame.accept
  change ((tkeyDist (ctxtInit Y.toCtxtSyms vk)).bind fun k => (OracleAdv.run
      (ctxtCorReplOracle Y vk cl cf ideal nq q ρ dflt k) B
      ((fun _ => 0), ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ
        (slotEnc S CtxtCorOp q)).sys.init)).map Prod.fst) true = _
  rw [← tkeyDist_ctxtInit_map Y.toCtxtSyms vk, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, OracleAdv.run_mapQueryAnswer,
    ← (ctxtCorInv_init Y vk cl cf ideal nq q ρ hcl k).2]
  have h := OracleAdv.run_map_state_budget Prod.fst
    (ctxtCorReplOracle Y vk cl cf ideal nq q ρ dflt k)
    (fun (s : Fin n → Option (AD × M × CT) × Bool) d =>
      ((ctxtCorOracle E ideal (ctxtKey Y.toCtxtSyms vk k (ctxtCorDec Y d).1)
        (s (ctxtCorDec Y d).1) (ctxtCorDec Y d).2).map
          fun x => (x.1, Function.update s (ctxtCorDec Y d).1 x.2)).map
            fun x => (ctxtCorEncA Y x.1, x.2))
    (fun p => ctxtCorSt Y vk cl cf ideal nq q ρ p.2)
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ CtxtCorInv Y vk cl cf ideal nq q ρ k p.1 p.2)
    ?hstep ?hpres B q
    ((fun _ => 0), ((ctxtCorPkg Y vk cl cf ideal nq q).game ρ (slotEnc S CtxtCorOp q)).sys.init)
    hB ⟨by simp, (ctxtCorInv_init Y vk cl cf ideal nq q ρ hcl k).1⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos
    obtain ⟨c', heq, hop, -⟩ := ctxtCorPkg_repl_oracle Y vk cl cf ideal hcl hρ dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.pure_map]
    simp [ctxtCorOracle, hop, PMF.pure_map]
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos z hz
    obtain ⟨c', heq, -, hinv'⟩ := ctxtCorPkg_repl_oracle Y vk cl cf ideal hcl hρ dflt k cnt c
      hinv e (by have := hr e.1; simp only at this; omega)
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

/-- The bound of `int_ctxt_corrupt` at an adversary of the packages: the advantage between
`aeadCtxtCorL` and `aeadCtxtCorR` at the relabelled adversary. -/
noncomputable def aeadCtxtCorBound
    (B : OracleAdv (CtxtCorOp × List (Val S)) (List (Val S)) Bool) : ℝ≥0∞ :=
  KeyedGame.advantage (aeadCtxtCorL E n) (aeadCtxtCorR E n)
    (OracleAdv.mapQueryAnswer (ctxtCorDec Y) (ctxtCorEncA Y) B)

/-- **The `int_ctxt_corrupt` equivalence of side packages.** At a grade `q` equal to the
replication parameters, the advantage of an adversary within the grade between the replications
of the left and right packages of `int_ctxt_corrupt` is at most `aeadCtxtCorBound`. -/
theorem aeadCtxtCorEquiv_adv_le (hcl : cl ≠ cf) (nq : CtxtCorOp → ParamId) (q : CtxtCorOp → ℕ)
    (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (CtxtCorOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((ctxtCorPkg Y vk cl cf false nq q).repl ρ dflt)
        ((ctxtCorPkg Y vk cl cf true nq q).repl ρ dflt) B ≤ aeadCtxtCorBound Y B := by
  have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage]
  rw [accept_ctxtCorPkg Y vk cl cf hcl false hρ' dflt B hB,
    accept_ctxtCorPkg Y vk cl cf hcl true hρ' dflt B hB,
    ← accept_instL_eq (ctxtCorGame E false) (ctxtCorGame E true),
    ← accept_instR_eq (ctxtCorGame E false)]
  exact le_rfl

variable {vk} in
/-- **CryptoVerif's `int_ctxt_corrupt` of a one-time AEAD as an equivalence of the library**,
with the key table `vk`, which is not an argument variable, the distinct cells `cl` of the log and
`cf` of the table of corruption flags, the distinct replication parameters `nq o` of the
operations and the answer `dflt` past the grade; the bound is `aeadCtxtCorBound`. -/
noncomputable def aeadCtxtCorEquiv (hk : ∀ o, vk ∉ ctxtCorVars o) (hcl : cl ≠ cf)
    (nq : CtxtCorOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) :
    CvEquiv S :=
  CvEquiv.ofReuse (ctxtCorArgTy Y) (ctxtCorResTy Y) (ctxtCorOne Y vk cl cf false)
    (ctxtCorOne Y vk cl cf true) 0 nq hnq dflt (fun q => ctxtCorPkg_sideB Y cl cf hk false nq q)
    (fun o => by cases o <;> rfl) (fun q => ctxtCorPkg_sideB Y cl cf hk true nq q)
    (fun o => by cases o <;> rfl) (fun _ B => aeadCtxtCorBound Y B) (fun _ => monotone_const)
    fun q ρ hρ B hB => aeadCtxtCorEquiv_adv_le Y vk cl cf hcl nq q ρ hρ dflt B hB

/-- **The bound of `int_ctxt_corrupt` by one-time INT-CTXT advantages**: for a correct AEAD and a
`qb`-query adversary, the sum over the keys of the one-time INT-CTXT advantages of
`ctxtCorKeyRed` at the relabelled adversary. -/
theorem aeadCtxtCorBound_le [Inhabited AD] [Inhabited M]
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (qb : ℕ)
    (B : OracleAdv (CtxtCorOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsQueryBound qb) :
    aeadCtxtCorBound Y B ≤ ∑ j ∈ Finset.range n, otctxtAdvantage E
      (ctxtCorKeyRed E qb j (OracleAdv.mapQueryAnswer (ctxtCorDec Y) (ctxtCorEncA Y) B)
        (OracleAdv.isQueryBound_mapQueryAnswer _ _ hB)) :=
  aeadCtxtCor_adv_le E hc qb n _ _

end CatCrypt.GameLang.Lib
