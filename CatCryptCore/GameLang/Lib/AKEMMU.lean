/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.KEMCCA
public import CatCryptCore.GameLang.Lib.KEMKeys
public import CatCryptCore.GameLang.Lib.MultiKey

/-!
# n-user Outsider-CCA of an authenticated KEM from the 2-user game

An authenticated KEM `AuthKem` has a key generation, the authenticated encapsulation `AuthEncap`
with the secret key of a sender to the public key of a recipient, and the decapsulation
`AuthDecap` with the secret key of a recipient at the public key of a sender.

The n-user games `ocGame A N Qe sel` have `N` users with one key pair each, `Qe` encapsulation
slots per user, eager ideal keys indexed by sender, recipient and slot, a counter per user and a
table of the idealised encapsulations. The predicate `sel u v i` says whether the slot `i` of the
sender `u` is ideal when its recipient is the user `v`; the real game `ocReal`, the ideal game
`ocIdeal` and the hybrids `hybSel t` are instances. The hybrid index `ocIdx u v i` is linear in
`(u, v, i)` with `i` least significant, so the table entries of a pair `(u, v)` older than the
challenge of a step are those of its smaller slots.

The 2-user game `oc2Game` has one challenge query of a user to a user, `AEncap` and `ADecap`. The
reduction `akemRed u v i` plays the users `u` and `v` by the 2-user game, draws the other key
pairs and the ideal keys, returns `false` when two of the `N` public keys are equal, and otherwise
simulates the hybrid at `(u, v, i)`. The hybrid steps are stated for the acceptance probability on
injective public keys (`ocAcceptOn`), so the collision term is paid once
(`advantage_ocGame_le_on`, `ocColl_le`).

## Main results

* `AuthKem` — authenticated KEMs.
* `ocGame`, `ocReal`, `ocIdeal`, `hybSel` — the n-user Outsider-CCA games and their hybrids.
* `oc2Game` — the 2-user game with one challenge.
* `akemRed`, `isQueryBound_akemRed` — the reduction at `(u, v, i)` and its query bound.
* `accept_ocHyb_real`, `accept_ocHyb_ideal` — the hybrids at `(u, v, i)` on injective public keys
  accept as the 2-user games against the reduction.
* `akemMU_adv_le` — the n-user advantage is at most the sum of the 2-user advantages of the
  reductions plus `N² · P_AKEM`.

## References

* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, D. Riepel, *Analysing the HPKE Standard*,
  EUROCRYPT 2021, ePrint 2020/1499, Appendix A.1.
* B. Blanchet, P. Boutry, C. Doczkal, B. Grégoire, P.-Y. Strub, *CV2EC: Getting the Best of
  Both Worlds*, CSF 2024, Sec. IV-B, Theorem 2.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KEM

/-- An authenticated KEM: key generation, the authenticated encapsulation `AuthEncap` with the
secret key of a sender to the public key of a recipient, and the decapsulation `AuthDecap` with
the secret key of a recipient at the public key of a sender, where `none` rejects. -/
structure AuthKem (PK SK K C : Type) where
  /-- Key generation, returning `(pk, sk)`. -/
  keygen : PMF (PK × SK)
  /-- `AuthEncap`: the secret key of the sender and the public key of the recipient. -/
  authEncaps : SK → PK → PMF (K × C)
  /-- `AuthDecap`: the secret key of the recipient, the public key of the sender and the
  encapsulation. -/
  authDecaps : SK → PK → C → Option K

end CatCrypt.Crypto.KEM

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.SquirrelLogic CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.KEM (AuthKem)
open scoped ENNReal

variable {PK SK K C : Type}

/-! ## The n-user games -/

/-- The queries of a user: its public key, an encapsulation to `pkR` at its next slot, a
decapsulation of `c` under `pkS`. -/
inductive OcQ (PK C : Type)
  /-- The public key of the user. -/
  | pk
  /-- `AuthEncap` of the user to `pkR`. -/
  | enc (pkR : PK)
  /-- `AuthDecap` of `c` at the user under `pkS`. -/
  | dec (pkS : PK) (c : C)

/-- The table of the idealised encapsulations: sender key, recipient key, encapsulation and the
key returned, oldest first. -/
abbrev OcRec (PK K C : Type) := List ((PK × PK × C) × K)

/-- The key of the first entry of a triple. -/
def ocFind [DecidableEq PK] [DecidableEq C] (r : OcRec PK K C) (x : PK × PK × C) : Option K :=
  (r.find? fun e => decide (e.1 = x)).map Prod.snd

/-- The index of the ideal key of the slot `i` of the sender `u` at the recipient `v`. -/
def ocKeyIdx {N Qe : ℕ} (u v : Fin N) (i : Fin Qe) : Fin (N * N * Qe) :=
  finProdFinEquiv (finProdFinEquiv (u, v), i)

/-- The hybrid index of the slot `i` of the sender `u` at the recipient `v`. -/
def ocIdx {N Qe : ℕ} (u v : Fin N) (i : Fin Qe) : ℕ := (ocKeyIdx u v i).val

/-- The keys of the n-user games: the key pairs and the ideal keys of the slots. -/
abbrev OcKey (PK SK K : Type) (N Qe : ℕ) := (Fin N → PK × SK) × (Fin (N * N * Qe) → K)

/-- The states of the n-user games: the slots used by each user and the table. -/
abbrev OcState (PK K C : Type) (N : ℕ) := (Fin N → ℕ) × OcRec PK K C

variable [DecidableEq PK] [DecidableEq C]

/-- The recipient of the slot `i` of the sender `u` to the key `pkR` when that slot is ideal: the
first user `v` with the public key `pkR` and `sel u v i`. -/
def ocRcpt {N Qe : ℕ} (sel : Fin N → Fin N → Fin Qe → Bool) (pks : Fin N → PK) (u : Fin N)
    (i : Fin Qe) (pkR : PK) : Option (Fin N) :=
  (List.finRange N).find? fun v => decide (pks v = pkR) && sel u v i

/-- The oracle of the n-user games. An ideal encapsulation returns the key of its slot and
recipient and enters the table; a decapsulation returns the key of the first table entry of its
triple, and `AuthDecap` when there is none. -/
noncomputable def ocOracle (A : AuthKem PK SK K C) {N Qe : ℕ}
    (sel : Fin N → Fin N → Fin Qe → Bool) (κ : OcKey PK SK K N Qe) (s : OcState PK K C N) :
    Fin N × OcQ PK C → PMF (KemA PK K C × OcState PK K C N)
  | (u, .pk) => PMF.pure (.inr (.inr (κ.1 u).1), s)
  | (u, .enc pkR) =>
    if h : s.1 u < Qe then
      (A.authEncaps (κ.1 u).2 pkR).map fun x =>
        match ocRcpt sel (fun w => (κ.1 w).1) u ⟨s.1 u, h⟩ pkR with
        | some v =>
          (.inl (some (κ.2 (ocKeyIdx u v ⟨s.1 u, h⟩), x.2)),
            (Function.update s.1 u (s.1 u + 1),
              s.2 ++ [(((κ.1 u).1, pkR, x.2), κ.2 (ocKeyIdx u v ⟨s.1 u, h⟩))]))
        | none => (.inl (some x), (Function.update s.1 u (s.1 u + 1), s.2))
    else PMF.pure (.inl none, s)
  | (u, .dec pkS c) =>
    PMF.pure (.inr (.inl ((ocFind s.2 (pkS, (κ.1 u).1, c)).orElse fun _ =>
      A.authDecaps (κ.1 u).2 pkS c)), s)

variable [Fintype K] [Nonempty K]

omit [DecidableEq PK] [DecidableEq C] in
/-- The key distribution of the n-user games. -/
noncomputable def ocKeyDist (A : AuthKem PK SK K C) (N Qe : ℕ) : PMF (OcKey PK SK K N Qe) :=
  (PMF.piFin fun _ => A.keygen).bind fun ω =>
    (PMF.uniformFintype (Fin (N * N * Qe) → K)).map fun φ => (ω, φ)

/-- **The n-user Outsider-CCA games** with the ideal slots selected by `sel`. -/
noncomputable def ocGame (A : AuthKem PK SK K C) (N Qe : ℕ)
    (sel : Fin N → Fin N → Fin Qe → Bool) : KeyedGame (Fin N × OcQ PK C) (KemA PK K C) where
  Key := OcKey PK SK K N Qe
  State := OcState PK K C N
  keyDist := ocKeyDist A N Qe
  oracle := ocOracle A sel
  init := (fun _ => 0, [])

/-- The real n-user game: no slot is ideal. -/
noncomputable abbrev ocReal (A : AuthKem PK SK K C) (N Qe : ℕ) :=
  ocGame A N Qe fun _ _ _ => false

/-- The ideal n-user game: every slot to the key of a user is ideal. -/
noncomputable abbrev ocIdeal (A : AuthKem PK SK K C) (N Qe : ℕ) :=
  ocGame A N Qe fun _ _ _ => true

/-- The selection of the hybrid `t`: the slots of index below `t`. -/
def hybSel (N Qe t : ℕ) (u v : Fin N) (i : Fin Qe) : Bool := decide (ocIdx u v i < t)

/-! ## The 2-user game -/

/-- The queries of the 2-user game: a public key, the challenge of `i` to `j`, `AEncap` and
`ADecap`. -/
inductive Oc2Q (PK C : Type)
  /-- The public key of the user `i`. -/
  | pk (i : Fin 2)
  /-- The challenge encapsulation of `i` to `j`. -/
  | chall (i j : Fin 2)
  /-- `AuthEncap` of `i` to `pkR`. -/
  | enc (i : Fin 2) (pkR : PK)
  /-- `AuthDecap` of `c` at `j` under `pkS`. -/
  | dec (j : Fin 2) (pkS : PK) (c : C)

omit [Fintype K] [Nonempty K] in
/-- The oracle of the 2-user game with one challenge: the state is the challenge entry. On the
ideal side the challenge returns the independent key, and a decapsulation of its triple returns
that key. -/
noncomputable def oc2Oracle (A : AuthKem PK SK K C) (ideal : Bool) (κ : (Fin 2 → PK × SK) × K)
    (s : Option ((PK × PK × C) × K)) :
    Oc2Q PK C → PMF (KemA PK K C × Option ((PK × PK × C) × K))
  | .pk i => PMF.pure (.inr (.inr (κ.1 i).1), s)
  | .chall i j =>
    match s with
    | some _ => PMF.pure (.inl none, s)
    | none => (A.authEncaps (κ.1 i).2 (κ.1 j).1).map fun x =>
        (.inl (some (if ideal then κ.2 else x.1, x.2)),
          some (((κ.1 i).1, (κ.1 j).1, x.2), if ideal then κ.2 else x.1))
  | .enc i pkR => (A.authEncaps (κ.1 i).2 pkR).map fun x => (.inl (some x), s)
  | .dec j pkS c =>
    PMF.pure (.inr (.inl (match s with
      | some e =>
        if ideal && decide (e.1 = (pkS, (κ.1 j).1, c)) then some e.2
        else A.authDecaps (κ.1 j).2 pkS c
      | none => A.authDecaps (κ.1 j).2 pkS c)), s)

/-- **The 2-user Outsider-CCA games** with one challenge query. -/
noncomputable def oc2Game (A : AuthKem PK SK K C) (ideal : Bool) :
    KeyedGame (Oc2Q PK C) (KemA PK K C) where
  Key := (Fin 2 → PK × SK) × K
  State := Option ((PK × PK × C) × K)
  keyDist := (PMF.piFin fun _ => A.keygen).bind fun ω =>
    (PMF.uniformFintype K).map fun k => (ω, k)
  oracle := oc2Oracle A ideal
  init := none

/-! ## The reduction -/

/-- The user of the 2-user game that plays `w`: `0` for `u`, `1` for `v ≠ u`. -/
def akemSide {N : ℕ} (u v w : Fin N) : Option (Fin 2) :=
  if w = u then some 0 else if w = v then some 1 else none

omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- An encapsulation of `w` in the reduction: `AEncap` for `u` and `v`, the scheme otherwise. -/
noncomputable def akemEnc (A : AuthKem PK SK K C) {N : ℕ} (u v : Fin N) (ω : Fin N → PK × SK)
    (w : Fin N) (pkR : PK) : OracleAdv (Oc2Q PK C) (KemA PK K C) (Option (K × C)) :=
  match akemSide u v w with
  | some b => .query (.enc b pkR) fun r => .ret (match r with | .inl x => x | _ => none)
  | none => .rand (A.authEncaps (ω w).2 pkR) fun x => .ret (some x)

omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- A decapsulation of `w` in the reduction: `ADecap` for `u` and `v`, the scheme otherwise. -/
def akemDecap (A : AuthKem PK SK K C) {N : ℕ} (u v : Fin N) (ω : Fin N → PK × SK)
    (w : Fin N) (pkS : PK) (c : C) : OracleAdv (Oc2Q PK C) (KemA PK K C) (Option K) :=
  match akemSide u v w with
  | some b => .query (.dec b pkS c) fun r => .ret (match r with | .inr (.inl k) => k | _ => none)
  | none => .ret (A.authDecaps (ω w).2 pkS c)

omit [Fintype K] [Nonempty K] in
/-- One query of the reduction at `(u, v, i)`. The slot `i` of `u` to the key of `v` is the
challenge; the slots of hybrid index below that of `(u, v, i)` are idealised with the keys `φ`
and entered in the table of the reduction; a decapsulation is answered from that table, else by
`akemDecap`. -/
noncomputable def akemImpl (A : AuthKem PK SK K C) {N Qe : ℕ} (u v : Fin N) (i : Fin Qe)
    (ω : Fin N → PK × SK) (pks : Fin N → PK) (φ : Fin (N * N * Qe) → K)
    (s : OcState PK K C N) :
    Fin N × OcQ PK C → OracleAdv (Oc2Q PK C) (KemA PK K C) (KemA PK K C × OcState PK K C N)
  | (w, .pk) => .ret (.inr (.inr (pks w)), s)
  | (w, .enc pkR) =>
    if h : s.1 w < Qe then
      if w = u ∧ s.1 w = i.val ∧ pkR = pks v then
        .query (.chall 0 (if u = v then 0 else 1)) fun r =>
          .ret (r, (Function.update s.1 w (s.1 w + 1), s.2))
      else
        (akemEnc A u v ω w pkR).bind fun x =>
          match x with
          | none => .ret (.inl none, (Function.update s.1 w (s.1 w + 1), s.2))
          | some x =>
            match ocRcpt (hybSel N Qe (ocIdx u v i)) pks w ⟨s.1 w, h⟩ pkR with
            | some v' =>
              .ret (.inl (some (φ (ocKeyIdx w v' ⟨s.1 w, h⟩), x.2)),
                (Function.update s.1 w (s.1 w + 1),
                  s.2 ++ [((pks w, pkR, x.2), φ (ocKeyIdx w v' ⟨s.1 w, h⟩))]))
            | none => .ret (.inl (some x), (Function.update s.1 w (s.1 w + 1), s.2))
    else .ret (.inl none, s)
  | (w, .dec pkS c) =>
    match ocFind s.2 (pkS, pks w, c) with
    | some k => .ret (.inr (.inl (some k)), s)
    | none => (akemDecap A u v ω w pkS c).bind fun k => .ret (.inr (.inl k), s)

open Classical in
/-- **The reduction at `(u, v, i)`** to the 2-user game: it asks the two public keys, draws the
key pairs of the other users and the ideal keys, returns `false` when two public keys are equal,
and otherwise simulates the n-user oracle by `akemImpl`. -/
noncomputable def akemRed (A : AuthKem PK SK K C) (N Qe : ℕ) (u v : Fin N) (i : Fin Qe)
    (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    OracleAdv (Oc2Q PK C) (KemA PK K C) Bool :=
  .query (.pk 0) fun r₀ => .query (.pk 1) fun r₁ =>
    match r₀, r₁ with
    | .inr (.inr p₀), .inr (.inr p₁) =>
      .rand (PMF.piFin fun _ : Fin N => A.keygen) fun ω =>
        .rand (PMF.uniformFintype (Fin (N * N * Qe) → K)) fun φ =>
          if Function.Injective fun w => if w = u then p₀ else if w = v then p₁ else (ω w).1 then
            (OracleAdv.simulate
              (akemImpl A u v i ω (fun w => if w = u then p₀ else if w = v then p₁ else (ω w).1) φ)
              B (fun _ => 0, [])).bind fun x => .ret x.1
          else .ret false
    | _, _ => .ret false

/-! ## Collisions of public keys -/

open Classical in
/-- The probability that `B` accepts in the n-user game and the public keys are distinct. -/
noncomputable def ocAcceptOn (A : AuthKem PK SK K C) (N Qe : ℕ)
    (sel : Fin N → Fin N → Fin Qe → Bool) (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    ℝ≥0∞ :=
  ((ocKeyDist A N Qe).bind fun κ =>
    if Function.Injective fun u => (κ.1 u).1 then
      (OracleAdv.run (ocOracle A sel κ) B (fun _ => 0, [])).map Prod.fst
    else PMF.pure false) true

omit [DecidableEq C] [Fintype K] [Nonempty K] in
/-- `P_AKEM`: the probability that two key generations return the same public key. -/
noncomputable def pkColl (A : AuthKem PK SK K C) : ℝ≥0∞ :=
  (A.keygen.bind fun a => A.keygen.map fun b => decide (a.1 = b.1)) true

open Classical in
omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- The probability that two of the `N` users have the same public key. -/
noncomputable def ocColl (A : AuthKem PK SK K C) (N : ℕ) : ℝ≥0∞ :=
  ((PMF.piFin fun _ : Fin N => A.keygen).map fun ω =>
    decide (¬ Function.Injective fun u => (ω u).1)) true

omit [DecidableEq C] [Fintype K] [Nonempty K] in
/-- Union bound over the pairs of users. -/
theorem ocColl_le (A : AuthKem PK SK K C) (N : ℕ) : ocColl A N ≤ (N * N : ℕ) * pkColl A := by
  classical
  set μ := PMF.piFin fun _ : Fin N => A.keygen with hμ
  have hpair : ∀ a b : Fin N,
      μ.toOuterMeasure {ω | a ≠ b ∧ (ω a).1 = (ω b).1} ≤ pkColl A := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · have hmap : μ.map (fun ω => decide ((ω a).1 = (ω b).1)) =
          A.keygen.bind fun x => A.keygen.map fun y => decide (x.1 = y.1) := by
        rw [PMF.map, hμ, bind_piFin_update A.keygen b, bind_piFin_update A.keygen a]
        simp only [Function.comp_apply, Function.update_self,
          Function.update_of_ne hab, PMF.map]
        exact PMF.bind_const _ _
      have hset : {ω : Fin N → PK × SK | a ≠ b ∧ (ω a).1 = (ω b).1} =
          (fun ω => decide ((ω a).1 = (ω b).1)) ⁻¹' {true} := by
        ext ω
        simp [hab]
      rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton]
      rfl
  have hsub : (fun ω : Fin N → PK × SK => decide (¬ Function.Injective fun u => (ω u).1)) ⁻¹'
      {true} ⊆ ⋃ a ∈ (Finset.univ : Finset (Fin N)), ⋃ b ∈ (Finset.univ : Finset (Fin N)),
        {ω | a ≠ b ∧ (ω a).1 = (ω b).1} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Function.Injective,
      not_forall] at hω
    obtain ⟨a, b, hab, hne⟩ := hω
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, exists_true_left]
    exact ⟨a, b, hne, hab⟩
  rw [ocColl, ← hμ, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans ?_
  refine (MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) _ _).trans ?_
  calc ∑ a, μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (Fin N)),
          {ω | a ≠ b ∧ (ω a).1 = (ω b).1})
      ≤ ∑ a : Fin N, ∑ b : Fin N, μ.toOuterMeasure {ω | a ≠ b ∧ (ω a).1 = (ω b).1} :=
        Finset.sum_le_sum fun a _ =>
          MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) _ _
    _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, pkColl A :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
    _ = (N * N : ℕ) * pkColl A := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The advantage between two n-user games is the difference of the acceptance probabilities on
distinct public keys, up to the collision probability. -/
theorem advantage_ocGame_le_on (A : AuthKem PK SK K C) (N Qe : ℕ)
    (sel sel' : Fin N → Fin N → Fin Qe → Bool)
    (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    KeyedGame.advantage (ocGame A N Qe sel) (ocGame A N Qe sel') B ≤
      absDiff (ocAcceptOn A N Qe sel B) (ocAcceptOn A N Qe sel' B) + ocColl A N := by
  classical
  let bad : (Fin N → Fin N → Fin Qe → Bool) → ℝ≥0∞ := fun s =>
    ((ocKeyDist A N Qe).bind fun κ =>
      if Function.Injective fun u => (κ.1 u).1 then PMF.pure false
      else (OracleAdv.run (ocOracle A s κ) B (fun _ => 0, [])).map Prod.fst) true
  have hsplit : ∀ s, (ocGame A N Qe s).accept B = ocAcceptOn A N Qe s B + bad s := by
    intro s
    simp only [KeyedGame.accept, ocGame, ocAcceptOn, bad, PMF.bind_apply]
    rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    refine tsum_congr fun κ => ?_
    split_ifs <;> simp
  have hbad : ∀ s, bad s ≤ ocColl A N := by
    intro s
    calc bad s ≤ ((ocKeyDist A N Qe).bind fun κ =>
          if Function.Injective fun u => (κ.1 u).1 then PMF.pure false else PMF.pure true)
            true := by
          simp only [bad, PMF.bind_apply]
          refine CompleteLattice.summable.tsum_le_tsum (fun κ => ?_)
            CompleteLattice.summable
          gcongr
          split_ifs
          · exact le_rfl
          · simp only [PMF.pure_apply, ↓reduceIte]
            exact PMF.coe_le_one _ true
      _ = ocColl A N := by
          rw [ocKeyDist, PMF.bind_bind]
          simp only [PMF.bind_map, Function.comp_def]
          rw [ocColl, PMF.map]
          congr 2
          funext ω
          split_ifs <;> simp [*]
  rw [KeyedGame.advantage, hsplit sel, hsplit sel']
  have hb : bad sel ≠ ⊤ := PMF.apply_ne_top _ _
  have h₁ : absDiff (ocAcceptOn A N Qe sel B + bad sel) (ocAcceptOn A N Qe sel' B + bad sel) =
      absDiff (ocAcceptOn A N Qe sel B) (ocAcceptOn A N Qe sel' B) := by
    simp only [absDiff]
    rw [ENNReal.add_sub_add_eq_sub_right hb, ENNReal.add_sub_add_eq_sub_right hb]
  refine (absDiff_triangle _ (ocAcceptOn A N Qe sel' B + bad sel) _).trans ?_
  rw [h₁]
  refine add_le_add le_rfl ((absDiff_add_left_le _ _ _).trans ?_)
  exact max_le (hbad sel) (hbad sel')

/-! ## The hybrid chain -/

/-- The sum over the hybrid indices is the sum over senders, recipients and slots. -/
theorem sum_range_ocIdx {N Qe : ℕ} (f : ℕ → ℝ≥0∞) :
    ∑ t ∈ Finset.range (N * N * Qe), f t =
      ∑ u : Fin N, ∑ v : Fin N, ∑ i : Fin Qe, f (ocIdx u v i) := by
  rw [Finset.sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The hybrid `0` selects no slot. -/
theorem hybSel_zero (N Qe : ℕ) : hybSel N Qe 0 = fun _ _ _ => false := by
  funext u v i
  simp [hybSel]

/-- The last hybrid selects every slot. -/
theorem hybSel_top (N Qe : ℕ) : hybSel N Qe (N * N * Qe) = fun _ _ _ => true := by
  funext u v i
  simp [hybSel, ocIdx]

/-! ## The simulation of the hybrids by the reduction -/

/-- Two oracles that answer related states by one draw, mapped to equal answers and related
states, give equal output distributions of every adversary from related states. -/
theorem run_map_fst_eq_of_sameDraw {D R S₁ S₂ α : Type} (Rel : S₁ → S₂ → Prop)
    (O₁ : S₁ → D → PMF (R × S₁)) (O₂ : S₂ → D → PMF (R × S₂))
    (h : ∀ s₁ s₂ d, Rel s₁ s₂ → ∃ (β : Type) (P : PMF β) (a : β → R) (f : β → S₁)
      (g : β → S₂), O₁ s₁ d = P.map (fun b => (a b, f b)) ∧
        O₂ s₂ d = P.map (fun b => (a b, g b)) ∧ ∀ b, Rel (f b) (g b))
    (B : OracleAdv D R α) : ∀ s₁ s₂, Rel s₁ s₂ →
      (OracleAdv.run O₁ B s₁).map Prod.fst = (OracleAdv.run O₂ B s₂).map Prod.fst := by
  induction B with
  | ret a =>
    intro s₁ s₂ _
    simp [PMF.pure_map]
  | rand p k ih =>
    intro s₁ s₂ hs
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b s₁ s₂ hs)
  | query d k ih =>
    intro s₁ s₂ hs
    obtain ⟨β, P, a, f, g, h₁, h₂, hfg⟩ := h s₁ s₂ d hs
    simp only [OracleAdv.run_query, h₁, h₂, PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact congrArg _ (funext fun b => ih (a b) (f b) (g b) (hfg b))

/-- A recipient of `ocRcpt` has the public key `pkR` and is selected. -/
theorem ocRcpt_some {N Qe : ℕ} {sel : Fin N → Fin N → Fin Qe → Bool} {pks : Fin N → PK}
    {w : Fin N} {n : Fin Qe} {pkR : PK} {v' : Fin N} (h : ocRcpt sel pks w n pkR = some v') :
    pks v' = pkR ∧ sel w v' n = true := by
  have := List.find?_some h
  simpa using this

/-- `ocRcpt` finds no recipient when no user with the key `pkR` is selected. -/
theorem ocRcpt_none {N Qe : ℕ} {sel : Fin N → Fin N → Fin Qe → Bool} {pks : Fin N → PK}
    {w : Fin N} {n : Fin Qe} {pkR : PK} (h : ∀ v', pks v' = pkR → sel w v' n = false) :
    ocRcpt sel pks w n pkR = none := by
  unfold ocRcpt
  rw [List.find?_eq_none]
  intro v' _
  by_cases hv : pks v' = pkR <;> simp [hv, h]

/-- `ocRcpt` reads the selection at the users with the key `pkR` only. -/
theorem ocRcpt_congr {N Qe : ℕ} {sel sel' : Fin N → Fin N → Fin Qe → Bool} {pks : Fin N → PK}
    {w : Fin N} {n : Fin Qe} {pkR : PK} (h : ∀ v', pks v' = pkR → sel w v' n = sel' w v' n) :
    ocRcpt sel pks w n pkR = ocRcpt sel' pks w n pkR := by
  unfold ocRcpt
  congr 1
  funext v'
  by_cases hv : pks v' = pkR <;> simp [hv, h]

/-- On injective public keys, the recipient of a slot to the key of `v'` is `v'` when selected. -/
theorem ocRcpt_of_inj {N Qe : ℕ} {sel : Fin N → Fin N → Fin Qe → Bool} {pks : Fin N → PK}
    (hinj : Function.Injective pks) (w v' : Fin N) (n : Fin Qe) :
    ocRcpt sel pks w n (pks v') = if sel w v' n then some v' else none := by
  cases h : ocRcpt sel pks w n (pks v') with
  | none =>
    by_cases hs : sel w v' n = true
    · exfalso
      have := List.find?_eq_none.1 h v' (List.mem_finRange v')
      simp [hs] at this
    · simp [hs]
  | some v'' =>
    obtain ⟨h₁, h₂⟩ := ocRcpt_some h
    obtain rfl := hinj h₁
    simp [h₂]

/-- The hybrid index determines the sender, the recipient and the slot. -/
theorem ocIdx_inj {N Qe : ℕ} {u v u' v' : Fin N} {i i' : Fin Qe}
    (h : ocIdx u v i = ocIdx u' v' i') : u = u' ∧ v = v' ∧ i = i' := by
  have h' := finProdFinEquiv.injective (Fin.ext h : ocKeyIdx u v i = ocKeyIdx u' v' i')
  simp only [Prod.mk.injEq] at h'
  have h'' := finProdFinEquiv.injective h'.1
  simp only [Prod.mk.injEq] at h''
  exact ⟨h''.1, h''.2, h'.2⟩

/-- For a fixed sender and recipient the hybrid index is monotone in the slot. -/
theorem ocIdx_lt_iff {N Qe : ℕ} (u v : Fin N) (n i : Fin Qe) :
    ocIdx u v n < ocIdx u v i ↔ n < i := by
  simp [ocIdx, ocKeyIdx, finProdFinEquiv_apply_val]

/-- The hybrids `t` and `t + 1` select the same slots except that of hybrid index `t`. -/
theorem hybSel_succ_of_ne {N Qe : ℕ} {u v w v' : Fin N} {i n : Fin Qe}
    (h : ¬ (w = u ∧ v' = v ∧ n = i)) :
    hybSel N Qe (ocIdx u v i + 1) w v' n = hybSel N Qe (ocIdx u v i) w v' n := by
  have hne : ocIdx w v' n ≠ ocIdx u v i := fun he => h (ocIdx_inj he)
  simp only [hybSel]
  congr 1
  exact propext ⟨fun h' => by omega, fun h' => by omega⟩

omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- The key pairs of the users in the reduction: those of the 2-user game at `u` and `v`, the
drawn ones elsewhere. -/
def akemComb {N : ℕ} (u v : Fin N) (ω₂ : Fin 2 → PK × SK) (ω : Fin N → PK × SK) :
    Fin N → PK × SK :=
  fun w => if w = u then ω₂ 0 else if w = v then ω₂ 1 else ω w

omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- The ideal keys of the hybrid simulated by the reduction: on the ideal side the key of the
2-user game at the slot of `(u, v, i)`. -/
def akemKeys {N Qe : ℕ} (ideal : Bool) (u v : Fin N) (i : Fin Qe) (k : K)
    (φ : Fin (N * N * Qe) → K) : Fin (N * N * Qe) → K :=
  if ideal then Function.update φ (ocKeyIdx u v i) k else φ

/-- The key of the challenge entry `e` at the triple `x`. -/
def ocChal (e : Option ((PK × PK × C) × K)) (x : PK × PK × C) : Option K :=
  e.bind fun p => if p.1 = x then some p.2 else none

/-- The relation between a state of the hybrid and a state of the reduction with the state of the
2-user game: equal counters; a challenge entry exists only after the slot `i` of `u` and is
between `u` and `v`; and a lookup in the table of the hybrid is a lookup in the table of the
reduction, else, on the ideal side, in the challenge entry. -/
def AkemRel {N Qe : ℕ} (ideal : Bool) (u v : Fin N) (i : Fin Qe) (pks : Fin N → PK)
    (s : OcState PK K C N) (t : OcState PK K C N × Option ((PK × PK × C) × K)) : Prop :=
  t.1.1 = s.1 ∧ (∀ p, t.2 = some p → i.val < s.1 u ∧ p.1.1 = pks u ∧ p.1.2.1 = pks v) ∧
    ∀ x, ocFind s.2 x = (ocFind t.1.2 x).orElse fun _ => if ideal then ocChal t.2 x else none

omit [Fintype K] [Nonempty K] in
/-- The key of the first entry of a triple in a table with one entry appended. -/
theorem ocFind_append (r : OcRec PK K C) (e : (PK × PK × C) × K) (x : PK × PK × C) :
    ocFind (r ++ [e]) x = (ocFind r x).orElse fun _ => if e.1 = x then some e.2 else none := by
  unfold ocFind
  rw [List.find?_append]
  cases r.find? (fun e => decide (e.1 = x)) <;> by_cases h : e.1 = x <;> simp [h]

omit [Fintype K] [Nonempty K] in
/-- An encapsulation of the reduction answers by `AuthEncap` of the key pair of the user. -/
theorem run_akemEnc (A : AuthKem PK SK K C) (ideal : Bool) {N : ℕ} (u v : Fin N)
    (ω₂ : Fin 2 → PK × SK) (k : K) (ω : Fin N → PK × SK) (w : Fin N) (pkR : PK)
    (e : Option ((PK × PK × C) × K)) :
    OracleAdv.run (oc2Oracle A ideal (ω₂, k)) (akemEnc A u v ω w pkR) e =
      (A.authEncaps (akemComb u v ω₂ ω w).2 pkR).map fun x => (some x, e) := by
  unfold akemEnc akemSide akemComb
  by_cases hu : w = u
  · simp [hu, oc2Oracle, PMF.map]
    rfl
  · by_cases hv : w = v
    · subst hv
      simp [hu, oc2Oracle, PMF.map]
      rfl
    · simp only [hu, hv, ↓reduceIte, OracleAdv.run_rand, OracleAdv.run_ret, PMF.map]
      rfl

omit [Fintype K] [Nonempty K] in
/-- A decapsulation of the reduction answers by the challenge entry on the ideal side, else by
`AuthDecap` of the key pair of the user, when the challenge entry is to the key of `v`. -/
theorem run_akemDecap (A : AuthKem PK SK K C) (ideal : Bool) {N : ℕ} (u v : Fin N)
    (ω₂ : Fin 2 → PK × SK) (k : K) (ω : Fin N → PK × SK)
    (hinj : Function.Injective fun w => (akemComb u v ω₂ ω w).1) (w : Fin N) (pkS : PK) (c : C)
    (e : Option ((PK × PK × C) × K))
    (he : ∀ p, e = some p → p.1.2.1 = (akemComb u v ω₂ ω v).1) :
    OracleAdv.run (oc2Oracle A ideal (ω₂, k)) (akemDecap A u v ω w pkS c) e =
      PMF.pure (((if ideal then ocChal e (pkS, (akemComb u v ω₂ ω w).1, c) else none).orElse
        fun _ => A.authDecaps (akemComb u v ω₂ ω w).2 pkS c), e) := by
  by_cases hu : w = u
  · subst hu
    unfold akemDecap akemSide
    cases e with
    | none => cases ideal <;> simp [oc2Oracle, ocChal, akemComb]
    | some p =>
      by_cases hp : p.1 = (pkS, (ω₂ 0).1, c) <;> cases ideal <;>
        simp [oc2Oracle, ocChal, akemComb, hp]
  · by_cases hv : w = v
    · subst hv
      unfold akemDecap akemSide
      cases e with
      | none => cases ideal <;> simp [oc2Oracle, ocChal, akemComb, hu]
      | some p =>
        by_cases hp : p.1 = (pkS, (ω₂ 1).1, c) <;> cases ideal <;>
          simp [oc2Oracle, ocChal, akemComb, hp, hu]
    · have hE : ocChal e (pkS, (akemComb u v ω₂ ω w).1, c) = none := by
        cases e with
        | none => rfl
        | some p =>
          have h₁ := he p rfl
          simp only [ocChal, Option.bind_some, ite_eq_right_iff, reduceCtorEq, imp_false]
          intro hp
          exact hv (hinj (by grind))
      have hc : akemComb u v ω₂ ω w = ω w := by simp [akemComb, hu, hv]
      rw [hc] at hE ⊢
      unfold akemDecap akemSide
      cases ideal <;> simp [hE, hu, hv]

omit [Fintype K] [Nonempty K] in
/-- The hybrid at `(u, v, i)`, plus one on the ideal side, with the keys of the reduction. -/
theorem ocOracle_sim (A : AuthKem PK SK K C) {N Qe : ℕ} (u v : Fin N) (i : Fin Qe)
    (ideal : Bool) (ω₂ : Fin 2 → PK × SK) (k : K) (ω : Fin N → PK × SK)
    (φ : Fin (N * N * Qe) → K)
    (hinj : Function.Injective fun w => (akemComb u v ω₂ ω w).1)
    (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    (OracleAdv.run (ocOracle A (hybSel N Qe (ocIdx u v i + if ideal then 1 else 0))
        (akemComb u v ω₂ ω, akemKeys ideal u v i k φ)) B (fun _ => 0, [])).map Prod.fst =
      (OracleAdv.run (OracleAdv.simOracle
        (akemImpl A u v i ω (fun w => (akemComb u v ω₂ ω w).1) φ) (oc2Oracle A ideal (ω₂, k)))
        B ((fun _ => 0, []), none)).map Prod.fst := by
  set ω' := akemComb u v ω₂ ω with hω'
  set pks : Fin N → PK := fun w => (ω' w).1 with hpks
  refine run_map_fst_eq_of_sameDraw (AkemRel ideal u v i pks) _ _ ?_ B _ _
    ⟨rfl, ⟨fun p hp => by simp at hp, fun x => by cases ideal <;> rfl⟩⟩
  rintro ⟨cnt, tbl⟩ ⟨⟨cnt', tbl'⟩, e⟩ ⟨w, q⟩ ⟨hc, ha, hb⟩
  simp only at hc ha hb
  subst hc
  rcases q with _ | pkR | ⟨pkS, c⟩
  · refine ⟨Unit, PMF.pure (), fun _ => .inr (.inr (pks w)), fun _ => (cnt', tbl),
      fun _ => ((cnt', tbl'), e), ?_, ?_, fun _ => ⟨rfl, ha, hb⟩⟩
    · simp [ocOracle, PMF.pure_map, hpks]
    · simp [OracleAdv.simOracle, akemImpl, PMF.pure_map]
  · by_cases hQ : cnt' w < Qe
    swap
    · refine ⟨Unit, PMF.pure (), fun _ => .inl none, fun _ => (cnt', tbl),
        fun _ => ((cnt', tbl'), e), ?_, ?_, fun _ => ⟨rfl, ha, hb⟩⟩
      · simp [ocOracle, hQ, PMF.pure_map]
      · simp [OracleAdv.simOracle, akemImpl, hQ, PMF.pure_map]
    by_cases hC : w = u ∧ cnt' w = i.val ∧ pkR = pks v
    · obtain ⟨rfl, hcnt, rfl⟩ := hC
      have he : e = none := by
        cases e with
        | none => rfl
        | some p => exact absurd (ha p rfl).1 (by omega)
      subst he
      have hfin : (⟨cnt' w, hQ⟩ : Fin Qe) = i := Fin.ext hcnt
      have hw : ω' w = ω₂ 0 := by simp [hω', akemComb]
      have hj : (ω₂ (if w = v then 0 else 1)).1 = pks v := by
        by_cases hwv : w = v
        · subst hwv
          simp [hpks, hw]
        · simp [hpks, hω', akemComb, hwv, Ne.symm hwv]
      refine ⟨K × C, A.authEncaps (ω' w).2 (pks v),
        fun x => .inl (some (if ideal then k else x.1, x.2)),
        fun x => (Function.update cnt' w (cnt' w + 1),
          if ideal then tbl ++ [((pks w, pks v, x.2), k)] else tbl),
        fun x => ((Function.update cnt' w (cnt' w + 1), tbl'),
          some ((pks w, pks v, x.2), if ideal then k else x.1)), ?_, ?_, fun x => ?_⟩
      · simp only [ocOracle, hQ, ↓reduceDIte, ← hpks]
        congr 1
        funext x
        rw [ocRcpt_of_inj hinj, hfin]
        cases ideal <;> simp [hybSel, akemKeys, hpks]
      · simp only [OracleAdv.simOracle, akemImpl, hQ, ↓reduceDIte, eq_true hcnt, and_self,
          ↓reduceIte, OracleAdv.run_query, oc2Oracle]
        rw [hj, ← hw]
        simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
          OracleAdv.run_ret]
        rfl
      · refine ⟨rfl, fun p hp => ?_, fun x' => ?_⟩
        · simp only [Option.some.injEq] at hp
          subst hp
          simp [hcnt]
        · cases ideal
          · simpa [ocChal] using hb x'
          · simp only [↓reduceIte]
            rw [ocFind_append, hb x']
            cases ocFind tbl' x' <;> simp [ocChal]
    · have hsel : ocRcpt (hybSel N Qe (ocIdx u v i + if ideal then 1 else 0)) pks w
          ⟨cnt' w, hQ⟩ pkR = ocRcpt (hybSel N Qe (ocIdx u v i)) pks w ⟨cnt' w, hQ⟩ pkR := by
        cases ideal
        · rfl
        · refine ocRcpt_congr fun v' hv' => hybSel_succ_of_ne ?_
          rintro ⟨rfl, rfl, hn⟩
          exact hC ⟨rfl, congrArg Fin.val hn, hv'.symm⟩
      have hE := run_akemEnc A ideal u v ω₂ k ω w pkR e
      have hmono : ∀ p, e = some p →
          i.val < Function.update cnt' w (cnt' w + 1) u ∧ p.1.1 = pks u ∧ p.1.2.1 = pks v := by
        intro p hp
        obtain ⟨h₁, h₂, h₃⟩ := ha p hp
        refine ⟨?_, h₂, h₃⟩
        rw [Function.update_apply]
        split_ifs with h
        · subst h
          omega
        · exact h₁
      cases hr : ocRcpt (hybSel N Qe (ocIdx u v i)) pks w ⟨cnt' w, hQ⟩ pkR with
      | none =>
        refine ⟨K × C, A.authEncaps (ω' w).2 pkR, fun x => .inl (some x),
          fun _ => (Function.update cnt' w (cnt' w + 1), tbl),
          fun _ => ((Function.update cnt' w (cnt' w + 1), tbl'), e), ?_, ?_,
          fun _ => ⟨rfl, hmono, hb⟩⟩
        · simp only [ocOracle, hQ, ↓reduceDIte, ← hpks, hsel, hr]
        · simp only [OracleAdv.simOracle, akemImpl, hQ, ↓reduceDIte, hC, ↓reduceIte,
            OracleAdv.run_bind, hE, hr]
          simp [PMF.map, PMF.bind_bind]
          rfl
      | some v' =>
        obtain ⟨hv'1, hv'2⟩ := ocRcpt_some hr
        have hne : ocKeyIdx w v' ⟨cnt' w, hQ⟩ ≠ ocKeyIdx u v i := by
          intro heq
          obtain ⟨rfl, rfl, hn⟩ := ocIdx_inj (congrArg Fin.val heq :
            ocIdx w v' ⟨cnt' w, hQ⟩ = ocIdx u v i)
          exact hC ⟨rfl, congrArg Fin.val hn, hv'1.symm⟩
        have hkey : akemKeys ideal u v i k φ (ocKeyIdx w v' ⟨cnt' w, hQ⟩) =
            φ (ocKeyIdx w v' ⟨cnt' w, hQ⟩) := by
          unfold akemKeys
          split_ifs
          · exact Function.update_of_ne hne _ _
          · rfl
        refine ⟨K × C, A.authEncaps (ω' w).2 pkR,
          fun x => .inl (some (φ (ocKeyIdx w v' ⟨cnt' w, hQ⟩), x.2)),
          fun x => (Function.update cnt' w (cnt' w + 1),
            tbl ++ [((pks w, pkR, x.2), φ (ocKeyIdx w v' ⟨cnt' w, hQ⟩))]),
          fun x => ((Function.update cnt' w (cnt' w + 1),
            tbl' ++ [((pks w, pkR, x.2), φ (ocKeyIdx w v' ⟨cnt' w, hQ⟩))]), e), ?_, ?_,
          fun x => ⟨rfl, hmono, fun x' => ?_⟩⟩
        · simp only [ocOracle, hQ, ↓reduceDIte, ← hpks, hsel, hr, hkey]
          rfl
        · simp only [OracleAdv.simOracle, akemImpl, hQ, ↓reduceDIte, hC, ↓reduceIte,
            OracleAdv.run_bind, hE, hr]
          simp [PMF.map, PMF.bind_bind]
          rfl
        · have hno : ideal = true → ocChal e x' ≠ none → (pks w, pkR, x.2) ≠ x' := by
            intro hi hc hx
            cases e with
            | none => exact hc rfl
            | some p =>
              obtain ⟨h₁, h₂, h₃⟩ := ha p rfl
              have hp : p.1 = x' := by
                by_contra h
                simp [ocChal, h] at hc
              subst hx
              have hwu : w = u := hinj (by rw [← h₂, hp])
              have hvv : v' = v := hinj (by rw [hv'1, ← h₃, hp])
              subst hwu hvv
              simp only [hybSel, decide_eq_true_eq, ocIdx_lt_iff, Fin.lt_def] at hv'2
              omega
          rw [ocFind_append, ocFind_append, hb x']
          cases hf : ocFind tbl' x'
          · by_cases hx : (pks w, pkR, x.2) = x'
            · have h0 : (if ideal = true then ocChal e x' else none) = none := by
                cases ideal
                · rfl
                · by_contra hc
                  exact hno rfl (by simpa using hc) hx
              simp [hx, h0]
            · simp [hx]
          · simp
  · refine ⟨Unit, PMF.pure (), fun _ => .inr (.inl ((ocFind tbl (pkS, pks w, c)).orElse
        fun _ => A.authDecaps (ω' w).2 pkS c)), fun _ => (cnt', tbl),
      fun _ => ((cnt', tbl'), e), ?_, ?_, fun _ => ⟨rfl, ha, hb⟩⟩
    · simp [ocOracle, PMF.pure_map, hpks]
    · have hd := run_akemDecap A ideal u v ω₂ k ω hinj w pkS c e
        (fun p hp => (ha p hp).2.2)
      simp only [OracleAdv.simOracle, akemImpl]
      rw [hb]
      cases hf : ocFind tbl' (pkS, pks w, c) with
      | some k' => simp [PMF.pure_map]
      | none =>
        simp only [OracleAdv.run_bind, hd, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map,
          Option.orElse_none]
        rfl

omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- The public keys of the reduction are those of `akemComb`. -/
theorem akemComb_fst {N : ℕ} (u v : Fin N) (ω₂ : Fin 2 → PK × SK) (ω : Fin N → PK × SK) :
    (fun w => if w = u then (ω₂ 0).1 else if w = v then (ω₂ 1).1 else (ω w).1) =
      fun w => (akemComb u v ω₂ ω w).1 := by
  funext w
  unfold akemComb
  split_ifs <;> rfl

omit [DecidableEq PK] [DecidableEq C] [Fintype K] [Nonempty K] in
/-- Drawing the two key pairs of the 2-user game and the key pairs of all users, and combining
them by `akemComb`, draws the key pairs of all users. -/
theorem bind_piFin_akemComb {β : Type} (d : PMF (PK × SK)) {N : ℕ} (u v : Fin N)
    (H : (Fin N → PK × SK) → PMF β) :
    ((PMF.piFin fun _ : Fin 2 => d).bind fun ω₂ =>
      (PMF.piFin fun _ : Fin N => d).bind fun ω => H (akemComb u v ω₂ ω)) =
      (PMF.piFin fun _ : Fin N => d).bind H := by
  have hc : ∀ (a b : PK × SK) (ω : Fin N → PK × SK),
      akemComb u v (Fin.cons a (Fin.cons b Fin.elim0)) ω =
        Function.update (Function.update ω v b) u a := by
    intro a b ω
    funext w
    unfold akemComb
    by_cases hu : w = u
    · subst hu
      simp
    · by_cases hv : w = v
      · subst hv
        simp [hu]
      · simp [hu, hv]
  calc ((PMF.piFin fun _ : Fin 2 => d).bind fun ω₂ =>
        (PMF.piFin fun _ : Fin N => d).bind fun ω => H (akemComb u v ω₂ ω))
      = d.bind fun a => d.bind fun b => (PMF.piFin fun _ : Fin N => d).bind fun ω =>
          H (Function.update (Function.update ω v b) u a) := by
        simp only [PMF.piFin, PMF.bind_bind, PMF.pure_bind, hc]
        rfl
    _ = d.bind fun b => d.bind fun a => (PMF.piFin fun _ : Fin N => d).bind fun ω =>
          H (Function.update (Function.update ω v b) u a) := PMF.bind_comm _ _ _
    _ = d.bind fun b => (PMF.piFin fun _ : Fin N => d).bind fun ω => d.bind fun a =>
          H (Function.update (Function.update ω v b) u a) :=
        congrArg _ (funext fun b => PMF.bind_comm _ _ _)
    _ = (PMF.piFin fun _ : Fin N => d).bind fun ω => d.bind fun b => d.bind fun a =>
          H (Function.update (Function.update ω v b) u a) := PMF.bind_comm _ _ _
    _ = (PMF.piFin fun _ : Fin N => d).bind H := by
        conv_rhs => rw [bind_piFin_update d u H, bind_piFin_update d v]

/-- The hybrid at the index of `(u, v, i)`, plus one on the ideal side, accepts on distinct public
keys as the 2-user game against the reduction. -/
theorem accept_ocHyb (A : AuthKem PK SK K C) (N Qe : ℕ) (u v : Fin N) (i : Fin Qe)
    (ideal : Bool) (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    ocAcceptOn A N Qe (hybSel N Qe (ocIdx u v i + if ideal then 1 else 0)) B =
      (oc2Game A ideal).accept (akemRed A N Qe u v i B) := by
  classical
  set sel := hybSel N Qe (ocIdx u v i + if ideal then 1 else 0)
  let G : (Fin N → PK × SK) → (Fin (N * N * Qe) → K) → PMF Bool := fun ω' φ =>
    if Function.Injective fun w => (ω' w).1 then
      (OracleAdv.run (ocOracle A sel (ω', φ)) B (fun _ => 0, [])).map Prod.fst
    else PMF.pure false
  have hrun : ∀ (ω₂ : Fin 2 → PK × SK) (k : K),
      (OracleAdv.run (oc2Oracle A ideal (ω₂, k)) (akemRed A N Qe u v i B) none).map Prod.fst =
        (PMF.piFin fun _ : Fin N => A.keygen).bind fun ω =>
          (PMF.uniformFintype (Fin (N * N * Qe) → K)).bind fun φ =>
            G (akemComb u v ω₂ ω) (akemKeys ideal u v i k φ) := by
    intro ω₂ k
    simp only [akemRed, OracleAdv.run_query, oc2Oracle, PMF.pure_bind, OracleAdv.run_rand,
      PMF.map_bind, akemComb_fst]
    refine congrArg _ (funext fun ω => congrArg _ (funext fun φ => ?_))
    simp only [G]
    split_ifs with hinj
    · rw [OracleAdv.run_simulate_fst, ocOracle_sim A u v i ideal ω₂ k ω φ hinj B]
    · simp [PMF.pure_map]
  have hkeys : ∀ ω' : Fin N → PK × SK,
      ((PMF.uniformFintype K).bind fun k =>
        (PMF.uniformFintype (Fin (N * N * Qe) → K)).bind fun φ =>
          G ω' (akemKeys ideal u v i k φ)) =
        (PMF.uniformFintype (Fin (N * N * Qe) → K)).bind (G ω') := by
    intro ω'
    cases ideal
    · simp only [akemKeys, Bool.false_eq_true, ↓reduceIte]
      exact PMF.bind_const _ _
    · simp only [akemKeys, ↓reduceIte]
      rw [PMF.bind_comm, ← bind_uniform_update]
  refine congrFun (congrArg DFunLike.coe ?_) true
  simp only [oc2Game, ocKeyDist, PMF.bind_bind, PMF.bind_map, Function.comp_def, hrun]
  calc ((PMF.piFin fun _ : Fin N => A.keygen).bind fun ω =>
        (PMF.uniformFintype (Fin (N * N * Qe) → K)).bind fun φ => G ω φ)
      = (PMF.piFin fun _ : Fin 2 => A.keygen).bind fun ω₂ =>
          (PMF.piFin fun _ : Fin N => A.keygen).bind fun ω =>
            (PMF.uniformFintype (Fin (N * N * Qe) → K)).bind fun φ =>
              G (akemComb u v ω₂ ω) φ :=
        (bind_piFin_akemComb A.keygen u v _).symm
    _ = _ := by
        refine congrArg _ (funext fun ω₂ => ?_)
        rw [PMF.bind_comm (PMF.uniformFintype K)]
        exact congrArg _ (funext fun ω => (hkeys _).symm)

/-- The hybrid at the index of `(u, v, i)` accepts on distinct public keys as the real 2-user
game against the reduction. -/
theorem accept_ocHyb_real (A : AuthKem PK SK K C) (N Qe : ℕ) (u v : Fin N) (i : Fin Qe)
    (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    ocAcceptOn A N Qe (hybSel N Qe (ocIdx u v i)) B =
      (oc2Game A false).accept (akemRed A N Qe u v i B) := by
  simpa using accept_ocHyb A N Qe u v i false B

/-- The next hybrid accepts on distinct public keys as the ideal 2-user game against the
reduction. -/
theorem accept_ocHyb_ideal (A : AuthKem PK SK K C) (N Qe : ℕ) (u v : Fin N) (i : Fin Qe)
    (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    ocAcceptOn A N Qe (hybSel N Qe (ocIdx u v i + 1)) B =
      (oc2Game A true).accept (akemRed A N Qe u v i B) := by
  simpa using accept_ocHyb A N Qe u v i true B

/-- The reduction asks the two public keys and at most one query per query of `B`. -/
theorem isQueryBound_akemRed (A : AuthKem PK SK K C) (N Qe : ℕ) (u v : Fin N) (i : Fin Qe)
    {q : ℕ} {B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool} (hB : B.IsQueryBound q) :
    (akemRed A N Qe u v i B).IsQueryBound (q + 2) := by
  have hE : ∀ (ω : Fin N → PK × SK) (w : Fin N) (pkR : PK),
      (akemEnc A u v ω w pkR (C := C)).IsQueryBound 1 := by
    intro ω w pkR
    unfold akemEnc
    split
    · exact fun _ => trivial
    · exact fun _ => trivial
  have hD : ∀ (ω : Fin N → PK × SK) (w : Fin N) (pkS : PK) (c : C),
      (akemDecap A u v ω w pkS c).IsQueryBound 1 := by
    intro ω w pkS c
    unfold akemDecap
    split
    · exact fun _ => trivial
    · trivial
  have hI : ∀ (ω : Fin N → PK × SK) (pks : Fin N → PK) (φ : Fin (N * N * Qe) → K) s d,
      (akemImpl A u v i ω pks φ s d).IsQueryBound 1 := by
    rintro ω pks φ s ⟨w, _ | pkR | ⟨pkS, c⟩⟩
    · trivial
    · simp only [akemImpl]
      split_ifs
      all_goals first
        | trivial
        | exact fun _ => trivial
        | exact OracleAdv.isQueryBound_bind (n := 0) (hE ω w pkR) fun x => by
            rcases x with _ | x
            · trivial
            · dsimp only
              split <;> trivial
    · simp only [akemImpl]
      split
      · trivial
      · exact OracleAdv.isQueryBound_bind (n := 0) (hD ω w pkS c) fun _ => trivial
  have hS : ∀ ω pks φ, ((OracleAdv.simulate (akemImpl A u v i ω pks φ) B (fun _ => 0, [])).bind
      fun x => OracleAdv.ret x.1).IsQueryBound q := by
    intro ω pks φ
    have h := OracleAdv.isQueryBound_bind (OracleAdv.isQueryBound_simulate_mul (hI ω pks φ) hB
      (fun _ => 0, []))
      (f := fun x => OracleAdv.ret x.1) (n := 0) fun _ => trivial
    simpa using h
  intro r₀ r₁
  dsimp only
  split
  · intro ω φ
    dsimp only
    split_ifs
    · exact (hS _ _ _).mono (by omega)
    · trivial
  · trivial

/-- **n-user Outsider-CCA from the 2-user game** (CV2EC, Theorem 2; Alwen et al., Appendix A.1).
The advantage between the real and the ideal n-user games is at most the sum over senders,
recipients and slots of the 2-user advantages of the reductions `akemRed`, plus `N² · P_AKEM`. -/
theorem akemMU_adv_le (A : AuthKem PK SK K C) (N Qe : ℕ)
    (B : OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool) :
    KeyedGame.advantage (ocReal A N Qe) (ocIdeal A N Qe) B ≤
      ∑ u : Fin N, ∑ v : Fin N, ∑ i : Fin Qe,
        KeyedGame.advantage (oc2Game A false) (oc2Game A true) (akemRed A N Qe u v i B) +
      (N * N : ℕ) * pkColl A := by
  refine (advantage_ocGame_le_on A N Qe _ _ B).trans (add_le_add ?_ (ocColl_le A N))
  rw [← hybSel_zero N Qe, ← hybSel_top N Qe]
  refine (absDiff_le_sum_range (fun t => ocAcceptOn A N Qe (hybSel N Qe t) B) (N * N * Qe)).trans
    (le_of_eq ?_)
  rw [sum_range_ocIdx]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [accept_ocHyb_real, accept_ocHyb_ideal]
  rfl

end CatCrypt.GameLang.Lib
