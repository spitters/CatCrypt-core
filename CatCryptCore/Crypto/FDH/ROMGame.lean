/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.TrapdoorPermutation
public import CatCryptCore.Crypto.OracleForkingLemma
public import CatCryptCore.Crypto.OracleGameUpToBad
public import CatCryptCore.ForMathlib.PMFSupport

/-!
# EUF-CMA security of full-domain-hash signatures in the random-oracle model

Full-domain hash (FDH) over a trapdoor permutation `T` signs `m` as
`σ = T.inv sk (H m)` and accepts `σ` on `m` when `T.f pk σ = H m`, where the hash
function `H : M → T.X` is a random oracle.

The EUF-CMA game has as parameter a scheme record `RomScheme T M`: a signer and a
verifier over the key and domain types of `T` that read a hash function. The FDH game
is the game at `fdhScheme T M`.

The game samples a key pair and runs an adaptive oracle adversary
(`OracleAdv`) on the public key with hash queries `inl m` and signing queries
`inr m`, at most `qH` and `qS` of them on every path (`OracleForking.IsQueryBound₂`).
The challenger keeps a `State`: the random-oracle table, whose entry at `m`
records its creation index and its value; the number of entries; and the list of
messages submitted to the signing oracle. A hash query returns the value at `m`,
sampling and recording a uniform value when `m` is undefined. A signing query
defines `H m` in the same way, answers with the signature of the scheme under the
hash function of the table (`hashOf`), for FDH `T.inv sk (H m)`, and logs `m`. After
the adversary outputs its forgery `(m*, σ*)` the challenger queries `H m*`; the
adversary wins when the scheme accepts `σ*` on `m*`, for FDH `T.f pk σ* = H m*`,
and `m*` is not in the log.

## The reduction

`fdhReduction A` inverts `T` at a challenge `y` under `pk`. It samples an index
`j < qH + qS + 1` and runs `A` once on `pk`, answering its queries from its own
table (`plantOracle pk id j (some y)`): the random-oracle entry created with index
`j` gets the value `y`; every other entry created at `m` gets `T.f pk r` for a
uniform `r`, which it records. A signing query on an entry other than the `j`-th
is answered by the recorded `r`. It outputs the forgery's signature.

## Main definitions

* `Adversary T M qH qS` — EUF-CMA adversaries with the query bounds
* `RomScheme T M`, `fdhScheme T M` — the scheme record and full-domain hash
* `schemeOracle S sk`, `schemeGame S A`, `schemeAdvantage S A` — the EUF-CMA game of
  the scheme `S`
* `realOracle sk`, `eufcmaGame A`, `eufcmaAdvantage A` — the EUF-CMA game of FDH, the
  game of a scheme at `fdhScheme T M`
* `plantOracle pk sj j vj` — the oracle whose `j`-th entry has the value `vj`
  (sampled when `vj = none`) and whose other entries store preimages
* `fdhReduction A` — the inverter built from `A`
* `PFDHROM.pRealOracle`, `PFDHROM.eufcmaAdvantage` — probabilistic FDH, which
  signs `m` with a uniform salt `r` as `(r, T.inv sk (H (m, r)))`
* `PFDHROM.pfdhReduction A` — `fdhReduction` of the FDH adversary on points
  `(m, r)` that runs `A` and samples the salts of its signing queries

## Main results

* `FDHROM.eufcmaAdvantage_le` — for every adversary,
  `eufcmaAdvantage A ≤ (qH + qS + 1) · T.OW_Advantage (fdhReduction A)`
  (the Bellare–Rogaway bound, with the index guessed among all entries of the
  random-oracle table)
* `PFDHROM.eufcmaAdvantage_le` — for every adversary against probabilistic FDH,
  `eufcmaAdvantage A ≤ (qH + qS + 1) · T.OW_Advantage (pfdhReduction A)`

The tighter bounds are not stated here: Coron's `≈ e·qS` factor for FDH uses a
homomorphic permutation and independent per-entry coins, and the
Bellare–Rogaway and Coron bounds for PSS guess the forgery among hash queries
only and pay a salt-collision term.

## References

* M. Bellare, P. Rogaway, *The exact security of digital signatures: how to sign
  with RSA and Rabin*, EUROCRYPT 1996.
* J.-S. Coron, *On the exact security of full domain hash*, CRYPTO 2000.
* J.-S. Coron, *Optimal security proofs for PSS and other signature schemes*,
  EUROCRYPT 2002 (probabilistic FDH).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FDHROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.OracleForking (run_support_rel IsQueryBound₂)
open scoped ENNReal

variable (T : TrapdoorPerm) (M : Type) [DecidableEq M]

/-! ## Game state and oracles -/

/-- A query: `inl m` asks the random oracle at `m`, `inr m` asks for a signature
on `m`. -/
abbrev Query := M ⊕ M

/-- A forgery `(m, σ)`. -/
abbrev Forgery := M × T.X

/-- The challenger's state. -/
structure State where
  /-- The random-oracle table: the creation index and the stored element. -/
  tab : M → Option (ℕ × T.X)
  /-- The number of entries created. -/
  cnt : ℕ
  /-- Messages submitted to the signing oracle. -/
  signed : List M

variable {T M}

/-- The empty state. -/
def State.empty : State T M := ⟨fun _ => none, 0, []⟩

/-- The state with a new entry `(cnt, x)` at `m`. -/
def State.ins (s : State T M) (m : M) (x : T.X) : State T M :=
  { s with tab := Function.update s.tab m (some (s.cnt, x)), cnt := s.cnt + 1 }

/-- The state with `m` appended to the signing log. -/
def State.addSigned (s : State T M) (m : M) : State T M :=
  { s with signed := s.signed ++ [m] }

/-- The message of a query. -/
def Query.msg : Query M → M
  | .inl m => m
  | .inr m => m

/-- The entry at `m`: the recorded entry, or a new entry with a uniform element. -/
noncomputable def lazyEntry (s : State T M) (m : M) : PMF ((ℕ × T.X) × State T M) :=
  match s.tab m with
  | some e => PMF.pure (e, s)
  | none => (PMF.uniformFintype T.X).map fun x => ((s.cnt, x), s.ins m x)

/-! ## Schemes with a hash function -/

variable (T M) in
/-- A signature scheme over the key and domain types of `T` whose signer and verifier read
a hash function. -/
structure RomScheme where
  /-- Signing with the hash function, the secret key and the message. -/
  sign : (M → T.X) → T.SK → M → T.X
  /-- Verification with the hash function, the public key, the message and the signature. -/
  verify : (M → T.X) → T.PK → M → T.X → Bool

variable (T M) in
/-- Full-domain hash: `σ = T.inv sk (H m)`, accepted when `T.f pk σ = H m`. -/
def fdhScheme : RomScheme T M where
  sign H sk m := T.inv sk (H m)
  verify H pk m σ := decide (T.f pk σ = H m)

/-- The hash function given by the table of the oracle: the recorded value, and an
arbitrary element where none is recorded. -/
noncomputable def hashOf (s : State T M) (m : M) : T.X :=
  ((s.tab m).map Prod.snd).getD (Classical.arbitrary T.X)

/-- The EUF-CMA oracle of the scheme `S` with secret key `sk`: a hash query returns the
value at `m`; a signing query defines the value at `m`, returns the signature of `S` under
the hash function of the table and logs `m`. -/
noncomputable def schemeOracle (S : RomScheme T M) (sk : T.SK) (s : State T M) (d : Query M) :
    PMF (T.X × State T M) :=
  (lazyEntry s d.msg).map fun r => match d with
    | .inl _ => (r.1.2, r.2)
    | .inr m => (S.sign (hashOf r.2) sk m, r.2.addSigned m)

/-- The EUF-CMA oracle of FDH with secret key `sk`. -/
noncomputable def realOracle (sk : T.SK) : State T M → Query M → PMF (T.X × State T M) :=
  schemeOracle (fdhScheme T M) sk

variable (T M) in
/-- An EUF-CMA adversary in the random-oracle model: on the public key, an
adaptive oracle adversary outputting a forgery with at most `qH` hash queries
and `qS` signing queries. -/
structure Adversary (qH qS : ℕ) : Type 1 where
  /-- The adversary on public key `pk`. -/
  run : T.PK → OracleAdv (Query M) T.X (Forgery T M)
  /-- The query bounds. -/
  isQueryBound : ∀ pk, IsQueryBound₂ (run pk) qH qS

/-- The adversary followed by the challenger's hash query on the forgery message. -/
def withVerify : OracleAdv (Query M) T.X (Forgery T M) → OracleAdv (Query M) T.X (Forgery T M)
  | .ret y => .query (.inl y.1) fun _ => .ret y
  | .rand p k => .rand p fun b => withVerify (k b)
  | .query d k => .query d fun r => withVerify (k r)

/-- The winning condition against the scheme `S`: the message was never signed, the table
has a value at it, and `S` accepts the signature under the hash function of the table.
The challenger's final hash query records that value in every run
(`tab_isSome_of_withVerify`). -/
noncomputable def schemeWins (S : RomScheme T M) (pk : T.PK)
    (y : Forgery T M × State T M) : Bool :=
  !(y.2.signed.contains y.1.1) &&
    ((y.2.tab y.1.1).isSome && S.verify (hashOf y.2) pk y.1.1 y.1.2)

/-- The distribution of the EUF-CMA experiment against the scheme `S`. -/
noncomputable def schemeDist (S : RomScheme T M) {qH qS : ℕ} (A : Adversary T M qH qS) :
    PMF Bool :=
  T.keygen.bind fun k =>
    (OracleAdv.run (schemeOracle S k.2) (withVerify (A.run k.1)) State.empty).map
      (schemeWins S k.1)

/-- The EUF-CMA game of a scheme in the random-oracle model. -/
noncomputable def schemeGame (S : RomScheme T M) {qH qS : ℕ} (A : Adversary T M qH qS) :
    SPComp Bool :=
  liftPMF (schemeDist S A)

/-- The EUF-CMA advantage against a scheme in the random-oracle model. -/
noncomputable def schemeAdvantage (S : RomScheme T M) {qH qS : ℕ} (A : Adversary T M qH qS) :
    ℝ≥0∞ :=
  prTrue (schemeGame S A) Heap.empty

/-- The winning condition for FDH. -/
noncomputable def wins (pk : T.PK) : Forgery T M × State T M → Bool :=
  schemeWins (fdhScheme T M) pk

/-- The distribution of the EUF-CMA experiment for FDH. -/
noncomputable def gameDist {qH qS : ℕ} (A : Adversary T M qH qS) : PMF Bool :=
  schemeDist (fdhScheme T M) A

/-- The EUF-CMA game for FDH in the random-oracle model. -/
noncomputable def eufcmaGame {qH qS : ℕ} (A : Adversary T M qH qS) : SPComp Bool :=
  schemeGame (fdhScheme T M) A

/-- The EUF-CMA advantage for FDH in the random-oracle model. -/
noncomputable def eufcmaAdvantage {qH qS : ℕ} (A : Adversary T M qH qS) : ℝ≥0∞ :=
  schemeAdvantage (fdhScheme T M) A

/-! ## The planted oracle and the reduction -/

/-- The entry at `m` in the planted oracle: when `m` is undefined and the next
index is `j`, the new entry holds `y` if `vj = some y`; otherwise as `lazyEntry`. -/
noncomputable def plantEntry (vj : Option T.X) (j : ℕ) (s : State T M) (m : M) :
    PMF ((ℕ × T.X) × State T M) :=
  match vj with
  | some y => if s.tab m = none ∧ s.cnt = j then PMF.pure ((s.cnt, y), s.ins m y)
      else lazyEntry s m
  | none => lazyEntry s m

/-- The random-oracle value of an entry of the planted oracle: the stored element
for index `j`, and `T.f pk` of the stored preimage otherwise. -/
def entryVal (pk : T.PK) (j : ℕ) (e : ℕ × T.X) : T.X :=
  if e.1 = j then e.2 else T.f pk e.2

/-- The answer and next state of the planted oracle for the entry `r`: a hash
query returns `entryVal`; a signing query returns the stored preimage, or `sj` of
the stored element for index `j`, logs the message and sets the flag for index
`j`. -/
def respond (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (b : Bool) :
    Query M → (ℕ × T.X) × State T M → T.X × (State T M × Bool)
  | .inl _, r => (entryVal pk j r.1, (r.2, b))
  | .inr m, r => (if r.1.1 = j then sj r.1.2 else r.1.2,
      (r.2.addSigned m, b || decide (r.1.1 = j)))

/-- The planted oracle. -/
noncomputable def plantOracle (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (vj : Option T.X)
    (s : State T M × Bool) (d : Query M) : PMF (T.X × (State T M × Bool)) :=
  (plantEntry vj j s.1 d.msg).map (respond pk sj j s.2 d)

/-- **The reduction from FDH forgery to inverting `T`.** On `(pk, y)` it samples
`j < qH + qS + 1`, runs `A` once on `pk` against `plantOracle pk id j (some y)`
(the `j`-th random-oracle entry is `y`, every other entry is `T.f pk r` for a
recorded uniform `r`, signing queries are answered by the recorded `r`), followed
by one hash query on the forgery message, and outputs the forgery's signature. -/
noncomputable def fdhReduction {qH qS : ℕ} (A : Adversary T M qH qS) : T.Inverter :=
  fun pk y => (PMF.uniformFintype (Fin (qH + qS + 1))).bind fun j =>
    (OracleAdv.run (plantOracle pk id j (some y)) (withVerify (A.run pk))
      (State.empty, false)).map fun r => r.1.2

/-! ## Support invariants -/

section Support

theorem mem_support_lazyEntry {s : State T M} {m : M} {r : (ℕ × T.X) × State T M}
    (hr : r ∈ (lazyEntry s m).support) :
    (s.tab m = some r.1 ∧ r.2 = s) ∨ (s.tab m = none ∧ r.1.1 = s.cnt ∧ r.2 = s.ins m r.1.2) := by
  unfold lazyEntry at hr
  cases h : s.tab m with
  | some e =>
    simp only [h, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [h, PMF.support_map, Set.mem_image] at hr
    obtain ⟨x, _, rfl⟩ := hr
    exact Or.inr ⟨rfl, rfl, rfl⟩

/-- After a query the table holds the entry of its message. -/
theorem tab_of_mem_lazyEntry {s : State T M} {m : M} {r : (ℕ × T.X) × State T M}
    (hr : r ∈ (lazyEntry s m).support) : r.2.tab m = some r.1 := by
  rcases mem_support_lazyEntry hr with ⟨h, hs⟩ | ⟨_, h, hs⟩
  · grind
  · simp [hs, State.ins, ← h]

/-- The challenger's final query records a value at the message of the forgery. -/
theorem tab_isSome_of_withVerify (S : RomScheme T M) (sk : T.SK)
    (t : OracleAdv (Query M) T.X (Forgery T M)) (s : State T M) (y : Forgery T M × State T M)
    (hy : y ∈ (OracleAdv.run (schemeOracle S sk) (withVerify t) s).support) :
    (y.2.tab y.1.1).isSome := by
  induction t generalizing s with
  | ret a =>
    simp only [withVerify, OracleAdv.run_query, OracleAdv.run_ret, schemeOracle,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hy
    obtain ⟨x, ⟨r, hr, rfl⟩, rfl⟩ := hy
    simp [show r.2.tab a.1 = some r.1 from tab_of_mem_lazyEntry hr]
  | rand p k ih =>
    simp only [withVerify, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    grind
  | query d k ih =>
    simp only [withVerify, OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    grind

/-- The FDH oracle answers a signing query with `T.inv sk` of the value at the message. -/
theorem realOracle_apply (sk : T.SK) (s : State T M) (d : Query M) :
    realOracle sk s d = (lazyEntry s d.msg).map fun r => match d with
      | .inl _ => (r.1.2, r.2)
      | .inr m => (T.inv sk r.1.2, r.2.addSigned m) := by
  refine PMF.bind_congr_support _ _ _ fun r hr => ?_
  have := tab_of_mem_lazyEntry hr
  cases d <;> simp_all [fdhScheme, hashOf, Query.msg]

/-- An FDH forgery wins when its message is not in the log and `T.f pk σ` is the
random-oracle value at the message. -/
theorem wins_apply (pk : T.PK) (y : Forgery T M × State T M) :
    wins pk y = (!(y.2.signed.contains y.1.1) &&
      match y.2.tab y.1.1 with
      | some e => decide (T.f pk y.1.2 = e.2)
      | none => false) := by
  cases h : y.2.tab y.1.1 <;> simp [wins, schemeWins, fdhScheme, hashOf, h]

theorem mem_support_plantEntry {vj : Option T.X} {j : ℕ} {s : State T M} {m : M}
    {r : (ℕ × T.X) × State T M} (hr : r ∈ (plantEntry vj j s m).support) :
    (s.tab m = some r.1 ∧ r.2 = s) ∨ (s.tab m = none ∧ r.1.1 = s.cnt ∧
      r.2 = s.ins m r.1.2 ∧ ∀ y, vj = some y → s.cnt = j → r.1.2 = y) := by
  cases vj with
  | none =>
    rcases mem_support_lazyEntry hr with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3, fun y hy => by cases hy⟩
  | some y =>
    unfold plantEntry at hr
    split_ifs at hr with hc
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact Or.inr ⟨hc.1, rfl, rfl, fun y' hy _ => by cases hy; rfl⟩
    · rcases mem_support_lazyEntry hr with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3, fun y' _ hj => absurd ⟨h1, hj⟩ hc⟩

variable (T M) in
/-- The invariant of the planted oracle's state for index `j` and planted
element `vj`: indices are below the counter and distinct; a set flag is witnessed
by a logged message with index `j`; and an entry with index `j` holds `y` when
`vj = some y`. -/
structure Inv (j : ℕ) (vj : Option T.X) (s : State T M × Bool) : Prop where
  lt : ∀ m e, s.1.tab m = some e → e.1 < s.1.cnt
  inj : ∀ m m' e e', s.1.tab m = some e → s.1.tab m' = some e' → e.1 = e'.1 → m = m'
  flag : s.2 = true → ∃ m ∈ s.1.signed, ∃ e, s.1.tab m = some e ∧ e.1 = j
  plant : ∀ y, vj = some y → ∀ m e, s.1.tab m = some e → e.1 = j → e.2 = y

omit [DecidableEq M] in
theorem Inv.empty (j : ℕ) (vj : Option T.X) : Inv T M j vj (State.empty, false) where
  lt m e h := by cases h
  inj m _ e _ h := by cases h
  flag h := by cases h
  plant _ _ m e h := by cases h

/-- One entry step keeps the invariant, extends the table, keeps the log and
increments the counter by at most one. -/
theorem plantEntry_step {vj : Option T.X} {j : ℕ} {s : State T M} {b : Bool} {m : M}
    {r : (ℕ × T.X) × State T M} (hs : Inv T M j vj (s, b))
    (hr : r ∈ (plantEntry vj j s m).support) :
    r.2.tab m = some r.1 ∧ (∀ m' e, s.tab m' = some e → r.2.tab m' = some e) ∧
      r.2.signed = s.signed ∧ s.cnt ≤ r.2.cnt ∧ r.2.cnt ≤ s.cnt + 1 ∧
      Inv T M j vj (r.2, b) := by
  rcases mem_support_plantEntry hr with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h2]
    exact ⟨h1, fun _ _ h => h, rfl, le_rfl, Nat.le_succ _, hs⟩
  · obtain ⟨e, t⟩ := r
    simp only at h2 h3 h4 ⊢
    subst h3
    obtain ⟨i, x⟩ := e
    simp only at h2 h4 ⊢
    subst h2
    have hne : ∀ m' e, s.tab m' = some e → m' ≠ m := fun m' e he hm => by
      rw [hm, h1] at he; cases he
    refine ⟨by simp [State.ins], fun m' e he => ?_, rfl, Nat.le_succ _, le_rfl, ?_⟩
    · simp [State.ins, Function.update_of_ne (hne m' e he), he]
    constructor
    · intro m' e he
      simp only [State.ins] at he ⊢
      by_cases hm : m' = m
      · subst hm; simp only [Function.update_self, Option.some.injEq] at he
        rw [← he]; exact Nat.lt_succ_self _
      · rw [Function.update_of_ne hm] at he
        exact Nat.lt_succ_of_lt (hs.lt m' e he)
    · intro m₁ m₂ e₁ e₂ he₁ he₂ hi
      simp only [State.ins] at he₁ he₂
      by_cases hm₁ : m₁ = m <;> by_cases hm₂ : m₂ = m
      · rw [hm₁, hm₂]
      · subst hm₁; simp only [Function.update_self, Option.some.injEq] at he₁
        rw [Function.update_of_ne hm₂] at he₂
        have := hs.lt m₂ e₂ he₂
        rw [← he₁] at hi; dsimp only at hi this; omega
      · subst hm₂; simp only [Function.update_self, Option.some.injEq] at he₂
        rw [Function.update_of_ne hm₁] at he₁
        have := hs.lt m₁ e₁ he₁
        rw [← he₂] at hi; dsimp only at hi this; omega
      · rw [Function.update_of_ne hm₁] at he₁
        rw [Function.update_of_ne hm₂] at he₂
        exact hs.inj m₁ m₂ e₁ e₂ he₁ he₂ hi
    · intro hb
      obtain ⟨m', hm', e, he, hej⟩ := hs.flag hb
      exact ⟨m', hm', e,
        by dsimp only at he ⊢; simp [State.ins, Function.update_of_ne (hne m' e he), he], hej⟩
    · intro y hy m' e he hej
      simp only [State.ins] at he
      by_cases hm : m' = m
      · subst hm; simp only [Function.update_self, Option.some.injEq] at he
        rw [← he] at hej ⊢; exact h4 y hy hej
      · rw [Function.update_of_ne hm] at he
        exact hs.plant y hy m' e he hej

/-- One planted-oracle step keeps the invariant and increments the counter by at
most one. -/
theorem plantOracle_step {pk : T.PK} {sj : T.X → T.X} {j : ℕ} {vj : Option T.X}
    {s : State T M × Bool} {d : Query M} {x : T.X × (State T M × Bool)}
    (hs : Inv T M j vj s) (hx : x ∈ (plantOracle pk sj j vj s d).support) :
    Inv T M j vj x.2 ∧ s.1.cnt ≤ x.2.1.cnt ∧ x.2.1.cnt ≤ s.1.cnt + 1 := by
  obtain ⟨s, b⟩ := s
  unfold plantOracle at hx
  rw [PMF.support_map, Set.mem_image] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨htab, _, hsig, hc1, hc2, hinv⟩ := plantEntry_step hs hr
  cases d with
  | inl m => exact ⟨hinv, hc1, hc2⟩
  | inr m =>
    refine ⟨⟨hinv.lt, hinv.inj, fun hb => ?_, hinv.plant⟩, hc1, hc2⟩
    simp only [respond, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · obtain ⟨m', hm', e, he, hej⟩ := hinv.flag hb
      exact ⟨m', by
        simp only [respond, State.addSigned, List.mem_append]; exact Or.inl hm', e, he, hej⟩
    · exact ⟨m, by simp [respond, State.addSigned], r.1, htab, hb⟩

theorem plantOracle_cnt {pk : T.PK} {sj : T.X → T.X} {j : ℕ} {vj : Option T.X}
    {s : State T M × Bool} {d : Query M} {x : T.X × (State T M × Bool)}
    (hx : x ∈ (plantOracle pk sj j vj s d).support) :
    s.1.cnt ≤ x.2.1.cnt ∧ x.2.1.cnt ≤ s.1.cnt + 1 := by
  unfold plantOracle at hx
  rw [PMF.support_map, Set.mem_image] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have hc : s.1.cnt ≤ r.2.cnt ∧ r.2.cnt ≤ s.1.cnt + 1 := by
    rcases mem_support_plantEntry hr with ⟨_, h2⟩ | ⟨_, _, h3, _⟩
    · rw [h2]; exact ⟨le_rfl, Nat.le_succ _⟩
    · rw [h3]; exact ⟨Nat.le_succ _, le_rfl⟩
  cases d <;> exact hc

omit [DecidableEq M] in
/-- A run with at most `h` hash and `q` signing queries creates at most `h + q`
entries. -/
theorem cnt_le_of_isQueryBound₂ {α : Type}
    (O : State T M × Bool → Query M → PMF (T.X × (State T M × Bool)))
    (hO : ∀ s d x, x ∈ (O s d).support → x.2.1.cnt ≤ s.1.cnt + 1)
    (A : OracleAdv (Query M) T.X α) (h q : ℕ) (hA : IsQueryBound₂ A h q)
    (s : State T M × Bool) (y : α × (State T M × Bool))
    (hy : y ∈ (OracleAdv.run O A s).support) : y.2.1.cnt ≤ s.1.cnt + h + q := by
  induction A generalizing h q s with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; dsimp only; omega
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ih b h q (hA b) s hb
  | query d k ih =>
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    have h1 := hO s d x hx
    cases d with
    | inl m =>
      cases h with
      | zero => exact hA.elim
      | succ h => have := ih x.1 h q (hA x.1) x.2 hy; omega
    | inr m =>
      cases q with
      | zero => exact hA.elim
      | succ q => have := ih x.1 h q (hA x.1) x.2 hy; omega

end Support

/-! ## From the EUF-CMA oracle to the planted oracle -/

section Map

variable {k : T.PK × T.SK}

/-- The state of the planted oracle with every entry replaced by its value. -/
def mapState (pk : T.PK) (j : ℕ) (s : State T M) : State T M :=
  { s with tab := fun m => (s.tab m).map fun e => (e.1, entryVal pk j e) }

theorem mapState_ins (pk : T.PK) (j : ℕ) (s : State T M) (m : M) (x : T.X) :
    mapState pk j (s.ins m x) = (mapState pk j s).ins m (entryVal pk j (s.cnt, x)) := by
  simp only [mapState, State.ins, State.mk.injEq, and_true]
  funext m'
  by_cases h : m' = m
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem lazyEntry_map (hk : k ∈ T.keygen.support) (j : ℕ) (s : State T M) (m : M) :
    (lazyEntry s m).map (fun r => ((r.1.1, entryVal k.1 j r.1), mapState k.1 j r.2)) =
      lazyEntry (mapState k.1 j s) m := by
  unfold lazyEntry
  cases h : s.tab m with
  | some e =>
    have h' : (mapState k.1 j s).tab m = some (e.1, entryVal k.1 j e) := by simp [mapState, h]
    simp only [h', PMF.pure_map]
  | none =>
    have h' : (mapState k.1 j s).tab m = none := by simp [mapState, h]
    have hu : (PMF.uniformFintype T.X).map (fun x => entryVal k.1 j (s.cnt, x)) =
        PMF.uniformFintype T.X := by
      by_cases hc : s.cnt = j
      · simp only [entryVal, hc, ite_true]; exact PMF.map_id _
      · simp only [entryVal, hc, ite_false]; exact T.map_f_uniform hk
    simp only [h', PMF.map_comp]
    conv_rhs => rw [← hu, PMF.map_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, mapState_ins]
    rfl

theorem plantOracle_map (hk : k ∈ T.keygen.support) (j : ℕ) (s : State T M × Bool)
    (d : Query M) :
    (plantOracle k.1 (T.inv k.2) j none s d).map (Prod.map id fun s => mapState k.1 j s.1) =
      realOracle k.2 (mapState k.1 j s.1) d := by
  rw [realOracle_apply]
  unfold plantOracle
  rw [← lazyEntry_map hk, PMF.map_comp, PMF.map_comp]
  change PMF.map _ (lazyEntry s.1 d.msg) = _
  congr 1
  funext r
  cases d with
  | inl m => rfl
  | inr m =>
    simp only [Function.comp_apply, respond, Prod.map, id, entryVal]
    split_ifs with hj
    · rfl
    · rw [T.inv_f k hk]; rfl

/-- The EUF-CMA run is the image of the planted run with a sampled `j`-th entry. -/
theorem run_plant_map (hk : k ∈ T.keygen.support) (j : ℕ) {α : Type}
    (A : OracleAdv (Query M) T.X α) (s : State T M × Bool) :
    (OracleAdv.run (plantOracle k.1 (T.inv k.2) j none) A s).map
        (Prod.map id fun s => mapState k.1 j s.1) =
      OracleAdv.run (realOracle k.2) A (mapState k.1 j s.1) :=
  OracleAdv.run_map_state _ _ _ (fun s d => plantOracle_map hk j s d) A s

end Map

/-! ## Planting the challenge -/

section Plant

variable {α : Type}

theorem plantOracle_some_eq_none (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (y : T.X)
    (s : State T M × Bool) (d : Query M) (h : ¬(s.1.tab d.msg = none ∧ s.1.cnt = j)) :
    plantOracle pk sj j (some y) s d = plantOracle pk sj j none s d := by
  unfold plantOracle
  simp only [plantEntry, ite_eq_right h]

/-- After the `j`-th entry is created, planting has no effect. -/
theorem run_plant_some_of_lt (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (y : T.X)
    (A : OracleAdv (Query M) T.X α) (s : State T M × Bool) (hs : j < s.1.cnt) :
    OracleAdv.run (plantOracle pk sj j (some y)) A s =
      OracleAdv.run (plantOracle pk sj j none) A s :=
  OracleAdv.run_eq_run_of_inv _ _ (fun s => j < s.1.cnt)
    (fun _ _ hs _ hx => lt_of_lt_of_le hs (plantOracle_cnt hx).1)
    (fun s d hs => plantOracle_some_eq_none _ _ _ _ s d (fun h => by omega)) A s hs

/-- **Eager sampling of the `j`-th entry.** Before the `j`-th entry is created,
planting a uniform element averages to sampling it lazily. -/
theorem run_plant_eager (pk : T.PK) (sj : T.X → T.X) (j : ℕ)
    (A : OracleAdv (Query M) T.X α) (s : State T M × Bool) (hs : s.1.cnt ≤ j) :
    (PMF.uniformFintype T.X).bind (fun y => OracleAdv.run (plantOracle pk sj j (some y)) A s) =
      OracleAdv.run (plantOracle pk sj j none) A s := by
  refine (OracleAdv.run_eq_bind_run_of_trigger _ _ (fun y => plantOracle pk sj j (some y))
    (fun s => s.1.cnt ≤ j) (fun s d => s.1.tab d.msg = none ∧ s.1.cnt = j)
    (fun _ s => j < s.1.cnt) (fun s d _ htr => ?_) (fun y s d _ htr => ?_)
    (fun _ _ _ _ x _ => (le_or_gt x.2.1.cnt j).imp id fun h _ => h) (fun y s d _ htr x hx => ?_)
    (fun _ _ _ hs _ hx => lt_of_lt_of_le hs (plantOracle_cnt hx).1)
    (fun _ s d hs => plantOracle_some_eq_none _ _ _ _ s d (fun h => by omega)) A s hs).symm
  · have e1 : ∀ y, plantOracle pk sj j (some y) s d =
        PMF.pure (respond pk sj j s.2 d ((s.1.cnt, y), s.1.ins d.msg y)) := by
      intro y
      simp only [plantOracle, plantEntry, ite_eq_left htr, PMF.pure_map]
    simp only [e1]
    simp only [plantOracle, plantEntry, lazyEntry, htr.1, PMF.map_comp]
    rfl
  · exact plantOracle_some_eq_none pk sj j y s d htr
  · simp only [plantOracle, plantEntry, ite_eq_left htr, PMF.pure_map, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    subst hx
    cases d <;> simp [respond, State.ins, State.addSigned, htr.2]

omit [DecidableEq M] in
theorem respond_flag_true (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (d : Query M)
    (r : (ℕ × T.X) × State T M) : (respond pk sj j true d r).2.2 = true := by
  cases d <;> simp [respond]

theorem plantOracle_sticky (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (vj : Option T.X)
    (t : State T M) (d : Query M) (r : T.X) (t' : State T M) :
    plantOracle pk sj j vj (t, true) d (r, (t', false)) = 0 := by
  unfold plantOracle
  rw [PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun x => ?_
  have := respond_flag_true pk sj j d x
  rw [ite_eq_right]
  intro h
  rw [← h] at this
  cases this

theorem plantOracle_agree (pk : T.PK) (sj₁ sj₂ : T.X → T.X) (j : ℕ) (vj : Option T.X)
    (s : State T M × Bool) (d : Query M) (r : T.X) (t' : State T M) :
    plantOracle pk sj₁ j vj s d (r, (t', false)) =
      plantOracle pk sj₂ j vj s d (r, (t', false)) := by
  unfold plantOracle
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  cases d with
  | inl m => rfl
  | inr m =>
    by_cases hj : x.1.1 = j
    · have h : ∀ sj, (r, (t', false)) ≠ respond pk sj j s.2 (.inr m) x := fun sj => by
        simp [respond, hj]
      rw [ite_eq_right (h sj₁), ite_eq_right (h sj₂)]
    · have h : respond pk sj₁ j s.2 (.inr m) x = respond pk sj₂ j s.2 (.inr m) x := by
        simp [respond, hj]
      rw [h]

/-- **Identical until the flag is set.** The answer to a signing query on the
`j`-th entry is the only difference, and it sets the flag. -/
theorem run_plant_agree (pk : T.PK) (sj₁ sj₂ : T.X → T.X) (j : ℕ) (vj : Option T.X)
    (A : OracleAdv (Query M) T.X α) (s : State T M × Bool) (a : α) (t' : State T M) :
    OracleAdv.run (plantOracle pk sj₁ j vj) A s (a, (t', false)) =
      OracleAdv.run (plantOracle pk sj₂ j vj) A s (a, (t', false)) :=
  OracleAdv.run_apply_flag_false_eq _ _ (plantOracle_sticky pk sj₁ j vj)
    (plantOracle_sticky pk sj₂ j vj) (plantOracle_agree pk sj₁ sj₂ j vj) A s a t'

end Plant

/-! ## The reduction bound -/

section Bound

omit [DecidableEq M] in
theorem isQueryBound₂_withVerify (A : OracleAdv (Query M) T.X (Forgery T M)) (h q : ℕ)
    (hA : IsQueryBound₂ A h q) : IsQueryBound₂ (withVerify A) (h + 1) q := by
  induction A generalizing h q with
  | ret y => exact fun _ => trivial
  | rand p k ih => exact fun b => ih b h q (hA b)
  | query d k ih =>
    cases d with
    | inl m =>
      cases h with
      | zero => exact hA.elim
      | succ h => exact fun r => ih r h q (hA r)
    | inr m =>
      cases q with
      | zero => exact hA.elim
      | succ q => exact fun r => ih r h q (hA r)

/-- The creation index of the entry at the forgery message. -/
def forgeryIndex {σ : Type} (y : Forgery T M × (State T M × σ)) : Option ℕ :=
  (y.2.1.tab y.1.1).map Prod.fst

/-- The outcomes of a planted run in which the flag is clear, the forgery message
was not signed, its entry has index `j`, and `T.f pk σ` is the stored element. -/
def goodSet (pk : T.PK) (j : ℕ) : Set (Forgery T M × (State T M × Bool)) :=
  {y | y.2.2 = false ∧ y.1.1 ∉ y.2.1.signed ∧
    ∃ e, y.2.1.tab y.1.1 = some e ∧ e.1 = j ∧ T.f pk y.1.2 = e.2}

variable {k : T.PK × T.SK} {qH qS : ℕ}

theorem inv_of_mem_support_run (pk : T.PK) (sj : T.X → T.X) (j : ℕ) (vj : Option T.X)
    {α : Type} (A : OracleAdv (Query M) T.X α) (y : α × (State T M × Bool))
    (hy : y ∈ (OracleAdv.run (plantOracle pk sj j vj) A (State.empty, false)).support) :
    Inv T M j vj y.2 :=
  run_support_rel _ (fun a b => Inv T M j vj a → Inv T M j vj b) (fun _ h => h)
    (fun _ _ _ h₁ h₂ h => h₂ (h₁ h)) (fun _ _ _ hx h => (plantOracle_step h hx).1) A _ y hy
    (Inv.empty j vj)

/-- A winning outcome of the EUF-CMA run has its forgery entry among the first
`qH + qS + 1` entries. -/
theorem forgeryIndex_lt (hk : k ∈ T.keygen.support) (A : Adversary T M qH qS)
    (y : Forgery T M × State T M)
    (hy : y ∈ (OracleAdv.run (realOracle k.2) (withVerify (A.run k.1)) State.empty).support)
    (hw : wins k.1 y = true) : ∃ i < qH + qS + 1, (y.2.tab y.1.1).map Prod.fst = some i := by
  have hmap : _ = OracleAdv.run (realOracle k.2) (withVerify (A.run k.1)) State.empty :=
    run_plant_map (M := M) hk 0 _ (State.empty, false)
  rw [← hmap] at hy
  rw [PMF.support_map, Set.mem_image] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  have hinv := inv_of_mem_support_run k.1 (T.inv k.2) 0 none _ y' hy'
  have hcnt := cnt_le_of_isQueryBound₂ _ (fun _ _ _ hx => (plantOracle_cnt hx).2) _ (qH + 1) qS
    (isQueryBound₂_withVerify _ qH qS (A.isQueryBound k.1)) _ y' hy'
  simp only [State.empty] at hcnt
  cases he : y'.2.1.tab y'.1.1 with
  | none =>
    simp [wins_apply, mapState, Prod.map, he] at hw
  | some e =>
    refine ⟨e.1, ?_, by simp [mapState, Prod.map, he]⟩
    have := hinv.lt _ e he
    omega

/-- Winning with the forgery at index `j` in the EUF-CMA run has probability at
most the planted run's `goodSet` probability. -/
theorem real_le_plant (hk : k ∈ T.keygen.support) (j : ℕ)
    (B : OracleAdv (Query M) T.X (Forgery T M)) :
    (OracleAdv.run (realOracle k.2) B State.empty).toOuterMeasure
        {y | wins k.1 y = true ∧ (y.2.tab y.1.1).map Prod.fst = some j} ≤
      (OracleAdv.run (plantOracle k.1 (T.inv k.2) j none) B (State.empty, false)).toOuterMeasure
        (goodSet k.1 j) := by
  have hmap : _ = OracleAdv.run (realOracle k.2) B State.empty :=
    run_plant_map (M := M) hk j B (State.empty, false)
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun y' ⟨hy, hs⟩ => ?_
  have hinv := inv_of_mem_support_run k.1 (T.inv k.2) j none B y' hs
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, id] at hy
  obtain ⟨hw, hi⟩ := hy
  cases he : y'.2.1.tab y'.1.1 with
  | none => simp [mapState, he] at hi
  | some e =>
    simp only [mapState, he, Option.map_some, Option.some.injEq] at hi
    simp only [wins_apply, mapState, he, Option.map_some, hi, entryVal, ite_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hw
    have hns : y'.1.1 ∉ y'.2.1.signed := by simpa using hw.1
    refine ⟨?_, hns, e, he, hi, hw.2⟩
    cases hb : y'.2.2 with
    | false => rfl
    | true =>
      obtain ⟨m, hm, e', he', hej⟩ := hinv.flag hb
      have := hinv.inj m y'.1.1 e' e he' he (by rw [hej, hi])
      subst this
      exact absurd hm hns

/-- The planted run's `goodSet` probability is at most the average over planted
challenges `y` of the probability that the simulated run's signature is a
preimage of `y`. -/
theorem plant_le_sim (pk : T.PK) (sj : T.X → T.X) (j : ℕ)
    (B : OracleAdv (Query M) T.X (Forgery T M)) :
    (OracleAdv.run (plantOracle pk sj j none) B (State.empty, false)).toOuterMeasure
        (goodSet pk j) ≤
      ∑' y, PMF.uniformFintype T.X y *
        (OracleAdv.run (plantOracle pk id j (some y)) B (State.empty, false)).toOuterMeasure
          {r | T.f pk r.1.2 = y} := by
  rw [← run_plant_eager pk sj j B _ (Nat.zero_le _), PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun y => mul_le_mul_right ?_ _
  have heq : (OracleAdv.run (plantOracle pk sj j (some y)) B (State.empty, false)).toOuterMeasure
      (goodSet pk j) =
      (OracleAdv.run (plantOracle pk id j (some y)) B (State.empty, false)).toOuterMeasure
        (goodSet pk j) := by
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    obtain ⟨a, t', b⟩ := x
    cases b with
    | true => simp [Set.indicator, goodSet]
    | false =>
      simp only [Set.indicator]
      split_ifs
      · exact run_plant_agree pk sj id j (some y) B _ a t'
      · rfl
  rw [heq]
  refine PMF.toOuterMeasure_mono _ fun r ⟨hr, hs⟩ => ?_
  have hinv := inv_of_mem_support_run pk id j (some y) B r hs
  obtain ⟨_, _, e, he, hej, hf⟩ := hr
  change T.f pk r.1.2 = y
  rw [hf, hinv.plant y rfl _ e he hej]

theorem reduction_toOuterMeasure (A : Adversary T M qH qS) (pk : T.PK) (y : T.X) :
    (fdhReduction A pk y).toOuterMeasure {x | T.f pk x = y} =
      ∑' j : Fin (qH + qS + 1), ((qH + qS + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (OracleAdv.run (plantOracle pk id j (some y)) (withVerify (A.run pk))
          (State.empty, false)).toOuterMeasure {r | T.f pk r.1.2 = y} := by
  simp only [fdhReduction, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
    PMF.uniformFintype_apply, Fintype.card_fin]
  rfl

theorem eufcmaAdvantage_eq (A : Adversary T M qH qS) :
    eufcmaAdvantage A = ∑' k, T.keygen k *
      (OracleAdv.run (realOracle k.2) (withVerify (A.run k.1)) State.empty).toOuterMeasure
        {y | wins k.1 y = true} := by
  unfold eufcmaAdvantage schemeAdvantage schemeGame
  rw [prTrue_liftPMF_toOuterMeasure]
  simp only [schemeDist, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  rfl

/-- **EUF-CMA security of FDH in the random-oracle model** (Bellare–Rogaway 1996).
For every adversary with at most `qH` hash queries and `qS` signing queries, the
EUF-CMA advantage is at most `qH + qS + 1` times the one-wayness advantage of
`fdhReduction A`, which runs `A` once. -/
theorem eufcmaAdvantage_le (A : Adversary T M qH qS) :
    eufcmaAdvantage A ≤ ((qH + qS + 1 : ℕ) : ℝ≥0∞) * T.OW_Advantage (fdhReduction A) := by
  set N : ℝ≥0∞ := ((qH + qS + 1 : ℕ) : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by simp [hN]
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [eufcmaAdvantage_eq, TrapdoorPerm.OW_Advantage_eq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : k ∈ T.keygen.support
  swap
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hk]; simp
  set B := withVerify (A.run k.1)
  set S : Fin (qH + qS + 1) → T.X → ℝ≥0∞ := fun j y =>
    (OracleAdv.run (plantOracle k.1 id j (some y)) B (State.empty, false)).toOuterMeasure
      {r | T.f k.1 r.1.2 = y} with hS
  have hW : (OracleAdv.run (realOracle k.2) B State.empty).toOuterMeasure
      {y | wins k.1 y = true} ≤ ∑' j, ∑' y, PMF.uniformFintype T.X y * S j y := by
    calc _ ≤ ∑' j : Fin (qH + qS + 1), (OracleAdv.run (realOracle k.2) B State.empty).toOuterMeasure
            {y | wins k.1 y = true ∧ (y.2.tab y.1.1).map Prod.fst = some (j : ℕ)} := by
          simp only [PMF.toOuterMeasure_apply]
          rw [tsum_comm]
          refine tsum_le_tsum fun y => ?_
          by_cases hw : wins k.1 y = true
          · by_cases hy : y ∈ (OracleAdv.run (realOracle k.2) B State.empty).support
            · obtain ⟨i, hi, hidx⟩ := forgeryIndex_lt hk A y hy hw
              refine le_trans (le_of_eq ?_) (le_tsum _ (⟨i, hi⟩ : Fin (qH + qS + 1)))
              rw [Set.indicator_of_mem (show y ∈ {y | wins k.1 y = true} from hw),
                Set.indicator_of_mem (show y ∈ {y : Forgery T M × State T M | wins k.1 y = true ∧
                  (y.2.tab y.1.1).map Prod.fst = some ((⟨i, hi⟩ : Fin (qH + qS + 1)) : ℕ)} from
                  ⟨hw, hidx⟩)]
            · simp [Set.indicator, (PMF.apply_eq_zero_iff _ _).mpr hy]
          · simp [Set.indicator, hw]
      _ ≤ _ := tsum_le_tsum fun j =>
          (real_le_plant hk j B).trans (plant_le_sim k.1 (T.inv k.2) j B)
  have halg : N * (∑' y, PMF.uniformFintype T.X y *
      (fdhReduction A k.1 y).toOuterMeasure {x | T.f k.1 x = y}) =
      ∑' j, ∑' y, PMF.uniformFintype T.X y * S j y := by
    simp only [reduction_toOuterMeasure, ← hN]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun j => tsum_congr fun y => ?_
    rw [mul_left_comm, ← mul_assoc N, ENNReal.mul_inv_cancel hN0 hNt, one_mul]
  calc T.keygen k * _ ≤ T.keygen k * ∑' j, ∑' y, PMF.uniformFintype T.X y * S j y :=
        by gcongr
    _ = _ := by rw [← halg]; ring

end Bound

end CatCrypt.Crypto.FDHROM

/-! ## Probabilistic full-domain hash -/

namespace CatCrypt.Crypto.PFDHROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FDHROM
open CatCrypt.Crypto.OracleForking (IsQueryBound₂)
open scoped ENNReal

variable {T : TrapdoorPerm} {M Sa : Type} [DecidableEq M] [DecidableEq Sa] [Fintype Sa]
  [Nonempty Sa]

variable (T M Sa) in
/-- A query to the PFDH oracles: `inl (m, r)` asks the random oracle at `(m, r)`,
`inr m` asks for a signature on `m`. -/
abbrev PQuery := (M × Sa) ⊕ M

variable (T Sa) in
/-- An answer: `inl v` for a hash query, `inr (r, σ)` for a signing query. -/
abbrev PAnswer := T.X ⊕ (Sa × T.X)

variable (T M Sa) in
/-- A PFDH forgery `(m, r, σ)`. -/
abbrev PForgery := M × Sa × T.X

/-- The PFDH EUF-CMA oracle with secret key `sk`, over the random-oracle table of
`FDHROM.realOracle` on points `(m, r)`: a hash query returns the value at
`(m, r)`; a signing query on `m` samples a uniform salt `r`, answers
`(r, T.inv sk (H (m, r)))` and logs `(m, r)`. -/
noncomputable def pRealOracle (sk : T.SK) (s : State T (M × Sa)) :
    PQuery M Sa → PMF (PAnswer T Sa × State T (M × Sa))
  | .inl p => (realOracle sk s (.inl p)).map fun x => (.inl x.1, x.2)
  | .inr m => (PMF.uniformFintype Sa).bind fun r =>
      (realOracle sk s (.inr (m, r))).map fun x => (.inr (r, x.1), x.2)

variable (T M Sa) in
/-- A PFDH EUF-CMA adversary in the random-oracle model with at most `qH` hash
queries and `qS` signing queries. -/
structure Adversary (qH qS : ℕ) : Type 1 where
  /-- The adversary on public key `pk`. -/
  run : T.PK → OracleAdv (PQuery M Sa) (PAnswer T Sa) (PForgery T M Sa)
  /-- The query bounds. -/
  isQueryBound : ∀ pk, IsQueryBound₂ (run pk) qH qS

/-- The adversary followed by the challenger's hash query on the forgery point. -/
def pWithVerify : OracleAdv (PQuery M Sa) (PAnswer T Sa) (PForgery T M Sa) →
    OracleAdv (PQuery M Sa) (PAnswer T Sa) (PForgery T M Sa)
  | .ret y => .query (.inl (y.1, y.2.1)) fun _ => .ret y
  | .rand p k => .rand p fun b => pWithVerify (k b)
  | .query d k => .query d fun a => pWithVerify (k a)

/-- The winning condition: no signature on the message was requested and
`T.f pk σ` is the random-oracle value at `(m, r)`. -/
def pWins (pk : T.PK) (y : PForgery T M Sa × State T (M × Sa)) : Bool :=
  !((y.2.signed.map Prod.fst).contains y.1.1) &&
    match y.2.tab (y.1.1, y.1.2.1) with
    | some e => decide (T.f pk y.1.2.2 = e.2)
    | none => false

/-- The PFDH EUF-CMA game in the random-oracle model. -/
noncomputable def eufcmaGame {qH qS : ℕ} (A : Adversary T M Sa qH qS) : SPComp Bool :=
  liftPMF (T.keygen.bind fun k =>
    (OracleAdv.run (pRealOracle k.2) (pWithVerify (A.run k.1)) State.empty).map (pWins k.1))

/-- The PFDH EUF-CMA advantage in the random-oracle model. -/
noncomputable def eufcmaAdvantage {qH qS : ℕ} (A : Adversary T M Sa qH qS) : ℝ≥0∞ :=
  prTrue (eufcmaGame A) Heap.empty

/-- A PFDH adversary as an FDH adversary on messages `M × Sa`: a signing query on
`m` becomes a uniform salt `r` followed by a signing query on `(m, r)`, and the
output is mapped by `g`. -/
noncomputable def toFDH {α β : Type} (g : α → β) :
    OracleAdv (PQuery M Sa) (PAnswer T Sa) α → OracleAdv (Query (M × Sa)) T.X β
  | .ret a => .ret (g a)
  | .rand p k => .rand p fun b => toFDH g (k b)
  | .query (.inl p) k => .query (.inl p) fun v => toFDH g (k (.inl v))
  | .query (.inr m) k => .rand (PMF.uniformFintype Sa) fun r =>
      .query (.inr (m, r)) fun σ => toFDH g (k (.inr (r, σ)))

/-- The forgery `(m, r, σ)` as the FDH forgery `((m, r), σ)`. -/
def forgeryToFDH (y : PForgery T M Sa) : Forgery T (M × Sa) := ((y.1, y.2.1), y.2.2)

omit [DecidableEq M] [DecidableEq Sa] in
theorem isQueryBound₂_toFDH {α β : Type} (g : α → β)
    (A : OracleAdv (PQuery M Sa) (PAnswer T Sa) α) (h q : ℕ) (hA : IsQueryBound₂ A h q) :
    IsQueryBound₂ (toFDH g A) h q := by
  induction A generalizing h q with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b h q (hA b)
  | query d k ih =>
    cases d with
    | inl p =>
      cases h with
      | zero => exact hA.elim
      | succ h => exact fun v => ih _ h q (hA _)
    | inr m =>
      cases q with
      | zero => exact hA.elim
      | succ q => exact fun r σ => ih _ h q (hA _)

omit [DecidableEq M] [DecidableEq Sa] in
theorem toFDH_pWithVerify (A : OracleAdv (PQuery M Sa) (PAnswer T Sa) (PForgery T M Sa)) :
    toFDH forgeryToFDH (pWithVerify A) = withVerify (toFDH forgeryToFDH A) := by
  induction A with
  | ret y => rfl
  | rand p k ih => simp only [pWithVerify, toFDH, withVerify, ih]
  | query d k ih =>
    cases d with
    | inl p => simp only [pWithVerify, toFDH, withVerify, ih]
    | inr m => simp only [pWithVerify, toFDH, withVerify, ih]

theorem run_toFDH (sk : T.SK) {α β : Type} (g : α → β)
    (A : OracleAdv (PQuery M Sa) (PAnswer T Sa) α) (s : State T (M × Sa)) :
    OracleAdv.run (realOracle sk) (toFDH g A) s =
      (OracleAdv.run (pRealOracle sk) A s).map (Prod.map g id) := by
  induction A generalizing s with
  | ret a => simp [toFDH, PMF.pure_map]
  | rand p k ih => simp only [toFDH, OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k ih =>
    cases d with
    | inl p =>
      simp only [toFDH, OracleAdv.run_query, pRealOracle, PMF.map_bind, PMF.bind_map, ih]
      rfl
    | inr m =>
      simp only [toFDH, OracleAdv.run_query, OracleAdv.run_rand, pRealOracle, PMF.map_bind,
        PMF.bind_bind, PMF.bind_map, ih]
      rfl

/-- The FDH adversary on messages `M × Sa` built from a PFDH adversary. -/
noncomputable def toFDHAdversary {qH qS : ℕ} (A : Adversary T M Sa qH qS) :
    FDHROM.Adversary T (M × Sa) qH qS where
  run pk := toFDH forgeryToFDH (A.run pk)
  isQueryBound pk := isQueryBound₂_toFDH _ _ qH qS (A.isQueryBound pk)

/-- **The reduction from PFDH forgery to inverting `T`**: the FDH reduction
`fdhReduction` applied to `toFDHAdversary A`. It runs `A` once, answering a
signing query on `m` by a uniform salt `r` and the simulated FDH signature on
`(m, r)`. -/
noncomputable def pfdhReduction {qH qS : ℕ} (A : Adversary T M Sa qH qS) : T.Inverter :=
  fdhReduction (toFDHAdversary A)

omit [Fintype Sa] [Nonempty Sa] in
theorem pWins_le (pk : T.PK) (y : PForgery T M Sa × State T (M × Sa)) (h : pWins pk y = true) :
    wins pk (Prod.map forgeryToFDH id y) = true := by
  obtain ⟨⟨m, r, σ⟩, s⟩ := y
  simp only [pWins, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [wins_apply, Prod.map, forgeryToFDH, id, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, h.2⟩
  have h1 : m ∉ s.signed.map Prod.fst := by simpa using h.1
  have h2 : (m, r) ∉ s.signed := fun hm => h1 (List.mem_map.mpr ⟨(m, r), hm, rfl⟩)
  simpa using h2

/-- The PFDH EUF-CMA advantage is at most the FDH EUF-CMA advantage of
`toFDHAdversary A`. -/
theorem eufcmaAdvantage_le_fdh {qH qS : ℕ} (A : Adversary T M Sa qH qS) :
    eufcmaAdvantage A ≤ FDHROM.eufcmaAdvantage (toFDHAdversary A) := by
  rw [FDHROM.eufcmaAdvantage_eq]
  unfold eufcmaAdvantage eufcmaGame
  rw [prTrue_liftPMF_toOuterMeasure]
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine tsum_le_tsum fun k => mul_le_mul_right ?_ _
  simp only [toFDHAdversary, ← toFDH_pWithVerify, run_toFDH, PMF.toOuterMeasure_map_apply]
  exact PMF.toOuterMeasure_mono _ fun y ⟨hy, _⟩ => pWins_le k.1 y hy

/-- **EUF-CMA security of probabilistic FDH in the random-oracle model.** For
every adversary with at most `qH` hash queries and `qS` signing queries, the
EUF-CMA advantage is at most `qH + qS + 1` times the one-wayness advantage of
`pfdhReduction A`, which runs `A` once. -/
theorem eufcmaAdvantage_le {qH qS : ℕ} (A : Adversary T M Sa qH qS) :
    eufcmaAdvantage A ≤ ((qH + qS + 1 : ℕ) : ℝ≥0∞) * T.OW_Advantage (pfdhReduction A) :=
  (eufcmaAdvantage_le_fdh A).trans (FDHROM.eufcmaAdvantage_le _)

end CatCrypt.Crypto.PFDHROM
