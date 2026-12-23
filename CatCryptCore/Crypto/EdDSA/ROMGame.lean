/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Schnorr.ROMReduction
public import CatCryptCore.ForMathlib.TsumExchange

/-!
# EUF-CMA security of EdDSA in the random-oracle model

The EUF-CMA game for EdDSA (RFC 8032) over a `GroupParam`, with both hash
functions modelled as random oracles. The secret key is a pair `(a, h)` of a
uniform scalar `a` and a uniform prefix `h : P`; the public key is `g^a`. Signing
`m` uses the nonce `r = H₁(h, m)`, the commitment `R = g^r`, the challenge
`e = H₂(R, pk, m)` and the response `S = r + e·a`. The adversary asks `H₁` at
arbitrary points `inl (p, m)`, `H₂` at arbitrary points `inr (inl (R, (pk', m)))`,
and for signatures `inr (inr m)`; it makes at most `q₁`, `q₂` and `qS` such
queries on every path (`IsQueryBound₃`).

## Model

* `H₁` is modelled on pairs `(p, m)`: `h ‖ m` with a prefix of fixed length is an
  injective encoding. The prefix and the scalar are independent and uniform, which
  models the two halves of the expanded secret key as independent.
* The group has prime order and verification is `g^S = R · pk^e`; the cofactored
  equation of RFC 8032 coincides with it on the prime-order subgroup.
* The challenger keeps the `H₁` entries created by `H₁` queries (`h1`), the `H₂`
  entries created by `H₂` queries (`hash`) and by signing (`prog`), and the
  signing log `log` of messages with their nonces and signatures. `H₁` values at
  the secret prefix created by signing are read from the log.
* A repeated signing query returns the logged signature, which is the signature
  the deterministic signer computes again from the recorded oracle values.
* Oracle values are drawn uniformly on every signing query and ignored when the
  point is already defined, which is a lazy sampling of the same random oracle.

The forgery `(m, (R, S))` wins when `m` is not in the log and `g^S = R · pk^e` for
`e = H₂(R, pk, m)`, which the challenger queries at the end.

## Nonce hop

`nonceOracle` answers signing queries with a fresh uniform nonce for each message
not yet signed and answers `H₁` independently of the key. The two oracles carry a
flag that is set exactly when the adversary queries `H₁` at the secret prefix, and
they agree on every transition that leaves the flag cleared. Since the transitions
of `nonceOracle` do not depend on the prefix apart from the flag, the flag is set
with probability at most `q₁/|P|` over the prefix.

## Hop to Schnorr

The game with fresh nonces is the Schnorr random-oracle game of
`SchnorrROM` over messages `gp.G × M`, with the public key bound into the hash
input. The wrapper `wrap` answers `H₁` itself, forwards `H₂` queries as Schnorr
hash queries, answers repeated signing queries from its own log and forwards the
others as Schnorr signing queries on `(pk, m)`. The run with fresh nonces and the
Schnorr run of the wrapper have the same distribution of forgery and tables
(`run_nonce_map_eq_wrap`).

## Main definitions

* `IsQueryBound₃` — query bounds for three kinds of queries
* `Adversary gp M P q₁ q₂ qS` — EUF-CMA adversaries
* `realOracle`, `nonceOracle` — the EdDSA oracles and the oracles with fresh nonces
* `eufcmaAdvantage`, `nonceAdvantage` — the advantages in the two games
* `wrap`, `schnorrAdversary` — the Schnorr adversary built from an EdDSA adversary

## Main results

* `run_real_wins_le` — winning in the EdDSA run is at most winning in the run with
  fresh nonces plus the probability of the flag
* `tsum_run_nonce_flag_le` — averaged over the prefix, the flag is set with
  probability at most `q₁/|P|`
* `eufcmaAdvantage_le_nonceAdvantage` —
  `eufcmaAdvantage A ≤ nonceAdvantage A + q₁/|P|`
* `nonceAdvantage_eq` — `nonceAdvantage A = SchnorrROM.eufcmaAdvantage (schnorrAdversary A)`
* `eddsa_rom_eufcma` — for every adversary,
  `ε'·(ε'/(q₂ + 1) − 1/|Scalar|) ≤ DL_Advantage (dlReduction (schnorrAdversary A))`
  with `ε' = eufcmaAdvantage A − q₁/|P| − qS·(q₂ + 1 + qS)/|Scalar|`

## References

* D. J. Bernstein, N. Duif, T. Lange, P. Schwabe, B.-Y. Yang, *High-speed
  high-security signatures*, J. Cryptographic Engineering 2(2), 2012.
* RFC 8032, *Edwards-Curve Digital Signature Algorithm (EdDSA)*.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.EdDSAROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Examples.Schnorr
open CatCrypt.Crypto.OracleForking CatCrypt.Crypto.SchnorrForking
open scoped ENNReal

/-! ## Query bounds for three kinds of queries -/

/-- `IsQueryBound₃ A q₁ q₂ q₃`: every path of `A` asks at most `q₁` queries in
`D₁`, `q₂` in `D₂` and `q₃` in `D₃`. -/
def IsQueryBound₃ {D₁ D₂ D₃ R α : Type} : OracleAdv (D₁ ⊕ (D₂ ⊕ D₃)) R α → ℕ → ℕ → ℕ → Prop
  | .ret _, _, _, _ => True
  | .rand _ k, q₁, q₂, q₃ => ∀ b, IsQueryBound₃ (k b) q₁ q₂ q₃
  | .query (.inl _) _, 0, _, _ => False
  | .query (.inl _) k, q₁ + 1, q₂, q₃ => ∀ r, IsQueryBound₃ (k r) q₁ q₂ q₃
  | .query (.inr (.inl _)) _, _, 0, _ => False
  | .query (.inr (.inl _)) k, q₁, q₂ + 1, q₃ => ∀ r, IsQueryBound₃ (k r) q₁ q₂ q₃
  | .query (.inr (.inr _)) _, _, _, 0 => False
  | .query (.inr (.inr _)) k, q₁, q₂, q₃ + 1 => ∀ r, IsQueryBound₃ (k r) q₁ q₂ q₃

variable (gp : GroupParam) (M P : Type) [DecidableEq M] [DecidableEq P]

/-! ## Oracle state -/

/-- A query: `inl (p, m)` asks `H₁`, `inr (inl (R, (pk, m)))` asks `H₂`, and
`inr (inr m)` asks for a signature on `m`. -/
abbrev Query := (P × M) ⊕ ((gp.G × (gp.G × M)) ⊕ M)

/-- The challenger's tables. -/
structure Tables where
  /-- `H₁` entries created by `H₁` queries, oldest first. -/
  h1 : List ((P × M) × gp.Scalar)
  /-- `H₂` entries created by `H₂` queries, oldest first. -/
  hash : List ((gp.G × (gp.G × M)) × gp.Scalar)
  /-- `H₂` entries created by signing queries, oldest first. -/
  prog : List ((gp.G × (gp.G × M)) × gp.Scalar)
  /-- Signed messages with their nonces and signatures, oldest first. -/
  log : List (M × gp.Scalar × (gp.G × gp.Scalar))

variable {gp M P}

/-- The empty tables. -/
def Tables.empty : Tables gp M P := ⟨[], [], [], []⟩

/-- The value of the first `H₁` entry at `k`. -/
def lookupH1 (l : List ((P × M) × gp.Scalar)) (k : P × M) : Option gp.Scalar :=
  (l.find? fun p => decide (p.1 = k)).map Prod.snd

/-- The nonce and signature of the first log entry for `m`. -/
def lookupLog (l : List (M × gp.Scalar × (gp.G × gp.Scalar))) (m : M) :
    Option (gp.Scalar × (gp.G × gp.Scalar)) :=
  (l.find? fun p => decide (p.1 = m)).map Prod.snd

/-- The `H₂` value at `k`, if defined. -/
def Tables.lookup₂ (t : Tables gp M P) (k : gp.G × (gp.G × M)) : Option gp.Scalar :=
  (SchnorrROM.lookupIn t.prog k).or (SchnorrROM.lookupIn t.hash k)

/-! ## Oracles -/

/-- An `H₁` query: the recorded value, or a fresh uniform value recorded in `h1`. -/
noncomputable def h1Out (t : Tables gp M P) (k : P × M) :
    PMF (SchnorrROM.Answer gp × Tables gp M P) :=
  match lookupH1 t.h1 k with
  | some r => PMF.pure (.inl r, t)
  | none => (PMF.uniformFintype gp.Scalar).map fun r =>
      (.inl r, { t with h1 := t.h1 ++ [(k, r)] })

/-- An `H₂` query: the recorded value, or a fresh uniform value recorded in `hash`. -/
noncomputable def h2Out (t : Tables gp M P) (k : gp.G × (gp.G × M)) :
    PMF (SchnorrROM.Answer gp × Tables gp M P) :=
  match t.lookup₂ k with
  | some e => PMF.pure (.inl e, t)
  | none => (PMF.uniformFintype gp.Scalar).map fun e =>
      (.inl e, { t with hash := t.hash ++ [(k, e)] })

/-- Signing `m` with secret scalar `a` and nonce `r`, from the drawn oracle value
`e`: commitment `g^r`, challenge `H₂(g^r, g^a, m)` (the recorded value, or `e`
recorded in `prog`), response `r + e·a`; the message, nonce and signature are
logged. -/
def signWith (a : gp.Scalar) (t : Tables gp M P) (m : M) (r e : gp.Scalar) :
    SchnorrROM.Answer gp × Tables gp M P :=
  match t.lookup₂ (gp.exp r, (gp.exp a, m)) with
  | some e' => (.inr (gp.exp r, gp.scalarAdd r (gp.scalarMul e' a)),
      { t with log := t.log ++ [(m, r, (gp.exp r, gp.scalarAdd r (gp.scalarMul e' a)))] })
  | none => (.inr (gp.exp r, gp.scalarAdd r (gp.scalarMul e a)),
      { t with prog := t.prog ++ [((gp.exp r, (gp.exp a, m)), e)],
               log := t.log ++ [(m, r, (gp.exp r, gp.scalarAdd r (gp.scalarMul e a)))] })

/-- The transitions with fresh nonces, without the flag: `H₁` and `H₂` are lazily
sampled, and a signing query returns the logged signature or signs with a fresh
uniform nonce. -/
noncomputable def nonceBase (a : gp.Scalar) (t : Tables gp M P) :
    Query gp M P → PMF (SchnorrROM.Answer gp × Tables gp M P)
  | .inl k => h1Out t k
  | .inr (.inl k) => h2Out t k
  | .inr (.inr m) =>
    match lookupLog t.log m with
    | some (_, σ) => PMF.pure (.inr σ, t)
    | none => SchnorrROM.sample₂ (signWith a t m)

/-- The query is an `H₁` query at prefix `h`. -/
def hitPrefix (h : P) : Query gp M P → Bool
  | .inl (p, _) => decide (p = h)
  | .inr _ => false

/-- The oracles with fresh nonces: `nonceBase`, with the flag set by `H₁` queries
at the prefix `h`. -/
noncomputable def nonceOracle (a : gp.Scalar) (h : P) (s : Tables gp M P × Bool)
    (d : Query gp M P) : PMF (SchnorrROM.Answer gp × (Tables gp M P × Bool)) :=
  (nonceBase a s.1 d).map fun x => (x.1, (x.2, s.2 || hitPrefix h d))

/-- An `H₁` query at the secret prefix: the nonce logged for the message, or the
`H₁` query answer `h1Out`. -/
noncomputable def h1AtKey (t : Tables gp M P) (k : P × M) :
    PMF (SchnorrROM.Answer gp × Tables gp M P) :=
  match lookupLog t.log k.2 with
  | some (r, _) => PMF.pure (.inl r, t)
  | none => h1Out t k

/-- The EdDSA oracles with secret key `(a, h)`. An `H₁` query at the prefix `h`
returns the nonce logged for its message, if any, and sets the flag. A signing
query on a message not in the log uses the nonce `H₁(h, m)`: the recorded value,
setting the flag, or a fresh uniform value, which is logged. -/
noncomputable def realOracle (a : gp.Scalar) (h : P) (s : Tables gp M P × Bool) :
    Query gp M P → PMF (SchnorrROM.Answer gp × (Tables gp M P × Bool))
  | .inl (p, m) =>
    if p = h then (h1AtKey s.1 (p, m)).map fun x => (x.1, (x.2, true))
    else (h1Out s.1 (p, m)).map fun x => (x.1, (x.2, s.2))
  | .inr (.inl k) => (h2Out s.1 k).map fun x => (x.1, (x.2, s.2))
  | .inr (.inr m) =>
    match lookupLog s.1.log m with
    | some (_, σ) => PMF.pure (.inr σ, s)
    | none =>
      match lookupH1 s.1.h1 (h, m) with
      | some r => ((PMF.uniformFintype gp.Scalar).map (signWith a s.1 m r)).map
          fun x => (x.1, (x.2, true))
      | none => (SchnorrROM.sample₂ (signWith a s.1 m)).map fun x => (x.1, (x.2, s.2))

/-! ## Adversaries and games -/

variable (gp M P) in
/-- An EUF-CMA adversary against EdDSA in the random-oracle model: on the public
key, an adaptive oracle adversary outputting a forgery with at most `q₁` queries
to `H₁`, `q₂` queries to `H₂` and `qS` signing queries. -/
structure Adversary (q₁ q₂ qS : ℕ) : Type 1 where
  /-- The adversary on public key `pk`. -/
  run : gp.G → OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M)
  /-- The query bounds. -/
  isQueryBound : ∀ pk, IsQueryBound₃ (run pk) q₁ q₂ qS

/-- The adversary followed by the challenger's `H₂` query on the forgery point. -/
def withVerify (pk : gp.G) :
    OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M) →
      OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M)
  | .ret (m, R, S) => .query (.inr (.inl (R, (pk, m)))) fun _ => .ret (m, R, S)
  | .rand p k => .rand p fun b => withVerify pk (k b)
  | .query d k => .query d fun r => withVerify pk (k r)

/-- The winning condition: the message is not in the signing log and
`g^S = R · pk^e` for `e = H₂(R, pk, m)`. -/
def wins (pk : gp.G) (y : SchnorrROM.Forgery gp M × (Tables gp M P × Bool)) : Bool :=
  !((y.2.1.log.map Prod.fst).contains y.1.1) &&
    match y.2.1.lookup₂ (y.1.2.1, (pk, y.1.1)) with
    | some e => schnorrVerifyROM gp pk y.1.2.1 e y.1.2.2
    | none => false

variable [Fintype P] [Nonempty P]

/-- The distribution of the EUF-CMA experiment against the oracle family `O`
indexed by the secret key `(a, h)`. -/
noncomputable def gameDist (O : gp.Scalar → P → Tables gp M P × Bool → Query gp M P →
    PMF (SchnorrROM.Answer gp × (Tables gp M P × Bool))) {q₁ q₂ qS : ℕ}
    (A : Adversary gp M P q₁ q₂ qS) : PMF Bool :=
  (PMF.uniformFintype gp.Scalar).bind fun a => (PMF.uniformFintype P).bind fun h =>
    (OracleAdv.run (O a h) (withVerify (gp.exp a) (A.run (gp.exp a)))
      (Tables.empty, false)).map (wins (gp.exp a))

/-- The EUF-CMA game for EdDSA in the random-oracle model. -/
noncomputable def eufcmaGame {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) : SPComp Bool :=
  liftPMF (gameDist realOracle A)

/-- The EUF-CMA advantage against EdDSA in the random-oracle model. -/
noncomputable def eufcmaAdvantage {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) : ℝ≥0∞ :=
  prTrue (eufcmaGame A) Heap.empty

/-- The EUF-CMA game with fresh nonces. -/
noncomputable def nonceGame {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) : SPComp Bool :=
  liftPMF (gameDist nonceOracle A)

/-- The advantage in the game with fresh nonces. -/
noncomputable def nonceAdvantage {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) : ℝ≥0∞ :=
  prTrue (nonceGame A) Heap.empty

/-! ## Identical until the flag is set -/

section Hop

variable {α : Type}

omit [DecidableEq M] [DecidableEq P] [Fintype P] [Nonempty P] in
/-- **Identical until bad, under an invariant.** Two oracles on flagged states
whose flags are sticky, which agree on every transition from an unflagged state
satisfying `Inv` into an unflagged state, and whose second oracle preserves `Inv`
on those transitions, give runs from such a state that agree on every unflagged
outcome. -/
theorem run_apply_flag_false_eq_of_inv {D R σ : Type}
    (O₁ O₂ : σ × Bool → D → PMF (R × (σ × Bool))) (Inv : σ → Prop)
    (h₁ : ∀ t d r t', O₁ (t, true) d (r, (t', false)) = 0)
    (h₂ : ∀ t d r t', O₂ (t, true) d (r, (t', false)) = 0)
    (hagree : ∀ t d r t', Inv t →
      O₁ (t, false) d (r, (t', false)) = O₂ (t, false) d (r, (t', false)))
    (hinv : ∀ t d r t', Inv t → O₂ (t, false) d (r, (t', false)) ≠ 0 → Inv t')
    (A : OracleAdv D R α) (t : σ) (ht : Inv t) (a : α) (t' : σ) :
    OracleAdv.run O₁ A (t, false) (a, (t', false)) =
      OracleAdv.run O₂ A (t, false) (a, (t', false)) := by
  induction A generalizing t with
  | ret b => rfl
  | rand p k ih => simp only [OracleAdv.run_rand, PMF.bind_apply, ih _ t ht]
  | query d k ih =>
    simp only [OracleAdv.run_query, PMF.bind_apply]
    refine tsum_congr fun x => ?_
    obtain ⟨r, t₁, b₁⟩ := x
    cases b₁ with
    | false =>
      rw [hagree t d r t₁ ht]
      by_cases h0 : O₂ (t, false) d (r, (t₁, false)) = 0
      · simp [h0]
      · rw [ih r t₁ (hinv t d r t₁ ht h0)]
    | true =>
      simp only [OracleAdv.run_flag_apply_false_of_true O₁ h₁,
        OracleAdv.run_flag_apply_false_of_true O₂ h₂, mul_zero]

omit [Fintype P] [Nonempty P] in
theorem nonceOracle_apply_true (a : gp.Scalar) (h : P) (t : Tables gp M P) (d : Query gp M P)
    (r : SchnorrROM.Answer gp) (t' : Tables gp M P) :
    nonceOracle a h (t, true) d (r, (t', false)) = 0 := by
  simp [nonceOracle, PMF.map_apply]

omit [Fintype P] [Nonempty P] in
theorem realOracle_apply_true (a : gp.Scalar) (h : P) (t : Tables gp M P) (d : Query gp M P)
    (r : SchnorrROM.Answer gp) (t' : Tables gp M P) :
    realOracle a h (t, true) d (r, (t', false)) = 0 := by
  rcases d with ⟨p, m⟩ | k | m
  · by_cases hp : p = h <;> simp [realOracle, hp, PMF.map_apply]
  · simp [realOracle, PMF.map_apply]
  · simp only [realOracle]
    cases lookupLog t.log m with
    | some v => simp [PMF.pure_apply]
    | none =>
      cases lookupH1 t.h1 (h, m) with
      | some v => simp [PMF.map_apply]
      | none => simp [PMF.map_apply]

/-- No `H₁` entry created by an `H₁` query has prefix `h`. -/
def NoPrefix (h : P) (t : Tables gp M P) : Prop := ∀ m, lookupH1 t.h1 (h, m) = none

omit [Fintype P] [Nonempty P] in
theorem realOracle_apply_false_eq (a : gp.Scalar) (h : P) (t : Tables gp M P)
    (d : Query gp M P) (r : SchnorrROM.Answer gp) (t' : Tables gp M P) (ht : NoPrefix h t) :
    realOracle a h (t, false) d (r, (t', false)) = nonceOracle a h (t, false) d (r, (t', false)) := by
  rcases d with ⟨p, m⟩ | k | m
  · by_cases hp : p = h
    · subst hp
      simp [realOracle, nonceOracle, hitPrefix, PMF.map_apply]
    · simp [realOracle, nonceOracle, nonceBase, hitPrefix, hp]
  · rfl
  · simp only [realOracle, nonceOracle, nonceBase, ht m]
    cases lookupLog t.log m with
    | some v => simp [PMF.pure_map, hitPrefix]
    | none => rfl

omit [DecidableEq P] [Fintype P] [Nonempty P] in
theorem signWith_h1 (a : gp.Scalar) (t : Tables gp M P) (m : M) (r e : gp.Scalar) :
    (signWith a t m r e).2.h1 = t.h1 := by
  unfold signWith
  split <;> rfl

omit [Fintype P] [Nonempty P] in
/-- A transition with fresh nonces keeps the `H₁` entries or, on an `H₁` query at
`k`, appends one entry at `k`. -/
theorem nonceBase_h1 (a : gp.Scalar) (t : Tables gp M P) (d : Query gp M P)
    (x : SchnorrROM.Answer gp × Tables gp M P) (hx : x ∈ (nonceBase a t d).support) :
    x.2.h1 = t.h1 ∨ ∃ k r, d = .inl k ∧ x.2.h1 = t.h1 ++ [(k, r)] := by
  rcases d with k | k | m
  · simp only [nonceBase, h1Out] at hx
    cases hl : lookupH1 t.h1 k with
    | some v =>
      simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact Or.inl rfl
    | none =>
      simp only [hl, PMF.support_map, Set.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact Or.inr ⟨k, r, rfl, rfl⟩
  · simp only [nonceBase, h2Out] at hx
    cases hl : t.lookup₂ k with
    | some v =>
      simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact Or.inl rfl
    | none =>
      simp only [hl, PMF.support_map, Set.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact Or.inl rfl
  · simp only [nonceBase] at hx
    cases hl : lookupLog t.log m with
    | some v =>
      simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact Or.inl rfl
    | none =>
      simp only [hl, SchnorrROM.sample₂, PMF.mem_support_bind_iff, PMF.support_map,
        Set.mem_image] at hx
      obtain ⟨r, _, e, _, rfl⟩ := hx
      exact Or.inl (signWith_h1 a t m r e)

omit [Fintype P] [Nonempty P] in
/-- Transitions with fresh nonces into an unflagged state keep `NoPrefix h`. -/
theorem nonceOracle_noPrefix (a : gp.Scalar) (h : P) (t : Tables gp M P) (d : Query gp M P)
    (r : SchnorrROM.Answer gp) (t' : Tables gp M P) (ht : NoPrefix h t)
    (h0 : nonceOracle a h (t, false) d (r, (t', false)) ≠ 0) : NoPrefix h t' := by
  have hmem := (PMF.mem_support_iff _ _).mpr h0
  simp only [nonceOracle, PMF.support_map, Set.mem_image] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  simp only [Prod.mk.injEq, Bool.false_or] at hxe
  obtain ⟨_, rfl, hhit⟩ := hxe
  intro m
  rcases nonceBase_h1 a t d x hx with he | ⟨k, v, rfl, he⟩
  · simp only [lookupH1, he]
    exact ht m
  · have hk : k.1 ≠ h := by simpa [hitPrefix] using hhit
    have hm := ht m
    simp only [lookupH1, Option.map_eq_none_iff] at hm
    simp only [lookupH1, he, List.find?_append, hm, Option.none_or, Option.map_eq_none_iff,
      List.find?_singleton]
    simp only [decide_eq_true_eq, ite_eq_right_iff, reduceCtorEq, imp_false]
    rintro rfl
    exact hk rfl

omit [DecidableEq M] [DecidableEq P] [Fintype P] [Nonempty P] in
theorem toOuterMeasure_flag_add {β σ : Type} (p : PMF (β × (σ × Bool))) :
    p.toOuterMeasure {y | y.2.2 = true} + p.toOuterMeasure {y | y.2.2 = false} = 1 := by
  simp only [PMF.toOuterMeasure_apply]
  rw [← ENNReal.tsum_add, ← p.tsum_coe]
  refine tsum_congr fun y => ?_
  obtain ⟨b, t, fl⟩ := y
  cases fl <;> simp

omit [Fintype P] [Nonempty P] in
/-- From an unflagged state without `H₁` entries at prefix `h`, winning in the
EdDSA run has probability at most winning in the run with fresh nonces plus the
probability that the latter sets the flag. -/
theorem run_real_wins_le (a : gp.Scalar) (h : P) (pk : gp.G)
    (A : OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M))
    (t : Tables gp M P) (ht : NoPrefix h t) :
    (OracleAdv.run (realOracle a h) A (t, false)).toOuterMeasure {y | wins pk y = true} ≤
      (OracleAdv.run (nonceOracle a h) A (t, false)).toOuterMeasure {y | wins pk y = true} +
      (OracleAdv.run (nonceOracle a h) A (t, false)).toOuterMeasure {y | y.2.2 = true} := by
  set p₀ := OracleAdv.run (realOracle a h) A (t, false)
  set p₁ := OracleAdv.run (nonceOracle a h) A (t, false)
  have heq : ∀ (f : SchnorrROM.Forgery gp M) t', p₀ (f, (t', false)) = p₁ (f, (t', false)) :=
    fun f t' => run_apply_flag_false_eq_of_inv _ _ (NoPrefix h) (realOracle_apply_true a h)
      (nonceOracle_apply_true a h) (fun t d r t' ht => realOracle_apply_false_eq a h t d r t' ht)
      (fun t d r t' ht h0 => nonceOracle_noPrefix a h t d r t' ht h0) A t ht f t'
  have hnf : p₀.toOuterMeasure {y | y.2.2 = false} = p₁.toOuterMeasure {y | y.2.2 = false} := by
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    obtain ⟨f, t', fl⟩ := y
    cases fl <;> simp [heq]
  have hflag : p₀.toOuterMeasure {y | y.2.2 = true} = p₁.toOuterMeasure {y | y.2.2 = true} := by
    have h₀ := toOuterMeasure_flag_add p₀
    have h₁ := toOuterMeasure_flag_add p₁
    rw [hnf] at h₀
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top
      (toOuterMeasure_le_one _ _))).mp (h₀.trans h₁.symm)
  rw [← hflag]
  simp only [PMF.toOuterMeasure_apply]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  obtain ⟨f, t', fl⟩ := y
  cases fl with
  | false =>
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Bool.false_eq_true, ite_false, add_zero]
    split_ifs
    · exact le_of_eq (heq f t')
    · exact le_rfl
  | true =>
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_true]
    split_ifs
    · exact le_add_left le_rfl
    · simp

end Hop

/-! ## The flag is set with small probability -/

section Guess

variable {α : Type}

/-- **Guessing the prefix.** From an unflagged state, a run with fresh nonces
asking at most `q₁` queries to `H₁` sets the flag with probability at most
`q₁/|P|`, averaged over the prefix. -/
theorem tsum_run_nonce_flag_le (a : gp.Scalar)
    (A : OracleAdv (Query gp M P) (SchnorrROM.Answer gp) α) (q₁ q₂ q₃ : ℕ)
    (hA : IsQueryBound₃ A q₁ q₂ q₃) (t : Tables gp M P) :
    ∑' h, PMF.uniformFintype P h *
      (OracleAdv.run (nonceOracle a h) A (t, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (q₁ : ℝ≥0∞) / Fintype.card P := by
  set N : ℝ≥0∞ := (Fintype.card P : ℝ≥0∞)
  induction A generalizing q₁ q₂ q₃ t with
  | ret b => simp [PMF.toOuterMeasure_pure_apply]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    rw [ENNReal.tsum_mul_tsum_mul_comm]
    calc _ ≤ ∑' b, p b * ((q₁ : ℝ≥0∞) / N) :=
          ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b q₁ q₂ q₃ (hA b) t) _
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    simp only [OracleAdv.run_query, nonceOracle, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
      Function.comp_apply, Bool.false_or]
    rcases d with ⟨p, m⟩ | k₂ | m
    · cases q₁ with
      | zero => exact hA.elim
      | succ q =>
      have hk : ∀ r, IsQueryBound₃ (k r) q q₂ q₃ := hA
      calc _ ≤ ∑' h, PMF.uniformFintype P h * ((if p = h then 1 else 0) +
            ∑' x, nonceBase a t (.inl (p, m)) x *
              (OracleAdv.run (nonceOracle a h) (k x.1) (x.2, false)).toOuterMeasure
                {y | y.2.2 = true}) := by
            refine ENNReal.tsum_le_tsum fun h => mul_le_mul_right ?_ _
            by_cases hp : p = h
            · subst hp
              simp only [hitPrefix, decide_true, ite_true]
              calc _ ≤ ∑' x, nonceBase a t (.inl (p, m)) x * 1 :=
                    ENNReal.tsum_le_tsum fun x => mul_le_mul_right (toOuterMeasure_le_one _ _) _
                _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                _ ≤ _ := le_self_add
            · simp only [hitPrefix, hp, decide_false, ite_false, zero_add, le_refl]
        _ = N⁻¹ + ∑' x, nonceBase a t (.inl (p, m)) x * ∑' h, PMF.uniformFintype P h *
              (OracleAdv.run (nonceOracle a h) (k x.1) (x.2, false)).toOuterMeasure
                {y | y.2.2 = true} := by
            simp only [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_tsum_mul_comm]
            congr 1
            simp [mul_ite, PMF.uniformFintype_apply, N]
        _ ≤ N⁻¹ + ∑' x, nonceBase a t (.inl (p, m)) x * ((q : ℝ≥0∞) / N) := by
            gcongr with x
            exact ih _ q q₂ q₃ (hk _) _
        _ = _ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_succ, ENNReal.add_div,
              add_comm, one_div]
    · cases q₂ with
      | zero => exact hA.elim
      | succ q =>
      have hk : ∀ r, IsQueryBound₃ (k r) q₁ q q₃ := hA
      simp only [hitPrefix]
      rw [ENNReal.tsum_mul_tsum_mul_comm]
      calc _ ≤ ∑' x, nonceBase a t (.inr (.inl k₂)) x * ((q₁ : ℝ≥0∞) / N) :=
            ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih _ q₁ q q₃ (hk _) _) _
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · cases q₃ with
      | zero => exact hA.elim
      | succ q =>
      have hk : ∀ r, IsQueryBound₃ (k r) q₁ q₂ q := hA
      simp only [hitPrefix]
      rw [ENNReal.tsum_mul_tsum_mul_comm]
      calc _ ≤ ∑' x, nonceBase a t (.inr (.inr m)) x * ((q₁ : ℝ≥0∞) / N) :=
            ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih _ q₁ q₂ q (hk _) _) _
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Guess

/-! ## The nonce hop -/

section Game

omit [DecidableEq M] [DecidableEq P] [Fintype P] [Nonempty P] in
theorem isQueryBound₃_withVerify (pk : gp.G)
    (A : OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M))
    (q₁ q₂ q₃ : ℕ) (hA : IsQueryBound₃ A q₁ q₂ q₃) :
    IsQueryBound₃ (withVerify pk A) q₁ (q₂ + 1) q₃ := by
  induction A generalizing q₁ q₂ q₃ with
  | ret y =>
    obtain ⟨m, R, S⟩ := y
    exact fun _ => trivial
  | rand p k ih => exact fun b => ih b q₁ q₂ q₃ (hA b)
  | query d k ih =>
    rcases d with k₁ | k₂ | m
    · cases q₁ with
      | zero => exact hA.elim
      | succ q => exact fun r => ih r q q₂ q₃ (hA r)
    · cases q₂ with
      | zero => exact hA.elim
      | succ q => exact fun r => ih r q₁ q q₃ (hA r)
    · cases q₃ with
      | zero => exact hA.elim
      | succ q => exact fun r => ih r q₁ q₂ q (hA r)

omit [DecidableEq P] in
/-- The advantage in a game built by `gameDist` as an average over secret keys. -/
theorem prTrue_gameDist (O : gp.Scalar → P → Tables gp M P × Bool → Query gp M P →
    PMF (SchnorrROM.Answer gp × (Tables gp M P × Bool))) {q₁ q₂ qS : ℕ}
    (A : Adversary gp M P q₁ q₂ qS) :
    prTrue (liftPMF (gameDist O A)) Heap.empty =
      ∑' a, PMF.uniformFintype gp.Scalar a * ∑' h, PMF.uniformFintype P h *
        (OracleAdv.run (O a h) (withVerify (gp.exp a) (A.run (gp.exp a)))
          (Tables.empty, false)).toOuterMeasure {y | wins (gp.exp a) y = true} := by
  rw [prTrue_liftPMF_toOuterMeasure]
  simp only [gameDist, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  rfl

/-- **Nonce hop.** For every adversary with at most `q₁` queries to `H₁`, the
EUF-CMA advantage against EdDSA is at most the advantage in the game with fresh
nonces plus `q₁/|P|`. -/
theorem eufcmaAdvantage_le_nonceAdvantage {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) :
    eufcmaAdvantage A ≤ nonceAdvantage A + (q₁ : ℝ≥0∞) / Fintype.card P := by
  unfold eufcmaAdvantage nonceAdvantage eufcmaGame nonceGame
  rw [prTrue_gameDist, prTrue_gameDist]
  set B : ℝ≥0∞ := (q₁ : ℝ≥0∞) / Fintype.card P
  calc _ ≤ ∑' a, PMF.uniformFintype gp.Scalar a * (∑' h, PMF.uniformFintype P h *
          (OracleAdv.run (nonceOracle a h) (withVerify (gp.exp a) (A.run (gp.exp a)))
            (Tables.empty, false)).toOuterMeasure {y | wins (gp.exp a) y = true} + B) := by
        refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
        calc _ ≤ ∑' h, PMF.uniformFintype P h *
              ((OracleAdv.run (nonceOracle a h) (withVerify (gp.exp a) (A.run (gp.exp a)))
                (Tables.empty, false)).toOuterMeasure {y | wins (gp.exp a) y = true} +
              (OracleAdv.run (nonceOracle a h) (withVerify (gp.exp a) (A.run (gp.exp a)))
                (Tables.empty, false)).toOuterMeasure {y | y.2.2 = true}) :=
              ENNReal.tsum_le_tsum fun h => mul_le_mul_right
                (run_real_wins_le a h _ _ _ (fun _ => rfl)) _
          _ ≤ _ := by
              simp only [mul_add]
              rw [ENNReal.tsum_add]
              gcongr
              exact tsum_run_nonce_flag_le a _ q₁ (q₂ + 1) qS
                (isQueryBound₃_withVerify _ _ q₁ q₂ qS (A.isQueryBound _)) _
    _ = _ := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Game

/-! ## The reduction to Schnorr signatures -/

section Wrap

omit [Fintype P] [Nonempty P]

/-- The signature of the first entry for `m`. -/
def lookupSig (l : List (M × (gp.G × gp.Scalar))) (m : M) : Option (gp.G × gp.Scalar) :=
  (l.find? fun p => decide (p.1 = m)).map Prod.snd

/-- **The wrapper adversary.** Runs an EdDSA adversary against the Schnorr
random-oracle game over messages `gp.G × M` with public key `pk`. It answers `H₁`
queries itself by lazy sampling into `l₁`, forwards an `H₂` query at
`(R, (pk', m))` as the Schnorr hash query at `(R, (pk', m))`, answers a signing
query on a message in its log `l` with the logged signature, forwards any other
signing query on `m` as the Schnorr signing query on `(pk, m)` and logs the
answer, and maps the forgery `(m, σ)` to `((pk, m), σ)`. It runs the adversary
once, asks at most as many hash and signing queries, and draws one scalar per
fresh `H₁` point. -/
noncomputable def wrap (pk : gp.G) : List ((P × M) × gp.Scalar) → List (M × (gp.G × gp.Scalar)) →
    OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M) →
      OracleAdv (SchnorrROM.Query gp (gp.G × M)) (SchnorrROM.Answer gp)
        (SchnorrROM.Forgery gp (gp.G × M))
  | _, _, .ret (m, σ) => .ret ((pk, m), σ)
  | l₁, l, .rand p k => .rand p fun b => wrap pk l₁ l (k b)
  | l₁, l, .query (.inl key) k =>
    match lookupH1 l₁ key with
    | some r => wrap pk l₁ l (k (.inl r))
    | none => .rand (PMF.uniformFintype gp.Scalar) fun r =>
        wrap pk (l₁ ++ [(key, r)]) l (k (.inl r))
  | l₁, l, .query (.inr (.inl key)) k => .query (.inl key) fun x => wrap pk l₁ l (k x)
  | l₁, l, .query (.inr (.inr m)) k =>
    match lookupSig l m with
    | some σ => wrap pk l₁ l (k (.inr σ))
    | none => .query (.inr (pk, m)) fun x =>
        match x with
        | .inr σ => wrap pk l₁ (l ++ [(m, σ)]) (k (.inr σ))
        | .inl e => wrap pk l₁ l (k (.inl e))

omit [DecidableEq M] in
theorem isQueryBound₂_mono {D₁ D₂ R α : Type} (A : OracleAdv (D₁ ⊕ D₂) R α) (h q h' q' : ℕ)
    (hA : SchnorrROM.IsQueryBound₂ A h q) (hh : h ≤ h') (hq : q ≤ q') :
    SchnorrROM.IsQueryBound₂ A h' q' := by
  induction A generalizing h q h' q' with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b h q h' q' (hA b) hh hq
  | query d k ih =>
    rcases d with d | d
    · cases h with
      | zero => exact hA.elim
      | succ h =>
        obtain ⟨h', rfl⟩ : ∃ n, h' = n + 1 := ⟨h' - 1, by omega⟩
        exact fun r => ih r h q h' q' (hA r) (by omega) hq
    · cases q with
      | zero => exact hA.elim
      | succ q =>
        obtain ⟨q', rfl⟩ : ∃ n, q' = n + 1 := ⟨q' - 1, by omega⟩
        exact fun r => ih r h q h' q' (hA r) hh (by omega)

/-- The wrapper asks at most `q₂` hash queries and `q₃` signing queries. -/
theorem isQueryBound₂_wrap (pk : gp.G) (l₁ : List ((P × M) × gp.Scalar))
    (l : List (M × (gp.G × gp.Scalar)))
    (A : OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M))
    (q₁ q₂ q₃ : ℕ) (hA : IsQueryBound₃ A q₁ q₂ q₃) :
    SchnorrROM.IsQueryBound₂ (wrap pk l₁ l A) q₂ q₃ := by
  induction A generalizing l₁ l q₁ q₂ q₃ with
  | ret y =>
    obtain ⟨m, σ⟩ := y
    trivial
  | rand p k ih => exact fun b => ih b l₁ l q₁ q₂ q₃ (hA b)
  | query d k ih =>
    rcases d with key | key | m
    · cases q₁ with
      | zero => exact hA.elim
      | succ q =>
        cases hl : lookupH1 l₁ key with
        | some r =>
          simp only [wrap, hl]
          exact ih _ l₁ l q q₂ q₃ (hA _)
        | none =>
          simp only [wrap, hl]
          exact fun r => ih _ _ l q q₂ q₃ (hA _)
    · cases q₂ with
      | zero => exact hA.elim
      | succ q => exact fun r => ih r l₁ l q₁ q q₃ (hA r)
    · cases q₃ with
      | zero => exact hA.elim
      | succ q =>
        cases hl : lookupSig l m with
        | some σ =>
          simp only [wrap, hl]
          exact isQueryBound₂_mono _ q₂ q q₂ (q + 1) (ih _ l₁ l q₁ q₂ q (hA _)) le_rfl
            (Nat.le_succ q)
        | none =>
          simp only [wrap, hl]
          intro x
          cases x with
          | inl e => exact ih _ l₁ l q₁ q₂ q (hA _)
          | inr σ => exact ih _ l₁ _ q₁ q₂ q (hA _)

variable (gp M P) in
/-- The Schnorr random-oracle adversary over messages `gp.G × M` built from an
EdDSA adversary by `wrap`. -/
noncomputable def schnorrAdversary {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) :
    SchnorrROM.Adversary gp (gp.G × M) q₂ qS where
  run pk := wrap pk [] [] (A.run pk)
  isQueryBound pk := isQueryBound₂_wrap pk [] [] (A.run pk) q₁ q₂ qS (A.isQueryBound pk)

/-- The Schnorr tables of EdDSA tables under public key `pk`: the `H₂` entries,
and the signed messages paired with `pk`. -/
def Tables.toSchnorr (pk : gp.G) (t : Tables gp M P) : SchnorrROM.Tables gp (gp.G × M) :=
  ⟨t.hash, t.prog, t.log.map fun p => (pk, p.1)⟩

/-- The signing log without nonces. -/
def Tables.sigs (t : Tables gp M P) : List (M × (gp.G × gp.Scalar)) :=
  t.log.map fun p => (p.1, p.2.2)

omit [DecidableEq P] in
theorem lookupSig_sigs (t : Tables gp M P) (m : M) :
    lookupSig t.sigs m = (lookupLog t.log m).map Prod.snd := by
  simp only [lookupSig, lookupLog, Tables.sigs, List.find?_map, Option.map_map]
  rfl

omit [DecidableEq P] in
theorem toSchnorr_lookup (pk : gp.G) (t : Tables gp M P) (k : gp.G × (gp.G × M)) :
    (t.toSchnorr pk).lookup k = t.lookup₂ k := rfl

end Wrap

section Sim

omit [Fintype P] [Nonempty P]

/-- **Simulation.** The run with fresh nonces from tables `t` and the Schnorr run
of the wrapper from the corresponding Schnorr tables give the same distribution of
the forgery and the Schnorr tables. -/
theorem run_nonce_map_eq_wrap (a : gp.Scalar) (h : P) {β : Type}
    (F : SchnorrROM.Forgery gp (gp.G × M) × SchnorrROM.Tables gp (gp.G × M) → β)
    (A : OracleAdv (Query gp M P) (SchnorrROM.Answer gp) (SchnorrROM.Forgery gp M))
    (t : Tables gp M P) (b b' : Bool) :
    (OracleAdv.run (nonceOracle a h) (withVerify (gp.exp a) A) (t, b)).map
        (fun y => F (((gp.exp a, y.1.1), y.1.2), y.2.1.toSchnorr (gp.exp a))) =
      (OracleAdv.run (toOracle (SchnorrROM.realStep a))
        (SchnorrROM.withVerify (wrap (gp.exp a) t.h1 t.sigs A))
          (t.toSchnorr (gp.exp a), b')).map (fun y => F (y.1, y.2.1)) := by
  induction A generalizing t b b' with
  | ret y =>
    obtain ⟨m, R, S⟩ := y
    simp only [withVerify, wrap, SchnorrROM.withVerify, OracleAdv.run_query, OracleAdv.run_ret,
      nonceOracle, nonceBase, h2Out, toOracle, SchnorrROM.realStep, SchnorrROM.hashStep,
      toSchnorr_lookup]
    cases t.lookup₂ (R, gp.exp a, m) <;>
      simp [Step.toPMF, PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp,
        Function.comp_def, Tables.toSchnorr]
  | rand p k ih =>
    simp only [withVerify, wrap, SchnorrROM.withVerify, OracleAdv.run_rand, PMF.map_bind]
    congr 1
    funext x
    exact ih x t b b'
  | query d k ih =>
    rcases d with key | key | m
    · cases hl : lookupH1 t.h1 key with
      | some r =>
        simp only [withVerify, wrap, hl, OracleAdv.run_query, nonceOracle, nonceBase, h1Out,
          PMF.pure_map, PMF.pure_bind]
        exact ih _ t _ b'
      | none =>
        simp only [withVerify, wrap, hl, SchnorrROM.withVerify, OracleAdv.run_query,
          OracleAdv.run_rand, nonceOracle, nonceBase, h1Out, PMF.map_comp, PMF.bind_map,
          PMF.map_bind, Function.comp_def]
        congr 1
        funext r
        exact ih _ _ _ b'
    · simp only [withVerify, wrap, SchnorrROM.withVerify, OracleAdv.run_query, nonceOracle,
        nonceBase, h2Out, toOracle, SchnorrROM.realStep, SchnorrROM.hashStep, toSchnorr_lookup]
      cases t.lookup₂ key with
      | some e =>
        simp only [Step.toPMF, PMF.pure_map, PMF.pure_bind]
        exact ih _ t _ b'
      | none =>
        simp only [Step.toPMF, PMF.map_comp, PMF.bind_map, PMF.map_bind, Function.comp_def]
        congr 1
        funext e
        exact ih _ _ _ b'
    · have hs := lookupSig_sigs t m
      cases hl : lookupLog t.log m with
      | some v =>
        simp only [hl, Option.map_some] at hs
        simp only [withVerify, wrap, hs, OracleAdv.run_query, nonceOracle, nonceBase, hl,
          PMF.pure_map, PMF.pure_bind]
        exact ih _ t _ b'
      | none =>
        simp only [hl, Option.map_none] at hs
        simp only [withVerify, wrap, hs, SchnorrROM.withVerify, OracleAdv.run_query, nonceOracle,
          nonceBase, hl, toOracle, SchnorrROM.realStep, Step.toPMF, PMF.bind_map, PMF.map_bind,
          SchnorrROM.sample₂_bind, Function.comp_def]
        congr 1
        funext r
        congr 1
        funext e
        unfold signWith SchnorrROM.realSignOut
        rw [toSchnorr_lookup]
        cases t.lookup₂ (gp.exp r, gp.exp a, m) with
        | some e' =>
          convert ih _ _ _ true using 3 <;> simp [Tables.toSchnorr, Tables.sigs]
        | none =>
          convert ih _ _ _ b' using 3 <;> simp [Tables.toSchnorr, Tables.sigs]

omit [DecidableEq P] in
/-- An EdDSA forgery wins exactly when its image wins the Schnorr game on the
corresponding tables. -/
theorem wins_eq (pk : gp.G) (y : SchnorrROM.Forgery gp M × (Tables gp M P × Bool)) (b : Bool) :
    wins pk y = SchnorrROM.wins pk (((pk, y.1.1), y.1.2), (y.2.1.toSchnorr pk, b)) := by
  obtain ⟨⟨m, R, S⟩, t, fl⟩ := y
  simp only [wins, SchnorrROM.wins, toSchnorr_lookup]
  rw [show (Tables.toSchnorr pk t).signed = t.log.map fun p => (pk, p.1) from rfl]
  congr 2
  simp [List.mem_map]

end Sim

section Final

/-- **Hop to Schnorr.** The advantage in the game with fresh nonces equals the
EUF-CMA advantage of the wrapper adversary against Schnorr signatures over
messages `gp.G × M` in the random-oracle model. -/
theorem nonceAdvantage_eq {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) :
    nonceAdvantage A = SchnorrROM.eufcmaAdvantage (schnorrAdversary gp M P A) := by
  unfold nonceAdvantage nonceGame SchnorrROM.eufcmaAdvantage SchnorrROM.eufcmaGame
  rw [prTrue_gameDist, SchnorrROM.prTrue_gameDist]
  refine tsum_congr fun a => ?_
  congr 1
  have hwin : ∀ h, (OracleAdv.run (nonceOracle a h) (withVerify (gp.exp a) (A.run (gp.exp a)))
      (Tables.empty, false)).toOuterMeasure {y | wins (gp.exp a) y = true} =
      (OracleAdv.run (toOracle (SchnorrROM.realStep a))
        (SchnorrROM.withVerify ((schnorrAdversary gp M P A).run (gp.exp a)))
        (SchnorrROM.Tables.empty, false)).toOuterMeasure
          {y | SchnorrROM.wins (gp.exp a) y = true} := by
    intro h
    have hm := congrArg (fun p => p.toOuterMeasure {x | x = true})
      (run_nonce_map_eq_wrap a h (fun z => SchnorrROM.wins (gp.exp a) (z.1, (z.2, false)))
        (A.run (gp.exp a)) Tables.empty false false)
    simp only [PMF.toOuterMeasure_map_apply] at hm
    convert hm using 2
    all_goals first
      | rfl
      | (ext y; simp [wins_eq (gp.exp a) y false])
  simp only [hwin, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The EUF-CMA advantage against EdDSA is at most the EUF-CMA advantage of the
wrapper adversary against Schnorr signatures plus `q₁/|P|`. -/
theorem eufcmaAdvantage_le_schnorr {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) :
    eufcmaAdvantage A ≤
      SchnorrROM.eufcmaAdvantage (schnorrAdversary gp M P A) + (q₁ : ℝ≥0∞) / Fintype.card P :=
  nonceAdvantage_eq A ▸ eufcmaAdvantage_le_nonceAdvantage A

/-- **EUF-CMA security of EdDSA in the random-oracle model.** For every adversary
`A` with at most `q₁` queries to `H₁`, `q₂` queries to `H₂` and `qS` signing
queries,

`ε'·(ε'/(q₂ + 1) − 1/|Scalar|) ≤ DL_Advantage (dlReduction (schnorrAdversary A))`
with `ε' = eufcmaAdvantage A − q₁/|P| − qS·(q₂ + 1 + qS)/|Scalar|`,

where `schnorrAdversary A` runs `A` once and `dlReduction` runs it at most twice.
The first term is the nonce hop (`eufcmaAdvantage_le_nonceAdvantage`), the rest the
Schnorr bound (`SchnorrROM.schnorr_rom_eufcma`) at the wrapper adversary. If the
discrete-logarithm advantage of the reduction is small, so is the EUF-CMA
advantage of `A`. -/
theorem eddsa_rom_eufcma {q₁ q₂ qS : ℕ} (A : Adversary gp M P q₁ q₂ qS) :
    (eufcmaAdvantage A - (q₁ : ℝ≥0∞) / Fintype.card P -
        ((qS * (q₂ + 1 + qS) : ℕ) : ℝ≥0∞) / Fintype.card gp.Scalar) *
        ((eufcmaAdvantage A - (q₁ : ℝ≥0∞) / Fintype.card P -
            ((qS * (q₂ + 1 + qS) : ℕ) : ℝ≥0∞) / Fintype.card gp.Scalar) /
          ((q₂ + 1 : ℕ) : ℝ≥0∞) - 1 / Fintype.card gp.Scalar) ≤
      DL_Advantage gp (SchnorrROM.dlReduction (schnorrAdversary gp M P A)) := by
  refine le_trans ?_ (SchnorrROM.schnorr_rom_eufcma (schnorrAdversary gp M P A))
  gcongr <;> exact tsub_le_iff_right.mpr (eufcmaAdvantage_le_schnorr A)

end Final

end CatCrypt.Crypto.EdDSAROM
